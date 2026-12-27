module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Flat.Dim.Compress.Device

/-!
# Merging parts on a grid

After template substitutions there are various parts moving to each
new cell. Each has a previous or template-local code for a bounded-valence
digit tensor (plus exterior ports). Internal columns connect them: some
are local to one cell, others run along arcs. We need to group the parts
in a cell, contracting local columns, exporting one merged bundle per
arc, and re-digitizing.

This file sets up the generic situation `Workshop` and a *local recipe*
describing this operation. Each bank (local or arc) of columns gets slots
from a uniform small set. To put a column on such a slot we just use the
address of the port at its source part, once we have slotted all the parts
in each cell.

In particular this avoids putting previous global cell indices into the
local recipes: one recipe only records a few part keys and a small pattern.

-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Flat.Dim.Compress

open scoped Classical

variable {q : ℕ}
variable {A C J Z R : Type}

/--
* `A`: parts; `R`: part slots per cell
* `C`: columns
* each part has slots J (+ exterior ports Z not involved in routing here)
* access can be missing; otherwise reads one end of a column coherently
* every column read at both ends (`tap` designates such a port)
-/
structure Workshop (S : Shape q) (A C R : Type) (a : ISA J Z) where
  g : Grid S
  pos : A → R × S.Cell
  inj : Function.Injective pos
  key : A → a.Key
  bank : C → S.Bank
  width : C → ℕ
  read : A → J → Option (Bool × C)
  tap : Bool → C → A × J
  tap_ok (b c) : read (tap b c).1 (tap b c).2 = some (b,c)
  coherent {x j b c} : read x j = some (b,c) →
    g.endAt b (bank c) = (pos x).2 ∧ a.width (key x) j = width c


namespace Workshop

variable {S : Shape q} {a : ISA J Z}

/-- A direction at a cell (`none` is local bank). -/
abbrev Dir (S : Shape q) := Option S.Slot

/-- A cell-local label to a slot in a bank. -/
abbrev Label (S : Shape q) (R J : Type) := Dir S × (R × J)

/-- Panel of taps. -/
abbrev Panel (S : Shape q) (R J : Type) := J → Option (Label S R J)

/-- The recipe data type for merging at a cell. -/
structure Recipe (S : Shape q) (R : Type) (a : ISA J Z) where
  panel : R → Option (a.Key × Panel S R J)

/-- Identify the bank at a dir. -/
def here (g : Grid S) (v : S.Cell) : Dir S → S.Bank
  | none => .inl v
  | some s => .inr (g.inc s v).2

def dir (b : Bool) : S.Bank → Dir S
  | .inl _ => none
  | .inr e => some (Grid.slot (b,e))

def side : Dir S → Bool
  | none => false
  | some s => s.1

theorem here_dir (g : Grid S) (b : Bool) (k : S.Bank) :
    here g (g.endAt b k) (dir b k) = k := by
  cases k with
  | inl => rfl
  | inr => simp [dir, here]

theorem addr_here (g : Grid S) (v : S.Cell) (d : Dir S) :
    g.endAt (side d) (here g v d) = v ∧ dir (side d) (here g v d) = d := by
  cases d with
  | none => exact ⟨rfl,rfl⟩
  | some s => exact ⟨g.place_inc s v,rfl⟩

variable (W : Workshop S A C R a)

/-- Column's slot in its bank. -/
def slot (c : C) : R × J :=
  ((W.pos (W.tap false c).1).1, (W.tap false c).2)

def addr (c : C) := (W.bank c, W.slot c)

theorem addr_inj : Function.Injective W.addr := by
  intro c c' h
  simp only [addr, slot, Prod.mk.injEq] at h
  obtain ⟨hb,h₁,h₂⟩ := h
  have he := W.tap_ok false c
  have he' := W.tap_ok false c'
  have hx := W.inj (Prod.ext h₁
    ((W.coherent he).1.symm.trans ((congrArg _ hb).trans (W.coherent he').1)))
  rw [hx, h₂, he'] at he
  exact (congrArg Prod.snd (Option.some.inj he)).symm

def label (b : Bool) (c : C) : Label S R J :=
  (dir b (W.bank c), W.slot c)

/-- Pattern of accesses from a part. -/
def panel (x : A) : Panel S R J :=
  fun j => (W.read x j).map fun p => W.label p.1 p.2

def recipe (v : S.Cell) : Recipe S R a where
  panel r := raster W.pos none (fun x => some (W.key x, W.panel x)) (r, v)

lemma recipe_pos (x : A) :
    (W.recipe (W.pos x).2).panel (W.pos x).1 = some (W.key x, W.panel x) :=
  raster_apply W.inj _ _ x

lemma recipe_absent {r : R} {v : S.Cell} (h : ∀ x, W.pos x ≠ (r,v)) :
    (W.recipe v).panel r = none := raster_else h _ _

/-- True bank profile. -/
def profile (k : S.Bank) (s : R × J) : ℕ := raster W.addr 0 W.width (k,s)

/-- Candidate width seen at a part for this label. -/
def Recipe.Shows (r : Recipe S R a) (l : Label S R J) (w : ℕ) : Prop :=
  ∃ t k p j, r.panel t = some (k,p) ∧ p j = some l ∧ a.width k j = w

/-- Width vector in a direction as read off by a cell-local recipe. -/
def Recipe.foot (r : Recipe S R a) (d : Dir S) (s : R × J) : ℕ :=
  if h : ∃ n, r.Shows (d,s) n then h.choose else 0

/-- A read-off width is accurate. -/
lemma shown {v d s n} (h : (W.recipe v).Shows (d,s) n) :
    n = W.profile (here W.g v d) s := by
  obtain ⟨t,k,p,j,he,hr,rfl⟩ := h
  obtain ⟨x,hx⟩ : ∃ x, W.pos x = (t,v) :=
    by_contra fun h => by
      rw [W.recipe_absent (not_exists.mp h)] at he
      contradiction
  have hxr := W.recipe_pos x
  rw [hx] at hxr
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj (he.symm.trans hxr)).symm
  obtain ⟨⟨b,c⟩,hbc,hl⟩ := Option.map_eq_some_iff.mp hr
  obtain ⟨hv,hk⟩ := W.coherent hbc
  rw [hx] at hv
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj hl
  change _ = v at hv
  rw [hk, ← hv, here_dir]
  exact (raster_apply W.addr_inj 0 W.width c).symm

lemma sees_tap (b : Bool) (c : C) :
    (W.recipe (W.g.endAt b (W.bank c))).Shows (W.label b c) (W.width c) := by
  have ht := W.tap_ok b c
  obtain ⟨hv,hk⟩ := W.coherent ht
  rw [hv]
  exact ⟨_,_,_,_,W.recipe_pos _, by simp [panel, ht], hk⟩

/-- The bank profile is entirely determined locally, at either endpoint. -/
theorem foot_recipe (v d) :
    (W.recipe v).foot d = W.profile (here W.g v d) := by
  funext s
  unfold Recipe.foot
  split
  · rename_i h; exact W.shown h.choose_spec
  · rename_i h
    symm
    apply raster_else
    intro c he
    obtain ⟨hb,rfl⟩ := Prod.mk.inj he
    have hx := W.sees_tap (side d) c
    unfold label at hx
    obtain ⟨hv,hd⟩ := addr_here W.g v d
    rw [hb,hv,hd] at hx
    exact h ⟨_,hx⟩

/-! ## Evaluation from the recipe -/

/-- Read component from the indicated bank profile, with blanks for missing. -/
def pick (reg : Dir S → R × J → Msg) (l : Option (Label S R J)) : Msg :=
  l.elim blank fun s => reg s.1 s.2

namespace Recipe
variable (r : Recipe S R a)

def score (t : R) (reg : Dir S → R × J → Msg) (e : R × Z → Msg) : ℚ :=
  (r.panel t).elim 1 fun p =>
    a.gate p.1 (fun j => pick reg (p.2 j)) (fun z => e (t,z))

theorem score_dig (t reg e) : Dig (r.score t reg e) := by
  unfold score
  cases r.panel t
  · exact .one
  · exact a.dig ..

variable [Fintype R] [Fintype J]

def reg (edges : S.Slot → Msg) (z : Pack (r.foot none)) : Dir S → R × J → Msg
  | none => z.get
  | some s => Pack.unpack (r.foot (some s)) (edges s)

def weight (edges : S.Slot → Msg) (e : R × Z → Msg) (z : Pack (r.foot none)) : ℚ :=
  ∏ t, r.score t (r.reg edges z) e

def eval (edges : S.Slot → Msg) (e : R × Z → Msg) : ℚ :=
  ∑ z, r.weight edges e z

def span (d : Dir S) : ℕ := ∑ s, r.foot d s

theorem weight_dig (edges e z) : Dig (r.weight edges e z) :=
  Dig.prod (fun _ => r.score_dig ..)

theorem eval_int (edges e) : IntVal (r.eval edges e) :=
  IntVal.sum (fun _ => (r.weight_dig ..).intVal)

theorem eval_pow (edges e) : PowBd (r.span none) (r.eval edges e) := by
  simpa only [zero_add, span, eval] using
    PowBd.sum (Pack.card _).le (fun z => (r.weight_dig edges e z).powBd)
end Recipe

variable [Fintype R] [Fintype J]

/-- The format for the resulting grid device. b is a cap on cell-local total width;
the digitization identity assumes this is respected. -/
def code (S : Shape q) (R : Type) [Fintype R] (a : ISA J Z) (b : ℕ) :
    ISA S.Slot (R × Z) where
  Key := Recipe S R a × Fin (b+1)
  width k s := k.1.span (some s)
  gate k x e := digit b (k.1.eval x e) k.2
  dig _ _ _ := dig_digit ..

def volume (k : S.Bank) : ℕ := ∑ s, W.profile k s

theorem span_recipe (v : S.Cell) (d) :
    (W.recipe v).span d = W.volume (here W.g v d) := by
  rw [volume, Recipe.span, W.foot_recipe]

theorem volume_eq [Fintype C] (k : S.Bank) :
    W.volume k = ∑ c, if W.bank c = k then W.width c else 0 := by
  calc
    _ = ∑ u : S.Bank × (R × J), if u.1 = k then W.profile u.1 u.2 else 0 := by
      rw [Fintype.sum_prod_type]
      simp [-Fintype.sum_sum_type, volume]
      rw [Finset.sum_eq_single k]
      · rw [_root_.ite_eq_left rfl]
      · exact fun x _ h => _root_.ite_eq_right h
      · simp
    _ = _ := by
      symm
      apply Fintype.sum_of_injective _ W.addr_inj
      · rintro ⟨k',s⟩ hk
        simp [profile, raster_else (show ∀ c, W.addr c ≠ (k',s) from
          fun c h => hk ⟨_,h⟩)]
      · intro c
        simp [profile, raster_apply W.addr_inj]
        rfl


def arc (e : S.Arc) : ℕ := W.volume (.inr e)

/-- Dock for the resulting device (injective, equivariant). -/
structure Dock (S : Shape q) (Z P : Type) where
  map : P × Binary q → Z × S.Cell
  inj : Function.Injective map
  shift : ShiftEq (Binary q) map

/-- The merged device. `i` selects a digit index at each cell. -/
def device {P : Type} (b : ℕ) (d : Dock S (R × Z) P) (i : S.Cell → Fin (b+1)) :
    Device S P (code S R a b) where
  g := W.g
  w := W.arc
  key v := (W.recipe v, i v)
  width v j := W.span_recipe v (some j)
  dock := d.map
  dock_inj := d.inj
  dock_shift := d.shift

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Flat.Dim.Compress.Workshop
