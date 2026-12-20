module
public import OAI.NumberTheory.HeckeWeil.Flats.Press.Transfer
public import OAI.NumberTheory.HeckeWeil.Flats.Press.Pack

set_option autoImplicit false
@[expose] public section
noncomputable section

namespace OAI.NumberTheory.HeckeWeil.Flats.Press

variable {g : Shape} {D D' B J A : Type} {k n h l : ℕ}

/-- One line of exterior input (or none), aligned along whole low stripe. -/
@[oom_inline] abbrev Line (A : Type) (l : ℕ) := Option (A × Vec l)

/-- Assignment of lines. -/
@[oom_inline] abbrev Lines (A B J : Type) (n l : ℕ) := B → Vec n → J → Line A l

namespace Lines

variable (s : Lines A B J n l)

/-- Chunk-letter address as seen at socket. -/
def spot (z : (B × Lane n l) × J) : Option (A × Vec l) :=
  (s z.1.1 z.1.2.1 z.2).map fun p => (p.1, p.2 + z.1.2.2)

/-- No letter used more than once; implies no chunk assigned on multiple lines. -/
def Thin : Prop :=
  ∀ z z' p, s.spot z = some p → s.spot z' = some p → z = z'

lemma Thin.base {s : Lines A B J n l} (h : s.Thin) {b b' x x' j j' a t t'}
    (h₁ : s b x j = some (a, t)) (h₂ : s b' x' j' = some (a, t')) :
    (b, x, j) = (b', x', j') :=
  congrArg (fun p => (p.1.1, p.1.2.1, p.2)) (h ((b, x, -t), j) ((b', x', -t'), j') (a, 0)
    (by simp [spot, h₁]) (by simp [spot, h₂]))

/-- Socket data from exterior. -/
def ext (e : A → Vec l → ℕ) (z : B × Lane n l) (j : J) : ℕ :=
  (s.spot (z, j)).elim 0 fun p => e p.1 p.2

end Lines

namespace Pattern

open scoped Classical

variable (p : Pattern g k D D' B (Lane h l)) (m : Bool) (σ : Mix n h k l)
  (s : Lines A B J n l)

/-- New socket address: take old address at body; absent on padding. -/
def nextSpot (z : Cell g B (Lane h l)) (j : More g k J) : Line A l :=
  let t := (p.plan m).pullNode (z, j.1)
  let a := p.layout t.1.1
  if a.active j.2.1 ∧ a.body j.2.1 = t.2 then
    s.spot (sendPos σ.get (coord t.1 j.2.1), j.2.2)
  else none

/-- Routing lines after assembly of the next row: sample new addresses at low lane zero. -/
def nextLines : Lines A (CellBase g B) (More g k J) h l :=
  fun b x => p.nextSpot m σ s (b, x, 0)

/-- Addresses transported along stripe, since the mixer fixes low translations. -/
lemma spot_next (u) : (p.nextLines m σ s).spot u = p.nextSpot m σ s u.1 u.2 := by
  rcases u with ⟨⟨b, x, y⟩, j⟩
  have stripe (w : Lane h l) (i : Vec k) :
      σ.get (w + (x, y), i) = σ.get (w + (x, 0), i) + (0, y) := by
    rw [← σ.stripe y, ← map_add]; simp [add_assoc]
  simp only [Lines.spot, nextLines, nextSpot, Plan.pullNode, sendPos, coord,
    Equiv.prodCongr_apply, AddEquiv.toEquiv_eq_coe, AddEquiv.coe_toEquiv]
  split
  · simp [stripe, Option.map_map, Function.comp_def, add_assoc]
  · rfl

lemma advance_nextLines (e) : p.advance m (s.ext e ∘ sendPos σ.get) =
    (p.nextLines m σ s).ext e := by
  funext z j
  simp only [advance, Function.comp_apply, Lines.ext, spot_next, nextSpot]
  split <;> rfl

lemma thin_nextLines {f} (v : p.Valid f) (hs : s.Thin) :
    (p.nextLines m σ s).Thin := by
  rintro ⟨z, c, i, j⟩ ⟨z', c', i', j'⟩ a h h'
  simp only [spot_next, nextSpot] at h h'
  split at h <;> [rename_i hc; contradiction]
  split at h' <;> [rename_i hc'; contradiction]
  have e := hs _ _ _ h h'
  rw [Prod.mk.injEq, Equiv.apply_eq_iff_eq] at e
  obtain ⟨eq, rfl⟩ := e
  have : i = i' := congrArg (·.2.2) eq
  subst i'
  have b := congrArg p.box eq
  rw [p.box_coord v _ _ hc.1, p.box_coord v _ _ hc'.1] at b
  have r : (z, c) = (z', c') := (v.bij m).1 (Prod.ext b (by rw [← hc.2, ← hc'.2, b]))
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj r
  rfl

end Pattern

/-- Pull injectivity also on base level. -/
lemma Plan.base_inj {Y : Type} [AddCommGroup Y] (p : Plan g k D D' B Y)
    (inj : Function.Injective p.pullNode) :
    Function.Injective (fun z : CellBase g B × g.C =>
      ((p.pull z.1 z.2).1, (p.pull z.1 z.2).2.2)) := by
  let loc (z : CellBase g B × g.C) := ((z.1, -(p.pull z.1 z.2).2.1), z.2)
  intro a b e
  have h : loc a = loc b := by
    obtain ⟨e1, e2⟩ := Prod.mk.inj e
    apply inj
    simp [Plan.pullNode, loc, e1, e2]
  exact congrArg (fun z => (z.1.1, z.2)) h

end OAI.NumberTheory.HeckeWeil.Flats.Press
