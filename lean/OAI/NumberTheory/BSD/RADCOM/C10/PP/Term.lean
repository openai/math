module

public import OAI.NumberTheory.BSD.RADCOM.C10.PP.Desk
public import OAI.NumberTheory.BSD.RADCOM.C10.Qry.Kit

@[expose] public noncomputable section

namespace OAI.NumberTheory.BSD.RADCOM.C10
open Sheet OAI.NumberTheory.HeckeWeil.AR

def pinTint {J : Type} (α : J ↪ ℕ) : J ↪ Shade :=
  α.trans ⟨Sum.inl, Sum.inl_injective⟩

/-- Avoids the pin palette. -/
def Atom.Clean {I : Type} (B : Atom I) : Prop :=
  ∀ j n, B.tint j ≠ Sum.inl n

namespace Desk

@[instance_reducible] def atom (d : Desk) : Atom d.I := d.P.atom (pinTint d.paint)

def board (d : Desk) (s : Kit) : s.N.Ob :=
  s.board d.shade d.atom

def core (d : Desk) (s : Kit) : s.N.Cut :=
  s.atom d.shade d.atom ⊓ (d.board s).full

theorem core_le (d : Desk) (s : Kit) : d.core s ≤ (d.board s).full := inf_le_right

/-- Transport between boards. -/
def Iso.retag {d d' : Desk} (e : Iso d d') (s : Kit) : s.N.Arr :=
  (Finset.univ.ten fun i =>
    s.retag (.anc (d.shade i)) (.anc (d'.shade (e.anc i))) .anc) *
  (Finset.univ.ten fun j =>
    s.retag (.spr (.inl (d.paint j))) (.spr (.inl (d'.paint (e.pin j)))) (s.sprPlug d.P j 1))

/-- Combining an atom with a desk, retaining the given colors. -/
structure Joint (d : Desk) {I : Type} [Finite I]
    (f : I ↪ d.I) (B : Atom I) (A : Atom d.I) where
  desk : AtomEmb (.refl _) d.atom A
  atomEmb : AtomEmb f B A
  desk_colors : desk.Preserving
  atom_colors : atomEmb.Preserving
  split : Split desk.spr atomEmb.spr
  surj : Function.Surjective atomEmb.ind

end Desk

namespace PP

variable (s : Kit)

/-- Naked PP formulas on desks with given displayed anchors and no displayed pins. -/
inductive Form {I : Type} [Fintype I] : s.N.Ob → (Ctx (Pins.empty I) → s.N.Cut) → Prop
| atom (B : Atom I) (clean : B.Clean)
    {u : Ctx (Pins.empty I) → s.N.Cut}
    (eq : ∀ d A, d.toDesk.Joint d.incl.anc B A → u d = s.atom d.shade A) :
    Form (s.panel B) u
| inf {Y u v} : Form Y u → Form Y v → Form Y (u ⊓ v)
| sup {Y u v} : Form Y u → Form Y v → Form Y (u ⊔ v)
| amp {Y u} (h : Form Y u) (Z) :
    Form (Y * Z) (fun d => u d * Z.full)
| map {Y u} (h : Form Y u) {Z} {f : s.N.Arr} (hf : f :ₒ Y ⟶ Z) :
    Form Z (fun d => ((d.board s).id * f).map (u d))

structure Represented {I : Type} [Fintype I] {P : Pins I}
    (Y : s.N.Ob) (u : Ctx P → s.N.Cut) : Prop where
  bound (c) : u c ≤ c.core s * Y.full
  equivariant {c c' : Ctx P} (e : c.Iso c') :
    u c' = (e.toIso.retag s * Y.id).map (u c)
  formula (α : P.J ↪ ℕ) : ∃ v,
    Form s (s.plate P (pinTint α) * Y) v ∧
    ∀ d c, (PinSplit.all P).Pair α d c → v d = u c

inductive Generated :
    {I : Type} → [Fintype I] → (P : Pins I) → s.N.Ob → (Ctx P → s.N.Cut) → Prop
| represented {I} [Fintype I] {P : Pins I} {Y} {u : Ctx P → s.N.Cut} :
    Represented s Y u → Generated P Y u
| external {I} [Fintype I] {P : Pins I} {Y} {a : s.N.Cut} (h : a ≤ Y.full) :
    Generated P Y (fun c => c.core s * a)
| inf {I} [Fintype I] {P : Pins I} {Y u v} :
    Generated P Y u → Generated P Y v → Generated P Y (u ⊓ v)
| sup {I} [Fintype I] {P : Pins I} {Y u v} :
    Generated P Y u → Generated P Y v → Generated P Y (u ⊔ v)
| amp {I} [Fintype I] {P : Pins I} {Y u} (h : Generated P Y u) (Z) :
    Generated P (Y * Z) (fun c => u c * Z.full)
| map {I} [Fintype I] {P : Pins I} {Y u} (h : Generated P Y u)
    {Z} {f : s.N.Arr} (hf : f :ₒ Y ⟶ Z) :
    Generated P Z (fun c => ((c.board s).id * f).map (u c))
| comap {I} [Fintype I] {P : Pins I} {Y u} (h : Generated P Y u)
    {Z} {f : s.N.Arr} (hf : f :ₒ Z ⟶ Y) :
    Generated P Z (fun c => c.core s * Z.full ⊓ ((c.board s).id * f).comap (u c))
| lift {I I'} [Fintype I] [Fintype I'] {P : Pins I} {P' : Pins I'}
    {Y u} (h : Generated P Y u) (e : PinEmb P P') :
    Generated P' Y (fun c => u (c.restrict e))

end PP

structure Term (s : Kit) {I : Type} [Fintype I] (P : Pins I) (Y : s.N.Ob) where
  eval : Ctx P → s.N.Cut
  generated : PP.Generated s P Y eval

namespace PP

variable {s : Kit} {I : Type} [Fintype I] {P : Pins I}

theorem rectangle_mono {a a' b b' : s.N.Cut} (ha : a ≤ a') (hb : b ≤ b') :
    a * b ≤ a' * b' := calc
  a * b ≤ a' * b := by
    rw [← sup_eq_right, ← Rectangle.sup_mul, sup_eq_right.mpr ha]
  _ ≤ a' * b' := by
    rw [← sup_eq_right, ← Rectangle.mul_sup, sup_eq_right.mpr hb]

theorem Generated.bound {Y u} (h : Generated s P Y u) :
    ∀ c, u c ≤ c.core s * Y.full := by
  induction h with
  | represented h => exact h.bound
  | external h => exact fun _ => rectangle_mono le_rfl h
  | inf _ _ ih _ => exact fun c => le_trans inf_le_left (ih c)
  | sup _ _ ih jh => exact fun c => sup_le (ih c) (jh c)
  | amp _ Z ih =>
    intro c
    rw [Rectangle.full_mul, ← mul_assoc]
    exact rectangle_mono (ih c) le_rfl
  | comap => exact fun _ => inf_le_left
  | lift _ e ih => exact fun c => ih (c.restrict e)
  | @map I _ P Y u _ Z f hf ih =>
    intro c
    rcases hf with ⟨rfl, rfl⟩
    let g := (c.board s).id
    calc
      (g * f).map (u c) ≤ (g * f).map (c.core s * f.src.full) := by
        rintro _ ⟨x, hx, rfl⟩
        exact ⟨x, ih c hx, rfl⟩
      _ = g.map (c.core s) * f.map f.src.full :=
        Rectangle.map_mul (c.core_le s) le_rfl
      _ ≤ c.core s * f.tgt.full := by
        apply rectangle_mono
        · rintro _ ⟨x, hx, rfl⟩
          change s.N.pr (c.board s) x ∈ c.core s
          rwa [s.N.pr_self _ (c.core_le s hx)]
        · rintro _ ⟨x, _, rfl⟩
          exact s.N.tgt_rule f.good x

end PP

namespace Term

variable {s : Kit} {I I' : Type} [Fintype I] [Fintype I']
variable {P : Pins I} {P' : Pins I'} {Y : s.N.Ob}

theorem eval_injective : Function.Injective (eval : Term s P Y → _) := by
  rintro ⟨_, _⟩ ⟨_, _⟩ e
  cases e
  rfl

@[ext]
theorem ext {U V : Term s P Y} (h : ∀ c, U.eval c = V.eval c) : U = V :=
  eval_injective (funext h)

theorem eval_le (U : Term s P Y) (c : Ctx P) :
    U.eval c ≤ c.core s * Y.full := U.generated.bound c

theorem eval_le_full (U : Term s P Y) (c : Ctx P) :
    U.eval c ≤ (c.board s * Y).full := by
  rw [Rectangle.full_mul]
  exact (U.eval_le c).trans (PP.rectangle_mono (c.core_le s) le_rfl)

instance : Lattice (Term s P Y) where
  __ := PartialOrder.lift eval eval_injective
  inf U V := ⟨_, U.generated.inf V.generated⟩
  sup U V := ⟨_, U.generated.sup V.generated⟩
  inf_le_left _ _ _ := inf_le_left
  inf_le_right _ _ _ := inf_le_right
  le_sup_left _ _ _ := le_sup_left
  le_sup_right _ _ _ := le_sup_right
  le_inf _ _ _ h h' c := le_inf (h c) (h' c)
  sup_le _ _ _ h h' c := sup_le (h c) (h' c)

instance : BoundedOrder (Term s P Y) where
  top := ⟨_, .external le_rfl⟩
  le_top U := U.eval_le
  bot := ⟨fun _ => ⊥, by
    simpa only [Rectangle.mul_bot] using
      (PP.Generated.external (P := P) (bot_le : (⊥ : s.N.Cut) ≤ Y.full))⟩
  bot_le _ _ := bot_le

instance : Inhabited (Term s P Y) := ⟨⊥⟩

theorem le_iff {U V : Term s P Y} : U ≤ V ↔ ∀ c, U.eval c ≤ V.eval c := Iff.rfl

@[simp] theorem eval_inf (U V : Term s P Y) (c : Ctx P) :
    (U ⊓ V).eval c = U.eval c ⊓ V.eval c := rfl
@[simp] theorem eval_sup (U V : Term s P Y) (c : Ctx P) :
    (U ⊔ V).eval c = U.eval c ⊔ V.eval c := rfl
@[simp] theorem eval_top (c : Ctx P) :
    (⊤ : Term s P Y).eval c = c.core s * Y.full := rfl
@[simp] theorem eval_bot (c : Ctx P) :
    (⊥ : Term s P Y).eval c = ⊥ := rfl

variable (s P Y) in
def extCut (a : s.N.Cut) : Term s P Y :=
  ⟨_, .external (a := a ⊓ Y.full) inf_le_right⟩

def lift (U : Term s P Y) (e : PinEmb P P') : Term s P' Y :=
  ⟨_, U.generated.lift e⟩

def amp (U : Term s P Y) (Z : s.N.Ob) : Term s P (Y * Z) :=
  ⟨_, U.generated.amp Z⟩

/-- Defined using the block arrow of type Y → Z, even if f not of this type. -/
def map (U : Term s P Y) (Z : s.N.Ob) (f : s.N.Arr) : Term s P Z :=
  ⟨_, U.generated.map (f := Z.id ⊚ f ⊚ Y.id) ⟨rfl, rfl⟩⟩

def comap (U : Term s P Y) (Z : s.N.Ob) (f : s.N.Arr) : Term s P Z :=
  ⟨_, U.generated.comap (f := Y.id ⊚ f ⊚ Z.id) ⟨rfl, rfl⟩⟩

def cast (U : Term s P Y) {Z} (h : Y = Z) : Term s P Z :=
  ⟨U.eval, h ▸ U.generated⟩

@[simp] theorem eval_extCut (a : s.N.Cut) (c : Ctx P) :
    (extCut s P Y a).eval c = c.core s * (a ⊓ Y.full) := rfl

@[simp] theorem eval_lift (U : Term s P Y) (e : PinEmb P P') (c : Ctx P') :
    (U.lift e).eval c = U.eval (c.restrict e) := rfl

@[simp] theorem eval_amp (U : Term s P Y) (Z : s.N.Ob) (c : Ctx P) :
    (U.amp Z).eval c = U.eval c * Z.full := rfl

@[simp] theorem eval_cast (U : Term s P Y) {Z} (h : Y = Z) (c : Ctx P) :
    (U.cast h).eval c = U.eval c := rfl

def rk (U : Term s P Y) (X : HMat I) : ℝ :=
  Classical.epsilon fun r => ∀ c : Ctx P,
    c.Weighs X → len (U.eval c) = len (c.core s) * r

variable (s P) in
/-- On clean atoms: joint section with the context. -/
def atom (B : Atom I) : Term s P (s.panel B) :=
  Classical.epsilon fun U => ∀ c A, c.toDesk.Joint c.incl.anc B A →
    U.eval c = s.atom c.shade A

variable {R Q : Pins I}

/-- Read below installation by making the full plate external. -/
def demote (U : Term s Q Y) (t : PinSplit P R Q) (α : R.J ↪ ℕ) :
    Term s P (s.plate R (pinTint α) * Y) :=
  Classical.epsilon fun V => ∀ c d, t.Pair α c d → V.eval c = U.eval d

end Term

variable {s : Kit} {I : Type} [Fintype I] {P R Q : Pins I} {Y : s.N.Ob}

/-- Read above installation, clamping. -/
def PinSplit.promote (t : PinSplit P R Q) (α : R.J ↪ ℕ)
    (U : Term s P (s.plate R (pinTint α) * Y)) : Term s Q Y :=
  Classical.epsilon fun V => ∀ c d, t.Pair α c d →
    V.eval d = U.eval c ⊓ (d.core s * Y.full)

end OAI.NumberTheory.BSD.RADCOM.C10
