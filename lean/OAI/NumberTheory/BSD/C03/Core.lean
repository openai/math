module

public import OAI.NumberTheory.BSD.Cat.FunDefs

@[expose] public section
noncomputable section

open OAI.NumberTheory.ShaFiniteness Stage Obj OAI.NumberTheory.HeckeWeil.AR Function

namespace OAI.NumberTheory.BSD

/-- Torsion free means there is no nonzero subobject of length zero. -/
def TF {C : Stage} (X : C.Obj) : Prop :=
  ∀ U : X.Cut, len U = 0 → U = ⊥

namespace TF
variable {C : Stage} {X Y : C.Obj}

theorem zero_of_mem (h : TF Y) (f : X ⟶ₒ Y) (U : X.Cut) (hu : len U = 0)
    {x : X} (hx : x ∈ U) : f x = 0 := by
  have he : f.map U = ⊥ := by
    apply h
    have hr := f.rank U
    exact le_antisymm
      ((le_add_of_nonneg_right (Cut.len_nonneg _)).trans
        (le_of_eq (hr.trans hu))) (Cut.len_nonneg _)
  exact Cut.mem_bot.mp (he ▸ f.map_mem hx)

theorem of_injective (h : TF Y) (f : X ⟶ₒ Y) (hf : Injective f) : TF X := by
  intro U hu
  refine bot_unique fun x hx => Cut.mem_bot.mpr (hf ?_)
  exact (h.zero_of_mem f U hu hx).trans (map_zero f).symm

theorem sub (h : TF X) (U : X.Cut) : TF U.sub :=
  h.of_injective U.incl U.incl_injective

theorem prod (h : TF X) (h' : TF Y) : TF (X ×ₒ Y) := by
  intro U hu
  exact bot_unique fun x hx => Cut.mem_bot.mpr <|
    Prod.ext (h.zero_of_mem (X.fst Y) U hu hx) (h'.zero_of_mem (X.snd Y) U hu hx)

theorem pi {ι : Type} [Finite ι] {Z : ι → C.Obj} (h : ∀ i, TF (Z i)) : TF (C.pi Z) := by
  intro U hu
  exact bot_unique fun x hx => Cut.mem_bot.mpr <|
    funext fun i => (h i).zero_of_mem (Obj.eval Z i) U hu hx

end TF

/-- A coherent arithmetic category with its generic category.
This is the additive version. See `AC.Tensor` for the tensor version. -/
structure AC where
  G : Stage
  C : Stage
  [fullG : G.Full]
  [boundedG : G.Bounded]
  [boundedC : C.Bounded]
  η : AddFun C G
  [exactη : η.Exact]
  vol_η (X) : (η.obj X).vol = X.vol

  degree : C.Obj → ℝ
  degree_iso {X Y} (e : X ≅ₒ Y) : degree X = degree Y
  degree_seq {X : C.Obj} (U : X.Cut) : degree U.sub + degree U.quot = degree X
  degree_pos {X : C.Obj} (h : X.vol = 0) : ¬Subsingleton X → 0 < degree X
  /-- Largest torsion subobject; only existence is required here. -/
  exists_torsion (X : C.Obj) : ∃ U : X.Cut, len U = 0 ∧ TF U.quot
  exists_cover (X : C.Obj) : ∃ (Y : C.Obj) (_ : TF Y) (f : Y ⟶ₒ X), Surjective f

  degree_bdd {X : C.Obj} (h : TF X) : ∃ M, ∀ U : X.Cut, degree U.sub ≤ M
  degree_closed {X : C.Obj} (h : TF X) (c : ℝ) :
    IsClosed {x | ∃ U : X.Cut, TF U.quot ∧ η.cut U = x ∧ c ≤ degree U.sub}

namespace AC

attribute [instance] fullG boundedG boundedC exactη

variable {A : AC}

abbrev Free (A : AC) (X : A.C.Obj) : Prop := TF X

structure Bundle (A : AC) where
  obj : A.C.Obj
  fiber : A.G.Obj
  link : A.η.Link obj fiber
  free : A.Free obj

namespace Bundle

/-- Bundle on the canonical fiber. -/
@[implicit_reducible] def mkObj (A : AC) (X : A.C.Obj) (h : TF X) : A.Bundle :=
  ⟨X, _, A.η.root X, h⟩

variable (B D : A.Bundle)

abbrev Cut := B.fiber.Cut
def rank : ℝ := B.fiber.vol
/-- Signed degree of the bundle. -/
def mass : ℝ := A.degree B.obj

abbrev fiberIso : A.η.obj B.obj ≅ₒ B.fiber := B.link.iso

def gen (f : B.obj ⟶ₒ D.obj) : B.fiber ⟶ₒ D.fiber :=
  B.link.map D.link f

def Integral (g : B.fiber ⟶ₒ D.fiber) : Prop :=
  ∃ f, B.gen D f = g

def generic (U : B.obj.Cut) : B.Cut :=
  B.link.cut U

/-- Rationality. -/
def Good (X : B.Cut) : Prop :=
  ∃ U : B.obj.Cut, TF U.quot ∧ B.generic U = X

open Classical in
/-- Saturated representative. Defined also on irrational cuts as bottom. -/
def sat (X : B.Cut) : B.obj.Cut :=
  if h : B.Good X then h.choose else ⊥

/-- Signed degree on the saturated representative (use on rational cuts). -/
def price (X : B.Cut) : ℝ :=
  A.degree (B.sat X).sub

open Classical in
def deg (X : B.Cut) : WithBot ℝ :=
  if B.Good X then (B.price X : WithBot ℝ) else ⊥

theorem generic_sat {X : B.Cut} (h : B.Good X) : B.generic (B.sat X) = X := by
  rw [sat, dite_eq_left h]
  exact h.choose_spec.2

theorem free_sat_quot {X : B.Cut} (h : B.Good X) : TF (B.sat X).quot := by
  rw [sat, dite_eq_left h]
  exact h.choose_spec.1

theorem deg_eq {X : B.Cut} (h : B.Good X) : B.deg X = B.price X :=
  ite_eq_left h

@[simp] theorem deg_eq_bot (X : B.Cut) : B.deg X = ⊥ ↔ ¬B.Good X := by
  by_cases h : B.Good X <;> simp [deg, h]

@[simp] theorem deg_ne_bot (X : B.Cut) : B.deg X ≠ ⊥ ↔ B.Good X := by
  rw [Ne, deg_eq_bot, not_not]

/-- Semistability, with saturation implicit. -/
def Semistable (s : ℝ) : Prop :=
  B.mass = s * B.rank ∧ ∀ X, B.deg X ≤ ↑(s * len X)

abbrev Neutral : Prop := B.Semistable 0

end Bundle

/-- Rational cuts dense in each bundle. -/
class Dense (A : AC) : Prop where
  dense (B : A.Bundle) : _root_.Dense {x | B.Good x}

/-- Every generic object is a subquotient of a bundle fiber. -/
class Trimmed (A : AC) : Prop where
  subquot (x : A.G.Obj) : ∃ (B : A.Bundle) (U V : B.Cut), U ≤ V ∧ Nonempty (U.interval V ≅ₒ x)

/-- Degree as length (on subobjects of torsion objects). -/
def dlen (A : AC) {X : A.C.Obj} (U : X.Cut) : ℝ := A.degree U.sub

/-- Degree distance. A metric on cuts of a torsion object. -/
def ddist (A : AC) {X : A.C.Obj} (U V : X.Cut) : ℝ :=
  A.dlen (U ⊔ V) - A.dlen (U ⊓ V)

class TorsionComplete (A : AC) : Prop where
  complete {X : A.C.Obj} (h : X.vol = 0) (U : ℕ → X.Cut)
    (hc : ∀ ε > 0, ∃ N, ∀ m ≥ N, ∀ n ≥ N, A.ddist (U m) (U n) < ε) :
      ∃ V, ∀ ε > 0, ∃ N, ∀ n ≥ N, A.ddist (U n) V < ε

end AC
end OAI.NumberTheory.BSD
