module
public import Mathlib.RingTheory.FreeRing
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Refinement.Refined
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Refinement.Kappa
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.AxBlock.Booth
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Delta


@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Origin
open _root_.CategoryTheory CategoryTheory
open P2 SharedCat Common.Hodge Refinement Track
open scoped RootOrder Cut

variable {p : Nat.Primes}

abbrev Poly (p : Nat.Primes) :=
  FreeRing (WindowActions.Key p ⊕ AInf p)

section Generic
variable {S S' : Type*} [Ring S] [Ring S'] (A : WindowActions p S) (κ : AInf p →+* S)

def eval : Poly p →+* S :=
  FreeRing.lift (Sum.elim A.eval κ)

@[simp] theorem eval_key (k) : eval A κ (FreeRing.of (.inl k)) = A.eval k := by
  simp [eval]

@[simp] theorem eval_witt (a) : eval A κ (FreeRing.of (.inr a)) = κ a := by
  simp [eval]

theorem eval_rel {A : WindowActions p S} {κ : AInf p →+* S} {A' : WindowActions p S'}
    {κ' : AInf p →+* S'}
    (r : S → S' → Prop)
    (ha : A.Rel A' r) (hk : ∀ a, r (κ a) (κ' a))
    (one : r 1 1)
    (add : ∀ {x y x' y'}, r x x' → r y y' → r (x+y) (x'+y'))
    (neg : ∀ {x x'}, r x x' → r (-x) (-x'))
    (mul : ∀ {x y x' y'}, r x x' → r y y' → r (x*y) (x'*y'))
    (T : Poly p) :
    r (eval A κ T) (eval A' κ' T) := by
  induction T using FreeRing.induction_on with
  | neg_one => simpa using neg one
  | of b =>
    cases b with
    | inl k => simpa using ha k
    | inr a => simpa using hk a
  | add _ _ hx hy => simpa using add hx hy
  | mul _ _ hx hy => simpa using mul hx hy

theorem eval_map (φ : S →+* S') (T : Poly p) :
    eval (A.map φ) (φ.comp κ) T = φ (eval A κ T) :=
  eval_rel (fun a b => a = φ b) (A.map_eval φ) (fun _ => rfl)
    (map_one φ).symm
    (by rintro _ _ _ _ rfl rfl; simp) (by rintro _ _ rfl; simp)
    (by rintro _ _ _ _ rfl rfl; simp) _

end Generic

def triple (p : Nat.Primes) (b : ℝ) (d : NNReal) (E : Cut Seam) :
    List (Cut (Root Unit)) :=
  [seat p b, window p (some ()) d, seamCut (some ()) none E]

def LocalTest (R : Realization) [R.World] (n : ℕ) (T : Poly p) (B : AxBlock ℝ (Option Unit))
    (U : Set (Phase p)) : Prop :=
  ∀ (d : NNReal) (E : Cut Seam), E.val.Compact →
    ∀ (ℓ : ℕ) (b : PhaseBlock p ℓ), (∀ x ∈ tsupport E.val, ∀ r ∈ b.phases, x • r ∈ U) →
    let qs := triple p R.b d E
    ∀ lx lz,
      let X := (R.windowActs p n B (some ())).map (TowerEnd.slot qs lx)
      let Z := (R.windowActs p n B none).map (TowerEnd.slot qs lz)
      Z.time b.times * Z.place b.places * eval X Z.t T = 0

variable {R : Realization} [R.World] {z : ℝ}

def interp (M : Refinement R z p p) (n : ℕ) {I : Type} [Finite I] [LinearOrder I]
    (B : AxBlock (Axis z) I) (i : I) :
    Poly p →+* TowerEnd ((M.fplus n).mat B) [window p i 1] :=
  eval (M.windowActs n B i) ((CatCenter.tower _ _).comp (M.kappa n B))

/-- Vanishing criterion at one axis from triples of the ordinary system. -/
def Criterion (M : Refinement R z p p) (n : ℕ) (B : AxBlock (Axis z) Unit) : Prop :=
  ∀ {T : Poly p} {U : Set (Phase p)}, IsOpen U → LocalTest R n T B.booth U →
    ∀ (f : Cut (Duration p)), f.val.Supported U → ∀ l,
      TowerEnd.slot [durationPin () f] l (interp M n B () T) = 0

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Origin
