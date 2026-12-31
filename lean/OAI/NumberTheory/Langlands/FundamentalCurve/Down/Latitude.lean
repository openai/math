module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Down.Atlas
import OAI.NumberTheory.Langlands.FundamentalCurve.Down.AtlasLaw

/-! Gram experiment with Ward labels. -/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Down

open Gram Var Spindle

variable {M : ModeAlg} {Λ A I J : Type} [Fintype I] [Fintype J]

def Knob.tune (x : M.Mat) : Knob M :=
  Classical.epsilon (force · = x)

theorem tune_eq {x : M.Mat} (h : ∃ k : Knob M, k.force = x) :
    (Knob.tune x).force = x :=
  Classical.epsilon_spec h

namespace Ward

variable [AddCommGroup A] [Module ℝ A] (s : A →ₗ[ℝ] M.Mat)

/-- Fee reading at the given probes, using projection `s`. -/
def atFee (p : I → A) := read (Λ := Λ) (fun i => .tune (s (p i)))

theorem atFee_eq {k : I → Knob M} {p} (h : ∀ i, (k i).force = s (p i))
    (x) (w : Ward M Λ I) :
    w.atFee s p x = w.read k x :=
  w.equiv _ fun i => (tune_eq ⟨_,h i⟩).trans (h i).symm

end Ward

namespace Atlas

open MeasureTheory

variable [AddCommGroup A] [Module ℝ A] [MeasurableSpace Λ]
    {C : Ac.{0}} [Abel C] [Tensor C] [Measured C]
    {X : C} (a : Atlas M Λ X) (s : A →ₗ[ℝ] M.Mat)

/-- Gram experiment from a projected Atlas. -/
abbrev data : Data A where
  W := fun I _ _ => Ward M Λ I
  law := fun I _ _ => a.law I
  pull e := Ward.pull e
  fee := Ward.atFee s

def g : Labels (a.data s) := fun _ _ _ => Record.g ∘ Prod.fst

def t (τ : Λ → Triple) : Labels (a.data s) := fun _ _ _ => Record.t τ ∘ Prod.fst

variable {Z : Type} [One Z] {q : Z → A}

/-- The projection sends `q z` to unitaries and identity probe to identity. -/
structure Pointed (q : Z → A) : Prop where
  one : s (q 1) = 1
  unit (z) : s (q z) ∈ unitary M.Mat

variable {s}

omit [Fintype I] in
private theorem point (h : Pointed s q) {p : I → A} (hp : Test q p) (i) :
    (Knob.tune (s (p i))).force = s (p i) := by
  obtain ⟨r,z,hx⟩ := hp i
  rw [hx,map_smul]
  exact tune_eq ⟨⟨⟨_,h.unit z⟩,r⟩, rfl⟩

omit [MeasurableSpace Λ] in
private theorem base (h : Pointed s q) (x : I → ℤ) :
    Ward.atFee (Λ := Λ) s (fun _ => q 1) x = Ward.read 1 x :=
  funext fun _ => Ward.atFee_eq s (fun _ => Knob.force_one.trans h.one.symm) x _

variable {d : ℕ}

theorem fees (h : Pointed s q) (dim : 4*M.a = d) (I) [Fintype I] [Nonempty I] :
    Fees q d (a.data s) I where
  meas _ _ _ := Ward.meas ..
  quadratic x := by
    let P : (I → A) →ₗ[ℝ] (I → M.Mat) :=
      LinearMap.pi fun i => s.comp (LinearMap.proj i)
    choose Q hQ using fun w : Ward M Λ I => w.2.property.quadratic x
    refine ⟨fun w => (Q w).comp P, fun p hp => Filter.Eventually.of_forall fun w => ?_⟩
    have : Knob.force ∘ (fun i => Knob.tune (s (p i))) = P p := funext (point h hp)
    exact (hQ w _).trans (congrArg _ this)
  model p _ := by
    refine Filter.Eventually.of_forall (fun w => ?_)
    obtain ⟨H,h₁,h₂,h₃⟩ := w.2.property.model (fun i => Knob.tune (s (p i)))
    rw [dim] at h₂
    exact ⟨H,h₁,Nat.cast_le.mp h₂,h₃⟩
  vanishes p hp i hi := by
    classical
    refine Filter.Eventually.of_forall (fun w => w.2.property.vanish _ _ (fun j => ?_))
    by_cases hj : j = i
    · right
      rw [point h hp _, hj, hi, map_zero]
    left
    exact Pi.single_eq_of_ne hj _
  common z x := by
    refine Filter.Eventually.of_forall (fun w => ?_)
    symm
    change Ward.atFee s _ _ _ = _
    rw [base h]
    apply w.2.property.turn _ _ _ ⟨_, h.unit z⟩
    intro i
    rw [show (1 : I → Knob M) i = 1 from rfl, Knob.force_one, one_mul]
    exact tune_eq ⟨⟨⟨_,h.unit z⟩,1⟩,one_smul _ _⟩

variable {a} [TensorMeasured C]

theorem Woven.laws (ha : a.Woven) (h : Pointed s q) (dim : 4*M.a = d) :
    Laws q d (a.data s) where
  prob I _ _ := ha.prob I
  fees := a.fees h dim
  mp e := ha.mp e
  pair e f hd := (ha.independent e f hd).map_eq
  pad_fee e p hp x := by
    refine Filter.Eventually.of_forall (fun w => ?_)
    apply Ward.atFee_eq s (k := pad e (fun i => Knob.tune (s (p i))))
    apply pad_induct e
    · intro i
      rw [pad_apply,pad_apply]
      exact point h hp i
    · intro j hj
      rw [pad_zero _ _ _ hj, pad_zero _ _ _ hj, map_zero, Knob.force_zero]

theorem Woven.input (ha : a.Woven) (h : Pointed s q) (dim : 4*M.a = d)
    [Finite Λ] {τ : Λ → Triple} (hτ : Measurable τ) (cash : a.Flush τ) :
    Input q M.a M.a⁻¹ d (a.data s) (a.g s) (a.t s τ) where
  toLaws := ha.laws h dim
  dim := dim
  inv := mul_inv_cancel₀ M.a_pos.ne'
  adds_g I _ _ := Filter.Eventually.of_forall (fun w => Fintype.sum_sum_type w.1.2)
  adds_T I _ _ := Filter.Eventually.of_forall (fun w => Fintype.sum_sum_type (τ ∘ w.1.1))
  cal I _ _ := (cash.law hτ I).cal
  signed I _ _ x hx := by
    change Signed _ _ _ _ _ (Ward.atFee s _ _)
    rw [base h]
    exact (cash.law hτ I).signed x hx

end Atlas
end OAI.NumberTheory.Langlands.FundamentalCurve.Down
