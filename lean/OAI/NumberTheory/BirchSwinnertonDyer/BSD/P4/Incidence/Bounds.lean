module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Seam
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Guard.Geometry
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Sector


@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Incidence
open P2 Real TopologicalSpace
variable {p : Nat.Primes} {F : Level}

/-- Distribution on a coset of inertia at w (d=0 for inertia itself). -/
structure Weight (w : FPlace F) (d : ℤ) (f : F.G → ℝ) : Prop where
  nonneg : ∀ σ, 0 ≤ f σ
  mem : ∀ σ, 0 < f σ → σ ∈ w.frobCoset ℚ d
  total : ∑ σ, f σ = 1


/-- Two-weight thickness criterion at one finite-level place. -/
def BoundsAt (p : Nat.Primes) (w : FPlace F) (E G : Seam) (h : ℝ) : Prop :=
  ∃ (d : ℤ) (f g : F.G → ℝ), Weight w 0 f ∧ Weight w d g ∧
    ∀ σ τ, 0 < f σ → 0 < g τ →
      ∀ x y : TimeAxis, 0 < E x → y.t = x.t + d * log p →
      F.res y.g = τ * σ⁻¹ * F.res x.g →
        Guard.index w * h / log p * g τ +
          (p : ℝ)^(-d) * (E x + Guard.index w * h / log p * f σ) ≤ G y

/-- Criterion on a clopen, allowing the data to depend on the place. -/
def Bounds (p : Nat.Primes) (U : Clopens (PlaceOver (.finite p))) (E G : Seam)
    (h : ℝ) : Prop :=
  ∀ v ∈ U, ∃ (F : Level) (w : FPlace F), v.1.res F = .finite w ∧ BoundsAt p w E G h

variable {w : FPlace F} {E G : Seam} {h : ℝ}

/-- Subgroup criterion. -/
lemma subgroup {d : ℤ} {φ : F.G} (m : φ ∈ w.frobCoset ℚ d)
    {H : Subgroup F.G} (le : H ≤ w.inertiaOver ℚ)
    (thick : ∀ ψ, φ⁻¹ * ψ ∈ H → ∀ x y : TimeAxis, 0 < E x →
      y.t = x.t + d * log p → F.res y.g = ψ * F.res x.g →
        Guard.index w / (Nat.card H : ℝ) * h / log p +
          (p : ℝ)^(-d) * (E x + Guard.index w / (Nat.card H : ℝ) * h / log p) ≤ G y) :
    BoundsAt p w E G h := by
  classical
  let a := (Nat.card H : ℝ)⁻¹
  let f (i σ : F.G) := if i⁻¹ * σ ∈ H then a else 0
  have pos (i σ) (s : 0 < f i σ) : i⁻¹ * σ ∈ H := by
    by_contra k; simp [f,k] at s
  have weight {i d} (hi : i ∈ w.frobCoset ℚ d) : Weight w d (f i) := by
    constructor
    · intro σ; unfold f; split
      · unfold a; positivity
      · exact le_rfl
    · intro σ hp
      exact (w.mem_frobCoset_iff ℚ hi).mpr (le (pos i σ hp))
    rw [← Equiv.sum_comp (Equiv.mulLeft i)]
    simp only [Equiv.coe_mulLeft, f,inv_mul_cancel_left]
    rw [← Finset.sum_filter, Finset.sum_subtype (F := inferInstanceAs (Fintype H))
      (p := (· ∈ H)) _ (by simp)]
    simp [a,Nat.card_eq_fintype_card]

  refine ⟨d,f 1,f φ,weight (by simp),weight m,fun σ τ s t => ?_⟩
  simp only [f, _root_.ite_eq_left (pos _ _ s), _root_.ite_eq_left (pos _ _ t)]
  rw [show (Guard.index w : ℝ) * h / log p * a =
    Guard.index w / (Nat.card H : ℝ) * h / log p by unfold a; ring]
  refine thick _ ?_
  rw [← mul_assoc]
  exact H.mul_mem (pos _ _ t) (H.inv_mem (by simpa using pos _ _ s))

/-- Prescribe a single lift of Frobenius. -/
lemma point_mass {d : ℤ} {φ : F.G} (m : φ ∈ w.frobCoset ℚ d)
    (thick : ∀ x y : TimeAxis, 0 < E x → y.t = x.t + d * log p →
      F.res y.g = φ * F.res x.g →
        Guard.index w * h / log p +
          (p : ℝ)^(-d) * (E x + Guard.index w * h / log p) ≤ G y) :
    BoundsAt p w E G h := by
  apply subgroup m bot_le
  simpa [inv_mul_eq_one] using thick

/-- Allow any lift. -/
lemma full_coset (d : ℤ)
    (thick : ∀ ψ ∈ w.frobCoset ℚ d, ∀ x y : TimeAxis, 0 < E x →
      y.t = x.t + d * log p → F.res y.g = ψ * F.res x.g →
        h / log p + (p : ℝ)^(-d) * (E x + h / log p) ≤ G y) :
    BoundsAt p w E G h := by
  apply subgroup (w.frob_mem_frobCoset ℚ d) le_rfl
  unfold Guard.index
  rw [div_self (by exact_mod_cast Nat.card_pos.ne'),one_mul]
  exact thick

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Incidence
