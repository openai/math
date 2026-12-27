module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Trace.SS
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Trace.Weak.Weak

/-!
# Representations with weak entries
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Trace

open _root_.OAI.NumberTheory.BirchSwinnertonDyer

open scoped Abelian RepNotation TensorProduct
open Function

variable (ℓ : Nat.Primes) [Algebra ℚ_[ℓ] ℂ] {G : Type} [Group G] [TopologicalSpace G]

def Soft (V : Rho G) : Prop :=
  ∀ x : V, ∀ f : V →ₗ[ℂ] ℂ, Weak ℓ (fun g => f (V.ρ g x))

namespace Soft

variable {ℓ} {V W : Rho G}

lemma of_surjective (h : Soft ℓ V) (i : V.ρ →ᵣ W.ρ) (hi : Surjective i) :
    Soft ℓ W := by
  intro y f
  obtain ⟨x, rfl⟩ := hi y
  exact (h x (f ∘ₗ i.toLinearMap)).congr fun g => congrArg f (i.comm g x)

lemma of_injective (h : Soft ℓ W) (i : V.ρ →ᵣ W.ρ) (hi : Injective i) :
    Soft ℓ V := by
  obtain ⟨q, hq⟩ := LinearMap.exists_leftInverse_of_injective i.toLinearMap
    (LinearMap.ker_eq_bot.mpr hi)
  intro x f
  refine (h (i x) (f ∘ₗ q)).congr fun g => ?_
  rw [← i.comm]
  exact congrArg f (DFunLike.congr_fun hq _)

lemma congr (h : Soft ℓ V) (e : V.Iso W) : Soft ℓ W := by
  obtain ⟨e⟩ := e
  exact h.of_surjective e.toIntertwiningMap (EquivLike.surjective e)

lemma pull {H : Type} [Group H] [TopologicalSpace H]
    (h : Soft ℓ V) (π : H →* G) (hπ : Continuous π) : Soft ℓ (V.pull π) :=
  fun x f => (h x f).comp hπ

lemma prod (h : Soft ℓ V) (h' : Soft ℓ W) : Soft ℓ (V.prod W) := by
  rintro ⟨x, y⟩ f
  refine ((h x (f ∘ₗ LinearMap.inl ..)).add (h' y (f ∘ₗ LinearMap.inr ..))).congr fun g => ?_
  simp only [LinearMap.comp_apply, ← map_add]
  exact congrArg f (Prod.ext (add_zero _) (zero_add _))

lemma twist [CompactSpace G] (h : Soft ℓ V) (χ : G →* ℂ) (hc : Weak ℓ χ) :
    Soft ℓ (V.twist χ) := by
  intro x f
  exact (hc.mul (h x f)).congr fun g => (map_smul f _ _).symm

lemma dual [ContinuousInv G] (h : Soft ℓ V) : Soft ℓ V.dual := by
  intro f g
  obtain ⟨x, rfl⟩ := (Module.evalEquiv ℂ V).surjective g
  exact (h x f).comp continuous_inv

lemma char (h : Soft ℓ V) : Weak ℓ V.char := by
  let b := Module.finBasis ℂ V
  refine (Weak.sum (s := Finset.univ) (fun i _ => h (b i) (b.coord i))).congr fun g => ?_
  rw [Rho.char, Representation.character, LinearMap.trace_eq_matrix_trace ℂ b]
  simp [Matrix.trace, LinearMap.toMatrix_apply]

lemma tprod [CompactSpace G] (h : Soft ℓ V) (h' : Soft ℓ W) :
    Soft ℓ (V.tprod W) := by
  intro x f
  change V ⊗[ℂ] W at x
  change V ⊗[ℂ] W →ₗ[ℂ] ℂ at f
  induction x with
  | add _ _ hx hy =>
    simp only [map_add]; exact hx.add hy
  | tmul x y =>
    let b := Module.finBasis ℂ V
    refine (Weak.sum (s := Finset.univ) (fun i _ =>
      (h x (b.coord i)).mul (h' y (f ∘ₗ TensorProduct.mk ℂ _ _ (b i))))).congr fun g => ?_
    change ∑ i, b.repr (V.ρ g x) i • f (b i ⊗ₜ W.ρ g y) =
      f ((V.ρ.tprod W.ρ) g (x ⊗ₜ y))
    simp_rw [← map_smul f, ← map_sum, TensorProduct.smul_tmul', ← TensorProduct.sum_tmul,
      b.sum_repr]
    simp

end Soft

lemma soft_baseChange {E : Type} [AddCommGroup E] [Module ℚ_[ℓ] E] [Module.Finite ℚ_[ℓ] E]
    (ρ : Representation ℚ_[ℓ] G E)
    (h : ∀ x (f : E →ₗ[ℚ_[ℓ]] ℚ_[ℓ]), Continuous (fun g => f (ρ g x))) :
    Soft ℓ (Rho.of (ρ.baseChange ℂ)) := by
  intro x f
  change ℂ ⊗[ℚ_[ℓ]] E at x
  change ℂ ⊗[ℚ_[ℓ]] E →ₗ[ℂ] ℂ at f
  induction x with
  | add _ _ hx hy =>
    simp only [map_add]; exact hx.add hy
  | tmul a x =>
    intro l
    exact h x (l ∘ₗ f.restrictScalars ℚ_[ℓ] ∘ₗ TensorProduct.mk _ _ _ a)

variable {ℓ} {V : Rho G}

lemma Rho.Semisimple.soft [ContinuousMul G] (h : V.Semisimple) (hw : Weak ℓ V.char) :
    Soft ℓ V := by
  obtain ⟨s, q, hq⟩ := Representation.Coeff.recover V.ρ h
  intro x f
  let p := f ∘ₗ LinearMap.applyₗ x ∘ₗ q
  classical
  refine (Weak.sum (s := Finset.univ) (fun (i : s) _ =>
    (hw.comp (continuous_const.mul continuous_id' (f := fun _ => i.1))).mul_const
      (p (Pi.single i 1)))).congr fun g => ?_
  let t (i : s) := V.char (i * g)
  have he : ∑ i, t i • Pi.single i (1 : ℂ) = t := by ext; simp [Pi.single_apply]
  change ∑ i, t i • p (Pi.single i 1) = _
  simp_rw [← map_smul p, ← map_sum, he]
  exact congrArg f (DFunLike.congr_fun (hq g) x)

lemma Weak.soft_ss [ContinuousMul G] (hw : Weak ℓ V.char) : Soft ℓ V.ss :=
  V.semisimple_ss.soft (by rwa [V.char_ss_fun])

open Filter Topology

lemma Soft.isClosed_fixed (h : Soft ℓ V) (x : V) : IsClosed {g | V.ρ g x = x} := by
  let b := Module.finBasis ℂ V
  have he : {g | V.ρ g x = x} = ⋂ i, {g | b.coord i (V.ρ g x) = b.coord i x} := by
    ext g
    simp only [Set.mem_iInter, _root_.Set.mem_ofPred]
    exact ⟨fun e i => congrArg _ e, fun hh => b.repr.injective (Finsupp.ext hh)⟩
  rw [he]
  exact isClosed_iInter fun i => (h x (b.coord i)).isClosed_eq (Weak.const _)

lemma Soft.sub (h : Soft ℓ V) (P : Subrepresentation V.ρ) : Soft ℓ (V.sub P) :=
  h.of_injective P.subtype Subtype.val_injective

lemma Soft.quotient (h : Soft ℓ V) (P : Subrepresentation V.ρ) :
    Soft ℓ (V.quotient P) :=
  h.of_surjective _ (Rho.SES.sub P).surj

lemma Soft.ss [ContinuousMul G] (h : Soft ℓ V) : Soft ℓ V.ss :=
  h.char.soft_ss

variable (ℓ)

lemma Rho.Artin.soft [SeparatelyContinuousMul G] (h : V.Artin) : Soft ℓ V := by
  intro x f
  refine Weak.locally fun g => ⟨_, Weak.const (f (V.ρ g x)), ?_⟩
  have : ∀ᶠ y in 𝓝 g, g⁻¹ * y ∈ V.ρ.ker :=
    (IsOpen.preimage (continuous_const_mul _) h).mem_nhds
      (show g⁻¹ * g ∈ V.ρ.ker by rw [inv_mul_cancel]; exact V.ρ.ker.one_mem)
  filter_upwards [this] with y hy
  rw [← mul_inv_cancel_left g y, map_mul, (MonoidHom.mem_ker.mp hy), mul_one]


lemma soft_zero : Soft ℓ (Rho.zero G) := fun x f => Weak.const (f x)

lemma soft_triv : Soft ℓ (Rho.triv G) := fun x f => Weak.const (f x)

lemma soft_line (χ : G →* ℂ) (hχ : Weak ℓ χ) : Soft ℓ (Rho.line χ) := by
  intro x f
  exact (hχ.mul_const (f x)).congr fun g => (map_smul f (χ g) x).symm

lemma soft_iff_basis {ι : Type*} [Fintype ι] (b : Module.Basis ι ℂ V) :
    Soft ℓ V ↔ ∀ i j, Weak ℓ (fun g => b.coord i (V.ρ g (b j))) := by
  refine ⟨fun h i j => h _ _, fun h x f => ?_⟩
  have hb (j) : Weak ℓ (fun g => f (V.ρ g (b j))) := by
    refine (Weak.sum (s := Finset.univ) (fun i _ =>
      (h i j).mul_const (f (b i)))).congr fun g => ?_
    change ∑ i, b.repr _ i • f (b i) = _
    simp_rw [← map_smul f, ← map_sum, b.sum_repr]
  refine (Weak.sum (s := Finset.univ) (fun i _ =>
    (hb i).const_mul (b.repr x i))).congr fun g => ?_
  change ∑ i, b.repr x i • f (V.ρ g (b i)) = _
  simp_rw [← map_smul f, ← map_smul (V.ρ g), ← map_sum, b.sum_repr]

end OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Trace
