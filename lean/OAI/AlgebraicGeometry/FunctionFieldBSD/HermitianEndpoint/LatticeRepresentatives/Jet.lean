module

public import OAI.NumberTheory.Transcendence.Geo.Proj.General
import OAI.NumberTheory.Transcendence.PeriodRelations.Groebner.BaseChange
public import OAI.AlgebraicGeometry.FunctionFieldBSD.CoherentSheaves.Dual
public import OAI.AlgebraicGeometry.FunctionFieldBSD.HermitianEndpoint.JacobianSampling.Hit
import OAI.AlgebraicGeometry.FunctionFieldBSD.CoherentSheaves.Frame
import OAI.AlgebraicGeometry.FunctionFieldBSD.CoherentSheaves.IHomDual
import OAI.AlgebraicGeometry.FunctionFieldBSD.CoherentSheaves.DualVB
public import Mathlib.AlgebraicGeometry.Morphisms.ClosedImmersion
import OAI.NumberTheory.Transcendence.Geo.ModSh.PushTop
public import OAI.AlgebraicGeometry.FunctionFieldBSD.CoherentSheaves.IterExt
public import OAI.AlgebraicGeometry.FunctionFieldBSD.CoherentSheaves.Generated
public import OAI.AlgebraicGeometry.FunctionFieldBSD.CoherentSheaves.Module
import OAI.AlgebraicGeometry.FunctionFieldBSD.CoherentSheaves.OfEquiv
public import OAI.AlgebraicGeometry.FunctionFieldBSD.HermitianEndpoint.PathLayers
import OAI.AlgebraicGeometry.FunctionFieldBSD.CoherentSheaves.PushRank
import OAI.AlgebraicGeometry.FunctionFieldBSD.RelativeFrobenius.Smooth
import OAI.NumberTheory.Transcendence.Geo.Smooth.Rdim

/-!
# Generic local invertibility over arbitrary residue fields
-/

@[expose] public section
noncomputable section

open _root_.AlgebraicGeometry CategoryTheory OAI.NumberTheory.Transcendence Function

namespace AlgebraicGeometry

open Filter MvPolynomial
open OAI.NumberTheory.Transcendence.PeriodRelations.Groebner
variable {ι k K : Type} [Field k] [Field K]

lemma tendsto_generalCoefficients (f : k →+* K) :
    Tendsto (fun x ↦ f ∘ x) (generalCoefficients ι k) (generalCoefficients ι K) := by
  let := f.toAlgebra
  intro s h
  obtain ⟨p, hp, h⟩ := eventually_generalCoefficients.mp h
  obtain ⟨d, hd⟩ : ∃ d, p.coeff d ≠ 0 := by
    contrapose! hp
    ext; simp [hp]
  obtain ⟨l, hl⟩ := Module.Projective.exists_dual_eq_one k hd
  have hq : project l p ≠ 0 := by
    intro e
    have := congrArg (coeff d) e
    simp [hl] at this
  change ∀ᶠ x in generalCoefficients ι k, s (algebraMap k K ∘ x)
  filter_upwards [eventually_eval_ne_zero hq] with x hx
  apply h
  have E (q : MvPolynomial ι K) :
      l (MvPolynomial.eval (algebraMap k K ∘ x) q) = MvPolynomial.eval x (project l q) := by
    induction q using MvPolynomial.induction_on with
    | C => simp
    | add a b ha hb => simp [ha, hb]
    | mul_X a i ha =>
      rw [mul_comm, map_mul, eval_X, comp_apply, ← Algebra.smul_def, map_smul, ha,
        ← map_X (algebraMap k K), project_mul, map_mul, eval_X, smul_eq_mul]
  contrapose! hx
  rw [← E, hx, map_zero]

variable {R : Type} [CommRing R] [IsLocalRing R]
open IsLocalRing
lemma eventually_isUnit_eval (f : k →+* R) {p : MvPolynomial ι R}
    {x : ι → R} (h : IsUnit (MvPolynomial.eval x p)) :
    ∀ᶠ y in generalCoefficients ι k, IsUnit (MvPolynomial.eval (f ∘ y) p) := by
  rw [← isUnit_map_iff (residue R), map_eval, isUnit_iff_ne_zero] at h
  have ne : MvPolynomial.map (residue R) p ≠ 0 :=
    fun e ↦ h (by rw [e, map_zero])
  filter_upwards [(tendsto_generalCoefficients ((residue R).comp f)).eventually
    (eventually_eval_ne_zero ne)] with y hy
  rw [← isUnit_map_iff (residue R), map_eval, isUnit_iff_ne_zero]
  exact hy

variable [Fintype ι] {n : Type} [Fintype n] [DecidableEq n]

lemma eventually_det (f : k →+* R) {A : ι → Matrix n n R}
    {x : ι → R} (h : IsUnit (∑ i, x i • A i).det) :
    ∀ᶠ y in generalCoefficients ι k, IsUnit (∑ i, f (y i) • A i).det := by
  let P : Matrix n n (MvPolynomial ι R) :=
    Matrix.of fun a b ↦ ∑ i, X i * C (A i a b)
  have e (z : ι → R) : MvPolynomial.eval z P.det = (∑ i, z i • A i).det := by
    rw [RingHom.map_det]; congr 1
    ext
    simp [P, Matrix.sum_apply]
  rw [← e] at h
  filter_upwards [eventually_isUnit_eval f h] with y hy
  rw [e] at hy
  exact hy

lemma eventually_bijective (f : k →+* R) {M N : Type}
    [AddCommGroup M] [Module R M] [Module.Finite R M] [Module.Free R M]
    [AddCommGroup N] [Module R N] {A : ι → M →ₗ[R] N}
    {x : ι → R} (h : Bijective (∑ i, x i • A i : M →ₗ[R] N)) :
    ∀ᶠ y in generalCoefficients ι k, Bijective (∑ i, f (y i) • A i : M →ₗ[R] N) := by
  let u := (LinearEquiv.ofBijective _ h).symm
  let l : (M →ₗ[R] N) ≃ₗ[R] Module.End R M := (LinearEquiv.refl R M).arrowCongr u
  let m := LinearMap.toMatrixAlgEquiv (Module.finBasis R M)
  have iff (z : ι → R) :
      Bijective (∑ i, z i • A i : M →ₗ[R] N) ↔
        IsUnit (∑ i, z i • m (l (A i))).det := by
    simp_rw [← map_smul, ← map_sum, ← Matrix.isUnit_iff_isUnit_det,
      isUnit_map_iff, Module.End.isUnit_iff]
    exact (u.bijective.of_comp_iff' _).symm
  filter_upwards [eventually_det f ((iff x).mp h)] with y hy
  exact (iff _).mpr hy

end AlgebraicGeometry
end
end

/-!
# Hitting from generated Hom
-/

@[expose] public section
noncomputable section

open _root_.AlgebraicGeometry CategoryTheory OAI.NumberTheory.Transcendence Function

namespace OAI.AlgebraicGeometry.FunctionFieldBSD.Endpoint

open ModSh Filter
variable {k : Type} [Field k] [Infinite k] {ι : Type} [Finite ι]
    {X : Scheme.{0}} {M N : X.Mod} {n : ℕ}

lemma hit_generated (π : X ⟶ Sp k) (b : ι → X)
    (hM : M.VBOfRank n) (hN : N.VBOfRank n)
    (gen : (M.dual.tensor N).Generated) :
    Hit b M N := by
  let E := hM.fp.ihom N
  let e := hM.vb.dualTensorEquiv N
  obtain ⟨f, hf⟩ := (gen.of_equiv e).frame ((hM.dual.tensor hN).of_equiv e)
    π (Set.finite_range b)
  let A (j) : E.Raw := fun x ↦ f x (Finsupp.single j 1)
  have key (x) (hx : x ∈ Set.range b) :
      ∀ᶠ y in generalCoefficients (Fin (n*n)) k,
        Bijective (∑ j, π.spStalk x (y j) • A j x : M x →ₗ[X.𝒪 x] N x) := by
    have := (hM.vb x).free
    have := (hM.vb x).finite
    let g := (hM x).exists_basis.some.repr.trans (hN x).exists_basis.some.repr.symm
    obtain ⟨z, hz⟩ := (hf x hx).surjective g.toLinearMap
    change Fin (n*n) →₀ _ at z
    have : IsLocalRing (X.𝒪 x) := inferInstanceAs (IsLocalRing (X.Os x))
    apply eventually_bijective _ (x:=z)
    have : (∑ j, z j • A j x : E x) = g.toLinearMap := by
      simp only [A, ← map_smul, Finsupp.smul_single, smul_eq_mul, mul_one,
        ← map_sum, Finsupp.univ_sum_single]
      exact hz
    rw [this]
    exact g.bijective
  obtain ⟨y, hy⟩ := (eventually_all.mpr (fun i ↦ key _ ⟨i, rfl⟩)).exists
  let u : E.Raw := ∑ j, fun x ↦ π.spStalk x (y j) • A j x
  have hu : M.HomRegOn N Set.univ u := by
    intro x _
    apply hM.fp.regAt_ihom_iff.mp
    apply Sheets.regAt_sum
    intro j _
    exact Sheets.RegAt.smul (π.regAt_spCoord (y j) x).to𝒪 ((f.homRegAt x).column j)
  refine ⟨hu.hom, fun i ↦ ?_⟩
  change Bijective (u (b i) : M _ →ₗ[X.𝒪 _] N _)
  rw [show u (b i) = _ from Finset.sum_apply ..]
  exact hy i

lemma hit_copies (π : X ⟶ Sp k) (b : ι → X) {m}
    (hM : M.VBOfRank m) (hN : N.VBOfRank n)
    (gen : (M.dual.tensor N).Generated) :
    Hit b (pi fun _ : Fin n ↦ M) (pi fun _ : Fin m ↦ N) := by
  apply hit_generated π b (VBOfRank.pi (fun _ ↦ hM))
  · simpa [Nat.mul_comm] using VBOfRank.pi (fun _ : Fin m ↦ hN)
  · have step {U V : X.Mod} (h : (U.tensor V).Generated) (t) :
        ((pi fun _ : Fin t ↦ V).tensor U).Generated :=
      (h.tensor (X.𝒪.generated_free _)).of_equiv
        ((tensorFree ..).trans ((tensorPi ..).symm.trans (tensorComm ..)))
    exact (step (step gen m) n).of_equiv
      ((piDual fun _ ↦ hM.fp).symm.tensor (.refl _))

end OAI.AlgebraicGeometry.FunctionFieldBSD.Endpoint
end
end

/-!
# Ascent of generation along filtrations
-/

@[expose] public section
noncomputable section

open _root_.AlgebraicGeometry CategoryTheory OAI.NumberTheory.Transcendence Function

namespace OAI.NumberTheory.Transcendence.ModSh

variable {X Y : Scheme.{0}} {L M N : X.Mod}
lemma ShortExact.generated_middle {i : L.Hom M} {p : M.Hom N} (s : ShortExact i p)
    (a : L.Generated) (b : N.Generated) (v : L.Acyclic) :
    M.Generated := by
  rw [generated_iff_sections] at *
  intro x
  set W := Submodule.span (X.𝒪 x) (Set.range fun s : M.Sections => s x ())
  have l : ⊤ ≤ W.comap (i x) := by
    rw [← a x, Submodule.span_le]
    rintro _ ⟨t, rfl⟩
    exact Submodule.subset_span ⟨i.sections t, rfl⟩
  have r : ⊤ ≤ W.map (p x) := by
    rw [← b x, Submodule.span_le]
    rintro _ ⟨t, rfl⟩
    obtain ⟨t, rfl⟩ := s.surjective_sections v t
    exact ⟨_, Submodule.subset_span ⟨t, rfl⟩, rfl⟩
  apply top_unique
  intro m _
  obtain ⟨w, hw, e⟩ := r (show p x m ∈ ⊤ from trivial)
  obtain ⟨u, h⟩ := (s.exact x (m-w)).mp (by rw [map_sub, e, sub_self])
  exact (W.sub_mem_iff_left hw).mp (h ▸ l (show u ∈ ⊤ from trivial))

lemma IterExt.generated_acyclic {n} (s : IterExt L n M) (g : L.Generated) (a : L.Acyclic) :
    M.Generated ∧ M.Acyclic := by
  induction s with
  | one e => exact ⟨g.of_equiv e, a.of_equiv e⟩
  | add s _ _ i j => exact ⟨s.generated_middle i.1 j.1 i.2, s.acyclic_mid i.2 j.2⟩

lemma Generated.fwd_closed (h : M.Generated) (f : X ⟶ Y) [IsClosedImmersion f] :
    (M.fwd f).Generated := by
  let u := M.counit f
  obtain ⟨bij, zero⟩ := (u.isPush_iff_isClosedEmbedding f.isClosedEmbedding).mp (M.isPush_counit f)
  rw [generated_iff_sections] at *
  intro y
  by_cases hy : y ∈ Set.range f
  · obtain ⟨x, rfl⟩ := hy
    have : RingHomSurjective (f.map𝒪 x) := ⟨f.stalkMap_surjective x⟩
    apply Submodule.map_injective_of_injective (bij x).injective
    apply le_antisymm (Submodule.map_mono le_top)
    apply le_trans le_top
    rw [← h x, Submodule.span_le]
    rintro _ ⟨s, rfl⟩
    obtain ⟨t, rfl⟩ := (M.isPush_counit f).bijective_sections.surjective s
    exact ⟨_, Submodule.subset_span ⟨t, rfl⟩, rfl⟩
  · have := zero y hy
    exact Subsingleton.elim _ _

end OAI.NumberTheory.Transcendence.ModSh
end
end

/-!
# Jet layers and rank
-/

@[expose] public section
noncomputable section

open _root_.AlgebraicGeometry CategoryTheory OAI.NumberTheory.Transcendence Function

namespace OAI.AlgebraicGeometry.FunctionFieldBSD.Panel.Path

variable {k : Type} [Field k] {d : ℕ} {P : Panel k d} (R : P.Path)
variable [Fact (ringChar k).Prime]
local notation "p" => ringChar k

open ModSh
variable {j : ℕ}

omit [Fact (ringChar k).Prime] in
lemma generated_jet {M : (R.Jet j).Mod} (v : M.VB) (hj : 0 < j)
    (g : (M.pb (R.closed hj)).Generated) (a : (M.pb (R.closed hj)).Acyclic) :
    M.Generated := by
  apply (IterExt.generated_acyclic
    ((v.powFlat_scalar R.powFlat_jet).iterExt hj (R.reg_jetT j) (R.hyp_closed hj))
    (g.fwd_closed _) ?_).1
  intro i hi
  have := a i hi
  exact ((isPush_counit _ _).bijective_H_closed (R.closed hj).isClosedEmbedding i).injective.subsingleton

lemma fwd_jet [IsAlgClosed k] [family : SmoothOfRelativeDimension 2 R.π]
    (q : ℕ) {r} {M : (R.Jet (j * p ^ q)).Mod} (h : M.VBOfRank r) :
    (M.fwd (R.jetFrob q j)).VBOfRank (r * (p ^ q) ^ 3) := by
  obtain ⟨_, d₂⟩ := Scheme.Hom.smoothOfRelativeDimension_iff_rdim.mp family
  obtain ⟨_, d₁⟩ := Scheme.Hom.smoothOfRelativeDimension_iff_rdim.mp R.smooth
  let f := R.π ≫ R.β
  have := f.iterateFrobenius_flat p (f.charP p) q
  have := f.iterateFrobenius_finite p (f.charP p) q
  have sq := (R.X.thickFrob_sq p (f.charP p) q R.reg_t j).flip
  have : Flat (R.jetFrob q j) := MorphismProperty.of_isPullback sq inferInstance
  have : IsFinite (R.jetFrob q j) := MorphismProperty.of_isPullback sq inferInstance
  have := LocallyOfFiniteType.isLocallyNoetherian (R.jetSp j)
  rw [Nat.mul_comm r]
  apply h.fwd
  intro y
  rw [Scheme.Hom.finrank_of_isPullback _ _ _ _ sq,
    f.iterateFrobenius_finrank, Scheme.Hom.rdim_comp, d₂, d₁]

end OAI.AlgebraicGeometry.FunctionFieldBSD.Panel.Path
end
end
