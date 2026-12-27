module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.LineLoc

/-!
# Base change of global sections

Along a free extension, decompose a section upstairs into coefficients with
respect to a basis of the extension. This is purely functor of points. The
coefficients form a family of sections downstairs with pointwise finite
support. Consequently if the global sections downstairs are an artinian
module (e.g. finite-dimensional), then global sections commute with the
extension.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.LineBundle
open Module TensorProduct
section
variable {R S A B C : Type} [CommRing R] [CommRing S] [CommRing A] [CommRing B] [CommRing C]
variable [Algebra R S] {X : Sch R} {L : LineBundle X}

namespace Coeff
variable {ι : Type*} (b : Basis ι R S)
variable {f : R →+* A} {g : R →+* B}

/-- The coefficient of each basis element, evaluated at the given point. -/
def IsAt (s : (L.bc (algebraMap R S)).Section) (x : X.pt f) (c : ι →₀ L.fiber x) : Prop :=
  ∀ ⦃C : Type⦄ [CommRing C] (r : S →+* C) (i : A →+* C)
    (h : i.comp f = r.comp (algebraMap R S))
    (y : (X.bc (algebraMap R S)).pt r) (e : X.map i h x = y),
    s.app y = c.sum fun j z => r (b j) • L.map i h e z

theorem IsAt.map {s : (L.bc (algebraMap R S)).Section} {x : X.pt f} {c : ι →₀ L.fiber x}
    (hc : IsAt b s x c)
    (k : A →+* B) (hk : k.comp f = g) {z : X.pt g} (ez : X.map k hk x = z) :
    IsAt b s z (c.mapRange (L.map k hk ez) (map_zero _)) := by
  intro C _ r i h y e
  rw [Finsupp.sum_mapRange_index (by simp)]
  simpa only [L.map_map] using hc r (i.comp k) (ringHom_triangle hk h) y (point_triangle ez e)

open Algebra.TensorProduct in
theorem existsUnique (s : (L.bc (algebraMap R S)).Section) (x : X.pt f) :
    ∃! c, IsAt b s x c := by
  classical
  let := f.toAlgebra
  let r := (includeRight : S →ₐ[R] A ⊗[R] S).toRingHom
  let i := algebraMap A (A ⊗[R] S)
  have h : i.comp f = r.comp (algebraMap R S) := by
    ext t
    exact ((includeLeft : A →ₐ[R] A ⊗[R] S).commutes t).trans
      ((includeRight : S →ₐ[R] A ⊗[R] S).commutes t).symm
  let y : (X.bc (algebraMap R S)).pt r := X.map i h x
  let E := (L.map i h (x := x) rfl).baseEquiv
  let F := (equivFinsuppOfBasisLeft (N := L.fiber x) (b.baseChange A)).symm
  have EF (c : ι →₀ L.fiber x) :
      E (F c) = c.sum fun j z => r (b j) • L.map i h rfl z := by
    simp [E, F, Finsupp.sum]
    rfl
  obtain ⟨u, hu⟩ := E.surjective (s.app y)
  obtain ⟨c, rfl⟩ := F.surjective u
  refine ⟨c, ?_, fun c' hc' => F.injective (E.injective ?_)⟩
  · intro C _ r' i' h' y' e'
    have : ∃ k : A ⊗[R] S →+* C, k.comp r = r' ∧ k.comp i = i' := by
      let := (i'.comp f).toAlgebra
      let a : A →ₐ[R] C := ⟨i', fun _ => rfl⟩
      let d : S →ₐ[R] C := ⟨r', fun t => congr($h'.symm t)⟩
      refine ⟨(Algebra.TensorProduct.lift a d (fun _ _ => Commute.all ..)).toRingHom, ?_, ?_⟩
      · ext; simp [r, d]
      · ext t
        change Algebra.TensorProduct.lift a d (fun _ _ => Commute.all ..) (t ⊗ₜ[R] 1) = _
        simp [a]
    obtain ⟨k, rfl, rfl⟩ := this
    have ey : X.map k rfl y = y' := (X.map_map ..).trans e'
    have en : L.map k rfl ey (s.app y) = s.app y' := s.naturality k rfl ey
    rw [← en, ← hu, EF]
    simp [Finsupp.sum]
    apply Finset.sum_congr rfl
    intro j _
    exact congrArg (k (r (b j)) • ·) (L.map_map i h rfl k rfl ey (c j))
  · rw [hu, EF]
    exact (hc' r i h y rfl).symm

variable (s : (L.bc (algebraMap R S)).Section)

def atPoint (x : X.pt f) : ι →₀ L.fiber x := (existsUnique b s x).exists.choose

theorem isAt (x : X.pt f) : IsAt b s x (atPoint b s x) := (existsUnique b s x).exists.choose_spec

def coeff (j : ι) : L.Section where
  app x := atPoint b s x j
  naturality i h e :=
    DFunLike.congr_fun ((existsUnique b s _).unique ((isAt b s _).map b i h e) (isAt b s _)) j

theorem reconstruct (t : Finset ι) (hs : Function.support (coeff b s) ⊆ t) :
    s = ∑ j ∈ t, b j • (coeff b s j).bc _ := by
  ext A _ r x
  change _ = ((L.bc _).evalSection x) _
  rw [isAt b s x r (.id A) rfl x (X.map_id x)]
  have hx : (atPoint b s x).support ⊆ t := by
    intro j hj; apply hs
    intro hz
    exact (Finsupp.mem_support_iff.mp hj) (congr((Section.app $hz) x))
  rw [Finsupp.sum_of_support_subset _ hx _ (by simp), map_sum]
  simp
  rfl

theorem finite [IsArtinian R L.Section] : (Function.support (coeff b s)).Finite := by
  suffices ∀ N : Submodule R L.Section,
    {j | coeff b s j ≠ 0 ∧ coeff b s j ∈ N}.Finite by
      exact (this ⊤).subset (fun j hj => ⟨hj, True.intro⟩)
  apply IsArtinian.induction
  intro N ih
  by_cases hz : ∀ j, coeff b s j ∈ N → coeff b s j = 0
  · exact Set.finite_empty.subset (fun j hj => hj.1 (hz j hj.2))
  push Not at hz
  obtain ⟨j, hj, hj'⟩ := hz
  have hj'' := mt Section.ext hj'
  push Not at hj''
  obtain ⟨A, _, f, x, hx⟩ := hj''
  let M := LinearMap.ker (L.evalSection x)
  have lt : N ⊓ M < N := lt_of_le_not_ge inf_le_left (fun le => hx (le hj).2)
  refine ((ih _ lt).union (atPoint b s x).support.finite_toSet).subset ?_
  rintro k ⟨hk, hk'⟩
  by_cases h : coeff b s k ∈ M
  · exact Or.inl ⟨hk,hk',h⟩
  · exact Or.inr (Finsupp.mem_support_iff.mpr h)

theorem unique (c : ι →₀ L.Section)
    (h : (c.sum fun j z => b j • z.bc (algebraMap R S)) = 0) : c = 0 := by
  ext j A _ f x
  have H : c.mapRange (L.evalSection x) (map_zero _) = 0 := by
    refine (existsUnique b (0 : (L.bc _).Section) x).unique ?_ ?_
    · intro C _ r i hi y e
      rw [Finsupp.sum_mapRange_index (by simp), ← h]
      change (L.bc _).evalSection y _ = _
      rw [Finsupp.sum, Finsupp.sum, map_sum]
      apply Finset.sum_congr rfl
      intro k _
      change _ = _ • L.map i hi e ((c k).app x)
      rw [Section.naturality]
      rfl
    · intro C _ r i hi y e; simp
  exact DFunLike.congr_fun H j

end Coeff

variable (L S)

theorem exists_linear :
    ∃ F : S ⊗[R] L.Section →ₗ[S] (L.bc (algebraMap R S)).Section,
      ∀ s z, F (s ⊗ₜ[R] z) = s • z.bc _ := by
  let := Module.compHom (L.bc (algebraMap R S)).Section (algebraMap R S)
  let : IsScalarTower R S (L.bc (algebraMap R S)).Section := ⟨fun r s z =>
    (congrArg (· • z) (Algebra.smul_def r s)).trans (mul_smul _ _ _)⟩
  let f : L.Section →ₗ[R] (L.bc (algebraMap R S)).Section :=
    { L.bcSection (algebraMap R S) with map_smul' := fun _ _ => rfl }
  exact ⟨f.liftBaseChange S, f.liftBaseChange_tmul S⟩

def bcLinear : S ⊗[R] L.Section →ₗ[S] (L.bc (algebraMap R S)).Section :=
  (L.exists_linear S).choose

@[simp] theorem bcLinear_tmul (s : S) (z : L.Section) :
    L.bcLinear S (s ⊗ₜ[R] z) = s • z.bc _ :=
  (L.exists_linear S).choose_spec _ _

variable [Module.Free R S]

theorem bcLinear_injective : Function.Injective (L.bcLinear S) := by
  rw [injective_iff_map_eq_zero]
  let b := Module.Free.chooseBasis R S
  intro x hx
  obtain ⟨c,rfl⟩ := TensorProduct.eq_repr_basis_left b x
  rw [Coeff.unique b c (by simpa [Finsupp.sum] using hx)]
  simp

theorem bcLinear_surjective [IsArtinian R L.Section] : Function.Surjective (L.bcLinear S) := by
  intro s
  let b := Module.Free.chooseBasis R S
  let t := (Coeff.finite b s).toFinset
  exact ⟨∑ j ∈ t, b j ⊗ₜ[R] Coeff.coeff b s j, by
    simpa only [map_sum, bcLinear_tmul] using
      (Coeff.reconstruct b s t (by simp [t])).symm⟩

def bcEquiv [IsArtinian R L.Section] :
    S ⊗[R] L.Section ≃ₗ[S] (L.bc (algebraMap R S)).Section :=
  LinearEquiv.ofBijective _ ⟨L.bcLinear_injective S, L.bcLinear_surjective S⟩

@[simp] theorem bcEquiv_tmul [IsArtinian R L.Section] (s : S) (z : L.Section) :
    L.bcEquiv S (s ⊗ₜ[R] z) = s • z.bc _ :=
  L.bcLinear_tmul S _ _

-- API specialized to ring maps out of fields
end
variable {K S : Type} [Field K] [CommRing S] {X : Sch K} (L : LineBundle X)
variable (f : K →+* S) {ι : Type*}

theorem linearIndependent_bc_basis (b : Basis ι K L.Section) :
    LinearIndependent S (fun i => (b i).bc f) := by
  let := f.toAlgebra
  have e : (fun i => (b i).bc f) = L.bcLinear S ∘ b.baseChange S := by
    funext i; simp; rfl
  rw [e, (L.bcLinear S).linearIndependent_iff
    (LinearMap.ker_eq_bot.mpr (L.bcLinear_injective S))]
  exact (b.baseChange S).linearIndependent

theorem linearIndependent_bc {v : ι → L.Section} (h : LinearIndependent K v) :
    LinearIndependent S (fun i => (v i).bc f) := by
  have hs : LinearIndepOn K id (Set.range v) := h.linearIndepOn_id
  simpa only [Function.comp_def, Basis.extend_apply_self] using
    (L.linearIndependent_bc_basis f (Basis.extend hs)).comp
      (fun i => ⟨v i, hs.subset_extend _ ⟨i,rfl⟩⟩)
      (fun i j e => h.injective (congrArg Subtype.val e))

theorem linearIndependent_of_bc [Nontrivial S] {v : ι → L.Section}
    (h : LinearIndependent S (fun i => (v i).bc f)) :
    LinearIndependent K v := by
  rw [linearIndependent_iff'] at *
  intro t g htg
  have ht := congrArg (L.bcSection f) htg
  rw [map_sum, map_zero] at ht
  simp only [LinearMap.map_smulₛₗ] at ht
  exact fun i hi => (map_eq_zero f).mp (h _ _ ht i hi)

theorem bcSection_injective' [Nontrivial S] :
    Function.Injective (L.bcSection f) := by
  rw [injective_iff_map_eq_zero]
  intro s hs
  by_contra h
  exact (L.linearIndependent_bc f (v := fun _ : Unit => s)
    (linearIndependent_unique_iff.mpr h)).ne_zero () hs

theorem finite_of_bc [Nontrivial S] [Module.Finite S (L.bc f).Section] :
    Module.Finite K L.Section := by
  have := (L.linearIndependent_bc_basis f (Module.Free.chooseBasis K L.Section)).finite
  exact Module.Finite.of_basis (Module.Free.chooseBasis K L.Section)

variable [Module.Finite K L.Section]

def bcBasis (b : Basis ι K L.Section) : Basis ι S (L.bc f).Section :=
  letI := f.toAlgebra
  (b.baseChange S).map (L.bcEquiv S)

@[simp] theorem bcBasis_apply (b : Basis ι K L.Section) (i : ι) :
    L.bcBasis f b i = (b i).bc f := by
  let := f.toAlgebra
  change ((b.baseChange S).map (L.bcEquiv S)) i = _
  simp
  rfl

@[simp] theorem bcBasis_repr (b : Basis ι K L.Section) (s : L.Section) (i : ι) :
    (L.bcBasis f b).repr (s.bc f) i = f (b.repr s i) := by
  let := f.toAlgebra
  have hs : (L.bcEquiv S).symm (s.bc f) = 1 ⊗ₜ[K] s := by
    apply (L.bcEquiv S).injective
    rw [LinearEquiv.apply_symm_apply, bcEquiv_tmul, one_smul]
    rfl
  change (b.baseChange S).repr ((L.bcEquiv S).symm (s.bc f)) i = _
  rw [hs, Basis.baseChange_repr_tmul, Algebra.smul_def, mul_one]
  rfl

theorem finite_bc : Module.Finite S (L.bc f).Section :=
  Module.Finite.of_basis (L.bcBasis f (Module.finBasis K L.Section))

theorem finrank_bc' [Nontrivial S] :
    finrank S (L.bc f).Section = finrank K L.Section := by
  rw [finrank_eq_card_basis (L.bcBasis f (Module.finBasis K L.Section)), Fintype.card_fin]

theorem span_bc' :
    Submodule.span S (Set.range (L.bcSection f)) = ⊤ := by
  rw [eq_top_iff, ← (L.bcBasis f (Module.finBasis K L.Section)).span_eq]
  apply Submodule.span_mono
  rintro _ ⟨i,rfl⟩
  rw [bcBasis_apply]
  exact ⟨_,rfl⟩

theorem exists_basis_of_bc [Nontrivial S]
    (b : Basis ι S (L.bc f).Section) (h : ∀ i, ∃ z : L.Section, z.bc f = b i) :
    ∃ b₀ : Basis ι K L.Section, L.bcBasis f b₀ = b := by
  choose v hv using h
  have hi : LinearIndependent K v := L.linearIndependent_of_bc f
    (by rw [funext hv]; exact b.linearIndependent)
  have := hi.finite
  let := Fintype.ofFinite ι
  have hs : Submodule.span K (Set.range v) = ⊤ := by
    apply Submodule.eq_top_of_finrank_eq
    rw [finrank_span_eq_card hi, ← L.finrank_bc' f, finrank_eq_card_basis b]
  refine ⟨Basis.mk hi (ge_of_eq hs), ?_⟩
  ext i : 1
  simp [hv]

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.LineBundle
