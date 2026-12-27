module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.CRep.Extend
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Shapiro
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.CRep.SES
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Prism

/-!
# Coinduction as left adjoint, trace, and permutation modules

For open embeddings into a compact group, coinduction is also left adjoint to restriction.
Here the trace is constructed via summation on permutation modules.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

namespace BSD.Common
open _root_.CategoryTheory CategoryTheory Topology

/-- The action is continuous when ι is given discrete topology. -/
class IsDiscreteAction (G ι : Type*) [TopologicalSpace G] [SMul G ι] : Prop where
  eventual (i : ι) (g : G) : ∀ᶠ g' in 𝓝 g, g' • i = g • i

namespace CRep

variable {R G H : Type} [CommRing R] [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [Group H] [TopologicalSpace H] (M : CRep R G)
    (φ : H →ₜ* G) (hφ : IsOpenEmbedding φ)

section Perm
variable (ι : Type) [MulAction G ι] [IsDiscreteAction G ι]

/-- Functions on a G-set with values in a representation. -/
abbrev perm : CRep R G :=
  of (W := ι → M) {
    toFun g := LinearMap.pi fun i => (M.ρ g).comp (LinearMap.proj (g⁻¹ • i))
    map_one' := by ext; simp
    map_mul' := by intros; ext; simp [mul_smul]
  } (continuous_pi fun i => continuous_ρ continuous_fst
    (continuous_iff_continuousAt.mpr fun p =>
      (((continuous_apply (p.1⁻¹ • i)).comp continuous_snd).continuousAt).congr (by
        filter_upwards [continuous_fst.inv.continuousAt.eventually
          (IsDiscreteAction.eventual i _)] with q h using congrArg q.2 h.symm)))

lemma perm_ρ (g : G) (x : ι → M) (i) : (M.perm ι).ρ g x i = M.ρ g (x (g⁻¹ • i)) := rfl

def permSum [Fintype ι] : M.perm ι ⟶ M where
  hom :=
    { toFun := fun x => ∑ i, x i
      map_add' := by intros; simp [Finset.sum_add_distrib]
      map_smul' := by intros; simp [Finset.smul_sum] }
  comm g x := (Equiv.sum_comp (MulAction.toPerm g⁻¹) (fun i => M.ρ g (x i))).trans
    (map_sum (M.ρ g) x _).symm
  cont := continuous_finsetSum _ fun _ _ => continuous_apply _

variable {ι}
variable (i : ι) (hi : MulAction.stabilizer G i = φ.range)

def permEval : (M.perm ι).res φ ⟶ M.res φ where
  hom := LinearMap.proj i
  comm h x := by
    have : (φ h)⁻¹ ∈ MulAction.stabilizer G i := hi.symm ▸ φ.range.inv_mem ⟨_, rfl⟩
    change M.ρ _ (x ((φ h)⁻¹ • i)) = M.ρ _ (x i)
    rw [show _ • i = _ from this]
  cont := continuous_apply i

variable [MulAction.IsPretransitive G ι]

def permBackMap : (M.res φ).coind φ hφ →ₗ[R] (ι → M) :=
  LinearMap.pi fun j =>
    let g := (MulAction.exists_smul_eq G i j).choose
    (M.ρ g).comp ((LinearMap.proj g⁻¹).comp (Submodule.subtype _))

omit [IsDiscreteAction G ι] in
include hi in
lemma permBackMap_apply (x) (g : G) :
    permBackMap M φ hφ i x (g • i) = M.ρ g (x.1 g⁻¹) := by
  let t := (MulAction.exists_smul_eq G i (g • i)).choose
  change M.ρ t (x.1 t⁻¹) = _
  have ht : t • i = g • i := (MulAction.exists_smul_eq G i _).choose_spec
  have ht' : t⁻¹ * g ∈ MulAction.stabilizer G i := by
    change _ • i = i
    rw [mul_smul, ← ht, inv_smul_smul]
  rw [hi] at ht'
  obtain ⟨h, hh⟩ := ht'
  have : x.1 t⁻¹ = M.ρ (t⁻¹ * g) (x.1 g⁻¹) := by
    have h1 : x.1 (φ h * g⁻¹) = M.ρ (φ h) (x.1 g⁻¹) := x.2 h g⁻¹
    change φ h = _ at hh
    simpa only [hh, mul_inv_cancel_right] using h1
  rw [this, ← Module.End.mul_apply, ← map_mul, mul_inv_cancel_left]

/-- Permutation modules for a transitive action are coinduced from the stabilizer. -/
def permCoind : M.perm ι ≅ (M.res φ).coind φ hφ where
  hom := coindLift φ hφ (permEval M φ i hi)
  inv :=
    { hom := permBackMap M φ hφ i
      comm a x := by
        ext j
        obtain ⟨g, rfl⟩ := MulAction.exists_smul_eq G i j
        rw [perm_ρ, ← mul_smul, permBackMap_apply M φ hφ i hi,
          permBackMap_apply M φ hφ i hi, mul_inv_rev, inv_inv,
          ← Module.End.mul_apply, ← map_mul, mul_inv_cancel_left]
        rfl
      cont := continuous_pi fun _ => continuous_ρ continuous_const
        ((continuous_apply _).comp continuous_subtype_val) }
  hom_inv_id := by
    ext x j
    obtain ⟨g, rfl⟩ := MulAction.exists_smul_eq G i j
    rw [comp_apply, id_apply]
    refine (permBackMap_apply M φ hφ i hi _ g).trans ?_
    change M.ρ g (M.ρ g⁻¹ (x (g⁻¹⁻¹ • i))) = _
    rw [inv_inv, ← Module.End.mul_apply, ← map_mul, mul_inv_cancel, map_one,
      Module.End.one_apply]
  inv_hom_id := by
    ext x g
    change M.ρ g (permBackMap M φ hφ i x (g⁻¹ • i)) = x.1 g
    rw [permBackMap_apply M φ hφ i hi, inv_inv, ← Module.End.mul_apply,
      ← map_mul, mul_inv_cancel, map_one, Module.End.one_apply]

lemma permCoind_hom_apply (x) (g) :
    ((M.permCoind φ hφ i hi).hom x).1 g = M.ρ g (x (g⁻¹ • i)) := rfl

lemma permCoind_inv_apply (x) (g : G) :
    (M.permCoind φ hφ i hi).inv x (g • i) = M.ρ g (x.1 g⁻¹) :=
  permBackMap_apply M φ hφ i hi x g

lemma permSum_unit [Fintype ι] (x : M) :
    permSum M ι ((M.permCoind φ hφ i hi).inv (coindUnit φ hφ (M.res φ) x)) = x := by
  let v := coindUnit φ hφ (M.res φ) x
  change ∑ j, (M.permCoind φ hφ i hi).inv v j = x
  rw [Fintype.sum_eq_single i]
  · have hv : v.1 1 = x := by simpa [v] using coindUnit_apply φ hφ (M.res φ) x 1
    simpa [hv] using permCoind_inv_apply M φ hφ i hi v 1
  · intro j hne
    obtain ⟨g, rfl⟩ := MulAction.exists_smul_eq G i j
    have h : g ∉ MulAction.stabilizer G i := hne
    rw [hi] at h
    have hv : v.1 g⁻¹ = 0 := coindUnit_apply_of_notMem φ hφ _ _ _
      (φ.range.inv_mem_iff.not.mpr h)
    rw [permCoind_inv_apply, hv, map_zero]

end Perm

/-- Diagonal into coinduced restriction. -/
def coindDiag : M ⟶ (M.res φ).coind φ hφ := coindLift φ hφ (𝟙 _)

lemma coindDiag_apply (x) (g) : (M.coindDiag φ hφ x).1 g = M.ρ g x := rfl

variable [CompactSpace G]

lemma exists_coindTrace :
    ∃ t : (M.res φ).coind φ hφ ⟶ M,
      coindUnit φ hφ (M.res φ) ≫ t.res φ = 𝟙 _ ∧
      M.coindDiag φ hφ ≫ t = φ.range.index • 𝟙 M := by
  have := φ.range.quotient_finite_of_isOpen hφ.isOpen_range
  have h : DiscreteTopology (G ⧸ φ.range) := QuotientGroup.discreteTopology hφ.isOpen_range
  have : IsDiscreteAction G (G ⧸ φ.range) := by
    constructor
    intro i g
    exact ((continuous_id.smul (continuous_const (y := i))).tendsto g)
      ((isOpen_discrete {g • i}).mem_nhds rfl)
  let := Fintype.ofFinite (G ⧸ φ.range)
  let i : G ⧸ φ.range := ↑(1 : G)
  have hi : MulAction.stabilizer G i = φ.range := MulAction.stabilizer_quotient _
  refine ⟨(M.permCoind φ hφ i hi).inv ≫ permSum M _, hom_ext fun x =>
    permSum_unit M φ hφ i hi x, hom_ext fun x => ?_⟩
  have he (j) : (M.permCoind φ hφ i hi).inv (M.coindDiag φ hφ x) j = x := by
    obtain ⟨g, rfl⟩ := MulAction.exists_smul_eq G i j
    rw [permCoind_inv_apply, coindDiag_apply, ← Module.End.mul_apply,
      ← map_mul, mul_inv_cancel, map_one, Module.End.one_apply]
  change ∑ j, (M.permCoind φ hφ i hi).inv (M.coindDiag φ hφ x) j = φ.range.index • x
  simp only [he, Subgroup.index, Nat.card_eq_fintype_card, Finset.sum_const, Finset.card_univ]

/-- Trace (counit for coinduction as left adjoint). -/
def coindTrace : (M.res φ).coind φ hφ ⟶ M := (exists_coindTrace M φ hφ).choose

@[reassoc]
lemma coindUnit_trace :
    coindUnit φ hφ (M.res φ) ≫ (M.coindTrace φ hφ).res φ = 𝟙 _ :=
  (exists_coindTrace M φ hφ).choose_spec.1

@[reassoc]
lemma coindDiag_trace :
    M.coindDiag φ hφ ≫ M.coindTrace φ hφ = φ.range.index • 𝟙 M :=
  (exists_coindTrace M φ hφ).choose_spec.2

variable {M} {N : CRep R G} {X Y : CRep R H}

omit [CompactSpace G] in
lemma coind_decompose {ι : Type} [Fintype ι] {t : ι → G}
    (ht : IsTransversal φ.toMonoidHom t) (x : X.coind φ hφ) :
    ∑ i, (X.coind φ hφ).ρ (t i)⁻¹ (coindUnit φ hφ X (x.1 (t i))) = x := by
  apply ht.injective X.ρ
  funext j
  rw [map_sum, Finset.sum_apply, Fintype.sum_eq_single j]
  · change (coindUnit φ hφ X (x.1 (t j))).1 (t j * (t j)⁻¹) = x.1 (t j)
    rw [mul_inv_cancel]
    simpa using coindUnit_apply φ hφ X (x.1 (t j)) 1
  · intro i hij
    have : t j * (t i)⁻¹ ∉ φ.toMonoidHom.range := by
      rintro ⟨h, hh⟩
      exact hij (ht.disjoint h i j (by rw [hh, inv_mul_cancel_right]))
    exact coindUnit_apply_of_notMem φ hφ X _ _ this

variable {φ hφ} in
lemma coind_desc_ext (u v : X.coind φ hφ ⟶ M)
    (h : coindUnit φ hφ X ≫ u.res φ = coindUnit φ hφ X ≫ v.res φ) : u = v := by
  have := φ.toMonoidHom.range.quotient_finite_of_isOpen hφ.isOpen_range
  let := Fintype.ofFinite (G ⧸ φ.toMonoidHom.range)
  refine hom_ext fun x => ?_
  rw [← coind_decompose φ hφ (.standard _) x, map_sum, map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [u.comm, v.comm]
  congr 1
  exact congrArg (fun f => f (x.1 i.out⁻¹)) h

omit [CompactSpace G] in
@[reassoc]
lemma coindUnit_naturality (f : X ⟶ Y) :
    coindUnit φ hφ X ≫ (f.coind φ hφ).res φ = f ≫ coindUnit φ hφ Y := by
  ext x g
  change f ((coindUnit φ hφ X x).1 g) = (coindUnit φ hφ Y (f x)).1 g
  by_cases h : g ∈ φ.toMonoidHom.range
  · obtain ⟨a, ha⟩ := h
    rw [← show φ a = g from ha, coindUnit_apply, coindUnit_apply, f.comm]
  · rw [coindUnit_apply_of_notMem φ hφ X x g h,
        coindUnit_apply_of_notMem φ hφ Y _ g h, map_zero]

/-- Extend an equivariant map by the left adjunction. -/
def coindDesc (f : X ⟶ M.res φ) : X.coind φ hφ ⟶ M :=
  f.coind φ hφ ≫ M.coindTrace φ hφ

@[reassoc]
lemma coindUnit_desc (f : X ⟶ M.res φ) :
    coindUnit φ hφ X ≫ (coindDesc φ hφ f).res φ = f := by
  change coindUnit φ hφ X ≫ (f.coind φ hφ).res φ ≫ (M.coindTrace φ hφ).res φ = f
  rw [coindUnit_naturality_assoc, coindUnit_trace, Category.comp_id]

def coindAdjLeft :
    (X.coind φ hφ ⟶ M) ≃ (X ⟶ M.res φ) where
  toFun f := coindUnit φ hφ X ≫ f.res φ
  invFun := coindDesc φ hφ
  left_inv _ := coind_desc_ext _ _ (coindUnit_desc φ hφ _)
  right_inv := coindUnit_desc φ hφ

@[reassoc]
lemma coindTrace_naturality (f : M ⟶ N) :
    (f.res φ).coind φ hφ ≫ N.coindTrace φ hφ = M.coindTrace φ hφ ≫ f := by
  apply coind_desc_ext
  refine (coindUnit_desc φ hφ (f.res φ)).trans ?_
  exact (Category.id_comp _).symm.trans (coindUnit_trace_assoc M φ hφ (f.res φ)).symm

variable (M)

lemma coindTrace_surjective : Function.Surjective (M.coindTrace φ hφ) :=
  fun x => ⟨_, congrArg (fun f => f x) (coindUnit_trace M φ hφ)⟩

/-- Compatibility with any permutation presentation. -/
@[reassoc]
lemma permCoind_trace {ι : Type} [MulAction G ι] [IsDiscreteAction G ι]
    [MulAction.IsPretransitive G ι] [Fintype ι] (i : ι) (hi : MulAction.stabilizer G i = φ.range) :
    (M.permCoind φ hφ i hi).hom ≫ M.coindTrace φ hφ = M.permSum ι := by
  rw [← Iso.eq_inv_comp]
  apply coind_desc_ext
  rw [coindUnit_trace]
  exact (hom_ext (permSum_unit M φ hφ i hi)).symm

end BSD.Common.CRep


/-!
# Corestriction and conjugation formulas

The cohomological corestriction map for continuous representations (compact
group and open subgroup) is defined by Shapiro and trace. We give the usual
formula corestriction-after-restriction = multiplication by index.
-/

namespace BSD.Common.CRep
open _root_.CategoryTheory CategoryTheory Topology _root_.HomologicalComplex HomologicalComplex

variable {R G H K : Type} [CommRing R]
    [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [Group H] [TopologicalSpace H] [IsTopologicalGroup H]
    [Group K] [TopologicalSpace K] [IsTopologicalGroup K]
    {M N : CRep R G} {X Y : CRep R H} {Z : CRep R K}
    (φ : H →ₜ* G)

section Map
variable (u : M.res φ ⟶ X)

lemma mapH_comp (ψ : K →ₜ* H) (v : X.res ψ ⟶ Z) (j : ℤ) :
    mapH (φ.comp ψ) (M := M) (u.res ψ ≫ v) j = mapH φ u j ≫ mapH ψ v j := by
  rw [mapH, map_comp, homologyMap_comp]

lemma mapH_id (j : ℤ) :
    mapH (ContinuousMonoidHom.id G) (M := M) (𝟙 M) j = 𝟙 _ := by
  rw [mapH, map_id, homologyMap_id]

lemma mapH_post (f : X ⟶ Y) (j : ℤ) :
    mapH φ (u ≫ f) j = mapH φ u j ≫ f.H j :=
  mapH_comp φ u (ContinuousMonoidHom.id H) f j

lemma mapH_pre (f : N ⟶ M) (j : ℤ) :
    mapH φ (f.res φ ≫ u) j = f.H j ≫ mapH φ u j :=
  mapH_comp (ContinuousMonoidHom.id G) (M := N) f φ u j

lemma restH_map (j : ℤ) : M.restH φ j ≫ u.H j = mapH φ u j :=
  (mapH_post φ (𝟙 _) u j).symm

lemma restH_comp (ψ : K →ₜ* H) (j : ℤ) :
    M.restH (φ.comp ψ) j = M.restH φ j ≫ (M.res φ).restH ψ j :=
  mapH_comp φ (𝟙 (M.res φ)) ψ (𝟙 _) j

lemma mapH_homogeneous (a : C(H, G)) (ha : ∀ x h, a (x * h) = a x * φ h) (j : ℤ) :
    mapH φ u j ≫ homologyMap X.homogeneousIso.hom j =
      homologyMap M.homogeneousIso.hom j ≫ homologyMap (ambientMap φ u a ha) j := by
  rw [(prismHomotopy (ι := .id G) (j := .id H) φ u ⟨φ, φ.continuous⟩ a φ.map_mul ha).homologyMap_eq]
  refine homologyMap_square ?_ _
  exact Nonneg.hom_ext Nonneg.isZero_neg fun _ =>
    ConcreteCategory.hom_ext _ _ fun f => homogenize_map φ u f

end Map

/-- Invariance under conjugation: the two restriction maps agree after
adjusting on coefficients. -/
lemma mapH_conjugate (ψ : H →ₜ* G) (g : G) (h : ∀ a, g * φ a = ψ a * g)
    (u : M.res φ ⟶ X) (v : M.res ψ ⟶ X) (hu : ∀ x, v (M.ρ g x) = u x) (j : ℤ) :
    mapH φ u j = mapH ψ v j := by
  let a : C(H,G) := ⟨_, ψ.continuous.mul (continuous_const (y := g))⟩
  have ha (x y) : a (x * y) = a x * φ y := by
    change ψ (x * y) * g = ψ x * g * φ y
    rw [map_mul, mul_assoc, mul_assoc, h]
  rw [← cancel_mono (homologyMap X.homogeneousIso.hom j), mapH_homogeneous φ u a ha,
    mapH_homogeneous ψ v ⟨ψ, ψ.continuous⟩ ψ.map_mul]
  congr 2
  refine Nonneg.hom_ext Nonneg.isZero_neg fun n => ConcreteCategory.hom_ext _ _ fun f => ?_
  ext x
  let F : M.Amb (.id G) n := f
  change u (F.1 (fun i => ψ (x i) * g)) = v (F.1 (ψ ∘ x))
  rw [← hu]
  have e : F.1 (fun i => ψ (x i) * g) = M.ρ g⁻¹ (F.1 (ψ ∘ x)) :=
    F.equivariance (ψ ∘ x) g
  rw [e, ← Module.End.mul_apply, ← map_mul, mul_inv_cancel, map_one, Module.End.one_apply]

variable (hφ : IsOpenEmbedding φ)

/-- Shapiro isomorphism on cohomology. -/
def shapiroH (X : CRep R H) (j : ℤ) :
    (X.coind φ hφ).H j ≅ X.H j :=
  asIso (homologyMap (shapiro φ hφ X) j)

lemma shapiroH_hom (j : ℤ) :
    (shapiroH φ hφ X j).hom = mapH φ (coindEval φ hφ X) j := rfl

@[reassoc]
lemma shapiroH_naturality (f : X ⟶ Y) (j : ℤ) :
    (f.coind φ hφ).H j ≫ (shapiroH φ hφ Y j).hom =
      (shapiroH φ hφ X j).hom ≫ f.H j :=
  homologyMap_square (shapiro_naturality φ hφ f) j

@[reassoc]
lemma coindLift_shapiroH (u : M.res φ ⟶ X) (j : ℤ) :
    (coindLift φ hφ u).H j ≫ (shapiroH φ hφ X j).hom =
      mapH φ u j := by
  rw [shapiroH_hom, ← mapH_pre]
  congr 1
  refine hom_ext fun x => ?_
  change u (M.ρ 1 x) = u x
  rw [map_one, Module.End.one_apply]

variable (M)

@[reassoc]
lemma coindDiag_shapiroH (j : ℤ) :
    (M.coindDiag φ hφ).H j ≫ (shapiroH φ hφ (M.res φ) j).hom =
      M.restH φ j :=
  coindLift_shapiroH φ hφ (𝟙 _) j

variable [CompactSpace G]

/-- Cohomological corestriction. -/
def cores (j : ℤ) : (M.res φ).H j ⟶ M.H j :=
  (shapiroH φ hφ (M.res φ) j).inv ≫ (M.coindTrace φ hφ).H j

@[reassoc]
lemma shapiroH_cores (j : ℤ) :
    (shapiroH φ hφ (M.res φ) j).hom ≫ M.cores φ hφ j = (M.coindTrace φ hφ).H j := by
  rw [cores, Iso.hom_inv_id_assoc]

@[reassoc]
lemma restH_cores (j : ℤ) :
    M.restH φ j ≫ M.cores φ hφ j = φ.range.index • 𝟙 _ := by
  rw [← coindDiag_shapiroH M φ hφ, Category.assoc, shapiroH_cores, ← Hom.H_comp,
    coindDiag_trace]
  have hh (n : ℕ) : Hom.H (n • 𝟙 M) j = n • 𝟙 _ := by
    induction n with
    | zero => rw [zero_smul, zero_smul, Hom.H_zero]
    | succ n ih => rw [succ_nsmul, succ_nsmul, Hom.H_add, ih, Hom.H_id]
  exact hh _

lemma cores_restH (j : ℤ) (x) :
    M.cores φ hφ j (M.restH φ j x) = φ.range.index • x := by
  rw [← ConcreteCategory.comp_apply, restH_cores]
  rfl

variable {M}

@[reassoc]
lemma cores_naturality (f : M ⟶ N) (j : ℤ) :
    (f.res φ).H j ≫ N.cores φ hφ j = M.cores φ hφ j ≫ f.H j := by
  rw [← cancel_epi (shapiroH φ hφ (M.res φ) j).hom, ← shapiroH_naturality_assoc,
    shapiroH_cores, shapiroH_cores_assoc, ← Hom.H_comp, ← Hom.H_comp,
    coindTrace_naturality]

@[reassoc]
lemma shapiroH_desc (u : X ⟶ M.res φ) (j : ℤ) :
    (shapiroH φ hφ X j).hom ≫ u.H j ≫ M.cores φ hφ j = (coindDesc φ hφ u).H j := by
  rw [← shapiroH_naturality_assoc, shapiroH_cores, coindDesc, Hom.H_comp]

end BSD.Common.CRep

end OAI.NumberTheory.BirchSwinnertonDyer
