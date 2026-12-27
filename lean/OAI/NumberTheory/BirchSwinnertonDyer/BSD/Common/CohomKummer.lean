module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Mu
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.CRep.H1Exact

/-!
# Hilbert 90 and Kummer theory
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common
open CategoryTheory Function Topology CRep

variable (K : Type) [Field K]

namespace unitsRep

variable {K}

private lemma exists_sum {E L : Type} [Field E] [Field L] [Algebra K E] [Algebra K L]
    [Fintype (E →ₐ[K] L)] (w : (E →ₐ[K] L) → L) (j : E →ₐ[K] L) (h : w j ≠ 0) :
    ∃ x : E, (∑ i, w i * i x) ≠ 0 := by
  by_contra! h'
  have h0 : ∑ i, w i • i.toLinearMap = 0 := LinearMap.ext fun x => by
    rw [LinearMap.sum_apply]
    exact h' x
  exact h (Fintype.linearIndependent_iff.mp
    (linearIndependent_algHom_toLinearMap K E L) w h0 j)

/-- Hilbert 90, by independence of characters. -/
lemma hilbert90 (z : (unitsRep K).Z1) :
    ∃ x, (unitsRep K).coboundary x = z := by
  have hz : {g | z g = 0} ∈ 𝓝 1 :=
    ((isOpen_discrete ({0} : Set (unitsRep K))).preimage z.continuous).mem_nhds z.one
  obtain ⟨E,hE,h⟩ := (krullTopology_mem_nhds_one_iff _ _ _).mp hz
  have z_eq (g g' : GalAbs K) (he : ∀ x : E, g x = g' x) : z g = z g' := by
    have k : z (g⁻¹ * g') = 0 := h <| (E.mem_fixingSubgroup_iff _).mpr fun x hx => by
      rw [AlgEquiv.mul_apply]
      rw [show g' x = g x from (he ⟨x,hx⟩).symm]
      exact g.symm_apply_apply _
    simpa [k] using (z.mul g (g⁻¹ * g')).symm
  let := Fintype.ofFinite (E →ₐ[K] AlgebraicClosure K)
  let rep (i : E →ₐ[K] AlgebraicClosure K) : GalAbs K :=
    AlgEquiv.ofBijective (i.liftNormal _) (AlgHom.normal_bijective _ _ _ _)
  have hr (i : E →ₐ[K] AlgebraicClosure K) (x : E) : rep i x = i x :=
    i.liftNormal_commutes (AlgebraicClosure K) x
  let w i := val (z (rep i))
  let perm (g : GalAbs K) : Equiv.Perm (E →ₐ[K] AlgebraicClosure K) := {
    toFun := g.toAlgHom.comp
    invFun := g.symm.toAlgHom.comp
    left_inv _ := AlgHom.ext fun _ => g.symm_apply_apply _
    right_inv _ := AlgHom.ext fun _ => g.apply_symm_apply _
  }
  have hw (g : GalAbs K) i : w (perm g i) = val (z g) * g (w i) := by
    change val (z (rep _)) = _
    rw [z_eq _ (g * rep i) (by intro x; rw [hr,AlgEquiv.mul_apply,hr]; rfl), z.mul]
    rfl
  let f (x : E) := ∑ i, w i * i x
  have hf : ∃ x, f x ≠ 0 := exists_sum w E.val (val_ne_zero _)
  obtain ⟨x,hx⟩ := hf
  let y := mk (f x) hx
  refine ⟨-y, Z1.ext fun g => ?_⟩
  rw [coboundary_apply, map_neg, neg_sub_neg, sub_eq_iff_eq_add]
  apply ext
  show (∑ i, w i * i x) = val (z g) * g (∑ i, w i * i x)
  rw [map_sum, Finset.mul_sum]
  refine (Equiv.sum_comp (perm g) (fun i => w i * i x)).symm.trans ?_
  apply Finset.sum_congr rfl
  intro i _
  rw [map_mul, hw, mul_assoc]
  rfl

instance : Subsingleton (unitsRep K).H1 := by
  have h (c : (unitsRep K).H1) : c = 0 := by
    cases c with | mk z => exact (H1.mk_eq_zero_iff _).mpr (hilbert90 z)
  exact ⟨fun x y => (h x).trans (h y).symm⟩

def baseInv (K : Type) [Field K] : Additive Kˣ →+ (unitsRep K).invariants :=
  includeBase.codRestrict _ fixed_includeBase

lemma baseInv_injective : Injective (baseInv K) :=
  fun _ _ h => includeBase_injective (congrArg Subtype.val h)

lemma baseInv_surjective [PerfectField K] : Surjective (baseInv K) := by
  intro y
  obtain ⟨x,hx⟩ := (mem_range_includeBase y.val).mpr y.property
  exact ⟨x,Subtype.ext hx⟩

def baseEquiv (K : Type) [Field K] [PerfectField K] : Additive Kˣ ≃+ (unitsRep K).invariants :=
  AddEquiv.ofBijective (baseInv K) ⟨baseInv_injective,baseInv_surjective⟩

end unitsRep

namespace muRep

variable (n : ℕ) [NeZero n]

lemma ses : LeftStrictSES (toUnits K n) (n • 𝟙 _) :=
  let h := strictSES K n
  ⟨h.injective,h.inducing,h.exact,h.surjective⟩

/-- Multiplicative Kummer map. -/
def kummer : Additive Kˣ →+ (muRep K n).H1 := by
  exact (ses K n).connecting.toAddMonoidHom.comp (unitsRep.baseInv K)

lemma kummer_surjective [PerfectField K] : Surjective (kummer K n) := by
  have H : Surjective (ses K n).connecting :=
    fun y => ((ses K n).exact_connecting_right y).mp (Subsingleton.elim ..)
  exact H.comp unitsRep.baseInv_surjective

variable {K n}

lemma kummer_eq_zero_iff [PerfectField K] (x : Additive Kˣ) :
    kummer K n x = 0 ↔ ∃ y, n • y = x := by
  refine ((ses K n).exact_connecting_left (unitsRep.baseInv K x)).trans ?_
  constructor
  · rintro ⟨y,hy⟩
    obtain ⟨z,rfl⟩ := unitsRep.baseInv_surjective y
    exact ⟨z,unitsRep.baseInv_injective (by rw [map_nsmul]; exact hy)⟩
  · rintro ⟨y,rfl⟩
    exact ⟨unitsRep.baseInv K y, (map_nsmul _ _ _).symm⟩

lemma kummer_eq_zero_iff_pow [PerfectField K] (x : Kˣ) :
    kummer K n (.ofMul x) = 0 ↔ ∃ y : Kˣ, y ^ n = x :=
  kummer_eq_zero_iff _

lemma kummer_eq_mk_iff (x : Additive Kˣ) (z : (muRep K n).Z1) :
    kummer K n x = H1.mk z ↔
    ∃ y : AlgebraicClosure K, y ^ n = algebraMap K _ x.toMul.val ∧
      ∀ g, val (z g) = g y / y := by
  refine ((ses K n).connecting_eq_iff (unitsRep.baseInv K x) z).trans ?_
  change (∃ y, n • y = unitsRep.includeBase x ∧ _) ↔ _
  constructor
  · rintro ⟨y,hy,h⟩
    refine ⟨unitsRep.val y, ?_, fun g => ?_⟩
    · rw [← unitsRep.val_nsmul, hy, unitsRep.val_includeBase]
    · have h' := congrArg unitsRep.val (DFunLike.congr_fun h g)
      rw [Hom.Z1_apply,val_toUnits,coboundary_apply,unitsRep.val_sub,unitsRep.val_ρ] at h'
      exact h'
  · rintro ⟨y,hy,h⟩
    have h0 : y ≠ 0 := by
      rintro rfl
      rw [zero_pow (NeZero.ne n)] at hy
      exact unitsRep.val_ne_zero (unitsRep.includeBase x) hy.symm
    refine ⟨unitsRep.mk y h0, unitsRep.ext ?_, Z1.ext fun g => unitsRep.ext ?_⟩
    · rw [unitsRep.val_nsmul,unitsRep.val_mk,unitsRep.val_includeBase]
      exact hy
    · rw [Hom.Z1_apply,val_toUnits,coboundary_apply,unitsRep.val_sub,
        unitsRep.val_ρ,unitsRep.val_mk]
      exact h g

lemma exists_kummer_mk (x : Additive Kˣ) (y : AlgebraicClosure K)
    (hy : y ^ n = algebraMap K _ x.toMul.val) :
    ∃ z : (muRep K n).Z1, kummer K n x = H1.mk z ∧ ∀ g, val (z g) = g y / y := by
  have h0 : y ≠ 0 := by
    rintro rfl
    rw [zero_pow (NeZero.ne n)] at hy
    exact unitsRep.val_ne_zero (unitsRep.includeBase x) hy.symm
  have hy' : (n • (𝟙 _ : unitsRep K ⟶ unitsRep K)) (unitsRep.mk y h0) =
      unitsRep.baseInv K x :=
    unitsRep.ext ((unitsRep.val_nsmul _ n).trans hy)
  obtain ⟨z,hz⟩ := (ses K n).exists_coboundary_preimage _ (by
    rw [hy']; exact (unitsRep.baseInv K x).property)
  refine ⟨z, (ses K n).connecting_eq _ _ hy' z hz, fun g => ?_⟩
  have h' := congrArg unitsRep.val (DFunLike.congr_fun hz g)
  rw [Hom.Z1_apply,val_toUnits,coboundary_apply,unitsRep.val_sub,unitsRep.val_ρ] at h'
  exact h'

variable {L : Type} [Field L]

lemma kummer_map (f : K →+* L) (j : AlgebraicClosure K →+* AlgebraicClosure L)
    (h : ∀ x, j (algebraMap K _ x) = algebraMap L _ (f x))
    (φ : GalAbs L →ₜ* GalAbs K) (hj : ∀ g x, j (φ g x) = g (j x))
    (u : (muRep K n).res φ ⟶ muRep L n) (hu : ∀ x, val (u x) = j (val x))
    (x : Additive Kˣ) :
    mapH1 φ u (kummer K n x) =
      kummer L n ((MonoidHom.toAdditive (Units.map f.toMonoidHom)) x) := by
  obtain ⟨z,hz⟩ := H1.mk_surjective (kummer K n x)
  obtain ⟨y,hy,he⟩ := (kummer_eq_mk_iff x z).mp hz.symm
  rw [← hz, mapH1_mk]
  refine ((kummer_eq_mk_iff ..).mpr ⟨j y, ?_, fun g => ?_⟩).symm
  · rw [← map_pow, hy, h]
    rfl
  · rw [mapZ1_apply, hu, he, map_div₀, hj]

lemma kummer_along [Algebra K L] (i : AlgebraicClosure K →ₐ[K] AlgebraicClosure L)
    (x : Additive Kˣ) :
    mapH1 (GalAbs.restrict i) (along n i) (kummer K n x) =
      kummer L n ((MonoidHom.toAdditive (Units.map (algebraMap K L).toMonoidHom)) x) :=
  kummer_map _ i.toRingHom
    (fun x => (i.commutes x).trans (IsScalarTower.algebraMap_apply ..)) _
    (GalAbs.restrict_apply i) _ (fun _ => rfl) _

variable {G : Type} [Group G] [TopologicalSpace G]

/-- After restriction to any subgroup, the Kummer class is trivial if and
only if the equation has a root fixed by the subgroup. -/
lemma rest_kummer_eq_zero (φ : G →ₜ* GalAbs K) (x : Additive Kˣ) :
    (muRep K n).restH1 φ (kummer K n x) = 0 ↔
    ∃ y : AlgebraicClosure K, y ^ n = algebraMap K _ x.toMul.val ∧
        ∀ g, φ g y = y := by
  have e := (ses K n).connecting_res φ (unitsRep.baseInv K x)
  change _ = (muRep K n).restH1 φ (kummer K n x) at e
  rw [← e, ((ses K n).res φ).exact_connecting_left _]
  constructor
  · rintro ⟨y,hy⟩
    refine ⟨unitsRep.val y.val, ?_, fun g => congrArg unitsRep.val (y.property g)⟩
    rw [← unitsRep.val_nsmul]
    exact congrArg unitsRep.val (congrArg Subtype.val hy)
  · rintro ⟨y,hy,h⟩
    have h0 : y ≠ 0 := by
      rintro rfl
      rw [zero_pow (NeZero.ne n)] at hy
      exact unitsRep.val_ne_zero (unitsRep.includeBase x) hy.symm
    refine ⟨⟨unitsRep.mk y h0, fun g => unitsRep.ext (h g)⟩, Subtype.ext ?_⟩
    exact unitsRep.ext ((unitsRep.val_nsmul _ n).trans hy)

end muRep
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common
