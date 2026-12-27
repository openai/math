module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.PTHigh.Dimension
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.BrauerInvariant
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.MackeyH
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.LocalMackey
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.CompactSES
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.AmplitudeBasic
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.CRep.Efface
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Canonical
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.BrauerCores
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.LocalKummer
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.CRep.LowDegree

/-!
# Reciprocity and archimedean kernels

Localization commutes with corestriction via the Mackey formula; in
particular finite local invariants of the latter are sums. This gives
surjectivity on the archimedean kernel by Brauer reciprocity.
-/

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.OAI.NumberTheory.BirchSwinnertonDyer

@[expose] public noncomputable section

namespace BSD.Common.PTHigh

open _root_.CategoryTheory CategoryTheory Function CRep

variable {K L : Type} [Field K] [NumberField K] [Places K]
    [Field L] [NumberField L] [Places L] [Algebra K L]
    (i : AlgebraicClosure K →ₐ[K] AlgebraicClosure L)
    (r : Ref K) (s : Ref L)

local notation "φ" => GalAbs.restrict i
local notation "hi" => GalAbs.restrict_isOpenEmbedding i

section Arch

variable (M : CRep ℤ (GalAbs K)) (X : CRep ℤ (GalAbs L))

abbrev arch (j : ℤ) (x : M.H j) (v : IPlace K) :=
  M.restH (r.loc (.infinite v)) j x

def KerArch {j : ℤ} (x : M.H j) : Prop := ∀ v, arch r M j x v = 0

variable {r M} in
lemma KerArch.map {N : CRep ℤ (GalAbs K)} (f : M ⟶ N)
    {j : ℤ} {x : M.H j} (h : KerArch r M x) : KerArch r N (f.H j x) := by
  intro v
  unfold KerArch arch at h
  unfold arch
  rw [← ConcreteCategory.comp_apply, ← restH_naturality,
    ConcreteCategory.comp_apply, h, map_zero]

private abbrev shArch {v : IPlace K} {w : IPlace L} (hw : w.below K = v) (j : ℤ) :=
  shapiroAtH φ hi _ _ _ _ (Ref.translator_comm i r s
    (show (Place.infinite w).below K = Place.infinite v from congrArg Place.infinite hw)) X j

private lemma shArch_inj (v : IPlace K) (j : ℤ) :
    Function.Injective (fun x (w : {w : IPlace L // w.below K = v}) =>
      shArch i r s X w.prop j x) :=
  (shapiroAtH_bijective hi ((Above.fiberI L v).mackey i r s)
    (fun _ => localRestrict_isOpenEmbedding _) X j).1

private lemma shArch_arch {v : IPlace K} {w : IPlace L} (hw : w.below K = v) (j : ℤ) (x) :
    shArch i r s X hw j (arch r (X.coind φ hi) j x v) =
      arch s X j ((shapiroH φ hi X j).hom x) w :=
  ConcreteCategory.congr_hom (restH_shapiroAtH ..) x

lemma shapiro_kerArch (j : ℤ) (x) :
    KerArch s X ((shapiroH φ hi X j).hom x) ↔ KerArch r (X.coind φ hi) x := by
  constructor
  · intro h v
    apply shArch_inj i r s X v
    funext w
    beta_reduce
    rw [shArch_arch, h, map_zero]
  · intro h w
    rw [← shArch_arch i r s X (w := w) rfl, h, map_zero]

lemma arch_surj_coind (j : ℤ) (h : Surjective (arch s X j)) :
    Surjective (arch r (X.coind φ hi) j) := by
  intro y
  obtain ⟨x,hx⟩ := h (fun w => shArch i r s X (w := w) rfl j (y _))
  obtain ⟨x,rfl⟩ := (ConcreteCategory.bijective_of_isIso
    (shapiroH φ hi X j).hom).2 x
  refine ⟨x, funext fun v => shArch_inj i r s X v j (funext ?_)⟩
  rintro ⟨w,rfl⟩
  exact (shArch_arch i r s X (w := w) rfl j x).trans (congrFun hx w)

end Arch

open muRep

lemma arch_surj_mu (n : ℕ) [NeZero n] : Surjective (arch r (muRep K n) 1) := by
  intro y
  obtain ⟨x,hx⟩ := locAbsH1_surjective Place.infinite
    (fun _ _ => Place.infinite.inj) r (fun v =>
      (muRep _ n).h1Equiv ((along n (r (.infinite v))).H 1 (y v)))
  obtain ⟨x,rfl⟩ := (muRep K n).h1Equiv.surjective x
  refine ⟨x, funext fun v => ?_⟩
  apply (bij_H_iso (along n (r (.infinite v))) 1).1
  apply (muRep _ n).h1Equiv.injective
  unfold arch Ref.loc
  rw [← ConcreteCategory.comp_apply, restH_map, h1Equiv_map]
  exact congrFun hx v

section Invariant
variable (n : ℕ)

abbrev alongLoc (v : Place K) :
    (muRep K n).res (r.loc v) ⟶ muRep v.Completion n := along n (r v)

lemma bij_alongLoc [NeZero n] (v : Place K) (j : ℤ) :
    Bijective ((alongLoc r n v).H j) := bij_H_iso (along n (r v)) j

def invLoc (v : Place K) : ((muRep K n).res (r.loc v)).H 2 →+ QModZ :=
  (muInv _ n).comp ((alongLoc r n v).H 2).hom.toAddMonoidHom

lemma invLoc_apply (v : Place K) (x) :
    invLoc r n v x = muInv _ n ((alongLoc r n v).H 2 x) := rfl

def invAt (v : Place K) : (muRep K n).H 2 →+ QModZ :=
  (muInv _ n).comp (res₂ n (r v))

lemma invAt_apply (v : Place K) (x) :
    invAt r n v x = invLoc r n v ((muRep K n).restH (r.loc v) 2 x) := rfl

variable [NeZero n]

lemma invLoc_injective (v : Place K) : Function.Injective (invLoc r n v) :=
  (muInv_injective_place n v).comp (bij_alongLoc r n v 2).1

lemma invAt_arch_zero (x) :
    (∀ v : IPlace K, invAt r n (.infinite v) x = 0) ↔ KerArch r (muRep K n) x := by
  unfold KerArch arch
  refine forall_congr' fun v => ?_
  rw [invAt_apply, map_eq_zero_iff _ (invLoc_injective _ _ _)]

lemma invAt_sum (x) : ∑ᶠ v, invAt r n v x = 0 := sum_muInv_res₂ n r x

lemma invAt_torsion (v : Place K) (x) : n • invAt r n v x = 0 := nsmul_muInv v.Completion n (res₂ n (r v) x)

lemma invAt_support (x) : {v | invAt r n v x ≠ 0}.Finite :=
  (res₂_finite_support n r x).subset fun _ h h' =>
    h (by rw [invAt, AddMonoidHom.comp_apply, h', map_zero])

lemma invAt_ext {x y} (h : ∀ v, invAt r n v x = invAt r n v y) : x = y :=
  sub_eq_zero.mp (res₂_injective n r (x-y) fun v => by
    rw [map_sub]
    exact sub_eq_zero.mpr ((muInv_injective_place n v) (h v)))

lemma exists_invAt (t : Place K → QModZ)
    (ht : ∀ v, t v ∈ Set.range (muInv v.Completion n))
    (hf : (support t).Finite) (he : ∑ᶠ v, t v = 0) :
    ∃ x, ∀ v, invAt r n v x = t v := by
  choose y hy using ht
  have hf' : {v | y v ≠ 0}.Finite := hf.subset fun v h h' =>
    h (muInv_injective_place n v (by rw [hy, map_zero]; exact h'))
  obtain ⟨x,hx⟩ := (res₂_exact n r y hf').mpr ((finsum_congr hy).trans he)
  exact ⟨x,fun v => by rw [invAt, AddMonoidHom.comp_apply, hx, hy]⟩

end Invariant

variable (n : ℕ)

section Translator

variable {v : Place K} {w : Place L}

/-- The coefficient map extending roots of unity, locally. -/
def alongBetween (hw : w.below K = v) :
    (muRep v.Completion n).res (localRestrict hw) ⟶ muRep w.Completion n :=
  letI := w.completionAlg hw
  along n (localLift hw)

abbrev transportMu (hw : w.below K = v) :=
  translate _ _ _ _ _ (Ref.translator_comm i r s hw) (muRep K n)

/-- After coefficient translation in the virtual square (the two routes differ
by an inner automorphism), the maps on roots of unity agree. -/
lemma transport_along (hw : w.below K = v) :
    (transportMu i r s n hw).hom ≫
      (along n i).res (s.loc w) ≫ alongLoc s n w =
    (alongLoc r n v).res (localRestrict hw) ≫ alongBetween n hw :=
  hom_ext fun x => muRep.ext (Ref.isTranslator i r s hw (muRep.val x))

lemma transport_along_inv (hw : w.below K = v) :
    (transportMu i r s n hw).inv ≫
      (alongLoc r n v).res (localRestrict hw) ≫ alongBetween n hw =
    (along n i).res (s.loc w) ≫ alongLoc s n w := by
  rw [← transport_along i r s, Iso.inv_hom_id_assoc]

abbrev locMu (v : Place K) (j : ℤ) := mapH (r.loc v) (alongLoc r n v) j

lemma locMu_square (hw : w.below K = v) (j : ℤ) :
    locMu r n v j ≫ mapH (localRestrict hw) (alongBetween n hw) j =
      mapH φ (along n i) j ≫ locMu s n w j := by
  unfold locMu
  refine mapH_square _ _ _ _ _ (Ref.translator_comm i r s hw) _ _ _ _
    ?_ _
  exact fun x => muRep.ext (Ref.isTranslator i r s hw (muRep.val x))

lemma locMu_two (v : Place K) (x) :
    locMu r n v 2 x = res₂ n (r v) x := by
  rw [locMu, ← restH_map]
  rfl

lemma res₂_square (hw : w.below K = v) (x) :
    letI := w.completionAlg hw
    res₂ n (localLift hw) (res₂ n (r v) x) =
      res₂ n (s w) (res₂ n i x) := by
  have h := locMu_square i r s n hw 2
  unfold locMu at h
  rw [← restH_map _ (alongLoc r n v), ← restH_map _ (alongLoc s n w),
    ← restH_map _ (alongBetween n hw), ← restH_map _ (along n i)] at h
  exact ConcreteCategory.congr_hom h x

end Translator

section Cores

variable {v : Place K} {w : Place L} (hw : w.below K = v)

lemma muInv_cores_local [LocalFld v.Completion] [LocalFld w.Completion] (y) :
    muInv v.Completion n ((muRep v.Completion n).cores
      (localRestrict hw) (localRestrict_isOpenEmbedding hw) 2 y) =
      muInv w.Completion n ((alongBetween n hw).H 2 y) :=
  letI := w.completionAlg hw
  have := (w.isCompletionTower hw).finiteDimensional
  muInv_cores (localLift hw) n y

abbrev termMu :=
  ((muRep K n).res φ).restH (s.loc w) 2 ≫
    (transportMu i r s n hw).inv.H 2 ≫
    ((muRep K n).res (r.loc v)).cores (localRestrict hw)
      (localRestrict_isOpenEmbedding hw) 2

lemma invLoc_term [LocalFld v.Completion] [LocalFld w.Completion]
    (x : ((muRep K n).res φ).H 2) :
    invLoc r n v (termMu i r s n hw x) = invAt s n w ((along n i).H 2 x) := by
  rw [invAt_apply, invLoc_apply, invLoc_apply, termMu,
    ConcreteCategory.comp_apply, ConcreteCategory.comp_apply]
  rw [← ConcreteCategory.comp_apply, ← cores_naturality,
    ConcreteCategory.comp_apply, muInv_cores_local]
  rw [← ConcreteCategory.comp_apply, ← ConcreteCategory.comp_apply, ← Hom.H_comp,
    ← Hom.H_comp, transport_along_inv, Hom.H_comp, ConcreteCategory.comp_apply]
  apply congrArg (muInv w.Completion n)
  apply congrArg ((alongLoc s n w).H 2)
  exact ConcreteCategory.congr_hom (restH_naturality (along n i) (s.loc w) 2) x

end Cores

private lemma localFld_above (v : FPlace K) (w : Place L) (hw : w.below K = .finite v) :
    LocalFld w.Completion := by
  cases w with
  | finite w => exact inferInstanceAs (LocalFld w.Completion)
  | infinite => cases hw

private lemma mod_sum {I : Type} [Fintype I] {A B : ModuleCat.{0} ℤ} (f : I → (A ⟶ B)) (x : A) :
    (∑ i, f i) x = ∑ i, f i x := by
  change (∑ i, f i).hom x = _
  rw [ModuleCat.hom_sum, LinearMap.sum_apply]

/-- Local invariant of corestriction equals sum upstairs. -/
theorem invAt_cores (v : FPlace K) {I : Type} [Fintype I]
    {z : I → Place L} (hz : Above (.finite v) z) (x) :
    invAt r n (.finite v) ((muRep K n).cores φ hi 2 x) =
      ∑ a, invAt s n (z a) ((along n i).H 2 x) := by
  have h : _ = ∑ a, termMu i r s n (hz.below a) :=
    cores_mackey hi (hz.mackey i r s) (fun _ => localRestrict_isOpenEmbedding _)
      (muRep K n) 2
  rw [invAt_apply, ← ConcreteCategory.comp_apply, h, mod_sum, map_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  have : LocalFld (Place.finite v).Completion := inferInstanceAs (LocalFld v.Completion)
  have := localFld_above v _ (hz.below a)
  exact invLoc_term i r s n _ x

lemma finsum_reindex {I J A : Type*} [AddCommMonoid A] (f : I → A)
    (g : J → I) (hg : Function.Injective g) (h : support f ⊆ Set.range g) :
    ∑ᶠ i, f i = ∑ᶠ j, f (g j) := by
  rw [← finsum_mem_range hg, finsum_mem_def, Set.indicator_eq_self.mpr h]

variable [NeZero n]

open scoped Classical in
private lemma exists_above (x : (muRep K n).H 2) (hx : KerArch r (muRep K n) x)
    (z : Place K → Place L) (hz : LeftInverse (Place.below K) z) :
    ∃ y, KerArch s (muRep L n) y ∧
      ∀ w, invAt s n w y =
        if z (w.below K) = w then invAt r n (w.below K) x else 0 := by
  let t (w : Place L) := if z (w.below K) = w then invAt r n (w.below K) x else 0
  have hs : support t ⊆ z '' {v | invAt r n v x ≠ 0} := by
    intro w hw
    change t w ≠ 0 at hw
    unfold t at hw
    split at hw
    · exact ⟨_, hw, ‹_›⟩
    · exact (hw rfl).elim
  have he : ∑ᶠ w, t w = 0 := by
    rw [finsum_reindex t z hz.injective (hs.trans (Set.image_subset_range ..)),
      ← invAt_sum r n x]
    exact finsum_congr (fun v => by unfold t; rw [hz, _root_.ite_eq_left rfl])
  have h0 (w : IPlace L) : t (.infinite w) = 0 := by
    unfold t
    split
    · exact (invAt_arch_zero r n x).mpr hx (w.below K)
    · rfl
  have ht (w : Place L) : t w ∈ Set.range (muInv w.Completion n) := by
    cases w with
    | infinite w => exact ⟨0, by rw [map_zero, h0]⟩
    | finite w =>
      apply (muInv_range w.Completion n _).mpr
      unfold t
      split
      · exact invAt_torsion ..
      · exact smul_zero _
  obtain ⟨y,hy⟩ := exists_invAt s n t ht
    (((invAt_support r n x).image z).subset hs) he
  exact ⟨y, (invAt_arch_zero s n y).mp (fun w => by rw [hy,h0]), hy⟩

lemma kerArch_iso {X Y : CRep ℤ (GalAbs K)} (e : X ≅ Y) (j : ℤ) (x) :
    KerArch r Y (e.hom.H j x) ↔ KerArch r X x := by
  refine ⟨fun h => ?_, fun h => h.map _⟩
  have h' := h.map e.inv
  rwa [← ConcreteCategory.comp_apply, ← Hom.H_comp, e.hom_inv_id, Hom.H_id] at h'

/-- Trace surjects on archimedean kernels for roots of unity.
Indeed one lifts a global class through corestriction using
the matching invariants on one place above each place,
zero on all other places. -/
theorem trace_kerArch (x : (muRep K n).H 2) (hx : KerArch r (muRep K n) x) :
    ∃ u, ((muRep K n).coindTrace φ hi).H 2 u = x ∧
      KerArch r (((muRep K n).res φ).coind φ hi) u := by
  classical
  let s := Ref.canon L
  obtain ⟨z,hz⟩ := (Place.below_surjective K L).hasRightInverse
  obtain ⟨y,hy,ey⟩ := exists_above r s n x hx z hz
  obtain ⟨t,rfl⟩ := (bij_H_iso (along n i) 2).2 y
  have ht := (kerArch_iso s (restrictIso n i) 2 t).mp hy
  obtain ⟨u,rfl⟩ := (ConcreteCategory.bijective_of_isIso
    (shapiroH φ hi ((muRep K n).res φ) 2).hom).2 t
  have hu := (shapiro_kerArch i r s _ 2 u).mp ht
  refine ⟨u, invAt_ext r n ?_, hu⟩
  rintro (v|v)
  · -- finite invariant: sum over places above
    let A := {w : Place L // w.below K = .finite v}
    let a : A := ⟨z _, hz _⟩
    let : Fintype A := Fintype.ofFinite _
    rw [← shapiroH_cores, ConcreteCategory.comp_apply,
      invAt_cores i r s n v (Above.fiber L _), Fintype.sum_eq_single a]
    · rw [ey, a.prop, _root_.ite_eq_left rfl]
    · intro w hw
      rw [ey, w.prop,_root_.ite_eq_right (fun e => hw (Subtype.ext e.symm))]
  · -- both are in the arch kernel
    rw [(invAt_arch_zero r n x).mpr hx]
    exact (invAt_arch_zero ..).mpr (hu.map _) v

end BSD.Common.PTHigh
end

/-!
# Absolute Galois high degrees

For global fields here (number fields), absolute cohomology in degrees
above two is exactly the cohomology at the archimedean places. We work
with their relative complex and apply the dimension criterion.
-/

noncomputable section

namespace BSD.Common.PTHigh

open _root_.CategoryTheory CategoryTheory _root_.CochainComplex CochainComplex _root_.HomologicalComplex HomologicalComplex Function CRep

public lemma Strict.fiber {G : Type} [Group G] [TopologicalSpace G]
    {F F' : CRep ℤ G ⥤ CochainComplex (ModuleCat ℤ) ℤ}
    (τ : F ⟶ F') (h : Strict F) (h' : Strict F') :
    Strict (fiberComplexFunctor τ) :=
  fun _ _ _ i q e => mappingFiber.isSES_map (h := τ.naturality i)
    (h' := τ.naturality q) (h e) (h' e)

variable {K : Type} [Field K] [NumberField K] [Places K] (r : Ref K)
    (M : CRep ℤ (GalAbs K))

local notation "C" => cochainsFunctor ℤ (GalAbs K)

abbrev archRep (v : IPlace K) := M.res (r.loc (.infinite v))

abbrev archFunctor : CRep ℤ (GalAbs K) ⥤ CochainComplex (ModuleCat ℤ) ℤ where
  obj M := piComplex fun v => (M.res (r.loc (.infinite v))).cochains
  map f := piComplex.map fun _ => (f.res _).cochains
  map_id _ := Nonneg.hom_ext (fun h => piComplex.isZero_term
    (fun _ => cochains_isZero_neg h)) (fun _ => rfl)
  map_comp _ _ := Nonneg.hom_ext (fun h => piComplex.isZero_term
    (fun _ => cochains_isZero_neg h)) (fun _ => rfl)

abbrev archNat : C ⟶ archFunctor r where
  app X := piComplex.lift fun _ => X.rest _
  naturality _ _ _ := Nonneg.hom_ext cochains_isZero_neg (fun _ => rfl)

abbrev relative := fiberComplexFunctor (archNat r)

lemma strict_relative : Strict (relative r) := by
  refine strict_cochains.fiber _ ?_
  intro X Y Z i q e
  exact piComplex.map_isSES _ _ fun v => (e.res _).cochains

-- Avoid a diamond for the module instance on a Pi, since the ring is ℤ.
abbrev piEquiv {R I : Type} [CommRing R]
    (X : I → CochainComplex (ModuleCat.{0} R) ℤ) (j : ℤ) :=
  (piComplex.homologyEquiv X j).toAddEquiv

abbrev archEquiv (j : ℤ) :
    (coh (archFunctor r) j).obj M ≃+ (∀ v, (M.res (r.loc (.infinite v))).H j) :=
  piEquiv (fun v => (M.res (r.loc (.infinite v))).cochains) j

abbrev relH (j : ℤ) := coh (relative r) j

abbrev archH (j : ℤ) : M.H j ⟶ (coh (archFunctor r) j).obj M :=
  homologyMap ((archNat r).app M) j

abbrev proj (j : ℤ) : (relH r j).obj M ⟶ M.H j :=
  homologyMap (mappingFiber.π ((archNat r).app M)) j

lemma archEquiv_archH (j : ℤ) (x) :
    archEquiv r M j (archH r M j x) = arch r M j x :=
  funext fun v => piComplex.homology_lift_π (fun w => M.rest (r.loc (.infinite w))) j x v

lemma proj_range (j : ℤ) (x : M.H j) :
    KerArch r M x ↔ x ∈ Set.range (proj r M j) := by
  have e : (archH r M j x = 0) ↔ x ∈ Set.range (proj r M j) :=
    (mappingFiber.exact₂ _ _).ex x
  rw [← e, ← (archEquiv r M j).injective.eq_iff, archEquiv_archH, map_zero]
  exact funext_iff.symm

lemma proj_injective (j : ℤ) (h : Surjective (arch r M j)) :
    Function.Injective (proj r M (j+1)) := by
  rw [injective_iff_map_eq_zero]
  intro x hx
  obtain ⟨y,rfl⟩ := ((mappingFiber.exact₁ ((archNat r).app M) j).ex x).mp hx
  refine ((mappingFiber.exact₃ _ _).ex y).mpr ?_
  obtain ⟨z,hz⟩ := h (archEquiv r M j y)
  refine ⟨z, (archEquiv r M j).injective ?_⟩
  exact (archEquiv_archH ..).trans hz

variable {M} in
lemma proj_map {N : CRep ℤ (GalAbs K)} (f : M ⟶ N) (j : ℤ) (x) :
    proj r N j ((relH r j).map f x) = f.H j (proj r M j x) :=
  ConcreteCategory.congr_hom (mappingFiber.π_natural _ _ _ _ ((archNat r).naturality f) j) x

section Efface
open Filter

lemma eventually_arch_inj :
    ∀ᶠ (N : OpenNormalSubgroup (GalAbs K)) in atBot, ∀ v : IPlace K,
      Function.Injective (N.quotient.comp (r.loc (.infinite v))) := by
  apply eventually_all.mpr
  intro v
  let G := GalAbs (Place.infinite v).Completion
  have : Finite G := finite_gal_arch v
  have ht := OpenNormalSubgroup.tendsto_pull _ ((r.loc (.infinite v)).continuous.isClosedEmbedding
    (r.loc_injective _)).isInducing
  have hs : ({1} : Set G) ∈ nhds 1 := (isOpen_discrete _).mem_nhds rfl
  filter_upwards [ht.eventually (OpenNormalSubgroup.eventually_subset hs)] with N hN
  rw [injective_iff_map_eq_one]
  intro x hx
  exact hN (show r.loc (.infinite v) x ∈ N.toSubgroup from (QuotientGroup.eq_one_iff _).mp hx)

/-- Embed into table coefficients to efface the absolute projection;
choose the quotient fine enough to give acyclic tables at infinity. -/
lemma efface_relative : Efface (relative r) := by
  intro p j hj
  obtain ⟨n,rfl⟩ : ∃ n, j = n + 1 := ⟨j-1, by omega⟩
  intro X _ _ k x
  obtain ⟨N,hx,hN⟩ := ((X.eventually_efface_quotient (by omega)
    (proj r X (n+1) x)).and (eventually_arch_inj r)).exists
  have ha : Surjective (arch r (X.table N.quotient) n) := by
    intro y
    refine ⟨0, funext fun v => ?_⟩
    have h : Subsingleton ((archRep r (X.table N.quotient) v).H n) := by
      rw [show archRep r (X.table N.quotient) v =
        (archRep r X v).table (N.quotient.comp (r.loc (.infinite v))) from rfl]
      exact (archRep r X v).subsingleton_H_table _ (hN v) (by omega)
    exact h.elim ..
  refine ⟨_, inferInstance, inferInstance, X.tableUnit N.quotient, X.killedBy_table _ k,
    (X.tableSES _).injective, proj_injective _ _ _ ha ?_⟩
  rw [proj_map, hx, map_zero]

end Efface

section Coind
variable {L : Type} [Field L] [NumberField L] [Places L] [Algebra K L]
    (i : AlgebraicClosure K →ₐ[K] AlgebraicClosure L) (s : Ref L)
    {X Y : CRep ℤ (GalAbs L)} (f : X ⟶ Y)

local notation "φ" => GalAbs.restrict i
local notation "hi" => GalAbs.restrict_isOpenEmbedding i

lemma surj_rel_coind
    (ha : Surjective (arch s Y 1))
    (hs : ∀ y, KerArch s Y y → ∃ x, f.H 2 x = y ∧ KerArch s X x) :
    Surjective ((relH r 2).map (f.coind φ hi)) := by
  intro a
  have ka := (proj_range r (Y.coind φ hi) 2 _).mpr ⟨a,rfl⟩
  obtain ⟨x,hx,kx⟩ := hs _ ((shapiro_kerArch i r s Y 2 _).mpr ka)
  obtain ⟨u,rfl⟩ := (ConcreteCategory.bijective_of_isIso (shapiroH φ hi X 2).hom).2 x
  obtain ⟨b,rfl⟩ := (proj_range r _ 2 u).mp ((shapiro_kerArch i r s X 2 u).mp kx)
  refine ⟨b, proj_injective _ _ 1 (arch_surj_coind i r s _ _ ha) ?_⟩
  change proj r _ 2 _ = proj r _ 2 _
  rw [proj_map]
  apply (ConcreteCategory.bijective_of_isIso (shapiroH φ hi Y 2).hom).1
  exact (ConcreteCategory.congr_hom (shapiroH_naturality φ hi f 2) _).trans hx

lemma right_rel_coind (p : Nat.Primes) :
    Right (relH r 2) p ((muRep L p.val).coind φ hi) := by
  refine right_coind φ hi (muRep.isCyclicOf _ _) fun U h => ?_
  obtain ⟨E,_,_,_,j,hu,-⟩ := GalAbs.exists_extension U h
  let := NumberField.of_module_finite L E
  let := Places.canonical E
  exact ⟨_,_,_,_,GalAbs.restrict_isOpenEmbedding j, hu.le,
    surj_rel_coind r i (Ref.canon L) _ (arch_surj_mu _ _) (trace_kerArch j _ _)⟩

end Coind

lemma test_relative (p : Nat.Primes) : Test p (Right (relH r 2) p) := by
  refine ⟨muRep K p.val, inferInstance, muRep.isCyclicOf _ _, ?_⟩
  intro U h _
  obtain ⟨L,_,_,_,i,hu,-⟩ := GalAbs.exists_extension U h
  let := NumberField.of_module_finite K L
  let := Places.canonical L
  have hi := GalAbs.restrict_isOpenEmbedding i
  exact ⟨_,_,_,inferInstance,_,hi,hu,
    Right.iso ((coindFunctor _ hi).mapIso (muRep.restrictIso _ i)) (right_rel_coind r i p)⟩

variable [Finite M] [DiscreteTopology M]

lemma vanish_relative (j : ℤ) (hj : 2 < j) : Subsingleton ((relH r j).obj M) :=
  (strict_relative r).vanish (efface_relative r) (test_relative r) j hj

public theorem arch_bijective (j : ℤ) (hj : 2 < j) : Bijective (arch r M j) := by
  rw [show arch r M j = archEquiv r M j ∘ archH r M j from
    (funext (archEquiv_archH r M j)).symm]
  refine (archEquiv r M j).bijective.comp ⟨?_, ?_⟩
  · rw [injective_iff_map_eq_zero]
    intro x hx
    obtain ⟨y,rfl⟩ := ((mappingFiber.exact₂ ((archNat r).app M) j).ex x).mp hx
    have hy : y = 0 := (vanish_relative r M j hj).elim ..
    rw [hy,map_zero]
  · intro y
    exact ((mappingFiber.exact₃ ((archNat r).app M) j).ex y).mp
      ((vanish_relative r M (j+1) (by omega)).elim ..)

end BSD.Common.PTHigh

end
end OAI.NumberTheory.BirchSwinnertonDyer
