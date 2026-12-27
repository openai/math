module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.ShapiroCompact
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.MackeyH
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.CompactSES
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.CRep.DiscSquare
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.LocalExtension

/-!
# Shapiro across allowed field extensions

Comparison on absolute, restricted-ramification, local and unramified
cohomology, including compatibility with the localization maps.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common
open _root_.CategoryTheory CategoryTheory Function _root_.HomologicalComplex HomologicalComplex

variable {K L : Type} [Field K] [Field L] [NumberField K] [NumberField L]
    [Places K] [Places L] [Algebra K L]

section Unram
variable {v : FPlace K} {w : FPlace L} (hw : w.below K = v)

abbrev fbelow (hw : w.below K = v) :
    (Place.finite w).below K = Place.finite v := congrArg Place.finite hw

include hw in
lemma p_eq_of_below : w.p = v.p := by
  rw [← hw, FPlace.p_below]

/-- Restriction on the unramified quotient, defined via a section. -/
def unramRestrict : Multiplicative ZHat →ₜ* Multiplicative ZHat :=
  (localDegreeMap v.Completion).comp ((localRestrict (fbelow hw)).comp
    (localFrobSection w.Completion))

lemma localRestrict_mem_inertia (σ : GalAbs w.Completion) :
    localRestrict (fbelow hw) σ ∈ localInertia v.Completion ↔ σ ∈ localInertia w.Completion := by
  let : NormedAlgebra v.Completion w.Completion :=
    (Place.finite w).completionAlg (fbelow hw)
  exact restrict_mem_localInertia (F := v.Completion) (E := w.Completion)
    (localLift (fbelow hw)) σ

lemma unramRestrict_degree (σ) :
    unramRestrict hw (localDegreeMap w.Completion σ) =
      localDegreeMap v.Completion (localRestrict (fbelow hw) σ) := by
  change localDegreeMap v.Completion (localRestrict (fbelow hw)
    (localFrobSection w.Completion _)) = _
  symm
  rw [← div_eq_one, ← map_div, ← map_div, localDegreeMap_eq_one_iff,
    localRestrict_mem_inertia hw]
  exact div_frobSection_mem_inertia _ _

lemma unramRestrict_isOpenEmbedding : Topology.IsOpenEmbedding (unramRestrict hw) := by
  refine .of_continuous_injective_isOpenMap (unramRestrict hw).continuous ?_ ?_
  · rw [injective_iff_map_eq_one]
    intro d
    obtain ⟨σ,rfl⟩ := localDegreeMap_surjective w.Completion d
    rw [unramRestrict_degree hw, localDegreeMap_eq_one_iff, localDegreeMap_eq_one_iff,
      localRestrict_mem_inertia hw]
    exact id
  · apply IsOpenMap.of_comp (localDegreeMap w.Completion).continuous
      (localDegreeMap_surjective w.Completion)
    have : unramRestrict hw ∘ localDegreeMap w.Completion =
        localDegreeMap v.Completion ∘ localRestrict (fbelow hw) :=
      funext (unramRestrict_degree hw)
    change IsOpenMap (unramRestrict hw ∘ localDegreeMap w.Completion)
    rw [this]
    exact (localDegreeMap_isOpenQuotientMap v.Completion).isOpenMap.comp
      (localRestrict_isOpenEmbedding (fbelow hw)).isOpenMap

end Unram

variable (i : AlgebraicClosure K →ₐ[K] AlgebraicClosure L)
    {S : Finset Nat.Primes} (h : FieldUnram K L S)
    (r : Ref K) (s : Ref L)

open GalRam
open Ref (translator)

namespace CRep
variable {R : Type} [CommRing R]
    (M : CRep R (GalS L S))

abbrev shapiroRam (j : ℤ) :
    (M.coindRam i h).H j ≅ M.H j :=
  shapiroH _ _ M j

/-- Shapiro on compact cohomology via the ambient comparison. -/
def compactShapiro (j : ℤ) :
    (M.coindRam i h).Hc r j ≅ M.Hc s j :=
  have := quasiIso_ambientCompactRes (M := M.coindRam i h) r
  have := quasiIso_ambientCompactRes (M := M) s
  have := M.ambientCompactShapiro_quasiIso i h r s
  (asIso (homologyMap ((M.coindRam i h).ambientCompactRes r) j)).symm ≪≫
    asIso (homologyMap (M.ambientCompactShapiro i h r s) j) ≪≫
    asIso (homologyMap (M.ambientCompactRes s) j)

section Place

variable {v : Place K} {w : Place L} (hw : w.below K = v)

/-- Component at a place. -/
def shapiroPlace (hw : w.below K = v) (j : ℤ) :
    ((M.coindRam i h).loc r v).H j ⟶ (M.loc s w).H j :=
  shapiroAtH _ _ _ _ (localRestrict hw) _ (translator_comm i S r s hw) M j

lemma shapiroPlace_bijective {A : Type} {z : A → Place L} (hz : Above v z) (j : ℤ) :
    Bijective (fun x a => M.shapiroPlace i h r s (hz.below a) j x) :=
  shapiroAtH_bijective _ (hz.mackeyRam i h r s) (fun _ => localRestrict_isOpenEmbedding _) M j

lemma loc_shapiroPlace (j : ℤ) :
    (M.coindRam i h).locAtH r v j ≫ M.shapiroPlace i h r s hw j =
      (M.shapiroRam i h j).hom ≫ M.locAtH s w j :=
  restH_shapiroAtH _ _ _ _ _ _ _ _ _

lemma locH_shapiro_zero (j : ℤ) (x) :
    (M.coindRam i h).locH r j x = 0 ↔ M.locH s j ((M.shapiroRam i h j).hom x) = 0 := by
  have e (v : SPlace K S) (w : SPlace L S) (hw : SPlace.below K w = v) :
      M.shapiroPlace i h r s (congrArg Subtype.val hw) j
        ((M.coindRam i h).localProj r v j ((M.coindRam i h).locH r j x)) =
        M.localProj s w j (M.locH s j ((M.shapiroRam i h j).hom x)) := by
    rw [← ModuleCat.comp_apply ((M.coindRam i h).locH r j),
      ← ModuleCat.comp_apply (M.locH s j), locH_proj, locH_proj]
    exact ConcreteCategory.congr_hom (loc_shapiroPlace ..) x
  constructor
  · intro hx
    refine localH_ext _ _ fun w => ?_
    rw [← e _ w rfl, hx, map_zero, map_zero, map_zero]
  · intro hx
    refine localH_ext _ _ fun v => ?_
    apply (M.shapiroPlace_bijective i h r s (Above.fiberS L v) j).1
    funext w
    beta_reduce
    rw [e v w.val w.prop, hx, map_zero, map_zero, map_zero]

lemma locH_injective_coind (j : ℤ) (hinj : Injective (M.locH s j)) :
    Injective ((M.coindRam i h).locH r j) := by
  rw [injective_iff_map_eq_zero]
  intro x hx
  apply (ConcreteCategory.bijective_of_isIso (M.shapiroRam i h j).hom).1
  rw [map_zero]
  exact (injective_iff_map_eq_zero _).mp hinj _ ((locH_shapiro_zero ..).mp hx)

end Place

section Absolute

/-- Absolute Shapiro for a coinduction on GalS. -/
def shapiroAbs (j : ℤ) :
    (M.coindRam i h).absGal.H j ⟶ M.absGal.H j :=
  shapiroAtH (GalRam.restrict S i) _ (proj K S) (proj L S) (GalAbs.restrict i) 1
    (fun e => by rw [mul_one, one_mul, restrict_proj]) M j

lemma shapiroAbs_bijective (j : ℤ) : Bijective (M.shapiroAbs i h j) := by
  refine shapiroAtH_pullback _ _ _ _ _ _ _ (GalAbs.restrict_isOpenEmbedding i)
    (proj_surjective K _) (fun h' d he => ?_) M j
  rw [mul_one, one_mul] at he
  obtain ⟨e,h1,h2⟩ := restrict_lift i h d h' he.symm
  exact ⟨e,h2,h1⟩

lemma loc_shapiroAbs {v : Place K} {w : Place L} (hw : w.below K = v) (j : ℤ) :
    (M.coindRam i h).absGal.restH (r.loc v) j ≫ M.shapiroPlace i h r s hw j =
      M.shapiroAbs i h j ≫ M.absGal.restH (s.loc w) j := by
  rw [restH_mapH, restH_mapH, shapiroPlace, shapiroAbs, shapiroAtH, shapiroAtH]
  refine mapH_square _ _ _ _ _ (Ref.translator_comm i r s hw) _ _ _ _ ?_ _
  intro x
  change x.1 (1 * _) = x.1 _
  rw [one_mul]
  rfl

variable {M} in
lemma shapiroAbs_naturality {N : CRep R (GalS L S)} (f : M ⟶ N) (j : ℤ) :
    (f.coindRam i h).absGal.H j ≫ N.shapiroAbs i h j =
      M.shapiroAbs i h j ≫ f.absGal.H j :=
  shapiroAtH_naturality _ _ _ _ _ _ _ _ _

end Absolute

variable {M} in
lemma shapiroPlace_naturality {N : CRep R (GalS L S)}
    (f : M ⟶ N) {v : Place K} {w : Place L} (hw : w.below K = v) (j : ℤ) :
    ((f.coindRam i h).loc r v).H j ≫ N.shapiroPlace i h r s hw j =
      M.shapiroPlace i h r s hw j ≫ (f.loc s w).H j :=
  shapiroAtH_naturality _ _ _ _ _ _ _ _ _

section Out
variable {v : FPlace K} (hv : v.p ∉ S)
    {w : FPlace L} (hw : w.below K = v)

include hv hw in
lemma notMem_of_below : w.p ∉ S := by rw [p_eq_of_below hw]; exact hv

include hv in
lemma translator_comm_unram (z) :
    GalRam.restrict S i (unramLoc S s w z) * proj K S (translator i r s (fbelow hw)) =
      proj K S (translator i r s (fbelow hw)) * unramLoc S r v (unramRestrict hw z) := by
  obtain ⟨σ,rfl⟩ := localDegreeMap_surjective w.Completion z
  rw [unramRestrict_degree hw, unramLoc_degree _ _ (notMem_of_below hv hw),
    unramLoc_degree _ _ hv]
  exact translator_comm i S r s (fbelow hw) σ

def shapiroUnram (j : ℤ) :
    ((M.coindRam i h).unram r v).H j ⟶ (M.unram s w).H j :=
  shapiroAtH _ _ _ _ (unramRestrict hw) _ (translator_comm_unram i r s hv hw) M j

abbrev unramH (X : CRep R (GalS K S)) (r : Ref K) {v : FPlace K} (hv : v.p ∉ S) (j : ℤ) :
    (X.unram r v).H j ⟶ (X.loc r (.finite v)).H j :=
  homologyMap (X.unramInflate r v hv) j

/-- Unramified classes. -/
def IsUnram (X : CRep R (GalS K S)) (r : Ref K) {v : FPlace K} (hv : v.p ∉ S)
    {j : ℤ} (x : (X.loc r (.finite v)).H j) : Prop :=
  x ∈ Set.range (X.unramH r hv j)

lemma shapiroUnram_bijective (j : ℤ) :
    Bijective (fun x (z : {z : FPlace L // z.below K = v}) =>
      M.shapiroUnram i h r s hv z.prop j x) := by
  let I := {z : FPlace L // z.below K = v}
  have sq : IsCMackey (GalRam.restrict S i) (unramLoc S r v)
      (fun z : I => unramLoc S s z.val)
      (fun z => unramRestrict z.prop)
      (fun z => proj K S (translator i r s (fbelow z.prop))) :=
    ((Above.fiberF L v).mackeyRam i h r s).quotient _ _
      (localDegreeMap_surjective v.Completion) (fun z => localDegreeMap_surjective z.val.Completion)
      (unramLoc_degree _ _ hv)
      (fun z => unramLoc_degree _ _ (notMem_of_below hv z.prop))
      (fun z => unramRestrict_degree z.prop)
  exact shapiroAtH_bijective _ sq (fun z => unramRestrict_isOpenEmbedding z.prop) M j

lemma unramH_mapH (X : CRep R (GalS K S)) (j : ℤ) :
    X.unramH r hv j = mapH _ (X.unramHom r v hv) j := rfl

lemma shapiro_unramH (j : ℤ) :
    (M.coindRam i h).unramH r hv j ≫ M.shapiroPlace i h r s (fbelow hw) j =
      M.shapiroUnram i h r s hv hw j ≫ M.unramH s (notMem_of_below hv hw) j := by
  rw [unramH_mapH, unramH_mapH, shapiroPlace, shapiroUnram, shapiroAtH, shapiroAtH]
  refine mapH_square _ _ _ _ 1 (fun e => by
    rw [mul_one, one_mul]
    exact unramRestrict_degree hw e) _ _ _ _ ?_ j
  intro x
  rw [map_one, Module.End.one_apply]
  rfl

lemma isUnram_coind {j : ℤ} (x : ((M.coindRam i h).loc r (.finite v)).H j) :
    (M.coindRam i h).IsUnram r hv x ↔
      ∀ (w : FPlace L) (hw : w.below K = v),
        M.IsUnram s (notMem_of_below hv hw) (M.shapiroPlace i h r s (fbelow hw) j x) := by
  constructor
  · rintro ⟨y,rfl⟩ w hw
    exact ⟨_, (ConcreteCategory.congr_hom (M.shapiro_unramH i h r s hv hw j) y).symm⟩
  · intro hu
    choose y hy using hu
    obtain ⟨u,he⟩ := (M.shapiroUnram_bijective i h r s hv j).2 (fun z => y z.val z.prop)
    refine ⟨u, (M.shapiroPlace_bijective i h r s (Above.fiberF L v) j).1 ?_⟩
    funext z
    refine (ConcreteCategory.congr_hom (M.shapiro_unramH i h r s hv z.prop j) u).trans ?_
    rw [ModuleCat.comp_apply]
    exact (congrArg _ (congrFun he z)).trans (hy _ _)

variable {X Y : CRep R (GalS K S)}

lemma unramH_naturality (f : X ⟶ Y) (j : ℤ) :
    X.unramH r hv j ≫ (f.loc r (.finite v)).H j =
      (f.unram r v).H j ≫ Y.unramH r hv j :=
  homologyMap_square (unramInflate_naturality r v hv f).symm j

variable {r hv} in
lemma IsUnram.map (f : X ⟶ Y) {j : ℤ} {x : (X.loc r (.finite v)).H j}
    (hx : X.IsUnram r hv x) : Y.IsUnram r hv ((f.loc r (.finite v)).H j x) := by
  obtain ⟨u,rfl⟩ := hx
  exact ⟨_, (ConcreteCategory.congr_hom (unramH_naturality _ _ f j) u).symm⟩

lemma isUnram_pi {I : Type} (X : I → CRep R (GalS K S)) {j : ℤ}
    (x : ((pi X).loc r (.finite v)).H j) :
    (pi X).IsUnram r hv x ↔
      ∀ a, (X a).IsUnram r hv (((pi.π X a).loc r (.finite v)).H j x) := by
  refine ⟨fun hx _ => hx.map _, fun hx => ?_⟩
  choose y hy using hx
  obtain ⟨u,he⟩ := (pi.H_bijective (fun a => (X a).unram r v) j).2 y
  refine ⟨u, (pi.H_bijective (fun a => (X a).loc r (.finite v)) j).1 (funext fun a => ?_)⟩
  exact (ConcreteCategory.congr_hom (unramH_naturality r hv (pi.π X a) j) u).trans
    ((congrArg _ (congrFun he a)).trans (hy a))

end Out
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.CRep
