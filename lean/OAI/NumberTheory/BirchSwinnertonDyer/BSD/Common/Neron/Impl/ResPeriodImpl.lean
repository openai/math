module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.WeilBasic
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Lie
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.LocalExtension
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.BaseChange
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Model
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Period
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.LocalInt
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.FPlace.Fiber
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.GS.IsResEval.Smooth
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Tensor
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.LocalRam
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.LocalLattice
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.GS.Neutral
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.GS.ArchRes


noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Neron.Impl
open Function CategoryTheory AlgebraicGeometry GS
open scoped LocalIntAlgebra

/-- Tamagawa numbers preserved when Néron models are related by Weil restriction. -/
@[expose] public def TamOfModelRes : Prop :=
  ∀ {F L : Type} [NontriviallyNormedField F] [LocalFld F]
    [NontriviallyNormedField L] [LocalFld L] [NormedAlgebra F L]
    (X : AV F) (A : AV L)
    {u : X.localNeron.scheme.bc (algebraMap _ _) ⟶ A.localNeron.scheme},
    IsResEval u → X.localTamagawa = A.localTamagawa

/-! ## Restriction of scalars over local fields -/

variable {F : Type} [NontriviallyNormedField F] [LocalFld F]

attribute [local instance] LocalFld.finiteDimensional

section Local
variable (F) {L : Type} [NontriviallyNormedField L] [LocalFld L]
    [NormedAlgebra F L] (A : AV L)

local notation "R" => LocalInt F
local notation "S" => LocalInt L
local notation "i" => algebraMap (LocalInt F) (LocalInt L)
local notation "j" => algebraMap F L

public lemma model_outputs :
    (∀ x, A.toGS.resLie F x ∈ A.localLie ↔ x ∈ (A.res F).localLie) ∧
    (TamOfModelRes → (A.res F).localTamagawa = A.localTamagawa) ∧
    ∃ u : (A.res F).localNeron.scheme.bc (i) ⟶ A.localNeron.scheme, IsResEval u := by
  let M := (A.res F).localNeron
  let N := A.localNeron
  let P := M.bc (i) (j) rfl
  obtain ⟨u,he⟩ := (A.localNeron_spec.existsUnique_extends (N := P)
    (inferInstanceAs ((M.scheme.bc (i)).IsSmooth)) (A.resEval F)).exists
  change M.scheme.bc (i) ⟶ N.scheme at u

  -- Scheme-theoretic Weil restriction, by first checking on smooth tests.
  have hu : IsResEval u := by
    apply IsResEval.of_smooth
    intro Z hZ
    have hZ' : Smooth (Z.model.bc (i)).obj.hom := by
      change Smooth (Limits.pullback.snd Z.scheme.hom (spMap (i)))
      infer_instance
    apply ((A.localNeron_spec.ump_scheme _ ⟨_, hZ'⟩).of_comp_iff' _).mp
    refine ((congrArg Bijective (funext ?_)).mpr
      ((Sch.resAdj (Z.bc (algebraMap R F)) A.toGS.space).symm.bijective.comp
        ((A.res F).localNeron_spec.ump_scheme _ ⟨Z.model, hZ⟩)))
    intro f
    exact congrArg (fun g => ((f.bc (i)).bc (algebraMap S L)) ≫ g)
      (congr($(he).space))

  refine ⟨?_, fun h => h _ _ hu, ⟨u,hu⟩⟩

  -- It follows that u also induces an isomorphism on Lie algebras, compatible with generic fibers.
  have := hu.hasRes
  let e := (lieEquiv hu.iso).trans (N.scheme.resLie R)
  have h (x : M.scheme.Lie) : N.lie (e x) = A.toGS.resLie F (M.lie x) := by
    have he' : e x = u.lie (M.scheme.lieExtend S x) := by
      change N.scheme.resLie R ((resLift u).lie x) = _
      rw [resLie_def, ← NatHom.lie_extend, ← LinearMap.comp_apply,
        ← comp_lie, resLift_resEval]
    rw [he']
    exact (he.lie (M.scheme.lieExtend S x)).trans
      (congrArg (A.resEval F).lie (M.lie_bc (i) (j) rfl x))

  intro x
  constructor
  · rintro ⟨y,hy⟩
    obtain ⟨z,rfl⟩ := e.surjective y
    exact ⟨z,(A.toGS.resLie F).injective ((h z).symm.trans hy)⟩
  · rintro ⟨z,rfl⟩
    exact ⟨e z,h z⟩

end Local

/-! ## Products -/

abbrev Phi (X : AV F) := X.special.pts (LocalRes F) ⧸
  (X.special.neutralι.onPts (LocalRes F)).range

def phiMap (X Y : AV F) : (X.toGS ⟶ Y.toGS) →+ (Phi X →+ Phi Y) where
  toFun u := QuotientAddGroup.map _ _ ((X.specialMap Y u).onPts _) (by
    rintro _ ⟨x,rfl⟩
    exact ⟨_, neutralMap_app _ _ x⟩)
  map_zero' := by
    apply AddMonoidHom.ext
    intro z
    induction z using QuotientAddGroup.induction_on with
    | _ x =>
      rw [QuotientAddGroup.map_mk, map_zero]
      rfl
  map_add' u v := by
    apply AddMonoidHom.ext
    intro z
    induction z using QuotientAddGroup.induction_on with
    | _ x =>
      rw [QuotientAddGroup.map_mk, map_add]
      rfl

lemma phiMap_id (X : AV F) (z : Phi X) :
    phiMap X X (𝟙 _) z = z := by
  induction z using QuotientAddGroup.induction_on with
  | _ x => exact congrArg (fun f : X.special ⟶ X.special =>
      (↑(f.onPts _ x) : Phi X)) X.specialMap_id

lemma phiMap_comp (X Y Z : AV F) (u : X.toGS ⟶ Y.toGS) (v : Y.toGS ⟶ Z.toGS)
    (z : Phi X) :
    phiMap X Z (u ≫ v) z = phiMap Y Z v (phiMap X Y u z) := by
  induction z using QuotientAddGroup.induction_on with
  | _ x => exact congrArg (fun f : X.special ⟶ Z.special =>
      (↑(f.onPts _ x) : Phi Z)) (X.specialMap_comp Y Z u v)

public lemma product (X : AV F) {ι : Type} [Fintype ι] (Y : ι → AV F)
    (e : X.toGS ≅ GS.pi fun i => (Y i).toGS) :
    (∀ x, x ∈ X.localLie ↔ ∀ i, (e.hom ≫ piπ _ i).lie x ∈ (Y i).localLie) ∧
    X.localTamagawa = ∏ i, (Y i).localTamagawa := by
  let p i := e.hom ≫ piπ _ i
  let q i := piι _ i ≫ e.inv
  have h : ∑ i, p i ≫ q i = 𝟙 _ := by
    simp_rw [p, q, Category.assoc, ← Category.assoc (piπ _ _)]
    rw [← Preadditive.comp_sum, ← Preadditive.sum_comp, pi_total, Category.id_comp,
      e.hom_inv_id]
  constructor
  · intro x
    refine ⟨fun hx i => X.lie_mem_localLie _ _ hx, fun hx => ?_⟩
    change lieAddHom _ _ (𝟙 _) x ∈ X.localLie
    rw [← h, map_sum, LinearMap.sum_apply]
    exact X.localLie.sum_mem (fun i _ => (Y i).lie_mem_localLie X (q i) (hx i))
  change Nat.card (Phi X) = ∏ i, Nat.card (Phi (Y i))
  rw [← Nat.card_pi]
  refine Nat.card_congr
    ⟨fun x i => phiMap X (Y i) (p i) x, fun y => ∑ i, phiMap (Y i) X (q i) (y i), ?_, ?_⟩
  · intro x
    dsimp only
    simp_rw [← phiMap_comp]
    rw [← AddMonoidHom.finsetSum_apply, ← map_sum, h, phiMap_id]
  · intro y
    funext i
    dsimp only
    rw [map_sum]
    simp_rw [← phiMap_comp, p, q, Category.assoc, Iso.inv_hom_id_assoc]
    rw [Finset.sum_eq_single i]
    · rw [piι_π_same, phiMap_id]
    · intro j _ hj
      rw [piι_π_ne _ hj, map_zero]
      rfl
    · simp

/-! ## Global application -/

variable {k K : Type} [Field k] [NumberField k] [Places k]
  [Field K] [NumberField K] [Places K]
  (A : AV K)

section
variable [Algebra k K] (v : FPlace k)

abbrev places (K : Type) [Field K] [NumberField K] [Places K] [Algebra k K] (v : FPlace k) :=
  {w : FPlace K // w.below k = v}

lemma pushout
    [∀ w : places K v, NormedAlgebra v.Completion w.val.Completion]
    (h : ∀ w : places K v, v.IsCompletionTower w.val) :
    RingPushout (algebraMap k K) (algebraMap k v.Completion)
      (.pi fun w : places K v => algebraMap K w.val.Completion)
      (.pi fun w : places K v => algebraMap v.Completion w.val.Completion) := by
  have hsur (w : FPlace K) (hw : w.below k = v) :
      w ∈ Set.range (fun w : places K v => w.val) := ⟨⟨w,hw⟩,rfl⟩
  let e := FPlace.tensorEquiv _ h Subtype.val_injective hsur
  refine (RingPushout.tensorProduct k v.Completion K).flip.ofEquiv e.toRingEquiv
    (RingHom.ext fun y => funext fun i => ?_)
    (RingHom.ext fun x => e.commutes x)
  exact (FPlace.tensorEquiv_tmul _ h Subtype.val_injective hsur 1 y i).trans
    (by rw [map_one, one_mul]; rfl)

lemma comparison :
    (∀ x, (A.res k).toGS.lieExtend v.Completion x ∈ ((A.res k).locAV v).localLie ↔
      ∀ w : places K v,
        A.toGS.lieExtend w.val.Completion (A.toGS.resLie k x) ∈ (A.locAV w).localLie) ∧
    (TamOfModelRes →
      (A.res k).tamagawa v = ∏ w : places K v, A.tamagawa w) := by
  let := fun w : places K v => w.val.completionAlg w.property
  have hp := pushout v (fun w : places K v => w.val.isCompletionTower w.property)
  obtain ⟨hl, ht⟩ := product ((A.res k).locAV v)
    (fun w : places K v => (A.locAV w).res v.Completion) (A.toGS.resPiBC hp)
  constructor
  · intro x
    refine (hl _).trans (forall_congr' fun w => ?_)
    refine ((model_outputs v.Completion (A.locAV w)).1 _).symm.trans ?_
    exact iff_of_eq (congrArg (· ∈ (A.locAV w).localLie)
      (resLie_resBCMap _ _ (hp.pi_comm w) x))
  · intro h
    exact ht.trans <| Finset.prod_congr rfl fun w _ =>
      (model_outputs v.Completion (A.locAV w)).2.1 h

lemma integralLie_res (x : (A.res k).toGS.Lie) :
    x ∈ (A.res k).integralLieZ ↔ A.toGS.resLie k x ∈ A.integralLieZ := by
  rw [AV.mem_integralLieZ, AV.mem_integralLieZ]
  simp_rw [(comparison A _).1]
  exact ⟨fun h w => h (w.below k) ⟨w, rfl⟩, fun h _ w => h w⟩

public theorem tamagawa_res_of_local (h : TamOfModelRes) :
    (A.res k).tamagawa v = ∏ w : {w : FPlace K // w.below k = v}, A.tamagawa w :=
  (comparison A v).2 h

end

public theorem period_res : (A.res ℚ).period = A.period := by
  refine AV.period_equiv _ _ A.toGS.resArchLie (A.toGS.resLie ℚ)
    A.toGS.resArchLie_archDiagonal ?_ A.toGS.map_resArchLie_archLattice A.toGS.archComponents_res
  ext y
  constructor
  · rintro ⟨x,hx,rfl⟩
    exact (integralLie_res A x).mp hx
  · obtain ⟨x,rfl⟩ := (A.toGS.resLie ℚ).surjective y
    exact fun hy => ⟨x,(integralLie_res A x).mpr hy,rfl⟩

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Neron.Impl
