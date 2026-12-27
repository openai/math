module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Inclusion
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.GS.Label
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.WeilBasic
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.GS.Isogeny
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.FiberProd
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.HomDescent

/-!
# The trace and its kernel

For a finite extension L/K, K perfect, we show that (whenever defined)
restriction of scalars on commutative group schemes also gives a **left**
adjoint. In particular there is a trace morphism on groups from K.
For abelian varieties we construct the trace kernel as an AV and give
the isogeny relation.
-/

public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open CategoryTheory

namespace BSD.Common

open scoped WeilSep

variable {K L : Type} [Field K] [PerfectField K] [Field L] [Algebra K L]
  [FiniteDimensional K L]
variable {S : Type} [CommRing S] {f : K →+* S}

local notation "η" => algebraMap K L
local notation "Ω" => AlgebraicClosure K

namespace GS

variable {X : GS L} [HasRes K X] {Y : GS K}

private lemma descends_sum {W : GS K} (u : W.HomOver Y L) :
    ∃ v : W ⟶ Y, v.baseChange Ω = ∑ i : L →ₐ[K] Ω, u.mapOver i := by
  apply hom_descent
  intro σ
  change mapOverAddHom _ _ σ.toAlgHom _ = _
  rw [map_sum]
  refine Eq.trans (Finset.sum_congr rfl (fun i _ => ?_))
    (Equiv.sum_comp (AlgEquiv.arrowCongr .refl σ) (fun i : L →ₐ[K] Ω => u.mapOver i))
  exact u.mapOver_mapOver i σ.toAlgHom

@[expose, instance_reducible] def resAdjLeftHom :
    (X.res K ⟶ Y) →+ (X ⟶ Y.bc η) where
  toFun u := X.resIncl K ≫ u.bc η
  map_zero' := show X.resIncl K ≫ 0 = _ from Limits.comp_zero
  map_add' u v := Preadditive.comp_add _ _ _ _ (u.bc η) (v.bc η)

lemma resIns_comp (u : X.res K ⟶ Y) (i : L →+* S) (h : i.comp η = f) :
    X.resIns f i h ≫ u.bc f = (resAdjLeftHom u).bc i ≫ (Y.bcEq h).hom := by
  subst f; rfl

lemma injective_resAdjLeftHom :
    Function.Injective (resAdjLeftHom (K := K) (X := X) (Y := Y)) := by
  intro u v e
  apply baseChange_injective (L := Ω)
  apply X.resIns_ext (RingPushout.embeddings K L Ω)
  intro i
  rw [resIns_comp, resIns_comp, e]

omit [PerfectField K] [FiniteDimensional K L] in
private lemma summand (u : X ⟶ Y.bc η) (i : L →+* S) (h : i.comp η = f) :
    (X.resEval K ≫ u).bcMap i h =
      X.resCoord f i h ≫ u.bc i ≫ (Y.bcEq h).hom := by
  subst f; rw [resCoord_eq]; rfl

lemma surjective_resAdjLeftHom :
    Function.Surjective (resAdjLeftHom (K := K) (X := X) (Y := Y)) := by
  intro u
  obtain ⟨v, hv⟩ := descends_sum (X.resEval K ≫ u)
  refine ⟨v, ?_⟩
  let h := RingPushout.embeddings K L Ω
  let i : L →ₐ[K] Ω := IsAlgClosed.lift
  change v.bc _ = ∑ j : L →ₐ[K] Ω, (X.resEval K ≫ u).bcMap _ (h.pi_comm j) at hv
  apply bc_injective_ff (ff_field i.toRingHom)
  apply (cancel_mono (Y.bcEq (h.pi_comm i)).hom).mp
  refine (resIns_comp v _ (h.pi_comm i)).symm.trans ?_
  rw [hv, Preadditive.comp_sum, Finset.sum_eq_single i]
  · rw [summand, ← Category.assoc, resIns_resCoord, Category.id_comp]
  · intro j _ hj
    rw [summand, ← Category.assoc, resIns_resCoord_zero _ _ _
      (offDiag_eq_one_of_split h (Ne.symm hj)), Limits.zero_comp]
  · simp

/-- Left adjunction, from the diagonal inclusion. -/
@[expose] def resAdjLeft : (X.res K ⟶ Y) ≃+ (X ⟶ Y.bc η) :=
  AddEquiv.ofBijective _ ⟨injective_resAdjLeftHom, surjective_resAdjLeftHom⟩

lemma resAdjLeft_apply (u : X.res K ⟶ Y) :
    resAdjLeft u = X.resIncl K ≫ u.bc η := rfl

lemma resAdjLeft_comp {Y' : GS K} (u : X.res K ⟶ Y) (v : Y ⟶ Y') :
    resAdjLeft (u ≫ v) = resAdjLeft u ≫ v.bc η := rfl

lemma resAdjLeft_resMap {X' : GS L} [HasRes K X'] (v : X' ⟶ X) (u : X.res K ⟶ Y) :
    resAdjLeft (resMap K v ≫ u) = v ≫ resAdjLeft u := by
  change (X'.resIncl K ≫ (resMap K v).bc η) ≫ u.bc η = _
  rw [resIncl_resMap]
  rfl

variable {ι : Type} [Fintype ι] {a : ι → L →+* S}

lemma split_corestriction (h : RingPushout η f (.pi a) (.pi fun _ => .id S))
    (u : X ⟶ Y.bc η) :
    (resAdjLeft.symm u).bc f =
      ∑ i, X.resCoord f _ (h.pi_comm i) ≫ u.bc (a i) ≫ (Y.bcEq (h.pi_comm i)).hom := by
  obtain ⟨v, rfl⟩ := resAdjLeft.surjective u
  rw [AddEquiv.symm_apply_apply, ← Category.id_comp (v.bc f), ← X.sum_resCoord_resIns h,
    Preadditive.sum_comp]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Category.assoc, resIns_comp]
  rfl

variable (Y) [HasRes K (Y.bc (algebraMap K L))]

variable (L) in
/-- The trace is the counit of the left adjunction. -/
@[expose] def resTrace : (Y.bc η).res K ⟶ Y := resAdjLeft.symm (𝟙 _)

lemma resIncl_resTrace :
    (Y.bc η).resIncl K ≫ (Y.resTrace L).bc η = 𝟙 _ :=
  resAdjLeft.apply_symm_apply _

lemma resTrace_split (h : RingPushout η f (.pi a) (.pi fun _ => .id S)) :
    (Y.resTrace L).bc f = ∑ i, Y.resBCoord f _ (h.pi_comm i) :=
  split_corestriction h (𝟙 _)

lemma resTrace_naturality {Y' : GS K} [HasRes K (Y'.bc η)] (u : Y ⟶ Y') :
    Y.resTrace L ≫ u = resMap K (u.bc η) ≫ Y'.resTrace L := by
  apply resAdjLeft.injective
  rw [resTrace, resTrace, resAdjLeft_comp, resAdjLeft_resMap]
  simp

lemma resUnit_resTrace :
    Y.resUnit L ≫ Y.resTrace L = Module.finrank K L • 𝟙 Y := by
  apply baseChange_injective (L := Ω)
  dsimp only
  rw [NatHom.comp_baseChange, NatHom.nsmul_baseChange]
  unfold NatHom.baseChange
  rw [resTrace_split Y (RingPushout.embeddings K L Ω), Preadditive.comp_sum]
  simp only [resUnit_resBCoord, Finset.sum_const, Finset.card_univ, AlgHom.card]
  rfl

end GS

namespace GS

variable {ι : Type} [Fintype ι]

private lemma bijective_ker_pi {W V : Type} [AddCommGroup W] [AddCommGroup V]
    (p : W →+ V) (e : W ≃+ (ι → V)) (h : ∀ x, p x = ∑ i, e x i) (m : ι) :
    Function.Bijective (fun (x : p.ker) (i : {i // i ≠ m}) => e x.val i.val) := by
  classical
  have hh (x : W) :
      x ∈ p.ker ↔ e x m = - ∑ i : {i // i ≠ m}, e x i.val := by
    rw [AddMonoidHom.mem_ker, h, Fintype.sum_eq_add_sum_subtype_ne _ m,
      add_eq_zero_iff_eq_neg]
  constructor
  · intro x y hxy
    apply Subtype.ext
    apply e.injective
    funext i
    by_cases hi : i = m
    · subst i
      rw [(hh _).mp x.property, (hh _).mp y.property]
      exact congrArg Neg.neg (Finset.sum_congr rfl fun i _ => congrFun hxy i)
    · exact congrFun hxy ⟨i, hi⟩
  · intro y
    obtain ⟨x, hx⟩ := e.surjective (fun i => if hi : i ≠ m then y ⟨i, hi⟩ else -∑ j, y j)
    have hx' (i : {i // i ≠ m}) : e x i.val = y i := by simp only [hx, _root_.dite_eq_left i.property]
    refine ⟨⟨x, (hh _).mpr ?_⟩, funext hx'⟩
    simp only [hx']
    simp [hx]

variable (Y : GS K) [HasRes K (Y.bc (algebraMap K L))]
variable {a : ι → L →+* S}

/-- The kernel becomes the product with one (arbitrary) factor omitted. -/
def kerTraceSplit (h : RingPushout η f (.pi a) (.pi fun _ => .id S)) (m : ι) :
    (ker (Y.resTrace L)).bc f ≅ pi (fun _ : {i // i ≠ m} => Y.bc f) :=
  isoOfBijective (piLift fun i =>
    (kerι (Y.resTrace L)).bc f ≫ Y.resBCoord f _ (h.pi_comm i.val)) (fun g =>
      bijective_ker_pi (((Y.resTrace L).bc f).app g) (isoPt (Y.resBSplit h) g)
        (fun x => by rw [Y.resTrace_split h, sum_app]; rfl) m)

lemma kerTraceSplit_π (h : RingPushout η f (.pi a) (.pi fun _ => .id S)) (m : ι)
    (i : {i // i ≠ m}) :
    (Y.kerTraceSplit h m).hom ≫ piπ _ i =
      (kerι (Y.resTrace L)).bc f ≫ Y.resBCoord f _ (h.pi_comm i.val) := by rfl

instance [Y.IsAV] : (ker (Y.resTrace L)).IsAV := by
  let h := RingPushout.embeddings K L Ω
  have := IsAV.of_iso (Y.kerTraceSplit h IsAlgClosed.lift)
  exact .of_bc _ (algebraMap K Ω)

lemma isogeny_ker_prod {X Z : GS S} (π : X ⟶ Z) (i : Z ⟶ X) (n : ℕ) (hn : 0 < n)
    (h : i ≫ π = n • 𝟙 Z) :
    NatHom.IsIsogeny ((prodFst (ker π) Z ≫ kerι π) + prodSnd (ker π) Z ≫ i) := by
  let j := (prodFst (ker π) Z ≫ kerι π) + prodSnd (ker π) Z ≫ i
  have hj : j ≫ π = n • prodSnd (ker π) Z := by
    simp only [j, Preadditive.add_comp, Category.assoc, kerι_comp, h,
      Preadditive.comp_nsmul]
    simp
  let q : X ⟶ ker π := kerLift ((n • 𝟙 X) - π ≫ i) (by
    rw [Preadditive.sub_comp, Preadditive.nsmul_comp, Category.assoc, h, Preadditive.comp_nsmul]
    simp)
  have hq : q ≫ kerι π = (n • 𝟙 X) - π ≫ i := rfl
  have h₁ : j ≫ q = n • prodFst (ker π) Z := by
    rw [← cancel_mono (kerι π), Category.assoc, hq, Preadditive.comp_sub,
      Preadditive.comp_nsmul, Category.comp_id, ← Category.assoc, hj,
      Preadditive.nsmul_comp, Preadditive.nsmul_comp]
    dsimp only [j]
    rw [smul_add, add_sub_cancel_right]
  refine ⟨n, hn, prodLift q π, prod_ext ?_ ?_, ?_⟩
  · rw [Preadditive.nsmul_comp, Category.id_comp]
    exact h₁
  · rw [Preadditive.nsmul_comp, Category.id_comp]
    exact hj
  · rw [Preadditive.comp_add]
    change q ≫ kerι π + π ≫ i = _
    rw [hq, sub_add_cancel]

end GS

namespace AV

variable (L) (A : AV K)

abbrev resTrace : ((A.bc η).res K).Hom A := A.toGS.resTrace L

/-- The abelian variety `ker(trace)`. -/
@[expose, instance_reducible] def traceKernel : AV K where
  toGS := GS.ker (A.toGS.resTrace L)
  isAV := inferInstance

abbrev traceKernelι :
    (A.traceKernel L).Hom ((A.bc η).res K) :=
  GS.kerι (A.resTrace L)

lemma traceKernel_isogenous :
    ((A.traceKernel L).prod A).toGS.Isogenous ((A.bc η).res K).toGS :=
  ⟨_, GS.isogeny_ker_prod _ _ _ Module.finrank_pos (A.toGS.resUnit_resTrace (L := L))⟩

end AV

end BSD.Common

end OAI.NumberTheory.BirchSwinnertonDyer
