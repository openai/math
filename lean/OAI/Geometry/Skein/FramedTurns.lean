import OAI.Geometry.Skein.TubePlacement

/-!
Framed turns interpolate the conormals at their endpoints and glue to straight strands to form the
local tangle.
-/

namespace OAI.Geometry.Skein.SectorModel

open Function Set Filter Manifold.PartialDiffeomorph _root_.Manifold
open scoped _root_.Topology _root_.Manifold ContDiff Function Matrix
noncomputable section

open TubePlacement (complexCoords)
open CircleCoordinates.ComplexCoordinates (ComplexPlanePair)
variable {E F : Type} [NormedAddCommGroup E][NormedSpace ℝ E] [FiniteDimensional ℝ E]
 [NormedAddCommGroup F][NormedSpace ℝ F] [FiniteDimensional ℝ F]
open Real ContinuousLinearMap
namespace Reframing

abbrev Endomorphism (E : Type*) [NormedAddCommGroup E][NormedSpace ℝ E] := E→L[ℝ]E

abbrev Automorphism (E : Type*) [NormedAddCommGroup E][NormedSpace ℝ E] := E≃L[ℝ]E

abbrev identity : Endomorphism E := ContinuousLinearMap.id ℝ E

lemma bijective_of_det_ne_zero (L : Endomorphism E) (q : L.det ≠ 0) : Bijective L := by
 change Bijective (L.toLinearMap : E→E)
 rw [← (LinearMap.coe_equivOfIsUnitDet (f := L.toLinearMap) (isUnit_iff_ne_zero.mpr q))]; exact LinearEquiv.bijective _

omit [FiniteDimensional ℝ E] in
lemma det_ne_zero (e : Automorphism E) : e.toContinuousLinearMap.det ≠ 0 :=
  LinearEquiv.isUnit_det' e.toLinearEquiv |>.ne_zero

omit [FiniteDimensional ℝ E] in
lemma det_comp {e f : Endomorphism E} : (e.comp f).det = e.det*f.det := LinearMap.det_comp _ _

omit [FiniteDimensional ℝ E] in
lemma det_identity : (identity : Endomorphism E).det = 1 := LinearMap.det_id

omit [FiniteDimensional ℝ E] in
lemma det_change_pos {e : Endomorphism E} {A : Automorphism E}
    (h : A.toContinuousLinearMap.det*e.det > 0) :
    0 < (e.comp A.symm.toContinuousLinearMap).det := by
 have v := det_comp (e := A.toContinuousLinearMap) (f := A.symm.toContinuousLinearMap); rw [show A.toContinuousLinearMap.comp _ = identity from ContinuousLinearMap.ext fun u => A.apply_symm_apply _ , det_identity] at v; rw [det_comp]; have p : 0 < A.toContinuousLinearMap.det*A.symm.toContinuousLinearMap.det := v ▸ zero_lt_one; rw [gt_iff_lt, mul_pos_iff] at h; rw [mul_pos_iff] at p ⊢; grind

open OAI.Analysis.PositiveDeterminant

theorem exists_path_of_pos (x : Endomorphism E) (p : 0 < x.det) :
    ∃ f : ℝ→ Endomorphism E, ContDiff ℝ ∞ f ∧ (∀ x, 0 < (f x).det) ∧ f 0 = identity ∧ f 1 = x := by
 let P :=
   fun T : Endo E => ∃ f : ℝ→ Endomorphism E, ContDiff ℝ ∞ f ∧ (∀ x, 0 < (f x).det) ∧ f 0 =
     identity ∧ (f 1) = T.toContinuousLinearMap
 suffices h : P x.toLinearMap from h
 refine induction_of_pos (P := P) ?_ ?_ _ p
 · refine ⟨fun _ => identity, contDiff_const, fun x => ?_, rfl, rfl⟩; rw [det_identity]; simp
 rintro T t F v h ⟨f, i, h', z, e⟩
 let b := (1+F v)⁻¹ • -v; let G : ℝ→ Endomorphism E := fun x => identity+ Real.smoothTransition x • ((rankOneUpdate F b).toContinuousLinearMap-identity)
 have k : ContDiff ℝ ∞ G := contDiff_const.add (Real.smoothTransition.contDiff.smul contDiff_const)
 have δ : 0 < 1 + F b := by
   have a:1 + F b=1/(1+F v):= by unfold b; rw [map_smul,map_neg,smul_eq_mul]; field_simp; ring
   rw [a]; exact one_div_pos.mpr h
 have d (x : ℝ) : (G x).toLinearMap = rankOneUpdate F (Real.smoothTransition x • b) := by
   ext u; change u + Real.smoothTransition x • (rankOneUpdate F b u - u) = u + F u • (Real.smoothTransition x • b)
   rw [show _-_ = _ from (show rankOneUpdate F b u-u =
         F u • b from by rw [rankOneUpdate_apply, add_sub_cancel_left]), smul_comm]
 use fun u => (G u).comp (f u), k.clm_comp i
 refine ⟨fun x => ?_, ?_, ?_⟩
 · rw [det_comp]; refine mul_pos ?_ (h' x); change 0 < LinearMap.det _; rw [d, det_rankOneUpdate, map_smul, smul_eq_mul]; by_cases w : 0 ≤ F b; · exact add_pos_of_pos_of_nonneg zero_lt_one (mul_nonneg (Real.smoothTransition.nonneg x) w)
   nlinarith [mul_le_mul_of_nonpos_right (Real.smoothTransition.le_one x) (le_of_lt (lt_of_not_ge w))]
 · rw [z]; simp [G, Real.smoothTransition.zero, identity]
 rw [e]; apply DFunLike.ext; intro t; change G 1 (rankOneUpdate F v (T t)) = _; change (G 1).toLinearMap _ = _; rw [d, Real.smoothTransition.one, one_smul]; unfold b
 change rankOneUpdate F _ (rankOneUpdate F v (T t)) = T t; rw [rankOneUpdate_apply (F := F) (x := rankOneUpdate F v _), rankOneUpdate_apply, map_add, map_smul, smul_eq_mul, smul_smul, (show (F (T t)+F (T t)*F v) *(1+F v)⁻¹ = F (T t) from ?_), smul_neg, add_neg_cancel_right]
 field_simp

-- Smooth path between isos in component.
lemma exists_path_of_same_sign (x y : Automorphism E)
    (p : 0 < x.toContinuousLinearMap.det*y.toContinuousLinearMap.det) :
    ∃ f : ℝ→ Endomorphism E, ContDiff ℝ ∞ f ∧ (∀ x, Bijective (f x)) ∧ f 0 =
      x.toContinuousLinearMap ∧ f 1 = y.toContinuousLinearMap := by
 obtain ⟨f, t, v, i, k⟩ :=
   exists_path_of_pos (y.toContinuousLinearMap.comp x.symm.toContinuousLinearMap) (det_change_pos p)
 refine ⟨fun u => (f u).comp x.toContinuousLinearMap, t.clm_comp contDiff_const, fun u => (bijective_of_det_ne_zero _ (v u).ne').comp x.bijective, by change (f 0).comp _ = _; rw [i]; rfl, ?_⟩
 change (f 1).comp _ = _; rw [k]; exact ContinuousLinearMap.ext fun v => congrArg y (x.symm_apply_apply v)

abbrev NormalPlane := Euclidean 2

variable {b : E→NormalPlane}

structure RegularLevel (E : Type*) [NormedAddCommGroup E][NormedSpace ℝ E] (b : E→NormalPlane) :
    Prop where
 smooth : ContDiff ℝ ∞ b
 surjective x : b x = 0→Surjective (fderiv ℝ b x)

namespace RegularLevel
variable (t : RegularLevel E b) {n : ℕ} (w : Module.finrank ℝ E = n+2)
include t w
open LinearMap (range_eq_top) in
private lemma exists_chart (x : E) (p : b x = 0) :
    ∃ c : Manifold.SmoothPartialEquiv E (SliceModel n) E (SliceModel n), x ∈ c.source ∧ ∀ y ∈
      c.source, (c y).2 = b y ∧ (normalProjection n).comp (c.tangent y) = fderiv ℝ b y := by
 let := FiniteDimensional.complete ℝ E
 let P := fderiv ℝ b x; let S := LinearMap.ker P.toLinearMap; obtain ⟨T, d⟩ := S.exists_isCompl
 let A : S≃L[ℝ]Euclidean n := ContinuousLinearEquiv.ofFinrankEq (by have h := LinearMap.finrank_range_add_finrank_ker P.toLinearMap; rw [range_eq_top.mpr (t.surjective x p), finrank_top] at h; simp only [NormalPlane, Euclidean, finrank_euclideanSpace_fin, S] at h ⊢; omega)
 let C : E→L[ℝ]S := (S.projectionOnto T d).toContinuousLinearMap; let L := A.toContinuousLinearMap.comp C; let F := fun x : E => (L x, b x); let M := L.contDiff.prodMk t.smooth
 have e : IsLocalDiffeomorphAt 𝓘(ℝ, E) 𝓘(ℝ, SliceModel n) ∞ F x := by
    apply Khovanov.DoublePoints.trans_near (F := SliceModel n) (?_) (Eventually.of_forall (fun y => M.contDiffAt)) (L.hasFDerivAt.prodMk ((t.smooth.differentiable (by simp) _).hasFDerivAt));
    · intro y e; have k : y ∈ S := congrArg Prod.snd e; let m := congrArg Prod.fst e; change A (C y) = 0 at m; exact Submodule.disjoint_def.mp d.1 _ k ((Submodule.projectionOnto_apply_eq_zero_iff d).mp (show C y = 0 from map_eq_zero_iff A A.injective|>.mp m))
    simp [Module.finrank_prod, SliceModel, Euclidean, w]
 obtain ⟨c, q, f⟩ := e
 use c, q; intro y h; refine ⟨congrArg Prod.snd (f h).symm, ?_⟩; have i : F =ᶠ[𝓝 y] c := eventuallyEq_of_mem (c.open_source.mem_nhds h) f
 unfold tangent; rw [mfderiv_eq_fderiv, ← i.fderiv_eq, (L.hasFDerivAt.prodMk ((t.smooth.differentiable (by simp) y).hasFDerivAt)).fderiv]; rfl

open Classical in
def sheet : FramedSubmanifold E E n where
  support := b ⁻¹' {0}
  frame x := if b x = 0 then fderiv ℝ b x else 0
  frame_zero_off_support x h := ite_eq_right h
  exists_flattening_chart x h := by
    obtain ⟨c, i, v⟩ := exists_chart t w x h; refine ⟨c, i, fun y p => ?_⟩; rw [(v y p).1]; exact ⟨Iff.rfl, fun s => (ite_eq_left s).trans (v y p).2.symm⟩

@[simp] lemma mem_sheet (x) : x ∈ (t.sheet w).support ↔ b x = 0 := Iff.rfl

lemma frame_sheet (x) (p : b x = 0) : (t.sheet w).frame x = fderiv ℝ b x := by
  classical exact ite_eq_left p
omit w
variable (g : E→Endomorphism NormalPlane) (p : ContDiff ℝ ∞ g) (q : ∀ x, Bijective (g x))

def reframe (g : E→ Endomorphism NormalPlane) (b : E→NormalPlane) := fun x => g x (b x)
include p
omit [FiniteDimensional ℝ E] in
lemma fderiv_reframe (x : E) (k : b x = 0) :
    fderiv ℝ (reframe g b) x = (g x).comp (fderiv ℝ b x) := by
 unfold reframe; rw [( (p.differentiable (by simp) x).hasFDerivAt.clm_apply (t.smooth.differentiable (by simp) x|>.hasFDerivAt)).fderiv]; rw [k]; ext v : 1; simp
include q
omit [FiniteDimensional ℝ E] in
lemma regularLevel_reframe : RegularLevel E (reframe g b) := ⟨p.clm_apply t.smooth, fun x k => by let v : b x = 0 := (q x).1 (k.trans (map_zero _).symm); rw [t.fderiv_reframe g p x v]; exact (q x).2.comp (t.surjective x v)⟩

end RegularLevel

end Reframing

end

end OAI.Geometry.Skein.SectorModel

/-! Changes which way it curves, not the prescribed frames. -/

namespace OAI.Geometry.Skein.SectorModel

open Function Set Filter Manifold.PartialDiffeomorph _root_.Manifold
open scoped _root_.Topology _root_.Manifold ContDiff Function Matrix
open SeparatingCut
noncomputable section

open TubePlacement (complexCoords)
open CircleCoordinates.ComplexCoordinates (ComplexPlanePair)
open Real Complex ContinuousLinearMap
open Reframing

abbrev Ambient := ℝ× ℂ

abbrev NormalCoordinates := ℝ×ℝ

abbrev normalEquiv := Complex.equivRealProdCLM.symm.trans complexCoords.symm

abbrev FramedStrand := FramedSubmanifold SectorModel.Ambient SectorModel.Ambient 1

@[simp]lemma finrank_ambient : Module.finrank ℝ SectorModel.Ambient=3:=by simp [SectorModel.Ambient,Module.finrank_prod]

abbrev orientationSign (i : Bool) : ℝ := if i then 1 else -1

lemma orientationSign_ne_zero (p) : orientationSign p ≠ 0 := by
  cases p <;> norm_num [orientationSign]

def mulEquiv (m : ℂ) (j : m ≠ 0) : Automorphism ℂ := LinearEquiv.toContinuousLinearEquiv {
 toFun v := m*v
 invFun v := m⁻¹*v
 left_inv _ := inv_mul_cancel_left₀ j _
 right_inv _ := mul_inv_cancel_left₀ j _
 map_smul' a v:=by simp; ring
 map_add' _ _ := mul_add .. }

-- Family `k(t)` reaches unit exactly at b. no other turns.
variable {a b : ℝ} (h : a < b)
namespace Ramp
local notation "S"=> Real.smoothTransition
def parameter (a b x : ℝ) := (x-a)/(b-a)

def height (a b x : ℝ) := S (2*parameter a b x) * parameter a b x

lemma contDiff_height : ContDiff ℝ ∞ (height a b) := by
 let a : ContDiff ℝ ∞ (parameter a b) := (contDiff_id.sub contDiff_const).div_const _
 exact (Real.smoothTransition.contDiff.comp (contDiff_const.mul a)).mul a
include h
lemma height_of_le_start {t} (z : t ≤ a) : height a b t = 0 := by
 rw [height, Real.smoothTransition.zero_of_nonpos, zero_mul]; apply mul_nonpos_of_nonneg_of_nonpos (by norm_num); exact div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr z) (sub_pos.mpr h).le

lemma height_nonneg (x : ℝ) : 0 ≤ height a b x := by
 by_cases v : x ≤ a;
 · rw [height_of_le_start h v]
 apply mul_nonneg (Real.smoothTransition.nonneg _); exact (div_pos (sub_pos.mpr (lt_of_not_ge v)) (sub_pos.mpr h)).le

lemma height_of_mid_le {t : ℝ} (v : (a+b)/2 ≤ t) : height a b t = parameter a b t := by
 have g : 1/2 ≤ parameter a b t := (le_div_iff₀ (sub_pos.mpr h)).mpr (by linarith)
 rw [height, Real.smoothTransition.one_of_one_le (by linarith : 1 ≤ 2 * parameter a b t), one_mul]

lemma height_of_end_le {x} (t : b ≤ x) : height a b x = parameter a b x :=
  height_of_mid_le h (by linarith)

lemma height_end : height a b b = 1 := by
  rw [height_of_end_le h le_rfl, parameter, div_self (sub_pos.mpr h).ne']

lemma height_lt_one {t} (p : t < b) : height a b t < 1 := by
 by_cases x : t ≤ a
 · rw [height_of_le_start h x]; norm_num
 have v : 0 ≤ parameter a b t := div_nonneg (sub_nonneg.mpr (not_le.mp x).le) (sub_pos.mpr h).le
 exact (mul_le_of_le_one_left v (Real.smoothTransition.le_one _)).trans_lt
   ((div_lt_one (sub_pos.mpr h)).mpr (by linarith))

lemma one_lt_height {t} (p : b < t) : 1 < height a b t := by
  rw [height_of_end_le h p.le]; exact (lt_div_iff₀ (sub_pos.mpr h)).mpr (by linarith)

lemma height_le_one_iff {x} : height a b x ≤ 1 ↔ x ≤ b :=
  ⟨fun p => le_of_not_gt (fun x => (one_lt_height h x).not_ge p), fun u => u.eq_or_lt.elim
      (fun e => e.symm ▸ (height_end h).le) (fun x => (height_lt_one h x).le)⟩

lemma eq_end_of_height {x} (p : height a b x = 1) : x = b :=
  le_antisymm ((height_le_one_iff h).1 p.le) (le_of_not_gt (fun x => p.not_lt (height_lt_one h x)))

lemma deriv_height_end : deriv (height a b) b = (b-a)⁻¹ := by
 let f := (Real.smoothTransition); have e : height a b =ᶠ[𝓝 b] parameter a b := (show ∀ᶠ y in 𝓝 b, y > (a+b)/2 from lt_mem_nhds (by linarith)).mono (fun x h' => height_of_mid_le h h'.le)
 rw [e.deriv_eq]; exact (( ( (hasDerivAt_id' b).sub_const a).div_const (b-a)).deriv).trans (one_div _)

end Ramp

abbrev orientedNormal (s : Bool) : ℂ≃L[ℝ]NormalPlane := complexCoords.symm.trans (basisOn s)

def strandFrame := fun i : Bool => (orientedNormal i).toContinuousLinearMap.comp (snd ℝ ℝ ℂ)

structure Turn where
 positiveEnd : ℂ
 negativeEnd : ℂ
 endpoints_ne : positiveEnd ≠ negativeEnd
 direction : Bool
 startTime : ℝ
 endTime : ℝ
 start_lt_end : startTime < endTime

namespace Turn

variable (P : Turn)

def endpoint (i : Bool) := if i then P.positiveEnd else P.negativeEnd

def midpoint : ℂ := (P.positiveEnd+P.negativeEnd)/2

def halfGap : ℂ := (P.positiveEnd-P.negativeEnd)/2

lemma halfGap_ne_zero : P.halfGap ≠ 0 := div_ne_zero (sub_ne_zero.mpr P.endpoints_ne) (by norm_num)

abbrev halfGapEquiv := mulEquiv _ P.halfGap_ne_zero

lemma endpoint_eq (b) : P.endpoint b = P.midpoint+(orientationSign b : ℂ)*P.halfGap := by
  cases b <;> simp [endpoint, orientationSign, midpoint, halfGap] <;> ring

def normalized (z : ℂ) := P.halfGapEquiv.symm (z-P.midpoint)

lemma normalized_endpoint (i) : P.normalized (P.endpoint i) = (orientationSign i : ℂ) := by
  rw [P.endpoint_eq, normalized, add_sub_cancel_left, mul_comm]; exact P.halfGapEquiv.symm_apply_apply _

lemma normalized_eq_iff (x z : ℂ) : P.normalized x = z ↔ x = P.midpoint+P.halfGapEquiv z := by
 rw [normalized]; constructor; · rintro rfl; rw [ContinuousLinearEquiv.apply_symm_apply, add_sub_cancel];
 rintro rfl; rw [add_sub_cancel_left]; exact P.halfGapEquiv.symm_apply_apply _

lemma normalized_injective : Injective P.normalized :=
  fun _ _ h => sub_left_inj.mp (P.halfGapEquiv.symm.injective h)

lemma hasFDerivAt_normalized (x : ℂ) :
    HasFDerivAt P.normalized P.halfGapEquiv.symm.toContinuousLinearMap x :=
  P.halfGapEquiv.symm.hasFDerivAt.comp x ((hasFDerivAt_id x).sub_const P.midpoint)

abbrev signedTime (x : SectorModel.Ambient) := orientationSign P.direction*x.1

abbrev height (x : SectorModel.Ambient) : ℝ := Ramp.height P.startTime P.endTime (P.signedTime x)

def definingMap (t : SectorModel.Ambient) :=
  normalEquiv ((P.normalized t.2).re ^2+(P.height t) ^2 - 1, (P.normalized t.2).im)

private lemma contDiff_definingMap : ContDiff ℝ ∞ P.definingMap := by
 let h : ContDiff ℝ ∞ P.normalized :=
   P.halfGapEquiv.symm.contDiff.comp (contDiff_id.sub contDiff_const)
 exact normalEquiv.contDiff.comp ( ((( (reCLM.contDiff.comp (h.comp contDiff_snd)).pow 2).add
         ((Ramp.contDiff_height.comp (contDiff_const.mul contDiff_fst)).pow 2)).sub
       contDiff_const).prodMk (imCLM.contDiff.comp (h.comp contDiff_snd)))

lemma definingMap_eq_zero (x : SectorModel.Ambient) :
    P.definingMap x = 0 ↔ (P.normalized x.2).re^2+ (P.height x)^2 = 1 ∧ (P.normalized x.2).im =
      0 := by
 rw [definingMap, map_eq_zero_iff _ normalEquiv.injective]; change (_, _) = ((0, 0) : NormalCoordinates) ↔ _; rw [Prod.mk.injEq, sub_eq_zero]

open Ramp (height)

lemma fderiv_definingMap (x : SectorModel.Ambient) (v : SectorModel.Ambient) :
    fderiv ℝ P.definingMap x v = normalEquiv (2*(P.normalized x.2).re*(P.halfGapEquiv.symm
          v.2).re+2*P.height x * (_root_.deriv (Ramp.height P.startTime P.endTime)
          (P.signedTime x))*(orientationSign P.direction*v.1), (P.halfGapEquiv.symm v.2).im) := by
 let a := (P.hasFDerivAt_normalized x.2).comp x (ContinuousLinearMap.snd ℝ ℝ ℂ).hasFDerivAt
 let b : SectorModel.Ambient→L[ℝ]ℝ := orientationSign P.direction • ContinuousLinearMap.fst ℝ ℝ ℂ
 let d :=
   (((Ramp.contDiff_height (a := P.startTime) (b := P.endTime)).differentiable (by simp)
         (P.signedTime x) |>.hasDerivAt).hasFDerivAt.comp (𝕜 := ℝ) x b.hasFDerivAt)
 have p := (((reCLM.hasFDerivAt.comp x a).pow 2).add (d.pow 2)).sub_const (1 : ℝ)
 apply DFunLike.congr_fun ( (normalEquiv.hasFDerivAt.comp x
       (p.prodMk (imCLM.hasFDerivAt.comp x a))).fderiv) v |>.trans
 apply congrArg normalEquiv; refine Prod.ext ?_ rfl
 cases e : P.direction <;> simp [b, Turn.height, orientationSign, e, signedTime] <;> ring

lemma regularLevel : Reframing.RegularLevel SectorModel.Ambient P.definingMap where
 smooth := contDiff_definingMap P
 surjective x p := by
    obtain ⟨e, i⟩ := (P.definingMap_eq_zero x).1 p; rintro v; obtain ⟨⟨v, y⟩, rfl⟩ := normalEquiv.surjective v
    set u := (P.normalized x.2).re; let g := _root_.deriv (Ramp.height P.startTime P.endTime) (P.signedTime x)
    by_cases z: u=0; swap; · refine ⟨(0,P.halfGapEquiv (Complex.mk (v/(2*u)) y)),?_⟩; rw [P.fderiv_definingMap]; apply congrArg normalEquiv; rw [show _=_ from P.halfGapEquiv.symm_apply_apply _]; ext <;> first | rfl | (change _ =v; field_simp; ring)
    -- At cusp height derivative.
    have k:P.height x=1:=by nlinarith [Ramp.height_nonneg P.start_lt_end (P.signedTime x)];
    have v0 : g ≠ 0 :=
      (congrArg (_root_.deriv _) (Ramp.eq_end_of_height P.start_lt_end k)).trans_ne
        ((Ramp.deriv_height_end P.start_lt_end).trans_ne
          (inv_ne_zero (sub_pos.mpr P.start_lt_end).ne'))
    use (v/(2*g*orientationSign P.direction), P.halfGapEquiv (Complex.mk 0 y)); rw [P.fderiv_definingMap, show (P.normalized _).re = 0 from z, k, show _ = _ from P.halfGapEquiv.symm_apply_apply _]
    apply congrArg normalEquiv; refine Prod.ext ?_ rfl; change _ = v; field_simp [v0, orientationSign_ne_zero]; ring
end Turn

end

end OAI.Geometry.Skein.SectorModel

/-! The complete U-family including conormal path normalized at both sides. -/

namespace OAI.Geometry.Skein.SectorModel

open Function Set Filter Manifold.PartialDiffeomorph _root_.Manifold
open scoped _root_.Topology _root_.Manifold ContDiff Function Matrix
open SeparatingCut
noncomputable section

open TubePlacement (complexCoords)
open Real Complex ContinuousLinearMap
open Reframing

namespace Turn

variable (P : Turn) (i : Bool)

def signedDouble (i : Bool) : ℝ≃L[ℝ]ℝ :=
  ContinuousLinearEquiv.smulLeft (Units.mk0 (2*orientationSign i) (mul_ne_zero two_ne_zero
        (orientationSign_ne_zero _)))

def endpointNormal (i : Bool) : ℂ ≃L[ℝ] NormalPlane :=
  ((P.halfGapEquiv.symm.trans Complex.equivRealProdCLM).trans ((signedDouble i).prodCongr
        (ContinuousLinearEquiv.refl ℝ ℝ))).trans normalEquiv

lemma endpointNormal_apply (x : ℂ) :
    P.endpointNormal i x = normalEquiv (2*orientationSign i*(P.halfGapEquiv.symm x).re,
        (P.halfGapEquiv.symm x).im) := rfl

lemma fderiv_at_endpoint (x : SectorModel.Ambient) (h : P.signedTime x ≤ P.startTime)
    (q : x.2 = P.endpoint i) :
    fderiv ℝ P.definingMap x = (P.endpointNormal i).toContinuousLinearMap.comp (snd ℝ ℝ ℂ) := by
 apply DFunLike.ext; intro v; rw [P.fderiv_definingMap, height, Ramp.height_of_le_start P.start_lt_end h, q, P.normalized_endpoint]; simp [endpointNormal_apply]

private def reflect : NormalPlane ≃L[ℝ] NormalPlane :=
  (normalEquiv.symm.trans ((ContinuousLinearEquiv.neg ℝ).prodCongr
        (ContinuousLinearEquiv.refl ℝ ℝ))).trans normalEquiv

private lemma det_reflect_neg : reflect.toContinuousLinearMap.det < 0 := by
 let f := ((ContinuousLinearEquiv.neg ℝ : ℝ≃L[ℝ]ℝ).prodCongr (ContinuousLinearEquiv.refl ℝ ℝ)); rw [show reflect.toContinuousLinearMap.det = f.toContinuousLinearMap.det from LinearMap.det_conj f.toLinearEquiv.toLinearMap normalEquiv.toLinearEquiv]; change LinearMap.det (LinearMap.prodMap (-LinearMap.id : ℝ→ₗ[ℝ]ℝ) (LinearMap.id : ℝ→ₗ[ℝ]ℝ)) <  (0 : ℝ); rw [LinearMap.det_prodMap]; simp

private lemma reflect_endpointNormal (x : ℂ) :
    reflect (P.endpointNormal false x) = P.endpointNormal true x := by
  unfold reflect; rw [endpointNormal_apply, endpointNormal_apply]; simp [orientationSign]

private def frameChange : NormalPlane ≃L[ℝ] NormalPlane :=
  (P.endpointNormal i).symm.trans (orientedNormal i)

private lemma same_orientation :
    0 < (P.frameChange true).toContinuousLinearMap.det *
      (P.frameChange false).toContinuousLinearMap.det := by
 let f : NormalPlane≃L[ℝ]NormalPlane := (reflect.trans (P.frameChange true)).trans (basisOn false)
 rw [show P.frameChange false = f from ?_, show f.toContinuousLinearMap =
     (basisOn false).toContinuousLinearMap.comp ((P.frameChange true).toContinuousLinearMap.comp
       reflect.toContinuousLinearMap) from rfl, det_comp, det_comp]
 · set a := (P.frameChange true).toContinuousLinearMap.det; let t := (basisOn false).toContinuousLinearMap.det; let b := reflect.toContinuousLinearMap.det; have h : 0 < (t*b)*(a*a) := mul_pos (mul_pos_of_neg_of_neg basisOn_det det_reflect_neg) (mul_self_pos.mpr (det_ne_zero _)); change 0 < a*(t*(a*b)); linarith
 apply DFunLike.ext; intro v; obtain ⟨x, rfl⟩ := (P.endpointNormal false).surjective v
 change orientedNormal false ((P.endpointNormal false).symm _) = basisOn false (orientedNormal true ((P.endpointNormal true).symm (reflect ((P.endpointNormal false) x)))); rw [ContinuousLinearEquiv.symm_apply_apply, reflect_endpointNormal, ContinuousLinearEquiv.symm_apply_apply]; rfl

private abbrev interpolationParameter (x : SectorModel.Ambient) := (1-(P.normalized x.2).re)/2

private theorem exists_smoothFrameChange :
    ∃ f : SectorModel.Ambient→ Endomorphism NormalPlane, ContDiff ℝ ∞ f ∧ (∀ x, Bijective (f x)) ∧
      ∀ t i, f (t, P.endpoint i) = (P.frameChange i).toContinuousLinearMap := by
 obtain ⟨F, t, v, h, b⟩ := exists_path_of_same_sign _ _ (P.same_orientation); refine ⟨F ∘ P.interpolationParameter, t.comp ?_, fun _ => v _, fun t i => ?_⟩
 · exact (contDiff_const.sub (Complex.reCLM.contDiff.comp (P.halfGapEquiv.symm.contDiff.comp
           (contDiff_snd.sub contDiff_const)))).div_const _
 unfold Function.comp interpolationParameter; simp only [P.normalized_endpoint]; cases i <;> norm_num [orientationSign, h, b]

private def reframedMap : SectorModel.Ambient→ NormalPlane :=
  RegularLevel.reframe (P.exists_smoothFrameChange.choose) P.definingMap

private lemma regularLevel_reframed : RegularLevel SectorModel.Ambient P.reframedMap :=
  P.regularLevel.regularLevel_reframe P.exists_smoothFrameChange.choose
    P.exists_smoothFrameChange.choose_spec.1 P.exists_smoothFrameChange.choose_spec.2.1

private lemma reframe_eq_zero_iff (x : SectorModel.Ambient) :
    P.reframedMap x = 0 ↔ P.definingMap x = 0 :=
  map_eq_zero_iff _ (P.exists_smoothFrameChange.choose_spec.2.1 x).1

protected def strand : FramedStrand := P.regularLevel_reframed.sheet (n := 1) finrank_ambient

lemma isClosed_support : IsClosed (P.strand.support) :=
  isClosed_singleton.preimage P.regularLevel_reframed.smooth.continuous

lemma mem_strand (x : SectorModel.Ambient) :
    x ∈ P.strand.support ↔ (P.normalized x.2).re^2+ P.height x ^2 = 1 ∧ (P.normalized x.2).im = 0 :=
  (P.regularLevel_reframed.mem_sheet finrank_ambient _).trans ((P.reframe_eq_zero_iff x).trans
      (P.definingMap_eq_zero x))

lemma time_le_end {x : SectorModel.Ambient} (h : x ∈ P.strand.support) :
    P.signedTime x ≤ P.endTime :=
  (Ramp.height_le_one_iff P.start_lt_end).1 (show P.height x ≤
      1 from by nlinarith [(P.mem_strand x|>.1 h).1])

lemma mem_initial_fiber {x : SectorModel.Ambient} (v : P.signedTime x ≤ P.startTime) :
    x ∈ P.strand.support ↔ ∃ i, x.2 = P.endpoint i := by
 rw [P.mem_strand, height, Ramp.height_of_le_start P.start_lt_end v]; constructor
 · rintro ⟨h,t⟩; rcases le_or_gt 0 (P.normalized x.2).re with p|p
   · exact ⟨true, P.normalized_injective ((show P.normalized x.2 = (1 : ℂ) from Complex.ext (by rw [one_re]; nlinarith) t).trans (by simp [P.normalized_endpoint, orientationSign]))⟩
   exact ⟨false, P.normalized_injective ((show P.normalized x.2 = (-1 : ℂ) from Complex.ext (by rw [neg_re, one_re]; nlinarith) (by rw [t]; simp)).trans (by simp [P.normalized_endpoint, orientationSign]))⟩
 rintro ⟨i, t⟩; rw [t, P.normalized_endpoint]; cases i<;> norm_num [orientationSign]

lemma frame_initial {x : SectorModel.Ambient} (p : P.signedTime x ≤ P.startTime)
    (q : x.2 = P.endpoint i) :
    P.strand.frame x = strandFrame i := by
 have a : P.reframedMap x = 0 := (P.mem_initial_fiber p).2 ⟨i, q⟩; have z := (P.reframe_eq_zero_iff x).1 a
 rw [Turn.strand, RegularLevel.frame_sheet _ _ x a, Turn.reframedMap,
     P.regularLevel.fderiv_reframe _ P.exists_smoothFrameChange.choose_spec.1 x z,
     P.fderiv_at_endpoint i x p q]
 · rw [show P.exists_smoothFrameChange.choose x=_ from (congrArg P.exists_smoothFrameChange.choose (Prod.ext (show x.1=x.1 from rfl) q : x=(x.1,P.endpoint i))).trans (P.exists_smoothFrameChange.choose_spec.2.2 x.1 i)] -- Rewrite specialized at x.
   exact ContinuousLinearMap.ext (fun v => congrArg (orientedNormal i)
       ((P.endpointNormal i).symm_apply_apply _))
end Turn

end

end OAI.Geometry.Skein.SectorModel

namespace OAI.Geometry.Skein.SectorModel

open Function Set Filter Manifold.PartialDiffeomorph _root_.Manifold
open scoped _root_.Topology _root_.Manifold ContDiff Function Matrix
open SeparatingCut
noncomputable section

open TubePlacement (complexCoords)
open Real Complex ContinuousLinearMap Reframing

lemma sign_not (x : Bool) : orientationSign (!x) = - orientationSign x := by
  cases x <;> norm_num [orientationSign]

namespace Turn
variable (P : Turn) (a : ℝ)
open Ramp (height height_le_one_iff)

lemma mem_convex {V : Set ℂ} (h : Convex ℝ V) (u : P.positiveEnd ∈ V) (v : P.negativeEnd ∈ V) {x}
    (z : x ∈ P.strand.support) :
    x.2 ∈ V := by
 obtain ⟨e, i⟩ := (P.mem_strand x).1 z; let L := (P.normalized x.2).re
 have w : x.2 = P.midpoint+P.halfGap*(L : ℂ) := (P.normalized_eq_iff ..).1 (Complex.ext rfl i)
 have p : 0≤1+L:=by nlinarith [sq_nonneg (P.height x)]
 have q:0≤1-L:=by nlinarith [sq_nonneg (P.height x)]
 rw [show x.2 = ((1+L)/2) • P.positiveEnd + ((1-L)/2) • P.negativeEnd from ?_]
 · exact h u v (by linarith) (by linarith) (by ring)
 unfold midpoint halfGap at w; rw [w]; simp only [real_smul, ofReal_add, ofReal_div, ofReal_sub, ofReal_one, ofReal_ofNat]; ring

end Turn

namespace StraightStrand

private def definingMap (z : ℂ) (i : Bool) (x : SectorModel.Ambient) := orientedNormal i (x.2-z)

lemma fderiv_definingMap (z : ℂ) (i : Bool) (x : SectorModel.Ambient) :
    fderiv ℝ (definingMap z i) x = strandFrame i :=
  ((orientedNormal i).hasFDerivAt.comp x ((ContinuousLinearMap.snd ℝ ℝ ℂ).hasFDerivAt.sub_const
        z)).fderiv

lemma regularLevel (z : ℂ) (i : Bool) :
    Reframing.RegularLevel SectorModel.Ambient (definingMap z i) :=
  ⟨(orientedNormal i).contDiff.comp (contDiff_snd.sub contDiff_const),
      fun x
      _ => by rw [fderiv_definingMap]; exact (orientedNormal i).surjective.comp (@Prod.snd_surjective ℝ ℂ _)⟩

abbrev line (z : ℂ) (i : Bool) : FramedStrand := (regularLevel z i).sheet (n := 1) finrank_ambient

lemma mem_line (x : SectorModel.Ambient) (z : ℂ) (i) : x ∈ (line z i).support ↔ x.2 = z := by
  rw [line, Reframing.RegularLevel.mem_sheet, definingMap, map_eq_zero_iff _
      (orientedNormal i).injective, sub_eq_zero]

lemma frame_eq {z} (x : SectorModel.Ambient) (h : x.2 = z) (i) :
    (line z i).frame x = strandFrame i :=
  ((regularLevel z i).frame_sheet finrank_ambient x ((mem_line x z i).mpr h)).trans
    (fderiv_definingMap z i x)

lemma isClosed_support (z : ℂ) (i) : IsClosed (line z i).support :=
  isClosed_singleton.preimage (regularLevel ..).smooth.continuous

end StraightStrand

end

end OAI.Geometry.Skein.SectorModel

namespace OAI.Geometry.Skein.SectorModel

open Function Set Filter Manifold.PartialDiffeomorph _root_.Manifold
open scoped _root_.Topology _root_.Manifold ContDiff Function Matrix
open SeparatingCut
noncomputable section

open TubePlacement (complexCoords)
open Real Complex ContinuousLinearMap Reframing Metric
namespace Tangle
variable (s : Bool)

abbrev corePoint : ℂ := (ParallelTori.axis 0 s : ℂ)

def outerPoint : ℂ := Complex.mk (orientationSign s /10) (24/25)

@[simp]lemma im_corePoint : (corePoint s).im=0:= ofReal_im _

@[simp]lemma im_outerPoint:(outerPoint s).im=24/25:=rfl
abbrev halfPlane (i:Bool): Set ℂ:={x|1/10≤ orientationSign i * x.re}

lemma corePoint_mem_halfPlane : corePoint s ∈ halfPlane s := by
  show 1/10 ≤ orientationSign s * (corePoint s).re; cases s <;> norm_num [ParallelTori.axis, orientationSign]

lemma outerPoint_mem_halfPlane : outerPoint s ∈ halfPlane s := by
  show 1/10 ≤ orientationSign s * (outerPoint s).re
  cases s <;> norm_num [outerPoint, orientationSign]

lemma disjoint_halfPlanes : Disjoint (halfPlane true) (halfPlane false) :=
  Set.disjoint_left.mpr
    (by intro x u v; change _ ≤ orientationSign true*x.re at u; change _ ≤ orientationSign false*x.re at v; norm_num [orientationSign] at *; linarith)

lemma convex_halfPlane (s) : Convex ℝ (halfPlane s) :=
  convex_halfSpace_ge (orientationSign s • reLm).isLinear _

lemma corePoints_ne : corePoint true ≠ corePoint false :=
  fun e => Set.disjoint_left.mp disjoint_halfPlanes (corePoint_mem_halfPlane true)
    (e.symm ▸ corePoint_mem_halfPlane false)

lemma outerPoints_ne : outerPoint true ≠ outerPoint false :=
  fun e => Set.disjoint_left.mp disjoint_halfPlanes (outerPoint_mem_halfPlane true)
    (e.symm ▸ outerPoint_mem_halfPlane false)

lemma corePoint_ne_outerPoint {j} : corePoint s ≠ outerPoint j :=
  fun h => by have l := congrArg Complex.im h; rw [im_outerPoint, im_corePoint] at l; norm_num at l

abbrev coreStrand := StraightStrand.line (corePoint s) s

abbrev outerStrand := StraightStrand.line (outerPoint s) (!s)

private lemma pairwise_of_disjoint {f:Bool→ FramedStrand} (e:Disjoint (f true).support (f false).support):Pairwise (fun i j=>Disjoint (f i).support (f j).support) := fun i j=> by cases i <;> cases j <;> first | exact fun q=> False.elim (q rfl) | exact fun _=> e | exact fun _=> e.symm

def pairOfStrands (f : Bool→ FramedStrand) (c : ∀ b, IsClosed (f b).support)
    (p : Disjoint (f true).support (f false).support) :
    FramedStrand :=
  FramedSubmanifold.union f c (pairwise_of_disjoint p)

section
variable {f : Bool→ FramedStrand} {c : ∀b, IsClosed (f b).support}
  {p : Disjoint (f true).support (f false).support}

lemma support_pair : (pairOfStrands f c p).support = ⋃ i, (f i).support :=
  FramedSubmanifold.union_support ..

lemma mem_pair (x : SectorModel.Ambient) :
    x ∈ (pairOfStrands f c p).support ↔ x ∈ (f true).support ∨ x ∈ (f false).support := by
  rw [support_pair]; simp [or_comm]

lemma frame_pair {i x} (u : x ∈ (f i).support) : (pairOfStrands f c p).frame x = (f i).frame x :=
  FramedSubmanifold.union_frame f c _ u

end

private lemma coreStrands_disjoint :
    Disjoint (coreStrand true).support (coreStrand false).support :=
  Set.disjoint_left.mpr fun _x h k => corePoints_ne (((StraightStrand.mem_line ..).1 h).symm.trans
      ((StraightStrand.mem_line ..).1 k))

private lemma outerStrands_disjoint :
    Disjoint (outerStrand true).support (outerStrand false).support :=
  Set.disjoint_left.mpr fun _x h k => outerPoints_ne (((StraightStrand.mem_line ..).1 h).symm.trans
      ((StraightStrand.mem_line ..).1 k))

abbrev corePair :=
  pairOfStrands coreStrand (fun _ => StraightStrand.isClosed_support ..) coreStrands_disjoint

abbrev outerPair :=
  pairOfStrands outerStrand (fun _ => StraightStrand.isClosed_support ..) outerStrands_disjoint

lemma mem_corePair (x : SectorModel.Ambient) : x ∈ corePair.support ↔ ∃s, x.2 = corePoint s := by
  rw [corePair, support_pair, mem_iUnion]; exact exists_congr fun _ => StraightStrand.mem_line ..

lemma mem_outerPair (x : SectorModel.Ambient) : x ∈ outerPair.support ↔ ∃s, x.2 = outerPoint s := by
  rw [outerPair, support_pair, mem_iUnion]; exact exists_congr fun _ => StraightStrand.mem_line ..

lemma frame_corePair {s : Bool} {x : SectorModel.Ambient} (h : x.2 = corePoint s) :
    corePair.frame x = strandFrame s :=
  (frame_pair (i := s) (f := coreStrand) (show _ from ((StraightStrand.mem_line x _ _).mpr h : x ∈
          (coreStrand s).support))).trans (StraightStrand.frame_eq x h s)

lemma frame_outerPair {s : Bool} {x : SectorModel.Ambient} (h : x.2 = outerPoint s) :
    outerPair.frame x = strandFrame (!s) :=
  (frame_pair (i := s) (show _ from ((StraightStrand.mem_line x _ _).mpr h : x ∈
          (outerStrand s).support))).trans (StraightStrand.frame_eq x h (!s))

def innerTurn (v : Bool) : Turn :=
  ⟨corePoint true, corePoint false, corePoints_ne, !v, -(1/16), -(1/32), by norm_num⟩

abbrev signedTime (i : Bool) (x : SectorModel.Ambient) : ℝ := orientationSign i*x.1

lemma signedTime_not (v : Bool) (x : SectorModel.Ambient) :
    signedTime (!v) x = -signedTime v x := by
  rw [signedTime, sign_not, neg_mul]

lemma exists_signedTime_eq_abs (x:SectorModel.Ambient): ∃ v,signedTime v x=|x.1|:=by cases le_or_gt 0 x.1; refine ⟨true,?_⟩; show orientationSign _*_=_; rw [abs_of_nonneg (by assumption)]; simp [orientationSign]; use false; show orientationSign _*_=_; rw [abs_of_neg (by assumption)]; simp [orientationSign]

lemma signedTime_lower_bound {x : SectorModel.Ambient} (h : x ∈ (innerTurn s).strand.support) :
    1/32 ≤ signedTime s x := by
  have i : signedTime (!s) x ≤ -(1/32) := (innerTurn s).time_le_end h; rw [signedTime_not] at i; linarith

private lemma innerTurns_disjoint :
    Disjoint (innerTurn true).strand.support (innerTurn false).strand.support :=
  Set.disjoint_left.mpr
    (fun x u
      v => by have i := signedTime_lower_bound true u; have k := signedTime_lower_bound false v; change 1/32 ≤ signedTime (!true) x at k; rw [signedTime_not] at k; linarith)

abbrev innerTurns :=
  pairOfStrands (fun s : Bool => (innerTurn s).strand) (fun _ => Turn.isClosed_support _)
    innerTurns_disjoint

lemma innerTurn_endpoint (v s) : (innerTurn v).endpoint s = corePoint s := by cases s<;>rfl

def innerTangle (v : Bool) : FramedStrand := if v then innerTurns else corePair

lemma isClosed_innerTangle (v : Bool) : IsClosed (innerTangle v).support := by
 cases v
 · change IsClosed corePair.support; rw [corePair, support_pair]; exact isClosed_iUnion_of_finite fun _ => StraightStrand.isClosed_support ..
 change IsClosed innerTurns.support; rw [innerTurns, support_pair]; exact isClosed_iUnion_of_finite fun _ => Turn.isClosed_support _

lemma bounds_innerTangle {x : SectorModel.Ambient} (p : x ∈ (innerTangle s).support) :
    x.2.im = 0 ∧ ‖x.2‖ ≤ 1/2 := by
 let C:= {z:ℂ| z.im=0}∩ closedBall (0:ℂ) (1/2); have c : Convex ℝ C:= Convex.inter ((convex_singleton (0:ℝ)).linear_preimage imLm) (convex_closedBall ..)
 have h (i : Bool) : corePoint i ∈ C := ⟨im_corePoint _, mem_closedBall_zero_iff.mpr (by rw [corePoint, norm_real, Real.norm_eq_abs]; cases i <;> norm_num [ParallelTori.axis])⟩
 suffices e : x.2 ∈ C from ⟨e.1, mem_closedBall_zero_iff.mp e.2⟩
 cases s; obtain ⟨s, v⟩ := (mem_corePair x).1 p; exact v.symm ▸ h _
 change x ∈ innerTurns.support at p; rw [innerTurns, support_pair] at p; obtain ⟨i, p⟩ := mem_iUnion.mp p; exact (innerTurn i).mem_convex c (h _) (h _) p

lemma inner_frame_eq {x:SectorModel.Ambient} (g: 1/16 ≤ |x.1|): (innerTangle s).frame x=corePair.frame x:=by
 cases s; rfl
 change innerTurns.frame x = _
 obtain ⟨s,h⟩:= exists_signedTime_eq_abs x; have k: (innerTurn s).signedTime x ≤ -(1/16):= by change signedTime (!s) x≤ _; rw [signedTime_not,h]; linarith
 by_cases p : x ∈ corePair.support; swap
 · have t : x ∉ innerTurns.support := by
     rw [innerTurns, support_pair]; intro t; obtain ⟨i, t⟩ := mem_iUnion.mp t; have e : i = s := by
       by_contra n; have h0 : i=(!s):=by revert n; cases i <;> cases s<;> decide
       have v := signedTime_lower_bound i t; rw [h0, signedTime_not, h] at v; linarith
     subst i; obtain ⟨i, e⟩ := ((innerTurn s).mem_initial_fiber k).1 t; exact p ((mem_corePair _).mpr ⟨i, e.trans (innerTurn_endpoint ..)⟩)
   exact (innerTurns.frame_zero_off_support x t).trans (corePair.frame_zero_off_support x p).symm
 obtain ⟨i, v⟩ := (mem_corePair x).1 p; have e : x.2 = (innerTurn s).endpoint i := v.trans (innerTurn_endpoint ..).symm; exact (frame_pair (i := s) (((innerTurn s).mem_initial_fiber k).mpr ⟨i, e⟩)).trans (((innerTurn s).frame_initial i k e).trans (frame_corePair v).symm)

abbrev turnStart : ℝ := 5/4

abbrev turnEnd : ℝ := 3/2

lemma turnStart_lt_turnEnd : turnStart < turnEnd := by norm_num [turnStart, turnEnd]

def cup : Turn :=
  ⟨corePoint true, corePoint false, corePoints_ne, s, turnStart, turnEnd, turnStart_lt_turnEnd⟩

def outerTurn (i : Bool) : Turn :=
  ⟨if i then corePoint i else outerPoint i, if i then outerPoint i else corePoint
      i, by cases i; exact (corePoint_ne_outerPoint (j := false) _).symm; exact corePoint_ne_outerPoint _, s, turnStart, turnEnd, turnStart_lt_turnEnd⟩

lemma cup_endpoint (i) : (cup s).endpoint i = corePoint i := by cases i<;>rfl

lemma outerTurn_corePoint (i : Bool) : (outerTurn s i).endpoint i = corePoint i := by cases i<;>rfl

lemma outerTurn_outerPoint (i : Bool) : (outerTurn s i).endpoint (!i) = outerPoint i := by
  cases i <;> rfl

lemma outerTurn_mem_convex {V : Set ℂ} (h : Convex ℝ V) (i : Bool) (p : corePoint i ∈ V)
    (q : outerPoint i ∈ V) {x} (a : x ∈ (outerTurn s i).strand.support) :
    x.2 ∈ V := by
 apply (outerTurn s i).mem_convex h _ _ a <;> cases i <;> first | exact p | exact q

lemma outerTurn_mem_halfPlane {i} {x} (a : x ∈ (outerTurn s i).strand.support) :
    x.2 ∈ halfPlane i :=
  outerTurn_mem_convex s (convex_halfPlane i) i (corePoint_mem_halfPlane i)
    (outerPoint_mem_halfPlane i) a

abbrev outerTurns :=
  pairOfStrands (fun i => (outerTurn s i).strand) (fun _i => Turn.isClosed_support _)
    (Set.disjoint_left.mpr fun _x u v => Set.disjoint_left.mp disjoint_halfPlanes
      (outerTurn_mem_halfPlane s (i := true) u) (outerTurn_mem_halfPlane s (i := false) v))

def endTangle (χ : Bool) : FramedStrand := if χ then (cup s).strand else outerTurns s

end Tangle

end

end OAI.Geometry.Skein.SectorModel

namespace OAI.Geometry.Skein.SectorModel

open Function Set Filter Manifold.PartialDiffeomorph _root_.Manifold
open scoped _root_.Topology _root_.Manifold ContDiff Function Matrix
open SeparatingCut
noncomputable section

open Real Complex ContinuousLinearMap Reframing Metric
namespace Tangle
section

variable (X Y : FramedStrand) (p : IsClosed X.support) (q : IsClosed Y.support)
  (h : Disjoint X.support Y.support)

def join : FramedStrand :=
  pairOfStrands (fun i : Bool => if i then X else Y) (fun i => by cases i <;> simp; exacts [q, p]) h

lemma support_join : (join X Y p q h).support = X.support∪Y.support := by ext x; exact mem_pair x

variable {X Y p q h}

lemma frame_join_left {v_} (v : v_ ∈ X.support) : (join X Y p q h).frame v_ = X.frame v_ :=
  frame_pair (i := true) v

lemma frame_join_right {a} (u : a ∈ Y.support) : (join X Y p q h).frame a = Y.frame a :=
  frame_pair (i := false) u

end
variable (s χ b : Bool)

private lemma isClosed_outerPair : IsClosed outerPair.support := by
  rw [outerPair, support_pair]; exact isClosed_iUnion_of_finite (fun _ => StraightStrand.isClosed_support ..)

lemma disjoint_inner_outer : Disjoint (innerTangle s).support outerPair.support :=
  Set.disjoint_left.mpr
    (fun x p
      h => by obtain ⟨i, k⟩ := (mem_outerPair _).1 h; have v := bounds_innerTangle s p; have e := congrArg Complex.im k; rw [im_outerPoint, v.1] at e; norm_num at e)

abbrev withOuterStrands (s : Bool) :=
  join (innerTangle s) outerPair (isClosed_innerTangle s) isClosed_outerPair
    (disjoint_inner_outer s)

def middle : FramedStrand := if χ = true then innerTangle b else withOuterStrands b

lemma mem_middle (x : SectorModel.Ambient) :
    x ∈ (middle χ b).support ↔ x ∈ (innerTangle b).support ∨ (χ = false ∧ x ∈
        outerPair.support) := by
 cases χ; change x ∈ (withOuterStrands b).support ↔ _; rw [withOuterStrands, support_join]; simp only [true_and, mem_union]; change x ∈ (innerTangle b).support ↔ _; simp

lemma frame_middle_inner {x : SectorModel.Ambient} (p : x ∈ (innerTangle b).support) :
    (middle χ b).frame x = (innerTangle b).frame x := by
  cases χ; exact frame_join_left (h := disjoint_inner_outer b) (q := isClosed_outerPair) (p := isClosed_innerTangle b) p; rfl

lemma frame_middle_outer {x : SectorModel.Ambient} (p : x ∈ outerPair.support) :
    (middle false b).frame x = outerPair.frame x :=
  Tangle.frame_join_right (h := disjoint_inner_outer b) (q := isClosed_outerPair)
    (p := isClosed_innerTangle b) p

lemma mem_endTangle {x : SectorModel.Ambient} (p : signedTime s x ≤ turnStart) :
    x ∈ (endTangle s χ).support ↔ x ∈ (middle χ false).support := by
 rw [mem_middle]; cases χ
 · change x ∈ (outerTurns s).support ↔ _; rw [outerTurns, support_pair, mem_iUnion]; simp only [true_and]; change _ ↔ x ∈ corePair.support ∨ _; rw [mem_corePair, mem_outerPair]
   constructor
   · rintro ⟨v, e⟩; obtain ⟨b, t⟩ := ((outerTurn s v).mem_initial_fiber p).1 e; by_cases a : b = v; exact Or.inl ⟨v, t.trans (a ▸ (outerTurn_corePoint ..))⟩
     obtain l : b= !v:=by revert a; cases b<;>cases v<;> decide
     exact Or.inr ⟨v, t.trans (l ▸ outerTurn_outerPoint ..)⟩
   rintro (⟨v,t⟩|⟨v,t⟩); exact ⟨v, ((outerTurn s v).mem_initial_fiber p).2 ⟨v,t.trans (outerTurn_corePoint ..).symm⟩⟩
   exact ⟨v, ((outerTurn s v).mem_initial_fiber p).2 ⟨!v, t.trans (outerTurn_outerPoint ..).symm⟩⟩
 simp only [reduceCtorEq, false_and, or_false]; rw (transparency := .default) [(cup s).mem_initial_fiber p, mem_corePair]; simp_rw [cup_endpoint]

lemma frame_endTangle {x : SectorModel.Ambient} (p : signedTime s x ≤ turnStart) :
    (endTangle s χ).frame x = (middle χ false).frame x := by
 by_cases m : x ∈ (endTangle s χ).support; swap; · exact ((endTangle s χ).frame_zero_off_support _ m).trans ((middle χ false).frame_zero_off_support _ (mt (mem_endTangle s χ p).mpr m)).symm
 cases χ
 · change x ∈ (outerTurns s).support at m; rw [outerTurns, support_pair] at m; obtain ⟨i, t⟩ := mem_iUnion.mp m; let f := outerTurn s i
   refine (frame_pair (i := i) (f := fun i => (outerTurn s i).strand)
       (p := Set.disjoint_left.mpr (fun x u v => Set.disjoint_left.mp disjoint_halfPlanes
           (Tangle.outerTurn_mem_halfPlane s (i := true) u) (Tangle.outerTurn_mem_halfPlane s
           (i := false) v))) (c := fun i => Turn.isClosed_support _) t).trans ?_
   obtain ⟨v, q⟩ := (f.mem_initial_fiber p).1 t; refine (f.frame_initial v p q).trans ?_
   by_cases a : v = i
   · subst v; have h := q.trans (outerTurn_corePoint s i); exact ( (frame_middle_inner false false ((mem_corePair _).2 ⟨i, h⟩ : x ∈ corePair.support)).trans (frame_corePair h)).symm
   obtain h : v= !i:= by revert a; cases v<;> cases i<;> decide
   subst v; have h := q.trans (outerTurn_outerPoint s i); exact ((frame_middle_outer false ((mem_outerPair _).2 ⟨_, h⟩)).trans (frame_outerPair h)).symm
 obtain ⟨i, v⟩ := ((cup s).mem_initial_fiber p).1 m; exact ((cup s).frame_initial i p v).trans (frame_corePair (v.trans (cup_endpoint ..))).symm

lemma frame_middle_eq {x:SectorModel.Ambient} (p:1/16≤ |x.1|): (middle χ b).frame x=(middle χ false).frame x:=by
 have k := inner_frame_eq b p; cases χ; swap; exact k
 by_cases s : x ∈ (innerTangle b).support; have a : x ∈ (innerTangle false).support := (FramedSubmanifold.frame_ne _).mp (k ▸ ((FramedSubmanifold.frame_ne _).mpr s)); exact (frame_middle_inner _ _ s).trans (k.trans (frame_middle_inner false false a).symm)
 by_cases t : x ∈ outerPair.support; exact (frame_middle_outer _ t).trans (frame_middle_outer false t).symm
 have μ : x ∉ (innerTangle false).support :=
   fun e => s ((FramedSubmanifold.frame_ne _).mp (k.symm ▸ ((corePair.frame_ne).mpr e)))
 exact ((middle false b).frame_zero_off_support _ (fun p => (mem_middle _ _ _|>.1 p).elim s
       (fun p => t p.2))).trans ((middle false false).frame_zero_off_support _
     (fun p => (mem_middle _ _ _|>.1 p).elim μ (fun p => t p.2))).symm

lemma frame_at_seam {x : SectorModel.Ambient} (h : signedTime s x = 1) :
    (endTangle s χ).frame=ᶠ[𝓝 x] (middle χ b).frame := by
 let f (x : SectorModel.Ambient) := signedTime s x; have e : Continuous f := continuous_const.mul continuous_fst
 filter_upwards [e.continuousAt.eventually (lt_mem_nhds (show 1/16 < f x from (by unfold f; rw [h]; norm_num))), e.continuousAt.eventually (gt_mem_nhds (show f x < turnStart from (by unfold f; rw [h]; norm_num [turnStart])))] with y v q
 have w : 1/16≤ |y.1|:= v.le.trans (show f y ≤ _ from by unfold f signedTime; cases s <;> first | (simp only [orientationSign,Bool.false_eq_true,ite_false,ite_true,neg_mul,one_mul]; first | exact le_abs_self _ | exact neg_le_abs _))
 exact (frame_endTangle s χ (le_of_lt q)).trans (frame_middle_eq χ b w).symm

abbrev openEnd (s:Bool):Set Ambient:= {x|1<signedTime s x}

abbrev closedEnd (s:Bool):Set Ambient:= {x|1≤signedTime s x}

lemma isOpen_end : IsOpen (openEnd s) :=
  isOpen_lt continuous_const (continuous_const.mul continuous_fst)

lemma isClosed_end : IsClosed (closedEnd s) :=
  isClosed_le continuous_const (continuous_const.mul continuous_fst)

lemma openEnd_subset_closedEnd : openEnd s ⊆ closedEnd s :=
  fun x h => (show 1 < _ from h : 1 < signedTime s x).le

lemma signedTime_at_seam {x : SectorModel.Ambient} (p : x ∈ closedEnd s \ openEnd s) :
    signedTime s x = 1 :=
  le_antisymm (not_lt.mp p.2) p.1

abbrev glueRight :=
  BallSplitting.SheetGluing.sheet (isOpen_end true) (isClosed_end true)
    (openEnd_subset_closedEnd true) (fun x (p : x ∈ closedEnd true\ openEnd true) => frame_at_seam
      true χ b (signedTime_at_seam true p))

private lemma frame_at_leftSeam (x) (p : x ∈ closedEnd false\openEnd false) : (endTangle false χ).frame=ᶠ[𝓝 x] (glueRight χ b).frame := (frame_at_seam false χ b (signedTime_at_seam false p)).trans ((BallSplitting.SheetGluing.outside (isOpen_end true) _ _ _ (x := x) (by intro h; let e := signedTime_at_seam false p; change signedTime (!true) x = 1 at e; rw [signedTime_not] at e; change 1 < signedTime true x at h; linarith)) ).symm

protected def gluedTangle :=
  BallSplitting.SheetGluing.sheet (isOpen_end false) (isClosed_end false)
    (openEnd_subset_closedEnd false) (frame_at_leftSeam χ b)

end Tangle

end

end OAI.Geometry.Skein.SectorModel

namespace OAI.Geometry.Skein.SectorModel

open Function Set Filter Manifold.PartialDiffeomorph _root_.Manifold
open scoped _root_.Topology _root_.Manifold ContDiff Function Matrix
open SeparatingCut
noncomputable section

open Real Complex Metric ContinuousLinearMap Reframing
namespace Tangle
variable (χ b : Bool)

abbrev tangle := Tangle.gluedTangle χ b

abbrev coreBox : Set Ambient := Icc (-(1/10)) (1/10) ×ˢ closedBall (0 : ℂ) (9/10)

abbrev width : ℝ := 93/100

end Tangle

end

end OAI.Geometry.Skein.SectorModel
