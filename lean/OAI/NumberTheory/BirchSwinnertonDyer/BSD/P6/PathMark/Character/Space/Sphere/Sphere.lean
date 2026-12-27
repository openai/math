module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Sing.Comparison
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.BQ
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.PathMark.Character.Planes
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.QP.ToScene
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Sing.SmoothCube
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.QP.Gm
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.EvCells

/-!
# An explicit sphere in projective space

On the projective line with coordinates [v:w]:
`panel true` is [1:r exp(τt)] and
`panel false` is [r exp(-τt):1], where τ=2πi.
As normalized cubical chains, both have boundary the same circle,
positively oriented in the left coordinate w/v.
`globe` is true-panel minus false-panel.

For the sign check `bEval_one`, use the joist Ga₊ ← Gm → Ga₋
whose two-arrow differential on Gm picks Ga₊ minus Ga₋.
Suppose the cocycle y pulled to this MV diagram agrees up to coboundary
with z on Gm in the odd slot. Write

    pull(y) − peek(z) = d(v).

Thus y on the chart Ga± is dv±; and

    −z = −dv(Gm) + (v₊)|Gm − (v₋)|Gm.

Evaluating on the equatorial loop, the RHS is the difference of the
values of y on the two caps, hence equals the evaluation on `globe`.
For z = − winding class this gives +1. We obtain the coboundary in raw
cochains via quasi-isomorphism; the argument with v is then `MV.trace`.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open CategoryTheory Real

namespace BSD.P6.PathMark.Character.Space.Sphere

open BSD.Common Plate Sing
open scoped Analytic

lemma hol_enter : (Salon ℂ).Hol ((QP.ga ℚ).scene archQ) (fun z => z) :=
  fun _ => (QP.ga ℚ).space.holAt_iff_analytic.mpr
    ((GS.Ga.analyticPtAt_iff archQ).mpr analyticAt_id)

lemma hol_exit : ((QP.ga ℚ).scene archQ).Hol (Salon ℂ) (fun z => z) :=
  fun _ => Scene.holAt_iff_plots.mpr fun _ h =>
    Scene.holAt_salon_iff.mpr ((GS.Ga.analyticPtAt_iff archQ).mp
      ((QP.ga ℚ).space.holAt_iff_analytic.mp h))

lemma hol_exp : (Salon ℂ).Hol ((QP.gm ℚ).scene archQ) (QP.gmExp archQ) :=
  fun z => (QP.gm ℚ).space.holAt_iff_analytic.mpr
    (GS.Gm.analyticPtAt_iff.mpr ((show AnalyticAt ℂ Complex.exp z by fun_prop).congr
      (Filter.Eventually.of_forall fun _ => (QP.gmExp_val _ _).symm)))

/-- Positive (+2πi) or negative (−2πi). -/
def spin : Bool → ℂ
  | true => 2 * π * Complex.I
  | false => -(2 * π * Complex.I)

lemma exp_spin (b) : Complex.exp (spin b) = 1 := by
  cases b <;> simp [spin,Complex.exp_neg]

def disk (b : Bool) (x : Fin 2 → ℝ) : ℂ := x 0 * Complex.exp (x 1 * spin b)

lemma smooth_disk (b) : (boxRoom 2).Smooth (Room ℂ) (disk b) := by
  rw [Stage.smooth_room_iff]
  unfold disk
  simp only [show Complex.ofReal = Complex.ofRealCLM from rfl]
  fun_prop

abbrev scene (X : QP ℚ) := X.scene archQ

def rim (x : Fin 1 → ℝ) : (QP.gm ℚ).space.pt archQ :=
  QP.gmExp archQ (x 0 * spin true)

lemma smooth_rim : (boxRoom 1).Smooth (scene (QP.gm ℚ)) rim :=
  (Stage.smooth_room_iff.mpr (Complex.ofRealCLM.contDiff.comp (by fun_prop) |>.mul contDiff_const) :
    (boxRoom 1).Smooth (Room ℂ) (fun x => x 0 * spin true)).trans hol_exp.smooth

def chart : Bool → (QP.ga ℚ ⟶ Space 2)
  | true => leftChart.incl
  | false => rightChart.incl

def side : Bool → (QP.gm ℚ ⟶ QP.ga ℚ)
  | true => QP.gmIncl ℚ
  | false => reciprocal

lemma shared : side true ≫ chart true = side false ≫ chart false :=
  (shut.naturality Joist.fork.plus).trans (shut.naturality Joist.fork.minus).symm

def diskChart (b : Bool) (x : Fin 2 → ℝ) : (QP.ga ℚ).space.pt archQ := disk b x

lemma smooth_disk_chart (b) :
    (boxRoom 2).Smooth (scene (QP.ga ℚ)) (diskChart b) :=
  (smooth_disk b).trans hol_enter.smooth

def panel (b : Bool) (x : Fin 2 → ℝ) : (Space 2).space.pt archQ :=
  (chart b).hom.app archQ (diskChart b x)

lemma panel_left (x) : PS.Point.Coords (panel true x) ![1,disk true x] :=
  leftChart.coords archQ _

lemma panel_right (x) : PS.Point.Coords (panel false x) ![disk false x,1] :=
  rightChart.coords archQ _

lemma smooth_panel (b) :
    (boxRoom 2).Smooth (scene (Space 2)) (panel b) :=
  (smooth_disk_chart b).trans ((chart b).hom.hol_app archQ).smooth

abbrev chains (X) := SmCh (scene X).toStage

abbrev send {X Y} (f : X ⟶ Y) : (chains X).Hom (chains Y) :=
  smPush (f.hom.hol_app archQ).smooth

lemma send_send {X Y Z} (f : X ⟶ Y) (g : Y ⟶ Z) (z) :
    send g (send f z) = send (f ≫ g) z :=
  Shape.mapCh_mapCh _ _ _

def equator : chains (QP.gm ℚ) :=
  sCube smooth_rim

def cap (b : Bool) : chains (QP.ga ℚ) :=
  sCube (smooth_disk_chart b)

def globe : chains (Space 2) :=
  sCube (smooth_panel true) - sCube (smooth_panel false)

lemma send_cap (b) : send (chart b) (cap b) = sCube (smooth_panel b) :=
  smPush_sCube _ _

lemma d_cap (b) :
    (chains (QP.ga ℚ)).d (cap b) = send (side b) equator := by
  rw [cap,d_sCube,Fin.sum_univ_two,equator,send,smPush_sCube]
  let f := smooth_disk_chart b
  have k : sCube ((insRoom 1 1).trans f) = sCube ((insRoom 1 0).trans f) := by
    refine sCube_congr _ _ fun x => ?_
    simp [diskChart,disk,exp_spin]
    rfl
  have h : sCube ((insRoom 0 0).trans f) = 0 := by
    refine sCube_zero _ ⟨0, fun x y _ => ?_⟩
    simp [diskChart,disk]
  rw [k,h,sub_zero,sub_self,tw_zero,add_zero]
  simp
  refine sCube_congr _ _ fun x => ?_
  have val (y) : (side b).hom.app archQ (rim y) = Complex.exp (y 0 * spin b) := by
    cases b
    · change (((rim y).toMul)⁻¹ : ℂˣ).val = _
      rw [Units.val_inv_eq_inv_val,rim, QP.gmExp_val]
      simp [spin,Complex.exp_neg]
    · exact QP.gmExp_val _ _
  simp [diskChart,disk,val]

lemma globe_cycle : (chains (Space 2)).Cycle globe := by
  unfold DG.Cycle
  rw [globe,←send_cap,←send_cap,map_sub,DG.Hom.d_apply,DG.Hom.d_apply,
    d_cap,d_cap,send_send,send_send,shared,sub_self]

lemma globe_deg : (chains (Space 2)).Deg (-2) globe :=
  (deg_sCube _).sub (deg_sCube _)

abbrev forget (X : QP ℚ) := forgetCh (scene X).toStage

lemma forget_equator : forget _ equator =
    edge ((QP.gmMark archQ).turnPath 1).continuous := by
  rw [equator,forget,forgetCh_sCube]
  refine cube_congr _ _ fun x => Additive.toMul.injective (Units.ext ?_)
  simp [rim,QP.gmExp_val,QP.turnPath_val,spin, Box.toReal]

/-- Ordinary homology class of the globe. -/
def orientation : (Ch ((Space 2).space.pt archQ)).H :=
  DG.cl _ (forget _ globe) ((forget _).cycle globe_cycle)

/-! ## MV evaluation -/

namespace MV

open Dia Joist

abbrev T := (RawTh ℚ).pre (QP.ptFunctor archQ)
abbrev cvt := (tQ ℚ).pre (QP.ptFunctor archQ)

variable {J : Joist} {F : J.Obj ⥤ QP ℚ} {X : QP ℚ}

lemma lift_eq (η : F ⟶ J.cst X)
    (a : T.obj X) (b : T.obj (F.obj J.src)) (ha hb)
    (e : (Joist.send η).BQ (cvt.ev (of X) (DG.cl ((of X).eval T) a ha)) =
      (peek F).BQ (cvt.ev _ (DG.cl ((of (F.obj J.src)).eval T) b hb))) :
    ((run F).eval T).Boundary ((Joist.send η).eval T a - (peek F).eval T b) := by
  have h : (Joist.send η).ev T (DG.cl _ a ha) = (peek F).ev T (DG.cl _ b hb) := by
    apply (cvt.ev_bijective (run F) (fun _ => q_qi _ _)).1
    rw [Theory.Hom.ev_natural,Theory.Hom.ev_natural]
    exact e
  rwa [Hom.ev_cl,Hom.ev_cl,DG.cl_eq] at h

abbrev C (X : QP ℚ) := Ch (X.space.pt archQ)

abbrev pay {X Y : QP ℚ} (f : X ⟶ Y) :=
  push (f.hom.continuous_app archQ)

abbrev val {X} (a : T.obj X) (z : C X) :=
  let b : Raw (X.space.pt archQ) ℚ := a
  b z

lemma val_zero {X} (a : T.obj X) : val a 0 = 0 := by
  change Raw (X.space.pt archQ) ℚ at a
  exact map_zero a

lemma trace (η : F ⟶ J.cst X) (a : T.obj X) (b : T.obj (F.obj J.src))
    (h : ((run F).eval T).Boundary ((Joist.send η).eval T a - (peek F).eval T b))
    (r : C (F.obj J.src)) (hr : (C (F.obj J.src)).Cycle r)
    (x : C (F.obj J.pos)) (y : C (F.obj J.neg))
    (hx : (C (F.obj J.pos)).d x = pay (F.map J.plus) r)
    (hy : (C (F.obj J.neg)).d y = pay (F.map J.minus) r) :
    val a (pay (η.app J.pos) x) - val a (pay (η.app J.neg) y) = -val b r := by
  obtain ⟨v,hv⟩ := h
  let u (i) : T.obj (F.obj i) := (run F).get T v i
  have tgt (i : J.I) : T.pull (η.app (J.tgt i)) a = (T.obj _).d (u (J.tgt i)) := by
    have p := congrFun (congrArg ((run F).get T) hv.symm) (J.tgt i)
    rw [map_sub,Pi.sub_apply,Hom.get_eval,Hom.get_eval,send_tgt,peek_tgt,
      get_d,δ_tgt,show (run F).deg (J.tgt i) = 0 from rfl] at p
    simp at p
    exact p
  have src : -(T.obj _).d (u J.src) +
      (T.pull (F.map J.plus) (u J.pos) - T.pull (F.map J.minus) (u J.neg)) = -b := by
    have p := congrFun (congrArg ((run F).get T) hv) J.src
    rw [map_sub,Pi.sub_apply,Hom.get_eval,Hom.get_eval,send_src,peek_src,
      get_d,δ_src,show (run F).deg J.src = 1 from rfl] at p
    simp at p
    refine Eq.trans p ?_
    exact congrArg Neg.neg (T.pull_id _ b)
  have cap (i) (z : C (F.obj (J.tgt i))) : val a (pay (η.app (J.tgt i)) z) =
      val (u (J.tgt i)) ((C (F.obj (J.tgt i))).d z) :=
    congrArg (fun w => val w z) (tgt i)
  rw [cap,cap,hx,hy]
  have rim : -val (u J.src) ((C (F.obj J.src)).d r) +
      (val (u J.pos) (pay (F.map J.plus) r) -
        val (u J.neg) (pay (F.map J.minus) r)) = -val b r :=
    congrArg (fun w => val w r) src
  rwa [hr.eq,val_zero,neg_zero,zero_add] at rim

end MV

open MV Joist

lemma forget_send {X Y : QP ℚ} (f : X ⟶ Y) (z) :
    forget _ (send f z) = pay f (forget _ z) :=
  forgetCh_smPush _ _

lemma d_disk (b) :
    (C (QP.ga ℚ)).d (forget _ (cap b)) = pay (side b) (forget _ equator) := by
  rw [DG.Hom.d_apply₀,d_cap,forget_send]

lemma cycle_forget_equator :
    (C (QP.gm ℚ)).Cycle (forget _ equator) := by
  simp [DG.Cycle,forget_equator,C]

theorem bEval_mv (y : (Space 2).BQ) (z : (QP.gm ℚ).BQ)
    (e : (Joist.send shut).BQ y = (peek two).BQ z) :
    bEval ((Space 2).space.pt archQ) ℚ y orientation =
      -evalLoop (.mk ((QP.gmMark archQ).turnPath 1)) z := by
  change Betti ((Space 2).space.pt archQ) ℚ at y
  change Betti ((QP.gm ℚ).space.pt archQ) ℚ at z
  obtain ⟨a,ha,rfl⟩ := exists_bQ_cl y
  obtain ⟨b,hb,rfl⟩ := exists_bQ_cl z
  rw [orientation,bEval_bQ_cl, DG.Hom.H_cl, evalLoop_cl_q _ _ hb,
    globe,←send_cap,←send_cap,map_sub,forget_send,forget_send,map_sub,←forget_equator]
  exact MV.trace shut a b (lift_eq shut a b ha hb e)
    _ cycle_forget_equator _ _ (d_disk true) (d_disk false)

/-- The class normalized via the MV cone with minus the winding class
evaluates to +1 on the standard sphere. -/
theorem bEval_one (y : (Space 2).BQ)
    (e : (Joist.send shut).BQ y =
      (peek two).BQ (- (QP.gmMark archQ).winding ℚ)) :
    bEval ((Space 2).space.pt archQ) ℚ y orientation = 1 := by
  rw [bEval_mv y _ e,map_neg,neg_neg,CircleMark.evalLoop_turnPath,Int.cast_one]

end BSD.P6.PathMark.Character.Space.Sphere

end OAI.NumberTheory.BirchSwinnertonDyer
