module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.SystemGrouping
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.GLift.Good
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Sky.Periscope
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Pulse.Roll.Banner
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Pulse.Dub.Deck
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Pulse.Dub.Harvest
import OAI.NumberTheory.Langlands.LMS.Disintegration.Rank
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Place.CanSpecGroups
import OAI.NumberTheory.Langlands.ArithmeticIntersections.GLift.Flag
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Sky.GroupedEval
import OAI.NumberTheory.Langlands.EN.Print.PrintMetric
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Pulse.CueEcho
import OAI.NumberTheory.Langlands.Sb.SbPairTensor

/-!
# Transfer a prime arithmetic test to a sector
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Pulse

open Real ArithmeticIntersections Arith Filter
namespace Roll

variable {R : Arith} [HaveSun] [Full R] {v : R.Place}
variable {A B : Row R.B}

open _root_.MeasureTheory

omit [Full R] in
private lemma via_eval {x y : v.Lat A.bdl} {p : ℝ}
    (h : ∀ e : v.Eval, A.dim * gap (e.pt x) (e.pt y) ≤ p) : gap x y ≤ p := by
  have i (z : v.Lat A.bdl) : Integrable (fun e => e.value z) v.law :=
    (Place.Eval.continuous_value z).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  rw [gap,← Place.integral_value,← Place.integral_value (x ⊓ y),
    ← integral_sub (i _) (i _)]
  calc
    _ ≤ ∫ _ : v.Eval, p ∂v.law := by
      apply integral_mono ((i _).sub (i _)) (integrable_const p)
      intro e
      have b := h e
      rw [gap,← e.pt_inf,e.rank_pt,e.rank_pt,← sub_div,
        mul_div_cancel₀ _ A.dim_pos.ne'] at b
      exact b
    _ = _ := by simp

def evaluation (v : R.Place) (X : A.bdl.Cut) (Y : (A*B).bdl.Cut)
    (a : ℝ) (q : v.Lat B.bdl) : ℝ :=
  gap (v.canSpec.strip (-a) a (A*B).bdl (X.tensor ⊤) ⊓ (0 : v.Lat A.bdl).tensor q)
    (v.canSpec.strip (-a) a (A*B).bdl Y)

omit [Full R] in
private lemma eval_le (X : A.bdl.Cut) (Y : (A*B).bdl.Cut)
    {a p : ℝ} {q : v.Lat B.bdl}
    (h : ∀ e : v.Eval, (A*B).dim * printGap e X Y a q ≤ p) :
    evaluation v X Y a q ≤ p := by
  apply via_eval (A := A*B)
  intro e
  specialize h e
  rw [printGap,← e.pt_zero,e.mul_pt] at h
  rw [e.pt_inf]
  exact h

variable [GroupingKit R] [SystemGrouping R] {u : R.Place} (hu : v.SectorOf u)

include hu in
lemma transfer (X : A.bdl.Cut) (Y : (A*B).bdl.Cut)
    {a p : ℝ} {q : u.Lat B.bdl}
    (h : ∀ e : v.Eval, (A*B).dim * printGap (e.expand u) X Y a q ≤ p) :
    evaluation v X Y a (u.resLat v q) ≤ p := by
  obtain ⟨f,hf,_⟩ := hu.system.eval
  apply eval_le
  intro e
  specialize h e
  have st (Z : (A*B).bdl.Cut) :
      f e (stripe (e.expand u) (-a) a Z) = stripe e (-a) a Z := by
    rw [stripe,stripe,hf,Specialization.strip,Specialization.strip,
      hu.system.resLat_grow,hu.canSpec]
  rw [printGap,← (f e).gap_map,(f e).map_inf,(f e).map_mul,(f e).map_zero,hf,st,st] at h
  exact h

include hu in
lemma clip_down (X : A.bdl.Cut) (Y : (A*B).bdl.Cut)
    {a p : ℝ} (ha : 0 ≤ a) {y : u.system B} (yg : u.sections.Good y)
    (h : ∀ (ω : v.Eval) (q : u.Lat B.bdl),
      u.scalarLat _ (-a) ≤ q → q ≤ u.scalarLat _ a →
      chop 0 (u.sections.rep y (ω.expand u)) a = (ω.expand u).pt q →
      (A*B).dim * printGap (ω.expand u) X Y a q ≤ p) :
    ∃ q : v.Lat B.bdl, q.pt = chop 0 (u.res v y) a ∧
      v.scalarLat _ (-a) ≤ q ∧ q ≤ v.scalarLat _ a ∧
      evaluation v X Y a q ≤ p := by
  have m : chop 0 y a ∈ Place.Lat.pt '' Set.Icc
      (u.scalarLat _ (-a)) (u.scalarLat _ a) := by
    rw [Place.image_pt_Icc,Place.Lat.pt_scalarLat,Place.Lat.pt_scalarLat]
    exact ⟨le_chop ..,chop_le _ _ ha⟩
  obtain ⟨q,⟨lo,hi⟩,eq⟩ := m
  have eq' : (u.resLat v q).pt = chop 0 (u.res v y) a := by
    rw [← hu.system.res_pt,eq,chop,chop,hu.system.res_sup,hu.system.res_inf,
      hu.system.res_shift,hu.system.res_shift,hu.system.res_zero]
  refine ⟨_,eq',?_,?_,transfer hu X Y (fun ω => h ω q lo hi ?_)⟩
  · rw [← Place.Lat.pt_le,eq',Place.Lat.pt_scalarLat]
    exact le_chop ..
  · rw [← Place.Lat.pt_le,eq',Place.Lat.pt_scalarLat]
    exact chop_le _ _ ha
  · have g : u.sections.Good (0 : u.system B) := by
      rw [← Place.Lat.pt_zero]
      exact Place.Lat.good_pt _
    have z : u.sections.rep (0 : u.system B) (ω.expand u) = 0 := by
      rw [← Place.Lat.pt_zero,Place.Lat.rep_pt,Place.Eval.pt_zero]
    rw [← Place.Lat.rep_pt,eq,chop,chop,
      (yg.inf (g.shift _)).rep_sup (g.shift _),
      yg.rep_inf (g.shift _),g.rep_shift,g.rep_shift,z]

end Roll
end OAI.NumberTheory.Langlands.ArithmeticShtukas.Pulse

/-!
## Beacon lift and transfer
-/

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Pulse

open Real ArithmeticIntersections Arith EN Filter _root_.MeasureTheory ProbabilityTheory
namespace Roll

open Geometry.Langlands Probability.Langlands

variable {R : Arith} [HaveSun] [Full R] {u v : R.Place}
variable {K : LabelKit} {N : Sky K R} (G : GLift N)
variable {B : Lab K} [N.Good] [N.Grouped] [G.Good] (hu : v.SectorOf u)

def ray (u : R.Place) (ω : v.Eval) (y : State (N.loc v) B) :=
  G.fiber 1 (ω.expand u) (N.periscope u ω y)

omit [N.Good] [N.Grouped] in
lemma fiber_gas (ω : v.Eval) (y : State (N.fiber ω) B)
    {d} (h : dist y 0 = d) :
    displacement 0 (G.fiber 1 ω y) = gaussianReal 0 (d ^ 2).toNNReal := by
  rw [← (G.fiber 1 ω).map_zero,G.fiberLaw,dist_comm 0 y,h,
    show (1 : PosReal).val = 1 by rfl,one_mul]

omit [Full R] in
private lemma gas_local {A : Row R.B} (x : v.system A)
    (μ : Measure ℝ) [IsFiniteMeasure μ]
    (h : ∀ ω, displacement 0 (v.sections.rep x ω) = μ) :
    displacement 0 x = μ := by
  have rep0 (ω : v.Eval) (s : ℝ) :
      v.sections.rep (shift (0 : v.system A) s) ω = shift 0 s := by
    rw [← Place.Lat.pt_scalarLat, Place.Lat.rep_pt, ω.pt_scalarLat]
  apply displacement_eq
  · rw [← h (Classical.arbitrary _)]
    exact integrable_displacement ..
  intro s
  rw [← (v.sections.avg_gap _ _).integral_eq]
  calc
    _ = ∫ _ : v.Eval, callPayoff μ s ∂v.law := by simp
    _ = _ := integral_congr_ae (Eventually.of_forall fun ω => by
      dsimp only
      rw [rep0,← h ω,callPayoff_displacement])

include hu

lemma gas (y : State (N.loc v) B) (hy : N.reg y)
    {d} (vol : ∀ ω : v.Eval, dist (N.periscope u ω y) 0 = d) :
    displacement 0 (G.loc 1 v y) =
      gaussianReal 0 (dist (G.loc 1 v y) 0 ^ 2).toNNReal := by
  have z := (N.evalGood v).reg_zero B
  have w := (N.periscopeGood hu).integral_dist_sq hy z
  simp only [N.periscope_zero hu,vol,integral_const,probReal_univ,one_smul] at w
  have ds := (G.loc 1 v).dist_sq y 0
  rw [(G.loc 1 v).map_zero,show (1 : PosReal).val = 1 by rfl,one_mul,← w] at ds
  rw [ds]
  apply gas_local
  intro ω
  rw [G.eval _ _ _ hy]
  apply fiber_gas
  rw [← (N.evalGood v).eval_zero,← N.periscope_dist hu ω hy z,N.periscope_zero hu,vol]

lemma solar [EvalRank] (ω : v.Eval) (x : State N.gen B) :
    ray G u ω (N.sun v x) = (ω.expand u).canSun (G.gen 1 x) := by
  rw [ray,N.periscope_sun hu,← Sky.Good.eval_sun,← G.eval _ _ _ (Sky.Good.reg_sun ..),← G.solar]
  exact u.canSpec.rep_app _ _

variable [GroupingKit R] [SystemGrouping R] {A : Row R.B}

lemma deliver (X : A.bdl.Cut) (Y : (A*G.row 1 B).bdl.Cut)
    {a p : ℝ} (ha : 0 ≤ a) {y : State (N.loc v) B} (hy : N.reg y)
    (h : ∀ (ω : v.Eval) (q : u.Lat (G.row 1 B).bdl),
      u.scalarLat _ (-a) ≤ q → q ≤ u.scalarLat _ a →
      chop 0 (ray G u ω y) a = (ω.expand u).pt q →
      (A*G.row 1 B).dim * printGap (ω.expand u) X Y a q ≤ p) :
    ∃ q : v.Lat (G.row 1 B).bdl, q.pt = chop 0 (G.loc 1 v y) a ∧
      v.scalarLat _ (-a) ≤ q ∧ q ≤ v.scalarLat _ a ∧
      evaluation v X Y a q ≤ p := by
  obtain ⟨y,hz,rfl⟩ := N.exists_reg_res hu hy
  rw [← G.restrict _ hu]
  apply clip_down hu X Y ha (G.sections _ _ hz)
  intro ω q ql qu cq
  apply h ω q ql qu
  rwa [ray,N.periscope_res hu ω hz,← G.eval _ _ _ hz]

end Roll
end OAI.NumberTheory.Langlands.ArithmeticShtukas.Pulse

/-!
## Endpoint arithmetic budget
-/

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Pulse

open Real ArithmeticIntersections Arith EN Filter Dub
open scoped Ac
namespace Roll

variable {B : Base} {E : GField} (D : Deck B E) [D.Static]
variable {K : LabelKit} [HaveSun] [Full B.R] {N : Sky K B.R} (G : GLift N)
variable {A : Lab K}

omit [HaveSun] [Full B.R] in
lemma rankDeck : D.X.rank = D.w := (Sb.rk_top _).symm.trans D.rank

abbrev rack := D.X.row ((rankDeck D).trans_gt D.pos)

abbrev rail (A : Lab K) := rack D * G.row 1 A

lemma width (A : Lab K) : (rail D G A).dim = D.w := by
  rw [rail, Row.dim_mul, G.dim, mul_one]
  exact rankDeck D

def mark (U : (rail D G A).bdl.Cut) (f : Profile E.G) : (rail D G A).bdl.Cut :=
  U ⊔ (D.slot f).tensor ⊤

private lemma spill (U : (rail D G A).bdl.Cut) {f t : Profile E.G}
    (h : Apart f t) (X : (G.row 1 A).bdl.Cut) :
    gap ((D.slot (f+t)).tensor X) (mark D G U f) ≤ gap ((D.slot t).tensor X) U := by
  rw [D.join_slot h,Sb.sup_tensor,sup_comm]
  have m : (D.slot f).tensor X ≤ mark D G U f :=
    (Sb.tensor_mono le_rfl le_top).trans le_sup_right
  rw [BT.gap_sup_of_le _ m]
  exact gap_anti_right le_sup_left _

private lemma leak (X : D.X.Cut) {V W : (G.row 1 A).bdl.Cut} (h : W ≤ V) :
    gap (X.tensor V) (X.tensor W) ≤ D.w * gap V W := by
  calc
    _ = rk X * gap V W := by
      rw [gap,inf_eq_right.mpr (Sb.tensor_mono le_rfl h),Sb.rk_tensor,Sb.rk_tensor,
        gap,inf_eq_right.mpr h,mul_sub]
    _ ≤ _ := mul_le_mul_of_nonneg_right ((rk_mono le_top).trans D.rank.le) (gap_nonneg ..)

variable [G.Good]

lemma bill (U : (rail D G A).bdl.Cut) {f t : Profile E.G}
    (h : Apart f t) {c σ p : ℝ} (hc : 0 < c) (hs : 0 < σ)
    (x : State N.gen A) (n : dist x 0 = σ)
    (remote : gap ((D.slot t).tensor ((G.flag 1 x).ge 0)) U ≤ p) :
    gap ((D.slot (f+t)).tensor ((G.flag 1 x).ge (-c⁻¹))) (mark D G U f) ≤
      D.w * (c⁻¹ / σ) + p := by
  have b : (G.flag 1 x).ge 0 ≤ (G.flag 1 x).ge (-c⁻¹) :=
    Score.ge_antitone _ (neg_nonpos.mpr (by positivity))
  apply (spill D G U h _).trans
  refine (gap_triangle _ _ _).trans (add_le_add ((leak D G _ b).trans ?_) remote)
  apply mul_le_mul_of_nonneg_left _ D.pos.le
  rw [← neg_add_cancel c⁻¹]
  apply gauss_gap _ hs (by positivity)
  rw [G.law_flag,n,show (1 : PosReal).val = 1 by rfl, one_mul]

variable [EvalRank] [N.Good] [N.Grouped]
    {u v : B.R.Place} (hu : v.SectorOf u)

structure Meld {e : u.Eval} (r : e.system (rack D)) (X : D.X.Cut) (a δ : ℝ) : Prop where
  through : stripe (A := rack D) e 0 (2*a) X ≤ r
  excess : D.w * gap r (stripe (A := rack D) e 0 (2*a) X) ≤ 2*a*δ

include hu in
lemma endpoint (U : (rail D G A).bdl.Cut) {f t : Profile E.G}
    (h : Apart f t) {c σ p δ a : ℝ} (hc : 0 < c) (hs : 0 < σ)
    (ha : 0 < a) (price : D.w * (c⁻¹ / σ) ≤ δ)
    {x : State N.gen A} (n : dist x 0 = σ)
    (remote : gap ((D.slot t).tensor ((G.flag 1 x).ge 0)) U ≤ p)
    {y : State (N.loc v) A} (terminal : y = N.sun v (dilate (c*a) x))
    (ω : v.Eval) {r : (ω.expand u).system (rack D)}
    (m : Meld D r (D.slot (f+t)) a δ) :
    EndOK (mark D G U f) a (p + 2*δ) r (ray G u ω y) := by
  refine ⟨D.slot (f+t),(G.flag 1 x).ge (-c⁻¹),?_,?_⟩
  · have b := (bill D G U h hc hs x n remote).trans (add_le_add price le_rfl)
    rw [show (rack D * G.row 1 A).dim = D.w from width D G A]
    apply (add_le_add m.excess (mul_le_mul_of_nonneg_left b (by positivity))).trans
    exact le_of_eq (by ring)
  · rw [terminal,solar G hu,Print.map_dilate]
    exact stamp_sun _ ha hc _

open Rack
variable {Ω : Type} {J : JensenTest Ω} {a : Ω → ℝ}
    {y : Ω → State (N.loc v) A} {hit : Ω → Profile E.G → Prop}
    {δ : ℝ}

/-- Slot motion and lifted signaling are jointly marked at the coarser evaluation. -/
def Staged (u : B.R.Place) (J : JensenTest Ω)
    (a : Ω → ℝ) (y : Ω → State (N.loc v) A)
    (hit : Ω → Profile E.G → Prop) (δ : ℝ) :=
  ∀ ω : v.Eval,
    let S := (ω.expand u).system
    ∃ (g : Gens S Ω) (r : Ω → S (rack D)),
      Joint J S g ∧ Mark J S g r ∧
      Mark J S g (fun z => ray G u ω (y z)) ∧
      (∀ z, r z ≤ shift 0 (2*a z)) ∧
      ∀ z f, hit z f → Meld D (r z) (D.slot f) (a z) δ

include hu in
lemma concert [NatTransferWorks.{0,0}] [GroupingKit B.R] [SystemGrouping B.R]
    (harm : a ∈ J.h) (ha : ∀ z, 0 < a z)
    (reg : ∀ z, N.reg (y z))
    {d} (vol : ∀ z ω, dist (N.periscope u ω (y z)) 0 = a z*d)
    (stage : Staged D G u J a y hit δ)
    {F} (center : hit J.center F)
    {c σ} (hc : 0 < c) (hs : 0 < σ) (price : D.w * (c⁻¹ / σ) ≤ δ)
    (dp : 0 ≤ δ)
    (U : (rail D G A).bdl.Cut) (f : Profile E.G)
    {p τ} (hp : 0 ≤ p) (tp : 0 ≤ τ)
    (access : ∀ᶠ z in J.source.ae, a z ≤ τ ∨ ∃ t, ∃ x : State N.gen A,
      hit z (f+t) ∧ Apart f t ∧ dist x 0 = σ ∧
      gap ((D.slot t).tensor ((G.flag 1 x).ge 0)) U ≤ p ∧
      y z = N.sun v (dilate (c*a z) x)) :
    ∃ q : v.Lat (G.row 1 A).bdl,
      q.pt = chop 0 (G.loc 1 v (y J.center)) (a J.center) ∧
      v.scalarLat _ (-a J.center) ≤ q ∧ q ≤ v.scalarLat _ (a J.center) ∧
      evaluation (A := rack D) v (D.slot F) (mark D G U f) (a J.center) q ≤
        2*a J.center*(p+2*δ) + D.w*(2*τ) := by
  apply deliver G hu _ _ (ha _).le (reg _)
  intro ω q ql qu cq
  obtain ⟨g,r,j,rm,ym,top,slot⟩ := stage ω
  rw [← width D G A]
  exact cylinder _ _ j harm (fun z => (ha z).le) rm top
    (slot _ _ center).through ym
    (fun z => fiber_gas G _ _ (vol z ω)) (by positivity) tp
    (access.mono fun z => Or.imp id (by
      rintro ⟨t,x,jt,b,n,k,l⟩
      exact endpoint D G hu U b hc hs (ha z) price n k l ω (slot _ _ jt)))
    ql qu cq

end Roll
end OAI.NumberTheory.Langlands.ArithmeticShtukas.Pulse
