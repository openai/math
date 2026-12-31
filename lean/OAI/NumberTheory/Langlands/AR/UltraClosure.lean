module

public import OAI.NumberTheory.Langlands.AR.UltraAPI
import OAI.NumberTheory.Langlands.AR.Series.SeriesStationary
import OAI.NumberTheory.Langlands.UFrame.ScaleMap.ScaleAction
import OAI.NumberTheory.Langlands.AR.Hom.HomBasic

/-!
# A passive step in the ultralimit

On rows, take the coordinatewise transition. On generic and local categories,
take the functors between scaled limit categories, then transfer isomorphisms
and passive cells.
-/

noncomputable section

namespace OAI.NumberTheory.Langlands.AR.LadderSeries

open Filter

variable {I Ω J : Type} {n : I → ℝ} (d : LadderSeries n Ω J) (t : ℕ)

theorem nonpos_level : (d.level t).Nonpos :=
  fun i => (d.nonpos i).nonpos t

abbrev src (i) := (d.Z i).step t

theorem src_valid (i) : (d.src t i).Valid d.L :=
  (d.nonpos i).tower.valid t

theorem src_scales (i) : (d.src t i).Scales 1 :=
  (d.src_valid t i).toScales

theorem admit (X : (d.level t).rows.cat) :
    (d.level (t+1)).Admit (fun i => (d.src t i).row ((d.level t).eval i X)) := by
  have h := (d.level t).admit X
  constructor
  · obtain ⟨M, hm⟩ := h.bound
    refine ⟨M, hm.mono (fun i hi => ?_)⟩
    change d.k i * len _ (((d.Z i).R (t+1)).gen ((d.src t i).row _)) ≤ M
    rw [(d.src_scales t i).gen_len, one_mul]
    exact hi
  · apply tendsto_of_tendsto_of_tendsto_of_le_of_le h.top
      (tendsto_const_nhds (x := (0 : EReal)))
    · intro i
      have he := (d.src_scales t i).d_le (X := (d.level t).eval i X) ⊤
      rw [Hom.genSub_top] at he
      exact mul_le_mul_of_nonneg_left he (EReal.coe_nonneg.mpr (d.pos i).le)
    · intro i
      exact mul_nonpos_of_nonneg_of_nonpos (EReal.coe_nonneg.mpr (d.pos i).le)
        (d.nonpos_level _ i _ _)

@[instance_reducible]
def row : AF (d.level t).rows.cat (d.level (t+1)).rows.cat :=
  let f i := ((d.level t).eval i).seq (d.src t i).row
  { obj := fun X => (d.level (t+1)).row _ (d.admit t X)
    map := fun g => (d.level (t+1)).arrow _ _ (fun i => (f i).map g)
    map_aid := fun X => (d.level _).ext_eval (fun i => by
      rw [Series.eval_arrow, AF.map_aid, AF.map_aid]; rfl)
    map_seq := fun g h => (d.level _).ext_eval (fun i => by
      rw [AF.map_seq]; exact (f i).map_seq g h)
    map_add := fun g h => (d.level _).ext_eval (fun i => by
      rw [AF.map_add]; exact (f i).map_add g h) }

theorem row_thread :
    (d.level t).rowRep.Thread (d.level (t+1)).rowRep (d.row t) (fun i => (d.src t i).row) where
  obj := by intro _ _ hx; cases hx; exact .rep
  map := by intro _ _ _ _ _ _ ha; cases ha; exact .image _

variable [Serre.Available.{0}]

def gen :=
  d.U.scaleMap d.k d.pos (fun i => (d.src t i).gen) (fun i => (d.src_scales t i).gen)

def loc (v : I) :=
  d.U.scaleMap d.k d.pos (fun i => (d.src t i).loc v) (fun i => (d.src_scales t i).loc v)

variable [d.U.CI]

abbrev ar := (d.nonpos_level t).ar

abbrev clock : (d.ar t).Stationary :=
  (d.nonpos_level t).stationary (fun i => (d.Z i).clock t)

abbrev replay := (d.nonpos_level t).replay

@[instance_reducible]
def hom : (d.ar t).Hom (d.ar (t+1)) :=
  (d.replay t).lift (d.replay _) (fun i => (d.src t i).toHom)
    (d.row_thread t) (d.gen t).thread (fun v => (d.loc t v).thread)

theorem thread : (d.replay t).Thread (d.replay (t+1)) (d.hom t) (fun i => (d.src t i).toHom) :=
  Replay.lift_thread ..

@[instance_reducible]
def step : Passive Ω (d.ar t) (d.ar (t+1)) :=
  Replay.passive (d.src t) (d.thread t)

theorem swap : (d.step t).HasSwap (d.step (t+1)) :=
  Replay.hasSwap _ (d.thread t) _ (d.thread (t+1)) (fun i => (d.nonpos i).tower.swap t)

variable (X : (d.level t).rows.cat)

theorem genSub_g (x) :
    (d.step t).genSub ((d.level t).g X x) =
      (d.level (t+1)).g ((d.step t).row X) (fun i => (d.src t i).genSub (x i)) :=
  ((d.level t).genPlan.sub_thread (d.level (t+1)).genPlan (d.thread t).gen
    (d.gen t).scales.exact _ _
    ((d.thread t).gi ((d.level t).rowRep.rep_obj X)) x).symm

theorem winSub_w (v a b x) :
    (d.step t).winSub v ((d.level t).w v X a b x) =
      (d.level (t+1)).w v ((d.step t).row X) a b (fun i => (d.src t i).winSub v (x i)) :=
  (((d.level t).locPlan v).sub_thread ((d.level (t+1)).locPlan v) ((d.thread t).loc v)
    (d.loc t v).scales.exact _ _
    ((d.thread t).wi v ((d.level t).rowRep.rep_obj X) a b) x).symm

theorem eval_row (w) :
    (fun i => ((d.level (t+1)).eval i).map (((d.step t).rowOp.eval w).app X)) =
      (fun i => ((d.src t i).rowOp.eval w).app ((d.level t).eval i X)) :=
  (d.level (t+1)).eval_eq
    ((d.thread t).row.eval_arrow (a := fun i => (d.src t i).rowOp)
      ((d.level t).rowRep.rep_obj X) w)

theorem rect_g (w x) :
    (d.step t).rect w ((d.level t).g X x) =
      (d.level (t+1)).g ((d.step t).row X) (fun i => (d.src t i).rect w (x i)) := by
  rw [Passive.rect, genSub_g]
  refine ((d.level (t+1)).g_push _ _).symm.trans ?_
  congr 1
  funext i
  rw [congrFun (d.eval_row t X w) i]
  rfl

end OAI.NumberTheory.Langlands.AR.LadderSeries

/-!
# Validity at a passive ultralimit
-/

namespace OAI.NumberTheory.Langlands.AR.LadderSeries

variable {I Ω J : Type} {n : I → ℝ} [Serre.Available.{0}]
  (d : LadderSeries n Ω J) [d.U.CI] (t : ℕ)
  {X : (d.level t).rows.cat}

theorem sp_g (v x a b) :
    (d.ar t).sp v ((d.level t).g X x) a b =
      (d.level t).w v X a b (fun i => ((d.level t).R i).sp v (x i) a b) :=
  (d.level t).sp_g v x a b

theorem move_w (v z a b x) :
    ((d.clock t).clock v X).move z ((d.level t).w v X a b x) =
      (d.level t).w v X (a+z) (b+z)
        (fun i => (((d.Z i).clock t).clock v ((d.level t).eval i X)).move z (x i)) :=
  (d.nonpos_level t).move_w ..

theorem clocks : (d.step t).Clocks (d.clock t) (d.clock (t+1)) := by
  intro v Y z a b U
  obtain ⟨x, rfl⟩ := (d.level t).w_surj v Y a b U
  rw [move_w, winSub_w, winSub_w, move_w]
  congr 1
  funext i
  exact (d.nonpos i).tower.clocks t ..

theorem scales : (d.step t).Scales 1 where
  gen := (d.gen t).scales
  loc v := (d.loc t v).scales
  sp := by
    intro v Y U a b
    obtain ⟨x, rfl⟩ := (d.level t).g_surj Y U
    rw [sp_g, winSub_w, genSub_g, sp_g]
    congr 1
    funext i
    exact (d.src_scales t i).sp ..
  mul_d_le U := by
    rw [EReal.coe_one, one_mul]
    obtain ⟨x, rfl, hx⟩ := (d.level t).attains U
    rw [genSub_g]
    exact (d.level (t+1)).le_d hx _ (fun i =>
      mul_le_mul_of_nonneg_left ((d.src_scales t i).d_le (x i)) (EReal.coe_nonneg.mpr (d.pos i).le))

theorem rect_le {w r} (hp : d.L.Prices w r) (U : Sb ((d.ar t).gen X)) :
    (d.ar t).d X U * r ≤ (d.ar (t+1)).d _ ((d.step t).rect w U) := by
  obtain ⟨x, rfl, hx⟩ := (d.level t).attains U
  rw [rect_g]
  refine (d.level (t+1)).le_d (EReal.Tendsto.mul_const hx (by simp) (by simp)) _ (fun i => ?_)
  rw [Series.rawD, mul_assoc]
  exact mul_le_mul_of_nonneg_left ((d.src_valid t i).rect_le hp (x i))
    (EReal.coe_nonneg.mpr (d.pos i).le)

theorem valid : (d.step t).Valid d.L where
  toScales := d.scales t
  row_alg := (d.thread t).row.algebraic
    (a := fun i => (d.src t i).rowOp) (fun i => (d.src_valid t i).row_alg)
  gen_alg := (d.thread t).gen.algebraic
    (a := fun i => (d.src t i).genOp) (fun i => (d.src_valid t i).gen_alg)
  loc_alg v := ((d.thread t).loc v).algebraic
    (a := fun i => (d.src t i).locOp v) (fun i => (d.src_valid t i).loc_alg v)
  gen_prices := (d.gen t).prices
    (fun i => (d.src t i).genOp) (fun i => (d.src_valid t i).gen_prices)
  loc_prices v := (d.loc t v).prices
    (fun i => (d.src t i).locOp v) (fun i => (d.src_valid t i).loc_prices v)
  rect_le hp _ := d.rect_le t hp

end OAI.NumberTheory.Langlands.AR.LadderSeries

namespace OAI.NumberTheory.Langlands.AR

namespace LadderSeries

variable {I Ω J : Type} {n : I → ℝ} [Serre.Available.{0}]
  (d : LadderSeries n Ω J) [d.U.CI]

@[instance_reducible]
def cap : d.Cap where
  cap t := (d.nonpos_level t).cap
  clock t := d.clock t
  step t := d.step t

theorem good : d.cap.ladder.Good d.L where
  flat t := (d.nonpos_level t).flat
  tower := ⟨d.valid, d.clocks, fun t => d.swap t⟩

def trace (X : (d.level 0).rows.cat) :
    TraceLadder d.U d.k d.Z (fun i => (d.level 0).eval i X) d.cap.ladder X where
  base := (d.nonpos_level 0).trace X
  pass := (d.nonpos_level 1).trace ((d.step 0).row X)
  base_clock := (d.nonpos_level 0).trace_clocks _ X
  pass_clock := (d.nonpos_level 1).trace_clocks _ ((d.step 0).row X)
  genSub x := (d.genSub_g 0 X x).symm
  winSub v a b x := (d.winSub_w 0 X v a b x).symm
  op w := by
    have h := (d.nonpos_level 1).trace_arrow (((d.step 0).rowOp.eval w).app X)
    rw [d.eval_row] at h
    exact h

def output : d.Output where
  cap := d.cap
  good := d.good
  trace := d.trace
  base_gen _ _ := rfl
  base_win _ _ _ _ _ := rfl

end LadderSeries

public theorem ultraAPI : UltraAPI where
  exists_output d _ := ⟨d.output⟩

end OAI.NumberTheory.Langlands.AR
