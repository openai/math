module
public import OAI.NumberTheory.EllipticRank.Engine.Motion
public import OAI.NumberTheory.RankCircuits.HX.Roll

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.EllipticRank.Engine
open OAI.NumberTheory.RankCircuits NSA Growth
set_option synthInstance.maxSize 4096

open HX Motor Market
variable {s : AlphabetH} {G : Scale} {b : Budget G s} {K : Sig G}
  {H : Motor b K} {o : Obs G} {A B C : K.Wire}

namespace Motor

/-- Lift times (clamping negatives to zero) via fixed subfield. -/
def clock (t : G.R) : Tick G :=
  ⟨(max t 0).val,show 0 ≤ max t 0 from le_max_right _ _,Scale.R.mod _⟩

variable {t u : G.R}

theorem clock_nonpos (h : t ≤ 0) : clock t = 0 := by
  apply Subtype.ext
  change (max t 0).val = _
  rw [max_eq_right h]; rfl

theorem clock_add (h : 0 ≤ t) (k : 0 ≤ u) :
    clock (t+u) = clock t + clock u := by
  apply Subtype.ext
  change (max (t+u) 0).val = (max t 0).val + (max u 0).val
  rw [max_eq_left (add_nonneg h k),max_eq_left h,max_eq_left k]; rfl

theorem clock_lift {I : NSA.Obj} [Testable I] {t : I → G.R} (h : Legal t) :
    ∃ d : I → Tick G, Legal d ∧ ∀ i,
      G.res (clock (t i)).val = G.res (d i).val := by
  obtain ⟨d,m,rfl⟩ := h.liftRes
  refine ⟨fun i => ⟨max (d i) 0,le_max_right _ _,by rtrop [m i]⟩,by legal,fun i => ?_⟩
  change G.res (max (G.res (d i)) 0).val = G.res (max (d i) 0)
  rw [Scale.res_val,Scale.res_max (m i) (by rtrop),Scale.res_zero]

/-- Roll structure for the model. Use alternative, legal lifts of times
to prove plot properties for push and pull; legality on points for fixed time only. -/
instance rolls (H : Motor b K) : H.model.Rolls where
  run x t := (clock t).run x
  push U t := (clock t).push U
  pull U t V := (clock t).pull U V

  run_nonpos _ _ h := by rw [clock_nonpos h,Tick.zero_run]
  run_run _ _ _ h k := by rw [clock_add h k,Tick.run_run]
  run_add _ _ _ := Tick.run_add ..
  act_run _ _ _ := Tick.act_run ..
  run_mem _ _ _ h := Tick.run_mem _ _ h
  mem_push _ _ _ := Tick.mem_push ..
  mem_pull _ _ _ _ := Tick.mem_pull ..
  dim_pull _ _ _ := Tick.dim_pull ..

  legal_run _ _ := by legal
  legal_push := by
    legal_intro I A hA U hU t ht
    obtain ⟨d,_,e⟩ := clock_lift ht.asLegal
    simp only [fun i => Tick.push_congr _ _ (U i) (e i)]
    legal
  legal_pull := by
    legal_intro I A hA U hU t ht V hV
    obtain ⟨d,_,e⟩ := clock_lift ht.asLegal
    simp only [fun i => Tick.pull_congr _ _ (U i) (V i) (e i)]
    legal

variable {d : ℝˢ}

theorem clock_res (h : 0 ≤ d) (m : G.Mod d) :
    G.res (clock (G.res d)).val = G.res d := by
  change G.res (max (G.res d) 0).val = G.res d
  rw [Scale.res_val, max_eq_left (by rtrop)]

theorem roll_eq_push (v : Tick G) (U : H.model.Zone A) :
    U.roll (G.res v.val) = v.push U :=
  Tick.push_congr _ _ _ (clock_res v.nonneg v.mod)

theorem pre_eq_pull (v : Tick G) (U V : H.model.Zone A) :
    U.rollPre (G.res v.val) V = v.pull U V :=
  Tick.pull_congr _ _ _ _ (clock_res v.nonneg v.mod)

theorem roll_mem_iff (v : Tick G) (U : H.model.Zone A) (p : H.model.Pin o A) :
    p.roll (G.res v.val) ∈ₕ U ↔ v.run p ∈ₕ U :=
  Tick.run_mem_congr _ _ _ (clock_res v.nonneg v.mod) _

variable (H)

theorem plus_le (E : H.Ticket A) {g} (hg : b.Ok g) :
    H.zone (E.plus hg) ≤ H.zone E :=
  fun {_} => pts_plus hg

theorem locked_zone {E : H.Ticket A} {g} (hg : b.Ok g)
    (k : H.Knows o (E.full (H.eye A)) g) {u} (pu : H.Plays o u) (sol : H.Silent o (u ▷ E.g)) :
    H.pin o (u ⋆ₑ E.x) ∈ₕ H.zone (E.plus hg) ↔ H.Silent o (u ▷ g) :=
  locked k pu sol hg

/-- Test a locked guard on a rolled point by testing it earlier. -/
theorem roll_locked (v : Tick G) (E : H.Ticket A) {g} (hg : b.Ok g)
    (k : H.Knows o (E.full (H.eye A)) g) {p : H.model.Pin o A} (hp : p ∈ₕ H.zone E) :
    p.roll (G.res v.val) ∈ₕ H.zone (E.plus hg) ↔
      p ∈ₕ H.zone (E.plus (hg.shift v.neg_mod)) := by
  obtain ⟨i,w,h,rfl⟩ := H.mem_zone.mp hp
  obtain ⟨u,t,e⟩ := v.transport (E := E) w h
  have early : H.Knows o g (g.shift (-v.val)) := by
    simpa using Knows.unshift (M := H.toMarket) (o := o)
      (hg.shift v.neg_mod) v.mod v.nonneg
  rw [roll_mem_iff,e,H.locked_zone hg k u t,H.locked_zone _ (k.trans early) w.plays h]
  simpa [Guard.tick,Guard.move,Guard.load_shift,hop,← Op.mul_load] using
    silent_tick (M := H.toMarket) (o := o) (g := plug i ▷ g.shift (-v.val)) v.mod
