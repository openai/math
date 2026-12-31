module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.First.Machine.Tone
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Survey.Climate
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.DistantGap
import OAI.NumberTheory.Langlands.ResonanceBridge
import OAI.NumberTheory.Langlands.CopiesBill
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Bench.Answer
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Bench.Marker
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Survey.Tickets
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Bench.Cost
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Pave.Score
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Survey.Measure
import OAI.NumberTheory.Langlands.PrimeBasic
import OAI.NumberTheory.Langlands.Search.Clear
import OAI.NumberTheory.Langlands.Search.Engine
import OAI.NumberTheory.Langlands.Score.ScoreBounds
import OAI.NumberTheory.Langlands.RankHomScore
import OAI.NumberTheory.Langlands.Score.ScoreAffine
import OAI.NumberTheory.Langlands.FinPlace.PrimeWeight

/-! # Period movement -/

set_option autoImplicit false
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Survey
open First Bench Search _root_.Filter Real Pave

variable {o : OrdFrame} {T : PlaceTower} {M : Machine o T} {F : GField}
    {m : o.Axes} {W : o.Width} {g : ℕ} (P : Survey M F m W g)

local notation "w" => W.w * (F.d : ℝ)
local notation "D" => fuel g

variable {S : (fuel g).Ω → Type} [∀ i, CompleteLattice (S i)] [∀ i, Ranked (S i)]
    (H : ∀ i : (fuel g).Ω, Score (P i.2).L → Score (S i))
    (h : ∀ i, S i → EReal)

private lemma escalate [Win.RoomAPI] (n k : ℕ) (v : FinPlace (T.K k))
    {x y : Score (M.Slab F m W)} (hx : x.InRange 0 1) (hy : y.InRange 0 1)
    {a} (ha : 0 < a)
    (e : ∀ Q : (M.ar k).Room (M.shift k) v (tape F m W),
      Q.prism.send (x.scale a) = Q.prism.send (y.scale a)) :
    M.Match k v a 0 ((P n).up.mapScore x) ((P n).up.mapScore y) := by
  let Q := (M.ar k).rooms (M.shift k) v (tape F m W)
  have x' : (x.scale a).InRange 0 a := by simpa using hx.scale ha.le
  have y' : (y.scale a).InRange 0 a := by simpa using hy.scale ha.le
  specialize e Q
  rw [Q.prism_send ha.le x',Q.prism_send ha.le y'] at e
  replace e := congrArg (Q.cut 0 a) e
  rw [Q.cut_lift,Q.cut_lift] at e
  refine Machine.Match.exact (fun q => ?_)
  rw [← RankHom.mapScore_scale,← RankHom.mapScore_scale,
    q.prism_send ha.le (x'.mapScore _),q.prism_send ha.le (y'.mapScore _)]
  let s := (P n).album.copy m W
  rw [show (P n).up = (s.map (M.ar k).gen).up from rfl,Series.post_up,Series.post_up,e]

variable {P} (p : Nat.Primes)
variable (field : ∃ k, F = T.K k) (hr : (M.reed F m W).Valid (m.r F) W.w)
    (hm : 0 < m.ρ) (per : M.Period)

local notation "x" => M.tone F m W p
local notation "y" => fun X => Reed.ramp (M.reed F m W) (period F W.w p X)

include hr
include field hm per in
private lemma trade [Win.RoomAPI] (n : ℕ) (X : ℝ) {c} (hc : c ≤ W.w * exp X) :
    M.Trades ((P n).up.mapScore (x)) ((P n).up.mapScore ((y) X)) c := by
  obtain ⟨k,rfl⟩ := field
  let a := W.w * exp X
  have ha : 0 < a := mul_pos hr.w_pos (exp_pos _)
  refine ⟨k,FinPlace.placesOver (T.K k) p,fun _ => a,fun _ => ha,?_,fun v => ?_⟩
  · refine hc.trans_eq ?_
    rw [← Finset.sum_mul,Finset.sum_coe_sort _ (fun v : FinPlace (T.K k) => v.toPlace.weight), FinPlace.sum_weight_placesOver, one_mul]
  refine P.escalate n k v.1 (Machine.tone_range hr p) hr.ramp_range ha (fun Q => ?_)
  have hp := per k m W v.1 Q X a hm hr.w_pos ha le_rfl
  rw [(FinPlace.mem_placesOver _ _).mp v.2] at hp
  refine .trans (congrArg Q.prism.send ?_) hp.symm
  refine Score.ext (funext fun t => ?_)
  rw [Machine.tone,Score.ge_scale _ ha,Score.ge_scale _ (inv_pos.mpr hr.w_pos),
    Score.ge_scale _ (div_pos ha hr.w_pos), div_div,← div_eq_mul_inv]

private lemma dominate {n : ℕ} (ok : (P n).Valid) {q : Cfg g n} (t : Tiny q (w))
    (hl : 1 / Z n ≤ logPrime p) (hu : 1 / Z n ≤ W.w / logPrime p)
    {V} (hv : ∀ j, 0 < V j) (X s) :
    ((P n).b 1).onward q V X s ≤ (P n).up.mapScore ((y) (X-q.δ)) := by
  have hd := t.inner X
  have b := ok.bench 1
  refine (b.simplex_mono hd.weak hd.weak le_rfl _ le_rfl (slope_ok hv)).trans ?_
  rw [b.single hr _ _ (ok.rect _) hd]
  refine (P n).up.mapScore_mono (hr.ramp_mono (Block.profile_step _) (show (period F W.w p _).Step from Profile.step_bar _ _ .univ _)
    (fun z => ?_))
  simp only [Block.profile,Bench.inner,period,Profile.colored,Profile.slab,Profile.coe_bar,Set.indicator]
  split
  next hz =>
    rw [ite_eq_left ⟨Set.Ioc_subset_Ioc le_rfl
      (add_le_add le_rfl (t.delta.trans hl)) hz.1, Set.mem_univ _⟩]
    exact max_le_max hu le_rfl
  split
  · exact le_max_right ..
  · exact le_rfl

variable {H h} {V : Ax g → ℝ}

private lemma priced (n) :
    M.Priced ((P n).up.mapScore (x)) 0 := by
  intro t
  rw [Engine.h, RankHom.ge_mapScore,P.up_d,Machine.tone_d hr p]
  simp

include field hm per

public lemma Climate.vertical [Win.RoomAPI] [PNT.Chebotarev] [Theory]
    (ok : P.Climate H h) (hv : ∀ j, 0 < V j) (one : V 0 = 1) :
    Witness (L := fun n => (P n).L) D H h P.rack (fun n => (P n).up.mapScore (x)) V := by
  refine ⟨hv, fun r hr' => ?_⟩
  have low (b : ℝ) (hb : 0 < b) :=
    (indices g).eventually (((tendsto_const_nhds («x» := 1)).div_atTop Z_large).eventually (ge_mem_nhds hb))
  filter_upwards [ok.pilots hv hr', (D).cruiseClear hr.w_pos one_pos one_pos hr',
    low _ (logPrime_pos p), low _ (div_pos hr.w_pos (logPrime_pos p)), low _ hr']
      with i t c hl hu he
  let q := (D).cfg i
  let s := ((P i.2).b 1).opp
  have hx := (Machine.tone_range hr p).mapScore (P i.2).up
  refine t.cruise.route c hx
    (moves_eventually (p := q) t.motor hx ⟨0,priced (P := P) p hr i.2⟩).exists
    (Eventually.frequently (.of_forall (fun X => ?_)))
  have cost : W.w * exp X * (V 0 - r) ≤ W.w * exp (X-q.δ) := by
    rw [one,sub_eq_add_neg X,exp_add,← mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ (mul_pos hr.w_pos (exp_pos _)).le
    have hz : 2 * q.δ ≤ r := t.delta.trans he
    linarith [Real.add_one_le_exp (-q.δ)]
  have hy : ((P i.2).up.mapScore ((y) (X-q.δ))).InRange 0 1 := hr.ramp_range.mapScore _
  exact t.motor.trade (pow_pos (exp_pos _) _) hx hy (trade (P := P) p field hr hm per i.2 _ cost)
    ⟨rfl,hy,_, dominate (P := P) (n := i.2) p hr t.plot t.toTiny hl hu hv X s,t.onward X s⟩


open _root_.MeasureTheory

public lemma Climate.tones [Win.RoomAPI] [PNT.Chebotarev] [Theory]
    (ok : P.Climate H h) :
    Ticket P H h (x) := by
  have r := Machine.tone_range hr p
  refine ⟨⟨r.bounded,r.1, Eventually.of_forall (fun n => ?_),?_⟩,Machine.tone_clear hr p⟩
  · refine split_of_complements (fun t => ?_)
    rw [RankHom.ge_mapScore]
    obtain ⟨z,hz⟩ := Machine.tone_complement hr p t
    exact ⟨_, hz.map (P n).up.toBoundedLatticeHom⟩
  · intro a ha b hb
    rw [Machine.tone_call hr p ha] at hb
    have hb' : b < 1 / 2 * tail 1 (0 : Fin g → ℝ) a := by
      refine hb.trans_eq ?_
      have e : tail 1 (0 : Fin g → ℝ) a = max (1-a) 0 ^ 2 := by
        simp [tail,measureReal_def,Real.volume_Icc_pi]
      rw [e]
      have := ok.mass
      field_simp
    obtain ⟨V,hv,eq,_,ans⟩ := fill ha le_rfl one_pos le_rfl hb'
    exact ⟨_,ans,.single (ok.vertical p field hr hm per hv eq)⟩

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Survey
