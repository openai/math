module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Tape.K10.Far.Square
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.H.Neutral
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.H.SlopeBasic
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Profile.Mass

/-!
# Recovering rank by maximizing twice

For a fixed pair of tapes.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory MonoidalCategory Filter Topology

namespace BSD.P2.Tape.K10.Far
open _root_.OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.H SharedCat BSD.H.Bundles
open scoped NNReal

variable {A : Arith}


variable {X : A.C} [Neutral X] [Shifts A] [H.Good A]

private lemma upper_H {U : Cut X} {V : ℕ → Cut X} (lim : Tendsto V atTop (𝓝 U)) (w : ℝ)
    {ε} (he : 0 < ε) :
    ∀ᶠ n in atTop, Hcut (V n) w < Hcut U w + ε := by
  obtain ⟨b,h⟩ := ((force_cap 1 [] w U).1.eventually_lt_const
    (lt_add_of_pos_right _ (half_pos he))).exists
  rw [plain_cap] at h
  have d : Tendsto (fun n => (b:ℝ) * dist (V n) U) atTop (𝓝 0) := by
    simpa using (lim.dist (tendsto_const_nhds (x := U))).const_mul (b:ℝ)
  filter_upwards [d.eventually_lt_const (half_pos he)] with n hn
  obtain ⟨P,r,l,e⟩ := exists_Hcut (V n) w
  have k := (Game.score_le _ (Arena.allows_top r) w).trans_lt h
  simp [offer_score] at k
  have g := (mul_le_mul_of_nonneg_left
    ((dirDist_mono l le_rfl).trans (dirDist_le_dist _ U)) b.coe_nonneg).trans_lt hn
  unfold cutChi at e
  linarith

omit [Shifts A] [H.Good A] in
lemma Free.paired {Y : A.C} [Neutral Y] {B : ℝ → Cut X} {M : ℝ → Cut Y}
    (h : Free B) (k : Free M) : Free (fun n => B n ⊗ₖ M n) := by
  simp_rw [fun n => tensorCut_eq_inf (B n) (M n)]
  simpa using (h.box (.const (clear_bot Y))).inf ((Free.const (clear_bot X)).box k)

variable {T : Tape A} [T.Good] {a b : ℝ} {F : Level}

open Lens

omit [Shifts A] [H.Good A] [T.Good] in
private lemma full_limit {W : ℝ → Cut X} (h : Free W) :
    Tendsto (fun i => Hcut (W i.2) i.1.ξ / i.1.m - size (W i.2))
      (joining T a 1 F) (𝓝 0) := by
  have t : Tendsto (fun i => (i.1.ξ / i.1.m - 1) * size (W i.2)) (joining T a 1 F) (𝓝 0) := by
    have g := ((((ratio T a 1 F).comp fst).sub_const 1).abs.mul_const (mass X))
    simp only [TimeType.one_R,sub_self,abs_zero,zero_mul] at g
    refine squeeze_zero_norm ?_ g
    intro i
    rw [Real.norm_eq_abs,abs_mul,abs_of_nonneg (size_nonneg _)]
    exact mul_le_mul_of_nonneg_left (size_cut_le _) (abs_nonneg _)
  have l := (negligible h.cheap).add t
  rw [add_zero] at l
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le l t ?_ ?_
  · intro i
    have := div_le_div_of_nonneg_right ((h.rat i.2).le_Hcut le_rfl i.1.ξ) i.1.pos.le
    unfold cutChi at this
    linear_combination this
  · intro i
    have k : Hcut (W i.2) i.1.ξ ≤ i.1.ξ * size (W i.2) :=
      Hcut_le fun P _ le => (add_le_of_nonpos_left (cutDeg_nonpos P)).trans
        (mul_le_mul_of_nonneg_left (size_mono le) i.1.ξpos.le)
    linear_combination (div_le_div_of_nonneg_right k i.1.pos.le)

variable {m p q : Profile} {M : ℝ → Cut (T.obj b)}

private lemma both_sides (h : m.Lsc) (l : m.AtLevel F)
    (fr : Free (block T a m)) (ha : m.mu < a) (hm : Free M)
    (hp : p.Lsc) (lp : p.AtLevel F) (hq : q.Lsc) (inside : q.StrictlyInside p)
    {ε} (he : 0 < ε) :
    ∀ᶠ n in atTop,
      size ((block T a m n ⊗ₖ M n) ⊓ wall T a b p) ≤
        Hcut (M n ⊓ T.kernel b q) (a-m.mu) + ε ∧
      Hcut (M n ⊓ T.kernel b p) (a-m.mu) ≤
        size ((block T a m n ⊗ₖ M n) ⊓ wall T a b q) + ε := by
  obtain ⟨δ,hd,η,w⟩ := inside.wiggle hq.toBasic lp
  have f r := full_limit (T := T) (a := a) (F := F)
    ((fr.paired hm).inf (Free.const (wall_clear T a b r)))
  have s r := single_limit h l fr ha hm (T.kernel b r)
  have lo := ((s q).sub (f p)).eventually_lt_const (by simpa using he : 0-0 < ε)
  have hi := ((f q).sub (s p)).eventually_lt_const (by simpa using he : 0-0 < ε)
  have : (focus T a 1 F).NeBot := focus_ne _ _ _ ((Profile.mu_nonneg h.nonneg).trans_lt ha)
  obtain ⟨t,k,i⟩ := ((eventually_curry_iff.mp (lo.and hi)).and (Lens.near hd)).exists
  filter_upwards [k] with n hn
  let U := block T a m n ⊗ₖ M n
  constructor
  · have l : wall T a b p ≤ box t.k (T.kernel b q) :=
      wall_le T _ _ t.lsc.toBasic hq.toBasic (w.test i)
    linarith only [hn.1,div_le_div_of_nonneg_right (Hcut_mono (inf_le_inf_left U l) t.ξ) t.pos.le]
  · have l : Hcut (U ⊓ box t.k (T.kernel b p)) t.ξ ≤ Hcut (U ⊓ wall T a b q) t.ξ :=
      Hcut_le fun Y r le =>
        (compare T a b w hp.nonneg t.lsc i r (le.trans inf_le_right)).trans
          ((r.inf (wall_clear ..).rational).le_Hcut (inf_le_inf_right _ (le.trans inf_le_left)) _)
    linarith only [hn.2,div_le_div_of_nonneg_right l t.pos.le]

lemma capacity (h : m.Lsc) (fr : Free (block T a m)) (hm : Free M) (hp : p.Lsc) :
    Tendsto (fun n =>
      size ((block T a m n ⊗ₖ M n) ⊓ wall T a b p) -
        Hcut (M n ⊓ T.kernel b p) (a-m.mu)) atTop (𝓝 0) := by
  rcases le_or_gt a m.mu with ha|ha
  · refine tendsto_const_nhds.congr fun n => ?_
    rw [block,(T.kernel_eq_bot_iff a ((Profile.right_nonneg ..).mpr h.nonneg)).mpr
      (by simpa using ha), ← plain_cap, value_zero _ _ _ (sub_nonpos.mpr ha)]
    simp
  obtain ⟨F,l,lp⟩ := m.common_level p
  obtain ⟨q,o,k,t⟩ := hp.exhaust lp
  have le n := (k n).2.2.le hp.nonneg
  have wallt := wall_limit T a b o le (fun n => (k n).1) t
  have kt := T.tendsto_kernel b hp.nonneg (.of_forall fun n => (k n).1.nonneg)
    (exhaust_mass (fun n => (k n).1.nonneg) le (.of_forall t))
  refine Metric.tendsto_nhds.mpr fun ε he => ?_
  obtain ⟨i,d,z⟩ := ((Metric.tendsto_nhds.mp wallt _ (half_pos he)).and
    (upper_H kt (a-m.mu) (half_pos he))).exists
  filter_upwards [both_sides h l fr ha hm hp lp (k i).1 (k i).2.2 (half_pos he)]
    with n hn
  rw [Real.dist_eq, sub_zero,abs_lt]
  constructor
  · have r := dist_inf_left_le (wall T a b (q i)) (wall T a b p) (block T a m n ⊗ₖ M n)
    linarith only [hn.2,(size_sub_le_dist ..).trans_lt (r.trans_lt d)]
  · let V := T.kernel b p
    let W := T.kernel b (q i)
    have vw : V ≤ W := T.kernel_antitone b (k i).1.nonneg (le i)
    have s := Hcut_super (M n ⊓ W) V (a-m.mu)
    rw [inf_assoc,inf_eq_right.mpr vw] at s
    linarith only [s,z,hn.1,Hcut_mono
      (sup_le (inf_le_right (a := M n)) vw) (a-m.mu)]

end BSD.P2.Tape.K10.Far

end OAI.NumberTheory.BirchSwinnertonDyer
