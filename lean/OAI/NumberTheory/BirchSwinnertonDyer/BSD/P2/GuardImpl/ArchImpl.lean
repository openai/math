module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.GuardImpl.FinImpl
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.GuardImpl.Ray
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Profile.Mass
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Rx.Basic

/-! Archimedean estimates and global finiteness. -/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open MeasureTheory Set Real
open scoped ENNReal

namespace BSD.P2.GuardImpl

open Guard Rx

variable {F : Level} {p q : Profile} {A : Pole}
variable {a b L S U Y δ C : ℝ} {w : IPlace F}
variable {g : F.G} {P Q : Rx} {c z T : ℝ}

lemma eval_le (h : RayBound g P z Y)
    (h' : RayBound (g * w.conjOver ℚ) P (-z) U)
    (hS : 0 ≤ S)
    (hs : P.x.down F (g • Place.infinite w) ≤ S * |z|)
    (le : S + (Y + U) / 2 ≤ C) :
    archEval w g P z ≤ ENNReal.ofReal C := by
  apply le_trans _ (ENNReal.ofReal_le_ofReal le)
  have hsum := add_nonneg h.1 h'.1
  rw [archEval, ENNReal.ofReal_add hS (by positivity),
    ENNReal.ofReal_div_of_pos (by norm_num : (0:ℝ)<2), ENNReal.ofReal_ofNat,
    ENNReal.ofReal_add h.1 h'.1]
  refine add_le_add (ENNReal.div_le_of_le_mul ?_)
    (ENNReal.div_le_div_right (add_le_add h.2 h'.2) 2)
  rw [← ENNReal.ofReal_mul hS]
  exact ENNReal.ofReal_le_ofReal hs

lemma eval_seam
    (h : RayBound g (ofSeam p + ofSeam q) z Y)
    (h' : RayBound (g * w.conjOver ℚ) (ofSeam p + ofSeam q) (-z) U)
    (le : (Y + U) / 2 ≤ C) :
    archEval w g (ofSeam p + ofSeam q) z ≤ ENNReal.ofReal C :=
  eval_le h h' le_rfl (by simp) (by rwa [zero_add])

lemma cost_arch_zero :
    (∀ x y, 0 < p.down F x → 0 < q.down F y → x.g • w ≠ y.g • w) →
    cost F (.infinite w) (ofSeam p) (ofSeam q) = 0 := by
  intro h
  exact nonpos_iff_eq_zero.mp (cost_arch_seams_le w fun x y hy hp hq =>
    (h x y hp hq ((mem_chart w x.g).mp hy).symm).elim)

lemma arch_color (w : IPlace F)
    (hab : a ≤ b) (hY : 0 ≤ Y)
    (hs : ∀ x, 0 < (p+q) x → x.t ∈ Icc a b)
    (hy : ∀ x : TimeAxis, x.R * (p+q) x ≤ Y)
    {x y : F.Time} (hne : x.g ≠ y.g) :
    archTest w x.g (ofSeam p + ofSeam q) (some x) (some y) ≤ ENNReal.ofReal (Y * (b-a)) := by
  apply archTest_le _ _ (z := 0)
  · rw [coord, coord, _root_.ite_eq_left rfl, _root_.ite_eq_right (Ne.symm hne)]
    exact mem_uIoo_of_gt (neg_neg_of_pos (exp_pos _)) (exp_pos _)
  exact eval_seam (rayBound_neg hab hY hs hy le_rfl)
    (rayBound_neg hab hY hs hy (by simp)) (by linarith)

lemma cost_arch_color :
    a ≤ b → 0 ≤ p → 0 ≤ q → 0 ≤ Y →
    (∀ x, 0 < (p+q) x → x.t ∈ Icc a b) →
    (∀ x : TimeAxis, x.R * (p+q) x ≤ Y) →
    (∀ x y, 0 < p.down F x → 0 < q.down F y → x.g ≠ y.g) →
    cost F (.infinite w) (ofSeam p) (ofSeam q) ≤ ENNReal.ofReal (Y * (b-a)) := by
  intro hab _ _ hY hs hy hn
  exact cost_arch_seams_le w fun x y _ hp hq =>
    arch_color w hab hY hs hy (hn x y hp hq)

lemma cost_arch_early : ∀ {d : ℝ},
    0 ≤ p → 0 ≤ q → 0 ≤ S → b+2 ≤ d → 0 ≤ C →
    (∀ x, p x ≤ C) → (∀ x, q x ≤ C) →
    (∀ x, 0 < p x → x.t ∈ Icc (b-S) b) →
    (∀ x, 0 < q x → x.t ∈ Icc d (d+S)) →
    cost F (.infinite w) (ofSeam p) (ofSeam q) ≤
      ENNReal.ofReal (exp b * C * (8*S)) := by
  intro d hp hq hS hd hC hcp hcq hsp hsq
  apply cost_arch_seams_le
  intro x y _ hx hy
  apply archTest_le _ _ (z := exp (-b)/2)
  · have hx' : x.t ≤ b := (hsp (F.liftTime x) hx).2
    have hy' : d ≤ y.t := (hsq (F.liftTime y) hy).1
    apply mem_uIoo_of_gt
    · apply lt_of_le_of_lt (le_abs_self _)
      rw [abs_coord_some]
      linarith [exp_late (hd.trans hy'), exp_pos (-b)]
    · rw [coord, _root_.ite_eq_left rfl]
      linarith [exp_le_exp.mpr (neg_le_neg hx'), exp_pos (-b)]
  exact eval_seam
    (rayBound_early hp hq hS hd hC hcp hcq hsp hsq (abs_of_pos (by positivity)))
    (rayBound_early hp hq hS hd hC hcp hcq hsp hsq (by rw [abs_neg, abs_of_pos (by positivity)]))
    (by linarith)

/-! ### Gaps -/

lemma ivt {f : ℝ → ℝ} (hf : Continuous f) (ha : f a < Y) (hb : Y < f b) :
    ∃ c ∈ uIcc a b, exp (-c) ∈ uIoo (exp (-a)) (exp (-b)) ∧ f c = Y := by
  rcases le_total a b with h|h
  · obtain ⟨c,hc,e⟩ := intermediate_value_Ioo h hf.continuousOn ⟨ha,hb⟩
    rw [uIcc_of_le h]
    exact ⟨c, Ioo_subset_Icc_self hc,
      mem_uIoo_of_gt (by simpa using hc.2) (by simpa using hc.1), e⟩
  · obtain ⟨c,hc,e⟩ := intermediate_value_Ioo' h hf.continuousOn ⟨ha,hb⟩
    rw [uIcc_of_ge h]
    exact ⟨c, Ioo_subset_Icc_self hc,
      mem_uIoo_of_lt (by simpa using hc.2) (by simpa using hc.1), e⟩

lemma gap_center (hδ : 0 < δ)
    (hd : ∀ x y, 0 < p x → 0 < q y → x.g = y.g → δ ≤ |x.t - y.t|)
    (ha : 0 < p.down F ⟨a,g⟩) (hb : 0 < q.down F ⟨b,g⟩) :
    ∃ c ∈ uIcc a b, exp (-c) ∈ uIoo (exp (-a)) (exp (-b)) ∧
      ∀ t, 0 < (p+q).down F ⟨t,g⟩ → δ/2 ≤ |t-c| := by
  let s := {t | 0 < p.down F ⟨t,g⟩}
  have hs : a ∈ s := ha
  have hq {t} (ht : 0 < q.down F ⟨t,g⟩) : δ ≤ Metric.infDist t s := by
    rw [Metric.le_infDist ⟨a,hs⟩]
    intro u hu
    rw [dist_comm, Real.dist_eq]
    exact hd (F.liftTime ⟨u,g⟩) (F.liftTime ⟨t,g⟩) hu ht rfl
  obtain ⟨c,hc,he,h⟩ := ivt (Metric.continuous_infDist_pt s)
    (a := a) (b := b) (Y := δ/2)
    (by rw [Metric.infDist_zero_of_mem hs]; positivity)
    (lt_of_lt_of_le (by linarith) (hq hb))
  refine ⟨c,hc,he,fun t ht => ?_⟩
  rw [Profile.down_add] at ht
  rw [← Real.dist_eq]
  by_cases hp : 0 < p.down F ⟨t,g⟩
  · rw [← h, dist_comm]
    exact Metric.infDist_le_dist_of_mem hp
  have : δ ≤ Metric.infDist c s + dist t c :=
    (hq (by linarith)).trans Metric.infDist_le_infDist_add_dist
  linarith

lemma cost_arch_gap :
    a ≤ b → 0 < δ → 0 ≤ p → 0 ≤ q → 0 ≤ Y →
    (∀ x, 0 < (p+q) x → x.t ∈ Icc a b) →
    (∀ x : TimeAxis, x.R * (p+q) x ≤ Y) →
    (∀ x y, 0 < p x → 0 < q y → x.g = y.g → δ ≤ |x.t - y.t|) →
    cost F (.infinite w) (ofSeam p) (ofSeam q) ≤
      ENNReal.ofReal (Y * (b-a + log (1 + 2*(b-a)/δ))) := by
  intro hab hδ hp hq hY hs hy hd
  apply cost_arch_seams_le
  intro x y _ hx hqy
  by_cases he : y.g = x.g
  · obtain ⟨c,hc,hz,hg⟩ := gap_center hδ hd (a := x.t) (b := y.t) (g := x.g) hx (by rwa [← he])
    have hc' : c ∈ Icc a b :=
      uIcc_subset_Icc
        (show x.t ∈ Icc a b from hs (F.liftTime x) (add_pos_of_pos_of_nonneg hx (hq _)))
        (show y.t ∈ Icc a b from hs (F.liftTime y) (add_pos_of_nonneg_of_pos (hp _) hqy))
        hc
    apply archTest_le _ _ (z := exp (-c))
    · rwa [coord, coord, _root_.ite_eq_left rfl, _root_.ite_eq_left he]
    exact eval_seam (rayBound_gap hab hY hs hy hδ hc' hg)
      (rayBound_neg hab hY hs hy (neg_nonpos.mpr (exp_pos _).le))
      (le_of_eq (by ring))
  · have hL : 0 ≤ log (1 + 2*(b-a)/δ) := by
      have := sub_nonneg.mpr hab
      exact log_nonneg (le_add_of_nonneg_right (by positivity))
    exact (arch_color w hab hY hs hy (Ne.symm he)).trans
      (ENNReal.ofReal_le_ofReal
        (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right hL) hY))

lemma finiteCosts_gap :
    0 < δ → 0 ≤ p → 0 ≤ q → p.Compact → q.Compact →
    (∀ x y, 0 < p x → 0 < q y → x.g = y.g → δ ≤ |x.t - y.t|) →
    FiniteCosts F (ofSeam p) (ofSeam q) := by
  intro hδ hp hq hcp hcq hd
  have hinf : p ⊓ q = 0 := by
    apply Profile.ext
    intro x
    rw [Profile.inf_apply]
    apply le_antisymm _ (le_min (hp x) (hq x))
    by_contra! h
    have := hd x x (lt_min_iff.mp h).1 (lt_min_iff.mp h).2 rfl
    rw [sub_self, abs_zero] at this
    exact hδ.not_ge this
  have hc := hcp.add hcq
  refine finiteCosts_of_compact (by rw [← ofSeam_inf, hinf]; rfl) hc ?_
  intro v
  obtain ⟨S,hS,hs⟩ := extent hc
  obtain ⟨Y,hY,hy⟩ := y_bound (p+q)
  exact (cost_arch_gap (neg_le_self hS) hδ hp hq hY hs hy hd).trans_lt ENNReal.ofReal_lt_top

/-! ### Lipschitz separators -/

def Lip (p : Profile) (C : ℝ) : Prop :=
  ∀ g s t, |p ⟨s,g⟩ - p ⟨t,g⟩| ≤ C * |s-t|

lemma Lip.down (h : Lip p C) (g : F.G) (s t : ℝ) :
    |p.down F ⟨s,g⟩ - p.down F ⟨t,g⟩| ≤ C * |s-t| :=
  h (F.liftTime ⟨s,g⟩).g s t

lemma Lip.cont (h : Lip p C) (hC : 0 ≤ C) (g : F.G) :
    Continuous (fun t => p.down F ⟨t,g⟩) :=
  (LipschitzWith.of_dist_le_mul (K := ⟨C,hC⟩) (fun s t => by
    rw [Real.dist_eq, Real.dist_eq]; exact h.down g s t)).continuous

structure Pair (p q : Profile) (C L : ℝ) : Prop where
  disjoint : p ⊓ q = 0
  nonneg : 0 ≤ C
  support : ∀ x, 0 < (p+q) x → x.R ≤ L
  left : Lip p C
  right : Lip q C

namespace Pair

lemma symm (h : Pair p q C L) : Pair q p C L :=
  ⟨(inf_comm ..).trans h.disjoint, h.nonneg, by rw [add_comm]; exact h.support, h.right, h.left⟩

lemma support' (h : Pair p q C L) (x) (hx : 0 < (p+q) x) : x.t ≤ log L :=
  (log_exp x.t ▸ log_le_log x.R_pos (h.support x hx))

lemma min_zero (h : Pair p q C L) (x : F.Time) : min (p.down F x) (q.down F x) = 0 := by
  rw [← Profile.down_inf, h.disjoint, Profile.down_zero]

lemma max_eq (h : Pair p q C L) (x : F.Time) :
    (p+q).down F x = max (p.down F x) (q.down F x) := by
  rw [Profile.down_add, ← min_add_max, h.min_zero, zero_add]

lemma endpoint (h : Pair p q C L) (g : F.G) :
    (p+q).down F ⟨log L,g⟩ ≤ 0 := by
  have hc : IsClosed {t | (p+q).down F ⟨t,g⟩ ≤ 0} := isClosed_le
    ((h.left.cont h.nonneg g).add (h.right.cont h.nonneg g)) continuous_const
  have hb : log L ∈ closure (Ioi (log L)) := by rw [closure_Ioi, mem_Ici]
  refine closure_minimal ?_ hc hb
  intro t ht
  exact le_of_not_gt fun hh => not_le.mpr (mem_Ioi.mp ht) (h.support' (F.liftTime ⟨t,g⟩) hh)

lemma active (h : Pair p q C L) {x : F.Time} (hx : 0 < p.down F x) :
    0 < L ∧ x.t < log L := by
  have hh : 0 < (p+q).down F x := by rw [h.max_eq]; exact hx.trans_le (le_max_left ..)
  refine ⟨(F.liftTime x).R_pos.trans_le (h.support _ hh),
    lt_of_le_of_ne (h.support' (F.liftTime x) hh) ?_⟩
  intro e
  have := h.endpoint x.g
  rw [← e] at this
  exact hh.not_ge this

lemma slope (h : Pair p q C L) (hc : (p+q).down F ⟨c,g⟩ ≤ 0)
    (t) : (p+q).down F ⟨t,g⟩ ≤ C * |t-c| := by
  rw [h.max_eq, max_le_iff] at hc ⊢
  constructor
  · linarith [(abs_le.mp (h.left.down g t c)).2, hc.1]
  · linarith [(abs_le.mp (h.right.down g t c)).2, hc.2]

lemma crossing (h : Pair p q C L)
    (ha : 0 < p.down F ⟨a,g⟩) (hb : 0 < q.down F ⟨b,g⟩) :
    ∃ c ≤ log L, exp (-c) ∈ uIoo (exp (-a)) (exp (-b)) ∧ (p+q).down F ⟨c,g⟩ ≤ 0 := by
  have hf : Continuous (fun t => q.down F ⟨t,g⟩ - p.down F ⟨t,g⟩) :=
    (h.right.cont h.nonneg g).sub (h.left.cont h.nonneg g)
  obtain ⟨c,hc,hz,e⟩ := ivt (a := a) (b := b) (Y := 0)
    hf
    (by have := h.min_zero (F := F) ⟨a,g⟩; grind)
    (by have := h.min_zero (F := F) ⟨b,g⟩; grind)
  exact ⟨c, hc.2.trans (max_le (h.active ha).2.le (h.symm.active hb).2.le), hz,
    by rw [h.max_eq]; have := h.min_zero (F := F) ⟨c,g⟩; grind⟩

lemma eval (h : Pair P.seam Q.seam C L)
    (hL : 0 < L) (hS : 0 ≤ S)
    (hs : (P+Q).x.down F (g • Place.infinite w) ≤ S)
    (hc : c ≤ log L) (hz : (P.seam+Q.seam).down F ⟨c,g⟩ ≤ 0) :
    archEval w g (P+Q) (exp (-c)) ≤ ENNReal.ofReal (L * (S + 2*C)) := by
  refine eval_le
    (rayBound_lip h.nonneg hc h.support' (h.slope hz) (fun _ _ => le_rfl))
    (rayBound_lip h.nonneg le_rfl h.support' (h.slope (h.endpoint _)) ?_)
    (mul_nonneg hL.le hS) ?_ (by rw [exp_log hL]; exact le_of_eq (by ring))
  · intro t ht
    rw [abs_of_nonneg (sub_nonneg.mpr (exp_le_exp.mpr (neg_le_neg ht)))]
    exact (sub_le_sub_left ((neg_nonpos.mpr (exp_pos _).le).trans (exp_pos _).le) _).trans
      (le_abs_self _)
  · apply hs.trans
    rw [abs_of_pos (exp_pos _), exp_neg, ← div_eq_mul_inv, le_div_iff₀ (exp_pos _), mul_comm S]
    exact mul_le_mul_of_nonneg_right ((exp_le_exp.mpr hc).trans_eq (exp_log hL)) hS

lemma test (h : Pair P.seam Q.seam C L) (hS : 0 ≤ S)
    (hs : ∀ g : F.G, (P+Q).x.down F (g • Place.infinite w) ≤ S)
    {x : F.Time} {y}
    (hx : some x ∈ points (chart w g)) (hy : y ∈ points (chart w g))
    (hp : 0 < P.seam.down F x)
    (hq : 0 < depth (g • Place.infinite w) Q y) :
    archTest w g (P+Q) (some x) y ≤ ENNReal.ofReal (L * (S + 2*C)) := by
  rw [archTest_rebase w g x hx hy]
  obtain ⟨hL,hxL⟩ := h.active hp
  by_cases hn : coord x.g y ≤ 0
  · refine archTest_le _ _ ?_ (h.eval hL hS (hs _) le_rfl (h.endpoint _))
    rw [coord, _root_.ite_eq_left rfl]
    exact mem_uIoo_of_gt (hn.trans_lt (exp_pos _))
      (exp_lt_exp.mpr (neg_lt_neg hxL))
  rcases y with _ | y
  · exact (hn le_rfl).elim
  have ey : y.g = x.g := (coord_some_pos ..).mp (not_le.mp hn)
  obtain ⟨c,hc,hz,hh⟩ := h.crossing (a := x.t) (b := y.t) (g := x.g)
    hp (by rw [← ey]; exact hq)
  refine archTest_le _ _ ?_ (h.eval hL hS (hs _) hc hh)
  rwa [coord, coord, _root_.ite_eq_left rfl, _root_.ite_eq_left ey]

lemma bound (h : Pair P.seam Q.seam C L)
    (hn : ∀ v : Place F, 0 < depth v P none → ¬ 0 < depth v Q none)
    (hS : 0 ≤ S)
    (hs : ∀ g : F.G, (P+Q).x.down F (g • Place.infinite w) ≤ S) :
    cost F (.infinite w) P Q ≤ ENNReal.ofReal (L * (S + 2*C)) := by
  rw [cost_arch_le]
  intro g x hx y hy hp hq
  cases x with
  | some x => exact h.test hS hs hx hy hp hq
  | none =>
    cases y with
    | none => exact (hn _ hp hq).elim
    | some y =>
      rw [archTest_comm, add_comm]
      exact h.symm.test hS (by rwa [add_comm]) hy hx hq hp

end Pair

lemma cost_arch_lip :
    p ⊓ q = 0 → 0 ≤ L → 0 ≤ C →
    (∀ x, 0 < (p+q) x → x.R ≤ L) →
    (∀ g s t, |p ⟨s,g⟩ - p ⟨t,g⟩| ≤ C * |s-t|) →
    (∀ g s t, |q ⟨s,g⟩ - q ⟨t,g⟩| ≤ C * |s-t|) →
    cost F (.infinite w) (ofSeam p) (ofSeam q) ≤ ENNReal.ofReal (L * (2*C)) := by
  intro h _ hC hs hp hq
  rw [← zero_add (2*C)]
  exact Pair.bound ⟨h,hC,hs,hp,hq⟩ (by simp) le_rfl (by simp)

lemma cost_arch_pin :
    0 ≤ p → 0 ≤ L → 0 ≤ S → 0 ≤ C →
    (∀ g : F.G, A.down F (g • Place.infinite w) ≤ S) →
    (∀ x, 0 < p x → x.R ≤ L) →
    (∀ g s t, |p ⟨s,g⟩ - p ⟨t,g⟩| ≤ C * |s-t|) →
    cost F (.infinite w) (ofSeam p) (ofX A) ≤ ENNReal.ofReal (L * (S + 2*C)) := by
  intro hp _ hS hC hs hl hk
  refine Pair.bound ?_ (by simp) hS (by simpa using hs)
  change Pair p 0 C L
  exact ⟨inf_eq_right.mpr hp,hC, by rwa [add_zero], hk,
    fun g s t => by simpa using mul_nonneg hC (abs_nonneg (s-t))⟩

lemma finiteCosts_lip : ∀ {P Q : Rx},
    P ⊓ Q = 0 → P.seam.Compact → Q.seam.Compact → 0 ≤ C →
    (∀ g s t, |P.seam ⟨s,g⟩ - P.seam ⟨t,g⟩| ≤ C * |s-t|) →
    (∀ g s t, |Q.seam ⟨s,g⟩ - Q.seam ⟨t,g⟩| ≤ C * |s-t|) →
    FiniteCosts F P Q := by
  intro P Q h hcp hcq hC hp hq
  have hc := hcp.add hcq
  refine finiteCosts_of_compact h hc fun v => ?_
  obtain ⟨L,_,hl⟩ := extent hc
  obtain ⟨S,hS,hs⟩ := pin_bound (P+Q).x (.infinite v)
  have pair : Pair P.seam Q.seam C (exp L) :=
    ⟨congrArg seam h,hC,fun x hx => exp_le_exp.mpr (hl x hx).2,hp,hq⟩
  exact (pair.bound (fun _ hx hy => ne_of_depth_pos _ h hx hy rfl) hS hs).trans_lt
    ENNReal.ofReal_lt_top

/-! ### Pin area tests -/

lemma cost_arch_test_pin :
    0 ≤ p → (∀ x, 0 < p x → x.t ≤ b) →
    (∀ x : F.Time, 0 < p.down F x → 0 < A.down F (x.g • Place.infinite w) →
      ∃ T : ℝ, b < T ∧ exp T * A.down F (x.g • Place.infinite w) +
        ((∫ t, exp t * p.down F ⟨t,x.g⟩) + (∫ t, exp t * p.down F ⟨t,x.g * w.conjOver ℚ⟩))
          / 2 / (1 - exp (b-T)) ≤ C) →
    cost F (.infinite w) (ofSeam p) (ofX A) ≤ ENNReal.ofReal C := by
  intro hp hs h
  apply cost_arch_pin_le
  intro x hx ha
  obtain ⟨T,hT,le⟩ := h x hx ha
  have e : (ofSeam p + ofX A).seam = p := by simp
  apply archTest_le _ _ (z := exp (-T))
  · rw [coord_none, coord, _root_.ite_eq_left rfl]
    exact mem_uIoo_of_gt (exp_pos _) (exp_lt_exp.mpr
      (neg_lt_neg ((hs (F.liftTime x) hx).trans_lt hT)))
  refine eval_le
    (rayBound_yArea hT (by rwa [e]) (by rwa [e]) le_rfl)
    (rayBound_yArea hT (by rwa [e]) (by rwa [e]) (neg_le_self (exp_pos _).le))
    (mul_nonneg (exp_pos T).le ha.le) ?_ ?_
  · rw [x_add]
    simp only [x_ofSeam, x_ofX, zero_add, abs_of_pos (exp_pos _)]
    rw [mul_right_comm, ← exp_add, add_neg_cancel, exp_zero, one_mul]
  · rwa [e, ← add_div, div_right_comm]

lemma cost_arch_area_pin (hT : b < T) (hp : 0 ≤ p) (hs : ∀ x, 0 < p x → x.t ≤ b)
    (ha : ∀ g : F.G, A.down F (g • Place.infinite w) ≤ S)
    (hh : ∀ g : F.G, (yArea p g + yArea p (g * w.conjOver ℚ)) / 2 ≤ C) :
    cost F (.infinite w) (ofSeam p) (ofX A) ≤
      ENNReal.ofReal (exp T * S + C / (1 - exp (b-T))) :=
  cost_arch_test_pin hp hs fun _ _ _ =>
    ⟨T,hT, add_le_add (mul_le_mul_of_nonneg_left (ha _) (exp_pos _).le)
      (div_le_div_of_nonneg_right (hh _) (area_denom_pos hT).le)⟩

lemma cost_arch_mass_pin : ∀ {T : ℝ},
    b < T → 0 ≤ p → p.AtLevel F →
    (∀ x, 0 < p x → x.t ≤ b) →
    (∀ g : F.G, A.down F (g • Place.infinite w) ≤ S) →
    cost F (.infinite w) (ofSeam p) (ofX A) ≤
      ENNReal.ofReal (exp T * S + F.degree * p.nu / 2 / (1 - exp (b-T))) := by
  intro T hT hp hf hs ha
  apply cost_arch_area_pin hT hp hs ha
  intro g
  apply div_le_div_of_nonneg_right _ (by norm_num)
  let := Fintype.ofFinite F.G
  have hd : (F.degree : ℝ) ≠ 0 := by exact_mod_cast F.degree_pos.ne'
  rw [hf.nu_eq, TimeType.integral_eq_sum (p.integrable_R_down F),
    ← Nat.card_eq_fintype_card, F.card_G, smul_eq_mul, mul_inv_cancel_left₀ hd]
  exact Finset.add_le_sum (f := yArea p) (fun _ _ => yArea_nonneg hp)
    (Finset.mem_univ _) (Finset.mem_univ _) (mul_conj_ne w g).symm

lemma cost_arch_span_pin : ∀ {T : ℝ},
    a ≤ b → b < T → 0 ≤ p → 0 ≤ Y →
    (∀ x, 0 < p x → x.t ∈ Icc a b) →
    (∀ x : TimeAxis, x.R * p x ≤ Y) →
    (∀ g : F.G, A.down F (g • Place.infinite w) ≤ S) →
    cost F (.infinite w) (ofSeam p) (ofX A) ≤
      ENNReal.ofReal (exp T * S + Y * (b-a) / (1 - exp (b-T))) := by
  intro T hab hT hp hY hs hy ha
  apply cost_arch_area_pin hT hp (fun x hx => (hs x hx).2) ha
  intro g
  have h (g : F.G) := yArea_le (g := g) hab hY hs hy
  linarith [h g, h (g * w.conjOver ℚ)]

lemma finiteCosts_pin :
    0 ≤ p → (∀ x, 0 < p x → x.t ≤ b) →
    FiniteCosts F (ofSeam p) (ofX A) := by
  intro hp hs
  refine finiteCosts_of_pin hs fun v => ?_
  obtain ⟨S,_,ha⟩ := pin_bound A (.infinite v)
  obtain ⟨T,hT⟩ := exists_gt b
  obtain ⟨C,h⟩ := (finite_range
    (fun g : F.G => (yArea p g + yArea p (g * v.conjOver ℚ)) / 2)).bddAbove
  exact (cost_arch_area_pin hT hp hs ha (fun g => h (mem_range_self g))).trans_lt
    ENNReal.ofReal_lt_top

end BSD.P2.GuardImpl

end OAI.NumberTheory.BirchSwinnertonDyer
