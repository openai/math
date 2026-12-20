module

public import OAI.NumberTheory.BSD.RADCOM.C05.Energy.Grade
public import OAI.NumberTheory.BSD.RADCOM.C05.Energy.VarianceDefs

/-!
# Windows: grading along optimizer thresholds

When the endpoints of a grading chain come from optimizer thresholds,
each graded layer satisfies the optimizer support bound (subtract
equality of support at the bottom of the layer). Hence grading leaves
energy unchanged. The layer means give the best approximation to the
optimizer by flag scores on this chain. Using sufficiently many
thresholds makes the error (within-layer variance) arbitrarily small.

-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BSD.RADCOM.Deg
open OAI.NumberTheory.HeckeWeil.AR OAI.NumberTheory.ShaFiniteness Set MeasureTheory Filter
open scoped unitInterval Topology ENNReal

variable {L : Type*} [RankLat L] {d : Deg L ℝ} {c : FChain L}

lemma size_center_means_sq (d : Deg L ℝ) (c : FChain L) :
    size (c.center (d.means c)) ^ 2 = d.betweenV c :=
  c.size_center_sq _

namespace EBase
variable (h : d.EBase) (hc : d.ChainReg c)
include h hc

lemma pair_center_means (a : c.ι → ℝ) :
    pair (c.center a) (c.center (d.means c)) = (d.grade c).fd (c.center a) := by
  rw [h.fd_center_means hc]
  simpa only [one_mul] using!
    WProd.pair_central_central (w := fun _ => ⟨1, one_pos⟩) (L := c.Layer) a (d.means c)

lemma fd_center_means_self :
    (d.grade c).fd (c.center (d.means c)) = d.betweenV c := by
  rw [← h.pair_center_means hc, pair_self, size_center_means_sq]

lemma obj_center_means :
    (d.grade c).obj (c.center (d.means c)) = d.betweenV c / 2 := by
  rw [obj, h.fd_center_means_self hc, size_center_means_sq]
  ring

lemma obj_center (a : c.ι → ℝ) :
    (d.grade c).obj (c.center a) = ∑ i, c.mass i * (a i * d.means c i - a i ^ 2 / 2) := by
  rw [obj, h.fd_center_means hc, c.size_center_sq, Finset.sum_div, ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun i _ => by simp only [smul_eq_mul]; ring

lemma obj_center_le (a : c.ι → ℝ) :
    (d.grade c).obj (c.center a) ≤ d.betweenV c / 2 := by
  have hp := sq_nonneg (dist (c.center a) (c.center (d.means c)))
  rw [dist_sq_eq, size_center_means_sq, h.pair_center_means hc] at hp
  rw [obj]
  linarith

variable (g : (d.grade c).Small)
include g

lemma dist_center_opt (a : c.ι → ℝ) :
    dist (c.center a) (d.grade c).opt ^ 2 =
      2 * ((d.grade c).s - (d.grade c).obj (c.center a)) := by
  rw [dist_comm, dist_sq_eq, (show (d.grade c).EFin from ⟨h.eBase_grade hc, g⟩).size_sq_opt,
    h.pair_opt_center hc g, obj]
  ring

lemma withinV_eq_dist :
    d.withinV c = ((dist (c.center (d.means c)) (d.grade c).opt ^ 2 : ℝ) : EReal) := by
  rw [h.dist_center_opt hc g, h.obj_center_means hc, withinV,
    ← (show (d.grade c).EFin from ⟨h.eBase_grade hc, g⟩).coe_s]
  have aux (x y : ℝ) : ((2 * (x - y/2) : ℝ) : EReal) = 2*x - y := by
    rw [show 2 * (x - y/2) = 2*x - y by ring]
    push_cast
    rfl
  rw [aux]

lemma dist_means_opt_le (a : c.ι → ℝ) :
    dist (c.center (d.means c)) (d.grade c).opt ≤ dist (c.center a) (d.grade c).opt := by
  apply le_of_sq_le_sq _ dist_nonneg
  rw [h.dist_center_opt hc g, h.dist_center_opt hc g, h.obj_center_means hc]
  linarith [h.obj_center_le hc a]

end EBase

lemma EBase.energy_le_of_support (h : d.EBase) (p : F L)
    (hs : ∀ ⦃U⦄, d.Reg U → d.deg U ≤ pair p (indic U))
    (ht : d.deg ⊤ = len p) :
    d.energy ≤ ((size p ^ 2 / 2 : ℝ) : EReal) := by
  refine energy_le_of_growth fun x hx => le_trans ?_ (pair_le p x)
  rw [← fd_pairDeg]
  refine (h.adm hx).fd_mono (adm_pairDeg ..) hs ?_
  rw [ht, deg_pairDeg, indic_top, pair_anchor]
  ring

namespace EFin
variable (h : d.EFin) (hc : d.ChainReg c)
include h hc

lemma energy_grade_of_support
    (hs : ∀ i, d.deg (c.lo i) = pair d.opt (indic (c.lo i))) :
    (d.grade c).energy = d.energy := by
  refine le_antisymm ?_ (h.energy_le_grade hc)
  have hd : size (c.gradeF d.opt) ^ 2 / 2 = d.s := by
    rw [c.size_gradeF, h.size_sq_opt]; ring
  rw [← h.coe_s, ← hd]
  refine (h.eBase_grade hc).energy_le_of_support _ (fun x hx => ?_) ?_
  · rw [deg_grade, RProd.pair_get]
    exact Finset.sum_le_sum fun i _ => by
      rw [WProd.get_indic, c.pair_get_gradeF_indic, ← hs]
      exact sub_le_sub_right (h.deg_le_pair (hx i)) _
  · rw [h.deg_grade_top, c.len_gradeF, h.len_opt]

lemma dist_flag_opt (he : (d.grade c).energy = d.energy)
    {a : c.ι → ℝ} (ha : Antitone a) :
    dist (c.flag a) d.opt = dist (c.center a) (d.grade c).opt := by
  have g : (d.grade c).Small := by rw [Small, he]; exact h.small
  rw [h.opt_grade_of_eq hc g he.symm, ← c.gradeF_flag ha,
    (c.alignedF_flag ha).dist_gradeF]

lemma withinV_eq_dist_flag (he : (d.grade c).energy = d.energy)
    (ha : Antitone (d.means c)) :
    d.withinV c = ((dist (c.flag (d.means c)) d.opt ^ 2 : ℝ) : EReal) := by
  have g : (d.grade c).Small := by rw [Small, he]; exact h.small
  rw [h.withinV_eq_dist hc g, h.dist_flag_opt hc he ha]

end EFin

/-- Each intermediate endpoint is paying some call. -/
def OptChain (d : Deg L ℝ) (c : FChain L) : Prop :=
  ∀ ⦃U⦄, c.Edge U → U = ⊥ ∨ U = ⊤ ∨ ∃ t, d.Opt t U

lemma EBase.chainReg_of_optChain (h : d.EBase) (hc : d.OptChain c) : d.ChainReg c := by
  refine chainReg_of_edge fun U hU => ?_
  rcases hc hU with rfl | rfl | ⟨_,hx⟩
  · exact h.bot
  · exact h.top
  · exact hx.1

namespace EFin
variable (h : d.EFin)
include h

lemma deg_opt_cut {t} {U} (hU : d.Opt t U) :
    d.deg U = pair d.opt (indic U) := by
  apply le_antisymm (h.deg_le_pair hU.1)
  have := flagLaw.le_call d.opt t U
  rw [h.flag_call, ← hU.2, score] at this
  linarith

lemma energy_grade_of_optChain (hc : d.OptChain c) :
    (d.grade c).energy = d.energy := by
  refine h.energy_grade_of_support (h.chainReg_of_optChain hc) fun i => ?_
  rcases hc (c.edge_lo i) with he | he | ⟨_,hg⟩
  · rw [he, h.deg_bot, indic_bot, pair_zero_right]
  · rw [he, h.deg_top_eq_pair]
  · exact h.deg_opt_cut hg

lemma strike_order {x y : L} {s t} (hx : d.Opt s x) (hy : d.Opt t y) (hlt : x < y) :
    t ≤ s := by
  have hs := h.score_le_H s hy.1
  have ht := h.score_le_H t hx.1
  rw [← hx.2, score, score] at hs
  rw [← hy.2, score, score] at ht
  rw [← mul_le_mul_iff_right₀ (sub_pos.mpr (strictMono_len hlt))]
  linarith

lemma strike_le_means (hc : d.ChainReg c) (i) (hp : 0 < c.mass i)
    {t} (hi : d.Opt t (c.hi i)) :
    t ≤ d.means c i := by
  have e := d.mass_smul_means c i
  have ht := h.score_le_H t (hc.lo i)
  rw [← hi.2, score, score] at ht
  rw [← mul_le_mul_iff_right₀ hp, ← smul_eq_mul (c.mass i) (d.means c i), e, FChain.mass]
  linarith

lemma means_le_strike (hc : d.ChainReg c) (i) (hp : 0 < c.mass i)
    {t} (hi : d.Opt t (c.lo i)) :
    d.means c i ≤ t := by
  have e := d.mass_smul_means c i
  have ht := h.score_le_H t (hc.hi i)
  rw [← hi.2, score, score] at ht
  rw [← mul_le_mul_iff_right₀ hp, ← smul_eq_mul (c.mass i) (d.means c i), e, FChain.mass]
  linarith

lemma antitone_means (hc : d.OptChain c) (hs : c.Strict) :
    Antitone (d.means c) := by
  intro i j hij
  obtain rfl | hij := hij.eq_or_lt
  · exact le_rfl
  have hr := h.chainReg_of_optChain hc
  have hu := c.disjoint hij
  have hlo : ⊥ < c.hi i := bot_le.trans_lt (hs i)
  have hhi : c.lo j < ⊤ := (hs j).trans_le le_top
  obtain ⟨s,hx⟩ := ((hc (c.edge_hi i)).resolve_left hlo.ne').resolve_left
    (hu.trans_lt hhi).ne
  apply le_trans _ (h.strike_le_means hr _ (hs.mass_pos _) hx)
  obtain he | hlt := hu.eq_or_lt
  · rw [he] at hx
    exact h.means_le_strike hr _ (hs.mass_pos _) hx
  obtain ⟨t,hy⟩ := ((hc (c.edge_lo j)).resolve_left (hlo.trans_le hu).ne').resolve_left hhi.ne
  exact (h.means_le_strike hr _ (hs.mass_pos _) hy).trans (h.strike_order hx hy hlt)

end EFin

namespace EFin
variable (h : d.EFin) (ha : d.IsOpt d.opt)
include h ha

/-- Approximate optimizer by simple flags on optimum cuts. -/
lemma exists_optChain_dist {ε : ℝ} (hε : 0 < ε) :
    ∃ (c : FChain L) (a : c.ι → ℝ), c.Strict ∧ d.OptChain c ∧ StrictAnti a ∧
      dist (c.flag a) d.opt < ε := by
  have ho : ∀ᵐ t, d.Opt t (cut d.opt t) :=
    h.isOpt_iff_ae.mp ha
  obtain ⟨y, hc, hy, ht, -⟩ := ha.adm.approx_cuts h.bot h.top h.deg_bot ho
  obtain ⟨n, hn⟩ := (ht.eventually (Metric.ball_mem_nhds _ hε)).exists
  obtain ⟨c,a,hs,hstrict,-,he⟩ := (hy n).exists_chain
  refine ⟨c,a,hs,?_,hstrict, by rw [he]; exact hn⟩
  intro U hU
  obtain ⟨s, hs⟩ := (c.edge_iff_flag hstrict).mp hU
  rw [← hs, he]
  refine (hc n s).imp_right (Or.imp_right ?_)
  rintro ⟨t,ht,het⟩
  exact ⟨t, het.symm ▸ ht⟩

lemma exists_window_dist {ε : ℝ} (hε : 0 < ε) :
    ∃ c : FChain L, c.Strict ∧ d.ChainReg c ∧ Antitone (d.means c) ∧
      (d.grade c).energy = d.energy ∧
      dist (c.center (d.means c)) (d.grade c).opt < ε ∧
      dist (c.flag (d.means c)) d.opt < ε := by
  obtain ⟨c,a,hs,hc,hanti,hd⟩ := h.exists_optChain_dist ha hε
  have hr := h.chainReg_of_optChain hc
  have he := h.energy_grade_of_optChain hc
  have hm := h.antitone_means hc hs
  have g : (d.grade c).Small := by rw [Small, he]; exact h.small
  refine ⟨c,hs,hr,hm,he,?_⟩
  rw [h.dist_flag_opt hr he hm, and_self]
  rw [h.dist_flag_opt hr he hanti.antitone] at hd
  exact (h.dist_means_opt_le hr g a).trans_lt hd

lemma exists_window {ε : ℝ} (hε : 0 < ε) :
    ∃ c : FChain L, c.Strict ∧ d.ChainReg c ∧ Antitone (d.means c) ∧
      (d.grade c).energy = d.energy ∧ d.withinV c < (ε : EReal) := by
  obtain ⟨c,hs,hc,hm,he,-,hd⟩ := h.exists_window_dist ha (Real.sqrt_pos.mpr hε)
  refine ⟨c,hs,hc,hm,he,?_⟩
  rw [h.withinV_eq_dist_flag hc he hm, EReal.coe_lt_coe_iff]
  exact (Real.lt_sqrt dist_nonneg).mp hd

end EFin

lemma EGood.window_dist (h : d.EGood) {ε : ℝ} (hε : 0 < ε) :
    ∃ c : FChain L, c.Strict ∧ d.ChainReg c ∧ Antitone (d.means c) ∧
      (d.grade c).energy = d.energy ∧
      dist (c.center (d.means c)) (d.grade c).opt < ε ∧
      dist (c.flag (d.means c)) d.opt < ε :=
  h.exists_window_dist h.isOpt hε

lemma EGood.window (h : d.EGood) {ε : ℝ} (hε : 0 < ε) :
    ∃ c : FChain L, c.Strict ∧ d.ChainReg c ∧ Antitone (d.means c) ∧
      (d.grade c).energy = d.energy ∧ d.withinV c < (ε : EReal) :=
  h.exists_window h.isOpt hε

end OAI.NumberTheory.BSD.RADCOM.Deg
