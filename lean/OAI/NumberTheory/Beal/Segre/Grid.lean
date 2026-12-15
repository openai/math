module

public import OAI.NumberTheory.Beal.Segre.Mesh

set_option autoImplicit false
noncomputable section
namespace OAI.NumberTheory.Beal.Segre
open Real Set Filter
open scoped Topology

namespace Mesh

private structure Small (g : Angle) (D : Band) (d : ℝ) : Prop where
  pos : 0 < d
  dlo : 8*d < D.lo
  width : D.lo/2 + 4*d < D.hi/2 - 4*d
  low : 12*d < D.lo * (g.left.lo + g.right.lo - 2*g.wide.lo)
  high : 12*d < D.lo * (2*g.wide.hi - (g.left.hi + g.right.hi))

variable {g : Angle} {D : Band} {d t : ℝ}

private lemma margin_lo (g : Angle) : 0 < g.left.lo + g.right.lo - 2*g.wide.lo := by
  linarith [g.mean_lo]

private lemma margin_hi (g : Angle) : 0 < 2*g.wide.hi - (g.left.hi + g.right.hi) := by
  linarith [g.mean_hi]

private lemma eventually_small (g : Angle) (D : Band) : ∀ᶠ d in 𝓝[>] 0, Small g D d := by
  have H (m a : ℝ) (ha : 0 < a) : ∀ᶠ d in 𝓝[>] 0, m*d < a :=
    (tendsto_nhdsWithin_of_tendsto_nhds (tendsto_id.const_mul m)).eventually
      (gt_mem_nhds (by simpa using ha))
  filter_upwards [self_mem_nhdsWithin,
    H 8 _ D.pos, H 16 _ (sub_pos.mpr D.lt),
    H 12 _ (mul_pos D.pos (margin_lo g)),
    H 12 _ (mul_pos D.pos (margin_hi g))] with d h1 h2 h3 h4 h5
  exact ⟨h1,h2,by linarith only [h3],h4,h5⟩

private lemma angle_ok (hd : Small g D d) {x y z r₁ r₂ r : ℝ}
    (hx : x ∈ g.left) (hy : y ∈ g.right) (hr : D.lo ≤ r)
    (he : r₁+r₂=r) (hz : r₁*x+r₂*y=r*z)
    (h : |r₁-r₂| ≤ 6*d) :
    z ∈ Ioo g.wide.lo g.wide.hi := by
  have hr' := D.pos.trans_le hr
  have hxy : |x-y| ≤ 2 := by
    obtain ⟨hx₁,hx₂⟩ := g.left_le hx
    obtain ⟨hy₁,hy₂⟩ := g.right_le hy
    rw [abs_le]
    constructor <;> linarith [g.all_lo, g.all_hi]
  have herr : |r * (2*z-(x+y))| ≤ 12*d := by
    have hId : r * (2*z-(x+y)) = (r₁-r₂)*(x-y) := by
      linear_combination (x+y)*he - 2*hz
    rw [hId, abs_mul, show 12*d = 6*d*2 by ring]
    exact mul_le_mul h hxy (abs_nonneg _) (le_trans (abs_nonneg _) h)
  rw [abs_mul, abs_of_pos hr'] at herr
  constructor
  · have h1 := herr.trans_lt hd.low
    have h2 := h1.trans_le (mul_le_mul_of_nonneg_right hr (margin_lo g).le)
    have h3 := (abs_lt.mp (lt_of_mul_lt_mul_left h2 hr'.le)).1
    linarith only [hx.1, hy.1, h3]
  · have h1 := herr.trans_lt hd.high
    have h2 := h1.trans_le (mul_le_mul_of_nonneg_right hr (margin_hi g).le)
    have h3 := (abs_lt.mp (lt_of_mul_lt_mul_left h2 hr'.le)).2
    linarith only [hx.2, hy.2, h3]

private structure Grid (g : Angle) (D : Band) (d t : ℝ) where
  small : Small g D d
  ht : 0 ≤ t
  C : ℝ
  pos : 0 < C
  large : t * D.hi ≤ C * d^2
  net : Finset ℝ
  subset : (net : Set ℝ) ⊆ Icc (D.lo/2) (D.hi/2)
  dense : ∀ r ∈ Icc (D.lo/2) (D.hi/2), ∃ j : net, |r-j.val| ≤ d

private lemma exists_grid (hd : Small g D d) (ht : 0 ≤ t) :
    Nonempty (Grid g D d t) := by
  obtain ⟨C,hC⟩ := exists_gt (max 0 (t*D.hi / d^2))
  obtain ⟨N,hN,hf,h⟩ :=
    (isCompact_Icc (a := D.lo/2) (b := D.hi/2)).finite_cover_balls hd.pos
  obtain ⟨hp,hC⟩ := max_lt_iff.mp hC
  refine ⟨hd,ht,C,hp,(div_le_iff₀ (sq_pos_of_pos hd.pos)).mp hC.le,hf.toFinset,
    by simpa using hN, ?_⟩
  intro r hr
  obtain ⟨w,hw,hwr⟩ := mem_iUnion₂.mp (h hr)
  rw [Metric.mem_ball, Real.dist_eq] at hwr
  exact ⟨⟨w,hf.mem_toFinset.mpr hw⟩,hwr.le⟩

namespace Grid
variable (G : Grid g D d t)

private abbrev paid (j : G.net) : Prop :=
  D.lo/2 ≤ j.val - 3*d ∧ j.val + 3*d ≤ D.hi/2

private lemma positive (j : G.net) : 0 < j.val :=
  (half_pos D.pos).trans_le (G.subset j.prop).1

private def bonus (j : G.net) : ℝ :=
  if G.paid j then t * (j.val - 3*d) else 0

private lemma bonus_le (j : G.net) : G.bonus j ≤ t * D.hi := by
  unfold bonus
  split
  next h => exact mul_le_mul_of_nonneg_left (by linarith [h.2, G.small.pos, D.hi_pos]) G.ht
  exact mul_nonneg G.ht D.hi_pos.le

private abbrev mesh : Mesh where
  J := G.net
  ne := by
    obtain ⟨j,_⟩ := G.dense _ (left_mem_Icc.mpr (by linarith [D.lt]))
    exact ⟨j⟩
  h j := 2 * G.C * j.val
  s j := G.C * j.val^2
  e := G.bonus
  inj := fun _ _ he => Subtype.ext (mul_left_cancel₀ (mul_pos two_pos G.pos).ne' he)
  hpos j := mul_pos (mul_pos two_pos G.pos) (G.positive j)
  spos j := mul_pos G.pos (sq_pos_of_pos (G.positive j))
  enonneg j := by
    unfold bonus
    split
    next h => exact mul_nonneg G.ht ((half_pos D.pos).le.trans h.1)
    exact le_rfl
  ele j := by
    refine (G.bonus_le j).trans (G.large.trans (mul_le_mul_of_nonneg_left ?_ G.pos.le))
    exact pow_le_pow_left₀ G.small.pos.le
      ((show d ≤ D.lo/2 by linarith [G.small.dlo, G.small.pos]).trans (G.subset j.prop).1) _

private lemma challenge (j k : G.net) {r : ℝ} (hr : 0 ≤ r) :
    G.C * ((r-j.val)^2 - (r-k.val)^2) ≤ G.mesh.gap j r := by
  have h : 0 ≤ r * G.mesh.G r - (r * (2*G.C*k.val) - G.C * k.val^2) :=
    G.mesh.gap_nonneg k hr
  change _ ≤ r * G.mesh.G r - (r * (2*G.C*j.val) - G.C * j.val^2)
  linear_combination h

private lemma closer (j : G.net) (hp : G.paid j) {r : ℝ} (h : 3*d ≤ |r - j.val|) :
    ∃ k : G.net, |r - k.val| + d ≤ |r - j.val| := by
  obtain ⟨hp₁,hp₂⟩ := hp
  have := G.small.pos
  rcases le_abs.mp h with h' | h'
  · obtain ⟨k,hk⟩ := G.dense (j.val + 2*d) ⟨by linarith, by linarith⟩
    obtain ⟨h1,h2⟩ := abs_le.mp hk
    refine ⟨k, le_trans ?_ (le_abs_self _)⟩
    rw [abs_of_nonneg (by linarith)]
    linarith
  · obtain ⟨k,hk⟩ := G.dense (j.val - 2*d) ⟨by linarith, by linarith⟩
    obtain ⟨h1,h2⟩ := abs_le.mp hk
    refine ⟨k, le_trans ?_ (neg_le_abs _)⟩
    rw [abs_of_nonpos (by linarith)]
    linarith

private lemma close (j : G.net) {r : ℝ} (hr : 0 ≤ r)
    (hp : G.paid j) (hg : G.mesh.gap j r < G.bonus j) :
    |r-j.val| < 3*d := by
  by_contra! h
  obtain ⟨k,hk⟩ := G.closer j hp h
  apply hg.not_ge
  refine (G.bonus_le j).trans (G.large.trans (le_trans ?_ (G.challenge j k hr)))
  apply mul_le_mul_of_nonneg_left _ G.pos.le
  have hh := pow_le_pow_left₀ (add_nonneg (abs_nonneg _) G.small.pos.le) hk 2
  rw [add_sq, sq_abs, sq_abs] at hh
  linarith only [hh, mul_nonneg (abs_nonneg (r-k.val)) G.small.pos.le]

private lemma fits : G.mesh.Fits g D t := by
  intro x hx y hy z r₁ r₂ r h₁ h₂ _ he hz j hb
  change _ < G.bonus j at hb
  have h₁' := G.mesh.gap_nonneg j h₁
  have h₂' := G.mesh.gap_nonneg j h₂
  have hp : G.paid j := by
    by_contra hp
    rw [bonus, ite_eq_right hp] at hb
    exact hb.not_ge (add_nonneg h₁' h₂')
  obtain ⟨lo₁,hi₁⟩ := abs_lt.mp
    (G.close j h₁ hp ((le_add_of_nonneg_right h₂').trans_lt hb))
  obtain ⟨lo₂,hi₂⟩ := abs_lt.mp
    (G.close j h₂ hp ((le_add_of_nonneg_left h₁').trans_lt hb))
  have hr : r ∈ D :=
    ⟨by linarith only [lo₁,lo₂,he,hp.1], by linarith only [hi₁,hi₂,he,hp.2]⟩
  refine ⟨angle_ok G.small hx hy hr.1 he hz ?_, hr, ?_⟩
  · exact abs_le.mpr ⟨by linarith only [lo₁,hi₂], by linarith only [lo₂,hi₁]⟩
  · change 2 * G.bonus j ≤ r*t
    rw [bonus, ite_eq_left hp, mul_left_comm, mul_comm r]
    exact mul_le_mul_of_nonneg_left (by linarith only [lo₁,lo₂,he]) G.ht

private lemma active {r : ℝ} (hr : r ∈ Icc (D.lo/2) (D.hi/2)) :
    ∃ j : G.net, G.mesh.G r = G.mesh.h j - G.mesh.s j/r ∧ |r-j.val| ≤ d := by
  have hrd : d < r := by linarith [hr.1, G.small.dlo, G.small.pos]
  have hr' := G.small.pos.trans hrd
  obtain ⟨k,hk⟩ := G.dense r hr
  let : Nonempty G.mesh.J := G.mesh.ne
  rcases roof_choice G.mesh.h G.mesh.s r with hz | ⟨j,hj⟩
  · have h := line_le_roof G.mesh.h G.mesh.s k r
    rw [hz, sub_nonpos, le_div_iff₀ hr'] at h
    have hh : k.val < 2*r := by linarith [(abs_le.mp hk).1]
    apply False.elim (not_lt_of_ge h ?_)
    change G.C*k.val^2 < 2*G.C*k.val*r
    have h1 := mul_lt_mul_of_pos_left hh (mul_pos G.pos (G.positive k))
    linear_combination h1
  · refine ⟨j, hj, le_trans ?_ hk⟩
    have hh := G.challenge j k hr'.le
    rw [gap, Mesh.G, hj, mul_sub r, mul_div_cancel₀ _ hr'.ne', sub_self] at hh
    exact sq_le_sq.mp (sub_nonpos.mp (nonpos_of_mul_nonpos_right hh G.pos))

private lemma gain :
    Real.log ((D.hi/2 - 4*d)/(D.lo/2 + 4*d)) * (t * (1 - 8*d/D.lo)) ≤ G.mesh.gain := by
  let A : Band := ⟨_,_, by linarith [D.pos,G.small.pos], G.small.width⟩
  apply G.mesh.gain_ge A
  intro r hr
  obtain ⟨hlo,hhi⟩ : D.lo/2 + 4*d ≤ r ∧ r < D.hi/2 - 4*d := hr
  obtain ⟨j,hj,hclose⟩ := G.active (r:=r)
    ⟨by linarith [G.small.pos], by linarith [G.small.pos]⟩
  obtain ⟨hc,hc'⟩ := abs_le.mp hclose
  have hp : G.paid j := ⟨by linarith, by linarith⟩
  refine ⟨j,hj,?_⟩
  change _ ≤ G.bonus j
  rw [bonus, ite_eq_left hp, mul_assoc]
  apply mul_le_mul_of_nonneg_left _ G.ht
  have h : 4*d ≤ 8*d/D.lo*r := by
    rw [div_mul_eq_mul_div, le_div_iff₀ D.pos]
    have hh := mul_le_mul_of_nonneg_left (show D.lo ≤ 2*r by linarith [G.small.pos]) G.small.pos.le
    linear_combination 4*hh
  rw [sub_mul]
  linarith

end Grid

/-- Mesh gains can approach logarithmic band length times target height. -/
public lemma exists_gain_gt (g : Angle) (D : Band) {t b : ℝ} (ht : 0 ≤ t)
    (hb : b < D.len * t) :
    ∃ M : Mesh, M.Fits g D t ∧ b < M.gain := by
  let f (d : ℝ) := Real.log ((D.hi/2 - 4*d)/(D.lo/2 + 4*d)) * (t * (1 - 8*d/D.lo))
  have hf : ContinuousAt f 0 := by
    have := D.pos
    have := D.hi_pos
    unfold f
    fun_prop (disch := simp; positivity)
  have h0 : f 0 = D.len * t := by simp [f, Band.len, div_div_div_cancel_right₀ (show (2:ℝ) ≠ 0 by norm_num)]
  obtain ⟨d,hd,h⟩ := ((eventually_small g D).and
    (hf.continuousWithinAt.eventually (lt_mem_nhds (hb.trans_eq h0.symm)))).exists
  obtain ⟨G⟩ := exists_grid hd ht
  exact ⟨G.mesh, G.fits, (show b < f d from h).trans_le G.gain⟩

end Mesh
end OAI.NumberTheory.Beal.Segre
