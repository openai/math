module
public import OAI.NumberTheory.HeckeWeil.G.TailSupport
public import OAI.NumberTheory.HeckeWeil.AR.Calibrate

@[expose] public section
set_option autoImplicit false

noncomputable section

namespace OAI.NumberTheory.HeckeWeil.G.Spike

open Filter Topology AR M.Gauss

variable {X : Type*} [Flags X] {h : X → WithTop ℝ} {x : X} {t : ℝ}

/-- Proximal cost in HN form (before adding quadratic norm term). -/
def cost (h : X → WithTop ℝ) (x : X) (t : ℝ) (z : X) :=
  ↑t * h z + ↑(-pair z x : ℝ)

/-- Proximal point via HN. -/
abbrev prox (h : X → WithTop ℝ) (x : X) (t : ℝ) :=
  hn (cost h x t)

variable (hh : BTCost h)
include hh

lemma good (x : X) (ht : 0 < t) : BTCost (cost h x t) :=
  (hh.mul ht.le).add (btCost_neg_pair _)

lemma prox_eq (ht : 0 < t) (x : X) :
    prox h x t = dil t (hn (fun z => h z + ↑(-pair z (dil t⁻¹ x) : ℝ))) := by
  rw [← (hh.toConeCost.add (neg_pair_cost (dil t⁻¹ x))).hn_mul ht.le]
  refine congrArg hn (funext fun z => ?_)
  rw [cost, WT.mul_add, ← WithTop.coe_mul, pair_dil_right (inv_nonneg.mpr ht.le),
    mul_neg, mul_inv_cancel_left₀ ht.ne']

variable (nn : ∀ z, 0 ≤ h z)
include nn

lemma energy (x : X) (ht : 0 < t) :
    let y := prox h x t
    dist y x ^ 2 + size y ^ 2 ≤ size x ^ 2 := by
  intro y
  have val : cost h x t y = ↑(-(size y ^ 2) : ℝ) := (good hh x ht).value
  have e : -pair y x ≤ -(size y ^ 2) :=
    WithTop.coe_le_coe.mp ((le_add_of_nonneg_left (WT.mul_nonneg ht.le (nn y))).trans_eq val)
  rw [pair] at e; linarith

lemma converges {w : ℝ} (hb : ∀ t, 0 < t → size x - size (prox h x t) ≤ t * w) :
    Tendsto (prox h x) (𝓝[>] 0) (𝓝 x) := by
  have bot : Tendsto (fun t => size x - t * w) (𝓝[>] 0) (𝓝 (size x)) := by
    simpa using tendsto_const_nhds (x := size x) |>.sub
      ((tendsto_nhdsWithin_of_tendsto_nhds (s := Set.Ioi 0)
        (show Tendsto id (𝓝 (0 : ℝ)) _ from tendsto_id)).mul_const w)
  have sn : Tendsto (fun t => size (prox h x t)) (𝓝[>] 0) (𝓝 (size x)) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' bot tendsto_const_nhds ?_ ?_
    · filter_upwards [self_mem_nhdsWithin] with t ht using sub_le_comm.mp (hb t ht)
    · filter_upwards [self_mem_nhdsWithin] with t ht
      nlinarith [energy hh nn x ht, size_nonneg x]
  rw [tendsto_iff_dist_tendsto_zero]
  have up := (tendsto_const_nhds (x := size x ^ 2) |>.sub (sn.pow 2)).sqrt
  rw [sub_self, Real.sqrt_zero] at up
  refine squeeze_zero' (Eventually.of_forall fun _ => dist_nonneg) ?_ up
  filter_upwards [self_mem_nhdsWithin] with t ht using
    Real.le_sqrt_of_sq_le (le_sub_iff_add_le.mpr (energy hh nn x ht))

/-- Two-sided norm-drop test. -/
structure Marker (h : X → WithTop ℝ) (x : X) (U : X → X) (d : X → ℝ) : Prop where
  continuous_U : ContinuousAt U x
  continuous_d : ContinuousAt d x
  pos : 0 < d x
  test (p q : X) (hp : Normal p) (hq : Normal q) (hp' : 0 < size p) :
    d p * (size p - size q) ≤ pair (U p) p - pair (U p) q
  cal (t : ℝ) (ht : 0 < t) :
    let y := prox h x t
    cost h x t (U y) = ↑(-pair (U y) y : ℝ)

variable (hx : Normal x) (hy : ∀ t, 0 < t → Normal (prox h x t))
variable (hp : 0 < size x)
include hx hy hp

lemma cap {U d} (m : Marker h x U d) (w : ℝ) :
    h (U x) ≤ ↑(d x * w : ℝ) ↔
      ∀ t, 0 < t → size x - size (prox h x t) ≤ t * w := by
  constructor
  · intro hw t ht
    apply le_of_mul_le_mul_left _ m.pos
    let y := prox h x t
    have a := (good hh x ht).support (U x)
    change (↑(-pair (U x) y : ℝ) : WithTop ℝ) ≤ _ + _ at a
    rw [WT.le_slide, ← WithTop.coe_add] at a
    have b := WT.mul_le ht.le hw
    rw [← WithTop.coe_mul] at b
    change d x * (size x - size y) ≤ _
    linarith [WithTop.coe_le_coe.mp (a.trans b),
      m.test x y hx (hy t ht) hp]
  · intro hb
    have cy := converges hh nn hb
    have cu := m.continuous_U.tendsto.comp cy
    have cd := m.continuous_d.tendsto.comp cy
    refine hh.lsc.isClosed_epigraph.mem_of_tendsto
      (cu.prodMk_nhds (cd.mul_const w).wt) ?_
    filter_upwards [self_mem_nhdsWithin, cd.eventually (lt_mem_nhds m.pos),
      ((continuous_size.tendsto x).comp cy).eventually (lt_mem_nhds hp)] with t ht hd hs
    let y := prox h x t
    change h (U y) ≤ ↑(d y * w : ℝ)
    apply (WT.mul_le_iff ht).mp
    rw [← WithTop.coe_mul]
    rw [← WT.add_cancel (↑t * h (U y)) (-pair (U y) x)]
    have e : cost h x t (U y) = ↑(-pair (U y) y : ℝ) := m.cal t ht
    unfold cost at e
    rw [e, ← WithTop.coe_add, WithTop.coe_le_coe]
    have b : d y * (size x - size y) ≤ d y * (t * w) :=
      mul_le_mul_of_nonneg_left (hb t ht) hd.le
    linarith [m.test y x (hy t ht) hx hs]

omit nn hx hy in
lemma marker_self : Marker h x (fun z => z) size where
  continuous_U := continuousAt_id
  continuous_d := continuous_size.continuousAt
  pos := hp
  test p q _ _ _ := by rw [pair_self]; linarith [pair_le p q]
  cal t ht := by dsimp only; rw [pair_self]; exact (good hh x ht).value

variable [CutTheory X] [ScoreTheory X] [LawTheory X] [StrikeAPI]

omit nn hy in
lemma marker_cut (z : ℝ) :
    Marker h x (fun p => ind (cut p (z * size p))) (fun _ => dens z) where
  continuous_U :=
    continuous_ind.continuousAt.comp <| (continuousAt_cut
      (hx.continuous_cut hp).continuousAt).comp (f := fun p => (p, z * size p))
        (continuousAt_id.prodMk
        (continuousAt_const.mul continuous_size.continuousAt))
  continuous_d := continuousAt_const
  pos := dens_pos z
  test p q np nq sp := by
    rw [np.cut_pair sp, mul_sub]
    apply sub_le_sub_left
    rcases (size_nonneg q).eq_or_lt with sq | sq
    · simpa [← sq] using pair_le (ind (cut p (z * size p))) q
    · exact nq.ind_pair_le sq (np.len_cut sp z)
  cal t ht := (good hh x ht).cut_value _

/-- Gaussian threshold height, including infinity. -/
theorem spike (z : ℝ) :
    h (ind (cut x (z * size x))) = ↑(dens z / size x : ℝ) * h x := by
  have hz := dens_pos z
  have key (a : ℝ) :
      h (ind (cut x (z * size x))) ≤ ↑a ↔ ↑(dens z / size x : ℝ) * h x ≤ ↑a := by
    let w := a / dens z
    have e : h (ind (cut x (z * size x))) ≤ ↑(dens z * w : ℝ) ↔
        h x ≤ ↑(size x * w : ℝ) :=
      (cap hh nn hx hy hp (marker_cut hh hx hp z) w).trans
        (cap hh nn hx hy hp (marker_self hh hp) w).symm
    rw [← WT.mul_le_iff (x := h x) (div_pos hz hp), ← WithTop.coe_mul,
      show dens z / size x * (size x * w) = a by unfold w; field_simp,
      show dens z * w = a by unfold w; field_simp] at e
    exact e
  exact le_antisymm
    (WT.upper fun a h => (key a).mpr h.le)
    (WT.upper fun a h => (key a).mp h.le)

end OAI.NumberTheory.HeckeWeil.G.Spike
