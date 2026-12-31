module

public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Rig.Exit.Outer
meta import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Names

namespace OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Rig.Exit

/-!
# Sky of phases

Mq. Algebraic lemmas for the frequency escape symbol in a vertex
core. Here everything is measured directly in its phase frame.

Cover the characteristic cone with small caps around the phase
gradients. We also compare the log-normalizations in overlapping caps.
-/

set_option autoImplicit false

@[expose] public section
noncomputable section

open scoped Extensions.Matrix SmoothBranching.Ultra.Grow
open SmoothBranching SmoothBranching.Rig

open SmoothBranching.Cyl SmoothBranching.Damping SmoothBranching.Ultra SmoothBranching.Rig.Zoom SmoothBranching.EAlg Filter Set MeasureTheory SmoothBranching.Ultra.Budget
open scoped Matrix Matrix.Norms.Elementwise SmoothBranching.FastInstances SmoothBranching.FastInstances.Elementwise
open scoped SmoothBranching.FastInstances.Normed Topology ContDiff Interval

sb_fix_matrix

namespace Sky

abbrev On (n : Hy (V 3)) := Ev (rad n = 1)

/-! ## A finite net -/

/-- Cubical net, choosing a representative of the sphere from each box
it meets. -/
lemma finite_net {δ : ℝ} (hδ : 0 < δ) :
    ∃ S : Finset (V 3), (∀ n ∈ S, rad n = 1) ∧
      (∀ n, rad n = 1 → ∃ m ∈ S, ‖n-m‖ ≤ δ) ∧
      S.card ≤ (⌊2/δ⌋₊+1)^3 := by
  classical
  let N := ⌊2/δ⌋₊ + 1
  let box (v : Fin 3 → Fin N) (n : V 3) :=
    rad n = 1 ∧ ∀ i, (n i + 1) / δ ∈ Icc ((v i).val : ℝ) ((v i).val + 1)
  choose get ok using show ∀ v, ∃ n, (∃ m, box v m) → box v n by
    intro v
    by_cases h : ∃ m, box v m
    · exact ⟨_, fun _ => h.choose_spec⟩
    exact ⟨0, fun h' => (h h').elim⟩
  let s := Finset.univ.filter fun v => ∃ m, box v m
  refine ⟨s.image get, ?_, ?_, Finset.card_image_le.trans
    ((Finset.card_le_univ _).trans (by simp [N]))⟩
  · intro n hn
    obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hn
    exact (ok _ (Finset.mem_filter.mp hv).2).1
  intro n hn
  have h (i) : -1 ≤ n i ∧ n i ≤ 1 :=
    abs_le.mp (((norm_le_pi_norm n i).trans (norm_le_rad n)).trans hn.le)
  let v (i) : Fin N := ⟨⌊(n i+1)/δ⌋₊, Nat.lt_succ_of_le (Nat.floor_mono (by gcongr; linarith [h i]))⟩
  have hv : box v n :=
    ⟨hn, fun i => ⟨Nat.floor_le (div_nonneg (by linarith [h i]) hδ.le),
      (Nat.lt_floor_add_one _).le⟩⟩
  have ex := Exists.intro n hv (p := box v)
  refine ⟨_, Finset.mem_image.mpr
    ⟨v, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ex⟩, rfl⟩, ?_⟩
  refine (pi_norm_le_iff_of_nonneg hδ.le).mpr fun i => ?_
  change |n i - get v i| ≤ δ
  rw [← div_le_one hδ, ← abs_of_pos hδ, ← abs_div]
  rw [← add_sub_add_right_eq_sub (n i) (get v i) 1, sub_div]
  have a := hv.2 i
  have b := (ok _ ex).2 i
  exact abs_le.mpr ⟨by linarith [a.1, b.2], by linarith [a.2, b.1]⟩

variable [Zoom]

structure Net (S : Hy (Finset (V 3))) : Prop where
  unit {n : Hy (V 3)} (hn : Ev (n ∈ S)) : On n
  snap {n : Hy (V 3)} (hn : On n) : ∃ m : Hy (V 3), Ev (m ∈ S) ∧ ‖m-n‖ ≲ b
  card : Nat.cast (Finset.card S) ≲ b⁻¹^3

variable [Early]

lemma net_exists : ∃ S, Net S := by
  obtain ⟨s, hs⟩ := ev_exists.mp (b_pos.mono finite_net)
  refine ⟨s, fun hn => hn.mp (hs.left.all _), ?_, ?_⟩
  · intro n hn
    obtain ⟨m, hm⟩ := ev_exists.mp (hn.mp (hs.right.left.all n))
    have e : Ev (‖m-n‖ = ‖n-m‖) := .of_forall (norm_sub_rev ..)
    exact ⟨m, hm.left, by ugrow [hm.right, e]⟩
  have e : Ev (0 ≤ (s.card:ℝ) ∧ (s.card:ℝ) ≤ (2/b+1)^3) := by
    filter_upwards [hs.right.right, b_pos] with _ h hb
    refine ⟨by positivity, le_trans (b := ((⌊2/b⌋₊:ℝ)+1)^3) (by exact_mod_cast h) ?_⟩
    gcongr; exact Nat.floor_le (by positivity)
  ugrow [e, b_tick]

/-! ## Almost characteristics and cap coverage -/

/-- Near Minkowski inverse metric. -/
abbrev Gray (g : Hy (Mat 4 4)) := ‖g - eta 4‖ ≲[subp] √b

structure Edge (g : Hy (Mat 4 4)) (k : Hy (V 4)) : Prop where
  freq : ‖k‖ ≐[subp] 1
  error : bil g k k ≲[subp] b

def tip (n : V 3) := tx 1 (-n)

def offset (K : V 3 → V 4) (n : V 3) := K n - tip n

structure Chart (g : Hy (Mat 4 4)) (K : Hy (V 3 → V 4)) : Prop where
  small {n : Hy (V 3)} (hn : On n) : ‖offset K n‖ ≲[subp] √b
  error {n : Hy (V 3)} (hn : On n) : bil g (K n) (K n) ≲[subp] b
  osc {n m : Hy (V 3)} (hn : On n) (hm : On m) :
    ‖offset K n - offset K m‖ ≲[subp] √b * (‖n-m‖ + b)

variable {g : Hy (Mat 4 4)} {K : Hy (V 3 → V 4)}
  {n m : Hy (V 3)} {k : Hy (V 4)} {s : Hy (Finset (V 3))}

section
omit [Zoom] [Early]

lemma On.norm (hn : On n) : ‖n‖ ≐ 1 := by
  unfold On at hn
  ugrow [rad_tick n, hn]

lemma On.tip (hn : On n) : ‖Sky.tip n‖ ≐ 1 := by
  have e : Ev (1 ≤ ‖Sky.tip n‖ ∧ ‖Sky.tip n‖ ≤ 1 + ‖n‖) := by
    filter_upwards with _
    simp [Sky.tip, norm_tx]
  ugrow [hn.norm, e]

lemma parts (z : Hy (V 4)) : ‖z‖ ≐ |z 0| + ‖sp z‖ := by
  have e : Ev (‖z‖ ≤ |z 0| + ‖sp z‖ ∧ ‖sp z‖ ≤ ‖z‖) := by
    filter_upwards with _
    have h : ‖z‖ = max |z 0| ‖sp z‖ := by simpa using norm_tx (z 0) (sp z)
    rw [h]
    exact ⟨max_le (by simp) (by simp), le_max_right ..⟩
  vgrow [e]

lemma offset_time (K : Hy (V 3 → V 4)) (n : Hy (V 3)) :
    Ev ((K n) 0 = offset K n 0 + 1) := by
  filter_upwards with _
  simp [offset, tip]

end

lemma Chart.freq (c : Chart g K) (hn : On n) : ‖K n‖ ≐ 1 := by
  have h := c.small hn
  unfold offset at h
  vgrow! [h, hn.tip, b_tick]

lemma Chart.time (c : Chart g K) (hn : On n) : (K n) 0 ≐ 1 := by
  vgrow [offset_time K n, c.small hn, b_tick]

lemma Edge.mink (h : Edge g k) (hg : Gray g) : bil (eta 4) k k ≲[subp] √b := by
  have e : Ev (bil (g - eta 4) k k = bil g k k - bil (eta 4) k k) := .of_forall (sub_bil ..)
  unfold Gray at hg
  ugrow [e, bil_size (g - eta 4) k k, hg, h.freq, h.error, b_tick]

lemma Edge.time (h : Edge g k) (hg : Gray g) : k 0 ≐[subp] 1 := by
  have e : Ev (bil (eta 4) k k = -(k 0 * k 0) + rad (sp k) ^ 2) := by
    filter_upwards with _; rw [bil_eta, rad_sq]
  vgrow [e, h.mink hg, rad_tick (sp k), parts k, h.freq, b_tick]

def head (k : V 4) := (k 0)⁻¹ • k

lemma Edge.head (h : Edge g k) (hg : Gray g) :
    Edge g (Sky.head k) ∧ Ev (Sky.head k 0 = 1) := by
  have hn : Ev (k 0 ≠ 0) := by ugrow [h.time hg]
  unfold Sky.head
  exact ⟨⟨by simp only [norm_smul]; ugrow [h.freq, h.time hg],
    by simp only [bil_smul_smul]; ugrow [h.error, h.time hg]⟩,
    hn.mono fun h => inv_mul_cancel₀ h⟩

omit [Early] in
lemma on_near {δ : Hy ℝ} (hδ : δ ≺[subp] 1) (hn : n ⬝ᵥ n - 1 ≲[subp] δ) :
    ∃ m : Hy (V 3), On m ∧ ‖m - n‖ ≲[subp] δ := by
  have e : Ev (n ⬝ᵥ n = rad n ^ 2 ∧
      n ⬝ᵥ n - 1 = (rad n - 1) * (rad n + 1) ∧
      dir n - n = (-(rad n - 1)) • dir n) := by
    filter_upwards with _
    rw [← rad_sq, neg_sub, sub_smul, one_smul, rad_smul_dir]; exact ⟨rfl, by ring, rfl⟩
  have ne : Ev (0 < rad n) := by ugrow [rad_tick n, e.left, hδ, hn]
  have m : On (dir n) := ne.mono fun h => rad_dir (rad_pos_iff.mp h)
  exact ⟨_, m, by vgrow [e.right.left, e.right.right, m.norm, hn, ne]⟩

/-- Technically convenient to do the cap calculation with a frequency k
of time component one. -/
def slip (k v : V 4) := v - v 0 • k

lemma provisional (c : Chart g K) (h : Edge g k) (hg : Gray g) (h0 : Ev (k 0 = 1)) :
    ∃ n : Hy (V 3), On n ∧ ‖slip k (K n)‖ ≲[subp] √b := by
  obtain ⟨n, hn, hu⟩ := on_near (δ := √b) (n := -sp k) (by tempoB []) (by
    have e : Ev (-sp k ⬝ᵥ -sp k - 1 = bil (eta 4) k k) := by
      filter_upwards [h0] with _ h0
      rw [bil_eta, h0, neg_dotProduct, dotProduct_neg]; ring
    ugrow [e, h.mink hg])
  refine ⟨n, hn, ?_⟩
  have e : Ev ((tip n - k) 0 = 0 ∧ sp (tip n - k) = -(n - -sp k) ∧
      slip k (K n) = (tip n - k) + offset K n - offset K n 0 • k) := by
    filter_upwards [h0] with _ h0
    simp [tip, h0, sp_sub, slip, offset, sub_smul]
    abel
  vgrow [e.left, e.right.left, e.right.right, parts (tip n-k), hu, c.small hn, h.freq]

lemma shift_cost {v u : Hy (V 4)} (hv : ‖v‖ ≲[subp] 1)
    (hu : ‖u‖ ≲[subp] 1) (he : ‖v-u‖ ≲[subp] √b)
    (hg : ‖g‖ ≲[subp] √b) :
    bil g v v - bil g u u ≲[subp] b := by
  have e : Ev (bil g v v - bil g u u = bil g (v-u) v + bil g u (v-u)) := by
    filter_upwards with _
    rw [bil_sub_left, bil_sub_right, sub_add_sub_cancel]
  ugrow [e, bil_size g (v-u) v, bil_size g u (v-u), hv, hu, he, hg, b_pos]

/-- To first approximation the slip of a phase gradient from k is
tangent to the sky, since both are characteristic. Thus upon adding
the slip (spatial part) to the sky parameter, we need only a small
adjustment to snap back to the sphere. -/
lemma tangent (c : Chart g K) (h : Edge g k) (hg : Gray g) (h0 : Ev (k 0 = 1))
    (hn : On n) (hs : ‖slip k (K n)‖ ≲[subp] √b) :
    let m : Hy (V 3) := n + sp (slip k (K n))
    m ⬝ᵥ m - 1 ≲[subp] b := by
  intro m
  let v : Hy (V 4) := K n
  let u : Hy (V 4) := v 0 • k
  let r : Hy (V 3) := sp (v-u)
  let e : Hy (V 3) := sp (offset K n)
  have hv : ‖v‖ ≲[subp] 1 := by ugrow [c.freq hn]
  have hu : ‖u‖ ≲[subp] 1 := by unfold u; vgrow [hv, h.freq]
  have a : bil (eta 4) v v - bil (eta 4) u u ≲[subp] b := by
    have eq : Ev (bil (eta 4) v v - bil (eta 4) u u =
        bil g v v - (v 0 * v 0) * bil g k k -
          (bil (g-eta 4) v v - bil (g-eta 4) u u)) := by
      unfold u
      filter_upwards with _
      simp only [sub_bil, bil_smul_smul]; ring
    vgrow [eq, c.error hn, h.error, hv, shift_cost hv hu hs hg]
  have he : ‖e‖ ≲[subp] √b := by ugrow [parts (offset K n), c.small hn]
  change ‖v-u‖ ≲[subp] √b at hs
  have hr : ‖r‖ ≲[subp] √b := by ugrow [parts (v-u), hs]
  have eq : Ev (m ⬝ᵥ m - 1 = -(bil (eta 4) v v - bil (eta 4) u u) + e ⬝ᵥ r + r ⬝ᵥ e) := by
    filter_upwards [h0, hn] with _ h0 hn
    have t : u 0 = v 0 := by simp [u, h0]
    have en : e = sp v + n := by simp [e, offset, v, tip, sp_sub]
    change (n + r) ⬝ᵥ (n + r) - _ = _
    rw [bil_eta, bil_eta, t, en, ← rad_eq_one.mp hn]
    simp only [r, sp_sub, add_dotProduct, dotProduct_add, sub_dotProduct, dotProduct_sub]
    ring
  ugrow [eq, a, he, hr, dot_size e r, dot_size r e, b_pos]

omit [Early] in
lemma slip_change (hk : ‖k‖ ≲[subp] 1) (K L : Hy (V 3 → V 4)) (n m : Hy (V 3)) :
    ‖sp (slip k (L m)) - sp (slip k (K n)) + (m-n)‖ ≲[subp] ‖offset L m - offset K n‖ := by
  let e : Hy (V 4) := offset L m - offset K n
  have eq : Ev (sp (slip k (L m)) - sp (slip k (K n)) + (m-n) =
      sp e - e 0 • sp k) := by
    unfold e
    filter_upwards with _
    simp only [slip, offset, tip, sp_sub, sp_smul, sp_tx, Pi.sub_apply, tx_zero, sub_smul]
    abel
  vgrow [eq, hk, parts e, parts k]

lemma predict (ns : Net s) (c : Chart g K) (h : Edge g k)
    (hg : Gray g) (h0 : Ev (k 0 = 1)) :
    ∃ m : Hy (V 3), Ev (m ∈ s) ∧ ‖slip k (K m)‖ ≲[subp] b := by
  obtain ⟨n, hn, hs⟩ := provisional c h hg h0
  let r : Hy (V 3) := sp (slip k (K n))
  obtain ⟨p, hp, dp⟩ := on_near b_tick.2.1 (tangent c h hg h0 hn hs)
  obtain ⟨m, hm, dm⟩ := ns.snap hp
  refine ⟨m, hm, ?_⟩
  have eq : Ev ((m-n)-r = m-p+(p-(n+r))) := by filter_upwards with _; abel
  have close : ‖(m-n)-r‖ ≲[subp] b := by vgrow [eq, dm, dp]
  have osc : ‖offset K m - offset K n‖ ≲[subp] b := by
    vgrow! [c.osc (ns.unit hm) hn, close, hs, parts (slip k (K n)), b_tick]
  have t : Ev (slip k (K m) 0 = 0) := by
    filter_upwards [h0] with _ h0; simp [slip, h0]
  have d := slip_change h.freq.1 K K n m
  simp only [sub_add] at d
  have e : Ev (‖r-(m-n)‖ = ‖(m-n)-r‖) := .of_forall (norm_sub_rev ..)
  vgrow! [parts (slip k (K m)), t, d, osc, close, e]

/-- Homogeneous mismatch. -/
def chock (k v : V 4) := k 0 • v - v 0 • k

omit [Zoom] [Early] in
lemma slip_chock (hk : Ev (k 0 ≠ 0)) (v : Hy (V 4)) :
    Ev (‖chock k v‖ = |k 0| * ‖slip (head k) v‖) := by
  filter_upwards [hk] with _ hk
  rw [← Real.norm_eq_abs, ← norm_smul, slip, head, smul_sub, smul_comm _ (v 0), smul_inv_smul₀ hk]
  rfl

lemma cover (ns : Net s) (c : Chart g K) (h : Edge g k) (hg : Gray g) :
    ∃ m : Hy (V 3), Ev (m ∈ s) ∧ ‖chock k (K m)‖ ≲[subp] b := by
  obtain ⟨m, hm, hm'⟩ := predict ns c (h.head hg).1 hg (h.head hg).2
  have n : Ev (k 0 ≠ 0) := by ugrow [h.time hg]
  exact ⟨m, hm, by ugrow [slip_chock n (K m), h.time hg, hm']⟩

def span (b : ℝ) := b^(0.75:ℝ)

abbrev Fits (k v : Hy (V 4)) := ‖chock k v‖ ≲[subp] span b

lemma spatial (h : Edge g k) (hg : Gray g) {v : Hy (V 4)} (hv : Fits k v) :
    ‖sp (slip (head k) v)‖ ≲[subp] span b := by
  have n : Ev (k 0 ≠ 0) := by ugrow [h.time hg]
  unfold Fits at hv
  ugrow [parts (slip (head k) v), slip_chock n v, h.time hg, hv]

/-- On overlaps, log-normalization differences mostly reflect the
jump between the charts, not variation within a chart. -/
lemma overlap (c : Chart g K) (h : Edge g k) (hg : Gray g)
    (hn : On n) (hm : On m)
    {L : Hy (V 3 → V 4)}
    (hj : ‖offset K n - offset L n‖ ≲[subp] b)
    (an : Fits k (L n)) (am : Fits k (K m)) :
    ‖offset K m - offset K n‖ ≲[subp] b^(1.25:ℝ) := by
  have e : Ev (offset K m - offset L n =
      (offset K m - offset K n) + (offset K n - offset L n)) :=
    .of_forall (sub_add_sub_cancel ..).symm
  have d := slip_change (h.head hg).1.freq.1 L K n m
  have pn := spatial h hg an
  have pm := spatial h hg am
  unfold span at pn pm
  vgrow! [e, d, hj, pn, pm, c.osc hm hn, b_tick]

/-! ## Cap functions and normalization -/

def wave (v : V 4) := -Real.log (v 0)

omit [Zoom] [Early] in
lemma wave_near {v w : Hy (V 4)} (hv : v 0 - 1 ≺ 1) (hw : w 0 - 1 ≺ 1) :
    wave v - wave w ≲ v 0 - w 0 := by
  obtain ⟨C, s, hs, h⟩ := (Real.contDiffAt_log.mpr one_ne_zero).neg.exists_lipschitzOnWith
  obtain ⟨δ, hδ, e⟩ := Metric.mem_nhds_iff.mp hs
  have a : Ev (v 0 ∈ Metric.ball 1 δ ∧ w 0 ∈ Metric.ball 1 δ) := by
    simp only [Metric.mem_ball, Real.dist_eq]
    have m : 1 ≲ δ := ⟨δ⁻¹, by positivity, .of_forall (by simp [abs_of_pos hδ, hδ.ne'])⟩
    have p : Ev (0 < δ) := .of_forall hδ
    ugrow [hv, hw, m, p]
  have e : Ev (|wave v - wave w| ≤ C * |v 0 - w 0|) :=
    a.mono fun a => h.norm_sub_le (e a.1) (e a.2)
  ugrow [e, Ultra.Bound.const C]

lemma Chart.near (c : Chart g K) (hn : On n) : (K n) 0 - 1 ≺ 1 := by
  have e : Ev ((K n) 0 - 1 = offset K n 0) := .of_forall rfl
  vgrow [e, c.small hn, b_tick]

lemma Chart.wave (c : Chart g K) (hn : On n) : Sky.wave (K n) ≲ ‖offset K n‖ := by
  have h := wave_near (w := tip n) (c.near hn) (by simp only [tip, tx_zero, sub_self]; ugrow [])
  have e : Ev (Sky.wave (tip n) = 0) := .of_forall (by intros; simp [Sky.wave, tip])
  change Sky.wave (K n) - Sky.wave (tip n) ≲ offset K n 0 at h
  vgrow [e, h]

end Sky

open Sky

/-! ## Cap partition symbol

Use high powers for the cap weights so a directional derivative
is controlled by the weight itself plus a small floor, even after
summing over a large net. Add a tiny constant to the denominator,
to avoid cutting the symbol off outside the cone.
-/

def inverseRadius (p : V 4) := (rad p)⁻¹

structure Pilot where
  net : Finset (V 3)
  E : Mat 4 4
  K : V 4 → V 3 → V 4

namespace Pilot

section
variable (q : Pilot)

def freq (z : Space) := q.Eᵀ *ᵥ z.2

def blade (n : V 3) (z : Space) := q.K z.1 n

def note (n : V 3) : Symbol := wave ∘ q.blade n

def miss (n : V 3) (z : Space) := chock (q.freq z) (q.blade n z)

variable (b : ℝ)
def arrow (n : V 3) (z : Space) :=
  (span b)⁻¹ • (inverseRadius z.2 • q.miss n z)

def weight (n : V 3) (z : Space) := disk (q.arrow b n z) ^ 20

def denom (z : Space) := b^2 + ∑ n ∈ q.net, q.weight b n z

def song : Symbol := fun z =>
  (∑ n ∈ q.net, q.weight b n z * q.note n z) / q.denom b z

lemma wt (n : V 3) (z : Space) : 0 ≤ q.weight b n z := by unfold weight; positivity

lemma low (z : Space) : b^2 ≤ q.denom b z :=
  le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ => q.wt ..)

lemma homo : DegreeZero (q.song b) := by
  intro x p t _ ht
  have e (n) : q.weight b n (x, t • p) = q.weight b n (x, p) := by
    have h : q.miss n (x, t • p) = t • q.miss n (x, p) := by
      simp [miss, freq, blade, chock, Matrix.mulVec_smul, smul_sub, smul_smul, mul_comm]
    simp only [weight, arrow, h, inverseRadius, rad_smul, disk,
      smul_dotProduct, dotProduct_smul, smul_eq_mul, mul_inv_rev]
    rcases abs_cases t with a|a <;> rw [a.1] <;> field_simp
  simp only [song, denom, e]; rfl

end

lemma disk_jet (x : Hy (V 4)) {β : Budget} : AllJetAt β 1 disk x := by
  by_cases h : Ev (2 < x ⬝ᵥ x)
  · refine AllJetAt.zero.congr ?_
    have c : Continuous (fun y : V 4 => y ⬝ᵥ y) := by fun_prop
    exact h.mono fun h =>
      (c.continuousAt.eventually (lt_mem_nhds h)).mono fun _ hy =>
        (Real.smoothTransition.zero_of_nonpos (sub_nonpos.mpr hy.le))
  refine fixed_jet disk_cd ?_
  simp only [← ev_not, not_lt, ← rad_sq] at h
  ugrow [h, rad_tick x]

variable [Zoom] [Depth]

structure Ready (q : Hy Pilot) (x p : Hy (V 4)) (g : Hy (Mat 4 4)) : Prop where
  net : Net q.net
  chart : Chart g (q.K x)
  pnorm : ‖p‖ ≐ 1
  frame : ‖q.E‖ ≲[poly] 1
  plot {n : Hy (V 3)} (hn : On n) : Plot poly 1 r (fun u => q.K u n) x

variable [Early] {q : Hy Pilot} {x p : Hy (V 4)} {g : Hy (Mat 4 4)}
  {n m : Hy (V 3)}

omit [Depth] in
lemma inverseRadius_jet (h : ‖p‖ ≐ 1) : AllJetAt subp 1 inverseRadius p := by
  obtain ⟨_, a, e⟩ := Color.shadow (l := 1) (x := p) (by ugrow [h])
  refine (Tint.of_smooth a (e.mono fun he =>
    (contDiffAt_rad he).inv (rad_pos_iff.mpr he).ne')).jet.mono_budget (spare_mac.trans mac_subp)

namespace Ready
open scoped SmoothBranching.Ultra.JGrow

variable (h : Ready q x p g)
include h

section
omit [Early]
lemma znorm : ‖((0:V 4), p)‖ ≲[poly] 1 := by vgrow [h.pnorm]

lemma freq_jet : SymbolJet poly 1 r q.freq x p := by
  have a : AllJetAt poly 1 (fun _ : Space => q.Eᵀ) (0, p) :=
    .const (by simpa only [Matrix.norm_transpose] using h.frame)
  have j := (a.map (mulVecB (m := Fin 4) (n := Fin 4))).clm_apply
    (show AllJetAt poly 1 (fun y : Space => y.2) (0, p) by jgrow [h.znorm])
  simp only [one_mul] at j
  exact j

lemma blade_jet (hn : On n) : SymbolJet poly 1 r (q.blade n) x p :=
  AllJetAt.comp_left (f := fun y : Space => y.1) (x := (0, p)) (g := fun u => q.K (x+r • u) n) (by jgrow [h.znorm]) (h.plot hn)

lemma miss_jet (hn : On n) : SymbolJet poly 1 r (q.miss n) x p := by
  have j := (((h.freq_jet.apply 0).smul (h.blade_jet hn)).sub
    (((h.blade_jet hn).apply 0).smul h.freq_jet))
  simp only [one_mul] at j
  exact j

end
lemma arrow_jet (hn : On n) : SymbolJet poly 1 r (q.arrow b n) x p := by
  have j := h.miss_jet hn
  unfold SymbolJet at *
  unfold arrow span
  simp only
  jgrow [j, (inverseRadius_jet h.pnorm).mono_budget subp_poly, b_tick, h.znorm]

lemma weight_jet (hn : On n) : SymbolJet poly 1 r (q.weight b n) x p := by
  have j := (h.arrow_jet hn).comp_left (disk_jet _)
  unfold SymbolJet weight
  jgrow [j]

lemma note_jet (hn : On n) : SymbolJet poly 1 r (q.note n) x p := by
  have e : Ev (q.blade n (x+r • (0:V 4), p) 0 ∈ Icc (1/2) 2) := by
    simp only [blade, smul_zero, add_zero, mem_Icc]
    have a : Ev (‖q.K x n 0 - 1‖ < 1/2) := by ugrow [h.chart.near hn]
    filter_upwards [a] with _ a; rw [Real.norm_eq_abs, abs_lt] at a; constructor <;> linarith
  exact ((h.blade_jet hn).apply 0).comp_left (AllJetAt.of_compact isCompact_Icc
    (fun _ hz => (Real.contDiffAt_log.mpr (lt_of_lt_of_le (by norm_num) hz.1).ne').neg) e)

lemma net_sum {f : Hy (V 3 → Symbol)}
    (j : ∀ n : Hy (V 3), On n → SymbolJet poly 1 r (f n) x p) :
    SymbolJet poly 1 r (fun z => ∑ n ∈ q.net, f n z) x p :=
  (sum_hyper_jet (.of_forall fun _ _ => zero_le_one) (fun n hn => j n (h.net.unit hn))).mono
    (by simp only [Finset.sum_const, nsmul_eq_mul]; ugrow [h.net.card, b_tick])

lemma denom_jet : SymbolJet poly 1 r (q.denom b) x p :=
  (AllJetAt.const (by ugrow [b_tick])).add (h.net_sum (fun _ => h.weight_jet))

lemma song_jet : SymbolJet poly 1 r (q.song b) x p := by
  have u := h.net_sum (f := fun n z => q.weight b n z * q.note n z) (fun _ hn => ((h.weight_jet hn).mul (h.note_jet hn)).mono (by ugrow []))
  have d := h.denom_jet
  unfold SymbolJet at u d
  have e : Ev (b^2 ≤ q.denom b (x+r • (0:V 4), p)) := .of_forall (Pilot.low ..)
  unfold SymbolJet song
  jgrow [u, d, e, b_tick]

/-- Charge a (weighted number of caps) times A, per contribution.
May also charge b³ A per cap if denom is at least one. -/
lemma spend {f : Hy (V 3 → ℝ)} {A δ : Hy ℝ}
    (nn : Ev (0 ≤ δ)) (d : δ ≲[subp] b^3*q.denom b (x, p))
    (each : ∀ n : Hy (V 3), On n → f n ≲[subp] (q.weight b n (x, p) + δ)*A) :
    (∑ n ∈ q.net, f n) ≲[subp] q.denom b (x, p) * A := by
  have e : Ev (0 ≤ ∑ n ∈ q.net, q.weight b n (x, p) ∧
      q.denom b (x, p) = b^2 + ∑ n ∈ q.net, q.weight b n (x, p)) :=
    .of_forall ⟨Finset.sum_nonneg (fun _ _ => q.wt ..), rfl⟩
  refine (sum_hyper (g := fun n => (q.weight b n (x, p)+δ)*|A|)
    (nn.mono fun hn _ _ => mul_nonneg (add_nonneg (q.wt ..) hn) (abs_nonneg _))
    (fun n hn => by ugrow [each n (h.net.unit hn)])).trans ?_
  simp only [← Finset.sum_mul, Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul]
  ugrow [d, e, h.net.card, b_pos]

lemma song_size {a : Hy ℝ}
    (m : ∀ n : Hy (V 3), On n → ‖offset (q.K x) n‖ ≲[subp] a) :
    q.song b (x, p) ≲[subp] a := by
  unfold song note blade Function.comp
  ugrow [h.spend (f := fun n => q.weight b n (x, p) * wave (q.K x n)) (A := a)
    (δ := 0) (.of_forall le_rfl) (by ugrow []) (fun n hn => by ugrow [h.chart.wave hn, m n hn])]

-- Paying for fitting caps.

omit [Early] in
lemma arrow_norm : ‖q.arrow b n (x, p)‖ ≐ ‖q.miss n (x, p)‖ / span b := by
  simp only [arrow, inverseRadius, norm_smul]
  ugrow [rad_tick p, h.pnorm]

abbrev Tuned (q : Hy Pilot) (x p : Hy (V 4)) (n : Hy (V 3)) :=
  Fits (q.freq (x, p)) (q.K x n)

lemma tuned (ne : Ev (disk (q.arrow b n (x, p)) ≠ 0)) : Tuned q x p n := by
  have e : Ev (rad (q.arrow b n (x, p))^2 < 2) := ne.mono fun hn => by
    rw [rad_sq]
    exact lt_of_not_ge fun h => hn (Real.smoothTransition.zero_of_nonpos (sub_nonpos.mpr h))
  have s : Ev (0 < span b) := b_pos.mono fun h => Real.rpow_pos_of_pos h _
  change ‖q.miss n (x, p)‖ ≲[subp] span b
  ugrow [e, rad_tick (q.arrow b n (x, p)), h.arrow_norm (n := n), s]

variable (hg : Gray g) (he : Edge g (q.freq (x, p)))
include hg he

lemma full : Ev (1 ≤ q.denom b (x, p)) ∧ ∃ n : Hy (V 3), On n ∧ Tuned q x p n := by
  obtain ⟨n, hn, hs⟩ := cover h.net h.chart he hg
  change ‖q.miss n (x, p)‖ ≲[subp] b at hs
  have a := h.arrow_norm (n := n)
  unfold span at a
  have e : Ev (rad (q.arrow b n (x, p))^2 ≤ 1) := by ugrow [a, hs, b_tick, rad_tick (q.arrow b n (x, p))]
  have one : Ev (disk (q.arrow b n (x, p)) = 1) := e.mono fun e =>
    Real.smoothTransition.one_of_one_le (by rw [← rad_sq]; linarith)
  refine ⟨?_, n, h.net.unit hn, h.tuned (one.mono fun h => h.symm ▸ one_ne_zero)⟩
  filter_upwards [one, hn] with _ h hn
  unfold denom
  refine le_add_of_nonneg_of_le (sq_nonneg _) ?_
  simpa [weight, h] using
    Finset.single_le_sum (f := fun n => q.weight b n (x, p)) (fun _ _ => q.wt ..) hn

lemma central (hn : On n) {L : Hy (V 3 → V 4)}
    (hj : ‖offset (q.K x) n - offset L n‖ ≲[subp] b)
    (an : Fits (q.freq (x, p)) (L n)) :
    q.note n (x, p) - q.song b (x, p) ≲[subp] b^(1.25:ℝ) := by
  let τ : Hy ℝ := wave (q.K x n)
  have d := (h.full hg he).1
  have e : Ev (q.denom b (x, p) * (τ - q.song b (x, p)) =
      b^2 * τ - ∑ m ∈ q.net, q.weight b m (x, p) * (wave (q.K x m) - τ)) := by
    filter_upwards [d] with _ d
    rw [mul_sub, song, mul_div_cancel₀ _ (zero_lt_one.trans_le d).ne', denom, add_mul]
    simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, note, blade, Function.comp_apply]
    ring
  have s := h.spend (f := fun m => q.weight b m (x, p) * (wave (q.K x m) - τ))
    (A := b^(1.25:ℝ)) (δ := 0) (.of_forall le_rfl) (by ugrow [])
  refine (fun bnd => ?_) (s ?_)
  · change τ - _ ≲[subp] _
    ugrow [d, e, bnd, h.chart.wave hn, h.chart.small hn, b_tick]
  intro m hm
  by_cases t : Ev (disk (q.arrow b m (x, p)) ≠ 0)
  · have u := Sky.overlap h.chart he hg hn hm hj an (h.tuned t)
    have v : Ev (q.K x m 0 - q.K x n 0 = (offset (q.K x) m - offset (q.K x) n) 0) := by
      filter_upwards with _; simp [offset, tip]
    vgrow [wave_near (h.chart.near hm) (h.chart.near hn), v, u]
  simp only [ne_eq, ev_not, not_not] at t
  unfold weight
  ugrow [t]

omit hg he

/-! ## Transport cost of the weighted average -/

variable {v : Hy Space} {D F : Hy ℝ}

omit h in
lemma diff {M : Type} [NormedAddCommGroup M] [NormedSpace ℝ M] {f : Hy (Space → M)}
    (j : SymbolJet poly 1 r f x p) : Ev (DifferentiableAt ℝ f (x, p)) :=
  (j.cd_one rp).mono fun j => j.differentiableAt one_ne_zero

lemma drift_arrow (hn : On n) (a : Tuned q x p n)
    (u : ‖fderiv ℝ (q.miss n) (x, p) v‖ ≲[subp] b^(1.25:ℝ) / D)
    (w : ‖v.2‖ ≲[subp] √b / D) :
    ‖fderiv ℝ (q.arrow b n) (x, p) v‖ ≲[subp] √b / D := by
  have j := inverseRadius_jet h.pnorm
  have eq : Ev (fderiv ℝ (q.arrow b n) (x, p) v =
      (span b)⁻¹ • (inverseRadius p • fderiv ℝ (q.miss n) (x, p) v +
        (fderiv ℝ inverseRadius p v.2) • q.miss n (x, p))) := by
    filter_upwards [diff_of_jet j, diff (h.miss_jet hn)] with _ j m
    have s := (j.hasFDerivAt.comp (f := Prod.snd) (x, p) hasFDerivAt_snd).smul m.hasFDerivAt
    exact DFunLike.congr_fun (s.const_smul (span b)⁻¹).fderiv v
  change ‖q.miss n (x, p)‖ ≲[subp] span b at a
  unfold span at a eq
  vgrow [a, eq, u, w, j.val, j.fderiv.val, b_pos]

def fee (q : Pilot) (b : ℝ) (z v : Space) (F : ℝ) (n : V 3) :=
  q.weight b n z * (F + fderiv ℝ (q.note n) z v) +
  (q.note n z - q.song b z) * fderiv ℝ (q.weight b n) z v

include hg he

lemma drift_fee (hn : On n)
    (w : ‖v.2‖ ≲[subp] √b / D)
    (u : Tuned q x p n →
      ‖fderiv ℝ (q.miss n) (x, p) v‖ ≲[subp] b^(1.25:ℝ) / D ∧
      F + fderiv ℝ (q.note n) (x, p) v ≲[subp] b^(1.25:ℝ) / D) :
    fee q b (x, p) v F n ≲[subp] (q.weight b n (x, p) + b^3)*(b^(1.25:ℝ)/D) := by
  let y : Hy (V 4) := q.arrow b n (x, p)
  have eq : Ev (fderiv ℝ (q.weight b n) (x, p) v =
      20 * disk y ^ 19 * fderiv ℝ disk y (fderiv ℝ (q.arrow b n) (x, p) v)) := by
    filter_upwards [diff (h.arrow_jet hn)] with _ d
    have g := (((disk_cd.differentiable (by simp) _).hasFDerivAt.comp (x, p) d.hasFDerivAt).pow 20)
    unfold weight; simpa [y] using DFunLike.congr_fun g.fderiv v
  have wt : Ev (q.weight b n (x, p) = disk y ^ 20 ∧ 0 ≤ q.weight b n (x, p)) :=
    .of_forall ⟨rfl, q.wt ..⟩
  unfold fee
  by_cases e : Ev (disk y = 0)
  · ugrow [e, eq, wt]
  have a := h.tuned (n := n) (ev_not.mpr e)
  have s := h.drift_arrow hn a (u a).1 w
  have c := h.central hg he hn (L := q.K x) (by simp only [sub_self, norm_zero]; ugrow []) a
  vgrow [eq, s, (disk_jet y (β := subp)).fderiv.val, wt, c, (u a).2, b_tick]

omit [Zoom] [Depth] [Early] h hg he in
lemma drift_eq (q : Pilot) (b : ℝ) (hb : 0 < b) (z v : Space) (F : ℝ)
    (ds : DifferentiableAt ℝ (q.song b) z)
    (d : ∀ n ∈ q.net, DifferentiableAt ℝ (q.weight b n) z ∧ DifferentiableAt ℝ (q.note n) z) :
    q.denom b z * (F + fderiv ℝ (q.song b) z v) =
      b^2*F + ∑ n ∈ q.net, fee q b z v F n := by
  have e : q.denom b * q.song b = ∑ n ∈ q.net, q.weight b n * q.note n := by
    ext y
    simp only [Pi.mul_apply, song, Finset.sum_apply]
    exact mul_div_cancel₀ _ (ne_of_gt (lt_of_lt_of_le (by positivity) (q.low b y)))
  have den := (HasFDerivAt.fun_sum (fun n hn => (d n hn).1.hasFDerivAt)).const_add (b^2)
  have num := HasFDerivAt.sum (fun n hn => (d n hn).1.hasFDerivAt.mul (d n hn).2.hasFDerivAt)
  rw [← e] at num
  have a := DFunLike.congr_fun ((den.mul ds.hasFDerivAt).unique num) v
  unfold fee denom
  simp [mul_add, sub_mul, Finset.sum_sub_distrib, Finset.sum_add_distrib,
    ← Finset.sum_mul, ← Finset.mul_sum] at a ⊢
  linear_combination a

lemma drift (cost : F ≲[subp] 1/D) (w : ‖v.2‖ ≲[subp] √b / D)
    (u : ∀ n : Hy (V 3), On n → Tuned q x p n →
      ‖fderiv ℝ (q.miss n) (x, p) v‖ ≲[subp] b^(1.25:ℝ) / D ∧
      F + fderiv ℝ (q.note n) (x, p) v ≲[subp] b^(1.25:ℝ) / D) :
    F + fderiv ℝ (q.song b) (x, p) v ≲[subp] b^(1.25:ℝ) / D := by
  have d : Ev (∀ n ∈ q.net, DifferentiableAt ℝ (q.weight b n) (x, p) ∧
      DifferentiableAt ℝ (q.note n) (x, p)) := ev_forall.mpr fun _ => ev_imp.mpr fun hn =>
        (diff (h.weight_jet (h.net.unit hn))).and (diff (h.note_jet (h.net.unit hn)))
  have eq := (b_pos.and ((diff h.song_jet).and d)).mono
    (fun e => drift_eq q b e.1 (x, p) v F e.2.1 e.2.2)
  have ok := (h.full hg he).1
  have s := h.spend (f := fee q b (x, p) v F)
    (by ugrow [b_tick]) (by ugrow [ok]) (fun n hn => h.drift_fee hg he hn w (u n hn))
  ugrow [eq, ok, s, cost, b_tick]

abbrev ratio (k l : V 4) := k 0 / l 0

omit hg he in
lemma align (hn : On n) (a : Tuned q x p n) :
    let k : Hy (V 4) := q.freq (x, p)
    let l : Hy (V 4) := q.K x n
    ‖k - ratio k l • l‖ ≲[subp] span b := by
  intro k l
  have s : Ev (l 0 ≠ 0) := by ugrow [h.chart.time hn]
  have eq : Ev (l 0 • (k - ratio k l • l) = -chock k l) := by
    filter_upwards [s] with _ s
    rw [smul_sub, smul_smul, ratio, mul_div_cancel₀ _ s, chock, neg_sub]
  change ‖chock k l‖ ≲[subp] span b at a
  have e : Ev (‖l 0 • (k - ratio k l • l)‖ = ‖chock k l‖) :=
    eq.mono fun e => by rw [e, norm_neg]
  simp only [norm_smul] at e
  ugrow [e, a, h.chart.time hn]

omit [Zoom] [Depth] [Early] h hg he in
lemma drift_one_eq (q : Pilot) (z v : Space) (n : V 3)
    (d : DifferentiableAt ℝ (q.blade n) z)
    (t : q.blade n z 0 ≠ 0) :
    let k := q.freq z
    let l := q.blade n z
    let R := ratio k l
    let dk := q.Eᵀ *ᵥ v.2
    let dl := fderiv ℝ (q.blade n) z v
    fderiv ℝ (q.miss n) z v = chock (dk - R • dl) l + chock (k - R • l) dl ∧
    fderiv ℝ (q.note n) z v = -(dl 0 / l 0) := by
  let K := (mulVecB q.Eᵀ).comp (ContinuousLinearMap.snd ℝ (V 4) (V 4))
  let u : V 4 →L[ℝ] ℝ := ContinuousLinearMap.proj 0
  have a : HasFDerivAt q.freq K z := K.hasFDerivAt
  have b := d.hasFDerivAt
  have c := u.hasFDerivAt.comp z b
  intro k l R dk dl
  constructor
  · refine (DFunLike.congr_fun ((((u.hasFDerivAt.comp z a).smul b).sub
      (c.smul a)).fderiv) v).trans ?_
    change k 0 • dl + dk 0 • l - (l 0 • dk + dl 0 • k) = _
    ext i
    simp [chock]
    ring
  · refine (DFunLike.congr_fun ((c.log t).neg.fderiv) v).trans ?_
    change -((l 0)⁻¹ * dl 0) = _
    rw [inv_mul_eq_div]

/-- Pilot transport. `v` is the Hamilton vector, in original coordinates.
The transported frequency's time component (in phase frame) detects the
macro drift `F` (`clock`). Near each ray, the Hamilton derivative of
frequency tracks the derivative of that phase gradient, with the same
proportionality (`surf`, consequence of the eikonal equation). -/
lemma transport (w : ‖v.2‖ ≲[subp] √b / D)
    (frame : ‖q.E‖ ≲[subp] 1)
    (clock : F * q.freq (x, p) 0 - (q.Eᵀ *ᵥ v.2) 0 ≲[subp] b^(1.25:ℝ)/D)
    (surf : ∀ n : Hy (V 3), On n →
      let R : Hy ℝ := ratio (q.freq (x, p)) (q.K x n)
      ‖q.freq (x, p) - R • q.K x n‖ ≲[subp] span b →
      ‖q.Eᵀ *ᵥ v.2 - R • fderiv ℝ (q.blade n) (x, p) v‖ ≲[subp] b^(1.25:ℝ)/D) :
    F + fderiv ℝ (q.song b) (x, p) v ≲[subp] b^(1.25:ℝ) / D := by
  let dk : Hy (V 4) := q.Eᵀ *ᵥ v.2
  have kd : ‖dk‖ ≲[subp] √b/D := by
    have e := vec_size q.Eᵀ v.2
    simp only [Matrix.norm_transpose] at e
    ugrow [e, w, frame]
  have tk := he.time hg
  refine h.drift hg he (by vgrow [kd, tk, clock, b_tick]) w ?_
  intro n hn ht
  let dl : Hy (V 4) := fderiv ℝ (q.blade n) (x, p) v
  let k : Hy (V 4) := q.freq (x, p)
  let l : Hy (V 4) := q.K x n
  let R : Hy ℝ := ratio k l
  have tl := h.chart.time hn
  have rat : R ≐[subp] 1 := by unfold R ratio; ugrow [tk, tl]
  have a : ‖k - R • l‖ ≲[subp] span b := h.align hn ht
  have s : ‖dk - R • dl‖ ≲[subp] b^(1.25:ℝ)/D := surf n hn a
  have ld : ‖dl‖ ≲[subp] √b/D := by vgrow! [kd, s, rat, b_tick]
  have nn : Ev (l 0 ≠ 0) := by ugrow [tl]
  have eq := ((diff (h.blade_jet hn)).and nn).mono fun h =>
    drift_one_eq q (x, p) v n h.1 h.2
  constructor
  · unfold span at a
    have c (u z : Hy (V 4)) : ‖chock u z‖ ≲ ‖u‖ * ‖z‖ := by unfold chock; vgrow []
    have e : Ev (fderiv ℝ (q.miss n) (x, p) v =
        chock (dk - R • dl) l + chock (k - R • l) dl) := eq.left
    vgrow [e, s, c (dk-R • dl) l, h.chart.freq hn, c (k-R • l) dl, a, ld, b_pos]
  · have e : Ev ((F + fderiv ℝ (q.note n) (x, p) v) * k 0 =
        F * k 0 - dk 0 + (dk - R • dl) 0) := by
      filter_upwards [eq.right] with _ e
      change _ = -(dl 0 / l 0) at e
      rw [e]
      simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, R, ratio]
      ring
    vgrow [e, clock, s, tk]

end Ready

end Pilot

end
end

end OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Rig.Exit
