module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.T.Glide.Regular

/-!
# Around a glider in pitch price

Some consequences of chart regularity (annular geometry of ADS `tglide`
and `dann`, for the junction at a chosen pitch).

* Price forms of Lipschitz and branch estimates. Use `guess q` (the angle
  pair in `q`) to select the next branch starting at `q`.
* Collar: a pitch centered well into the quiet interval, and a width
  exponent `r` at least the regularity exponent `w`. Wide enough for
  chart calculus at cheap cost, narrow enough to work entirely in the
  quiet interval. Two sleeves: `strip` in chart and `cinch` in Cartesian.
* Transition from one chart to a very close one.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.T.Glide

set_option autoImplicit false

@[expose] public section
noncomputable section

open ZoomCalc

variable [Zoom]

variable {w r t : ℝ}

theorem Pos.priceLow {a : K} (h : Pos w a) : Low w a := by
  simpa only [inv_inv, neg_neg] using h.inv.inv (inv_ne_zero h.pos.ne')

/-- Angle guess. -/
def guess (q : KV 4) : K × K := (q 1, q 3)

namespace Spine

private theorem radius {x y : KV 4} (h : Price t (x - y)) :
    ∃ d, Price t d ∧ ∀ i, |x i - y i| ≤ d := by
  refine ⟨∑ i, |x i - y i|, .sum (fun i _ => (h.apply i).abs), ?_⟩
  exact fun i => Finset.single_le_sum (fun j _ => abs_nonneg (x j - y j)) (Finset.mem_univ i)

private theorem major {d : K} (h : Price t d) : Price t (100 * d) := by
  simpa only [zero_add] using (Price.ofNat 100).mul h

variable {b : Spine K} {q q' x y : KV 4}

theorem Charted.chart_price_sub (h : b.Charted w)
    (hq : q ∈ b.band) (hq' : q' ∈ b.band) (hqq : Price t (q - q')) :
    Price t (b.chart q - b.chart q') := by
  obtain ⟨d, hd, he⟩ := radius hqq
  exact fun i => (major hd).of_abs_le ((h.chart_lip d hq hq' he i).trans (le_abs_self _))

theorem Charted.chart_high_sub (h : b.Charted w)
    (hq : q ∈ b.band) (hq' : q' ∈ b.band) (hqq : High t (q - q')) :
    High t (b.chart q - b.chart q') :=
  let ⟨_, h', h''⟩ := hqq
  (h.chart_price_sub hq hq' h'').high h'

theorem Regular.pitch_price_sub (h : b.Regular w)
    (hxy : Price t (x - y)) : Price (t - w) (b.pitch x - b.pitch y) := by
  obtain ⟨d, hd, he⟩ := radius hxy
  exact ((major hd).div h.len.priceLow).of_abs_le ((h.pitch_lip x y d he).trans (le_abs_self _))

theorem Regular.pitch_high_sub (h : b.Regular w)
    (hxy : High t (x - y)) : High (t - w) (b.pitch x - b.pitch y) :=
  let ⟨_, h', h''⟩ := hxy
  (h.pitch_price_sub h'').high (by linarith only [h'])

private theorem little (hd : High 0 (q' - q)) (i) : |q' i - q i| < 2 :=
  (hd.apply i).abs_lt_mon.trans (by simp)

theorem Charted.unchart_near (h : b.Charted w)
    (hq' : q' ∈ b.band) (hd : High 0 (q' - q)) :
    b.unchart (guess q) (b.chart q') = q' := by
  exact h.unchart_chart hq' (little hd 1) (little hd 3)

theorem Regular.branch_price (h : b.Regular w)
    (hq : q ∈ b.band) (hx : x ∈ b.tube)
    (h' : Price t (x - b.chart q)) (ht : w < t) :
    b.Branch (guess q) x ∧ Price (t - w) (b.unchart (guess q) x - q) := by
  obtain ⟨d, hd, he⟩ := radius h'
  have lt := ((major hd).high ht).abs_lt h.len.priceLow
  rw [abs_of_pos h.len.pos] at lt
  obtain ⟨q', hq', rfl, hqq⟩ :=
    h.branch_near d hq hx he ((le_abs_self _).trans_lt lt)
  have hp : Price (t - w) (q' - q) :=
    fun i => ((major hd).div h.len.priceLow).of_abs_le ((hqq i).trans (le_abs_self _))
  have hi := hp.high (sub_pos.mpr ht)
  refine ⟨⟨q', hq', little hi 1, little hi 3, rfl⟩, ?_⟩
  rwa [h.unchart_near hq' hi]

theorem Regular.branch_high (h : b.Regular w)
    (hq : q ∈ b.band) (hx : x ∈ b.tube)
    (h' : High t (x - b.chart q)) (ht : w ≤ t) :
    b.Branch (guess q) x ∧ High (t - w) (b.unchart (guess q) x - q) :=
  let ⟨_, hlt, hp⟩ := h'
  let ⟨hb, hd⟩ := h.branch_price hq hx hp (ht.trans_lt hlt)
  ⟨hb, hd.high (by linarith only [hlt])⟩

theorem Charted.chart_shift_turn (h : b.Charted w)
    (hq : q ∈ b.band) {v : KV 4} (h₂ : v 2 = 0) (h₃ : Turn (v 3)) :
    b.chart (q + v) = AxK.shiftT (v 0) (AxK.rot (v 1) (b.chart q)) := by
  let q' := slide (v 0) (v 1) q
  rw [← h.chart_slide hq]
  have hq' : q' ∈ b.band := by
    change b.Wide (q 2 + 0)
    rwa [add_zero]
  have hv : q + v ∈ b.band := by
    change b.Wide (q 2 + v 2)
    rwa [h₂, add_zero]
  apply (h.chart_eq hv hq').mpr
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact sub_self _
  · change Turn ((q 1 + v 1) - (q 1 + v 1))
    simp [Turn]
  · change q 2 + v 2 - (q 2 + 0) = 0
    rw [h₂, sub_self]
  · change Turn (q 3 + v 3 - (q 3 + 0))
    rwa [add_zero, add_sub_cancel_left]

/-! ## Collar -/

/-- Chart sleeve. -/
def strip (p : K) (r : ℝ) : Set (KV 4) := {q | High r (q 2 - p)}

/-- Cartesian sleeve. -/
def cinch (b : Spine K) (p : K) (r : ℝ) : Set (KV 4) := {x | High r (b.pitch x - p)}

/-- Collar in quiet interval. Sleeve exponent `r`; regularity exponent `w`. -/
structure Collar (b : Spine K) (p : K) (r w : ℝ) : Prop where
  regular : b.Regular w
  width : w ≤ r
  pitch : |p - b.p₀| ≤ b.quiet / 2

variable {p : K}

theorem strip_add (hq : q ∈ strip p r) {v : KV 4} (hv : v 2 = 0) :
    q + v ∈ strip p r := by
  change High r (q 2 + v 2 - p)
  rwa [hv, add_zero]

theorem strip_flip (hq : q ∈ strip p r) : T.Glide.flip q ∈ strip p r := hq

theorem disc_strip (hq : q ∈ strip p r) : disc r q ⊆ strip p r :=
  fun _ hd => High.sub_trans (High.apply hd 2) hq

namespace Collar

variable (h : b.Collar p r w)
include h

theorem nonneg : 0 ≤ r := h.regular.width.trans h.width

theorem quiet {a : K} (ha : High r (a - p)) : b.Quiet a := by
  have h₂ := (Price.ofNat 2).mul_high ha
  rw [zero_add] at h₂
  have h' := h₂.abs_lt (h.regular.quiet.priceLow.mono h.width)
  rw [abs_mul, abs_of_pos h.regular.quiet.pos, abs_of_pos (by norm_num : (0 : K) < 2)] at h'
  change |a - b.p₀| < b.quiet
  linarith only [h', h.pitch, abs_sub_le a p b.p₀]

theorem wide {a : K} (ha : High r (a - p)) : b.Wide a :=
  h.regular.near_wide (h.regular.quiet_near (h.quiet ha))

theorem band : strip p r ⊆ b.band := fun _ hq => h.wide hq

theorem tube : b.cinch p r ⊆ b.tube := fun _ hx => h.wide hx

theorem disc_cinch (hx : x ∈ b.cinch p r) : disc (r + w) x ⊆ b.cinch p r := by
  intro y hy
  have d := h.regular.pitch_high_sub hy
  rw [add_sub_cancel_right] at d
  exact d.sub_trans hx

theorem chart_mem (hq : q ∈ strip p r) : b.chart q ∈ b.cinch p r := by
  change High r (b.pitch (b.chart q) - p)
  rwa [h.regular.pitch_chart (h.band hq)]

theorem onto (hx : x ∈ b.cinch p r) : ∃ q ∈ strip p r, b.chart q = x := by
  obtain ⟨q, hq, rfl⟩ := h.regular.onto (h.tube hx)
  refine ⟨q, ?_, rfl⟩
  change High r (q 2 - p)
  rwa [← h.regular.pitch_chart hq]

theorem unchart_branch (hq : q ∈ strip p r) (hx : x ∈ disc (r + w) (b.chart q)) :
    b.Branch (guess q) x ∧ b.unchart (guess q) x ∈ disc r q := by
  have hy := h.disc_cinch (h.chart_mem hq) hx
  obtain ⟨hb, hd⟩ := h.regular.branch_high (h.band hq) (h.tube hy) hx
    (le_add_of_nonneg_left h.nonneg)
  rw [add_sub_cancel_right] at hd
  exact ⟨hb, hd⟩

theorem branch (hq : q ∈ strip p r) (hx : x ∈ disc (r + w) (b.chart q)) :
    b.Branch (guess q) x := (h.unchart_branch hq hx).1

theorem unchart_mem (hq : q ∈ strip p r) (hx : x ∈ disc (r + w) (b.chart q)) :
    b.unchart (guess q) x ∈ strip p r :=
  disc_strip hq (h.unchart_branch hq hx).2

theorem chart_unchart (hq : q ∈ strip p r) (hx : x ∈ disc (r + w) (b.chart q)) :
    b.chart (b.unchart (guess q) x) = x :=
  h.regular.chart_unchart (h.branch hq hx)

end Collar

/-! ## Switching charts

Two charts on the same collar, close at price `t` (more than `r+w`).
For example, transporting coordinates through a small change
in the metric determining the annular charts.
-/

/-- Chart transition preserving the Cartesian point and angular branch. -/
def transfer (b c : Spine K) (q : KV 4) : KV 4 :=
  c.unchart (guess q) (b.chart q)

/-- Conditions for transition. -/
structure Bridge (b c : Spine K) (p : K) (r w t : ℝ) : Prop where
  source : b.Collar p r w
  target : c.Collar p r w
  bound : r + w < t
  close : ∀ q ∈ strip p r, Price t (b.chart q - c.chart q)

namespace Bridge

variable {c : Spine K} (h : Bridge b c p r w t)
include h

theorem symm : Bridge c b p r w t :=
  ⟨h.target, h.source, h.bound, fun q hq => (h.close q hq).sub_symm⟩

theorem near (hq : q ∈ strip p r) : b.chart q ∈ disc (r + w) (c.chart q) :=
  (h.close q hq).high h.bound

theorem branch (hq : q ∈ strip p r) : c.Branch (guess q) (b.chart q) :=
  h.target.branch hq (h.near hq)

theorem mem (hq : q ∈ strip p r) : b.transfer c q ∈ strip p r :=
  h.target.unchart_mem hq (h.near hq)

theorem chart (hq : q ∈ strip p r) : c.chart (b.transfer c q) = b.chart q :=
  h.target.chart_unchart hq (h.near hq)

theorem cinch_sub : b.cinch p r ⊆ c.cinch p r := by
  intro _ hx
  obtain ⟨q, hq, rfl⟩ := h.source.onto hx
  rw [← h.chart hq]
  exact h.target.chart_mem (h.mem hq)

theorem cinch_eq : b.cinch p r = c.cinch p r :=
  h.cinch_sub.antisymm h.symm.cinch_sub

theorem diff (hq : q ∈ strip p r) : Price (t - w) (b.transfer c q - q) := by
  have hx := h.target.tube (h.cinch_sub (h.source.chart_mem hq))
  have ht : w < t := (le_add_of_nonneg_left h.source.nonneg).trans_lt h.bound
  exact (h.target.regular.branch_price (h.target.band hq) hx (h.close _ hq) ht).2

theorem tiny (hq : q ∈ strip p r) : High 0 (b.transfer c q - q) :=
  (h.diff hq).high (h.source.nonneg.trans_lt (lt_sub_iff_add_lt.mpr h.bound))

theorem eq (hq' : q' ∈ strip p r)
    (he : c.chart q' = b.chart q) (hd : High 0 (q' - q)) : b.transfer c q = q' := by
  unfold transfer
  rw [← he]
  exact h.target.regular.unchart_near (h.target.band hq') hd

theorem inverse (hq : q ∈ strip p r) : c.transfer b (b.transfer c q) = q :=
  h.symm.eq hq (h.chart hq).symm (h.tiny hq).sub_symm

theorem shift (hq : q ∈ strip p r) {v : KV 4} (h₂ : v 2 = 0) (h₃ : Turn (v 3)) :
    b.transfer c (q + v) = b.transfer c q + v := by
  apply h.eq (strip_add (h.mem hq) h₂)
  · rw [h.source.regular.chart_shift_turn (h.source.band hq) h₂ h₃,
      h.target.regular.chart_shift_turn (h.target.band (h.mem hq)) h₂ h₃, h.chart hq]
  · rw [add_sub_add_right_eq_sub]
    exact h.tiny hq

theorem flip_comm (hq : q ∈ strip p r) :
    b.transfer c (flip q) = flip (b.transfer c q) := by
  apply h.eq (strip_flip (h.mem hq))
  · rw [h.source.regular.chart_flip (h.source.band hq),
      h.target.regular.chart_flip (h.target.band (h.mem hq)), h.chart hq]
  · obtain ⟨u, hu, hd⟩ := h.tiny hq
    have hm (i : Fin 4) : Price u (-b.transfer c q i - -q i) := by
      rw [neg_sub_neg]
      exact hd.sub_symm.apply i
    refine ⟨u, hu, ?_⟩
    intro i
    fin_cases i
    · exact hm 0
    · exact hm 1
    · exact hd.apply 2
    · exact hm 3

end Bridge
end Spine

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.T.Glide
