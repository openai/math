module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.Sound.Sheen
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.H2.Trap

/-!
# Distance comparison from sampled calls
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.Sound
open _root_.Filter Filter H.Row Mat
open scoped Topology

open Cloud H2 RS Set Metric
variable {e : Env} {A B : Slot} [Live A] [Live B]
variable {X : Type} [MetricSpace X] [Surface X]

open MeasureTheory intervalIntegral

/-- Right samples, skipping one. -/
def meter (n : ℕ) (d : ℝ) (x y : Cloud e A) : ℝ :=
  ∑ k ∈ Finset.range n, gap x (shift (((k:ℝ)+2)*d) y)

def tap (x y : Cloud e A) (s : ℝ) := gap x (shift s y)

lemma tap_anti (x y : Cloud e A) : Antitone (tap x y) :=
  fun _ _ h => gap_mono le_rfl (shift_mono h le_rfl)

section
variable {d : ℝ}

lemma meter_lower (hd : 0 ≤ d) (n : ℕ) (x y : Cloud e A) :
    2 * (d * meter n d x y) ≤ area x y := by
  unfold area
  gcongr
  have := (tap_anti x y)
  refine le_trans (b := ∫ s in 0..(n*d), tap x y s) ?_ ?_
  · induction n with
    | zero => simp [meter]
    | succ n ih =>
      rw [← integral_add_adjacent_intervals (b:=n*d) (this.intervalIntegrable)
        (this.intervalIntegrable)]
      rw [meter,Finset.sum_range_succ,mul_add]
      refine add_le_add ih ?_
      have h : (n:ℝ)*d ≤ (↑(n+1 : ℕ):ℝ)*d := by gcongr; simp
      have := integral_mono_on h intervalIntegrable_const (μ:=volume)
        this.intervalIntegrable (f:=fun _ => tap x y (((n:ℝ)+2)*d))
        (fun _ hz => this (hz.2.trans (by gcongr; push_cast; linarith)))
      rw [intervalIntegral.integral_const,smul_eq_mul,
        show (↑(n+1 : ℕ):ℝ)*d-n*d = d by push_cast;ring] at this
      exact this
  · rw [integral_of_le (by positivity)]
    exact setIntegral_mono_set (integrableOn_gap ..)
      (Eventually.of_forall fun _ => gap_nonneg ..)
      (Eventually.of_forall fun _ h => Ioc_subset_Ioi_self h)

def dial (n : ℕ) (d : ℝ) (x y : Cloud e A) : ℝ :=
  2 * ∫ s in 0..(((n:ℝ)+2)*d), tap x y s

lemma meter_upper (hd : 0 ≤ d) (n : ℕ) (x y : Cloud e A) :
    dial n d x y ≤ 2 * (2*d*gap x y + d * meter n d x y) := by
  unfold dial
  gcongr
  have ht := tap_anti x y
  have aux {a b : ℝ} (h : a ≤ b) : ∫ s in a..b, tap x y s ≤ (b-a)*tap x y a := by
    simpa using integral_mono_on (μ:=volume) h ht.intervalIntegrable
      intervalIntegrable_const (fun _ hz => ht hz.1)
  induction n with
  | zero =>
    simpa [meter, tap] using aux (show 0 ≤ 2*d by positivity)
  | succ n ih =>
    rw [← integral_add_adjacent_intervals (b:=((n:ℝ)+2)*d) ht.intervalIntegrable
        ht.intervalIntegrable]
    rw [meter,Finset.sum_range_succ,mul_add,← add_assoc]
    refine add_le_add ih ((aux ?_).trans ?_)
    · gcongr; simp
    · rw [show ((↑(n+1 : ℕ):ℝ)+2)*d-(n+2)*d = d by push_cast;ring]
      exact le_rfl

lemma tendsto_dial (hd : 0 < d) (x y : Cloud e A) :
    Tendsto (fun n => dial n d x y) atTop (𝓝 (area x y)) := by
  refine (intervalIntegral_tendsto_integral_Ioi 0 (integrableOn_gap y x)
    (?_ : Tendsto (fun n : ℕ => ((n:ℝ)+2)*d) atTop atTop)).const_mul 2

  exact (tendsto_atTop_add_const_right _ 2 tendsto_natCast_atTop_atTop).atTop_mul_const hd

lemma meter_upper_area (hd : 0 < d) (n : ℕ) (x y : Cloud e A)
    (hle : x ≤ shift (n*d) y) :
    area x y ≤ 2 * (2*d*gap x y + d * meter n d x y) := by
  refine le_of_tendsto (tendsto_dial hd x y) ?_
  filter_upwards [eventually_ge_atTop n] with m hm
  rw [meter,Finset.sum_subset (Finset.range_mono hm)]
  · exact meter_upper hd.le m x y
  intro k _ hk
  rw [Finset.mem_range,not_lt] at hk
  refine gap_of_le (hle.trans (shift_mono ?_ le_rfl))
  gcongr
  exact (Nat.cast_le.mpr hk).trans (by linarith)

end

lemma meter_test (x y : Cloud e A) {h : ℝ} (hh : 0 < h) :
    dist x y ≤ h ↔ ∀ r : ℝ, 0 < r → ∀ n,
      meter n (r*h) x y + meter n (r*h) y x ≤ (2*r)⁻¹ * h := by
  constructor
  · intro hxy r hr n
    have pos := (mul_pos hr hh).le
    rw [← div_eq_inv_mul, le_div_iff₀ (by positivity)]
    apply le_of_mul_le_mul_right _ hh
    nlinarith only [meter_lower pos n x y, meter_lower pos n y x, (near x y).area_sum,
      sq_le_sq₀ dist_nonneg hh.le |>.mpr hxy]
  intro ht
  suffices dist x y ^ 2 ≤ h ^ 2 from le_of_sq_le_sq this hh.le
  have lim : Tendsto (fun r => h^2 + 4*(r*h)*(gap x y + gap y x))
      (𝓝[>] (0:ℝ)) (𝓝 (h^2)) := by
    convert tendsto_const_nhds (x:=h^2) |>.add (((tendsto_nhdsWithin_of_tendsto_nhds
      (s:=Ioi (0:ℝ)) (show ContinuousAt (fun r => r) (0:ℝ) from continuousAt_id)).mul_const h |>.const_mul 4).mul_const
        (gap x y + gap y x)) using 1
    simp
  refine ge_of_tendsto lim ?_
  filter_upwards [eventually_mem_nhdsWithin] with r (hr : 0 < r)
  have pos := mul_pos hr hh
  rw [← (near x y).area_sum]
  refine le_of_tendsto ((tendsto_dial pos x y).add (tendsto_dial pos y x))
    (Eventually.of_forall fun n => ?_)
  have := ht r hr n
  rw [← div_eq_inv_mul, le_div_iff₀ (by positivity)] at this
  nlinarith only [meter_upper pos.le n x y, meter_upper pos.le n y x,
    mul_le_mul_of_nonneg_right this hh.le]

namespace Sheen

variable {p q : (ℕ → W.disk) → Cloud e A}

lemma heard_meter (hp : Sheen W.disk p) (hq : Sheen W.disk q)
    {d : ℂ → ℝ} (hd : Glint W.disk d) (n : ℕ) :
    Heard e W.disk (fun x => meter n (d (st e x)) (p x) (q x)) :=
  Heard.sum _ fun _ _ => Heard.gap hp.pos (hq.shift (hd.mul _))

/-- Disk comparison even at internal points. -/
lemma maximum (hp : Sheen W.disk p) (hq : Sheen W.disk q)
    {h : ℂ → ℝ} (hh : Glint W.disk h)
    (hb : ∀ y : ℕ → W.disk, (∀ i, (y i : ℂ) ∈ W.edge) →
      dist (p y) (q y) ≤ h (st e y))
    (x : ℕ → W.disk) : dist (p x) (q x) ≤ h (st e x) := by
  have nonneg : ∀ z ∈ W.disk, 0 ≤ h z := by
    refine (Glint.const 0).maximum hh venue_disk ?_
    rw [frontier_disk]
    intro z hz
    have := @hb (fun _ => ⟨z,sphere_subset_closedBall hz⟩) (fun _ => hz)
    simpa using dist_nonneg.trans this
  apply le_of_forall_pos_le_add
  intro ε hε
  have pos (y : ℕ → W.disk) := add_pos_of_nonneg_of_pos
    (nonneg _ (venue_disk.st_mem e y)) hε
  rw [meter_test _ _ (pos _)]
  intro r hr n
  have hg := hh.add (.const ε)
  refine ((hp.heard_meter hq (hg.mul r) n).add (hq.heard_meter hp (hg.mul r) n)).maximum
    venue_disk (hg.mul _) ?_ x

  rw [frontier_disk]
  intro y hy
  exact (meter_test _ _ (pos y)).mp ((hb y hy).trans (le_add_of_nonneg_right hε.le)) r hr n

end Sheen

namespace Silk

lemma maximum_disk {u v : ℂ → Cloud e A}
    (hu : Silk W.disk u) (hv : Silk W.disk v)
    {h : ℂ → ℝ} (hh : Glint W.disk h)
    (hb : ∀ z ∈ W.edge, dist (u z) (v z) ≤ h z) :
    ∀ z ∈ W.disk, dist (u z) (v z) ≤ h z := by
  intro z hz
  simpa using hu.sheen.maximum hv.sheen hh
    (fun y hy => hb _ (venue_st_edge e y (by rwa [frontier_disk])))
    (fun _ => ⟨z,hz⟩)

lemma subOn_of_disk {s : Set X} (hs : IsOpen s) {u v : X → Cloud e A}
    (hu : ContinuousOn u s) (hv : ContinuousOn v s)
    (h : ∀ (d : ℂ → X), HolOn d W.disk → MapsTo d W.disk s →
      Silk W.disk (u ∘ d) ∧ Silk W.disk (v ∘ d)) :
    SubOn (fun x => dist (u x) (v x)) s :=
  subOn_disk hs (fun _ hx => Tendsto.dist (hu _ hx) (hv _ hx)) fun d hd hm _ hg hb =>
    (h d hd hm).1.maximum_disk (h d hd hm).2 (.real hg) hb _ (by simp [W.disk])

variable {K : Set X} {u v : X → Cloud e A}

lemma subOn (hu : Silk K u) (hv : Silk K v) :
    SubOn (fun x => dist (u x) (v x)) (interior K) :=
  subOn_of_disk isOpen_interior (hu.cont.mono interior_subset) (hv.cont.mono interior_subset)
    fun _ hd hm => ⟨hu.disk hd hm,hv.disk hd hm⟩

lemma maximum [PreconnectedSpace X] (hu : Silk K u) (hv : Silk K v) (Kc : Venue K)
    {h : X → ℝ} (hh : Glint K h)
    (hb : ∀ x ∈ frontier K, dist (u x) (v x) ≤ h x) :
    ∀ x ∈ K, dist (u x) (v x) ≤ h x :=
  fun _ hx => sub_nonpos.mp (((hu.subOn hv).sub hh.harm).le_of_frontier
    (fun _ hx => (Tendsto.dist (hu.cont _ hx) (hv.cont _ hx)).sub (hh.cont _ hx))
    Kc.compact Kc.proper (fun _ hx => sub_nonpos.mpr (hb _ hx)) _ hx)

lemma comp_dist {Y Z : Type} [MetricSpace Y] [Surface Y] [MetricSpace Z] [Surface Z]
    {L : Set Y} {v : Y → Cloud e A} (hu : Silk K u) (hv : Silk L v)
    {p : Z → X} {q : Z → Y} {z : Z}
    (hp : HolAt p z) (hq : HolAt q z) (hi : p z ∈ interior K) (hj : q z ∈ interior L) :
    SubAt (fun w => dist (u (p w)) (v (q w))) z := by
  obtain ⟨s,h,hopen,hz⟩ := _root_.mem_nhds_iff.mp <|
    (hp.eventually.and hq.eventually).and <|
    (hp.continuousAt.eventually (eventually_mem_set.mpr (isOpen_interior.mem_nhds hi))).and
      (hq.continuousAt.eventually (eventually_mem_set.mpr (isOpen_interior.mem_nhds hj)))
  have a : HolOn p s := fun _ hz => (h hz).1.1
  have b : HolOn q s := fun _ hz => (h hz).1.2

  have m : MapsTo p s (interior K) := fun _ hz => (h hz).2.1
  have n : MapsTo q s (interior L) := fun _ hz => (h hz).2.2
  exact subOn_of_disk hopen (hu.cont.comp a.continuousOn (m.mono_right interior_subset))
    (hv.cont.comp b.continuousOn (n.mono_right interior_subset))
    (fun _ hd hm => ⟨hu.disk (a.comp hd hm) (m.comp hm),hv.disk (b.comp hd hm) (n.comp hm)⟩)
    z hz

/-- Paired-action maximum principle input. -/
lemma gate {v : X → Cloud e B}
    (g : (ℕ → W.disk) → BasisChange B A) (p : ℂ → X) (h : ℂ → ℝ)
    (hu : Silk K u) (hv : Silk K v)
    (hp : HolOn p W.disk) (hm : MapsTo p W.disk (interior K))
    (hg : OpDisk fun z => (g z).mat) (hr : ∀ z, e.Ready (g z))
    (hc : ContinuousOn h W.disk) (hh : HarmOn h W.inner) :
    let a z := Cloud.act (g z) (u (p (st e z)))
    let b z := v (p (st e z))
    (∀ z, vol (a z) = 0) → (∀ z, vol (b z) = 0) →
    (∀ z, (∀ i, (z i : ℂ) ∈ W.edge) → dist (a z) (b z) ≤ h (st e z)) →
      ∀ z, dist (a z) (b z) ≤ h (st e z) := by
  intro a b ha _
  rw [← interior_disk] at hh
  have : Sheen W.disk a := ⟨(hu.disk hp hm).pos.act (plot_disk hg) hr,_,.const _,ha⟩
  exact this.maximum (hv.disk hp hm).sheen ⟨hc,hh⟩

end Silk
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.Sound
