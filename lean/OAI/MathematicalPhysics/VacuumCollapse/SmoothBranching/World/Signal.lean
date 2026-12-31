module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.WorldBase
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.GraphHorizon
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Lor.LorPathAPI

/-!
# Timelike signals in finite chamber windows

Our hypotheses concern only the *unplaced* chambers, with the auxiliary metric
on the annulus (before reset, in passage A). All hypotheses are local station
tests + lower semicontinuity of the cones:

* `Beacon`: from the marked point on I seam 1 to a target on E seam 0
  (model horizon in passage A, pin in passage C).
* `Stops` (passage C): from pin to stop.

In each case we prove strict timelike signals persist with *both* ends
perturbed in the closed boxes. In particular this works right at the E fold
and its corner with the stop face. Only the `Stops` transfer (used for the
guide all the way to the fold) needs convergence uniform over seams as
launches get later. No bounds on the metrics outside the boxes.

At the end of the file we record the broadcast property used
once the chambers have been placed; downstream we derive this with
the help of the window signals.

See manuscript (Ae1), (An1), (Xa), (Ii).
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.World

set_option autoImplicit false
@[expose] public section
noncomputable section

section
open Set Filter
open scoped Topology

namespace Signal

def iBox (T : ℝ) : Set (V 4) := {p | p 0 ∈ Icc 0 (2 * T) ∧ sp p ∈ disk}
def eBox (T : ℝ) : Set (V 4) := {p | p 0 ∈ Icc (-(2 * T)) 0 ∧ sp p ∈ annulus}

/-- The actual cones in shifted windows asymptotically contain the station
timelike cones (in the lower semicontinuity sense). In particular this holds
for C⁰ convergence up to positive scaling. -/
def Shadows {ι : Type} (l : Filter ι) (a : ι → ℝ) (X : Set (V 4))
    (G : ι → V 4 → Mat 4 4) (g : V 4 → Mat 4 4) : Prop :=
  ∀ p ∈ X, ∀ v, (Lor.ofSlice g).time p v →
    ∃ U ∈ 𝓝 p, ∃ W ∈ 𝓝 v, ∀ᶠ i in l, ∀ q ∈ U ∩ X, ∀ w ∈ W,
      (Lor.ofSlice (G i)).time (tx (a i) 0 + q) w

/-- Strict radial inflow test at the inner rim. -/
def Inflow (g : V 4 → Mat 4 4) (T : ℝ) : Prop :=
  ∀ p ∈ eBox T, rad (sp p) = rim →
    ∀ v, (Lor.ofSlice g).time p v → 0 < dotProduct (sp p) (sp v)

/-- Timelike signal through the rim. -/
def Relay (gi ge : V 4 → Mat 4 4) (I E : Set (V 4)) (p q : V 4) : Prop :=
  ∃ t x, rad x = rim ∧ (Lor.ofSlice gi).Chron I p (tx t x) ∧
    (Lor.ofSlice ge).Chron E (tx (-t) x) q

end Signal

open Signal

/-- Finite-window test at station, with shadowing at all sufficiently deep seams of one launch. -/
def Beacon (gi ge : V 4 → Mat 4 4) (T : ℝ) (red : V 3) (target : Set (V 3)) : Prop :=
  ∃ gi₀ ge₀,
    Shadows atTop (fun k : ℕ => k * T) (iBox T) (fun _ => gi) gi₀ ∧
    Shadows atTop (fun k : ℕ => -(k * T)) (eBox T) (fun _ => ge) ge₀ ∧
    Inflow ge₀ T ∧
    ∀ z ∈ target, Relay gi₀ ge₀ (iBox T) (eBox T) (tx T red) (tx 0 z)

/-- Finite-window test at station, with shadowing *uniform* over the seams. -/
def Stops (ge : ℕ → V 4 → Mat 4 4) (T : ℝ) (pin : V 3) : Prop :=
  pin ∈ interior annulus ∧
  ∃ ge₀,
    Shadows (comap Prod.fst atTop) (fun j : ℕ × ℕ => -(j.2 * T))
      (eBox T) (fun j => ge j.1) ge₀ ∧
    Inflow ge₀ T ∧
    ∀ t ∈ Icc (-T) 0, ∀ x, rad x = stop →
      (Lor.ofSlice ge₀).Chron (eBox T) (tx (-(2 * T)) pin) (tx t x)

namespace Signal
variable {ι : Type} {l : Filter ι} {a : ι → ℝ} {X : Set (V 4)}
variable {G : ι → V 4 → Mat 4 4} {g : V 4 → Mat 4 4}

/-- Near each timelike direction the box contains chords with both
endpoints in the box. -/
def Chordal (g : V 4 → Mat 4 4) (X : Set (V 4)) : Prop :=
  ∀ p ∈ X, ∀ v, (Lor.ofSlice g).time p v →
    ∃ U ∈ 𝓝 p, ∃ W ∈ 𝓝 v, ∀ y ∈ U ∩ X, ∀ z ∈ U ∩ X, ∀ c : ℝ, 0 < c →
      c • (z - y) ∈ W → segment ℝ y z ⊆ X

/-- Uniformization in the last parameter, over a compact set. -/
lemma bulk {A B : Type} [TopologicalSpace B] (f : Filter A)
    {K : Set B} (hK : IsCompact K) (P : ι → A → B → Prop)
    (h : ∀ z ∈ K, ∃ U ∈ f, ∃ W ∈ 𝓝 z, ∀ᶠ i in l,
      ∀ y ∈ U, ∀ z' ∈ K, z' ∈ W → P i y z') :
    ∃ U ∈ f, ∀ᶠ i in l, ∀ y ∈ U, ∀ z ∈ K, P i y z := by
  have hh : ∀ᶠ p in (l ×ˢ f) ×ˢ 𝓝ˢ K, p.2 ∈ K → P p.1.1 p.1.2 p.2 := by
    apply hK.mem_prod_nhdsSet_of_forall
    intro z hz
    obtain ⟨U, hU, W, hW, hP⟩ := h z hz
    filter_upwards [prod_mem_prod (prod_mem_prod hP hU) hW] with p hp hz'
    exact hp.1.1 _ hp.1.2 _ hz' hp.2
  obtain ⟨S, hS, W, hW, hs⟩ := mem_prod_iff.mp hh
  obtain ⟨T, hT, U, hU, ht⟩ := mem_prod_iff.mp hS
  refine ⟨U, hU, ?_⟩
  filter_upwards [hT] with i hi y hy z hz
  exact @hs ((i, y), z) ⟨ht ⟨hi, hy⟩, subset_of_mem_nhdsSet hW hz⟩ hz

lemma convexSlab {I : Set ℝ} (hI : Convex ℝ I) (R : ℝ) :
    Convex ℝ {p : V 4 | p 0 ∈ I ∧ rad (sp p) ≤ R} := by
  rintro p ⟨hp, hp'⟩ q ⟨hq, hq'⟩ s t hs ht h
  refine ⟨hI hp hq hs ht h, (rad_add_le (s • sp p) (t • sp q)).trans ?_⟩
  rw [rad_smul, rad_smul, abs_of_nonneg hs, abs_of_nonneg ht]
  exact convex_Iic R hp' hq' hs ht h

lemma chordal_iBox {T : ℝ} : Chordal g (iBox T) :=
  fun _ _ _ _ => ⟨univ, univ_mem, univ, univ_mem, fun _ hy _ hz _ _ _ =>
    (convexSlab (convex_Icc 0 (2 * T)) rim).segment_subset hy.2 hz.2⟩

private lemma rad_chord {y z : V 4} {c : ℝ}
    (hy : 0 < rad (sp y)) (hc : 0 < c)
    (h : 0 < dotProduct (sp y) (sp (c • (z - y)))) {s : V 4} (hs : s ∈ segment ℝ y z) :
    rad (sp y) ≤ rad (sp s) := by
  change 0 < dotProduct (sp y) (c • (sp z - sp y)) at h
  rw [dotProduct_smul, smul_eq_mul, mul_pos_iff_of_pos_left hc, dotProduct_sub,
    sub_pos] at h
  apply le_of_mul_le_mul_left _ hy
  rw [← sq, rad_sq]
  refine le_trans ?_ (dotProduct_le (sp y) (sp s))
  rcases hs with ⟨a, b, ha, hb, hab, rfl⟩
  change _ ≤ dotProduct (sp y) (a • sp y + b • sp z)
  rw [dotProduct_add, dotProduct_smul, dotProduct_smul]
  exact convex_Ici (dotProduct (sp y) (sp y)) self_mem_Ici
    (show dotProduct (sp y) (sp z) ∈ Ici _ from h.le) ha hb hab

lemma chordal_shell {I : Set ℝ} {r R : ℝ} (hI : Convex ℝ I) :
    let S := {p : V 4 | p 0 ∈ I ∧ rad (sp p) ∈ Icc r R}
    (0 < r → ∀ p ∈ S, rad (sp p) = r → ∀ v, (Lor.ofSlice g).time p v →
      0 < dotProduct (sp p) (sp v)) → Chordal g S := by
  intro S hin p hp v hv
  have hseg {y z : V 4} (hy : y ∈ S) (hz : z ∈ S)
      {s} (hs : s ∈ segment ℝ y z) (h : r ≤ rad (sp s)) : s ∈ S := by
    obtain ⟨hs', hs''⟩ := (convexSlab hI R).segment_subset
      ⟨hy.1, hy.2.2⟩ ⟨hz.1, hz.2.2⟩ hs
    exact ⟨hs', h, hs''⟩
  rcases le_or_gt r 0 with nonpos | pos
  · exact ⟨univ, univ_mem, univ, univ_mem, fun _ hy _ hz _ _ _ _ hs =>
      hseg hy.2 hz.2 hs (nonpos.trans (rad_nonneg _))⟩
  have hsp : Continuous (sp : V 4 → V 3) := (txCLE 3).symm.continuous.snd
  rcases hp.2.1.eq_or_lt with h | h
  · have hc : Continuous (fun q : V 4 × V 4 => dotProduct (sp q.1) (sp q.2)) :=
      (hsp.comp continuous_fst).dotProduct (hsp.comp continuous_snd)
    have hpos := hc.continuousAt (x := (p, v)) (Ioi_mem_nhds (hin pos p hp h.symm v hv))
    rw [nhds_prod_eq] at hpos
    obtain ⟨U, hU, W, hW, hw⟩ := mem_prod_iff.mp hpos
    refine ⟨U, hU, W, hW, ?_⟩
    intro y hy z hz c hc' hv' s hs
    have hr := hy.2.2.1
    exact hseg hy.2 hz.2 hs (hr.trans
      (rad_chord (pos.trans_le hr) hc' (@hw (y, c • (z - y)) ⟨hy.1, hv'⟩) hs))
  · have hn := (continuous_rad.comp hsp).continuousAt (x := p) (Ioi_mem_nhds h)
    obtain ⟨d, hd, hb⟩ := Metric.mem_nhds_iff.mp hn
    refine ⟨_, Metric.ball_mem_nhds p hd, univ, univ_mem, ?_⟩
    intro y hy z hz _ _ _ s hs
    exact hseg hy.2 hz.2 hs (le_of_lt (hb ((convex_ball p d).segment_subset hy.1 hz.1 hs)))

lemma Inflow.chordal {T : ℝ} (hin : Inflow g T) : Chordal g (eBox T) :=
  chordal_shell (convex_Icc _ _) fun _ => hin

private lemma add_tx (s t : ℝ) (x : V 3) : tx s 0 + tx t x = tx (s + t) x := by
  simpa only [txCLE_apply, Prod.fst_add, Prod.snd_add, zero_add] using
    ((txCLE 3).map_add (s, 0) (t, x)).symm

private lemma c_tx (t : ℝ) : Continuous (tx t : V 3 → V 4) :=
  (txCLE 3).continuous.comp (continuous_const.prodMk continuous_id)

private lemma map_i {T : ℝ} (hT : 0 ≤ T) (k : ℕ) :
    MapsTo (fun p => tx (k * T) 0 + p) (iBox T) iCoords := by
  intro p hp
  dsimp only
  rw [← tx_sp p, add_tx, tx_mem_iCoords]
  exact ⟨add_nonneg (mul_nonneg (Nat.cast_nonneg _) hT) hp.1.1, hp.2⟩

private lemma map_e {T : ℝ} (hT : 0 ≤ T) (k : ℕ) :
    MapsTo (fun p => tx (-(k * T)) 0 + p) (eBox T) eCoords := by
  intro p hp
  dsimp only
  rw [← tx_sp p, add_tx, tx_mem_eCoords]
  exact ⟨add_nonpos (neg_nonpos.mpr (mul_nonneg (Nat.cast_nonneg _) hT)) hp.1.2, hp.2⟩

private lemma time_cancel {c : ℝ} {v p : V 4} (hc : 0 < c)
    (h : (Lor.ofSlice g).time p (c • v)) :
    (Lor.ofSlice g).time p v := by
  rcases h with ⟨h, h'⟩
  rw [bil, Matrix.mulVec_smul, dotProduct_smul, smul_dotProduct, smul_eq_mul, smul_eq_mul] at h
  refine ⟨?_, (mul_pos_iff_of_pos_left hc).mp h'⟩
  exact lt_of_not_ge fun hv => h.not_ge (mul_nonneg hc.le (mul_nonneg hc.le hv))

theorem Shadows.lift [Lor.PathTheory] {Y : Set (V 4)}
    (h : Shadows l a X G g) (hc : Chordal g X)
    (hm : ∀ i, MapsTo (fun p => tx (a i) 0 + p) X Y)
    {p q : V 4} (hp : (Lor.ofSlice g).Chron X p q) :
    ∃ U ∈ 𝓝 p, ∃ W ∈ 𝓝 q, ∀ᶠ i in l, ∀ x ∈ U ∩ X, ∀ y ∈ W ∩ X,
      (Lor.ofSlice (G i)).Chron Y (tx (a i) 0 + x) (tx (a i) 0 + y) := by
  let P i x y := (Lor.ofSlice (G i)).Chron Y (tx (a i) 0 + x) (tx (a i) 0 + y)
  obtain ⟨U', hU', W', hW', ev⟩ := hp.stable_of_local (l := l) P
    (fun _ _ _ _ => Lor.Chron.trans) (by
      intro x hx v hv
      obtain ⟨U, hU, W, hW, hch⟩ := hc x hx v hv
      obtain ⟨U', hU', W', hW', hsh⟩ := h x hx v hv
      obtain ⟨r, hr, hb⟩ := Metric.mem_nhds_iff.mp (inter_mem hU hU')
      refine ⟨_, inter_mem_nhdsWithin _ (Metric.ball_mem_nhds x hr), _, inter_mem hW hW', ?_⟩
      filter_upwards [hsh] with i hi y hy z hz c hc' vc
      have seg := hch y ⟨(hb hy.2).1, hy.1⟩ z ⟨(hb hz.2).1, hz.1⟩ c hc' vc.1
      apply Lor.Chron.of_segment <;> rw [← segment_translate_image]
      · exact image_subset_iff.mpr (fun _ hs => hm i (seg hs))
      · rintro _ ⟨s, hs, rfl⟩
        rw [add_sub_add_left_eq_sub]
        have b := (convex_ball x r).segment_subset hy.2 hz.2 hs
        have hs' := hi s ⟨(hb b).2, seg hs⟩ (c • (z - y)) vc.2
        exact time_cancel hc' hs')
  obtain ⟨U, hU, hu⟩ := mem_nhdsWithin_iff_exists_mem_nhds_inter.mp hU'
  obtain ⟨W, hW, hw⟩ := mem_nhdsWithin_iff_exists_mem_nhds_inter.mp hW'
  refine ⟨U, hU, W, hW, ?_⟩
  filter_upwards [ev] with i hi x hx y hy
  exact hi x (hu hx) y (hw hy)

end Signal

variable [Lor.PathTheory]

/-- Signals at all sufficiently deep seams, robust in both endpoints. -/
theorem Beacon.transfer {gi ge : V 4 → Mat 4 4} {T : ℝ} {red : V 3}
    {target : Set (V 3)} (h : Beacon gi ge T red target) (hT : 0 < T)
    {z : V 3} (hz : z ∈ target) :
    ∃ U ∈ 𝓝 red, ∃ W ∈ 𝓝 z, ∀ᶠ k : ℕ in atTop,
      ∀ x ∈ U ∩ disk, ∀ y ∈ W ∩ annulus,
      Relay gi ge iCoords eCoords (tx ((k + 1 : ℝ) * T) x) (tx (-(k * T)) y) := by
  obtain ⟨gi₀, ge₀, hi, he, inflow, rel⟩ := h
  obtain ⟨t, a, ha, ipath, epath⟩ := rel z hz
  obtain ⟨U, hU, R, hR, evI⟩ := hi.lift chordal_iBox (map_i hT.le) ipath
  obtain ⟨S, hS, W, hW, evE⟩ := he.lift inflow.chordal (map_e hT.le) epath
  refine ⟨_, (c_tx T).continuousAt hU, _, (c_tx 0).continuousAt hW, ?_⟩
  filter_upwards [evI, evE] with k hI hE x hx y hy
  have m : tx T x ∈ iBox T :=
    ⟨⟨hT.le, by rw [tx_zero, two_mul]; exact le_add_of_nonneg_right hT.le⟩, by simpa using hx.2⟩
  have n : tx 0 y ∈ eBox T :=
    ⟨by simp [hT.le], by simpa using hy.2⟩
  refine ⟨k * T + t, a, ha, ?_, ?_⟩
  · simpa only [add_tx, add_mul, one_mul] using
      hI _ ⟨hx.1, m⟩ _ ⟨mem_of_mem_nhds hR, ipath.right_mem⟩
  · simpa only [add_tx, neg_add, add_zero] using
      hE _ ⟨mem_of_mem_nhds hS, epath.left_mem⟩ _ ⟨hy.1, n⟩

/-- All stopping points are served from some pin seam, uniformly robust
in the choice of emitting point on that seam. -/
theorem Stops.transfer {ge : ℕ → V 4 → Mat 4 4} {T : ℝ} {pin : V 3}
    (h : Stops ge T pin) (hT : 0 < T) :
    ∃ U ∈ 𝓝 pin, ∀ᶠ n in atTop, ∀ t ≤ 0, ∀ x, rad x = stop →
      ∃ k : ℕ, ∀ z ∈ U, (Lor.ofSlice (ge n)).Chron eCoords
        (tx (-(k * T)) z) (tx t x) := by
  obtain ⟨hpin, ge₀, he, inflow, path⟩ := h
  let K := Icc (-T) (0 : ℝ) ×ˢ {x : V 3 | rad x = stop}
  have hK : IsCompact K := isCompact_Icc.prod (isCompact_rad_eq stop)
  let l : Filter (ℕ × ℕ) := comap Prod.fst atTop
  let P (i : ℕ × ℕ) (z : V 3) (p : ℝ × V 3) :=
    (Lor.ofSlice (ge i.1)).Chron eCoords
      (tx (-(((i.2 + 2 : ℕ) : ℝ) * T)) z) (tx (-(i.2 * T) + p.1) p.2)
  -- First transfer on the last period of each window (emission one period earlier).
  have hh : ∃ U ∈ 𝓝 pin, ∀ᶠ i in l, ∀ z ∈ U, ∀ p ∈ K, P i z p := by
    apply bulk _ hK P
    rintro ⟨t, x⟩ ⟨ht, hx⟩
    obtain ⟨U, hU, W, hW, hlink⟩ :=
      he.lift inflow.chordal (fun i => map_e hT.le i.2) (path t ht x hx)
    refine ⟨_, inter_mem (mem_interior_iff_mem_nhds.mp hpin)
        ((c_tx _).continuousAt hU),
      _, (txCLE 3).continuous.continuousAt hW, ?_⟩
    filter_upwards [hlink] with i hi z hz p hp hw
    have m : tx (-(2 * T)) z ∈ eBox T := ⟨by simp [hT.le], by simpa using hz.1⟩
    have n := (path p.1 hp.1 p.2 hp.2).right_mem
    simpa only [P, txCLE_apply, add_tx, Nat.cast_add, Nat.cast_ofNat, add_mul, neg_add] using
      hi _ ⟨hz.2, m⟩ _ ⟨hw, n⟩
  -- Then cover all times through the fold by such periods.
  obtain ⟨U, hU, A, hA, hsub⟩ := hh
  refine ⟨_, hU, ?_⟩
  filter_upwards [hA] with n hn t ht x hx
  let k := ⌊(-t) / T⌋₊
  have lo : k * T ≤ -t := (le_div_iff₀ hT).mp
    (Nat.floor_le (div_nonneg (neg_nonneg.mpr ht) hT.le))
  have hi : -t < ((k : ℝ) + 1) * T := (div_lt_iff₀ hT).mp (Nat.lt_floor_add_one _)
  have hp : (k * T + t, x) ∈ K :=
    ⟨show k * T + t ∈ Icc (-T) 0 from ⟨by linarith only [hi], by linarith only [lo]⟩, hx⟩
  refine ⟨k + 2, fun z hz => ?_⟩
  simpa [P] using @hsub (n, k) hn z hz _ hp

end

open Set Filter
open scoped Topology

/-! ## Communication in a workspace -/

namespace Workspace

variable (w : Workspace)

/-- Each designated point receives a message (timelike signal followed by
a causal continuation) from all sufficiently deep emitters. -/
def Broadcast (T : ℝ) (red : V 3) (H : Set w.N) : Prop :=
  ∀ p ∈ H, ∃ U ∈ 𝓝 red, ∀ᶠ k : ℕ in atTop, ∃ q, w.h.Causal w.W q p ∧
    ∀ x ∈ U ∩ disk, w.h.Chron w.W (w.ic.symm (tx ((k + 1 : ℝ) * T) x)) q

end Workspace

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.World
