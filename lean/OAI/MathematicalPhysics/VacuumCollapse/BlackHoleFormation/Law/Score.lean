module
public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Law.SourceRecording
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.GreatCircle
import Mathlib.Analysis.Real.Cardinality

/-!
# In the safe basin

Almost every address — indeed all but countably many — enters the
disk basin after a finite number of beats. We can work in that basin
even if entry is very late. In particular:

* an address chart still gives a good target chart, and the cost law
  applies there;
* nearby labels have long-term shadowing partners separated already
  at the fold.

To restrict further to finitely many patches and then gain stability
under varying the core, we only need that this basin is open and dense.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Law.Score

set_option autoImplicit false

public section
noncomputable section

open SmoothBranching

open Filter Set SmoothBranching.Graph
open scoped Topology ContDiff Matrix.Norms.Elementwise
open SmoothBranching.ADS.Star (Core)

open Stat

local notation "G" => (Set.ofPred (fun x : V 3 => rad x = 1))

variable (s : Score) (Ω : Set (V 2)) (c : Core)

@[expose] def zone : Set (V 3) :=
  {x | 0 < x 2} ∩ read s.d ⁻¹' Ω

@[expose] def safe : Set (V 3) :=
  {x | ∃ j, c.h.flow (s.beat j, x) ∈ s.zone Ω}

variable {s Ω c} {j : ℕ} {x : V 3}

theorem zone_open (hg : s.target.Geometry Ω) : IsOpen (s.zone Ω) :=
  (isOpen_lt continuous_const (continuous_apply _)).inter
    (hg.opened.preimage (scan s.d).continuous)

namespace Plays

private def Reached (s : Score) (Ω : Set (V 2)) (c : Core) (j : ℕ) (x : V 3) : Prop :=
  s.Patch c j x ∧ s.point c j x ∈ Ω

variable (h : s.Plays c) (hg : s.target.Geometry Ω)
include h hg

private lemma reached_iff (hx : rad x = 1) :
    Reached s Ω c j x ↔ c.h.flow (s.beat j, x) ∈ s.zone Ω := by
  rw [← h.market.trace_zero _ hx, ← pitch]
  constructor
  · exact fun hr => ⟨(Disk.high_pos h.d).trans_le hr.1.2, hr.2⟩
  rintro ⟨ha,hb⟩
  have high := Disk.north_high h.d (hg.subset hb)
  rw [Disk.north_read h.d (h.rad_pitch j hx) ha.le] at high
  exact ⟨⟨hx, high⟩, hb⟩

private lemma near (hx : Reached s Ω c j x) :
    ∀ᶠ y in 𝓝[G] x, Reached s Ω c j y := by
  have hc := (h.market.horizon.cd_flow (h.nonpos j) hx.1.1).continuousAt
  have hev := (hc.tendsto.comp (tendsto_const_nhds.prodMk_nhds
    (tendsto_id.mono_left (show 𝓝[G] x ≤ 𝓝 x from nhdsWithin_le_nhds)))).eventually
    ((zone_open hg).mem_nhds ((h.reached_iff hg hx.1.1).mp hx))
  filter_upwards [self_mem_nhdsWithin, hev] with y hy he using (h.reached_iff hg hy).mpr he

private lemma open_map (hx : Reached s Ω c j x) :
    map (s.point c j) (𝓝[G] x) = 𝓝 (s.point c j x) := by
  apply le_antisymm ((h.cd_point j hx.1.1).continuousAt.tendsto.mono_left nhdsWithin_le_nhds)
  have hb := (h.cd_back j (hg.subset hx.2)).continuousAt.tendsto
  rw [h.left hx.1] at hb
  have hm := (show ∀ᶠ y in 𝓝 (s.point c j x), y ∈ Ω from hg.opened.mem_nhds hx.2).mono
    (fun _ hy => h.right j (hg.subset hy))
  have ht : Tendsto (s.back c j) (𝓝 (s.point c j x)) (𝓝[G] x) :=
    tendsto_nhdsWithin_iff.mpr ⟨hb, hm.mono (fun _ he => he.1.1)⟩
  intro U hU
  filter_upwards [ht hU, hm] with y hy he
  exact he.2 ▸ (show s.point c j (s.back c j y) ∈ U from hy)

omit hg in
private lemma bounds {D : Set Plane} {z : Plane → V 3} (hA : Address D z) (j : ℕ) : ∃ C > 0,
    ∀ u ∈ D, Patch s c j (z u) → ∀ v ∈ D, Patch s c j (z v) →
    dist (s.point c j (z u)) (s.point c j (z v)) ≤ C * dist u v ∧
    dist u v ≤ C * dist (s.point c j (z u)) (s.point c j (z v)) := by
  obtain ⟨F,hF⟩ := compact_lip (isCompact_rad_eq _) (fun _ => h.cd_point j)
  obtain ⟨B,hB⟩ := compact_lip compact_disk (fun _ => h.cd_back j)
  obtain ⟨C,hC,hL⟩ := hA.bounds
  refine ⟨max 1 (max (F*C) (C*B)), lt_max_of_lt_left zero_lt_one, ?_⟩
  intro u hu hpu v hv hpv
  obtain ⟨hf,hb⟩ := hL u hu v hv
  constructor
  · refine (hF.dist_le_mul _ hpu.1 _ hpv.1).trans
      ((mul_le_mul_of_nonneg_left hf F.2).trans ?_)
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right
      ((le_max_left ..).trans (le_max_right ..)) dist_nonneg
  · have hbb := hB.dist_le_mul _ (h.mem_disk hpu) _ (h.mem_disk hpv)
    rw [h.left hpu, h.left hpv] at hbb
    refine hb.trans ((mul_le_mul_of_nonneg_left hbb hC.le).trans ?_)
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right
      ((le_max_right ..).trans (le_max_right ..)) dist_nonneg

variable [SpeedAPI]

private lemma enters_seam (hx : rad x = 1) (hx' : x ∈ s.safe Ω c) :
    ∃ m, Reached s Ω c (m*s.k) x := by
  obtain ⟨j, hj⟩ := hx'
  obtain ⟨ha,hb⟩ := (h.reached_iff hg hx).mpr hj
  obtain ⟨n,hn⟩ := Nat.exists_eq_add_of_le (Nat.le_mul_of_pos_right j h.k)
  refine ⟨j, hn.symm ▸ ⟨h.stays_in ha n, ?_⟩⟩
  rw [← h.orbit ha n]
  clear hn
  induction n with
  | zero => exact hb
  | succ n ih => exact hg.maps _ (h.follows j).toSuitable n ih

lemma fits {D z} (hA : Address D z) (hs : MapsTo z D (s.safe Ω c)) :
    s.target.Fits Ω s.model s.k s.tune.β D (fun y => bill c (z y)) := by
  intro y hy
  obtain ⟨m,hp⟩ := h.enters_seam hg (hA.rad y hy) (hs hy)
  obtain ⟨C,hC,hL⟩ := h.bounds hA (m*s.k)
  let j := m*s.k
  refine ⟨_, s.point c j ∘ z, _, {u ∈ D | Reached s Ω c j (z u)}, ?_,
    h.follows j, hC, (fun _ hu _ hv => hL _ hu.1 hu.2.1 _ hv.1 hv.2.1),
    (h.cd_point j (hA.rad y hy)).comp _ (hA.cd y hy), ?_,
    (fun _ hu => hu.2.2), ?_⟩
  · apply inter_mem (hA.isOpen.mem_nhds hy)
    have hn := h.near hg hp
    rw [← hA.nhds y hy] at hn
    exact hn
  · rw [← map_map, hA.nhds y hy]
    exact h.open_map hg hp
  · intro u hu
    exact h.bounded_error hu.2.1

private lemma countable : (G \ s.safe Ω c).Countable := by
  let W j := {y | y ∈ disk ∧ ∀ n, ((s.actual c).drop j).orbit n y ∉ Ω}
  have hw (j) : (W j).Finite := hg.enters _ (h.follows j).toSuitable
  apply (h.unique_stuck.countable.union
    (countable_iUnion (fun j => (hw j).countable.image (s.back c j)))).mono
  rintro x ⟨hx,hno⟩
  by_cases hx' : x ∈ s.stuck c
  · exact Or.inl hx'
  obtain ⟨j,hj⟩ := h.enters hx hx'
  have ha : s.Patch c j x := ⟨hx,hj.le⟩
  refine Or.inr (mem_iUnion.mpr ⟨j, _, ⟨h.mem_disk ha, fun n hn => ?_⟩, h.left ha⟩)
  rw [h.orbit ha n] at hn
  exact hno ⟨_, (h.reached_iff hg hx).mp ⟨h.stays_in ha n, hn⟩⟩

lemma dense : G ⊆ closure (G ∩ s.safe Ω c) := by
  intro x hx
  refine mem_closure_iff_nhds.mpr fun U hU => ?_
  obtain ⟨a, ha, _⟩ := GreatCircle.through (by decide : 2 ≤ 3) hx hx
  have v : ∀ᶠ t in 𝓝 0, a.pos t ∈ U ∧ t < Real.pi :=
    ((a.hasDerivAt_pos 0).continuousAt.eventually (ha.symm ▸ hU)).and
      (gt_mem_nhds Real.pi_pos)
  obtain ⟨r, hr, near⟩ := Metric.eventually_nhds_iff.mp v
  by_contra hempty
  have : (Ioo 0 r).Countable := by
    apply ((h.countable hg).image (fun y => Real.arccos (y ⬝ᵥ x))).mono
    rintro t ⟨ht, ht'⟩
    obtain ⟨hm, hp⟩ := near (show dist t 0 < r by rwa [Real.dist_eq, sub_zero, abs_of_pos ht])
    refine ⟨a.pos t, ⟨a.rad_pos _, fun hs => hempty ⟨_, hm, a.rad_pos _, hs⟩⟩, ?_⟩
    dsimp only
    rw [← ha, a.pos_dot, sub_zero, Real.arccos_cos ht.le hp.le]
  exact (not_le.mpr hr) (Cardinal.Real.Ioo_countable_iff.mp this)

/-! ## Shadowing partners -/

omit hg in
/-- Bridge from seams past entry to any given time with a common
Lipschitz constant. -/
private lemma bridge (m : ℕ) :
    ∃ C > 0, ∀ t ≤ 0, ∃ n ≥ m, ∀ x ∈ G, ∀ y ∈ G,
      dist (traceAngle c (seam c n) t x) (traceAngle c (seam c n) t y) ≤ C * dist x y := by
  let f (p : ℝ × V 3) := traceAngle c (seam c m) p.1 p.2
  obtain ⟨B,hB⟩ : ∃ B, LipschitzOnWith B f (Icc (seam c m) 0 ×ˢ G) :=
    compact_lip (isCompact_Icc.prod (isCompact_rad_eq _)) fun p hp =>
      ((h.market.trace_cd (h.market.seam_nonpos m) hp.1.2 hp.2).of_le (by decide)).comp p
        (contDiffAt_const.prodMk contDiffAt_id)
  obtain ⟨C,hC,hL⟩ := h.uniform
  refine ⟨max C B, lt_max_of_lt_left hC, fun t ht => ?_⟩
  rcases le_total (seam c m) t with hm | hm
  · refine ⟨m, le_rfl, fun x hx y hy => ?_⟩
    have ha := hB.dist_le_mul (t,x) ⟨⟨hm,ht⟩,hx⟩ (t,y) ⟨⟨hm,ht⟩,hy⟩
    rw [Prod.dist_eq, dist_self, max_eq_right dist_nonneg] at ha
    exact ha.trans (mul_le_mul_of_nonneg_right (le_max_right ..) dist_nonneg)
  let n := ⌊-t / c.T⌋₊
  refine ⟨n, Nat.le_floor ((le_div_iff₀ h.market.pos).mpr ?_), ?_⟩
  · exact le_neg.mpr hm
  have hw : t ∈ Icc (seam c (n+1)) (seam c n) := by
    have hb : (n : ℝ) ≤ -t / c.T := Nat.floor_le
      (div_nonneg (neg_nonneg.mpr ht) h.market.pos.le)
    have ha : -t / c.T < (n : ℝ)+1 := Nat.lt_floor_add_one _
    rw [le_div_iff₀ h.market.pos] at hb
    rw [div_lt_iff₀ h.market.pos] at ha
    rw [seam, seam, Nat.cast_add, Nat.cast_one]
    constructor <;> linarith only [ha,hb]
  exact fun x hx y hy => (hL n t hw x y hx hy).1.trans
    (mul_le_mul_of_nonneg_right (le_max_left ..) dist_nonneg)

omit hg in
private lemma close (m : ℕ) {ε : ℝ} (hε : 0 < ε) :
    let j := m*s.k
    let d := (s.actual c).drop j
    ∃ δ > 0, ∀ x y, s.Patch c j x → s.Patch c j y →
      (∀ n, dist (d.orbit n (s.point c j x)) (d.orbit n (s.point c j y)) < δ) →
      ∀ t ≤ 0, dist (c.h.flow (t,x)) (c.h.flow (t,y)) < ε := by
  intro j _
  obtain ⟨C,hC,hL⟩ := h.bridge m
  have hn := compact_disk.uniformContinuousOn_of_continuous
    (fun _ hx => (Disk.cd h.d hx).continuousAt.continuousWithinAt)
  obtain ⟨δ,hδ,hδ'⟩ := Metric.uniformContinuousOn_iff.mp hn _ (div_pos hε hC)
  refine ⟨δ,hδ,fun x y hx hy he t ht => ?_⟩
  obtain ⟨n, hn, hL⟩ := hL t ht
  obtain ⟨i, hi⟩ := Nat.exists_eq_add_of_le (show j ≤ n*s.k from Nat.mul_le_mul_right s.k hn)
  specialize he i
  rw [h.orbit hx, h.orbit hy] at he
  have hx' := h.stays_in hx i
  have hy' := h.stays_in hy i
  have hp := hδ' _ (h.mem_disk hx') _ (h.mem_disk hy') he
  rw [h.reads hx', h.reads hy', ← hi, lt_div_iff₀' hC] at hp
  have hh := (hL _ (h.rad_pitch _ hx.1) _ (h.rad_pitch _ hy.1)).trans_lt hp
  have hq := h.market.seam_nonpos n
  rwa [pitch, pitch, h.beat_seam, h.market.trace_comp le_rfl hq _ hx.1,
    h.market.trace_comp le_rfl hq _ hy.1, h.market.trace_zero _ hx.1, h.market.trace_zero _ hy.1]
    at hh

lemma partners {z} (hz : rad z = 1) (hz' : z ∈ s.safe Ω c) : Partners c z := by
  intro ε hε
  obtain ⟨m, hp⟩ := h.enters_seam hg hz hz'
  obtain ⟨η,hη,hη'⟩ := h.close m hε
  obtain ⟨δ,hδ,hδ'⟩ := hg.partners _ hη
  obtain ⟨d,hd,hd'⟩ := Metric.continuousAt_iff.mp
    (h.cd_point (m*s.k) hz).continuousAt _ (half_pos hδ)
  refine ⟨d/2, half_pos hd, ?_⟩
  filter_upwards [h.near hg hp,
    mem_nhdsWithin_of_mem_nhds (Metric.ball_mem_nhds z hd)] with x hx hxd
  obtain ⟨y,hy,hxy,horb⟩ := hδ' _ (h.follows (m*s.k)).toSuitable _ hx.2
  obtain ⟨hy', e⟩ := h.right (m*s.k) hy
  refine ⟨_, hy'.1, ?_, hη' _ _ hx.1 hy' (by rw [e]; exact horb)⟩
  by_contra! hsmall
  have hnear := hd' (hsmall.trans_lt (half_lt_self hd))
  rw [e, dist_comm] at hnear
  exact (not_lt_of_ge hxy.le)
    ((dist_triangle _ _ _).trans_lt ((add_lt_add (hd' hxd) hnear).trans_eq (add_halves _)))

end Plays

end
end

end OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Law.Score
