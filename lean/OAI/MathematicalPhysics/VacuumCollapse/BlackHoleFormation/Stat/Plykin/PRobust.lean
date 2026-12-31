module

public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Stat.Plykin.PCover

/-!
# Robustness of the target disk dynamics

From the nominal properties of a disk target (`Ready`) we get robust
versions (`Stable`). The umbrella result is `robust`. Ingredients
include control of non-entrants and lifting perturbed turns through
the projection.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Stat.Plykin

set_option autoImplicit false
noncomputable section

open Set Filter Topology
open scoped ContDiff
open scoped SmoothBranching.FastInstances SmoothBranching.FastInstances.Normed

open SmoothBranching
open Plane

section Stable
/-!
## Stable interface

Control of turns and their lifts, to be achieved for a sufficiently
small tolerance. Also a few handy definitions and lemmas.
-/

@[expose] public section

structure Allowed (t : Turn DiskPt) (ε : ℝ) (s : Turn DiskPt) : Prop where
  regular : s.Regular 1 0
  near : ∃ a, s.Near t ε a

/-- Points in the disk avoiding the given set forever. -/
def avoids (d : Drive DiskPt) (W : Set DiskPt) : Set DiskPt :=
  {x | x ∈ disk ∧ ∀ n, d.orbit n x ∉ W}

structure Stable (t : Turn DiskPt) (ε : ℝ) (τ : Trap) (Q : Pt → DiskPt)
    (lift : Turn DiskPt → Turn Pt) : Prop where
  repeated : Repeated Q
  regularQ : ∀ p ∈ closure τ.S, Regular ∞ Q p
  inside : ∀ p ∈ τ.S, Q p ∈ disk
  inward : ∀ {s}, Allowed t ε s → ∀ x ∈ disk, rad (s.go x) ≤ 1/2
  finite : ∀ d : Drive DiskPt, (∀ n, Allowed t ε (d n)) → (avoids d (Q '' τ.S)).Finite
  semiconj : ∀ {s}, Allowed t ε s → ∀ p ∈ τ.S, Q ((lift s).go p) = s.go (Q p)
  cost : ∀ s p, (lift s).cost p = s.cost (Q p)
  fits : ∀ {s}, Allowed t ε s → Fits τ (lift s)
  model : ∀ {s}, Allowed t ε s → s.Regular 2 1 →
    ∃ C, ∀ C' ≥ C, ModelTurn τ (lift s) C'
  compare : ∃ C : ℝ, 1 ≤ C ∧
    ∀ {s v}, Allowed t ε s → Allowed t ε v →
      ∀ {ν}, s.Near v ν 0 → CloseTurn τ (lift s) (lift v) (C * ν)

end

lemma compact_disk : IsCompact disk := isCompact_rad_le _

abbrev Jet (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] := E × (E →L[ℝ] E)

section
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

def jet (f : E → E) (x : E) : Jet E := (f x, fderiv ℝ f x)

lemma jet_dist {f g : E → E} {x : E} {c : ℝ} :
    dist (jet f x) (jet g x) ≤ c ↔
      dist (f x) (g x) ≤ c ∧ ‖fderiv ℝ f x - fderiv ℝ g x‖ ≤ c := by
  rw [← dist_eq_norm]
  exact max_le_iff

lemma Good.continuous_jet {f : E → E} (h : Good f) : Continuous (jet f) :=
  h.smooth.continuous.prodMk (h.smooth.continuous_fderiv (by simp))

end

variable {t s : Turn DiskPt} {ε : ℝ}

lemma near_jet {a : ℝ} (h : s.Near t ε a) {x} (hx : x ∈ disk) :
    dist (jet s.go x) (jet t.go x) ≤ ε :=
  jet_dist.mpr ⟨h.map _ hx, h.deriv _ hx⟩

lemma Allowed.jet_le (h : Allowed t ε s) {x} (hx : x ∈ disk) :
    dist (jet s.go x) (jet t.go x) ≤ ε :=
  let ⟨_, h'⟩ := h.near; near_jet h' hx

lemma Allowed.diff (h : Allowed t ε s) {x} (hx : x ∈ disk) :
    DifferentiableAt ℝ s.go x :=
  (h.regular.smooth x hx).differentiableAt one_ne_zero

lemma compact_lip {X Y : Type}
    [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {K : Set X} (hk : IsCompact K) {f : X → Y} (hf : ∀ x ∈ K, ContDiffAt ℝ 1 f x) :
    ∃ C, LipschitzOnWith C f K := by
  apply LocallyLipschitzOn.exists_lipschitzOnWith_of_compact hk
  intro x hx
  obtain ⟨C, U, hu, hl⟩ := (hf x hx).exists_lipschitzOnWith
  exact ⟨C, U, mem_nhdsWithin_of_mem_nhds hu, hl⟩

end Stable

section Estimates
/-!
## Lipschitz estimates

Uniformities for periodic functions and regular points.
-/

variable {S : Set Pt}

lemma pair (hs : Repeats S) {p v} (hp : p ∈ S) (hv : v ∈ S) :
    ∃ x ∈ cell ∩ S, ∃ y ∈ S, ∃ l ∈ grid, x+l = p ∧ y+l = v := by
  obtain ⟨x, hx, l, hl, rfl⟩ := hs.reduce hp
  exact ⟨x, hx, _, hs _ (grid.neg_mem hl) hv, l, hl, rfl, neg_add_cancel_right ..⟩

variable {X Y : Type}
  [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y]

/-- Bounds and Lipschitz estimate on a periodic set from C¹ at its closure. -/
lemma Repeated.bounds {f : Pt → Y} (hf : Repeated f) (hs : Repeats S)
    (h : ∀ p ∈ closure S, ContDiffAt ℝ 1 f p) :
    ∃ B : ℝ, ∀ C ≥ B,
      (∀ p ∈ S, ‖f p‖ ≤ C) ∧
      ∀ p ∈ S, ∀ v ∈ S, dist (f p) (f v) ≤ C * dist p v := by
  have hi := hf.compact_image hs.closure isClosed_closure
    (fun p hp ↦ (h p hp).continuousAt.continuousWithinAt)
  obtain ⟨A, hA⟩ := hi.exists_bound_of_continuousOn continuousOn_id
  have ha {p} (hp : p ∈ S) : ‖f p‖ ≤ A := hA _ ⟨p, subset_closure hp, rfl⟩
  obtain ⟨L, hL⟩ := compact_lip
    ((compact_cell.cthickening (r := 1)).inter_right isClosed_closure)
    (fun p hp ↦ h p hp.2)
  refine ⟨max (max A (A+A)) L, fun C hC ↦ ?_⟩
  rw [ge_iff_le, max_le_iff, max_le_iff] at hC
  refine ⟨fun _ hp ↦ (ha hp).trans hC.1.1, fun p hp v hv ↦ ?_⟩
  rcases le_total 1 (dist p v) with hd|hd
  · exact (dist_le_norm_add_norm ..).trans ((add_le_add (ha hp) (ha hv)).trans
      (hC.1.2.trans (le_mul_of_one_le_right (L.coe_nonneg.trans hC.2) hd)))
  · obtain ⟨x, hx, y, hy, l, hl, rfl, rfl⟩ := pair hs hp hv
    rw [hf x l hl, hf y l hl]
    rw [dist_add_right] at hd ⊢
    have hc := Metric.closedBall_subset_cthickening hx.1 1
    exact (hL.dist_le_mul x
      ⟨hc (Metric.mem_closedBall_self zero_le_one), subset_closure hx.2⟩ y
      ⟨hc ((dist_comm ..).trans_le hd), subset_closure hy⟩).trans
        (mul_le_mul_of_nonneg_right hC.2 dist_nonneg)

public lemma Regular.bilip [CompleteSpace X] {f : X → Y} {z} (h : Regular 1 f z) :
    ∃ C : ℝ, 0 < C ∧ ∃ U ∈ 𝓝 z, ∀ x ∈ U, ∀ y ∈ U,
      dist (f x) (f y) ≤ C * dist x y ∧ dist x y ≤ C * dist (f x) (f y) := by
  obtain ⟨j, hj, _, hl, _⟩ := h.inverse
  obtain ⟨a, U, hu, ha⟩ := h.smooth.exists_lipschitzOnWith
  obtain ⟨b, V, hv, hb⟩ := hj.smooth.exists_lipschitzOnWith
  obtain ⟨C, hC⟩ := exists_gt (max (a:ℝ) b)
  obtain ⟨hca, hcb⟩ := max_lt_iff.mp hC
  refine ⟨C, a.coe_nonneg.trans_lt hca, _, inter_mem hu (inter_mem (h.cont hv) hl),
    fun x hx y hy ↦ ⟨(ha.dist_le_mul x hx.1 y hy.1).trans
      (mul_le_mul_of_nonneg_right hca.le dist_nonneg), ?_⟩⟩
  have hxy := hb.dist_le_mul (f x) hx.2.1 (f y) hy.2.1
  rw [show j (f x) = x from hx.2.2, show j (f y) = y from hy.2.2] at hxy
  exact hxy.trans (mul_le_mul_of_nonneg_right hcb.le dist_nonneg)

/-- Uniform control in both directions for nearby pairs.
In use u will be a single parameter taken very small and positive. -/
public lemma Repeated.local_pair {f : Pt → Y} (hf : Repeated f) (hs : Repeats S)
    (h : ∀ p ∈ closure S, Regular ∞ f p) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ u in 𝓝 (0:ℝ), ∀ p ∈ S, ∀ v ∈ S, dist p v ≤ u →
      dist (f p) (f v) < ε ∧ u * dist p v ≤ dist (f p) (f v) := by
  let P u x := ∀ y, dist x y ≤ u →
    dist (f x) (f y) < ε ∧ u * dist x y ≤ dist (f x) (f y)
  have ht : ∀ᶠ u in 𝓝 (0:ℝ), ∀ x ∈ cell ∩ closure S, P u x := by
    apply tube (compact_cell.inter_right isClosed_closure)
    intro z hz
    obtain ⟨C, hC, U, hu, hb⟩ := (h z hz.2).to_one.bilip
    obtain ⟨a, ha, hu'⟩ := Metric.mem_nhds_iff.mp hu
    have ht : Tendsto (fun w ↦ w.1 + dist w.2 z) (𝓝 ((0:ℝ), z)) (𝓝 0) := by
      exact (continuous_fst.add (continuous_snd.dist continuous_const)).tendsto' _ _ (by simp)
    filter_upwards [ht.eventually (eventually_lt_nhds ha),
      continuousAt_fst.eventually (eventually_lt_nhds (div_pos he hC)),
      continuousAt_fst.eventually (eventually_le_nhds (inv_pos.mpr hC)),
      continuousAt_snd.eventually (eventually_mem_set.mpr hu)]
      with w hw he hsmall hx y hy
    have hd : dist y z < a := (dist_triangle_left y z w.2).trans_lt
      ((add_le_add_left hy _).trans_lt hw)
    obtain ⟨h₁, h₂⟩ := hb _ hx y (hu' hd)
    exact ⟨h₁.trans_lt ((lt_div_iff₀' hC).mp (hy.trans_lt he)),
      (mul_le_mul_of_nonneg_right hsmall dist_nonneg).trans ((inv_mul_le_iff₀ hC).mpr h₂)⟩
  filter_upwards [ht] with u hu p hp v hv
  obtain ⟨x, hx, y, _, l, hl, rfl, rfl⟩ := pair hs hp hv
  rw [hf x l hl, hf y l hl, dist_add_right]
  exact hu x ⟨hx.1, subset_closure hx.2⟩ y

end Estimates

section Survive
/-!
## Almost-global attraction, robust for nonstationary drives

For sufficiently small tolerance:

* Inwardness persists.
* Points avoiding the trap forever are finite.

For the latter, the nominal exceptional set is finite and expanding; let
`a` be positive and smaller than the distances between its points.
We show that two non-entrants at distance ≤ a gain at least a factor
two in distance in one step but still have distance ≤ a. The proof is
by compactness: at zero perturbation they'd have to be the same exceptional
point in the expanding region.

This reasoning iterates on dropping turns, so distinct non-entrants
must have distance > a from the start.
-/

variable {S : Set Pt} {F : Pt → Pt} {Q : Pt → DiskPt} {t : Turn DiskPt}

lemma Ready.inwardAlike (h : Ready S F Q t) :
    ∀ᶠ ε in 𝓝 (0:ℝ), ∀ s, Allowed t ε s → ∀ x ∈ disk, rad (s.go x) ≤ 1/2 := by
  obtain ⟨b, hb, hb'⟩ := (compact_disk.image h.goodG.smooth.continuous)
    |>.exists_cthickening_subset_open (isOpen_lt continuous_rad continuous_const)
      (image_subset_iff.mpr (fun x hx ↦ (h.inward x hx).trans_lt
        (by norm_num : _ < (1:ℝ)/2)))
  filter_upwards [ge_mem_nhds hb] with ε hε s hs x hx
  exact le_of_lt (hb' (Metric.closedBall_subset_cthickening (mem_image_of_mem _ hx) b
    ((jet_dist.mp (hs.jet_le hx)).1.trans hε)))

lemma stretch (h : Ready S F Q t) {z} (hz : z ∈ disk) (hx : Expands t.go z) :
    ∃ U ∈ 𝓝 z, ∀ {ε}, ε ≤ 1 → ∀ {s}, Allowed t ε s →
      ∀ x ∈ U, ∀ y ∈ U, 2 * dist x y ≤ dist (s.go x) (s.go y) := by
  obtain ⟨hfix, a, ha, hd⟩ := hx
  let L := a • ContinuousLinearMap.id ℝ DiskPt
  have dm : disk ∈ 𝓝 z := continuous_rad.continuousAt
    (ge_mem_nhds (show rad z < 1 from hfix ▸ (h.inward z hz).trans_lt (by norm_num)))
  have dv : (fderiv ℝ t.go) ⁻¹' Metric.closedBall L 1 ∈ 𝓝 z :=
    h.goodG.continuous_jet.snd.continuousAt (by
      change _ ∈ 𝓝 (fderiv ℝ t.go z)
      rw [hd.fderiv]
      exact Metric.closedBall_mem_nhds _ one_pos)
  obtain ⟨b, hb, hb'⟩ := Metric.mem_nhds_iff.mp (inter_mem dm dv)
  refine ⟨_, Metric.ball_mem_nhds _ hb, fun {_} hε {s} hs x hx y hy ↦ ?_⟩
  obtain ⟨_, hn⟩ := hs.near
  have bd (v) (hv : v ∈ Metric.ball z b) : ‖fderiv ℝ s.go v - L‖ ≤ 2 := by
    rw [show (2:ℝ) = 1+1 by norm_num, ← dist_eq_norm]
    exact (dist_triangle _ (fderiv ℝ t.go v) _).trans (add_le_add
      ((dist_eq_norm ..).trans_le ((hn.deriv v (hb' hv).1).trans hε)) (hb' hv).2)
  have hdiff := (convex_ball z b).norm_image_sub_le_of_norm_hasFDerivWithin_le'
    (fun _ hv ↦ (hs.diff (hb' hv).1).hasFDerivAt.hasFDerivWithinAt) bd hy hx
  rw [norm_sub_rev] at hdiff
  have hn := (norm_sub_norm_le ..).trans hdiff
  change ‖a • (x-y)‖ - _ ≤ _ at hn
  rw [norm_smul, Real.norm_eq_abs] at hn
  rw [dist_eq_norm, dist_eq_norm]
  linarith only [hn, mul_le_mul_of_nonneg_right (ha.trans (le_abs_self _)) (norm_nonneg (x-y))]

abbrev Pair := DiskPt × DiskPt
def span (p : Pair) := dist p.1 p.2
def advance (s : Turn DiskPt) (p : Pair) : Pair := (s.go p.1, s.go p.2)

/-- A close pair of non-entrants steps into another close pair, while doubling. -/
lemma doubles (h : Ready S F Q t) {a : ℝ} (ha : 0 < a)
    (sep : ∀ x ∈ nonentrants t.go (Q '' S), ∀ y ∈ nonentrants t.go (Q '' S),
      dist x y ≤ a → x = y) :
    let bad := disk \ (Q '' S)
    ∀ᶠ ε in 𝓝 (0:ℝ), ∀ p : ℕ → Pair, (∀ n, p n ∈ bad ×ˢ bad) → span (p 0) ≤ a →
      ∀ d : Drive DiskPt, (∀ n, Allowed t ε (d n)) → (∀ n, p (n+1) = advance (d n) (p n)) →
        span (p 1) ≤ a ∧ 2 * span (p 0) ≤ span (p 1) := by
  intro bad
  let K := {p : ℕ → Pair | ∀ n, p n ∈ bad ×ˢ bad} ∩ {p | span (p 0) ≤ a}
  have hg : Continuous span := continuous_fst.dist continuous_snd
  have hb : IsCompact bad := compact_disk.diff (h.image_open h.opened Subset.rfl)
  have hK : IsCompact K := (isCompact_pi_infinite (fun _ : ℕ ↦ hb.prod hb)).inter_right
    (isClosed_le (hg.comp (continuous_apply 0)) continuous_const)

  let P (ε : ℝ) (p : ℕ → Pair) := p ∈ K →
    ∀ d : Drive DiskPt, (∀ n, Allowed t ε (d n)) → (∀ n, p (n+1) = advance (d n) (p n)) →
      span (p 1) ≤ a ∧ 2 * span (p 0) ≤ span (p 1)
  refine (tube hK (x := (0:ℝ)) (P := P) ?_).mono
    (fun _ ht p hb hg ↦ ht p ⟨hb, hg⟩ ⟨hb, hg⟩)
  intro p hp
  have ht (n : ℕ) : Tendsto (fun z ↦ z.2 n) (𝓝 ((0:ℝ), p)) (𝓝 (p n)) :=
    ((continuous_apply n).comp continuous_snd).continuousAt
  have hε : Tendsto Prod.fst (𝓝 ((0:ℝ), p)) (𝓝 0) := continuous_fst.continuousAt
  by_cases he : ∀ n, p (n+1) = advance t (p n)
  · have pit (n) : p n = (t.go^[n] (p 0).1, t.go^[n] (p 0).2) := by
      induction n with
      | zero => rfl
      | succ n ih =>
        rw [he, Function.iterate_succ_apply', Function.iterate_succ_apply']
        exact congrArg _ ih
    have hb' (n) := pit n ▸ hp.1 n
    have hx : (p 0).1 ∈ nonentrants t.go (Q '' S) := fun n ↦ (hb' n).1.2
    have heq := sep _ hx (p 0).2 (fun n ↦ (hb' n).2.2) hp.2
    obtain ⟨U, hu, hs⟩ := stretch h (hp.1 0).1.1 (h.expands _ hx)
    have hg₁ : span (p 1) < a := by
      change dist (p 1).1 (p 1).2 < a
      rw [dist_eq_zero.mpr (by rw [pit 1, heq])]
      exact ha
    have hu' : U ∈ 𝓝 (p 0).2 := heq ▸ hu
    filter_upwards [hε.eventually (eventually_le_nhds one_pos),
      (ht 0).eventually (show U ×ˢ U ∈ 𝓝 (p 0) from prod_mem_nhds hu hu'),
      (hg.continuousAt.tendsto.comp (ht 1)).eventually (eventually_le_nhds hg₁)]
      with z hz hz' hz'' _ d hd hstep
    refine ⟨hz'', ?_⟩
    rw [hstep 0]
    exact hs hz (hd 0) _ hz'.1 _ hz'.2
  · obtain ⟨n, hn⟩ := not_forall.mp he
    have hc := h.goodG.smooth.continuous
    have hc' : Continuous (advance t) := (hc.comp continuous_fst).prodMk (hc.comp continuous_snd)
    filter_upwards [hε.eventually_lt
      ((ht (n+1)).dist (hc'.continuousAt.tendsto.comp (ht n))) (dist_pos.mpr hn)]
      with z hz hzK d hd hstep
    exfalso
    apply hz.not_ge
    rw [hstep n]
    obtain ⟨_, hh⟩ := (hd n).near
    exact max_le (hh.map _ (hzK.1 n).1.1) (hh.map _ (hzK.1 n).2.1)

lemma separated {X : Type} [MetricSpace X] {B : Set X} (hb : B.Finite) :
    ∃ a : ℝ, 0 < a ∧ ∀ x ∈ B, ∀ y ∈ B, dist x y ≤ a → x = y := by
  have hs : ∀ᶠ a in 𝓝 (0:ℝ), ∀ x ∈ B, ∀ y ∈ B, dist x y ≤ a → x = y := by
    refine (eventually_all_finite hb).mpr fun x _ ↦
      (eventually_all_finite hb).mpr fun y _ ↦ ?_
    by_cases h : x = y
    · exact Eventually.of_forall (fun _ _ ↦ h)
    · exact (eventually_lt_nhds (dist_pos.mpr h)).mono fun _ ha hh ↦ (ha.not_ge hh).elim
  exact (eventually_mem_nhdsWithin (a := (0:ℝ)) (s := Ioi 0) |>.and
    (hs.filter_mono nhdsWithin_le_nhds)).exists

lemma Ready.finiteAlike (h : Ready S F Q t) :
    ∀ᶠ ε in 𝓝 (0:ℝ), ∀ d : Drive DiskPt, (∀ n, Allowed t ε (d n)) →
      (avoids d (Q '' S)).Finite := by
  obtain ⟨a, ha, hs⟩ := separated h.finite
  filter_upwards [h.inwardAlike, doubles h ha hs] with ε hr hd d hallow
  let B := avoids d (Q '' S)
  have htb : TotallyBounded B := compact_disk.totallyBounded.subset fun _ hx ↦ hx.1
  have hb {x} (hx : x ∈ B) (n) : d.orbit n x ∈ disk \ Q '' S := by
    refine ⟨?_, hx.2 n⟩
    induction n with
    | zero => exact hx.1
    | succ n ih => exact (hr _ (hallow n) _ ih).trans (by norm_num)
  obtain ⟨C, hC, fC, hcover⟩ := Metric.finite_approx_of_totallyBounded htb a ha
  refine fC.subset fun x hx ↦ ?_
  obtain ⟨y, hy, hxy⟩ := mem_iUnion₂.mp (hcover hx)
  suffices x = y from this ▸ hy
  let p (n) := (d.orbit n x, d.orbit n y)
  have hg (n : ℕ) : span (p n) ≤ a ∧ 2^n * dist x y ≤ span (p n) := by
    induction n with
    | zero => rw [pow_zero, one_mul]; exact ⟨(Metric.mem_ball.mp hxy).le, le_rfl⟩
    | succ n ih =>
      obtain ⟨h₁, h₂⟩ := hd (fun k ↦ p (n+k)) (fun k ↦ ⟨hb hx _, hb (hC hy) _⟩) ih.1
        (d.drop n) (fun k ↦ hallow _) (fun _ ↦ rfl)
      rw [pow_succ', mul_assoc]
      exact ⟨h₁, (mul_le_mul_of_nonneg_left ih.2 zero_le_two).trans h₂⟩
  by_contra hne
  obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt (a / dist x y) one_lt_two
  exact ((div_lt_iff₀ (dist_pos.mpr hne)).mp hn).not_ge ((hg n).2.trans (hg n).1)

end Survive

section Lift
/-!
## Lifting turns

We have a regular projection Q from the trap, periodic, with precompact
image, and a lift F of the nominal map. Each nearby map can be lifted too,
and lifting respects C¹ closeness (Lipschitz dependence of first jets).
We work on the closed trapping region so we can use compactness modulo
the lattice.

To lift f we take the preimage of f(Q p) nearest to F p. This selects
the right sheet and is locally given by a smooth inverse of Q.
For estimates we look at the resulting jet lift, a smooth map on a
finite dimensional space. The lift commutes with deck translations
in the appropriate sense.
-/

variable {Q : Pt → DiskPt}

def nearest (Q : Pt → DiskPt) (c : Pt) (y : DiskPt) : Pt :=
  (Classical.epsilon fun d ↦ Q (d+c) = y ∧
    ∀ d', Q (d'+c) = y → ‖d'‖ ≤ ‖d‖ → d' = d) + c

lemma nearest_translate (h : Repeated Q) (c : Pt) (y) {l} (hl : l ∈ grid) :
    nearest Q (c+l) y = nearest Q c y + l := by
  simp_rw [nearest, ← add_assoc, h _ l hl]

lemma nearest_unique {c v : Pt} {y} (hv : Q v = y)
    (hu : ∀ w, Q w = y → dist w c ≤ dist v c → w = v) : nearest Q c y = v := by
  let P d := Q (d+c) = y ∧ ∀ d', Q (d'+c) = y → ‖d'‖ ≤ ‖d‖ → d' = d
  have pm : P (v-c) := by
    refine ⟨by rwa [sub_add_cancel], fun d hd h ↦ eq_sub_iff_add_eq.mpr (hu _ hd ?_)⟩
    rwa [dist_eq_norm, dist_eq_norm, add_sub_cancel_right]
  rw [nearest, ← eq_sub_iff_add_eq]
  obtain ⟨he, hh⟩ := Classical.epsilon_spec (p := P) ⟨_, pm⟩
  rcases le_total ‖Classical.epsilon P‖ ‖v-c‖ with h|h
  · exact pm.2 _ he h
  · exact (hh _ pm.1 h).symm

lemma nearest_local {c} (hc : Regular ∞ Q c) :
    ∃ j, Regular ∞ j (Q c) ∧ ∀ᶠ z : Pt × DiskPt in 𝓝 (c, Q c),
      nearest Q z.1 z.2 = j z.2 ∧ Q (nearest Q z.1 z.2) = z.2 := by
  obtain ⟨j, hj, hjc, hl, hr⟩ := hc.inverse
  obtain ⟨a, ha, hb⟩ := Metric.mem_nhds_iff.mp hl
  refine ⟨j, hj, ?_⟩
  have h : ContinuousAt (fun z ↦ dist (j z.2) z.1 + dist z.1 c) (c, Q c) :=
    ((ContinuousAt.comp (x := (c, Q c)) (f := Prod.snd) hj.cont continuousAt_snd).dist
      continuousAt_fst).add
      (continuousAt_fst.dist continuousAt_const)
  filter_upwards [h.eventually (eventually_lt_nhds (b := a) (by simp [hjc, ha])),
    continuousAt_snd.eventually hr] with z hd hr
  have he : nearest Q z.1 z.2 = j z.2 := nearest_unique hr fun w hw hwd ↦ by
    have hi : j (Q w) = w := hb ((dist_triangle w z.1 c).trans_lt
      ((add_le_add_left hwd _).trans_lt hd))
    rwa [hw, eq_comm] at hi
  exact ⟨he, by rwa [he]⟩

/-- Local lifting properties at p. Uniform parameters: input tolerance b
for jets; output Lipschitz constant C with respect to jet changes. -/
structure LocalLift (F : Pt → Pt) (Q : Pt → DiskPt) (G : DiskPt → DiskPt)
    (L : (DiskPt → DiskPt) → Pt → Pt) (b C : ℝ) (p : Pt) : Prop where
  nominal : L G p = F p
  semiconj : ∀ {f}, dist (jet f (Q p)) (jet G (Q p)) ≤ b → Q (L f p) = f (Q p)
  smooth : ∀ {f}, dist (jet f (Q p)) (jet G (Q p)) ≤ b →
    ∀ {n : ℕ∞ω}, n ≤ 2 → ContDiffAt ℝ n f (Q p) → ContDiffAt ℝ n (L f) p
  compare : ∀ {f g}, dist (jet f (Q p)) (jet G (Q p)) ≤ b →
    dist (jet g (Q p)) (jet G (Q p)) ≤ b →
    DifferentiableAt ℝ f (Q p) → DifferentiableAt ℝ g (Q p) →
    dist (jet (L f) p) (jet (L g) p) ≤ C * dist (jet f (Q p)) (jet g (Q p))

variable {F : Pt → Pt} {G : DiskPt → DiskPt} {L : (DiskPt → DiskPt) → Pt → Pt}

def Deck (f : Pt → Pt) : Prop := ∀ p, ∀ l ∈ grid, f (p+l) = f p + A l

lemma Deck.deriv {f} (hf : Deck f) : Repeated (fderiv ℝ f) := by
  intro p l hl
  rw [← fderiv_comp_add_right, show (fun x ↦ f (x+l)) = _ from
    funext (fun x ↦ hf x l hl), fderiv_add_const]

lemma Deck.slide {f} (hf : Deck f) (p) {l} (hl : l ∈ grid) :
    jet f (p+l) = jet f p + (A l, 0) :=
  Prod.ext (hf p l hl) ((hf.deriv p l hl).trans (add_zero _).symm)

lemma LocalLift.translate (hq : Repeated Q) (hf : Deck F) (hL : ∀ f, Deck (L f))
    {b C p} (h : LocalLift F Q G L b C p) {l} (hl : l ∈ grid) :
    LocalLift F Q G L b C (p+l) where
  nominal := by rw [hf p l hl, hL G p l hl, h.nominal]
  semiconj := by
    intro f
    rw [hq p l hl, hL f p l hl, hq _ _ (A_mem hl)]
    exact h.semiconj
  smooth := by
    intro f
    rw [hq p l hl]
    intro he n hn hs
    have hc := (h.smooth he hn hs)
    have heq : L f = fun x ↦ L f (x-l) + A l := by
      funext x
      rw [← hL f _ l hl, sub_add_cancel]
    rw [heq]
    exact ((show ContDiffAt ℝ n (L f) (p+l-l) by rwa [add_sub_cancel_right]).comp
      (p+l) (contDiffAt_id.sub contDiffAt_const)).add contDiffAt_const
  compare := by
    intro f g
    rw [hq p l hl, (hL f).slide p hl, (hL g).slide p hl, dist_add_right]
    exact h.compare

section Push
/-! How jets transform for postprocessing `N (p, f (Q p))`. -/

open ContinuousLinearMap

abbrev Params := Pt × Jet DiskPt

def push (Q : Pt → DiskPt) (N : Pt × DiskPt → Pt) (k : Params) : Jet Pt :=
  let w := (k.1, k.2.1)
  (N w, (fderiv ℝ N w).comp ((.id ℝ Pt : Pt →L[ℝ] Pt).prod (k.2.2.comp (fderiv ℝ Q k.1))))

variable {N : Pt × DiskPt → Pt}

lemma push_jet {p} {f : DiskPt → DiskPt} (hq : DifferentiableAt ℝ Q p)
    (hf : DifferentiableAt ℝ f (Q p)) (hn : DifferentiableAt ℝ N (p, f (Q p))) :
    jet (fun v ↦ N (v, f (Q v))) p = push Q N (p, jet f (Q p)) :=
  Prod.ext rfl
    (hn.hasFDerivAt.comp p
      ((hasFDerivAt_id p).prodMk (hf.hasFDerivAt.comp p hq.hasFDerivAt))).fderiv

lemma push_smooth {k : Params} (hq : ContDiffAt ℝ 2 Q k.1)
    (hn : ContDiffAt ℝ 2 N (k.1, k.2.1)) :
    ContDiffAt ℝ 1 (push Q N) k := by
  have hq' := (hq.fderiv_right (m := 1) le_rfl).comp k contDiffAt_fst
  have hl := contDiffAt_snd.snd.clm_comp hq'
  have hp := (prodL ℝ).contDiff.contDiffAt.comp k
    ((contDiffAt_const (c := ContinuousLinearMap.id ℝ Pt)).prodMk hl)
  have hw : ContDiffAt ℝ 1 (fun k ↦ (k.1, k.2.1)) k :=
    contDiffAt_fst.prodMk contDiffAt_snd.fst
  exact ((hn.of_le (by decide)).comp k hw).prodMk
    (((hn.fderiv_right le_rfl).comp k hw).clm_comp hp)

end Push

lemma compact_lift {N : Pt × DiskPt → Pt} {K : Set Pt}
    (hk : IsCompact K) (hq : ∀ p ∈ K, Regular ∞ Q p) (hg : Good G)
    (hn : ∀ p ∈ K, N (p, G (Q p)) = F p ∧ ContDiffAt ℝ 2 N (p, G (Q p)) ∧
      ∀ᶠ z in 𝓝 (p, G (Q p)), Q (N z) = z.2) :
    ∃ b, 0 < b ∧ ∃ C, 1 ≤ C ∧ ∀ p ∈ K, LocalLift F Q G (fun f v ↦ N (v, f (Q v))) b C p := by
  let W : Set Params := (fun p ↦ (p, jet G (Q p))) '' K
  have hw : IsCompact W := hk.image_of_continuousOn
    (continuousOn_id.prodMk (hg.continuous_jet.comp_continuousOn
      (fun p hp ↦ (hq p hp).cont.continuousWithinAt)))
  let U := {k : Params | ContDiffAt ℝ 2 Q k.1 ∧ ContDiffAt ℝ 2 N (k.1, k.2.1) ∧
    Q (N (k.1, k.2.1)) = k.2.1}
  have sub : W ⊆ interior U := by
    rintro _ ⟨p, hp, rfl⟩
    apply mem_interior_iff_mem_nhds.mpr
    have hq' : ContDiffAt ℝ 2 Q p := (hq p hp).smooth.of_le (by decide)
    obtain ⟨_, hs, he⟩ := hn p hp
    exact (continuousAt_fst.eventually (hq'.eventually (by decide))).and
      ((show Tendsto (fun k : Params ↦ (k.1, k.2.1)) (𝓝 (p, jet G (Q p))) (𝓝 (p, G (Q p))) from
        continuousAt_fst.prodMk continuousAt_snd.fst |>.tendsto).eventually
        ((hs.eventually (by decide)).and he))
  obtain ⟨b, hb, hw'⟩ := hw.exists_cthickening_subset_open isOpen_interior sub
  have hu := hw'.trans interior_subset
  obtain ⟨C, hC⟩ := compact_lip hw.cthickening (fun k hk ↦ push_smooth (hu hk).1 (hu hk).2.1)
  refine ⟨b, hb, max 1 C, le_max_left _ _, fun p hp ↦ ?_⟩
  have hwf {f} (hf : dist (jet f (Q p)) (jet G (Q p)) ≤ b) :
      (p, jet f (Q p)) ∈ Metric.cthickening b W :=
    Metric.closedBall_subset_cthickening (mem_image_of_mem _ hp) b
      (max_le ((dist_self p).trans_le hb.le) hf)
  refine ⟨(hn p hp).1, fun hf ↦ (hu (hwf hf)).2.2, ?_, ?_⟩
  · intro f hf n hn hs
    obtain ⟨h₁, h₂, _⟩ := hu (hwf hf)
    exact (h₂.of_le hn).comp p (contDiffAt_id.prodMk (hs.comp p (h₁.of_le hn)))
  · intro f g hf hg df dg
    have hn {f} (hf : dist (jet f (Q p)) (jet G (Q p)) ≤ b) :
        DifferentiableAt ℝ N (p, f (Q p)) :=
      (hu (hwf hf)).2.1.differentiableAt (by decide)
    rw [push_jet (hq p hp).diff df (hn hf), push_jet (hq p hp).diff dg (hn hg)]
    refine (hC.dist_le_mul _ (hwf hf) _ (hwf hg)).trans ?_
    rw [Prod.dist_eq, dist_self, max_eq_right dist_nonneg]
    exact mul_le_mul_of_nonneg_right (le_max_right ..) dist_nonneg

lemma Seed.lifting {S} (h : Seed S F Q G) :
    ∃ L, (∀ f, Deck (L f)) ∧
    ∃ b, 0 < b ∧ ∃ C, 1 ≤ C ∧ ∀ p ∈ closure S, LocalLift F Q G L b C p := by
  let N (z : Pt × DiskPt) := nearest Q (F z.1) z.2
  let L (f : DiskPt → DiskPt) (p : Pt) := N (p, f (Q p))
  have hd (f) : Deck (L f) := by
    intro p l hl
    change nearest Q (F (p+l)) (f (Q (p+l))) = _
    rw [h.translate p l hl, h.repeated p l hl]
    exact nearest_translate h.repeated _ _ (A_mem hl)
  refine ⟨L, hd, ?_⟩
  obtain ⟨b, hb, C, hC, hl⟩ := compact_lift (F := F) (N := N)
    (compact_cell.inter_right isClosed_closure)
    (fun p hp ↦ h.regularQ p hp.2) h.goodG (by
      intro p hp
      rw [h.semiconj p hp.2]
      obtain ⟨j, hj, hj'⟩ := nearest_local (h.regularQ _ (subset_closure (h.trapped hp.2)))
      have ht : Tendsto (fun z ↦ (F z.1, z.2)) (𝓝 (p, Q (F p))) (𝓝 (F p, Q (F p))) :=
        ((h.good.smooth.continuous.comp continuous_fst).prodMk continuous_snd).continuousAt
      obtain ⟨he, he'⟩ := eventually_and.mp (ht.eventually hj')
      refine ⟨nearest_unique rfl ?_, ?_, he'⟩
      · intro w _ hw
        exact dist_le_zero.mp (hw.trans_eq (dist_self _))
      · have hjc : ContDiffAt ℝ 2 (j ∘ Prod.snd) (p, Q (F p)) :=
          ContDiffAt.comp _ (hj.smooth.of_le (by decide)) contDiffAt_snd
        exact hjc.congr_of_eventuallyEq he)
  refine ⟨b, hb, C, hC, fun p hp ↦ ?_⟩
  obtain ⟨v, hv, l, hl', rfl⟩ := h.repeats.closure.reduce hp
  exact LocalLift.translate h.repeated h.translate hd (hl v hv) hl'

end Lift

section Robust
/-!
## Choosing a robust tolerance

From `Ready` to `Stable`: choose the trap constant then the tolerance.
Maps satisfying the resulting tolerance will lift through Q
and fit in this trap. We collect all needed one-turn estimates
as well as disk attraction.
-/

variable {S : Set Pt} {F : Pt → Pt}

lemma clearance (h : Plant S F) :
    ∃ a : ℝ, 0 < a ∧ ∀ p ∈ S, Metric.closedBall (F p) a ⊆ S := by
  obtain ⟨a, ha, hs⟩ := ((compact_cell.inter_right isClosed_closure).image
    h.good.smooth.continuous).exists_cthickening_subset_open h.opened
      (image_subset_iff.mpr (fun _ hp ↦ h.trapped hp.2))
  refine ⟨a, ha, fun p hp v hv ↦ ?_⟩
  obtain ⟨x, hx, l, hl, rfl⟩ := h.repeats.closure.reduce (subset_closure hp)
  have hu : v - A l ∈ S := by
    apply hs
    apply Metric.closedBall_subset_cthickening (mem_image_of_mem _ hx)
    rwa [Metric.mem_closedBall, ← dist_add_right _ _ (A l), sub_add_cancel,
      ← h.translate x l hl]
  exact sub_add_cancel v (A l) ▸ h.repeats _ (A_mem hl) hu

lemma trap (h : Plant S F) :
    ∃ τ : Trap, τ.S = S ∧ ∀ s,
      (∀ p ∈ S, DifferentiableAt ℝ s.go p ∧ dist (jet s.go p) (jet F p) ≤ τ.δ / 100) →
        Fits τ s := by
  obtain ⟨a, ha, hc⟩ := clearance h
  let τ : Trap := {
    S := S
    δ := min (a/2) (1/1000)
    pos := by positivity
    small := min_le_right ..
    openS := h.opened
    lanes := h.lanes
    marker₁ := h.marker₁
    marker₂ := h.marker₂
    translate := fun hp hl ↦ h.repeats _ hl hp }
  refine ⟨τ, rfl, fun s hs ↦ ?_⟩
  have b₁ : τ.δ + τ.δ / 100 ≤ a := by
    linarith only [ha, show τ.δ ≤ a/2 from min_le_left ..]
  have b₂ : τ.δ / 100 + 1/20 ≤ 1/10 := by linarith only [τ.small]
  have hh {p} (hp : p ∈ S) := jet_dist.mp (hs p hp).2
  exact {
    maps := fun p hp v hv ↦ hc p hp ((dist_triangle v _ _).trans
      ((add_le_add hv (hh hp).1).trans b₁))
    horiz := fun p hp ↦ by
      rw [← h.horiz p]
      exact (le_max_left _ _).trans (hh hp).1
    vert := fun p hp ↦ (dist_triangle _ (F p).2 _).trans
      ((add_le_add ((le_max_right _ _).trans (hh hp).1) (h.vert p)).trans b₂)
    diff := fun p hp ↦ (hs p hp).1
    slopes := fun p hp ↦ by
      rw [← dist_eq_norm]
      refine (dist_triangle _ (fderiv ℝ F p) _).trans ?_
      rw [dist_eq_norm, dist_eq_norm]
      exact (add_le_add (hh hp).2 (h.slopes p hp)).trans b₂
  }

lemma high {τ : Trap} {s : Turn Pt} (hf : Fits τ s)
    (hd : Deck s.go) (hr : Repeated s.cost)
    (hm : ∀ p ∈ closure τ.S, ContDiffAt ℝ 2 s.go p)
    (hc : ∀ p ∈ closure τ.S, ContDiffAt ℝ 1 s.cost p)
    (hg : ∀ p ∈ marker 50, ∀ q ∈ marker 150, 1/2 ≤ s.cost q - s.cost p) :
    ∃ C, ∀ C' ≥ C, ModelTurn τ s C' := by
  have hs : Repeats τ.S := fun _ hl _ hp ↦ τ.translate hp hl
  obtain ⟨a, ha⟩ := hd.deriv.bounds hs (fun p hp ↦ (hm p hp).fderiv_right le_rfl)
  obtain ⟨b, hb⟩ := hr.bounds hs hc
  refine ⟨max a b, fun C hC ↦ ?_⟩
  obtain ⟨h₁, h₂⟩ := max_le_iff.mp hC
  exact {
    toFits := hf
    translate := fun p _ l hl ↦ ⟨hd p l hl, hr p l hl⟩
    lip := fun p hp q hq ↦ by rw [← dist_eq_norm]; exact (ha C h₁).2 p hp q hq
    cost_lip := (hb C h₂).2
    cost_bound := (hb C h₂).1
    gap := hg
  }

variable {Q : Pt → DiskPt} {t : Turn DiskPt}

lemma markerGap (h : Ready S F Q t) {ε : ℝ} (he : ε ≤ 1/4) {s} (hs : Allowed t ε s)
    (p) (hp : p ∈ marker 50) (q) (hq : q ∈ marker 150) :
    1/2 ≤ s.cost (Q q) - s.cost (Q p) := by
  obtain ⟨a, hn⟩ := hs.near
  have c₁ := abs_le.mp (hn.cost _ (h.inside p (subset_closure (h.marker₁ hp))))
  have c₂ := abs_le.mp (hn.cost _ (h.inside q (subset_closure (h.marker₂ hq))))
  linarith only [he, c₁.2, c₂.1, h.gap p hp q hq]

lemma pick {P : ℝ → Prop} (h : ∀ᶠ ε in 𝓝 0, P ε) : ∃ ε, 0 < ε ∧ P ε :=
  ((eventually_mem_nhdsWithin (s := Ioi (0:ℝ))).and (h.filter_mono nhdsWithin_le_nhds)).exists

public lemma robust (h : Ready S F Q t) :
    ∃ ε, 0 < ε ∧ ∃ τ lift, Stable t ε τ Q lift := by
  obtain ⟨τ, rfl, hτ⟩ := trap h.toPlant
  obtain ⟨L, hdeck, b, hb, C, hC, hL⟩ := h.lifting
  have cp : 0 < C := one_pos.trans_le hC
  have bounds : ∀ᶠ ε in 𝓝 (0:ℝ), ε ≤ b ∧ ε ≤ 1/4 ∧ ε ≤ τ.δ / 100 / C :=
    (eventually_le_nhds hb).and ((eventually_le_nhds (by norm_num)).and
      (eventually_le_nhds (div_pos (div_pos τ.pos (by norm_num)) cp)))
  obtain ⟨ε, hpos, ⟨hr, hf⟩, heb, hsmall, he⟩ :=
    pick ((h.inwardAlike.and h.finiteAlike).and bounds)

  let lift (s : Turn DiskPt) : Turn Pt := ⟨L s.go, s.cost ∘ Q⟩
  have hin {p} (hp : p ∈ τ.S) := h.inside p (subset_closure hp)
  have hj {s} (hs : Allowed t ε s) {p} (hp : p ∈ closure τ.S) :=
    (hs.jet_le (h.inside p hp)).trans heb

  have hjet {s} (hs : Allowed t ε s) : ∀ p ∈ τ.S,
      DifferentiableAt ℝ (lift s).go p ∧ dist (jet (lift s).go p) (jet F p) ≤ τ.δ / 100 := by
    intro p hp
    have hi := hin hp
    have hc := subset_closure hp
    have hl := hL p hc
    refine ⟨(hl.smooth (hj hs hc) (by decide) (hs.regular.smooth _ hi)).differentiableAt
      one_ne_zero, ?_⟩
    have heq : L t.go =ᶠ[𝓝 p] F := eventually_of_mem (h.opened.mem_nhds hp)
      fun v hv ↦ (hL v (subset_closure hv)).nominal
    rw [← show jet (L t.go) p = jet F p from Prod.ext hl.nominal heq.fderiv_eq]
    refine (hl.compare (hj hs hc) ((dist_self _).trans_le hb.le) (hs.diff hi)
      (h.goodG.regular _).diff).trans ?_
    exact le_trans (mul_le_mul_of_nonneg_left (hs.jet_le hi) cp.le) ((le_div_iff₀' cp).mp he)
  have hfit {s} (hs : Allowed t ε s) := hτ _ (hjet hs)
  have near {s} (hs : Allowed t ε s) (p) (hp : p ∈ τ.S) :=
    (jet_dist.mp (hjet hs p hp).2).1

  refine ⟨ε, hpos, τ, lift, {
    repeated := h.repeated
    regularQ := h.regularQ
    inside := fun _ hp ↦ hin hp
    inward := fun hs ↦ hr _ hs
    finite := hf
    semiconj := fun hs p hp ↦
      (hL p (subset_closure hp)).semiconj (hj hs (subset_closure hp))
    cost := fun _ _ ↦ rfl
    fits := hfit
    model := ?_
    compare := ⟨C, hC, ?_⟩
  }⟩
  · intro s hs hs'
    exact high (hfit hs) (hdeck _)
      (fun p l hl ↦ congrArg s.cost (h.repeated p l hl))
      (fun p hp ↦ (hL p hp).smooth (hj hs hp) le_rfl (hs'.smooth _ (h.inside p hp)))
      (fun p hp ↦ (hs'.cost _ (h.inside p hp)).comp p (h.regularQ p hp).to_one.smooth)
      (markerGap h hsmall hs)
  · intro s v hs hv ν hn
    have hh (p) (hp : p ∈ τ.S) := jet_dist.mp (show dist _ _ ≤ C * ν from
      ((hL p (subset_closure hp)).compare (hj hs (subset_closure hp))
        (hj hv (subset_closure hp)) (hs.diff (hin hp)) (hv.diff (hin hp))).trans
          (mul_le_mul_of_nonneg_left (near_jet hn (hin hp)) cp.le))
    exact {
      toFits := hfit hs
      near := fun p hp ↦ le_min (hh p hp).1 ((dist_triangle_right _ _ _).trans
        ((add_le_add (near hs p hp) (near hv p hp)).trans_eq (by ring)))
      jet := fun p hp ↦ (hh p hp).2
      cost := fun p hp ↦ by
        have hc := hn.cost _ (hin hp)
        rw [sub_zero] at hc
        exact hc.trans (le_mul_of_one_le_left ((abs_nonneg _).trans hc) hC)
    }

end Robust

end

end OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Stat.Plykin
