module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Cyl.CertAux.Cast.SixthConeCast
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Cyl.SixthCoordsAPI
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Cyl.SixthHorizonBasic
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoLorentzTopology
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fillet
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcFastAdditive
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Cyl.SecondEPeriodCompact
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcDirections
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ev

/-!
# Smoothing the radial envelope

At a fixed metric we approximate the finite-time value function by a soft
maximum over a finite net, and patch in the *exact* function near the
horizon. We need a differential inequality with error strictly smaller
than the gain from duration averaging. For the soft maximum it's convenient
to use a regularized positive part whose derivative is exactly constant
outside the transition interval; this way its output derivative averages
only active bids.

For navigation:

* Fold a finite set of bids into a smooth cash function. Use a finite net
  for that set (`Net`).
* Patch with exact value (`Collar`, `patch_data`).
* As the mesh goes to zero, get the estimates on one period by compactness
  (`Collar.oracle` through `Collar.safe`), hence globally
  (`Criterion.buffer`, main result).
-/

@[expose] public section

noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Cyl.CertAux.Cast

set_option autoImplicit false

open scoped Accelerate FastAdditive

open Extensions

open Set _root_.Filter Topology
open AffineMap (lineMap lineMap_apply_zero lineMap_apply_one)
open Real (smoothTransition)

variable {s : Side} {k : ℕ} {A : Cast s} {L m : ℝ}
  {x : X 4} {z : Lot}

/-! ## Calculus for patching -/

lemma mix_lower {a b c t : ℝ} (ht : t ∈ Icc 0 1) (ha : c ≤ a) (hb : c ≤ b) :
    c ≤ lineMap a b t :=
  (convex_Ici c).lineMap_mem ha hb ht

section
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {x : E}
  {f g h : E → ℝ}

lemma mix_reg {j : ℕ∞} (df : CAt j f x) (dg : CAt j g x) (dh : CAt j h x) :
    CAt j (fun y => lineMap (g y) (h y) (f y)) x :=
  (df.mul (dh.sub dg)).add dg

lemma mix_diff (df : DifferentiableAt ℝ f x) (dg : DifferentiableAt ℝ g x)
    (dh : DifferentiableAt ℝ h x) (v : E) :
    fderiv ℝ (fun y => lineMap (g y) (h y) (f y)) x v =
      lineMap (fderiv ℝ g x v) (fderiv ℝ h x v) (f x) + fderiv ℝ f x v * (h x - g x) := by
  rw [AffineMap.lineMap_apply_ring', add_right_comm]
  exact (((Moves.of_diff df).mul ((Moves.of_diff dh).sub
    (.of_diff dg))).add (.of_diff dg)).velocity

end

/-- Activate the outer choice between radii b/2 and b. -/
def cut (b r : ℝ) := smoothTransition ((2*r^2)/b^2 - 1)

lemma cut_range (b r : ℝ) : cut b r ∈ Icc 0 1 :=
  ⟨smoothTransition.nonneg _, smoothTransition.le_one _⟩

lemma cut_small {b r : ℝ} (hb : 0 < b) (hr : |r| ≤ b/2) : cut b r = 0 := by
  apply smoothTransition.zero_of_nonpos
  rw [sub_nonpos, div_le_one (sq_pos_of_pos hb)]
  linarith only [sq_le_sq' (abs_le.mp hr).1 (abs_le.mp hr).2, sq_nonneg b]

lemma cut_large {b r : ℝ} (hb : 0 < b) (hr : b ≤ |r|) : cut b r = 1 := by
  apply smoothTransition.one_of_one_le
  rw [le_sub_iff_add_le, le_div_iff₀ (sq_pos_of_pos hb), one_add_one_eq_two]
  exact mul_le_mul_of_nonneg_left (sq_le_sq.mpr (by rwa [abs_of_pos hb])) zero_le_two

lemma cut_reg {j : ℕ∞} (b r : ℝ) : CAt j (cut b) r :=
  smoothTransition.contDiff.contDiffAt.comp r
    (((contDiffAt_const.mul (contDiffAt_id.pow 2)).div_const _).sub contDiffAt_const)

lemma cut_deriv_nonneg {b r : ℝ} (hr : 0 ≤ r) : 0 ≤ deriv (cut b) r := by
  have h := ((((hasDerivAt_id' r).pow 2).const_mul 2).div_const (b^2)).sub_const 1
  rw [show deriv (cut b) r = _ from
    ((CAt.diff1 smoothTransition.contDiff.contDiffAt).hasDerivAt.comp r h).deriv]
  exact mul_nonneg smoothTransition.monotone.deriv_nonneg (by positivity)

/-! ## Periodicity -/

def Loops (w : Cash) (L : ℝ) := ∀ x t, w (x + shift L, t) = w (x, t)

lemma Loops.period {w : Cash} (h : Loops w L) (t : ℝ) :
    Periodic (fun x => w (x, t)) L := fun x => h x t

lemma Period.bid (h : A.Period L) (p : X 3) : Loops (A.bid p) L := by
  intro x t
  have e : date s (x + shift L, t) = date s (x, t) + L := by
    simp only [date, Pi.add_apply, shift, X.cons_zero]; abel
  dsimp only [Cast.bid, depth, tip, land, Ray.event, start]
  rw [e, Pi.add_apply, shift, X.cons_zero, X.tail_add, X.tail_cons, add_zero, h.met.flow,
    h.cert.cons]

lemma Period.value (h : A.Period L) : Loops A.value L := by
  intro x t
  simp_rw [Cast.value, h.bid _ x t]

/-! ## Smooth maximum -/

-- Error budget d: geometrically distributed among the roundings,
-- so no dependence on number of bids.

structure Fold (A : Cast s) (k : ℕ) (L d : ℝ) (w : Cash) : Prop where
  loops : Loops w L
  reg {z : Lot} : Fresh z → CAt k w z
  /-- Every derivative dominates that of some near-active bid. -/
  oracle {z : Lot} : Fresh z → ∀ v, ∃ p ∈ shell 3, w z - d ≤ A.bid p z ∧
    fderiv ℝ (A.bid p) z v ≤ fderiv ℝ w z v

structure Net (A : Cast s) (k : ℕ) (L d : ℝ) (w : Cash) : Prop extends A.Fold k L d w where
  net (p) : p ∈ shell 3 → ∃ q, dist p q < d ∧ ∀ z, A.bid q z ≤ w z

namespace Criterion
variable (h : A.Criterion k L m)
include h

open Fillet

private lemma push {d : ℝ} (hd : 0 < d) {w : Cash} (a : A.Fold k L (d/2) w)
    {p : X 3} (hp : p ∈ shell 3) :
    A.Fold k L d (fun z => blend (d/2) (w z) (A.bid p z)) := by
  have c {z} (hz : Fresh z) := h.at_bid (h.toss_unit hz.ready hp)
  have b := half_pos hd
  constructor
  · intro x t
    dsimp only
    rw [a.loops, h.per.bid]
  · exact fun hz => blend_smooth _ (a.reg hz) (c hz)
  intro z hz v
  rcases blend_oracle b ((a.reg hz).diff h.one) ((c hz).diff h.one) v with
    ⟨near, le⟩ | ⟨near, le⟩
  · obtain ⟨q, hq, nq, rq⟩ := a.oracle hz v
    exact ⟨q, hq, by linarith only [near, nq], rq.trans le⟩
  · exact ⟨p, hp, (sub_le_sub_left (half_le_self hd.le) _).trans near, le⟩

lemma fold {d : ℝ} (hd : 0 < d) {S : Set (X 3)} (hf : S.Finite) (sub : S ⊆ shell 3) :
    ∃ w, A.Fold k L d w ∧ ∀ p ∈ S, ∀ z, A.bid p z ≤ w z := by
  induction S, hf using Set.Finite.induction_on generalizing d with
  | empty =>
    obtain ⟨p, hp⟩ := nonempty_shell (by decide : 0 < 3)
    exact ⟨A.bid p, ⟨h.per.bid p, fun hz => h.at_bid (h.toss_unit hz.ready hp),
      fun _ _ => ⟨p, hp, sub_le_self _ hd.le, le_rfl⟩⟩, by simp⟩
  | @insert p S _ _ ih =>
    obtain ⟨hp, hS⟩ := insert_subset_iff.mp sub
    obtain ⟨w, a, we⟩ := ih (half_pos hd) hS
    refine ⟨_, h.push hd a hp, fun q hq z => ?_⟩
    rcases hq with rfl | hq
    · exact right_le_blend (half_pos hd) ..
    · exact (we q hq z).trans (left_le_blend (half_pos hd) ..)

lemma net {d : ℝ} (hd : 0 < d) : ∃ w, A.Net k L d w := by
  obtain ⟨S, sub, hf, cover⟩ := (isCompact_shell 3).finite_cover_balls hd
  obtain ⟨w, a, we⟩ := h.fold hd hf sub
  refine ⟨w, a, fun p hp => ?_⟩
  obtain ⟨q, hq⟩ := mem_iUnion.mp (cover hp)
  obtain ⟨qs, e⟩ := mem_iUnion.mp hq
  exact ⟨q, e, we q qs⟩

end Criterion

/-! ## Patch in the exact value where regular -/

-- For compactness, work on one period (`Base`; with duration, `Zone`).

abbrev Base (A : Cast s) (L m : ℝ) (x : X 4) := A.Band m x ∧ x 0 ∈ Icc 0 L
abbrev Zone (A : Cast s) (L m : ℝ) (z : Lot) := A.Base L m z.1 ∧ z.2 ∈ durations
abbrev collar (A : Cast s) (b : ℝ) : Cash := fun z => cut b (A.gap z.1)
abbrev patch (A : Cast s) (b : ℝ) (w : Cash) : Cash :=
  fun z => lineMap (A.value z) (w z) (A.collar b z)

structure Collar (A : Cast s) (k : ℕ) (L m b : ℝ) : Prop extends A.Criterion k L m where
  width : 0 < b
  exact_reg {z : Lot} : A.Zone L m z → A.Band b z.1 → CAt k A.value z

namespace Criterion
open scoped EO
variable (h : A.Criterion k L m)
include h

lemma k_ne : ((k : ℕ∞) : WithTop ℕ∞) ≠ 0 :=
  WithTop.coe_injective.ne (one_pos.trans_le h.one).ne'

lemma span (hx : A.Band m x) : 0.1 < rad x ∧ rad x < 0.49 := by
  obtain ⟨a, b⟩ := h.hor.range x trivial
  have d := abs_le.mp (hx.trans h.small)
  unfold gap Cyl.gap at d
  constructor <;> linarith only [a, b, d.1, d.2]

lemma rad_lt (hx : A.Band m x) : rad x < 1 :=
  (h.span hx).2.trans (by norm_num)

lemma tube_mem (hx : A.Band m x) : x ∈ tube 1 := (h.rad_lt hx).le

lemma rad_pos (hx : A.Band m x) : 0 < rad x :=
  (show (0:ℝ) < 0.1 by norm_num).trans (h.span hx).1

lemma zone_fresh (hz : A.Zone L m z) : Fresh z :=
  ⟨h.rad_lt hz.1.1, long_pos (long hz.2)⟩

lemma gap_reg (hx : A.Band m x) : CAt k A.gap x :=
  (h.hor.reg_gap trivial (h.rad_pos hx)).lower (le_max_left ..)

lemma sharp (hx : A.Band m x) : A.Sharp m x :=
  (h.test x (h.tube_mem hx)).2.2.2 hx

lemma guard_win (hz : A.Zone L m z) {p : X 3} (hp : A.Wins p z)
    {v : X 4} (hv : UnitVel (A.g z.1) v) :
    0 ≤ fderiv ℝ (A.bid p) z (-s.sign • v, 1) :=
  h.guard (h.toss_unit (h.zone_fresh hz).ready hp.1)
    ((h.sharp hz.1.1).1 _ (long hz.2) _ hp).1 hv

lemma base_limit {y : ℋ (X 4)} (hy : Ev (A.Base L m y)) :
    ∃ x, A.Base L m x ∧ Cv y x := by
  obtain ⟨x, hx, c⟩ := exists_cv_mem (slab_compact isCompact_Icc)
    (hy.mono fun p => ⟨h.tube_mem p.1, p.2⟩)
  have hp := cvLe (cvK _) (c.post continuous_rad.continuousAt)
    (hy.mono fun p => (h.span p.1).1.le)
  have cp := (h.hor.reg_gap trivial ((show (0:ℝ) < 0.1 by norm_num).trans_le hp)).continuousAt
  exact ⟨x, ⟨cvLe (c.post cp).abs (cvK _) (hy.mono fun p => p.1), hx.2⟩, c⟩

lemma band_cont (hz : A.Zone L m z) :
    ContinuousAt (fun y : Lot => |A.gap y.1|) z :=
  ((h.gap_reg hz.1.1).continuousAt.comp continuous_fst.continuousAt).abs

lemma exact_band (hz : A.Zone L m z) (e : A.gap z.1 = 0) : CAt k A.value z := by
  have f := h.zone_fresh hz
  have a : ∀ᶠ w in 𝓝 z, A.Aligned (A.pick w) w := by
    filter_upwards [f.near, (h.band_cont hz).eventually (ge_mem_nhds
      (show |A.gap z.1| < m by rw [e, abs_zero]; exact h.margin)),
      continuous_snd.continuousAt.eventually (long_near hz.2)] with w r b t
    exact ((h.sharp b).1 _ t _ (h.pick r.ready)).1
  have t := h.two
  exact (h.value_reg (k-1) (by enat_omega) (by enat_omega) e f.2 a).lower (by enat_omega)

lemma collar : ∃ b, A.Collar k L m b := by
  obtain ⟨b, cb, pb⟩ := exists_follows (frequently_gt_nhds (0:ℝ))
  have r : Ev (∀ z, A.Zone L m z → A.Band b z.1 → CAt k A.value z) := by
    refine Ev.forall_imp.mpr fun z hz => Ev.imp_iff.mpr fun n => ?_
    obtain ⟨x, hx, c⟩ := h.base_limit (hz.mono fun g => g.1)
    obtain ⟨t, ht, ct⟩ := exists_cv_mem isCompact_Icc (hz.mono fun g => g.2)
    have e := cvLe (c.post (h.gap_reg hx.1).continuousAt).abs cb n
    exact (c.prodMk_nhds ct).eventually
      ((h.exact_band (z := (x, t)) ⟨hx, ht⟩ (abs_nonpos_iff.mp e)).eventually (by simp))
  refine Ev.const_iff.mp ?_
  evt [pb, r]
  exact ⟨b, h, pb, r _⟩

end Criterion

namespace Collar
variable {b : ℝ} (h : A.Collar k L m b)
include h

lemma loop {w : Cash} (l : Loops w L) : Loops (A.patch b w) L := by
  have g : Periodic A.gap L := gap_periodic h.per.hor
  intro x t
  dsimp only [patch, Cast.collar]
  rw [h.per.value, l, g x]

lemma cut_reg (hz : A.Zone L m z) : CAt k (A.collar b) z :=
  CAt.thenPost (CAt.thenPost contDiffAt_fst (h.gap_reg hz.1.1)) (Cast.cut_reg b _)

lemma core (hz : A.Zone L m z) (s : |A.gap z.1| < b/2) (w : Cash) :
    A.patch b w =ᶠ[𝓝 z] A.value :=
  ((h.band_cont hz).eventually (ge_mem_nhds s)).mono fun y hy => by
    rw [patch, Cast.collar, cut_small h.width hy, lineMap_apply_zero]

/-- Patch retains the oracle up to a cutoff-variation error. -/
lemma patch_data (hz : A.Zone L m z) {d : ℝ}
    {w : Cash} (f : A.Fold k L d w) :
    CAt k (A.patch b w) z ∧ ∀ v, ∃ p ∈ shell 3, w z - d ≤ A.bid p z ∧
      fderiv ℝ (A.bid p) z v + fderiv ℝ (A.collar b) z v * (w z - A.value z) ≤
        fderiv ℝ (A.patch b w) z v := by
  have r := h.zone_fresh hz
  have a := f.reg r
  rcases le_or_gt |A.gap z.1| b with small | large
  · have c := h.cut_reg hz
    have u := h.exact_reg hz small
    refine ⟨mix_reg c u a, fun v => ?_⟩
    unfold patch
    rw [mix_diff (c.diff h.one) (u.diff h.one) (a.diff h.one)]
    obtain ⟨p, hp, n, g⟩ := f.oracle r v
    have ht : A.collar b z ∈ Icc 0 1 := cut_range ..
    rcases le_total (fderiv ℝ w z v) (fderiv ℝ A.value z v) with le | le
    · exact ⟨p, hp, n, add_le_add_left (mix_lower ht (g.trans le) g) _⟩
    · obtain ⟨q, hq⟩ := h.winner r.ready
      refine ⟨q, hq.1, n.trans ((h.bid_le r.ready hp).trans hq.2.ge), ?_⟩
      rw [← h.envelope r (u.diff h.one) hq]
      exact add_le_add_left (mix_lower ht le_rfl le) _
  have e : A.collar b =ᶠ[𝓝 z] (fun _ => 1) :=
    ((h.band_cont hz).eventually (le_mem_nhds large)).mono fun _ => cut_large h.width
  have e' : A.patch b w =ᶠ[𝓝 z] w := e.mono fun y ey => by rw [patch, ey, lineMap_apply_one]
  rw [e'.fderiv_eq, e.fderiv_eq, fderiv_fun_const]
  simp only [Pi.zero_apply, zero_apply, zero_mul, add_zero]
  exact ⟨a.congr_of_eventuallyEq e', f.oracle r⟩

end Collar

/-! ## Target cash conditions -/

abbrev Guard (A : Cast s) (m : ℝ) (w : Cash) (z : Lot) :=
  ∀ v, UnitVel (A.g z.1) v →
    -(m/4 * |A.gap z.1|) ≤ fderiv ℝ w z (-s.sign • v, 1)

def Safe (A : Cast s) (k : ℕ) (m : ℝ) (w : Cash) (x : X 4) :=
  (∀ t ∈ durations, CAt k w (x, t) ∧ (A.gap x = 0 → w (x, t) = 0) ∧
    riseOf w (x, t) ∈ Icc (m/2) (A.slope x) ∧ A.Guard m w (x, t)) ∧
  m/2 ≤ riseOf w (x, 1) - riseOf w (x, 2)

structure Buffer (A : Cast s) (k : ℕ) (L m : ℝ) (w : Cash) : Prop
    extends A.Criterion k L m where
  loops : Loops w L
  safe (x : X 4) : A.Band m x → A.Safe k m w x

lemma Criterion.extend (h : A.Criterion k L m) {w : Cash} (l : Loops w L)
    (p : ∀ x, A.Base L m x → A.Safe k m w x) :
    A.Buffer k L m w := by
  refine ⟨h, l, fun x hx => ?_⟩
  obtain ⟨n, hn⟩ := slip_time h.per.length (x 0)
  let v := shift (n * L)
  have g : A.gap (x+v) = A.gap x := (gap_periodic h.per.hor).int_mul n x
  have b : A.Band m (x+v) := by rwa [Band, g]
  obtain ⟨f, u⟩ := p (x+v) ⟨b, hn⟩
  have r : radial (x+v) = radial x := period_radial _ _
  have m₁ : A.g (x+v) = A.g x := h.per.met.int_mul n x
  have m₂ : A.slope (x+v) = A.slope x := by
    unfold slope out
    rw [r, (h.per.cert.int_mul n).fderiv_real x]
  have e (y) (t) : w (y+v, t) = w (y, t) := (l.period t).int_mul n y
  have add (y) (t) : (y, t) + (v, (0:ℝ)) = (y+v, t) := Prod.ext rfl (add_zero t)
  have per : Function.Periodic w (v, 0) := by rintro ⟨y, t⟩; rw [add, e]
  have fd (t) : fderiv ℝ w (x+v, t) = fderiv ℝ w (x, t) := by
    rw [← add]
    exact per.fderiv_real _
  simp only [Guard, riseOf, g, r, m₁, m₂, e, fd] at f u
  refine ⟨fun t ht => ⟨?_, (f t ht).2⟩, u⟩
  have c := (f t ht).1
  rw [← add] at c
  exact (CAt.thenPost (contDiffAt_id.add contDiffAt_const) c).congr_of_eventuallyEq
    (Eventually.of_forall fun x => (per x).symm)

/-! ## Estimates in the smoothing limit -/

/-- Lower bound in the limit. -/
def Above (r : ℋ ℝ) (a : ℝ) := ∃ u : ℋ ℝ, Cv u a ∧ Ev (u ≤ r)

namespace Above
variable {r u : ℋ ℝ} {a b : ℝ}

lemma ge (h : Above r a) (c : Cv u b) (lt : b < a) : Ev (u ≤ r) := by
  obtain ⟨_, d, e⟩ := h
  exact ((cvLt c d lt).and e).mono fun p => p.1.le.trans p.2

lemma add (h : Above r a) (g : Above u b) : Above (r + u) (a + b) := by
  obtain ⟨_, c, e⟩ := h
  obtain ⟨_, d, f⟩ := g
  exact ⟨_, c.add d, (e.and f).mono fun p => add_le_add p.1 p.2⟩

end Above

namespace Collar
variable {b : ℝ} {d : ℋ ℝ} {w : ℋ Cash}
variable (h : A.Collar k L m b)
include h

variable (hd : Cv d 0) (f : Ev (A.Net k L d w))
include hd f

section
variable {u : ℋ Lot} (cu : Cv u z) (hz : A.Zone L m z) (hu : Ev (A.Zone L m u))
include cu hz hu

lemma cash_cv : Cv (w u) (A.value z) := by
  have r := h.zone_fresh hz
  obtain ⟨p, hp⟩ := h.winner r.ready
  obtain ⟨q, eq⟩ := Ev.exists_iff.mp (f.mono fun j => j.net p hp.1)
  have cq : Cv q p := (cvK p).congr_dist (squeeze_zero' (.of_forall fun _ => dist_nonneg)
    (eq.mono fun a => a.1.le) hd)
  have c : Cv (A.bid q u) (A.value z) := hp.2 ▸ h.bid_cv r.ready hp.1 cu cq
  have a := (h.pick_cv r cu).2.add hd
  rw [add_zero] at a
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' c a (eq.mono fun e => e.2 _)
    (show Ev (w u ≤ A.value u + d) from (f.and hu).mono fun g => ?_)
  have t := h.zone_fresh g.2
  obtain ⟨_, b, n, _⟩ := g.1.oracle t 0
  exact sub_le_iff_le_add.mp (n.trans (h.bid_le t.ready b))

/-- In the limit, every directional derivative dominates that of some winning bid. -/
lemma oracle {v : ℋ Lot} {v₀ : Lot} (cv : Cv v v₀) :
    ∃ p, A.Wins p z ∧
      Above (fderiv ℝ (A.patch b w) u v) (fderiv ℝ (A.bid p) z v₀) := by
  obtain ⟨p, ep⟩ := Ev.exists_iff.mp ((f.and hu).mono fun g => (h.patch_data g.2 g.1.toFold).2 v)
  obtain ⟨q, hq, cp⟩ := exists_cv_mem (isCompact_shell 3) (ep.mono fun a => a.1)
  have r := h.zone_fresh hz
  have c := h.cash_cv hd f cu hz hu
  have l := cvLe (c.sub hd) (h.bid_cv r.ready hq cu cp) (ep.mono fun a => a.2.1)
  rw [sub_zero] at l
  have cw := h.bid_diff_reg (j := 0) (h.toss_unit r.ready hq) (by simpa using h.one)
  have cb := cv_eval (Cv.post (cp.prodMk_nhds cu) cw.continuousAt) cv
  have cc := cv_eval (cu.post ((h.cut_reg hz).continuousAt_fderiv h.k_ne)) cv
  have a := cb.add (cc.mul (c.sub (h.pick_cv r cu).2))
  rw [sub_self, mul_zero, add_zero] at a
  exact ⟨q, ⟨hq, (h.bid_le r.ready hq).antisymm l⟩, _, a, ep.mono fun e => e.2.2⟩

omit hd f hu in
lemma radial_cv : Cv (radial u.1) (radial z.1) :=
  Cv.post cu.fst_nhds (reg_radial (k := 1) (h.rad_pos hz.1.1)).continuousAt

lemma low : ∃ p, A.Wins p z ∧ Above (riseOf (A.patch b w) u) (riseOf (A.bid p) z) :=
  h.oracle hd f cu hz hu ((h.radial_cv cu hz).prodMk_nhds (cvK 0))

lemma high : ∃ p, A.Wins p z ∧ Above (-riseOf (A.patch b w) u) (-riseOf (A.bid p) z) := by
  simpa only [map_neg, riseOf] using
    h.oracle hd f cu hz hu (((h.radial_cv cu hz).prodMk_nhds (cvK 0)).neg)

lemma rise_bounds : Ev (riseOf (A.patch b w) u ∈ Icc (m/2) (A.slope u.1)) := by
  obtain ⟨p, hp, lo⟩ := h.low hd f cu hz hu
  obtain ⟨q, hq, hi⟩ := h.high hd f cu hz hu
  have c : Cv (A.slope u.1) (A.slope z.1) :=
    cv_eval (Cv.post cu.fst_nhds ((h.reg (h.tube_mem hz.1.1)).continuousAt_fderiv h.k_ne))
      (h.radial_cv cu hz)
  have sharp := (h.sharp hz.1.1).1 z.2 (long hz.2)
  have l := (half_lt_self h.margin).trans_le (sharp _ hp).2.1
  have g := (sharp _ hq).2.2.trans_lt (sub_lt_self _ h.margin)
  exact (lo.ge (cvK _) l).and ((hi.ge c.neg (neg_lt_neg g)).mono fun e => neg_le_neg_iff.mp e)

lemma guard : Ev (A.Guard m (A.patch b w) u) := by
  have r := h.zone_fresh hz
  have mp : 0 < m/4 := by have := h.margin; positivity
  have c := Cv.post cu (h.band_cont hz)
  rcases (abs_nonneg (A.gap z.1)).eq_or_lt with e | lt
  · -- Exactly the value on this collar. No smoothing error here.
    have near := cvLt c (cvK (b/2)) (e ▸ half_pos h.width)
    evt [near, hu] with l g
    have t := h.zone_fresh g
    have j := h.exact_reg g (l.le.trans (half_le_self h.width.le))
    obtain ⟨p, hp⟩ := h.winner t.ready
    intro v hv
    rw [(h.core g l w).fderiv_eq, h.envelope t (j.diff h.one) hp]
    exact (neg_nonpos.mpr (mul_nonneg mp.le (abs_nonneg _))).trans (h.guard_win g hp hv)
  refine Ev.forall_imp.mpr fun v hv => ?_
  have g := h.good.good _ r.ready.1
  obtain ⟨v₀, cv, h₀⟩ := vel_cv (Cv.post cu.fst_nhds g.smooth.continuousAt) g.temporal hv
  obtain ⟨p, hp, lo⟩ := h.oracle hd f cu hz hu
    (((cvK (-s.sign)).smul cv).prodMk_nhds (cvK 1))
  exact lo.ge ((cvK (m/4)).mul c).neg
    ((neg_lt_zero.mpr (mul_pos mp lt)).trans_le (h.guard_win hz hp h₀))

end

lemma safe : Ev (∀ y, A.Base L m y → A.Safe k m (A.patch b w) y) := by
  refine Ev.forall_imp.mpr fun y hy => ?_
  obtain ⟨x, hx, cy⟩ := h.base_limit hy
  refine Ev.and (Ev.forall_imp.mpr fun t ht => ?_) ?_
  · obtain ⟨t₀, ht₀, ct⟩ := exists_cv_mem isCompact_Icc ht
    have c := cy.prodMk_nhds ct
    have i : A.Zone L m (x, t₀) := ⟨hx, ht₀⟩
    have j : Ev (A.Zone L m (y, t)) := hy.and ht
    evt [j, f, h.rise_bounds hd f c i j, h.guard hd f c i j] with k a r g
    refine ⟨(h.patch_data k a.toFold).1, fun e => ?_, r, g⟩
    have l : |A.gap y| < b/2 := by rw [e, abs_zero]; exact half_pos h.width
    rw [(h.core k l w).eq_of_nhds]
    exact h.trace e (h.zone_fresh k).2
  · obtain ⟨p, hp, lo⟩ := h.low hd f (cy.prodMk_nhds (cvK 1))
      ⟨hx, duration₁⟩ (hy.mono fun g => ⟨g, duration₁⟩)
    obtain ⟨q, hq, hi⟩ := h.high hd f (cy.prodMk_nhds (cvK 2))
      ⟨hx, duration₂⟩ (hy.mono fun g => ⟨g, duration₂⟩)
    have a := (half_lt_self h.margin).trans_le ((h.sharp hx.1).2 _ _ hp hq)
    simpa only [sub_eq_add_neg] using (lo.add hi).ge (cvK _) a

end Collar

/-- A smooth cash function satisfying the estimates for duration averaging. -/
lemma Criterion.buffer (h : A.Criterion k L m) : ∃ w, A.Buffer k L m w := by
  obtain ⟨b, c⟩ := h.collar
  obtain ⟨d, cd, pd⟩ := exists_follows (frequently_gt_nhds (0:ℝ))
  obtain ⟨w, f⟩ := Ev.exists_iff.mp (pd.mono fun p => h.net p)
  refine Ev.const_iff.mp ?_
  evt [c.safe cd f, f] with a n
  exact ⟨_, h.extend (c.loop n.loops) a⟩

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Cyl.CertAux.Cast
