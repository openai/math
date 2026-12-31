module

public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Joint.Insert.Generic
public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Joint.Insert.Flatten
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PDESobolevBridge

/-!
# Room insertion (§21.3)

After small preperturbation making a whole disk free of local adjoint kernel
(`Generic`), we can insert donors. See `Defs` for exact specifications. There
are no asymptotic or spacetime considerations in this folder.

* For one insert (`Pocket`), make a Euclidean disk, as in `Flatten`. Now
  insert any donor which is nearly Euclidean on a fixed rim. Splice across
  a very long annulus reaching from the rim to a remaining witness against
  adjoint kernel. The disk is entirely filled by the donor inside the rim.
  In fact works for smoothly varying families, as long as the donor tolerance
  is met by each member; this uses the smooth parametric solver.
* Do any finite number of these in independent locations.
* Reserve an even larger annulus. If the obtained data are perturbed, we can
  restore a smooth vacuum perturbation of the base, unchanged on the exterior:
  simply sew on this larger annulus with the unperturbed base inside.

In particular the donor can itself have internal scales tending to zero
(arbitrarily large data inside the rim), and we make an *exact* copy.
Together with the two-scale Flatten step this replaces one multiscale
elliptic problem spanning the base exterior and the whole donor.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

noncomputable section

section
namespace Joint.Insert
open scoped Extensions.Matrix

open Filter Set SmoothBranching.Constraint SmoothBranching.ADS.Patch
open scoped ContDiff Topology SmoothBranching.FastInstances SmoothBranching.FastInstances.Normed SmoothBranching.FastCLM
open scoped Matrix Matrix.Norms.Elementwise SmoothBranching.FastInstances.Elementwise
sb_fix_matrix

namespace Fill
open SmoothBranching SmoothBranching.Extensions

open Function

def tol (n : ℕ) : ℝ := 1 / (n + 1)

/-- A ball B for which a donation is possible with surgery inside K. -/
structure Pocket (w : Data) (K : Set (V 3)) (B : Ball) (n : ℕ) : Prop where
  radius : 4 * B.r < 1
  sub : B.closed ⊆ K
  fill {d : ℕ} {S : Set (V d)} (op : IsOpen S) {v : V d → Data} (hv : Donors B n (tol n) S v) :
    ∃ u : V d → Data,
      ContDiffOn ℝ ∞ (uncurry u) (S ×ˢ univ) ∧
      ∀ p ∈ S, (u p).SmoothVac ∧ EqOn (u p) w Kᶜ ∧ EqOn (u p) (v p) B.closed

variable {w : Data} {B : Ball} {K U : Set (V 3)}

/-- Zipper spanning the rim tolerates all sufficiently good donors. -/
lemma tolerance (hw : w.SmoothVac) (flat : EqOn w Data.euclidean B.rim)
    {a b : ℝ} (z : Zipper w B.c a b (4*B.r) (outside B.c B.r)) :
    ∀ᶠ n in atTop, ∀ v, Donor B n (tol n) v → z.fit v w := by
  -- Net of all donors
  let I := {p : ℕ × Data // Donor B p.1 (tol p.1) p.2}
  let order (i : I) := i.1.1
  let v (i : I) := i.1.2
  let l := comap order atTop
  have t : Tendsto tol atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  have tv : TendsCOn ∞ l v w B.rim := by
    intro x hx
    have n := B.isOpen_rim.mem_nhds hx
    have h0 : TendsCAt ∞ l (fun i => v i - Data.euclidean) 0 x := by
      refine .infty fun k => PDE.Shrinks.cBall_tendsCAt ?_ n
      intro ε he
      have h := (eventually_ge_atTop k).and (t.eventually (ge_mem_nhds he))
      filter_upwards [tendsto_comap.eventually h] with i hi
      exact (i.2.small.lower hi.1).mono hi.2
    have cd : ContDiffAt ℝ ∞ Data.euclidean x := contDiffAt_const
    refine (h0.add cd.tendsCAt).congr (.of_forall fun _ => sub_add_cancel ..) ?_
    filter_upwards [n] with y hy
    exact (zero_add _).trans (flat hy).symm
  obtain ⟨_, e, sub⟩ := (z.ready (.of_forall fun i : I => i.2.toSmoothVacOn)
    (.of_forall fun _ => hw.on _) tv (fun _ _ => hw.cd.contDiffAt.tendsCAt)).1
  filter_upwards [e] with n hn v hv
  exact sub (a := (⟨(n,v), hv⟩ : I)) hn

lemma small_ball {c : V 3} (hu : U ∈ 𝓝 c) : ∃ b > 0, shell c 0 b ⊆ U := by
  obtain ⟨b, hb, bs⟩ := Metric.nhds_basis_closedBall.mem_iff.mp hu
  exact ⟨b, hb, fun _ hx => bs (Metric.mem_closedBall.mpr (by
    rw [dist_eq_norm]; exact (norm_le_rad _).trans hx.2))⟩

def Rich (w : Data) (U : Set (V 3)) :=
  ∀ T ⊆ U, (interior T).Nonempty → Witness w T

section

variable [ADS.Patch.API]

lemma Rich.shell {c : V 3} {a b : ℝ} (h : Rich w U) (ha : 0 < a) (hab : a < b)
    (s : shell c 0 b ⊆ U) : Witness w (shell c a b) :=
  h _ (fun _ hx => s ⟨rad_nonneg _, hx.2⟩) (region_shell c (ha.trans hab) hab).interior_connected.nonempty

variable [Change.API] [SecondAPI] [Ell.API]

lemma pocket [FlattenAPI] {c : V 3} (hw : w.SmoothVac) (rich : Rich w U)
    (hc : U ∩ K ∈ 𝓝 c) :
    ∃ B, ∀ᶠ n in atTop, Pocket w K B n := by
  obtain ⟨b, hb, sub⟩ := small_ball hc
  obtain ⟨t, ht, htb⟩ := exists_between hb
  obtain ⟨s, hs, hst⟩ := exists_between ht
  obtain ⟨r, hr, hrs⟩ := exists_between hs
  -- r to s pays for the lawn; t to b for installing the donor.
  obtain ⟨d, hd, eq, lawn⟩ := FlattenAPI.flatten hr hrs hw (c := c)
    (rich.shell hr hrs (fun _ hx => (sub ⟨hx.1, hx.2.trans (hst.trans htb).le⟩).1))
  have wit : Witness d (shell c t b) :=
    (rich.shell ht htb (sub.trans inter_subset_left)).congr
      (fun _ hx => (eq (hst.trans_le hx.1)).symm)
  obtain ⟨R, hR, e⟩ := small_ball lawn
  obtain ⟨a, ha, haR, hat, ha1⟩ : ∃ a > 0, a < R ∧ a < t ∧ a < (1:ℝ) := by
    simp only [← lt_min_iff]
    exact exists_between (by positivity)
  let B : Ball := ⟨c, a/4, by positivity⟩
  have ba : B.r < a := by dsimp [B]; linarith only [ha]
  have be : 4*B.r = a := by dsimp [B]; ring
  have flat : EqOn d Data.euclidean B.rim :=
    fun _ hx => e ⟨rad_nonneg _, (hx.2.trans (be.trans_lt haR)).le⟩

  -- Join from a radius between B.r and 4*B.r.
  obtain ⟨m, bm, ma⟩ := exists_between ba
  have mt := ma.trans hat
  obtain ⟨z⟩ := zipper (B.pos.trans bm) (mt.trans htb) (ma.trans_eq be.symm)
    hd (wit.mono fun _ hx => ⟨mt.le.trans hx.1, hx.2⟩)
    (open_outside c B.r) (fun _ hx => bm.trans_le hx.1)
  refine ⟨B, ?_⟩
  filter_upwards [tolerance hd flat z] with n fit
  refine ⟨be.trans_lt ha1, fun _ hx =>
    (sub ⟨rad_nonneg _, le_trans hx ((ba.trans hat).trans htb).le⟩).2,
    fun op v hv => ?_⟩
  refine ⟨_, z.smooth op (fun p hp => fit _ (hv.each p hp)) hv.joint
    (hd.cd.comp contDiff_snd).contDiffOn, fun p hp => ?_⟩
  obtain ⟨vac, left, right⟩ := z.fits (fit _ (hv.each p hp))
  refine ⟨vac, fun x hx => ?_, fun _ hx => left (lt_of_le_of_lt hx bm)⟩
  have h : b < rad (x - c) := lt_of_not_ge fun g => hx (sub ⟨rad_nonneg _, g⟩).2
  exact (right h).trans (eq ((hst.trans htb).trans h))

end

/-! ## Combining independent surgeries -/

variable {ι : Type}

lemma sites [Finite ι] (ho : IsOpen U) (hne : U.Nonempty) :
    ∃ S : ι → Set (V 3),
      (Pairwise fun i j => Disjoint (S i) (S j)) ∧
      ∀ i, IsClosed (S i) ∧ S i ⊆ U ∧ ∃ c, S i ∈ 𝓝 c := by
  obtain ⟨x, hx⟩ := hne
  obtain ⟨n, ni⟩ := Countable.exists_injective_nat ι
  let e := (infinite_of_mem_nhds x (ho.mem_nhds hx)).natEmbedding U
  let p (i : ι) : V 3 := e (n i)
  let near i := {y | ∀ j, i ≠ j → dist y (p i) < dist y (p j)}
  have h (i) : near i ∈ 𝓝 (p i) := by
    change ∀ᶠ y in 𝓝 (p i), ∀ j, i ≠ j → _
    rw [eventually_all]
    intro j
    rw [eventually_all]
    intro hij
    have ne : p i ≠ p j := fun g => hij (ni (e.injective (Subtype.ext g)))
    exact (isOpen_lt (continuous_id.dist continuous_const)
      (continuous_id.dist continuous_const)).mem_nhds (by simp [ne])
  choose S nb cl sub using fun i =>
    exists_mem_nhds_isClosed_subset (inter_mem (h i) (ho.mem_nhds (e (n i)).property))
  refine ⟨S, fun i j hij => disjoint_left.mpr fun y hi hj => ?_, fun i =>
    ⟨cl i, (sub i).trans inter_subset_right, _, nb i⟩⟩
  exact ((sub i hi).1 j hij).not_gt ((sub j hj).1 i hij.symm)

variable [SecondAPI]

lemma together [Finite ι] {S : ι → Set (V 3)}
    (sep : Pairwise fun i j => Disjoint (S i) (S j))
    (cl : ∀ i, IsClosed (S i))
    (s : ∀ i, S i ⊆ U)
    {B : ι → Ball} {n : ℕ} (slots : ∀ i, Pocket w (S i) (B i) n)
    (hw : w.SmoothVac) (uk : U ⊆ K)
    (over : ∀ d : Data, d.SmoothVac → EqOn d w Uᶜ → Over w K d) :
    Ports w K B n (tol n) := by
  classical
  refine ⟨by unfold tol; positivity, fun i => (slots i).radius,
    fun i => (slots i).sub.trans ((s i).trans uk),
    fun i j ne => (sep ne).mono (slots i).sub (slots j).sub,
    fun {d P} op v hv => ?_⟩
  choose u cu hu using fun i => (slots i).fill op (hv i)
  let := Fintype.ofFinite ι
  let z (p : V d) : Data := fun x => (∑ i, (u i p x - w x)) + w x
  have cw : ContDiffOn ℝ ∞ (w ∘ Prod.snd) (P ×ˢ univ) :=
    (hw.cd.comp contDiff_snd).contDiffOn
  have cz : ContDiffOn ℝ ∞ (uncurry z) (P ×ˢ univ) :=
    (ContDiffOn.sum (fun i _ => (cu i).sub cw)).add cw
  refine ⟨_, cz, fun p hp => ?_⟩

  -- Near x, every site not operating at x contributes zero.
  have drop x : ∀ᶠ y in 𝓝 x, ∀ i, x ∉ S i → u i p y - w y = 0 := by
    rw [eventually_all]
    intro i
    rw [eventually_all]
    intro hx
    filter_upwards [(cl i).isOpen_compl.mem_nhds hx] with y hy
    exact sub_eq_zero.mpr ((hu i p hp).2.1 hy)
  have active {x i} (h : x ∈ S i) : z p =ᶠ[𝓝 x] u i p := by
    filter_upwards [drop x] with y hy
    unfold z
    rw [Finset.sum_eq_single_of_mem i (Finset.mem_univ _) (fun j _ ne =>
      hy j (disjoint_right.mp (sep ne) h)), sub_add_cancel]
  have off {x} (h : ∀ i, x ∉ S i) : z p =ᶠ[𝓝 x] w := by
    filter_upwards [drop x] with y hy
    unfold z
    rw [Finset.sum_eq_zero (fun i _ => hy i (h i)), zero_add]
  refine ⟨over _ ⟨contDiffOn_univ.mp (cz.comp (f := fun x => (p,x))
    (contDiffOn_const.prodMk contDiffOn_id) (fun _ hx => ⟨hp, hx⟩)), fun x => ?_⟩
    (fun x hx => (off (fun i h => hx (s i h))).eq_of_nhds),
    fun i x hx => (active ((slots i).sub hx)).eq_of_nhds.trans ((hu i p hp).2.2 hx)⟩
  by_cases h : ∃ i, x ∈ S i
  · obtain ⟨i, h⟩ := h
    exact ((hu i p hp).1.vac x).congr (active h)
  exact (hw.vac x).congr (off (not_exists.mp h))

variable [ADS.Patch.API] [Change.API] [Ell.API]

theorem restore {c : V 3} {base : Data} {a b : ℝ} (ha : 0 < a) (hab : a < b)
    (k : shell c 0 b ⊆ K) (hb : base.SmoothVac) (wit : Witness base (shell c a b))
    (u : Data) (hu : u.SmoothVac) (he : EqOn u base {x | a < rad (x - c)}) :
    Over base K u := by
  have high {x} (hx : x ∈ Kᶜ) : b < rad (x - c) :=
    lt_of_not_ge fun h => hx (k ⟨rad_nonneg _, h⟩)
  refine ⟨hu, fun x hx => he (hab.trans (high hx)), ?_⟩
  intro I l v hv ht
  have ho : IsOpen {x | a < rad (x - c)} :=
    isOpen_lt continuous_const (continuous_rad.comp (continuous_id'.sub continuous_const))
  obtain ⟨z⟩ := zipper ha hab hab hb wit isOpen_univ (subset_univ _)
  obtain ⟨hit, tz⟩ := z.ready
    (.of_forall fun _ => hb.on _) (hv.mono fun _ h => h.on _)
    (fun _ _ => hb.cd.contDiffAt.tendsCAt)
    (fun x hx => (ht x trivial).congr (.of_forall fun _ => rfl)
      (he.eventuallyEq_of_mem (ho.mem_nhds hx.2)))
  exact ⟨_, tz, hit.mono fun _ h =>
    ⟨(z.fits h).1, fun _ hx => ((z.fits h).2.2 (high hx)).symm⟩⟩

variable [FlattenAPI]

theorem room {c : V 3} (hw : w.SmoothVac) (kc : c ∈ interior K)
    (hc : U ∈ 𝓝 c) (rich : Rich w U) : Room w K := by
  obtain ⟨b, hb, sub⟩ := small_ball (inter_mem hc (mem_interior_iff_mem_nhds.mp kc))
  obtain ⟨a, ha, hab⟩ := exists_between hb
  have wr := rich.shell ha hab (sub.trans inter_subset_left)
  have reserve := restore ha hab (sub.trans inter_subset_right) hw wr
  have in_sub : inside c a ⊆ U ∩ K :=
    fun _ hx => sub ⟨rad_nonneg _, (lt_trans hx hab).le⟩
  constructor
  intro ι _
  obtain ⟨S, sep, hS⟩ := sites (ι := ι) (open_inside c a) ⟨c, by change rad _ < a; simpa using ha⟩
  have one i : ∃ B, ∀ᶠ n in atTop, Pocket w (S i) B n := by
    obtain ⟨-, s, q, h⟩ := hS i
    exact pocket hw rich (mem_of_superset h fun _ hx => ⟨(in_sub (s hx)).1, hx⟩)
  choose B h using one
  obtain ⟨n, hn⟩ := (eventually_all.mpr h).exists
  refine ⟨B, _, _, together sep (fun i => (hS i).1) (fun i => (hS i).2.1)
    hn hw (in_sub.trans inter_subset_right) ?_⟩
  exact fun _ g e => reserve _ g (fun x (hx : a < rad (x - c)) => e hx.not_gt)

public theorem complete [GenericAPI] : API where
  room hw hD hc wit hk := by
    obtain ⟨C, v, hC, tv, hv⟩ := GenericAPI.perturb hw hD hc wit
    refine ⟨C, v, hC, tv, fun i => ?_⟩
    obtain ⟨h, e, _, hu, u⟩ := hv i
    exact ⟨h, e, room h hk hu u⟩

end Fill

end Joint.Insert
end

public section
namespace Assembly.Joint
attribute [scoped instance] BlackHoleFormation.Joint.Insert.Fill.complete
end Assembly.Joint

end
end

end OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation
