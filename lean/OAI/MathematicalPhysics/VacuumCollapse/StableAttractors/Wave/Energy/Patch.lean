module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wave.Energy.High
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wave.EnergyNoTop
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wave.Energy.Footprint
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.WaveTransportMetric -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Price -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoLocalHLCalc -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SobCBounds -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SobIntApprox -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SobIntEmbedding -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SobIntJetBound -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SobIntMult -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SobIntPatch -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SobIntSlice -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SobIntTorusBridge -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Torus.SobIntTorusRoll -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SobRDomains -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wave.CauchyPath -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wave.CauchyRegularity -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wave.CauchySolve -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.WaveCoeffAPI -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wave.Energy.Compare -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wave.Energy.Cone -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wave.Energy.Support -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wave.Energy.Wrap -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wave.JetBound.JetPds -- internal
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcFastAdditive

/-!
# Propagation of high regularity (V A6.2)

As for propagation of support, the local statement is descent of bad points
simultaneously through finite sets of spacelike hypersurfaces. Here we also allow the
solution itself to be defined on a closed past side. The proof uses reconstruction in
the local descent windows by extending data to the torus.

Two payoffs (integer Sobolev orders; also smooth case in the qualitative part):

* Qualitative: `launch` (germ existence from high data);
  `descends_high` (key propagation step), `strong_of_high` (interior),
  `bottom_high` (bottom edge), `Footprint.gains` (domain of dependence).
* Quantitative: `trace_estimate` on compact subsets of the interior of a
  solution domain. A bounded spacetime Sobolev norm controls slice norms
  **without loss** (uniform bound given uniform control of the equation).

Shared toolkit (`Rebuild`): wrap coefficients (`extend_box`); solve low
on the torus (`Base`), persist high, and compare; extend data to the torus
(`Periodizer`). In the qualitative part see also `extend_rich`, for high
extension preserving low bounds.
-/

noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wave.Energy

set_option autoImplicit false

open scoped Accelerate FastAdditive

open scoped Price
open Set Filter
open scoped Topology

variable {ι : Type} [Fintype ι]
variable {J : ℕ∞} {Q : QEq ι} {u : X 4 → ι → ℝ} {x : X 4} {D B : Set (X 4)}

-- begin internal

namespace Rebuild
open Wrap

abbrev Fiber (ι : Type) := Option (Fin 4) → ι → ℝ
abbrev Field (ι : Type) := X 4 → ι → ℝ

variable {P : QEq ι} {z : Fiber ι} {v : Field ι} {n : ℕ} {M : ℝ}

abbrev graph (u : Field ι) := jet u (pd 0 u)

lemma graph_cAt (hu : CAt 2 u x) : CAt 1 (graph u) x :=
  hu.jet (hu.pd _ le_rfl)

lemma graph_id (hu : CAt 2 u x) :
    graph u x = (ydata u (x 0)).jet x.tail := by
  rw [jet_ydata, X.cons_tail]
  · rw [X.cons_tail]; exact hu.diff (by decide)

/-! ## Extending local coefficient bounds to flat global bounds -/

structure Match (Q P : QEq ι) (x : X 4) (z : Fiber ι) : Prop where
  wp : Q.wp (x, z none) = P.wp (x, z none)
  low : Q.low (x, z) = P.low (x, z)

lemma Match.acc (h : Match Q P x (graph u x)) :
    Q.acc u x = P.acc u x := by
  have hw : Q.wp (x, u x) = P.wp (x, u x) := h.wp
  exact congrArg₂ (· + ·) (congrArg (fun q : WP => q.acc u x) hw) h.low

/-- Periodic equation with a global bound, including hyperbolicity. -/
structure Flat (n : ℕ) (P : QEq ι) (M : ℝ) : Prop where
  per : QPer univ P
  bd : ∀ y z, QBound n P y z M

lemma Flat.mono (h : Flat n P M) {N} (hle : M ≤ N) : Flat n P N :=
  ⟨h.per, fun y z => (h.bd y z).mono hle⟩

lemma Flat.lower (h : Flat n P M) {m} (hle : m ≤ n) : Flat m P M :=
  ⟨h.per, fun y z => (h.bd y z).lower hle⟩

/-- Equation bound near a fixed jet input. -/
def Box (x : X 4) (z : Fiber ι) (s r : ℝ) (n : ℕ) (Q : QEq ι) (M : ℝ) : Prop :=
  ∀ y, dist y x ≤ s → ∀ z', dist z' z ≤ r → QBound n Q y z' M

section
variable {E F G : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]

lemma pre_fst {f : E → G} (h : ∀ x, JetBound n f x M) (p : E × F) :
    JetBound n (fun q => f q.1) p M :=
  (h _).precomp (L := .fst ℝ E F) (by
    refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun z => ?_
    rw [one_mul]; exact norm_fst_le z)

lemma pre_snd {f : F → G} (h : ∀ x, JetBound n f x M) (p : E × F) :
    JetBound n (fun q => f q.2) p M :=
  (h _).precomp (L := .snd ℝ E F) (by
    refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun z => ?_
    rw [one_mul]; exact norm_snd_le z)

end

/-- One wrapping works simultaneously at all finite orders and bound sizes.
The bound is uniform also in the fiber center on bounded sets. -/
lemma extend_box (ι : Type) [Fintype ι] (x : X 4) {s r : ℝ}
    (hs : 0 < s) (hs' : s ≤ 1) (hr : 0 < r) (B : ℝ) :
    ∃ C : ℕ → ℝ → ℝ, ∀ (Q : QEq ι) (z : Fiber ι), ‖z‖ ≤ B →
      ∃ P : QEq ι,
        (∀ y, dist y x ≤ s/2 → ∀ z', dist z' z ≤ r/2 → Match Q P y z') ∧
        ∀ {n M}, Box x z s r n Q M → Flat n P (C n M) := by
  obtain ⟨w, hw, hp⟩ := wave (d := 4) hs (hs'.trans (one_le_two.trans Real.two_le_pi))
  obtain ⟨q, hq, _⟩ := clamp_zero (E := ι → ℝ) hr
  choose m hm using fun n => hw.c_bound n ‖x‖
  choose k hk using fun n => hq.c_bound n B
  let L n := max (m n) (k n)
  refine ⟨fun n M => max M (n.factorial * M * max 1 (L n) ^ n),
    fun Q z hz => ?_⟩
  let W := Wrap.center w x
  let G i := Wrap.center q (z i)
  let H (u : Fiber ι) (i) := G i (u i)
  let P : QEq ι :=
    { wp := fun p => Q.wp (W p.1, G none p.2)
      low := fun p => Q.low (W p.1, H p.2) }
  refine ⟨P, ?_, ?_⟩
  · intro y hy z' hz'
    have e (i) : G i (z' i) = z' i :=
      hq.c_eq ((dist_le_pi_dist z' z i).trans hz')
    have wy : W y = y := hw.c_eq hy
    exact ⟨(congrArg Q.wp (Prod.ext wy (e none))).symm,
      (congrArg Q.low (Prod.ext wy (funext e))).symm⟩
  · intro n M hb
    have hp' := slice_per (center_per hp x)
    refine ⟨⟨fun t _ u => (hp' t).comp (fun y => Q.wp (y, G none u)),
      fun t _ u => (hp' t).comp (fun y => Q.low (y, H u))⟩, fun y z' => ?_⟩
    have h : QBound n Q (W y) (H z') M :=
      hb _ (hw.c_mem x y) _
        ((dist_pi_le_iff hr.le).mpr fun i => hq.c_mem ..)
    have wj (y) : JetBound n W y (L n) :=
      (hm n x le_rfl y).mono (le_max_left ..)
    have gj (i u) : JetBound n (G i) u (L n) :=
      (hk n _ ((norm_le_pi_norm z i).trans hz) u).mono (le_max_right ..)
    have hj (u) : JetBound n H u (L n) := by
      refine JetBound.pi (wj x).nonneg fun i => ?_
      exact (gj i _).precomp (L := (.proj i : Fiber ι →L[ℝ] ι → ℝ)) (by
        refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v => ?_
        rw [one_mul]
        exact norm_le_pi_norm v i)
    refine ⟨?_, ?_, h.good, (h.mono (le_max_left M _)).elliptic⟩
    · exact (h.wp.comp (x := (y, z' none)) (f := fun p => (W p.1, G none p.2))
        ((pre_fst wj (y, z' none)).prodMk (pre_snd (gj none) _))).mono (le_max_right ..)
    · exact (h.low.comp (x := (y, z')) (f := fun p => (W p.1, H p.2))
        ((pre_fst wj (y, z')).prodMk (pre_snd hj _))).mono (le_max_right ..)

/-- Global periodic extension with bounds at all needed orders. -/
def World (J : ℕ∞) (P : QEq ι) : Prop :=
  ∀ (n : ℕ), ↑n ≤ J → ∃ M, Flat n P M

/-- Two equations agreeing near a jet input. -/
def Same (Q P : QEq ι) (x : X 4) (z : Fiber ι) : Prop :=
  ∀ᶠ p in 𝓝 (x, z), Match Q P p.1 p.2

/-- Extend an equation germ (`SafeAt`) to a `World`. -/
lemma extend_safe (hs : SafeAt J Q x z) :
    ∃ P, World J P ∧ Same Q P x z := by
  let f (p : X 4 × Fiber ι) := (p.1, p.2 none)
  have cf : Continuous f := continuous_fst.prodMk ((continuous_apply _).comp continuous_snd)
  obtain ⟨r, hr, he⟩ := Metric.nhds_basis_closedBall.mem_iff.mp
    (hs.low.and ((cf.tendsto (x, z)).eventually hs.wp))
  have hd := lt_min hr zero_lt_one
  obtain ⟨C, h⟩ := extend_box ι x hd (min_le_right ..) hr ‖z‖
  obtain ⟨P, hm, hb⟩ := h Q z le_rfl
  refine ⟨P, fun n hn => ?_, ?_⟩
  · obtain ⟨M, hM⟩ := exists_qBound_of_isCompact (n := n) (Q := Q)
      (isCompact_closedBall (x, z) r) continuous_fst continuous_snd
      (fun p hy => ⟨(he hy).2.1.lower hn, (he hy).1.lower hn, (he hy).2.2⟩)
    exact ⟨_, hb (M := M) fun y hy v hv =>
      hM (y, v) (max_le (hy.trans (min_le_left ..)) hv)⟩
  · filter_upwards [prod_mem_nhds
      (Metric.closedBall_mem_nhds x (half_pos hd))
      (Metric.closedBall_mem_nhds z (half_pos hr))] with p h
    exact hm _ h.1 _ h.2

/-! ## Torus lifespan and persistence -/

abbrev Data (ι : Type) := YData (ι → ℝ)

/-- Data on the torus with norm bound. -/
structure Has (n : ℕ) (d : Data ι) (M : ℝ) : Prop where
  has : YHas n d
  bound : ynorm n d ≤ M

variable {d : Data ι}

lemma Has.nonneg (h : Has n d M) : 0 ≤ M :=
  (ynorm_nonneg ..).trans h.bound

abbrev I (a r : ℝ) := Icc (a-r) (a+r)

/-- Short-time torus solution at the low baseline regularity.
`Base.compare` identifies it with local solutions. `persist` upgrades,
with bounds; see also `Base.strong` for the qualitative upgrade. -/
structure Base (r M : ℝ) (P : QEq ι) (a : ℝ) (d : Data ι) (v : Field ι) : Prop where
  pos : 0 < r
  low : QSol 10 (I a r) P 0 v
  data : ydata v a = d
  bound : ∀ t ∈ I a r, ynorm 10 (ydata v t) ≤ M

variable {a b r L : ℝ}

lemma mid (a) (hr : 0 < r) : a ∈ Ioo (a-r) (a+r) := ⟨by price, by price⟩
lemma mem_I (a) (hr : 0 < r) : a ∈ I a r := Ioo_subset_Icc_self (mid a hr)

variable (ι) in
/-- Uniform lifespan depending only on baseline bounds. -/
lemma start (M N : ℝ) :
    ∃ r > 0, ∃ L, ∀ {P : QEq ι}, Flat 10 P M →
      ∀ a {d}, Has 10 d N → ∃ v, Base r L P a d v := by
  obtain ⟨L, _, δ, hδ, h⟩ := cauchy_short ι 10 le_rfl 1 (max M N) zero_lt_one
  refine ⟨δ/2, half_pos hδ, L, fun {P} hf a {d} hd => ?_⟩
  obtain ⟨v, hv, e, hb, _⟩ := h (by price only [hδ]) (by price only [])
    (mem_I a (half_pos hδ)) hd.has (le_max_of_le_right hd.bound)
    (hf.per.mono (subset_univ _))
    (fun _ _ _ _ _ => (hf.mono (le_max_left ..)).bd _ _) (f := 0) HPath.zero
    (fun _ _ => (Torus.hnorm_zero _).trans_le (le_max_of_le_right hd.nonneg))
  exact ⟨v, half_pos hδ, hv, e, hb⟩

variable (ι) in
/-- High regularity and bounds on the entire baseline lifespan. -/
lemma persist (hn : 10 ≤ n) (r L M N : ℝ) :
    ∃ C, ∀ {P : QEq ι} {a d v}, Base r L P a d v → Flat n P M → Has n d N →
      QSol n (I a r) P 0 v ∧ ∀ t ∈ I a r, Has n (ydata v t) C := by
  obtain ⟨C, _, h⟩ := cauchy_persistence ι n hn 1 (max (max (2*r) L) (max M N)) zero_lt_one
  refine ⟨C, fun {P a d v} b hf hd => ?_⟩
  rw [← b.data] at hd
  obtain ⟨hv, hb⟩ := h (by price only [b.pos]) (by price only []) (mem_I a b.pos) b.low
    (fun t ht => (b.bound t ht).trans (by price only [])) (hf.per.mono (subset_univ _))
    (fun _ _ _ _ _ => (hf.mono (by price only [])).bd _ _) hd.has
    (hd.bound.trans (by price only [])) HPath.zero
    (fun _ _ => (Torus.hnorm_zero _).trans_le (hd.nonneg.trans (by price only [])))
  exact ⟨hv, fun t ht => ⟨hv.path.has t ht, hb t ht⟩⟩

/-- Torus data with full high regularity. -/
def Rich (J : ℕ∞) (d : Data ι) := ∀ n : ℕ, ↑n ≤ J → YHas n d

lemma Rich.high (hd : Rich J d) (hJ : 16 ≤ J) (p : X 3) :
    HLAt J d.1 p ∧ HLAt (J-1) d.2 p := by
  rw [hlAt_iff, hlAt_iff]
  refine ⟨.of_forall (fun y n hn => (hd n hn).1.hAt y), .of_forall fun y n hn => ?_⟩
  have h : (↑(n+1 : ℕ) : ℕ∞) ≤ J := by
    have : 1 ≤ J := le_trans (by decide) hJ
    rw [Nat.cast_add, Nat.cast_one]
    exact (add_le_add_left hn 1).trans (tsub_add_cancel_of_le this).le
  simpa using (hd _ h).2.hAt y

lemma Base.high (b : Base r L P a d v) (hJ : 16 ≤ J)
    (hp : World J P) (hd : Rich J d) (n : ℕ) (hn : ↑n ≤ J) :
    HNear n v (slab (I a r)) ∧ ∀ t ∈ I a r, YHas n (ydata v t) := by
  let k := max 10 n
  have hl : n ≤ k := le_max_right ..
  have hk : 10 ≤ k := le_max_left ..
  have hk' : (k : ℕ∞) ≤ J := by
    rcases max_choice 10 n with h|h
    · exact (show k = 10 from h) ▸ le_trans (by decide) hJ
    · exact (show k = n from h) ▸ hn
  obtain ⟨M, hf⟩ := hp k hk'
  obtain ⟨C, h⟩ := persist ι hk r L M (ynorm k d)
  have hv := (h b hf ⟨hd _ hk', le_rfl⟩).1
  constructor
  · refine HNear.of_le (hv.hNear (by price only [b.pos]) (by omega) ?_ ?_ ?_) hl
    · exact fun y _ => ((hf.bd y (graph v y)).wp.lower (Nat.sub_le ..)).smooth
    · exact fun y _ => ((hf.bd y _).low.lower (Nat.sub_le ..)).smooth
    · exact COn.hNear fun _ _ => contDiffAt_const
  · exact fun t ht => (hv.path.has t ht).lower hl

lemma Base.eq (b : Base r L P a d v) (hx : x 0 ∈ I a r) :
    pds [0, 0] v x = P.acc v x := by
  rw [b.low.eqn x hx, Pi.zero_apply, add_zero]

/-- Given richness of the data and high equation bounds,
the baseline solution gives a `Strong` germ. It also solves any
equation agreeing appropriately with the periodic one. -/
lemma Base.strong (b : Base r L P a d v) (hJ : 16 ≤ J)
    (hp : World J P) (hd : Rich J d)
    (hx : x 0 ∈ Ioo (a-r) (a+r)) (hs : Same Q P x (graph v x)) :
    Strong J Q v x := by
  have hn := b.high hJ hp hd
  have hn' : slab (I a r) ∈ 𝓝 x :=
    (continuous_apply 0).continuousAt (Icc_mem_nhds hx.1 hx.2)
  refine ⟨hlAt_iff.mpr ?_, ?_, ?_⟩
  · exact (eventually_eventually_nhds.mpr hn').mono
      fun y hy n hk => (hn n hk).1.hAt hy
  · have cv := graph_cAt (b.low.smooth x (mem_of_mem_nhds hn'))
    filter_upwards [hn', (tendsto_id.prodMk_nhds cv.continuousAt).eventually hs] with y hy e
    exact (b.eq hy).trans e.acc.symm
  · filter_upwards [hn'] with y hy
    have : Rich J (ydata v (y 0)) := fun n hk => (hn n hk).2 _ hy
    exact this.high hJ _

def Agree (d f : Data ι) (p : X 3) : Prop := d.1 p = f.1 p ∧ d.2 p = f.2 p

/-- Compare a local solution and a torus solution on an admissible window. -/
lemma Base.compare (hb : Base r L P a d v) {s : Set (X 4)}
    (hp : Flat 10 P M)
    (hs : Window (uIcc a b) s) (hi : closure s ⊆ slab (I a r))
    (hex : Escapes (fun y => (P.wp (y, u y)).metric) (Real.sign (b-a)) s)
    (hu : COn 2 u (closure s))
    (he : ∀ y ∈ closure s, pds [0, 0] u y = P.acc u y)
    (ha : ∀ y ∈ closure s, y 0 = a → Agree d (ydata u a) y.tail) :
    EqOn (graph u) (graph v) (closure s) := by
  have hf y := hp.bd y (graph u y)
  refine quasi_agree hs hu (fun y hy => hb.low.smooth y (hi hy)) (Q := P)
    (fun y _ => (hf y).wp.smooth.lower (by decide))
    (fun y _ => (hf y).good)
    (fun y _ => (hf y).low.smooth.lower (by decide)) ?_ hex ?_
  · intro y hy
    rw [he y (subset_closure hy), hb.eq (hi (subset_closure hy)), sub_self, sub_self]
  · rintro y hy rfl
    have h := ha y (subset_closure hy) rfl
    rw [← hb.data] at h
    exact ⟨by simpa [ydata, slice] using h.1.symm, by simpa [ydata, slice] using h.2.symm⟩

/-! ## Data extension -/

section DataAux

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
section
variable {k : ℕ}
variable {f g : X k → E} {S T : Set (X k)}

/-- Sobolev regularity and bound on a set. -/
structure On (n : ℕ) (S : Set (X k)) (f : X k → E) (M : ℝ) : Prop where
  has : HOn n f S
  bound : hNorm n f S ≤ M

omit [FiniteDimensional ℝ E] in
lemma On.mono (h : On n S f M) (hle : M ≤ L) : On n S f L :=
  ⟨h.has, h.bound.trans hle⟩

lemma On.add (h : On n S f M) (h' : On n S g L) : On n S (f+g) (M+L) :=
  ⟨h.has.add h'.has, (h.has.mem.norm_add_le h'.has.mem).trans (add_le_add h.bound h'.bound)⟩

lemma On.subset (h : On n S f M) (hs : T ⊆ S) : On n T f M :=
  ⟨h.has.mono hs, (h.has.mem.norm_mono hs).trans h.bound⟩

lemma On.congr (h : On n S f M) (he : EqOn f g S) : On n S g M :=
  ⟨h.has.congr he,
    (h.has.mem.norm_congr ((MeasureTheory.ae_restrict_mem isOpen_interior.measurableSet).mono
      fun _ hy => he (interior_subset hy))).symm.trans_le h.bound⟩

omit [FiniteDimensional ℝ E] in
lemma On.nonneg (h : On n S f M) : 0 ≤ M :=
  (hNorm_nonneg ..).trans h.bound

lemma On.cutoff {χ : X k → ℝ} (hχ : CBd n χ L) (h : On n S f M) :
    On n S (fun y => χ y • f y) ((1 + 2*k)^n * L * M) := by
  have hc : COn n χ (interior S) := fun x _ => hχ.cAt x
  have hL := hχ.nonneg
  exact ⟨⟨h.has.mem.cutoff hc (fun w hw x _ => hχ.bound w hw x),
    hχ.continuous.continuousOn.smul h.has.continuousOn⟩,
    (h.has.mem.norm_cutoff hc hL (fun w hw x _ => hχ.bound w hw x)).trans
      (mul_le_mul_of_nonneg_left h.bound (by positivity))⟩

end

variable {f : X 3 → E} {S : Set (X 3)}

lemma finite_cd {χ : X 3 → ℝ} (h : WTest S χ) (n : ℕ) : ContDiff ℝ n χ :=
  h.smooth.of_le (by exact_mod_cast (le_top : (n : ℕ∞) ≤ ⊤))

/-- Approximate at low order, then cut back in the high-regularity region.
No deterioration of low bounds as the margin tends to zero. -/
lemma enrich (hf : On n S f M) (hS : HGeom S L) (hJ : 7 ≤ J)
    {K : Set (X 3)} (hc : IsCompact K) (hk : ∀ x ∈ K, HLAt J f x) :
    ∃ v, On n S v (M+1) ∧ (∀ x, HLAt J v x) ∧ EqOn v f K := by
  obtain ⟨χ, hχ, he, _⟩ := exists_wtest_one hc
    (s := {x | HLAt J f x})
    (fun x hx => mem_interior_iff_mem_nhds.mpr (hk x hx).eventually)
  obtain ⟨R, hR⟩ := CBd.exists_of_compact hχ.compact (finite_cd hχ n)
  obtain ⟨u, hu, ht⟩ := hf.has.mem.approx hS
  have hb := (CBd.const (1 : ℝ)).sub hR
  let C := (1 + 2*↑(3 : ℕ))^n * (‖(1 : ℝ)‖ + R)
  obtain ⟨j, hj⟩ := ((ht.const_mul C).eventually (ge_mem_nhds
    (show C * 0 < 1 by simp))).exists
  let v := f + fun y => (1 - χ y) • ((u j - f) y)
  refine ⟨v, hf.add ?_, ?_, fun y hy => ?_⟩
  · have hsub := ((hu j).2.2.mono (subset_univ S)).sub hf.has
    exact (On.cutoff hb ⟨hsub, le_rfl⟩).mono hj
  · intro x
    have hu' : HLAt J (u j) x := hlAt_of_cAt (.of_forall fun _ =>
      (hu j).1.contDiffAt.of_le (WithTop.coe_le_coe.mpr le_top))
    by_cases hx : x ∈ tsupport χ
    · have hh : HLAt J f x := show x ∈ {x | HLAt J f x} from interior_subset (hχ.supp hx)
      have hg : HLAt J χ x := hlAt_of_cAt (.of_forall fun _ => hχ.cAt)
      exact hh.add ((hlAt_const.sub hg).smul (hu'.sub hh) (le_trans (by decide) hJ))
    · refine hu'.congr ?_
      filter_upwards [notMem_tsupport_iff_eventuallyEq.mp hx] with y hy
      simp [v, hy]
  · simp [v, (he y hy).self_of_nhds]

/-- Data extension to the torus, with bounds of all orders.
One fixed extension handles both high regularity and low bounds. -/
structure Periodizer (p : X 3) (r : ℝ) (F : (X 3 → E) → X 3 → E) : Prop where
  eq (f : X 3 → E) : EqOn (F f) f (Metric.closedBall p (r/2))
  bound (n : ℕ) (M : ℝ) : ∃ C, ∀ {f}, On n (Metric.closedBall p r) f M →
    Torus.Bd n (F f) C

variable {p : X 3} {F : (X 3 → E) → X 3 → E}

open Torus in
/-- Construct a periodizer by cutoff and rolling up. -/
lemma periodizer (p : X 3) (hr : 0 < r) (hr' : r ≤ 1) :
    ∃ F : (X 3 → E) → X 3 → E, Periodizer p r F := by
  obtain ⟨χ, hχ, he, _⟩ := exists_wtest_one (isCompact_closedBall p (r/2))
    (((Metric.closedBall_subset_ball (half_lt_self hr))).trans
      (interior_maximal Metric.ball_subset_closedBall Metric.isOpen_ball))
  refine ⟨fun f => roll (χ • f), ?_, ?_⟩
  · intro f x hx
    have hrπ := hr'.trans_lt (one_lt_two.trans_le Real.two_le_pi)
    have hs : χ.support ⊆ Metric.ball p Real.pi :=
      (subset_tsupport χ).trans ((hχ.supp.trans interior_subset).trans
        (Metric.closedBall_subset_ball hrπ))
    exact roll_cutoff_eq hs f (he x hx).self_of_nhds
  · intro n M
    obtain ⟨C, hC, h⟩ := roll_cutoff_bound E (finite_cd hχ n) hχ.compact hχ.supp
    exact ⟨C * M, fun hf => (h hf.has).mono (mul_le_mul_of_nonneg_left hf.bound hC)⟩

omit [FiniteDimensional ℝ E] in
lemma Periodizer.has (h : Periodizer p r F) (hf : HOn n f (Metric.closedBall p r)) :
    Torus.Has n (F f) := by
  obtain ⟨_, hb⟩ := h.bound n (hNorm n f (Metric.closedBall p r))
  exact (hb ⟨hf, le_rfl⟩).1

end DataAux

/-- Local version of `Has` for data not necessarily periodic. -/
structure YOn (n : ℕ) (S : Set (X 3)) (d : Data ι) (M : ℝ) : Prop where
  fst : On n S d.1 M
  snd : On (n-1) S d.2 M

variable {S T : Set (X 3)} {p : X 3} {f : Data ι}

lemma YOn.mono (h : YOn n S d M) (hle : M ≤ L) : YOn n S d L :=
  ⟨h.fst.mono hle, h.snd.mono hle⟩

lemma YOn.subset (h : YOn n S d M) (hs : T ⊆ S) : YOn n T d M :=
  ⟨h.fst.subset hs, h.snd.subset hs⟩

lemma YOn.congr (h : YOn n S d M) (he : ∀ p ∈ S, Agree d f p) : YOn n S f M :=
  ⟨h.fst.congr (fun _ hp => (he _ hp).1), h.snd.congr (fun _ hp => (he _ hp).2)⟩

abbrev Disk := Metric.closedBall (α := X 3)

abbrev ExtOp (ι : Type) := (X 3 → ι → ℝ) → X 3 → ι → ℝ

def extend (F : ExtOp ι) (d : Data ι) : Data ι := (F d.1, F d.2)

variable {F : ExtOp ι}

lemma Periodizer.agree (h : Periodizer p r F) {q} (hq : q ∈ Disk p (r/2)) :
    Agree (extend F d) d q := ⟨h.eq _ hq, h.eq _ hq⟩

lemma Periodizer.cost (h : Periodizer p r F) (n : ℕ) (M : ℝ) :
    ∃ C, ∀ {d}, YOn n (Disk p r) d M → Has n (extend F d) C := by
  obtain ⟨A, hA⟩ := h.bound n M
  obtain ⟨B, hB⟩ := h.bound (n-1) M
  exact ⟨max A B, fun hd =>
    ⟨⟨(hA hd.fst).1, (hB hd.snd).1⟩, max_le_max (hA hd.fst).2 (hB hd.snd).2⟩⟩

/-- Local high regularity of data. -/
def High (J : ℕ∞) (d : Data ι) (p : X 3) :=
  HLAt J d.1 p ∧ HLAt (J-1) d.2 p

lemma Periodizer.rich (h : Periodizer p r F) (hd : ∀ y ∈ Disk p r, High J d y) :
    Rich J (extend F d) := by
  intro n hn
  have hn' : (↑(n-1 : ℕ) : ℕ∞) ≤ J-1 := by
    rw [ENat.natCast_sub]
    exact tsub_le_tsub_right hn _
  exact ⟨h.has (hOn_of_hAt (isCompact_closedBall ..)
      (fun y hy => hlAt_coe.mp ((hd y hy).1.of_le hn))),
    h.has (hOn_of_hAt (isCompact_closedBall ..)
      (fun y hy => hlAt_coe.mp ((hd y hy).2.of_le hn')))⟩

lemma disk_geom {k : ℕ} (x : X k) (hr : 0 < r) : ∃ L, HGeom (Metric.closedBall x r) L :=
  (lipDomain_closedBall x hr).hGeom Metric.isBounded_closedBall

variable (ι) in
/-- Simultaneously budget for data extension from all compact subsets K
of a smaller disk. Given high regularity near K and low bounds on the
large disk, get high regularity globally and a low bound independent of K. -/
lemma extend_rich (p : X 3) (hr : 0 < r) (hr' : r ≤ 1) (hJ : 16 ≤ J) (M : ℝ) :
    ∃ C, ∀ {K}, IsCompact K → K ⊆ Disk p (r/2) →
      ∀ {d : Data ι}, YOn 10 (Disk p r) d M → (∀ y ∈ K, High J d y) →
        ∃ e, Rich J e ∧ Has 10 e C ∧ ∀ y ∈ K, Agree e d y := by
  obtain ⟨F, h⟩ := periodizer (E := ι → ℝ) p hr hr'
  obtain ⟨L, hg⟩ := disk_geom p hr
  obtain ⟨C, hc⟩ := h.cost 10 (M+1)
  refine ⟨C, fun {K} hk hi {d} hd hh => ?_⟩
  obtain ⟨f, hf, hf', ef⟩ := enrich hd.fst hg (le_trans (by decide) hJ) hk
    (fun y hy => (hh y hy).1)
  obtain ⟨g, hg, hg', eg⟩ := enrich hd.snd hg
    (le_trans (by decide) (tsub_le_tsub_right hJ 1)) hk (fun y hy => (hh y hy).2)
  exact ⟨extend F (f, g), h.rich (fun y _ => ⟨hf' y, hg' y⟩), hc ⟨hf, hg⟩,
    fun y hy => ⟨(h.eq f (hi hy)).trans (ef hy), (h.eq g (hi hy)).trans (eg hy)⟩⟩

open MeasureTheory

lemma disk_on (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {S : Set (X 3)} (hs : IsCompact S) (n : ℕ) (M : ℝ) :
    ∃ C, ∀ {f : X 3 → E}, (∀ y ∈ S, JetBound n f y M) → On n S f C := by
  have hb : volume (interior S) ≠ ⊤ :=
    ((measure_mono interior_subset).trans_lt hs.measure_lt_top).ne
  refine ⟨Real.sqrt (hWords 3 n).card * Real.sqrt (volume.real (interior S)) * max 0 M,
    fun {f} hf => ?_⟩
  have hc : COn n f S := fun y hy => (hf y hy).smooth
  exact ⟨hc.hOn hs, (hNorm_jet (fun y hy => hc y (interior_subset hy)) hb
    (fun w hw y hy => ((hf y (interior_subset hy)).pds (m := 0) w (by omega)).norm_le.trans
      (le_max_right ..)) (le_max_left ..)).2⟩

variable (ι) in
/-- Uniform low data bound from a jet bound. -/
lemma disk_yon (p : X 3) (r M : ℝ) :
    ∃ C, ∀ {u : Field ι} {t}, (∀ y ∈ Disk p r, JetBound 10 u (X.cons t y) M) →
      YOn 10 (Disk p r) (ydata u t) C := by
  obtain ⟨A, hA⟩ := disk_on (ι → ℝ) (isCompact_closedBall p r) 10 M
  obtain ⟨B, hB⟩ := disk_on (ι → ℝ) (isCompact_closedBall p r) 9 M
  exact ⟨max A B, fun hu =>
    ⟨(hA (fun y hy => (hu y hy).slice)).mono (le_max_left ..),
     (hB (fun y hy => ((hu y hy).pd (m := 9) 0 le_rfl).slice)).mono (le_max_right ..)⟩⟩

/-! ## Qualitative high propagation -/

lemma World.solve (hp : World J P) (hJ : 16 ≤ J) (hd : Rich J d) (a : ℝ) :
    ∃ v r L, Base r L P a d v := by
  have hl : (↑(10 : ℕ) : ℕ∞) ≤ J := le_trans (by decide) hJ
  obtain ⟨M, hM⟩ := hp _ hl
  obtain ⟨r, _, L, h⟩ := start ι M (ynorm 10 d)
  obtain ⟨v, hv⟩ := h hM a ⟨hd _ hl, le_rfl⟩
  exact ⟨v, _, _, hv⟩

lemma ae_floor (hJ : 16 ≤ J) (u : Field ι) :
    ∀ᵐ a : ℝ, ∀ y : X 4, y 0 = a → HLAt J u y → High J (ydata u a) y.tail := by
  filter_upwards [ae_hlAt_slice J u, ae_hlAt_slice (J-1) (pd 0 u)] with a h1 h2
  rintro y rfl hy
  refine ⟨h1 y.tail (by simpa using hy), h2 y.tail ?_⟩
  rw [X.cons_tail]
  exact hy.pd (le_trans (by decide) hJ)
    (tsub_add_cancel_of_le (le_trans (by decide) hJ)).le _

lemma pick {p q : ℝ → Prop} {s} (hp : ∀ᶠ a in 𝓝[<] s, p a)
    (hq : ∀ᵐ a, q a) : ∃ a, p a ∧ q a := by
  obtain ⟨t, ht, he⟩ := mem_nhdsLT_iff_exists_Ioo_subset.mp hp
  by_contra! h
  have hz : volume (Ioo t s) = 0 :=
    measure_mono_null (fun y hy => h y (he hy)) hq
  exact (isOpen_Ioo.measure_pos volume (nonempty_Ioo.mpr ht)).ne' hz

/-- There is a uniform low bound available for local data on nearby slices. -/
lemma near_low (hu : CAt 10 u x) :
    ∃ r > 0, r ≤ 1 ∧ ∃ C, ∀ᶠ a in 𝓝 (x 0), YOn 10 (Disk x.tail r) (ydata u a) C := by
  have hu' : CAt (↑(10 : ℕ)) u x := by simpa using hu
  obtain ⟨r, hr, h⟩ := Metric.nhds_basis_closedBall.mem_iff.mp hu'.ev_nat
  obtain ⟨M, hM⟩ := exists_jetBound_of_isCompact (isCompact_closedBall x r)
    (n := 10) (f := u) (fun _ hy => h hy)
  obtain ⟨C, hC⟩ := disk_yon ι x.tail (min r 1) M
  refine ⟨_, lt_min hr zero_lt_one, min_le_right .., C, ?_⟩
  filter_upwards [Metric.closedBall_mem_nhds (x 0) hr] with a ha
  refine hC (fun y hy => hM _ ?_)
  rw [Metric.mem_closedBall, cone_dist]
  simp only [X.cons_zero, X.tail_cons]
  rw [← dist_eq_norm]
  exact max_le ha ((Metric.mem_closedBall.mp hy).trans (min_le_left ..))

lemma Same.ev (hs : Same Q P x (graph u x)) (hu : CAt 2 u x) :
    ∀ᶠ y in 𝓝 x, Match Q P y (graph u y) :=
  (tendsto_id.prodMk_nhds (graph_cAt hu).continuousAt).eventually hs

/--
Find a window from nearby data. Its base lies outside B in the interior; choose a
generic base time so that points there have high-order data germs. Allow an
arbitrary germ condition on the window, an arbitrary germ condition on the base
time and an arbitrary upper bound on the time from base to any point in the window
(or its closure).
-/
lemma window_high (hJ : 16 ≤ J) (hx : x ∈ D) {g : X 4 → Mat 4}
    (spot : Chop.Spot g x) (hf : PastFace (g x) D x) (hn : ¬ Descends (g x) B x)
    (hg : ∀ᶠ y in 𝓝[interior D] x, y ∉ B → HLAt J u y)
    {T : ℝ} (hT : 0 < T) {low : ℝ → Prop} (hl : ∀ᶠ a in 𝓝 (x 0), low a)
    {ok : X 4 → Prop} (ho : ∀ᶠ y in 𝓝[D] x, ok y) :
    ∃ a b s, Chop.Frame g a b s ∧ closure s ∈ 𝓝[D] x ∧ low a ∧
      (∀ y ∈ closure s, y 0 ∈ Ioo (a-T) (a+T)) ∧
      (∀ y ∈ closure s, ok y) ∧
      (∀ y ∈ closure s, y 0 = a → High J (ydata u a) y.tail) := by
  have : ∀ᶠ p : ℝ × X 4 in 𝓝 (x 0, x), p.2 0 ∈ Ioo (p.1-T) (p.1+T) := by
    have ct : Continuous (fun p : ℝ × X 4 => p.2 0) :=
      (continuous_apply _).comp continuous_snd
    exact ((isOpen_lt (continuous_fst.sub continuous_const) ct).inter
      (isOpen_lt ct (continuous_fst.add continuous_const))).mem_nhds
        ⟨by simpa using hT, by simpa using hT⟩
  obtain ⟨V, hv, U, hu, small⟩ := mem_nhds_prod_iff.mp this
  have loc := spot.localize hx hf hn (inter_mem hu (inter_mem
    (eventually_nhdsWithin_iff.mp ho) (eventually_nhdsWithin_iff.mp hg)))
  obtain ⟨a, ⟨⟨b, s, hs, near, sub, floor⟩, ha, hv⟩, hall⟩ :=
    pick (loc.and ((hl.and (eventually_mem_set.mpr hv)).filter_mono nhdsWithin_le_nhds))
      (ae_floor hJ u)
  refine ⟨a, b, s, hs, near, ha,
    (fun y hy => @small (a, y) ⟨hv, (sub hy).1.1⟩),
    (fun y hy => (sub hy).1.2.1 (sub hy).2), fun y hy e => ?_⟩
  obtain ⟨hy', hyb⟩ := floor y hy e
  exact hall y e ((sub hy).1.2.2 hy' hyb)

end Rebuild
open Rebuild

-- end internal

/-! ## Qualitative results -/

public theorem Strong.eventually (h : Strong J Q u x) :
    ∀ᶠ y in 𝓝 x, Strong J Q u y := /-impl-/ by
  filter_upwards [h.high.eventually, h.solves.eventually_nhds,
    h.slices.eventually_nhds] with y h1 h2 h3
  exact ⟨h1, h2, h3⟩

public theorem Gains.eventually (h : Gains J Q u D x) :
    ∀ᶠ y in 𝓝 x, Gains J Q u D y := /-impl-/ by
  obtain ⟨v, hv, e⟩ := h
  filter_upwards [hv.eventually, ((eventually_nhdsWithin_iff.mp e).eventually_nhds)]
    with y hy ee
  exact ⟨v, hy, eventually_nhdsWithin_iff.mpr ee⟩

/-- Local existence from high-order data germs. -/
public theorem launch (hJ : 16 ≤ J) {d : YData (ι → ℝ)}
    (h₁ : HLAt J d.1 x.tail) (h₂ : HLAt (J-1) d.2 x.tail)
    (hs : SafeAt J Q x (d.jet x.tail)) :
    ∃ u, Strong J Q u x ∧
      slice u (x 0) =ᶠ[𝓝 x.tail] d.1 ∧ slice (pd 0 u) (x 0) =ᶠ[𝓝 x.tail] d.2 := /-impl-/ by
  obtain ⟨P, hP, hm⟩ := extend_safe hs
  obtain ⟨r, hr, he⟩ := Metric.nhds_basis_closedBall.mem_iff.mp
    (h₁.eventually.and h₂.eventually)
  have hr' := lt_min hr zero_lt_one
  obtain ⟨F, h⟩ := periodizer (E := ι → ℝ) x.tail hr' (min_le_right ..)
  have hh : Rich J (extend F d) := h.rich
    (fun y hy => he (Metric.closedBall_subset_closedBall (min_le_left ..) hy))
  obtain ⟨v, T, L, b⟩ := hP.solve hJ hh (x 0)
  have hag : ∀ᶠ y in 𝓝 x.tail, Agree (ydata v (x 0)) d y := by
    rw [b.data]
    filter_upwards [Metric.closedBall_mem_nhds x.tail (half_pos hr')] with y hy
    exact h.agree hy
  have ej : graph v x = d.jet x.tail :=
    (graph_id (b.low.smooth x (mem_I _ b.pos))).trans
      (YData.jet_congr (hag.mono fun _ hy => hy.1) hag.self_of_nhds.2)
  exact ⟨v, b.strong hJ hP hh (mid _ b.pos) (ej.symm ▸ hm),
    hag.mono fun _ hy => hy.1, hag.mono fun _ hy => hy.2⟩

/--
A point with no local high-order solution extension must have predecessors in B, if
nearby interior points outside B have even just local *spacetime* high regularity.
-/
public theorem descends_high (hJ : 16 ≤ J) (hx : x ∈ D)
    (hf : PastFace (Q.wp (x, u x)).metric D x)
    (hu : CAt 10 u x)
    (hs : SafeAt J Q x (jet u (pd 0 u) x))
    (he : ∀ᶠ y in 𝓝[D] x, pds [0, 0] u y = Q.acc u y)
    (hb : ¬ Gains J Q u D x)
    (hg : ∀ᶠ y in 𝓝[interior D] x, y ∉ B → HLAt J u y) :
    Descends (Q.wp (x, u x)).metric B x := /-impl-/ by
  -- Choose extension and a uniform lifespan. This must not use any high data bounds.
  obtain ⟨P, hP, hm⟩ := extend_safe hs
  have cu : CAt 2 u x := hu.lower (by decide)
  have wp : Q.wp (x, u x) = P.wp (x, u x) := (hm.ev cu).self_of_nhds.wp
  rw [wp] at hf ⊢
  obtain ⟨M, hM⟩ := hP 10 (le_trans (by decide) hJ)
  obtain ⟨r, hr, hr', C, hC⟩ := near_low hu
  obtain ⟨N, hN⟩ := extend_rich ι x.tail hr hr' hJ C
  obtain ⟨T, hT, L, hL⟩ := start ι M N

  by_contra hn
  -- Localize in a small neighborhood, with floor avoiding B.
  let p (y) := P.wp (y, u y)
  have hwp := hM.bd x (graph u x)
  have spot := Chop.spot_of (p := p)
    (hwp.wp.smooth.continuousAt.comp (f := fun y => (y, u y))
      (continuousAt_id.prodMk cu.continuousAt)) hwp.good
  have ok : ∀ᶠ y in 𝓝[D] x, CAt 2 u y ∧ y.tail ∈ Disk x.tail (r/2) ∧
      pds [0, 0] u y = P.acc u y := by
    rw [eventually_nhdsWithin_iff]
    filter_upwards [cu.ev (by decide), X.continuous_tail.continuousAt
        (Metric.closedBall_mem_nhds x.tail (half_pos hr)),
      eventually_nhdsWithin_iff.mp he, hm.ev cu] with y cy dy ee mm hy
    exact ⟨cy, dy, (ee hy).trans mm.acc⟩
  obtain ⟨a, b, s, hs, near, low, time, ok, floor⟩ :=
    window_high hJ hx spot hf hn hg hT hC ok
  let K := X.tail '' (closure s ∩ {y | y 0 = a})
  have hk : IsCompact K :=
    (hs.win.bounded.isCompact_closure.inter_right
      (isClosed_eq (continuous_apply 0) continuous_const)).image X.continuous_tail
  have hi : K ⊆ Disk x.tail (r/2) := by
    rintro _ ⟨y, hy, rfl⟩
    exact (ok y hy.1).2.1
  have high : ∀ q ∈ K, High J (ydata u a) q := by
    rintro _ ⟨y, ⟨hy, e⟩, rfl⟩
    exact floor y hy e

  -- Reconstruct, then use the comparison on the localized window.
  obtain ⟨d, hd, hd', hag⟩ := hN hk hi low high
  obtain ⟨v, hv⟩ := hL hM a hd'
  have hag' : graph u =ᶠ[𝓝[D] x] graph v := by
    refine Filter.eventuallyEq_of_mem near (hv.compare hM hs.win' ?_ hs.ex'
      (fun y hy => (ok y hy).1)
      (fun y hy => (ok y hy).2.2)
      (fun y hy e => hag y.tail ⟨y, ⟨hy, e⟩, rfl⟩))
    exact fun y hy => Ioo_subset_Icc_self (time y hy)
  have e := hag'.eq_of_nhdsWithin hx
  exact hb ⟨v, hv.strong hJ hP hd (time _ (mem_of_mem_nhdsWithin hx near)) (e ▸ hm), hag'⟩

/-- Interior high spacetime regularity implies full `Strong`, i.e., slices too. -/
public theorem strong_of_high (hJ : 16 ≤ J)
    (hu : HLAt J u x)
    (hs : SafeAt J Q x (jet u (pd 0 u) x))
    (he : ∀ᶠ y in 𝓝 x, pds [0, 0] u y = Q.acc u y) :
    Strong J Q u x := /-impl-/ by
  have : Gains J Q u univ x := by
    by_contra hb
    have hd := descends_high (B := ∅) hJ (mem_univ x) (PastFace.of_mem univ_mem)
      (hu.cAt (le_trans (by decide) hJ)) hs (by simpa using he) hb
      ((hu.eventually.filter_mono nhdsWithin_le_nhds).mono fun _ h _ => h)
    simpa using hd ∅ (by simp)
  obtain ⟨v, hv, e⟩ := this
  rw [nhdsWithin_univ] at e
  refine ⟨hu, he, ?_⟩
  filter_upwards [hv.slices, e.eventually_nhds] with y hy ey
  have hc := (slice_lim (show y ∈ slab univ from mem_univ _)).mono_right nhdsWithin_le_nhds
  exact ⟨hy.1.congr ((hc.eventually ey).mono fun _ h => congrFun h none),
    hy.2.congr ((hc.eventually ey).mono fun _ h => congrFun h (some 0))⟩

/-- Gain regularity at the bottom edge of a region cut out by spacelike barriers.
Only need high data germs agreeing in first jets along the edge. Launch a
strong solution, then apply support propagation to the difference. -/
public theorem bottom_high (hJ : 16 ≤ J) (hx : x ∈ D)
    (hf : ∃ s : Set (X 4), PastFace (Q.wp (x, u x)).metric s x ∧
      ∀ᶠ y in 𝓝 x, y ∈ D ↔ y ∈ s ∧ x 0 ≤ y 0)
    (hu : CAt 2 u x)
    (hs : SafeAt J Q x (jet u (pd 0 u) x))
    (he : ∀ᶠ y in 𝓝[D] x, pds [0, 0] u y = Q.acc u y)
    {d : YData (ι → ℝ)}
    (h₁ : HLAt J d.1 x.tail) (h₂ : HLAt (J-1) d.2 x.tail)
    (hm : ∀ᶠ y in 𝓝[D] x, y 0 = x 0 → jet u (pd 0 u) y = d.jet y.tail) :
    Gains J Q u D x := /-impl-/ by
  obtain ⟨v, hv, e₁, e₂⟩ := launch hJ (d := d) h₁ h₂
    (show SafeAt J Q x _ from (hm.self_of_nhdsWithin hx rfl) ▸ hs)
  have cu := (hu.ev (by decide)).filter_mono (nhdsWithin_le_nhds (s := D))
  have cv : ∀ᶠ y in 𝓝[D] x, CAt 2 v y :=
    ((hv.high.cAt (le_trans (by decide) hJ)).ev (by decide)).filter_mono nhdsWithin_le_nhds
  suffices h : graph (u-v) =ᶠ[𝓝[D] x] 0 by
    refine ⟨v, hv, ?_⟩
    filter_upwards [cu, cv, h] with y h₁ h₂ e
    exact sub_eq_zero.mp ((jet_pd_sub h₁ h₂).symm.trans e)
  refine bottom_wave (p := fun y => Q.wp (y, u y)) hx hf ?_ ?_
  · have hw := (tendsto_id.prodMk_nhds hu.continuousAt).eventually hs.wp
    have hl := (tendsto_id.prodMk_nhds (graph_cAt hu).continuousAt).eventually hs.low
    have eqs := he.and (hv.solves.filter_mono nhdsWithin_le_nhds)
    have h1 : 1 ≤ J := le_trans (by decide) hJ
    refine ⟨_, ((cu.and cv).and eqs).and ((hw.and hl).filter_mono nhdsWithin_le_nhds),
      quiet_sub (Q := Q) (fun _ hy => hy.1.1.1) (fun _ hy => hy.1.1.2)
        (fun _ hy => hy.2.1.1.lower h1) (fun _ hy => hy.2.1.2) (fun _ hy => hy.2.2.lower h1)
        (fun _ hy => ?_)⟩
    rw [hy.1.2.1, hy.1.2.2, sub_self, sub_self]
  · have t : Tendsto X.tail (𝓝[D] x) (𝓝 x.tail) := X.continuous_tail.continuousWithinAt
    filter_upwards [cu, cv, hm, t.eventually e₁.eventually_nhds, t.eventually e₂]
      with y h₁ h₂ m f g hy
    rw [jet_pd_sub h₁ h₂, sub_eq_zero, m hy]
    rw [show jet v (pd 0 v) y = (ydata v (y 0)).jet y.tail from graph_id h₂, hy]
    exact (YData.jet_congr (y := ydata v (x 0)) f g).symm

/-- Backward domain of dependence for high regularity of a quasilinear solution. -/
public theorem Footprint.gains {S K U : Set (X 4)} {g : X 4 → Mat 4} {a b : ℝ}
    (hp : Footprint S g a b K U (fun y => Q.wp (y, u y)))
    (hJ : 16 ≤ J) (hu : COn 10 u U)
    (hs : ∀ y ∈ U, SafeAt J Q y (jet u (pd 0 u) y))
    (he : ∀ y ∈ U, pds [0, 0] u y = Q.acc u y)
    (h0 : ∀ y ∈ U, y 0 = a → HLAt J (slice u a) y.tail ∧
      HLAt (J-1) (slice (pd 0 u) a) y.tail)
    (hx : NoExit S g K U x) :
    Gains J Q u U x := /-impl-/ by
  have hg (y) (hy : y ∈ U) : (Q.wp (y, u y)).Good := (hs y hy).wp.self_of_nhds.2
  refine not_not.mp (hp.excludes hg (P := {y | ¬ Gains J Q u U y}) ?_ ?_ hx)
  · intro y _ hy
    have h : Gains J Q u U y := not_not.mp hy
    exact (h.eventually.filter_mono nhdsWithin_le_nhds).mono fun _ h => not_not.mpr h
  intro y hy hb
  have eq := (eventually_mem_nhdsWithin (a := y) (s := U)).mono he
  by_cases ht : y 0 = a
  · exfalso
    refine hb (bottom_high hJ hy ⟨Wave.slab (Iic b), face_top (hg y hy).temporal, ?_⟩
      ((hu y hy).lower (by decide)) (hs y hy) eq (d := ydata u a)
      (h0 y hy ht).1 (h0 y hy ht).2 ?_)
    · rw [ht]
      filter_upwards [eventually_nhdsWithin_iff.mp (hp.open_rel y hy)] with z hz
      exact ⟨fun h => ⟨(hp.slab h).2, (hp.slab h).1⟩, fun h => hz ⟨h.2, h.1⟩⟩
    · filter_upwards [self_mem_nhdsWithin] with z hz h
      rw [← h.trans ht]
      exact graph_id ((hu z hz).lower (by decide))
  refine descends_high hJ hy (hp.face hy (hg y hy) ht) (hu y hy) (hs y hy) eq hb ?_
  filter_upwards [self_mem_nhdsWithin] with z hz hn
  have : Gains J Q u U z := by_contra fun h => hn ⟨interior_subset hz, h⟩
  obtain ⟨v, hv, e⟩ := this
  apply hv.high.congr
  filter_upwards [eventually_nhdsWithin_iff.mp e, mem_interior_iff_mem_nhds.mp hz] with y h hy
  exact congrFun (h hy) none

-- begin internal

namespace Rebuild
open MeasureTheory

variable {P : QEq ι} {v : Field ι} {d : Data ι} {n : ℕ} {M L a b r : ℝ} {S : Set (X 3)}

/-! ## Quantitative interior slice bounds -/

/-- High spacetime bound and equation bounds in a tube. -/
structure Situation (n : ℕ) (D : Set (X 4)) (M r : ℝ) (Q : QEq ι) (u : Field ι) : Prop
    extends On n D u M where
  eq : ∀ y ∈ interior D, pds [0, 0] u y = Q.acc u y
  tube : ∀ y ∈ interior D, ∀ z, ‖z - graph u y‖ ≤ r → QBound n Q y z M

abbrev Ball := Metric.closedBall (α := X 4)

/-- Now with a periodic equation controlling a fixed ball. -/
structure Prepared (n : ℕ) (x : X 4) (R M : ℝ) (P : QEq ι) (u : Field ι) : Prop
    extends On n (Ball x R) u M where
  eq : ∀ y ∈ Ball x R, pds [0, 0] u y = P.acc u y
  jet : ∀ y ∈ Ball x R, JetBound 10 u y M
  flat : Flat n P M

lemma jet_graph (h : JetBound 10 u x M) :
    JetBound 1 (graph u) x M := by
  refine JetBound.pi h.nonneg ?_
  rintro (_|i)
  · exact h.lower (by decide)
  · exact (h.pd i (by decide)).congr (.of_forall fun _ => jet_pd ..)

variable (ι) in
lemma local_jet (hx : x ∈ interior D) (hn : 16 ≤ n) (M : ℝ) :
    ∃ s > 0, Ball x s ⊆ interior D ∧
    ∃ B > 0, ∀ {u : Field ι}, On n D u M →
      ∀ y ∈ Ball x s, JetBound 10 u y B := by
  obtain ⟨r, hr, hi⟩ := Metric.nhds_basis_closedBall.mem_iff.mp (isOpen_interior.mem_nhds hx)
  have hs := Metric.closedBall_subset_closedBall (half_lt_self hr).le (x := x)
  obtain ⟨L, hL⟩ := disk_geom x hr
  let C := hExtCost (ι → ℝ) 4 n L
  refine ⟨_, half_pos hr, hs.trans hi, max 1 ((↑(4 : ℕ))^10 * (C*M)), by positivity,
    fun {u} hu y hy => ?_⟩
  have hy' : y ∈ interior (Ball x r) :=
    interior_maximal Metric.ball_subset_closedBall Metric.isOpen_ball
      (Metric.closedBall_subset_ball (half_lt_self hr) hy)
  have hAt : HAt n u y :=
    ⟨D, mem_interior_iff_mem_nhds.mp (hi (hs hy)), hu.has⟩
  have hu' := hu.subset (hi.trans interior_subset)
  refine (JetBound.of_pds (by decide) (hAt.cAt (by omega)) ?_).mono (le_max_right ..)
  exact fun w hw => (hu'.has.pds_le hL (by omega) hy').trans
    (mul_le_mul_of_nonneg_left hu'.bound (hExtCost_nonneg ..))

variable (ι) in
/-- Pass to periodic coefficients, retaining the equation on a fixed ball and
preserving bounds (up to uniform changes). Embed to control the low jets;
choose the ball small enough to fit a box in the tube via this control
and mean value. Then `extend_box`. -/
lemma prepare (hx : x ∈ interior D) (hn : 16 ≤ n) (M : ℝ) (hr : 0 < r) :
    ∃ R > 0, R ≤ 1 ∧ ∃ N ≥ 1,
      ∀ {Q : QEq ι} {u}, Situation n D M r Q u → ∃ P, Prepared n x R N P u := by
  obtain ⟨s, hs, hi, B, hB, hb⟩ := local_jet ι hx hn M
  obtain ⟨d, hd, hds, hd1, hdb⟩ :
      ∃ d > 0, d ≤ s ∧ d ≤ 1 ∧ B*d ≤ r/2/2 := by
    refine ⟨min (min s 1) (r/2/2/B), by positivity, by price only [], by price only [], ?_⟩
    rw [mul_comm, ← le_div_iff₀ hB]
    exact min_le_right ..
  have hd' := Metric.closedBall_subset_closedBall (half_lt_self hd).le (x := x)
  have hdi := Metric.closedBall_subset_closedBall hds (x := x)
  obtain ⟨C, h⟩ := extend_box ι x hd hd1 (half_pos hr) B
  refine ⟨_, half_pos hd, (half_lt_self hd).le.trans hd1,
    max (max M (C n M)) (max 1 B), by price only [],
    fun {Q u} hu => ?_⟩
  have jet (y) (hy : y ∈ Ball x d) := hb hu.toOn y (hdi hy)
  have jg y hy := jet_graph (jet y hy)
  have hx' := Metric.mem_closedBall_self (x := x) hd.le
  have near y (hy : y ∈ Ball x d) :
      dist (graph u y) (graph u x) ≤ r/2/2 := by
    rw [dist_eq_norm]
    refine ((convex_closedBall x d).norm_image_sub_le_of_norm_fderiv_le
      (fun z hz => (jg z hz).smooth.diff (by decide))
      (fun z hz => ((jg z hz).fderiv (m := 0) le_rfl).norm_le) hx' hy).trans ?_
    rw [← dist_eq_norm]
    exact (mul_le_mul_of_nonneg_left (Metric.mem_closedBall.mp hy) hB.le).trans hdb
  have box : Box x (graph u x) d (r/2) n Q M := by
    intro y hy z hz
    refine hu.tube _ (hi (hdi hy)) _ ?_
    rw [← dist_eq_norm]
    exact (dist_triangle_right z (graph u y) (graph u x)).trans (by price only [hr, hz, near y hy])
  obtain ⟨P, hm, hf⟩ := h Q _ (jg _ hx').norm_le
  have sub := hd'.trans (hdi.trans hi)
  exact ⟨P, (hu.toOn.subset (sub.trans interior_subset)).mono (by price only []),
    (fun y hy => (hu.eq y (sub hy)).trans (hm y hy _ (near y (hd' hy))).acc),
    (fun y hy => (jet y (hd' hy)).mono (by price only [])), (hf box).mono (by price only [])⟩

lemma average (hab : a < b) (M : ℝ) :
    ∃ C, ∀ {p : ℝ → Prop} {f : ℝ → ℝ},
      (∀ᵐ t, p t) → MemLp f 2 volume → lpNorm f 2 volume ≤ M →
        ∃ t ∈ Icc a b, p t ∧ f t ≤ C := by
  obtain ⟨C, hC⟩ := exists_gt (max 1 (M^2 / (b-a)))
  refine ⟨C, fun {p f} hp hf hm => ?_⟩
  by_contra! fail
  have h : (b-a)*C ≤ M^2 := calc
    _ = ∫ t, (Icc a b).indicator (fun _ => C) t := by
      rw [integral_indicator measurableSet_Icc, setIntegral_const, Real.volume_real_Icc,
        max_eq_left (sub_nonneg.mpr hab.le), smul_eq_mul]
    _ ≤ ∫ t, ‖f t‖^2 := by
      refine integral_mono_ae ((integrable_indicator_iff measurableSet_Icc).mpr
        (integrableOn_const measure_Icc_lt_top.ne)) (hf.integrable_norm_pow (by decide)) ?_
      filter_upwards [hp] with t ht
      by_cases ht' : t ∈ Icc a b
      · rw [indicator_of_mem ht']
        price only [fail t ht' ht, hC]
      · rw [indicator_of_notMem ht']
        exact sq_nonneg _
    _ ≤ M^2 := by
      rw [← lpNorm_two_sq hf]
      exact pow_le_pow_left₀ lpNorm_nonneg hm _
  exact not_lt_of_ge ((le_div_iff₀' (sub_pos.mpr hab)).mpr h)
    (lt_of_le_of_lt (le_max_right ..) hC)

lemma On.slices (h : On n D u M) (hg : HGeom D L) :
    ∃ f : ℝ → ℝ, MemLp f 2 volume ∧ lpNorm f 2 volume ≤ M ∧
      ∀ᵐ a, On n (cut (interior D) a) (slice u a) (f a) := by
  have hf := h.has.mem.norm_slice hg
  refine ⟨_, hf.1, hf.2.trans h.bound, ?_⟩
  filter_upwards [h.has.mem.ae_slice hg] with a ha
  have hc : Continuous (X.cons (d := 3) a) :=
    X.continuous_cons.comp (continuous_const.prodMk continuous_id)
  exact ⟨⟨ha, h.has.continuousOn.comp hc.continuousOn (fun _ hy => interior_subset hy)⟩, le_rfl⟩

variable {R : ℝ}

lemma Prepared.pder (h : Prepared n x R M P u) (hn : 1 ≤ n) :
    On (n-1) (Ball x R) (pd 0 u) M := by
  cases n with
  | zero => omega
  | succ n =>
    have hc : COn 1 u (Ball x R) := fun y hy => (h.jet y hy).smooth.lower (by decide)
    exact ⟨h.has.pder hc 0,
      (h.has.mem.norm_pd_le (fun _ hy => hc _ (interior_subset hy)) 0).trans h.bound⟩

lemma cons_in (ha : |a-x 0| < R) {p} (hp : dist p x.tail < R) :
    X.cons a p ∈ interior (Ball x R) := by
  refine interior_maximal Metric.ball_subset_closedBall Metric.isOpen_ball ?_
  rw [Metric.mem_ball, cone_dist, ← dist_eq_norm]
  simpa using And.intro ha hp

variable (ι) in
/-- Find a slice, close as desired to the center, obeying a uniform high data bound.
The bound can depend on the desired closeness! So lifespan must use only low
data bounds. See `propagate`. -/
lemma good_slice (hn : 1 ≤ n) (x : X 4) (hR : 0 < R) (hr : 0 < r) (M : ℝ) :
    ∃ C, ∀ {P : QEq ι} {u}, Prepared n x R M P u →
      ∃ a, |a-x 0| ≤ r ∧ YOn n (cut (interior (Ball x R)) a) (ydata u a) C := by
  obtain ⟨C, hC⟩ := average (show x 0 < x 0 + r by simpa using hr) (M+M)
  obtain ⟨L, hg⟩ := disk_geom x hR
  refine ⟨C, fun {P u} h => ?_⟩
  obtain ⟨f, mf, bf, hf⟩ := h.toOn.slices hg
  obtain ⟨g, mg, bg, hg'⟩ := (h.pder hn).slices hg
  obtain ⟨a, ⟨h₁, h₂⟩, ⟨hu, hv⟩, hb⟩ := hC (hf.and hg') (mf.add mg)
    ((lpNorm_add_le mf (by norm_num)).trans (add_le_add bf bg))
  exact ⟨a, by price only [h₁, h₂],
    hu.mono ((le_add_of_nonneg_right hv.nonneg).trans hb),
    hv.mono ((le_add_of_nonneg_left hu.nonneg).trans hb)⟩

lemma torus_restrict (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] (hs : Bornology.IsBounded S) (n : ℕ) (M : ℝ) :
    ∃ C, ∀ {f : X 3 → E}, Torus.Bd n f M → On n S f C := by
  obtain ⟨r, hr⟩ := hs.subset_closedBall 0
  exact ⟨_, fun h => ⟨h.1.hOn hs, h.hNorm_le hr⟩⟩

variable (ι) in
lemma torus_to_yon (hs : Bornology.IsBounded S) (n : ℕ) (M : ℝ) :
    ∃ C, ∀ {d : Data ι}, Has n d M → YOn n S d C := by
  obtain ⟨A, hA⟩ := torus_restrict (ι → ℝ) hs n M
  obtain ⟨B, hB⟩ := torus_restrict (ι → ℝ) hs (n-1) M
  exact ⟨max A B, fun h =>
    ⟨(hA ⟨h.has.1, (le_max_left ..).trans h.bound⟩).mono (le_max_left ..),
     (hB ⟨h.has.2, (le_max_right ..).trans h.bound⟩).mono (le_max_right ..)⟩⟩

/-- On a small subcylinder, identify data by finite speed with that of the
torus solution. Both intervals to the future and to the past of its data
slice are used. -/
lemma Base.transfer {T t : ℝ} (b : Base T L P a d v)
    (h : Prepared n x R M P u) (hn : 10 ≤ n) (hm : 1 ≤ M)
    (ha : |a-x 0| ≤ R/2) (ht : t ∈ I a T)
    (hag : ∀ y ∈ Disk x.tail (R/2/2), Agree d (ydata u a) y)
    {y} (htip : ‖y - x.tail‖ + 3*M * |t-a| < R/2/2) :
    Agree (ydata v t) (ydata u t) y := by
  let s := cone a t x.tail (R/2/2) (3*M)
  have hi : closure s ⊆ slab (I a T) :=
    fun _ hz => uIcc_subset_Icc (mem_I a b.pos) ht (cone_closure_bound hz).1
  have ball : closure s ⊆ Ball x R := by
    intro z hz
    refine (dist_triangle z (X.cons a x.tail) x).trans ?_
    have h0 : dist (X.cons a x.tail) x = |a-x 0| := by rw [cone_dist]; simp
    rw [h0]
    price only [cone_ball (by price only [hm]) hz, ha]
  have eq : EqOn (graph v) (graph u) (closure s) := by
    refine (b.compare (h.flat.lower hn) cone_window hi (cone_escapes ?_)
      (fun z hz => (h.jet z (ball hz)).smooth.lower (by decide))
      (fun z hz => h.eq z (ball hz))
      (fun z hz hz0 => hag z.tail ?_)).symm
    · intro z _ w hw
      have hf := h.flat.bd z (graph u z)
      exact speed_timelike hf.good hm hf.wp.norm_le hw
    · rw [Disk, Metric.mem_closedBall, dist_eq_norm]
      simpa [hz0] using (cone_closure_bound hz).2
  have mem : X.cons t y ∈ s := by simpa [s, cone, slab] using htip
  exact ⟨congrFun (eq (subset_closure mem)) none,
    congrFun (eq (subset_closure mem)) (some 0)⟩

/-- Fit a narrow cylinder inside dependence cones. -/
lemma width {T c : ℝ} (hc : 0 ≤ c) (hR : 0 < R) (hT : 0 < T) :
    ∃ ε > 0, ε ≤ R/2 ∧
      ∀ {b a t : ℝ}, |a-b| ≤ ε → |t-b| ≤ ε →
        t ∈ I a T ∧ ε + c * |t-a| < R/2/2 := by
  have h : Continuous (fun ε : ℝ => ε + c * (2*ε)) := by fun_prop
  have ev : ∀ᶠ ε in 𝓝 (0 : ℝ), ε + c * (2*ε) < R/2/2 :=
    h.continuousAt (gt_mem_nhds (by simpa using half_pos (half_pos hR)))
  obtain ⟨ε, hε, he, ht⟩ := (eventually_mem_nhdsWithin.and
    ((ev.and (ge_mem_nhds (half_pos hT))).filter_mono (nhdsWithin_le_nhds (s := Ioi 0)))).exists
  change 0 < ε at hε
  refine ⟨ε, hε, by price only [hc, hε, he], fun {b a t} ha hb => ?_⟩
  have ht' : |t-a| ≤ 2*ε := by price only [ha, hb]
  exact ⟨⟨by price only [ht', ht], by price only [ht', ht]⟩,
    (add_le_add le_rfl (mul_le_mul_of_nonneg_left ht' hc)).trans_lt he⟩

variable (ι) in
/-- Uniform high data bounds on all slices through a small neighborhood. -/
lemma propagate (hn : 10 ≤ n) (x : X 4) (hR : 0 < R) (hR' : R ≤ 1) (hm : 1 ≤ M) :
    ∃ ε > 0, ∃ C, ∀ {P : QEq ι} {u}, Prepared n x R M P u →
      ∀ t, |t-x 0| ≤ ε → YOn n (Disk x.tail ε) (ydata u t) C := by
  obtain ⟨F, hF⟩ := periodizer (E := ι → ℝ) x.tail (half_pos hR)
    ((half_lt_self hR).le.trans hR')
  -- Lifespan T from uniform low data bounds, then choose the width
  -- and bound at the high order.
  obtain ⟨m, low⟩ := disk_yon ι x.tail (R/2) M
  obtain ⟨k, cost₀⟩ := hF.cost 10 m
  obtain ⟨T, hT, L, run⟩ := start ι M k
  obtain ⟨ε, hε, small, tip⟩ := width (c := 3*M) (by price only [hm]) hR hT
  obtain ⟨N, high⟩ := good_slice ι (n := n) (by omega) x hR hε M
  obtain ⟨H, cost⟩ := hF.cost n N
  obtain ⟨K, upgrade⟩ := persist ι hn T L M H
  obtain ⟨C, restrict⟩ := torus_to_yon ι (S := Disk x.tail ε) Metric.isBounded_closedBall n K
  refine ⟨ε, hε, C, fun {P u} h t ht => ?_⟩
  -- Periodize and solve from a good slice, then compare.
  obtain ⟨a, ha, hd⟩ := high h
  have hi (y) (hy : y ∈ Disk x.tail (R/2)) : X.cons a y ∈ interior (Ball x R) :=
    cons_in ((ha.trans small).trans_lt (half_lt_self hR))
      ((Metric.mem_closedBall.mp hy).trans_lt (half_lt_self hR))
  have hd' := low (u := u) (t := a) fun y hy => h.jet _ (interior_subset (hi y hy))
  obtain ⟨v, b⟩ := run (h.flat.lower hn) a (cost₀ hd')
  have hv := upgrade b h.flat (cost (hd.subset (fun y hy => hi y hy)))
  obtain ⟨time, reach⟩ := tip ha ht
  refine (restrict (hv.2 t time)).congr fun y hy => ?_
  refine b.transfer h hn hm (ha.trans small) time (fun z hz => hF.agree hz) ?_
  rw [← dist_eq_norm]
  exact (add_le_add (Metric.mem_closedBall.mp hy) le_rfl).trans_lt reach

lemma cover_on {α E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {f : X 3 → E} {s : Finset α} {U : α → Set (X 3)} {C : α → ℝ}
    (hs : ∀ y ∈ S, ∃ i ∈ s, U i ∈ 𝓝[S] y)
    (hf : ∀ i ∈ s, On n (U i) f (C i)) :
    On n S f (∑ i ∈ s, C i) :=
  ⟨hOn_cover hs (fun i hi => (hf i hi).has),
   (hNorm_cover_nhds hs (fun i hi => (hf i hi).has.mem)).trans
     (Finset.sum_le_sum (fun i hi => (hf i hi).bound))⟩

variable (ι) in
/-- Cover a compact interior patch by small cylinders and combine. -/
lemma trace_compact (hn : 16 ≤ n) {K : Set (X 4)} (hc : IsCompact K) (hi : K ⊆ interior D)
    (M : ℝ) (hr : 0 < r) :
    ∃ C > 0, ∀ {Q : QEq ι} {u}, Situation n D M r Q u →
      ∀ t, YOn n (cut K t) (ydata u t) C := by
  classical
  have ex (x : K) : ∃ ε > 0, ∃ C, ∀ {Q : QEq ι} {u}, Situation n D M r Q u →
      ∀ t, |t-x.val 0| ≤ ε → YOn n (Disk x.val.tail ε) (ydata u t) C := by
    obtain ⟨R, hR, hR', N, hN, h⟩ := prepare ι (hi x.property) hn M hr
    obtain ⟨ε, hε, C, hC⟩ := propagate ι (n := n) (by omega) x hR hR' hN
    exact ⟨ε, hε, C, fun hu => (h hu).elim fun _ hp => hC hp⟩
  choose ε hε C h using ex
  obtain ⟨s, hs⟩ := hc.elim_finite_subcover (fun x : K => Metric.ball x.val (ε x))
    (fun _ => Metric.isOpen_ball)
    (fun y hy => mem_iUnion.mpr ⟨⟨y, hy⟩, Metric.mem_ball_self (hε _)⟩)
  refine ⟨max 1 (∑ i ∈ s, |C i|), by positivity, fun {Q u} hu t => ?_⟩
  let l := s.filter (fun i => |t-i.val 0| ≤ ε i)
  have hl : ∀ y ∈ cut K t, ∃ i ∈ l, Disk i.val.tail (ε i) ∈ 𝓝[cut K t] y := by
    intro y hy
    obtain ⟨i, hi, hy⟩ := mem_iUnion₂.mp (hs hy)
    rw [Metric.mem_ball, cone_dist, X.tail_cons, X.cons_zero, max_lt_iff] at hy
    exact ⟨i, Finset.mem_filter.mpr ⟨hi, hy.1.le⟩,
      mem_nhdsWithin_of_mem_nhds (Metric.closedBall_mem_nhds_of_mem
        (by rw [Metric.mem_ball, dist_eq_norm]; exact hy.2))⟩
  have high i (hi : i ∈ l) := h i hu t (Finset.mem_filter.mp hi).2
  have bd : YOn n (cut K t) (ydata u t) (∑ i ∈ l, C i) :=
    ⟨cover_on hl (fun i hi => (high i hi).fst), cover_on hl (fun i hi => (high i hi).snd)⟩
  exact bd.mono (le_max_of_le_right ((Finset.sum_le_sum fun _ _ => le_abs_self _).trans
    (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset ..)
      (fun _ _ _ => abs_nonneg _))))
end Rebuild

-- end internal

variable (ι) in
/--
Quantitative slice bound on interior subpatches. The solution has a spacetime Sobolev
bound; the equation holds classically (second derivatives meaningful by embedding);
the equation is regular and hyperbolic with uniform bounds in a jet tube. Then traces
have the *same* Sobolev order spatially, uniformly bounded. We make no claim here on
the rate of growth of bounds.
-/
public theorem trace_estimate (n : ℕ) (hn : 16 ≤ n) {K : Set (X 4)} (hc : IsCompact K)
    (hi : K ⊆ interior D) (M r : ℝ) (hr : 0 < r) :
    ∃ C > 0, ∀ {Q : QEq ι} {u : X 4 → ι → ℝ},
      HOn n u D → hNorm n u D ≤ M →
      (∀ x ∈ interior D, pds [0, 0] u x = Q.acc u x) →
      (∀ x ∈ interior D, ∀ z, ‖z - jet u (pd 0 u) x‖ ≤ r → QBound n Q x z M) →
      ∀ t,
        HOn n (slice u t) (cut K t) ∧ hNorm n (slice u t) (cut K t) ≤ C ∧
        HOn (n-1) (slice (pd 0 u) t) (cut K t) ∧
        hNorm (n-1) (slice (pd 0 u) t) (cut K t) ≤ C := /-impl-/ by
  obtain ⟨C, hC, h⟩ := trace_compact ι hn hc hi M hr
  refine ⟨C, hC, fun {Q u} hu hb he ht t => ?_⟩
  have hy := h (Q := Q) ⟨⟨hu, hb⟩, he, ht⟩ t
  exact ⟨hy.fst.has, hy.fst.bound, hy.snd.has, hy.snd.bound⟩

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wave.Energy
