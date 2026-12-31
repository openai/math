module
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Loc.GeoLocalCoord
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ST.GeoLocalLevel
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ST.IsoAt
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ST.GeoCausalDef
import Mathlib.Analysis.Calculus.SmoothSeries -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcExtend -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ST.GeoCausalCalculus -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ST.GeoCausalLocal -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ST.GeoCausalMapping -- internal
import all OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Loc.GeoLocalLocal -- internal
import all OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoLocalRegular -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Loc.GeoLocalSmoothFamily -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoODEJoint -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoSTCurvature

-- internal

/-!
# Earliest point arguments

[V] A6.4–5. In file order:

* `extend` for a partial identification near an earliest
  obstruction. Use a net in harmonic coordinates for the reduced
  metric comparison (checking data agreement on its footprint by
  transporting back to the original chart). A second net argument,
  entirely in the original coordinates, shows agreement of harmonic
  coordinates themselves on the identified portion. We use moving
  gauges so that we can arrange both nets to capture the needed
  endpoints as well as remaining entirely inside the small boxes.
* Smoothing, in the independent section below (`HighAtlas.improve`).
* `improved`: around an obstruction to regularity, make one
  temporal chart in which the metric is high anywhere on the
  good locus.
* `ST.levelAt_of_past`: rule out existence of an earliest such obstruction.
  Choose a good slice in that chart by Fubini (`ae_data`); switch
  to harmonic coordinates from that slice and recover high
  regularity by wave persistence (`coord_level`).
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors

set_option autoImplicit false
open scoped Accelerate FastAdditive -- internal

noncomputable section

open Set Filter Topology
section
namespace Loc

/-! ## Extension near an earliest obstruction -/

-- begin internal

section
variable {Λ t : ℝ} {q : X 4} {x : X 3} {S : Set (X 4)} {g g' : Field4} {l : ℕ∞}

lemma freq_past (hs : (ST.coord S g).Regular 1) (hq : S ∈ 𝓝 q) :
    ∃ᶠ z in 𝓝 q, z ≠ q ∧ (ST.coord S g).Le z q := by
  have f := hs.freq_gt (Atlas.interior_euclid.mpr (mem_interior_iff_mem_nhds.mpr hq))
  refine (f.filter_mono nhdsWithin_le_nhds).mono fun z lt => ⟨?_, lt.le hs⟩
  have t {p} := ST.tempoAt_time (p := p) hs
  have l : z 0 < q 0 := lt.eval_lt hs (fun _ i => (t i).reg)
    (fun _ i _ h => (t i).pos _ h.future h.ne)
  exact fun e => l.ne (congrArg (· 0) e)

lemma iso_id : Iso g g id q where
  pull := by simp [pullMetric]
  det := by simp
  future := by simp

variable {p : X 4} {u : Set (X 4)} {M M' : ℝ → Harm}

/-- For all nearby starting times, the harmonic image of p has a net;
add any local hypothesis in right-side coordinates. -/
lemma Moving.net (m : Moving l g id M p) (P : ℝ → X 4 → Prop)
    (hp : ∀ᶠ z in 𝓝 (p 0, p), P z.1 z.2) :
    ∀ᶠ t in 𝓝 (p 0), t < p 0 →
      Left l g t (M t) p ∧
      ∃ T, Net T (M t).H t ((M t).Y p) ∧ ∀ q ∈ T, Right l g t (M t) q ∧ P t q := by
  have n := nets continuous_id rfl (g := fun t => (M t).H) m.cont
    (fun t q => Right l g t (M t) q ∧ P t q)
    ((m.good.and hp).mono fun _ ⟨a, b⟩ => ⟨a.right.temp1, a.right, b⟩)
  have h : Tendsto (fun t => (t, p)) (𝓝 (p 0)) (𝓝 (p 0, p)) :=
    tendsto_id.prodMk_nhds tendsto_const_nhds
  filter_upwards [h.eventually m.good,
    (tendsto_id.prodMk_nhds (m.left.comp h)).eventually n]
    with _ a n ht using ⟨a.left, n (a.left.side.mpr ht.le)⟩

structure Obstruction (Λ : ℝ) (g g' : Field4) (S u : Set (X 4)) (p : X 4) : Prop where
  reg : (ST.coord S g).Regular 1
  open_u : IsOpen u
  past : ∀ x, x ≠ p → (ST.coord S g).Le x p → x ∈ u
  closed : ∀ x y, y ∈ u → (ST.coord S g).Le x y → x ∈ u
  mem : S ∈ 𝓝 p
  eq : ∀ᶠ q in 𝓝 p, q ∈ u → g =ᶠ[𝓝 q] g'
  vac : ∀ᶠ q in 𝓝 p, Einstein Λ g q ∧ Einstein Λ g' q

namespace Obstruction
variable (o : Obstruction Λ g g' S u p)
  (m : Moving l g id M p) (m' : Moving l g' id M' p)
include o m m'

/-- In the old coordinates: footprints from `u` are already in
`u`, hence wave uniqueness identifies the coordinates. -/
lemma old_match :
    ∀ᶠ z in 𝓝 (p 0, p), z.1 ≤ z.2 0 → z.2 ∈ u → (M z.1).Y z.2 = (M' z.1).Y z.2 := by
  have n := nets continuous_id rfl (g := fun _ => g)
    (m.good.self_of_nhds.left.temp.metricAt.reg.continuousAt.comp (f := Prod.snd)
      (x := (p 0, p)) continuousAt_snd)
    (fun t y => y ∈ S ∧ Solve l g t (M t).Y y ∧
      (y ∈ u → Solve l g t (M' t).Y y)) (by
      filter_upwards [m.good, m'.good, continuousAt_snd.eventually (o.eq.and o.mem)]
        with _ a b ⟨eq, ms⟩ using ⟨a.left.temp1, ms, a.left.toSolve, fun h =>
          b.left.congr .rfl (eq h)⟩)
  filter_upwards [n] with ⟨t, q⟩ h ht hq
  obtain ⟨T, n, h⟩ := h ht
  have e := n.zero (fun z => Solve l g t (M t).Y z ∧ Solve l g t (M' t).Y z) (by
    intro y hy
    have le := n.map o.reg id (fun z hz => ⟨(h z hz).1, contDiffAt_id, iso_id⟩) hy
    filter_upwards [o.open_u.eventually_mem (o.closed y q hq le),
      n.open_set.eventually_mem hy.left_mem.1]
      with z hu hz _ using ⟨(h z hz).2.1, (h z hz).2.2 hu⟩)
    (Solve.quiet (fun _ a => a.1) (fun _ a => a.2))
    (fun _ a => a.1.floor a.2)
  exact sub_eq_zero.mp (e.self_of_nhds ht)

omit o m m' in
lemma data_eq (e : g =ᶠ[𝓝 (X.cons t x)] g') : data g t x = data g' t x := by
  rw [data, data, pullMetric_congr .rfl e.self_of_nhds,
    second_congr .rfl e, e.self_of_nhds]

/-- In the new coordinates: footprint from `p` hits the slice
in `u`, hence reduced wave uniqueness identifies the metrics. -/
lemma new_match :
    ∀ᶠ t in 𝓝 (p 0), t < p 0 →
      (M t).H =ᶠ[𝓝 ((M t).Y p)] (M' t).H := by
  have n := m.net
    (fun t y => Right l g' t (M' t) y ∧
      (M t).F y ∈ S ∧ ((M t).F y ∈ u → g =ᶠ[𝓝 ((M t).F y)] g') ∧
      Einstein Λ g ((M t).F y) ∧ Einstein Λ g' ((M' t).F y))
    (by
      filter_upwards [m'.good, m.right.eventually (o.eq.and o.mem),
        m.right.eventually o.vac, m'.right.eventually o.vac] with _ b ⟨e, s⟩ v v'
        using ⟨b.right, s, e, v.1, v'.2⟩)
  filter_upwards [n] with t h ht
  obtain ⟨a, T, n, h⟩ := h ht
  have eq := n.twin (w' := (M' t).w) (Λ := Λ) (by
    intro y hy
    have le := n.map o.reg _ (fun z hz =>
      ⟨(h z hz).2.2.1, (h z hz).1.reg1, (h z hz).1.iso⟩) hy
    have ev := (n.open_set.eventually_mem hy.left_mem.1).mono h
    refine near_twin _ (ev.mono fun _ h => h.1) (ev.mono fun _ h => h.2.1)
      (ev.mono fun _ ⟨_, _, _, _, v⟩ _ => v) ?_
    intro ey
    obtain ⟨r, _, _, he, _⟩ := ev.self_of_nhds
    rw [a.inverse, r.fixed ey] at le
    rw [r.fixed ey] at he
    have hne : y ≠ p := by rintro rfl; exact ht.ne' ey
    have eq := he (o.past y hne le)
    exact ((tendsto_cons ey).eventually eq.eventuallyEq_nhds).mono fun _ h => data_eq h)
  filter_upwards [eq, (continuous_apply 0).continuousAt.eventually (lt_mem_nhds (a.strict.mpr ht))]
    with _ e ht using e ht.le

lemma germ :
    ∃ f : X 4 → X 4, CAt 2 f p ∧
      ∀ᶠ q in 𝓝 p, Iso g g' f q ∧ (q ∈ u → f q = q) := by
  have h := localize ((m.good.and m'.good).and ((o.old_match m m').and
    ((continuousAt_fst.tendsto.prodMk_nhds m.left).eventually m'.good)))
  have n := ((tendsto_id.prodMk_nhds tendsto_const_nhds).eventually h).and (o.new_match m m')
  obtain ⟨t, ht, h, e⟩ := ((frequently_lt_nhds (p 0)).and_eventually n).exists
  replace e := e ht
  obtain ⟨⟨a, _⟩, _, b⟩ := h.self_of_nhds
  refine ⟨_, b.right.reg2.comp p a.left.reg2, ?_⟩
  filter_upwards [h, a.left.reg.continuousAt.eventually e,
    (continuous_apply 0).continuousAt.eventually (lt_mem_nhds ht)]
    with q ⟨⟨a, a'⟩, eY, b⟩ eq ht
  exact ⟨a.left.trans b.right eq,
    fun hu => (congrArg _ (eY ht.le hu)).trans a'.left.inverse⟩

end Obstruction

end

-- end internal

/-- Extension of a comparison near an earliest obstruction, in
temporal coordinates where the comparison is already identity. -/
public theorem extend {b u : Set (X 4)} {p : X 4} {Λ : ℝ} {g h : Field4}
    (hb : IsOpen b) (hp : p ∈ b)
    (hg : ∀ x ∈ b, TemporalAt 35 g x) (hh : TemporalAt 35 h p)
    (he : ∀ᶠ x in 𝓝 p, Einstein Λ g x ∧ Einstein Λ h x)
    (hu : IsOpen u)
    (past : ∀ x, x ≠ p → (ST.coord b g).Le x p → x ∈ u)
    (closed : ∀ x y, y ∈ u → (ST.coord b g).Le x y → x ∈ u)
    (eq : ∀ᶠ x in 𝓝 p, x ∈ u → h x = g x) :
    ∃ f : X 4 → X 4, CAt 2 f p ∧ f p = p ∧ jac f p = Mat.one 4 ∧
      ∀ᶠ x in 𝓝 p, Iso g h f x ∧ (x ∈ u → f x = x) := /-impl-/ by
  have o : Obstruction Λ g h b u p := by
    refine ⟨regular_coord hb (fun x hx => (hg x hx).of_le (by decide)), hu,
      past, closed, hb.mem_nhds hp, ?_, he⟩
    filter_upwards [eq.eventually_nhds] with q eq hq
    exact (eq.and (hu.eventually_mem hq)).mono fun _ h => (h.1 h.2).symm
  obtain ⟨_, m⟩ := moving (N := 35) le_rfl (hg p hp)
  obtain ⟨_, m'⟩ := moving (N := 35) le_rfl hh
  obtain ⟨f, reg, e⟩ := o.germ m m'
  have fr : ∃ᶠ q in 𝓝 p, f =ᶠ[𝓝 q] id := by
    apply ((freq_past o.reg o.mem).and_eventually e.eventually_nhds).mono
    rintro q ⟨⟨hne, le⟩, he⟩
    exact (he.and (hu.eventually_mem (past q hne le))).mono fun _ h => h.1.2 h.2
  have ep : f p = p :=
    tendsto_nhds_unique_of_frequently_eq reg.continuousAt tendsto_id
      (fr.mono fun _ h => h.self_of_nhds)
  exact ⟨f, reg, ep,
    tendsto_nhds_unique_of_frequently_eq (jac_reg (k := 1) reg).continuousAt tendsto_const_nhds
      (fr.mono fun _ h => (jac_congr h).trans (jac_id _)),
    e⟩

end Loc
end

-- begin internal

section
namespace Loc

/-!
## Improving coordinates on an open subset

Given an atlas of `C^k` coordinates with high-regularity transitions
on some open subset of a Euclidean domain, we construct an overall
`C^k` map expressed with high regularity in these coordinates, equal
to identity to first order outside the subset.

The idea is to approximate the identity map on each small patch
arbitrarily well in `C^k` by a map smooth in the high-regularity
coordinates. Use a countable partition of unity; make the corrections
summably small. For the approximations we just use standard mollifiers:
convolution at scale ε gives a `C^k` family through ε = 0.
-/

section

open MeasureTheory
open scoped ContDiff

variable {d : ℕ}

/-- Choosing a parameter to make a compactly supported term small. -/
theorem small {n : ℕ} {g : ℝ → X d → X d}
    (hg : ContDiff ℝ n (Function.uncurry g)) (hz : g 0 = fun _ => 0)
    {K : Set (X d)} (hc : IsCompact K) (hs : ∀ ε x, x ∉ K → g ε x = 0)
    {δ : ℝ} (hδ : 0 < δ) :
    ∃ ε ≠ 0, ∀ k ≤ n, ∀ x, ‖iteratedFDeriv ℝ k (g ε) x‖ ≤ δ := by
  have h : ∀ᶠ ε in 𝓝 0, ∀ k ∈ Iic n, ∀ x ∈ K, ‖iteratedFDeriv ℝ k (g ε) x‖ ≤ δ := by
    refine (eventually_all_finite (finite_Iic n)).mpr fun k hk =>
      hc.eventually_forall_of_forall_eventually fun x _ => ?_
    have hj : Joint n g 0 x := joint_of_contDiffAt hg.contDiffAt
    refine (hj.continuousAt_iteratedFDeriv (n := k) (by exact_mod_cast (show k ≤ n from hk)))
      |>.norm |>.eventually (ge_mem_nhds ?_)
    dsimp only
    rw [hz, iteratedFDeriv_fun_zero, Pi.zero_apply, norm_zero]
    exact hδ
  obtain ⟨ε, hε, he⟩ := ((frequently_gt_nhds (0 : ℝ)).and_eventually h).exists
  refine ⟨ε, hε.ne', fun k hk x => ?_⟩
  by_cases hx : x ∈ K
  · exact he k hk x hx
  have e : g ε =ᶠ[𝓝 x] fun _ => 0 :=
    mem_of_superset (hc.isClosed.isOpen_compl.mem_nhds hx) fun _ => hs ε _
  rw [(e.iteratedFDeriv (𝕜 := ℝ) k).eq_of_nhds, iteratedFDeriv_fun_zero,
    Pi.zero_apply, norm_zero]
  exact hδ.le

theorem bump {x : X d} {P : X d → Prop} (h : ∀ᶠ y in 𝓝 x, P y) :
    ∃ b : ContDiffBump x, ∀ y ∈ tsupport b, P y := by
  obtain ⟨r, hr, hs⟩ := Metric.nhds_basis_closedBall.mem_iff.mp h
  refine ⟨⟨r/2, r, half_pos hr, half_lt_self hr⟩, ?_⟩
  rw [ContDiffBump.tsupport_eq]
  exact fun _ hy => hs hy

/-- Germs of high coordinates on a subset. -/
structure HighAtlas (d n : ℕ) (J : ℕ∞) where
  Patch : X d → (X d → X d) → (X d → X d) → Prop
  persist {x Y Z} : Patch x Y Z → ∀ᶠ y in 𝓝 x, Patch y Y Z
  left {x Y Z} : Patch x Y Z → Z (Y x) = x
  coord {x Y Z} : Patch x Y Z → CAt n Y x
  pt {x Y Z} : Patch x Y Z → CAt n Z (Y x)
  trans {x Y Z U V} : Patch x Y Z → Patch x U V → HLAt J (U ∘ Z) (Y x)

namespace HighAtlas

variable {n : ℕ} {J : ℕ∞} (A : HighAtlas d n J)

def good : Set (X d) := {x | ∃ Y Z, A.Patch x Y Z}

def High {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] (g : X d → F) : Prop :=
  ∀ ⦃x Y Z⦄, A.Patch x Y Z → HLAt J (g ∘ Z) (Y x)

/-- Local bump and smoothing family. In classical regularity,
`z ε` approximates the identity on K as `ε → 0`; moreover for
nonzero ε it's highly regular after multiplying by the bump. -/
structure Seed where
  b : X d → ℝ
  z : ℝ → X d → X d
  K : Set (X d)
  compact : IsCompact K
  sub : K ⊆ A.good
  supp : ∀ x, x ∉ K → b x = 0
  bDiff : ContDiff ℝ n b
  zDiff : ContDiff ℝ n (Function.uncurry z)
  eq : ∀ x ∈ K, z 0 x = x
  high : A.High b
  approx : ∀ ε ≠ 0, A.High (fun x => b x • z ε x)

def Seed.cover {A : HighAtlas d n J} (s : A.Seed) : Set (X d) :=
  interior {x | s.b x = 1}

variable {x : X d}

theorem tendsto {Y Z : X d → X d} (h : A.Patch x Y Z) :
    Tendsto Z (𝓝 (Y x)) (𝓝 x) := by
  simpa only [ContinuousAt, A.left h] using (A.pt h).continuousAt

theorem seed (hJ : (d : ℕ∞) + 4 ≤ J) (hx : x ∈ A.good) :
    ∃ s : A.Seed, x ∈ s.cover := by
  -- Extend both coordinate germs globally as y,z, working on a compact
  -- neighborhood K of x where the extension is exact.
  obtain ⟨Y, Z, h⟩ := hx
  obtain ⟨y, hy, ey⟩ := (A.coord h).extend_nat
  obtain ⟨z, hz, ez⟩ := (A.pt h).extend_nat
  have hi : ∀ᶠ w in 𝓝 x, A.Patch w Y Z ∧ y w = Y w ∧ z (y w) = w := by
    filter_upwards [A.persist h, ey.symm, (A.coord h).continuousAt.eventually ez.symm] with
      w hw e e'
    exact ⟨hw, e, by rw [e, e', A.left hw]⟩
  obtain ⟨v, hv⟩ := bump (hi.eventually_nhds)
  let K := tsupport v
  have hv' (w) (hw : w ∈ K) := (hv w hw).self_of_nhds
  -- r on the new coordinates; v on the old.
  obtain ⟨r, hr⟩ := bump ((A.tendsto h).eventually v.eventuallyEq_one)

  -- The outer cutoff distributes the bump through our chart
  -- only; near K it's redundant whenever the bump is nonzero.
  let b (w) := v w * r (y w)
  have b0 w (hw : w ∉ K) : b w = 0 := by
    unfold b
    rw [image_eq_zero_of_notMem_tsupport hw, zero_mul]
  have be w (hw : w ∈ K) : b =ᶠ[𝓝 w] r ∘ Y := by
    filter_upwards [hv w hw] with p hp
    change v p * r (y p) = r (Y p)
    rw [hp.2.1]
    by_cases he : Y p ∈ tsupport r
    · have he' : v (Z (Y p)) = 1 := hr _ he
      rw [A.left hp.1] at he'
      rw [he', one_mul]
    · rw [image_eq_zero_of_notMem_tsupport he, mul_zero]
  have xK : x ∈ K := subset_tsupport _ (by
    change v x ≠ 0
    rw [v.eventuallyEq_one.self_of_nhds]; exact one_ne_zero)
  have b1 : b =ᶠ[𝓝 x] 1 :=
    (be x xK).trans ((A.coord h).continuousAt.eventually r.eventuallyEq_one)

  have off w (hw : w ∉ K) : ∀ᶠ p in 𝓝 w, b p = 0 :=
    mem_of_superset ((isClosed_tsupport _).isOpen_compl.mem_nhds hw) fun p => b0 p
  have bh : A.High b := by
    intro w U V hp
    by_cases hw : w ∈ K
    · exact ((A.trans hp (hv' w hw).1).post (g := r) hJ
        (Eventually.of_forall fun _ => r.contDiff.contDiffAt)).congr
        ((A.tendsto hp).eventually (be w hw))
    · exact hlAt_const.congr ((A.tendsto hp).eventually (off w hw))

  -- In high coordinates the identity is z; smooth this.
  obtain ⟨g, hg, g0, gs, _⟩ := smooth_family hz
  refine ⟨⟨b, fun ε => g ε ∘ y, K, v.hasCompactSupport, ?_, b0, ?_, ?_, ?_, bh, ?_⟩,
    mem_interior_iff_mem_nhds.mpr b1⟩
  · exact fun w hw => ⟨Y, Z, (hv' w hw).1⟩
  · exact v.contDiff.mul (r.contDiff.comp hy)
  · exact hg.comp (contDiff_fst.prodMk (hy.comp contDiff_snd))
  · intro w hw
    rw [g0]
    exact (hv' w hw).2.2
  · intro ε hε w U V hp
    by_cases hw : w ∈ K
    · have h' : HLAt J (y ∘ V) (U w) :=
        (A.trans hp (hv' w hw).1).congr
          ((A.tendsto hp).eventually <| (hv w hw).mono fun _ hq => hq.2.1)
      exact (bh hp).smul (h'.post (g := g ε) hJ
        (Eventually.of_forall fun _ => (gs ε hε).contDiffAt)) hJ
    · refine (hlAt_const (a := 0)).congr ?_
      filter_upwards [(A.tendsto hp).eventually (off w hw)] with q hq
      simp only [Function.comp_apply, hq, zero_smul]

section partition

variable {A : HighAtlas d n J} (s : ℕ → A.Seed)

/-- Successively remove the bumps. `mask i * b i` are the
partition of unity; pointwise they telescope. -/
def mask : ℕ → X d → ℝ
  | 0 => fun _ => 1
  | i+1 => fun x => mask i x * (1 - (s i).b x)

theorem mask_reg (hJ : (d : ℕ∞) + 4 ≤ J) (i) :
    ContDiff ℝ n (mask s i) ∧ A.High (mask s i) := by
  induction i with
  | zero => exact ⟨contDiff_const, fun _ _ _ _ => hlAt_const⟩
  | succ i ih =>
    refine ⟨ih.1.mul (contDiff_const.sub (s i).bDiff), ?_⟩
    intro w Y Z h
    exact (ih.2 h).smul ((hlAt_const (a := 1)).sub ((s i).high h)) hJ

/-- Increment: replace that part of the identity by its smoothing. -/
def err (i : ℕ) (ε : ℝ) (x : X d) : X d :=
  mask s i x • (s i).b x • ((s i).z ε x - x)

theorem err_reg (hJ : (d : ℕ∞) + 4 ≤ J) (i : ℕ) :
    ContDiff ℝ n (Function.uncurry (err s i)) :=
  ((mask_reg s hJ i).1.comp contDiff_snd).smul
    (((s i).bDiff.comp contDiff_snd).smul ((s i).zDiff.sub contDiff_snd))

theorem err_off (i : ℕ) (ε : ℝ) (x : X d) (hx : x ∉ (s i).K) :
    err s i ε x = 0 := by
  rw [err, (s i).supp _ hx, zero_smul, smul_zero]

/-- The first k increments produce a high function plus
`mask k` times the identity. -/
theorem partial_high (hJ : (d : ℕ∞) + 4 ≤ J)
    (ε : ℕ → ℝ) (he : ∀ i, ε i ≠ 0) (k : ℕ) :
    A.High (fun x => x + ∑ i ∈ Finset.range k, err s i (ε i) x - mask s k x • x) := by
  intro w Y Z hw
  induction k with
  | zero =>
    simp only [Finset.range_zero, Finset.sum_empty, add_zero, mask, one_smul, sub_self]
    exact hlAt_const
  | succ k ih =>
    refine (ih.add (((mask_reg s hJ k).2 hw).smul ((s k).approx _ (he k) hw) hJ)).congr ?_
    refine Eventually.of_forall fun x => ?_
    simp only [Function.comp_apply, mask, Finset.sum_range_succ, err, smul_sub, mul_sub,
      mul_one, sub_smul, mul_smul]
    abel

/-- Locally `mask` is eventually zero. Thus on the full
high locus the series reduces to the finite case. -/
theorem full_high (hJ : (d : ℕ∞) + 4 ≤ J)
    (hs : A.good ⊆ ⋃ i, (s i).cover)
    (ε : ℕ → ℝ) (he : ∀ i, ε i ≠ 0) :
    A.High (fun x => x + ∑' i, err s i (ε i) x) := by
  intro w Y Z hw
  obtain ⟨i, hi⟩ := mem_iUnion.mp (hs (show w ∈ A.good from ⟨Y, Z, hw⟩))
  refine (partial_high s hJ ε he (i+1) hw).congr <| EventuallyEq.comp_tendsto ?_ (A.tendsto hw)
  filter_upwards [mem_interior_iff_mem_nhds.mp hi] with x (hx : _ = _)
  have h0 (j : ℕ) (hj : i+1 ≤ j) : mask s j x = 0 := by
    induction j, hj using Nat.le_induction with
    | base => simp only [mask, hx, sub_self, mul_zero]
    | succ j hj ih => simp only [mask, ih, zero_mul]
  rw [h0 _ le_rfl, zero_smul, sub_zero, tsum_eq_sum (s := Finset.range (i+1))]
  intro j hj
  rw [err, h0 j (not_lt.mp (mt Finset.mem_range.mpr hj)), zero_smul]

end partition

/-- Improve the identity map on the good locus. -/
theorem improve (hJ : (d : ℕ∞) + 4 ≤ J) (hn : 1 ≤ n) :
    ∃ f : X d → X d, ContDiff ℝ n f ∧ A.High f ∧
      ∀ x, x ∉ A.good → f x = x ∧ fderiv ℝ f x = .id ℝ _ := by
  by_cases h : ¬ A.good.Nonempty
  · refine ⟨id, contDiff_id, ?_, fun _ _ => ⟨rfl, fderiv_id⟩⟩
    rintro x Y Z hx
    exact (h ⟨x, Y, Z, hx⟩).elim
  obtain ⟨x₀, hx₀⟩ := not_not.mp h
  have : Nonempty A.Seed := (A.seed hJ hx₀).nonempty
  obtain ⟨s, hs⟩ := (show IsLindelof A.good from .of_coe).indexed_countable_subcover
    (fun t : A.Seed => t.cover) (fun _ => isOpen_interior) (fun x hx =>
      mem_iUnion.mpr (A.seed hJ hx))

  -- Choose ε per term; summably small in all derivatives.
  let v (_ i : ℕ) := (1/2 : ℝ)^i
  have hv : ∀ k : ℕ, (k : ℕ∞) ≤ n → Summable (v k) := fun _ _ => summable_geometric_two
  have hh (i : ℕ) : err s i 0 = fun _ => 0 := by
    funext x
    by_cases hx : x ∈ (s i).K
    · rw [err, (s i).eq x hx, sub_self, smul_zero, smul_zero]
    · exact err_off s i 0 x hx
  choose ε he heg using fun i => small (err_reg s hJ i) (hh i) (s i).compact
    (err_off s i) (δ := (1/2)^i) (by positivity)

  let g i := err s i (ε i)
  let G x := ∑' i, g i x
  have hg i : ContDiff ℝ (n : ℕ∞) (g i) :=
    (err_reg s hJ i).comp (contDiff_const.prodMk contDiff_id)
  have hb (k i : ℕ) (x : X d) (hk : (k : ℕ∞) ≤ n) :
      ‖iteratedFDeriv ℝ k (g i) x‖ ≤ v k i :=
    heg i k (by exact_mod_cast hk) x
  have hG : ContDiff ℝ n G := contDiff_tsum hg hv hb

  refine ⟨fun x => id x + G x, contDiff_id.add hG, full_high s hJ hs ε he, fun x hx => ?_⟩
  have gz i : g i =ᶠ[𝓝 x] (fun _ => 0) :=
    mem_of_superset ((s i).compact.isClosed.isOpen_compl.mem_nhds (show x ∉ (s i).K from
      fun h => hx ((s i).sub h))) (fun _ h => err_off s i _ _ h)
  have h1 : iteratedFDeriv ℝ 1 G x = 0 := by
    refine (iteratedFDeriv_tsum_apply hg hv hb (by exact_mod_cast hn) x).trans ?_
    simp only [((gz _).iteratedFDeriv (𝕜 := ℝ) 1).eq_of_nhds, iteratedFDeriv_fun_zero,
      Pi.zero_apply, tsum_zero]
  have h0 : fderiv ℝ G x = 0 := by
    rw [← norm_eq_zero, ← norm_iteratedFDeriv_one, h1, norm_zero]
  constructor
  · simp only [id, G, (gz _).eq_of_nhds, tsum_zero, add_zero]
  · rw [fderiv_fun_add differentiableAt_id
        (hG.differentiable (by exact_mod_cast (show n ≠ 0 by omega)) x),
      h0, add_zero, fderiv_id]

end HighAtlas

end

end Loc
end

section
namespace Loc
open StableAttractors.ST Atlas
variable {S : ST} {J : ℕ∞} {p : S}

/-! ## Improving charts -/

/-- Level charts yield a `HighAtlas` (of transition maps from the
reference chart c). -/
def highAtlas (S : ST) (J : ℕ∞) (c : Chart 4 S) : HighAtlas 4 41 (J+1) where
  Patch x Y Z := ∃ p, Patch S c p ∧ x = c.coord p ∧
    ∃ b, S.LevelChart J b ∧ p ∈ b.dom ∧ Y = b.coord ∘ c.pt ∧ Z = c.coord ∘ b.pt
  persist := by
    rintro _ _ _ ⟨p, h, rfl, b, hb, hp, rfl, rfl⟩
    filter_upwards [h.tendsto.eventually h.eventually, h.box,
      h.tendsto (hb.chart.dom_mem hp)] with y hy hy' hd
    exact ⟨_, hy, (h.right hy').symm, b, hb, hd, rfl, rfl⟩
  left := by
    rintro _ _ _ ⟨p, h, rfl, b, hb, hp, rfl, rfl⟩
    simp only [Function.comp_apply, h.eq, hb.chart.left hp]
  coord := by
    rintro _ _ _ ⟨p, h, rfl, b, hb, hp, rfl, rfl⟩
    exact h.trans (patch h.reg hb hp)
  pt := by
    rintro _ _ _ ⟨p, h, rfl, b, hb, hp, rfl, rfl⟩
    rw [Function.comp_apply, h.eq]
    exact (patch h.reg hb hp).trans h
  trans := by
    rintro _ _ _ _ _ ⟨p, h, rfl, b, hb, hp, rfl, rfl⟩ ⟨q, h', e, b', hb', hp', rfl, rfl⟩
    obtain rfl : p = q := h.eq.symm.trans ((congrArg _ e).trans h'.eq)
    rw [Function.comp_apply, h.eq]
    refine (transition h.reg hb hb' p hp hp').congr ?_
    filter_upwards [(patch h.reg hb hp).tendsto.eventually h.eventually] with x hx
    simp only [Function.comp_apply, hx.eq]

/-- Apply smoothing in an initial temporal chart b; the jet is
unchanged at our bad point, so we get another temporal chart c.
Metric in the latter is high wherever we have a level chart. -/
theorem improved (hJ : 100 ≤ J) (hs : S.Regular 40) (hp : S.Interior p)
    (bad : ¬ S.LevelAt J p) :
    ∃ c, Patch S c p ∧
      StableAttractors.IsTime (c.metric S.g (c.coord p)) (c.cov S.τ (c.coord p)) dtCov ∧
      ∀ᶠ q in 𝓝[S.pts] p, S.LevelAt J q → HLAt J (c.metric S.g) (c.coord q) := by
  obtain ⟨b, hb, hbp, ht⟩ := hs.exists_temporal_chart hp.1
  have gb : Patch S b p := ⟨hb, hs, hp, hbp⟩
  have hbad : b.coord p ∉ (highAtlas S J b).good := by
    rintro ⟨_, _, q, gq, e, d, hd, hq, _, _⟩
    obtain rfl : p = q := gb.eq.symm.trans ((congrArg _ e).trans gq.eq)
    exact bad ⟨d, hd, hq⟩

  obtain ⟨f, hf, fhigh, fix⟩ := (highAtlas S J b).improve
    (le_trans (by decide) (hJ.trans le_self_add)) (by decide)
  have fh := hb.funcAt_coord hbp
  have eq (v) : S.deriv (f ∘ b.coord) p v = (b.jac p).mv v := by
    have cf : CAt 1 f (b.coord p) := hf.contDiffAt.of_le (by decide)
    rw [(fh.of_le (by decide)).deriv_post hs.good hp.1 cf, (fix _ hbad).2]
    exact hb.deriv_coord hs.good hbp v
  obtain ⟨c, hc, hcp, ce⟩ := (fh.post hf).exists_chart hs.good (by decide) hp.1 (by
    intro v w e
    rw [eq, eq] at e
    exact Mat.mv_injective (hb.det _ hbp) e)

  have gc : Patch S c p := ⟨hc, hs, hp, hcp⟩
  refine ⟨c, gc, ?_, ?_⟩
  · have jac : c.jac p = b.jac p :=
      Mat.ext_mv fun v => by rw [← hc.deriv_coord hs.good hcp, ce, eq]
    have he := ht _ (hb.maps hbp)
    rwa [hc.metric_coord hcp, hc.cov_coord hcp, jac, ← hb.metric_coord hbp, ← hb.cov_coord hbp]
  · filter_upwards [gb.eventually, gc.eventually] with q g h
    rintro ⟨d, hd, hq⟩
    refine h.change_high (patch hs hd hq) hJ (hd.reg _ (hd.chart.maps hq)) ?_
    have hz := fhigh ⟨q, g, rfl, d, hd, hq, rfl, rfl⟩
    rw [Function.comp_apply, g.eq] at hz
    rw [ce]
    exact hz

/-! ## Recovering regularity in an improved chart -/

open MeasureTheory

variable {Λ : ℝ} {u : Set (X 4)} {g : Field4} {x : X 4}

theorem ae_data (hJ : 100 ≤ J) (g : Field4) :
    ∀ᵐ t : ℝ, ∀ y : X 3, TemporalAt 40 g (X.cons t y) →
      HLAt J g (X.cons t y) → HighData J g t y := by
  filter_upwards [ae_hlAt_slice J g, eventually_all.mpr fun i =>
    ae_hlAt_slice (J-1) (pd i g)] with t ht hd
  intro y hg hh
  have hf := smooth_cons (n := ↑(J+1)) t
  have hp i : HLAt (J-1) (pd i g ∘ X.cons t) y :=
    hd i y (hh.pd (le_trans (by decide) hJ) (tsub_add_cancel_of_le (le_trans (by decide) hJ)).le i)
  have he := hf.continuous.continuousAt.eventually (hg.eventually (by decide))
  obtain ⟨a, b⟩ := hlAt_induced (τ := fun _ => dtCov)
    (le_trans (by decide) hJ) (hlAt_of_cAt (Eventually.of_forall fun _ => hf.contDiffAt))
    (ht y hh) hp (hg.metricAt.lower (by decide)) hg.temporal continuousAt_const
    (pullMetric_cons_pos hg.temporal)
  exact ⟨a.congr (he.mono fun _ h => congrArg Prod.fst (induced_cons h.temporal).symm),
    b.congr (he.mono fun _ h => congrArg Prod.snd (induced_cons h.temporal).symm)⟩

lemma both {a : ℝ} {P Q : ℝ → Prop} (hp : ∀ᵐ t, P t)
    (hq : ∀ᶠ t in 𝓝 a, t < a → Q t) :
    ∃ t < a, P t ∧ Q t := by
  obtain ⟨l, r, ha, hs⟩ := mem_nhds_iff_exists_Ioo_subset.mp hq
  obtain ⟨t, ht, hpt⟩ := (Measure.dense_of_ae hp).inter_open_nonempty (Ioo l a)
    isOpen_Ioo (nonempty_Ioo.mpr ha.1)
  exact ⟨t, ht.2, hpt, hs ⟨ht.1, ht.2.trans ha.2⟩ ht.2⟩

/-- High estimates throughout the strict past yield Level at x. -/
theorem coord_level (hJ : 100 ≤ J) (hu : IsOpen u) (hx : x ∈ u)
    (ht : ∀ y ∈ u, TemporalAt 40 g y)
    (hv : ∀ y ∈ u, Einstein Λ g y)
    (past : ∀ y, y ≠ x → (coord u g).Le y x → HLAt J g y) :
    (coord u g).LevelAt J x := by
  have hr := regular_coord_temporal (thick_of_isOpen hu) ht
  obtain ⟨A, m⟩ := moving (N := 40) (by decide) (ht x hx)
  obtain ⟨t, tx, data, l, v, n, r⟩ := both (ae_data hJ g)
    (m.net (fun t q => (A t).F q ∈ u) (m.right.eventually (hu.mem_nhds hx)))
  have hi : HLAt J (A t).H ((A t).Y x) := by
    refine n.high (l.strict.mpr tx) hJ (fun y hy => (r y hy).1)
      (fun y hy => hv _ (r y hy).2) ?_

    intro y hy e
    obtain ⟨ry, hy'⟩ := r y hy.left
    have le := n.map (hr.of_le (by decide)) (A t).F
      (fun z hz => ⟨(r z hz).2, (r z hz).1.reg1, (r z hz).1.iso⟩) hy
    rw [l.inverse] at le
    rw [ry.fixed e] at le hy'
    have ne : y ≠ x := fun h => tx.ne (e.symm.trans (congrArg (· 0) h))
    exact data y.tail ((cons_tail_of e).symm ▸ ht y hy')
      ((cons_tail_of e).symm ▸ past y ne le)

  -- This gives a level chart near x.
  obtain ⟨w, hs, ho, hw⟩ := mem_nhds_iff.mp (inter_mem (n.open_set.mem_nhds n.mem) hi.eventually)
  have hth := thick_of_isOpen ho
  have good y (hy : y ∈ w) := r y (hs hy).1
  have rr : (coord w (A t).H).Regular 40 := regular_coord_temporal hth fun _ hy =>
    ⟨(hs hy).2.cAt (le_trans (by decide) hJ), (good _ hy).1.temp.eventually_temporal⟩
  have hf : (coord w (A t).H).Iso (coord u g) (A t).F :=
    iso_coord hth (fun y hy => (good y hy).2) (fun y hy => (good y hy).1.reg2)
      (fun y hy => (good y hy).1.iso.pull) (fun y hy z => ((good y hy).1.iso.future z).mpr)
  obtain ⟨c, hc, hcx, _⟩ := levelChart_of_coordIso hr rr (by rwa [ho.interior_eq]) (hf.isoAt hw) hi
  rw [l.inverse] at hcx
  exact ⟨c, hc, hcx⟩

end Loc
end

-- end internal

open Loc StableAttractors.ST Atlas -- internal

/-- Recovery of regularity from strict causal predecessors. -/
public theorem ST.levelAt_of_past {J : ℕ∞} (hJ : 100 ≤ J) {S : ST} (hS : S.Regular 40)
    {Λ : ℝ} (hv : S.Vacuum Λ) {p : S} (hp : S.Interior p)
    (past : ∀ᶠ q in 𝓝[S.pts] p, q ≠ p → S.Le q p → S.LevelAt J q) :
    S.LevelAt J p := /-impl-/ by
  by_contra bad
  obtain ⟨c, h, time, high⟩ := improved hJ hS hp bad
  have hc := hS.chart h.toIsChart
  have ht : TemporalAt 40 (c.metric S.g) (c.coord p) :=
    .of_metricAt h.metric ((hc.oriented _ (h.maps h.dom)).oriented time)
  have tend : Tendsto id (𝓝 (c.coord p)) (𝓝[c.box] (c.coord p)) := by
    rw [nhdsWithin_eq_nhds.mpr h.box]; exact tendsto_id
  have tim := hc.isTime_coord (h.maps h.dom) time tend tendsto_const_nhds
  obtain ⟨w, sub, o, we⟩ := mem_nhds_iff.mp (inter_mem h.box <| tim.and <|
    (ht.eventually (by decide)).and (h.tendsto.eventually (past.and high)))
  let R := coord w (c.metric S.g)
  have th := thick_of_isOpen o
  have rt : ∀ y ∈ w, TemporalAt 40 (c.metric S.g) y := fun y hy => (sub hy).2.2.1
  have hr : R.Regular 40 := regular_coord_temporal th rt

  have idIso : R.Iso (S.inChart c) id := by
    refine iso_coord th (fun y hy => (sub hy).1) (fun _ _ => contDiffAt_id) ?_ ?_
    · intro y _
      rw [pullMetric, jac_id, Mat.pull_one]; rfl
    · intro y hy v
      rw [jac_id, Mat.one_mv]
      exact ((hc.oriented _ (sub hy).1).future_iff (sub hy).2.1).mpr
  have f : R.Iso S c.pt :=
    (hS.isoEmb_pt (h.of_le (by decide))).iso.comp idIso hr hc hS
  have hr2 : R.Regular 2 := hr.of_le (by decide)
  have rv := (hr2.vacuum_coord (fun y hy => (rt y hy).metricAt.lower (by decide))).mp
    (hv.of_iso f hr2 (hS.of_le (by decide)))

  have hi : R.Interior (c.coord p) := interior_euclid.mpr (by rwa [o.interior_eq])
  apply bad
  rw [← h.eq]
  apply (levelAt_iff_of_isoAt hr hS hi (f.isoAt we)).mp
  refine coord_level hJ o we rt rv ?_
  intro y ne le
  obtain ⟨b, _, _, pa, a⟩ := sub le.left
  rw [← h.right b]
  apply a
  apply pa (fun eq => ne ((h.right b).symm.trans (congrArg _ eq)))
  have r1 : R.Regular 1 := hr.of_le (by decide)
  have s1 : S.Regular 1 := hS.of_le (by decide)
  rw [← h.eq]
  exact le.map_le r1 s1 fun z hz => ((f.isoAt hz).coneIsoAt r1 s1 hz).toConeMapAt

end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors
