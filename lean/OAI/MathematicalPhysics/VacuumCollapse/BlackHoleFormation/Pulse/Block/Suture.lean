module

public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.Block.Join
public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.AP.PrepAPI
import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.Block.Relay
import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.AP.SystemCongr
import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.AP.GradeTurnLinear
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Analysis.Calculus.Deriv.Slope

/-!
# Joining adjacent cells

The two fields agree on an overlap by Goursat uniqueness. This suffices
to glue, but we also want a clean roof at a corner: widen the first roof
a little so we can interpolate down to the second with no loss of
spacelikeness or of domain. The fields themselves are combined with the
same cutoff to keep regularity up to and across every boundary.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.Block

set_option autoImplicit false

noncomputable section

open Set Filter AP AP.Scri
open scoped ContDiff Topology SmoothBranching.FastInstances SmoothBranching.FastInstances.Normed

namespace Suture

open Cell

/-! ### Smooth interpolation -/

structure Step (l r : ℝ) where
  w : ℝ → ℝ
  cd : ContDiff ℝ ∞ w
  mono : Monotone w
  bounds (v) : w v ∈ Icc 0 1
  lt : l < r
  first (v) : v ≤ l → ∀ᶠ x in 𝓝 v, w x = 0
  last (v) : r ≤ v → ∀ᶠ x in 𝓝 v, w x = 1

namespace Step

variable {l r v : ℝ} (s : Step l r)

lemma exists_of_lt (h : l < r) : Nonempty (Step l r) := by
  obtain ⟨a, h₁, h₂⟩ := exists_between h
  obtain ⟨b, h₃, h₄⟩ := exists_between h₂
  have hp := sub_pos.mpr h₃
  refine ⟨fun x => Real.smoothTransition ((x - a) / (b - a)),
    Real.smoothTransition.contDiff.comp ((contDiff_id.sub contDiff_const).div_const _),
    ?_, fun _ => ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩, h, ?_, ?_⟩
  · intro x y h
    exact Real.smoothTransition.monotone (by gcongr)
  · intro v hv
    filter_upwards [eventually_le_nhds (hv.trans_lt h₁)] with x hx
    exact Real.smoothTransition.zero_of_nonpos
      (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hx) hp.le)
  · intro v hv
    filter_upwards [eventually_ge_nhds (h₄.trans_le hv)] with x hx
    exact Real.smoothTransition.one_of_one_le ((one_le_div hp).mpr (by gcongr))

variable {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]

def mix (v : ℝ) (a b : F) := (1 - s.w v) • a + s.w v • b

lemma same (v) (a : F) : s.mix v a a = a :=
  Convex.combo_self (sub_add_cancel _ _) _

lemma before (h : v ≤ l) : ∀ᶠ x in 𝓝 v, ∀ a b : F, s.mix x a b = a := by
  filter_upwards [s.first _ h] with x hx a b
  simp [mix, hx]

lemma after (h : r ≤ v) : ∀ᶠ x in 𝓝 v, ∀ a b : F, s.mix x a b = b := by
  filter_upwards [s.last _ h] with x hx a b
  simp [mix, hx]

lemma mem {U : Set F} (hc : Convex ℝ U) {a b : F} (ha : a ∈ U) (hb : b ∈ U) :
    s.mix v a b ∈ U :=
  hc ha hb (sub_nonneg.mpr (s.bounds v).2) (s.bounds v).1 (sub_add_cancel _ _)

lemma smooth {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {t : E → ℝ} (ht : ContDiff ℝ ∞ t)
    {n : ℕ∞} {f g : E → F} {x : E}
    (hf : t x ≤ r → ∀ᶠ y in 𝓝 x, ContDiffAt ℝ n f y)
    (hg : l ≤ t x → ∀ᶠ y in 𝓝 x, ContDiffAt ℝ n g y) :
    ∀ᶠ y in 𝓝 x, ContDiffAt ℝ n (fun z => s.mix (t z) (f z) (g z)) y := by
  have hc := ht.continuous.tendsto x
  rcases le_total (t x) l with h|h
  · filter_upwards [hf (h.trans s.lt.le), eventually_eventually_nhds.mpr
      (hc.eventually (s.before (F := F) h))] with y hf hy
    exact hf.congr_of_eventuallyEq (hy.mono fun _ he => he _ _)
  rcases le_total r (t x) with k|k
  · filter_upwards [hg h, eventually_eventually_nhds.mpr
      (hc.eventually (s.after (F := F) k))] with y hg hy
    exact hg.congr_of_eventuallyEq (hy.mono fun _ he => he _ _)
  filter_upwards [hf k, hg h] with y hf hg
  have hw := ((s.cd.comp ht).contDiffAt (x := y)).of_le (WithTop.coe_le_coe.mpr (le_top (a := n)))
  exact ((contDiffAt_const.sub hw).smul hf).add (hw.smul hg)

/-- Interpolate *downwards*, so there's no upper-derivative cost:
the cutoff derivative contributes only a nonpositive term. -/
lemma slope {f g : ℝ → ℝ} {a b d : ℝ}
    (hf : v ≤ r → HasDerivAt f a v ∧ a < d)
    (hg : l ≤ v → HasDerivAt g b v ∧ b < d)
    (h : v ∈ Icc l r → g v ≤ f v) :
    deriv (fun t => s.mix t (f t) (g t)) v < d := by
  rcases le_total v l with h|hl
  · obtain ⟨hf, ha⟩ := hf (h.trans s.lt.le)
    rwa [(hf.congr_of_eventuallyEq ((s.before h).mono fun x he => he _ (g x))).deriv]
  obtain ⟨hg, hb⟩ := hg hl
  rcases le_total r v with h|hr
  · rwa [(hg.congr_of_eventuallyEq ((s.after h).mono fun x he => he (f x) _)).deriv]
  obtain ⟨hf, ha⟩ := hf hr
  have hw := (s.cd.contDiffAt (x := v)).differentiableAt (by simp) |>.hasDerivAt
  refine lt_of_eq_of_lt (((hw.const_sub 1).mul hf).add (hw.mul hg)).deriv ?_
  have hc : (1 - s.w v) * a + s.w v * b < d := s.mem (v := v) (convex_Iio d) ha hb
  have he := mul_le_mul_of_nonneg_left (h ⟨hl, hr⟩) (s.mono.deriv_nonneg (x := v))
  linarith only [he, hc]

end Step

/-!
### Choosing the roof

Geometry only, including the estimates for the domains we'll need.
The left and right roofs meet at time `d.T`, and we widen the left one by
an amount `m * v`: now it's above the right one for a short interval
`[d.T, R]`. Interpolate there. Given a small margin δ in the solutions
and clearance (strict outflow, even throughout collars of width δ
and even allowing a slope increase of δ), we take the widening and
overlap small so that interpolating spends at most δ/4 in height,
and take a margin δ/4 in the new solution. This fits within
the old solutions, and the part in the overlap fits within the left
domain enlarged in height by δ/2. It's *there* (box `across`) that
we'll have agreement by uniqueness: the top is spacelike at least
for the left solution, with no need for independent information
about the interpolated slope or speed.
-/

variable {P : Type}

/-- Padding of the left roof and choice of short overlap (ending at R). -/
structure Roof (a b : Cell P) (d h : Cue P) (δ : ℝ) where
  pos : 0 < δ
  dpos : 0 < d.T
  length : δ ≤ h.T
  heightL : a.Height d δ
  heightR : b.Height h δ
  R : ℝ
  small : R < d.T + δ
  step : Step d.T R
  m : ℝ
  budget : m ≤ δ
  pad : ∀ v ∈ Icc 0 (d.T + δ), m * v ∈ Icc 0 (δ / 4)
  over : ∀ v ∈ Icc d.T R, a.top v + m * v - b.top (v - d.T) ∈ Icc 0 (δ / 4)

variable {a b : Cell P} {d h : Cue P} {δ v : ℝ}

namespace Roof

lemma exists_pad (D : ℝ) (hδ : 0 < δ) :
    ∃ m ∈ Ioc 0 δ, m * D < δ / 4 := by
  have hn : ∀ᶠ m in 𝓝 (0 : ℝ), m * D < δ / 4 :=
    (continuousAt_id.mul continuousAt_const).eventually_lt continuousAt_const
      (by change 0 * D < _; rw [zero_mul]; positivity)
  exact ((small_pos.and (small_le hδ)).and (hn.filter_mono nhdsWithin_le_nhds)).exists

lemma choose (ha : a.Height d δ) (hb : b.Height h δ)
    (hd : 0 < d.T) (hδ : 0 < δ) (hh : δ ≤ h.T) (eq : a.top d.T = b.top 0) :
    Nonempty (Roof a b d h δ) := by
  obtain ⟨m, ⟨hp, hm⟩, hle⟩ := exists_pad (d.T + δ) hδ
  let f v := a.top v + m * v - b.top (v - d.T)
  have lt := lt_add_of_pos_right d.T hδ
  have ca := (ha.cd d.T ⟨hd.le, lt.le⟩).self_of_nhds.continuousAt
  have cb := (hb.cd (d.T - d.T)
    (by rw [sub_self]; exact ⟨le_rfl, add_nonneg (hδ.le.trans hh) hδ.le⟩)).self_of_nhds.continuousAt
  have cf : ContinuousAt f d.T := (ca.add (continuousAt_const.mul continuousAt_id)).sub
    (cb.comp (f := fun v => v - d.T) (continuousAt_id.sub continuousAt_const))
  have hf : f d.T ∈ Ioo 0 (δ / 4) := by
    rw [show f d.T = m * d.T by unfold f; rw [sub_self, eq, add_sub_cancel_left]]
    exact ⟨mul_pos hp hd, (mul_le_mul_of_nonneg_left lt.le hp.le).trans_lt hle⟩
  obtain ⟨R, hr, hR⟩ := mem_nhdsGE_iff_exists_Icc_subset.mp
    ((Eventually.and (eventually_lt_nhds lt)
      (cf (Icc_mem_nhds hf.1 hf.2))).filter_mono nhdsWithin_le_nhds)
  obtain ⟨s⟩ := Step.exists_of_lt hr
  exact ⟨hδ, hd, hh, ha, hb, R, (hR ⟨hr.le, le_rfl⟩).1, s, m, hm,
    fun v hv => ⟨mul_nonneg hp.le hv.1, (mul_le_mul_of_nonneg_left hv.2 hp.le).trans hle.le⟩,
    fun _ hv => (hR hv).2⟩

variable (s : Roof a b d h δ)

/-- The new cell — use the *same* cutoff for the field, with a view
to maintaining regular extensions even at the edges. -/
def cell : Cell P where
  top v := s.step.mix v (a.top v + s.m * v) (b.top (v - d.T))
  u p z := s.step.mix z.v (a.u p z) (b.u p (z.shift (-d.T)))

def box : Box := s.cell.box (d.concat h)
def plus : Box := s.box.grow (δ / 4)
def across : Box := ⟨d.T, s.R, 0, fun v => a.top v + δ / 2⟩

lemma before (hv : v ≤ d.T) : s.cell.top v = a.top v + s.m * v :=
  (s.step.before hv).self_of_nhds _ _

lemma after (hv : s.R ≤ v) : s.cell.top v = b.top (v - d.T) :=
  (s.step.after hv).self_of_nhds _ _

lemma bounds (hv : v ∈ Icc d.T s.R) :
    s.cell.top v ∈ Icc (b.top (v - d.T)) (a.top v + s.m * v) :=
  have h := sub_nonneg.mp (s.over _ hv).1
  s.step.mem (convex_Icc _ _) ⟨h, le_rfl⟩ ⟨le_rfl, h⟩

lemma timeL (hv : v ≤ s.R) (h0 : 0 ≤ v) : v ∈ Icc 0 (d.T + δ) :=
  ⟨h0, hv.trans s.small.le⟩

lemma timeR (hv : d.T ≤ v) (h1 : v ≤ s.plus.hi) :
    v - d.T ∈ Icc 0 (h.T + δ) := by
  change v ≤ d.T + h.T + δ / 4 at h1
  exact ⟨sub_nonneg.mpr hv, by linarith only [h1, s.pos]⟩

lemma bandL (hv : v ≤ s.R) (h0 : 0 ≤ v) :
    s.cell.top v ∈ Icc (a.top v - δ / 4) (a.top v + δ / 4) := by
  obtain ⟨h₁, h₂⟩ := s.pad _ (s.timeL hv h0)
  rcases le_total v d.T with ht|ht
  · rw [s.before ht]
    exact ⟨(sub_le_self _ (h₁.trans h₂)).trans (le_add_of_nonneg_right h₁), add_le_add le_rfl h₂⟩
  obtain ⟨hl, hr⟩ := s.bounds ⟨ht, hv⟩
  exact ⟨le_trans (by linarith only [(s.over _ ⟨ht, hv⟩).2, h₁]) hl, hr.trans (add_le_add le_rfl h₂)⟩

lemma bandR (hv : d.T ≤ v) :
    s.cell.top v ∈ Icc (b.top (v - d.T)) (b.top (v - d.T) + δ / 4) := by
  rcases le_total s.R v with hr|hr
  · rw [s.after hr]
    exact ⟨le_rfl, le_add_of_nonneg_right (by linarith only [s.pos])⟩
  obtain ⟨hl, hu⟩ := s.bounds ⟨hv, hr⟩
  exact ⟨hl, hu.trans (sub_le_iff_le_add'.mp (s.over _ ⟨hv, hr⟩).2)⟩

lemma cd (hv : v ∈ Icc 0 s.plus.hi) :
    ∀ᶠ y in 𝓝 v, ContDiffAt ℝ ∞ s.cell.top y := by
  refine s.step.smooth contDiff_id (f := fun v => a.top v + s.m * v)
    (g := fun v => b.top (v - d.T)) ?_ ?_
  · intro h
    exact (s.heightL.cd _ (s.timeL h hv.1)).mono fun _ hc =>
      hc.add (contDiffAt_const.mul contDiffAt_id)
  · intro h
    have hd : ContDiff ℝ ∞ (fun v => v - d.T) := contDiff_id.sub contDiff_const
    exact ((hd.continuous.tendsto v).eventually (s.heightR.cd _ (s.timeR h hv.2))).mono
      fun y hc => hc.comp y hd.contDiffAt

include s

lemma quarter : 0 < δ / 4 := div_pos s.pos (by norm_num)
lemma budget₄ : δ / 4 ≤ δ := div_le_self s.pos.le (by norm_num)

lemma deep (hv : v ∈ Icc 0 s.plus.hi) : 0 < s.cell.top v := by
  rcases le_total v d.T with hl|hr
  · have hv' := hl.trans s.step.lt.le
    exact lt_of_lt_of_le (sub_pos.mpr (s.budget₄.trans_lt
      (s.heightL.pos _ (s.timeL hv' hv.1)))) (s.bandL hv' hv.1).1
  · exact lt_of_lt_of_le (s.pos.trans (s.heightR.pos _ (s.timeR hr hv.2))) (s.bandR hr).1

lemma time : s.R ≤ s.box.hi :=
  s.small.le.trans (add_le_add le_rfl s.length)

lemma extra : s.box.hi ≤ s.plus.hi :=
  le_add_of_nonneg_right s.quarter.le

lemma good : s.box.Good :=
  ⟨(s.dpos.trans s.step.lt).trans_le s.time,
    fun _ hv => s.deep ⟨hv.1, hv.2.trans s.extra⟩,
    fun _ _ => .of_forall fun _ => contDiffAt_const,
    fun _ hv => s.cd ⟨hv.1, hv.2.trans s.extra⟩⟩

lemma tiny (ha : a.Small d) (hb : b.Small h) : s.cell.Small (d.concat h) := by
  intro v hv
  rcases le_total v d.T with hl|hr
  · have ht := hl.trans s.step.lt.le
    exact ((s.bandL ht hv.1).2.trans (add_le_add le_rfl s.budget₄)).trans_lt
      (s.heightL.tiny ha _ (s.timeL ht hv.1))
  · exact ((s.bandR hr).2.trans (add_le_add le_rfl s.budget₄)).trans_lt
      (s.heightR.tiny hb _ (s.timeR hr (hv.2.trans s.extra)))

variable {z : Pt}

lemma along (hv : v ∈ Icc d.T s.R) : v ∈ Icc 0 (d.T + δ) :=
  s.timeL hv.2 (s.dpos.le.trans hv.1)

omit s in
lemma upper {x y : ℝ} (h : x ≤ y + δ / 4) : x + δ / 4 ≤ y + δ / 2 := by
  linarith only [h]

lemma to_left (hz : z ∈ s.plus.set) (hv : z.v ≤ s.R) :
    z ∈ ((a.box d).grow δ).set :=
  ⟨s.timeL hv hz.1.1, ⟨hz.2.1.1, hz.2.1.2.trans ((upper (s.bandL hv hz.1.1).2).trans
    (add_le_add le_rfl (half_le_self s.pos.le)))⟩, hz.2.2⟩

lemma to_right (hz : z ∈ s.plus.set) (hv : d.T ≤ z.v) :
    z.shift (-d.T) ∈ ((b.box h).grow δ).set :=
  ⟨s.timeR hv hz.1.2, ⟨hz.2.1.1, hz.2.1.2.trans ((upper (s.bandR hv).2).trans
    (add_le_add le_rfl (half_le_self s.pos.le)))⟩, hz.2.2⟩

lemma to_across (hz : z ∈ s.plus.set) (hv : z.v ∈ Icc d.T s.R) :
    z ∈ s.across.set :=
  ⟨hv, ⟨hz.2.1.1, hz.2.1.2.trans (upper (s.bandL hv.2 hz.1.1).2)⟩, hz.2.2⟩

lemma across_left (hz : z ∈ s.across.set) :
    z ∈ ((a.box d).grow δ).set :=
  ⟨s.along hz.1, ⟨hz.2.1.1, hz.2.1.2.trans
    (add_le_add le_rfl (half_le_self s.pos.le))⟩, hz.2.2⟩

lemma across_right (hz : z ∈ s.across.set) :
    z.shift (-d.T) ∈ ((b.box h).grow δ).set := by
  have le : a.top z.v + δ / 2 ≤ b.top (z.v - d.T) + δ := by
    linarith only [s.pos, (s.over _ hz.1).2, (s.pad _ (s.along hz.1)).1]
  exact ⟨s.timeR hz.1.1 (hz.1.2.trans (s.time.trans s.extra)),
    ⟨hz.2.1.1, hz.2.1.2.trans le⟩, hz.2.2⟩

lemma across_good : s.across.Good :=
  ⟨s.step.lt, fun _ hv => add_pos (s.pos.trans (s.heightL.pos _ (s.along hv))) (half_pos s.pos),
    fun _ _ => .of_forall fun _ => contDiffAt_const,
    fun _ hv => (s.heightL.cd _ (s.along hv)).mono fun _ hc => hc.add contDiffAt_const⟩

lemma before_u (hv : z.v ≤ d.T) (p : P) : s.cell.u p =ᶠ[𝓝 z] a.u p :=
  (continuousAt_fst.fst.eventually (s.step.before hv)).mono fun _ he => he _ _

lemma after_u (hv : s.R ≤ z.v) (p : P) :
    s.cell.u p =ᶠ[𝓝 z] fun z => b.u p (z.shift (-d.T)) :=
  (continuousAt_fst.fst.eventually (s.step.after hv)).mono fun _ he => he _ _

lemma finish : s.cell.top (d.T + h.T) = b.top h.T := by
  rw [s.after (v := d.T + h.T) s.time, add_sub_cancel_left]

lemma keeps {ε : ℝ} (hε : δ ≤ ε) :
    (s.cell.later d.T).Keeps b ε := by
  have le (v : ℝ) (hv : ε ≤ v) : s.R ≤ d.T + v :=
    s.small.le.trans (add_le_add le_rfl (hε.trans hv))
  constructor
  · intro v hv
    change s.cell.top _ = _
    rw [s.after (le v hv), add_sub_cancel_left]
  · intro p z hv
    let q : Pt := ((d.T + z.v, z.w), z.u)
    have he : q.shift (-d.T) = z :=
      Prod.ext (Prod.ext (add_sub_cancel_left _ _) rfl) rfl
    change s.cell.u p q = _
    rw [(s.after_u (z := q) (le _ hv) p).self_of_nhds]
    exact congrArg (b.u p) he

end Roof

/-! ### Seam hypotheses at one parameter -/

variable [NormedAddCommGroup P] [NormedSpace ℝ P]

structure Seam (s : Roof a b d h δ) (k : ℕ) (p : P) (x y f : Face) : Prop where
  order : 2 ≤ k
  cd : ContDiff ℝ ∞ (d.concat h).L
  live : Live (d.concat h).L ((d.concat h).S p) univ
  leftL : EqOn d.L (d.concat h).L (Iio (d.T + δ))
  rightL : EqOn (fun v => h.L (v - d.T)) (d.concat h).L (Ioi (d.T - δ))
  leftS : ∀ v < d.T + δ, ∀ u, u ≠ 0 →
    d.S p (v, u) = (d.concat h).S p (v, u)
  rightS : ∀ v > d.T - δ, ∀ u, u ≠ 0 →
    h.S p (v - d.T, u) = (d.concat h).S p (v, u)
  left : a.Run k d p 1 x y δ
  right : b.Run k h p 1 y f δ
  collarL : a.Collar k d p δ
  collarR : b.Collar k h p δ

variable {s : Roof a b d h δ} {k : ℕ} {p : P} {x y f : Face} {z : Pt}

namespace Seam

variable (m : Seam s k p x y f)
include m

lemma joint (hz : z ∈ s.plus.set) :
    ContDiffAt ℝ k (Function.uncurry s.cell.u) (p, z) := by
  refine (s.step.smooth (t := fun q => q.2.v) contDiff_snd.fst.fst
    (n := k) (x := (p, z)) (f := Function.uncurry a.u)
    (g := fun q => b.u q.1 (q.2.shift (-d.T))) ?_ ?_).self_of_nhds
  · exact fun hv => (m.collarL.cd _ (s.to_left hz hv)).eventually (by simp)
  · intro hv
    exact ((m.collarR.cd _ (s.to_right hz hv)).comp (p, z)
      (f := fun q => (q.1, q.2.shift (-d.T)))
      (contDiffAt_fst.prodMk ((cd_shift _ _).comp contDiff_snd).contDiffAt)).eventually (by simp)

lemma equiv : IsEquiv (s.cell.u p) := by
  intro z hz t ht
  change s.step.mix z.v _ (b.u p ((z.shift (-d.T)).turn t)) =
    State.turnL t (s.step.mix z.v _ _)
  rw [m.left.solves.equiv _ hz t ht, m.right.solves.equiv (z.shift (-d.T)) hz t ht,
    Step.mix, Step.mix, map_add, map_smul, map_smul]
  rfl

lemma left_lapse (hv : z.v ≤ s.R) :
    lapse d.L =ᶠ[𝓝 z] lapse (d.concat h).L :=
  lapse_germ isOpen_Iio m.leftL (hv.trans_lt s.small)

lemma right_lapse (hv : d.T ≤ z.v) :
    (fun z => lapse h.L (z.shift (-d.T))) =ᶠ[𝓝 z] lapse (d.concat h).L :=
  lapse_germ isOpen_Ioi m.rightL ((sub_lt_self _ s.pos).trans_le hv)

/-! ### Both fields satisfy the new problem -/

variable {u : Q}

lemma first (hv : v ≤ s.R) (hu : u ≠ 0) :
    pay 1 d.L (d.S p) 0 x.bill (v, u) =
      pay 1 (d.concat h).L ((d.concat h).S p) 0 x.bill (v, u) ∧
    broadcast 1 d.L (d.S p) 0 x.bill (v, u) =
      broadcast 1 (d.concat h).L ((d.concat h).S p) 0 x.bill (v, u) :=
  trace_agree 1 isOpen_Iio ordConnected_Iio (add_pos s.dpos s.pos) m.leftL m.leftS
    (fun _ _ => rfl) (hv.trans_lt s.small) hu

lemma solves_left (hz : z ∈ ((a.box d).grow δ).set) (hv : z.v ≤ s.R) :
    ((d.concat h).problem p 1 x).SolvesAt s.plus (a.u p) z :=
  have q := m.left.solves.onSet z hz
  ⟨q.full.congr (.refl _ _) (m.left_lapse hv), q.left,
    fun hw => (q.bot hw).trans (m.first hv hz.2.2).2⟩

lemma second (hv : d.T ≤ v) (hu : u ≠ 0) :
    pay 1 h.L (h.S p) 0 y.bill (v - d.T, u) =
      pay 1 (d.concat h).L ((d.concat h).S p) 0 x.bill (v, u) ∧
    broadcast 1 h.L (h.S p) 0 y.bill (v - d.T, u) =
      broadcast 1 (d.concat h).L ((d.concat h).S p) 0 x.bill (v, u) := by
  have start u hu := (m.left.paid u hu).symm.trans (m.first s.step.lt.le hu).1
  have hn : 0 ∈ Ioi (-δ) := neg_lt_zero.mpr s.pos
  have lt {t} (ht : t ∈ Ioi (-δ)) : d.T - δ < t + d.T := by
    linarith only [show -δ < t from ht]
  have hl : EqOn h.L (fun t => (d.concat h).L (t + d.T)) (Ioi (-δ)) := by
    intro t ht
    simpa only [add_sub_cancel_right] using m.rightL (mem_Ioi.mpr (lt ht))
  have hs (t) (ht : t ∈ Ioi (-δ)) (u) (hu : u ≠ 0) :
      h.S p (t, u) = (d.concat h).S p (t + d.T, u) := by
    simpa only [add_sub_cancel_right] using m.rightS _ (lt ht) u hu
  simpa only [sub_add_cancel] using trace_later m.live m.left.left.cash start
    isOpen_Ioi ordConnected_Ioi hn hl hs (mem_Ioi.mpr
      ((mem_Ioi.mp hn).trans_le (sub_nonneg.mpr hv))) hu

lemma solves_right (hz : z.shift (-d.T) ∈ ((b.box h).grow δ).set) (hv : d.T ≤ z.v) :
    ((d.concat h).problem p 1 x).SolvesAt s.plus (fun z => b.u p (z.shift (-d.T))) z :=
  have q := m.right.solves.onSet _ hz
  ⟨q.full.shift.congr (.refl _ _) (m.right_lapse hv),
    fun h0 => ((s.dpos.trans_le hv).ne' h0).elim,
    fun hw => (q.bot hw).trans (m.second hv hz.2.2).2⟩

/-! ### Overlap agreement -/

variable [GoursatAPI]

/-- Use the seam data as left boundary data on `across`. -/
lemma agree :
    EqOn (a.u p) (fun z => b.u p (z.shift (-d.T))) s.across.set := by
  let R := { (d.concat h).problem p 1 x with left := fun z => y.psi (z.w, z.u) }
  have hl : R.Solves k s.across (a.u p) := by
    refine ⟨m.left.solves.equiv, fun z hz => m.left.solves.cd z (s.across_left hz), ?_⟩
    intro z hz
    have ha := s.across_left hz
    have q := m.solves_left ha hz.1.2
    refine ⟨q.full, ?_, q.bot⟩
    rcases z with ⟨⟨v, w⟩, u⟩
    intro (he : v = d.T)
    subst v
    exact m.left.psi w ha.2.1 u hz.2.2
  have hr : R.Solves k s.across (fun z => b.u p (z.shift (-d.T))) := by
    refine ⟨fun z hz => m.right.solves.equiv (z.shift (-d.T)) hz,
      fun z hz => (m.right.solves.cd _ (s.across_right hz)).comp z (cd_shift _ _).contDiffAt, ?_⟩
    intro z hz
    have hb := s.across_right hz
    have q := m.solves_right hb hz.1.1
    exact ⟨q.full, fun he => (m.right.solves.onSet _ hb).left (sub_eq_zero.mpr he), q.bot⟩
  have ho : R.Out s.across (a.u p) := by
    intro z hz hw
    change deriv (fun v => a.top v + δ / 2) z.v ≤
      (a.u p z).speed z.w (lapse (d.concat h).L z)
    rw [deriv_add_const, ←(m.left_lapse hz.1.2).self_of_nhds]
    refine (le_add_of_nonneg_right s.pos.le).trans
      (m.collarL.slope z (s.along hz.1) ?_ hz.2.2).le
    rw [hw]
    exact ⟨(sub_le_self _ s.pos.le).trans (le_add_of_nonneg_right (half_pos s.pos).le),
      add_le_add le_rfl (half_le_self s.pos.le)⟩
  exact unique m.order s.across_good m.cd rfl ho hl hr

lemma across : EqOn (a.u p) (s.cell.u p) s.across.set := by
  intro z hz
  change _ = s.step.mix z.v (a.u p z) _
  rw [m.agree hz]
  exact (s.step.same ..).symm

lemma same_left (hz : z ∈ s.plus.set) (hv : z.v ≤ s.R) :
    s.cell.u p z = a.u p z := by
  rcases le_total z.v d.T with ht|ht
  · exact (s.before_u ht p).self_of_nhds
  · exact (m.across (s.to_across hz ⟨ht, hv⟩)).symm

lemma same_right (hz : z ∈ s.plus.set) (hv : d.T ≤ z.v) :
    s.cell.u p z = b.u p (z.shift (-d.T)) := by
  rcases le_total s.R z.v with ht|ht
  · exact (s.after_u ht p).self_of_nhds
  · exact (m.same_left hz ht).trans (m.agree (s.to_across hz ⟨hv, ht⟩))

/-! ### Exact solution on the larger box -/

/-- In the overlap the joined field agrees with either original one
(up to closed boundary, so use the field comparison lemma). Away
from the overlap the fields agree even on extensions locally. -/
lemma solves :
    ((d.concat h).problem p 1 x).Solves k s.plus (s.cell.u p) := by
  have cd (z) (hz : z ∈ s.plus.set) : ContDiffAt ℝ k (s.cell.u p) z :=
    (m.joint hz).comp z (contDiffAt_const.prodMk contDiffAt_id)
  refine ⟨m.equiv, cd, ?_⟩
  intro z hz
  rcases le_total z.v s.R with hv|hv
  · have ha := s.to_left hz hv
    have q := m.solves_left ha hv
    refine ⟨?_, ?_, ?_⟩
    · rcases le_total z.v d.T with ht|ht
      · exact q.full.congr (s.before_u ht p).symm (.refl _ _)
      · exact full_transfer ((by decide : 1 ≤ 2).trans m.order)
          s.across_good (s.to_across hz ⟨ht, hv⟩) m.cd
          (m.left.solves.cd _ ha) (cd _ hz) m.across q.full
    · rw [m.same_left hz hv]; exact q.left
    · rw [m.same_left hz hv]; exact q.bot
  · have ht := s.step.lt.le.trans hv
    have q := m.solves_right (s.to_right hz ht) ht
    refine ⟨q.full.congr (s.after_u hv p).symm (.refl _ _), ?_, ?_⟩
    · rw [m.same_right hz ht]; exact q.left
    · rw [m.same_right hz ht]; exact q.bot

lemma run : s.cell.Run k (d.concat h) p 1 x f (δ / 4) := by
  refine ⟨m.solves, m.left.left, m.right.right, ?_, ?_⟩
  · intro u hu
    have hp := (m.second (show d.T ≤ d.T + h.T from s.step.lt.le.trans s.time) hu).1
    rw [add_sub_cancel_left] at hp
    exact hp.symm.trans (m.right.paid u hu)
  · intro w hw u hu
    change w ∈ Icc 0 (s.cell.top (d.T + h.T) + δ / 4) at hw
    rw [s.finish] at hw
    change ((s.cell.later d.T).u p ((h.T, w), u)).ψ 4 = _
    rw [(s.keeps le_rfl).u _ _ s.length]
    exact (m.right.shrink s.budget₄).psi w hw u hu

/-- Both input slopes have strict outflow even on a collar and allowing
the pad; now we can compare at *the same speed*. -/
lemma out (hz : z ∈ s.plus.set) (hw : z.w = s.cell.top z.v) :
    deriv s.cell.top z.v < s.cell.speedAt (d.concat h) p z := by
  refine s.step.slope (a := deriv a.top z.v + s.m * 1) (b := deriv b.top (z.v - d.T) * 1)
    (f := fun v => a.top v + s.m * v) (g := fun v => b.top (v - d.T))
    ?_ ?_ (fun hv => sub_nonneg.mp (s.over _ hv).1)
  · intro hv
    have hza := s.to_left hz hv
    have hc := (s.heightL.cd _ hza.1).self_of_nhds.differentiableAt (by simp)
    have der := hc.hasDerivAt.add ((hasDerivAt_id' z.v).const_mul s.m)
    refine ⟨der, ?_⟩
    unfold speedAt
    rw [m.same_left hz hv, ←(m.left_lapse hv).self_of_nhds, mul_one]
    exact (add_le_add le_rfl s.budget).trans_lt (m.collarL.slope z hza.1
      ⟨(sub_le_sub_left s.budget₄ _).trans ((s.bandL hv hz.1.1).1.trans hw.ge), hza.2.1.2⟩ hz.2.2)
  · intro hv
    have hzb := s.to_right hz hv
    have hc := (s.heightR.cd _ hzb.1).self_of_nhds.differentiableAt (by simp)
    have der := hc.hasDerivAt.comp z.v ((hasDerivAt_id' z.v).sub_const d.T)
    refine ⟨der, ?_⟩
    unfold speedAt
    rw [m.same_right hz hv, ←(m.right_lapse hv).self_of_nhds, mul_one]
    exact (le_add_of_nonneg_right s.pos.le).trans_lt (m.collarR.slope _ hzb.1
      ⟨(sub_le_self _ s.pos.le).trans ((s.bandR hv).1.trans hw.ge), hzb.2.1.2⟩ hz.2.2)

end Seam

/-! ### Joining families -/

variable {K : Set P} {X Y F : P → Face}

namespace Roof

omit [NormedAddCommGroup P] [NormedSpace ℝ P] in
lemma le_right (s : Roof a b d h δ) (hv : 0 ≤ v) : b.top v ≤ s.cell.top (d.T + v) := by
  have he := (s.bandR (le_add_of_nonneg_right (a := d.T) hv)).1
  rwa [add_sub_cancel_left] at he

variable [GoursatAPI]

lemma joined (m : ∀ᶠ p in 𝓝ˢ K, Seam s k p (X p) (Y p) (F p)) :
    s.cell.Joined a b K d h := by
  refine ⟨⟨?_, ?_⟩, ⟨fun _ hv => s.le_right hv.1, ?_⟩, ?_, s.finish, s.tiny⟩
  · intro v hv
    rw [s.before hv.2]
    exact le_add_of_nonneg_right (s.pad _ (s.timeL (hv.2.trans s.step.lt.le) hv.1)).1
  · exact .of_forall fun p _ hz => (s.before_u hz.1.2 p).self_of_nhds
  · refine m.mono fun p hp z hz => ?_
    let q : Pt := ((d.T + z.v, z.w), z.u)
    have ht : d.T ≤ q.v := le_add_of_nonneg_right hz.1.1
    have hq : q ∈ s.plus.set :=
      s.box.subset_grow s.quarter.le ⟨⟨s.dpos.le.trans ht, add_le_add le_rfl hz.1.2⟩,
        ⟨hz.2.1.1, hz.2.1.2.trans (s.le_right hz.1.1)⟩, hz.2.2⟩
    have he : q.shift (-d.T) = z := Prod.ext (Prod.ext (add_sub_cancel_left _ _) rfl) rfl
    exact (hp.same_right hq ht).trans (congrArg _ he)
  · rw [s.before s.dpos.le, mul_zero, add_zero]

lemma valid (m : ∀ᶠ p in 𝓝ˢ K, Seam s k p (X p) (Y p) (F p))
    (good : (d.concat h).Good K) :
    s.cell.Valid k K (d.concat h) X F := by
  refine ⟨good, s.good, ?_, ?_, _, s.quarter, m.mono fun _ hp => hp.run⟩
  · intro p hp v hv u hu
    have hz : ((v, s.cell.top v), u) ∈ s.box.set := ⟨hv, ⟨(s.good.depth _ hv).le, le_rfl⟩, hu⟩
    exact (m.self_of_nhdsSet p hp).out (s.box.subset_grow s.quarter.le hz) rfl
  · exact fun _ hz => (m.self_of_nhdsSet _ hz.1).joint (s.box.subset_grow s.quarter.le hz.2)

end Roof

end Suture

open Cell Suture

public theorem provideJoin [GoursatAPI] : JoinAPI where
  join {P} _ _ {k K a b d h X Y F} hk hK ha hb hm ht {ε} hε := by
    have good := ha.good.concat hb.good hm
    have H : ∀ᶠ δ in 𝓝[>] (0 : ℝ), δ ≤ ε ∧ ∃ s : Roof a b d h δ,
        ∀ᶠ p in 𝓝ˢ K, Seam s k p (X p) (Y p) (F p) := by
      filter_upwards [small_pos, small_le hε, small_le hb.good.pos, height ha.box, height hb.box,
        ha.good.small.filter_mono nhdsWithin_le_nhds, hb.good.small.filter_mono nhdsWithin_le_nhds,
        ha.collar hK, hb.collar hK, ha.grown, hb.grown]
        with δ hδ he hl h1 h2 e1 e2 c1 c2 r1 r2
      have o := e1.overlap e2 hm hδ
      obtain ⟨s⟩ := Roof.choose h1 h2 ha.good.pos hδ hl ht
      refine ⟨he, s, ?_⟩
      filter_upwards [good.live, o.before_S, o.after_S, c1, c2, r1, r2] with p live hl hr ca cb ra rb
      exact ⟨hk, good.cdL, live, fun v hv => (o.before v (mem_Iio.mp hv).le).symm,
        fun v hv => (o.after v (mem_Ioi.mp hv).le).symm,
        fun v hv u hu => (hl v hv.le u hu).symm,
        fun v hv u hu => (hr v hv.le u hu).symm,
        ra, rb, ca, cb⟩
    obtain ⟨δ, he, s, m⟩ := H.exists
    exact ⟨s.cell, Roof.valid m good, Roof.joined m, s.keeps he⟩

end

end OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.Block
