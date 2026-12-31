module

public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.Bureau
public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.StressInverse.Press

/-!
# The RI transaction office: continuity

Validating the transaction purses and receipt continuity in
the sense of `Lim`. Supplies the elementary transactions (`Office`, specified
in Sale), completing the work from Bureau.
-/

open OAI.Analysis.AsymptoticField AnalyticBall
open SeparatedParameters OAI.Analysis.Harmonic.SolidHarmonic
open OAI.Analysis.PotentialTheory.BiotSavart
open scoped MovingDomain OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section
namespace PressureFeedback.StressInverse

open Analysis.AsymptoticField MovingDomain Set Filter Topology
open scoped FastCol Repinning.Fast StressInverse.Fast FastMatrix Matrix Matrix.Norms.Elementwise

namespace ProbeBudget.Bureau

/-!
## Convergence for the Office budgets

Use Loan itself as the ambient budget; when passing constraints
to limits, errors really are small in that budget. Thus continuity
of differentiation is already provided by estimates from the ledger.
For velocity constraints we also pass through Biot–Savart, with the
compact-marker support of the curls imposed first.
-/

section
variable [Scale]

section
variable {X : Type} {X₀ : ℕ → Type} [Model X X₀] [NormedAddCommGroup X] [NormedSpace 𝓡 X]
variable {Y : Type} {Y₀ : ℕ → Type} [Model Y Y₀] [NormedAddCommGroup Y] [NormedSpace 𝓡 Y]

variable {S : MovingDomain.Sheet X}

/-- Loan-small error around a regular center (the center need not be
budgeted). -/
structure Approach (S : MovingDomain.Sheet X) (u : ℕ → X → Y) (x : X → Y) : Prop where
  reg : RegularOn x S.dom
  lim : (Sheet.purse S Y).Lim u x

namespace Approach

variable {u : ℕ → X → Y} {x y : X → Y}

lemma get (h : Approach S u x) {p} (hp : p ∈ S.dom) :
    Tendsto (fun n => u n p) atTop (𝓝 (x p)) :=
  (uniform h.lim).tendsto_at hp

variable [ModelVectorSpace X X₀] [FiniteDimensional 𝓡 X]
  [ModelVectorSpace Y Y₀] [FiniteDimensional 𝓡 Y]

lemma add_profile (h : Approach S u x) (ok : S.OK)
    {α : ℕ → 𝓡} {a} (ha : Tendsto α atTop (𝓝 a)) (hy : MovingDomain.HasLineExtensionBound S y) :
    Approach S (fun n => u n + α n • y) (x + a • y) := by
  refine ⟨h.reg.add ((RegularOn.const a).smul (hy.reg ok)), ?_⟩
  obtain ⟨c, hc⟩ := hy
  have v : ((Sheet.purse S Y).discount c).Lim (fun n => α n • y) (a • y) := by
    intro ε he
    filter_upwards [AnalyticGauge.std_lim.mpr ha ε he] with n hn
    change MovingDomain.LineExtensionBound _ _ (c * ε)
    rw [mul_comm, ← sub_smul]
    exact ((LineExtensionBound.const S _).mono hn).smul hc
  intro ε he
  filter_upwards [h.lim ε he, v.undiscount (Sheet.laws S Y) ε he] with n hn hn'
  rw [add_sub_add_comm]
  exact (Sheet.laws S _).add hn hn'

variable {Z : Type} {Z₀ : ℕ → Type} [Model Z Z₀] [NormedAddCommGroup Z] [NormedSpace 𝓡 Z]
  [ModelVectorSpace Z Z₀] [FiniteDimensional 𝓡 Z]

/-- Pass through an operator with a linear estimate. -/
lemma map (h : Approach S u x) (ok : S.OK) (F : (X → Y) → X → Z)
    (hr : RegularOn (F x) S.dom)
    (ha : ∀ {v}, RegularOn v S.dom → EqOn (F (v + x)) (F v + F x) S.dom)
    {C : ℝ} (hb : ∀ {v A}, MovingDomain.LineExtensionBound S v A →
      MovingDomain.LineExtensionBound S (F v) (A * C)) :
    Approach S (fun n => F (u n)) (F x) := by
  refine ⟨hr, AnalyticGauge.Lim.undiscount (C := C) ?_ (Sheet.laws S Z)⟩
  intro ε he
  filter_upwards [h.lim ε he] with n hn
  change MovingDomain.LineExtensionBound S (F (u n) - F x) (C * ε)
  rw [mul_comm]
  have e := ha (LineExtensionBound.reg hn ok)
  rw [sub_add_cancel] at e
  exact (hb hn).congr fun _ hp => sub_eq_iff_eq_add.mpr (e hp)

end Approach
end

variable [Params] {d : ProbeBudget}

section Operators

variable [HarmonicTransfer.FarApart]

lemma Approach.nsdiv {u : ℕ → Stress} {x} (h : Approach d.L.sheet u x) (c : d.Climate) :
    Approach d.L.sheet (fun n => -MovingDomain.sdivY d.Y (u n)) (-MovingDomain.sdivY d.Y x) :=
  h.map c.sheet _ (c.move.reg_sdivY h.reg).neg
    (fun hv => negative_force_add c hv h.reg) (fun hv => (c.sdiv hv).neg)

variable {u : ℕ → Vec} {x} (h : Approach d.L.sheet u x) (c : d.Climate)
include h c

lemma Approach.curl :
    Approach d.L.sheet (fun n => MovingDomain.curlY d.Y (u n)) (MovingDomain.curlY d.Y x) :=
  h.map c.sheet _ (c.move.reg_curlY h.reg)
    (fun hv _ hp => MovingDomain.curlY_add (hv.regAt (c.move.nhds hp))
      (h.reg.regAt (c.move.nhds hp))) c.curl

lemma Approach.div :
    Approach d.L.sheet (fun n => MovingDomain.divY d.Y (u n)) (MovingDomain.divY d.Y x) :=
  h.map c.sheet _ (c.move.reg_divY h.reg)
    (fun hv _ hp => MovingDomain.divY_add (hv.regAt (c.move.nhds hp)) (h.reg.regAt (c.move.nhds hp)))
    (fun hv => (c.jac hv).trace)

omit [HarmonicTransfer.FarApart] in
lemma Approach.recoil' :
    Approach d.L.sheet (fun n => MovingDomain.recoil d.Y (u n)) (MovingDomain.recoil d.Y x) := by
  obtain ⟨r, hr, hl⟩ := c.clock.lower
  refine h.map c.sheet _ (c.move.reg_recoil h.reg)
    (fun hv _ hp => MovingDomain.recoil_add (hv.regAt (c.move.nhds hp))
      (h.reg.regAt (c.move.nhds hp)))
    (C := max r⁻¹ d.tier.G) ?_
  intro v a hv
  have hd : MovingDomain.LineExtensionBound d.L (MovingDomain.dot v) (a * r⁻¹) := by
    refine hv.dirDerivWithin_price c.sheet (inv_nonneg.mpr hr.le) fun b hb p hp => ?_
    rw [← div_eq_mul_inv, div_lt_one hr] at hb
    exact Or.inl ⟨smul_zero _, c.clock.small (c.time hp)
      (by simpa using hb.trans_le (hl _ (c.time hp)))⟩
  rw [mul_max_of_nonneg _ _ hv.nonneg, mul_comm a d.tier.G]
  exact hd.add (c.belt.grad.mulVec hv)

end Operators

/-! Launch data. Their support condition involves the curl of the
vertical covector, so check closure within the ambient Loan. -/


abbrev launchSheet (d : ProbeBudget) := space d.tier.H pRate

lemma Approach.launch {u} {x} (h : Approach (launchSheet d) u x) (p) :
    Tendsto (fun n => ccurl univ (vertical (u n)) p) atTop (𝓝 (ccurl univ (vertical x) p)) := by
  have v : Approach (launchSheet d) (fun n => vertical (u n)) (vertical x) :=
    h.map (space_ok ..) _ (h.reg.smul (.const _)) (fun _ _ _ => add_smul ..)
      (fun hv => hv.smul (LineExtensionBound.const _ _))
  have dv (a) : Approach (launchSheet d)
      (fun n => dirDerivWithin univ a (vertical (u n))) (dirDerivWithin univ a (vertical x)) :=
    v.map (space_ok ..) _ (v.reg.cds_univ isOpen_univ [_])
      (fun hy _ _ => (hy.regAt univ_mem).cdr.dirDerivWithin_add (v.reg.regAt univ_mem).cdr _)
      (fun hy => space_dirDerivWithin hy _)
  rw [tendsto_pi_nhds]
  intro i
  simp_rw [ccurl_apply]
  exact (tendsto_pi_nhds.mp ((dv _).get (mem_univ p)) _).sub
    (tendsto_pi_nhds.mp ((dv _).get (mem_univ p)) _)

lemma sealCurl : AnalyticGauge.Sealed (Sheet.purse (launchSheet d) 𝓡) (fun x _ =>
    Regular (vertical x) ∧ EqOn (ccurl univ (vertical x)) 0 (MovingDomain.fibre d.K d.launch)ᶜ) := by
  apply AnalyticGauge.Sealed.pred
  · rw [vertical_zero]
    exact ⟨.const _, fun _ _ => ccurl_const _ 0 _⟩
  · rintro x y ⟨vx, hx⟩ ⟨vy, hy⟩
    rw [vertical_add]
    refine ⟨vx.add vy, fun _ hp => ?_⟩
    exact ((vx.regAt univ_mem).ccurl_add (vy.regAt univ_mem)).trans
      (by rw [hx hp, hy hp, Pi.zero_apply, add_zero])
  · rintro x ⟨vx, hx⟩ c
    rw [vertical_smul]
    refine ⟨(RegularOn.const c).smul vx, fun p hp => ?_⟩
    change ccurl univ (fun q => c • vertical x q) p = 0
    rw [ccurl_smul_post, hx hp, Pi.zero_apply, smul_zero]
  · intro u x r hx hl hu
    have a : Approach (launchSheet d) u x := ⟨space_regular hx, hl⟩
    exact ⟨a.reg.smul (.const _), fun _ hp =>
      tendsto_nhds_unique_of_eventuallyEq (a.launch _) tendsto_const_nhds
        (.of_forall fun n => (hu n).2 hp)⟩

omit [Scale] [Params] in
private lemma support_condition {X Y : Type} [Zero Y] {f : X → Y} {K : Set X} :
    Function.support f ⊆ K ↔ EqOn f 0 Kᶜ :=
  Function.support_subset_iff'

lemma goodHeight : (AnalyticGauge.table univ d.Height).Good := by
  have e : AnalyticGauge.Sealed (Sheet.purse (launchSheet d) 𝓡) (fun x _ =>
      EqOn x 0 d.diskᶜ ∧ (d.tier ≠ .E → EqOn x 0 univ)) :=
    .and (Asymptotic.Purse.Sealed.out (subset_univ _))
      (.all fun _ => Asymptotic.Purse.Sealed.out subset_rfl)
  refine (sealCurl.and e).upgrade (b := d.Height) (Sheet.good (launchSheet d) _)
    (C := pPrice) (Real.exp_pos _).le fun x r => ?_
  rw [← support_condition, ← support_condition, eqOn_univ]
  exact ⟨fun hx => ⟨hx.loan, ⟨(space_regular hx.loan).smul (.const _), hx.curl⟩, hx.support, hx.zero⟩,
    fun ⟨l, ⟨_, c⟩, s, z⟩ => ⟨l, s, c, z⟩⟩

variable [NearlyInternal.ColKernelTheory]

variable [HarmonicTransfer.FarApart] [HarmonicTransfer.Return.Baseline]

section

variable {u : ℕ → Vec} {x : Vec} {i : ℕ → Vec}
  (a : Approach d.L.sheet u x) (h : d.World)
  (hu : ∀ᶠ n in atTop, MovingDomain.Current d.D d.K d.Y (u n) (i n))

include a h hu

/-- Glow is continuous because we have uniform convergence on curl.
Doesn't assume limit is already a valid current. -/
lemma Approach.glow_limit :
    MovingDomain.Inside d.D d.K (MovingDomain.curlY d.Y x) ∧
    ∀ ε > 0, ∀ᶠ n in atTop, ∀ p,
      ‖MovingDomain.glow d.D d.Y (u n) p - MovingDomain.glow d.D d.Y x p‖ ≤ ε := by
  have c := a.curl h.toClimate
  have inside : MovingDomain.Inside d.D d.K (MovingDomain.curlY d.Y x) :=
    MovingDomain.inside_iff.mpr fun _ hp hn =>
      tendsto_nhds_unique_of_eventuallyEq (c.get hp) tendsto_const_nhds
        (hu.mono fun _ v => v.inside.eq_zero hp hn)
  refine ⟨inside, fun ε he => ?_⟩
  filter_upwards [c.lim ε he, hu] with n hn v
  exact v.glow_gap (fun _ hp => (h.look.safe _ hp).here) c.reg inside he.le
    (fun _ hp => LineExtensionBound.bound
      (f := MovingDomain.curlY d.Y (u n) - MovingDomain.curlY d.Y x) hn hp)

lemma Approach.current (j : Vec) (hj : ∀ p ∈ d.D, Tendsto (fun n => i n p) atTop (𝓝 (j p))) :
    MovingDomain.Current d.D d.K d.Y x j := by
  obtain ⟨inside, e⟩ := a.glow_limit h hu
  refine ⟨h.toClimate.move, a.reg, h.layout.inlage.slice, inside, ?_, ?_⟩
  · exact fun _ hp =>
      tendsto_nhds_unique_of_eventuallyEq ((a.div h.toClimate).get hp) tendsto_const_nhds
        (hu.mono fun _ v => v.div _ hp)
  · have g (p) : Tendsto (fun n => MovingDomain.glow d.D d.Y (u n) p) atTop
      (𝓝 (MovingDomain.glow d.D d.Y x p)) :=
      AnalyticGauge.std_lim.mp fun ε he => (e ε he).mono fun _ hn => hn p
    exact fun _ hp =>
      tendsto_nhds_unique_of_eventuallyEq (a.get hp) ((hj _ hp).add (g _))
        (hu.mono fun _ v => v.velo _ hp)

end

omit [NearlyInternal.ColKernelTheory] [HarmonicTransfer.Return.Baseline] in
lemma Approach.starts {u v x p} (a : Approach d.L.sheet u x)
    (c : d.Climate) (b : Approach (launchSheet d) v p)
    (hl : ∀ n, MovingDomain.Starts d.D d.Y (u n) d.launch (vertical (v n))) :
    MovingDomain.Starts d.D d.Y x d.launch (vertical p) := by
  refine Launch.of_curl (c.move.place _) (a.reg.freeze _)
    ((b.reg.smul (.const _)).mono (subset_univ _)) ?_
  intro q hq
  rw [← MovingDomain.freeze_curlY]
  have mc : Continuous (fun z => jacobianWithin univ (MovingDomain.freeze d.Y d.launch) q *ᵥ z) :=
    continuous_const.matrix_mulVec continuous_id
  refine tendsto_nhds_unique_of_eventuallyEq ((a.curl c).get (p := (d.launch, q)) hq)
    ((mc.tendsto _).comp (b.launch q)) (.of_forall fun n => ?_)
  exact (congrFun (MovingDomain.freeze_curlY d.launch) q).trans ((hl n).curl_eq hq)
end

/-!
## RI Legal

Finalize the Office laws. On top of the product purse impose validity,
using convergence of incidents as well as velocity and its glow.

Both receipt maps are sequentially continuous as required, because
each component is continuous on this class of sequences. E.g., for
the port component, packs converge in the product topology; the
self-fields converge even uniformly in space on each time slice.
-/


variable [Scale] [Params] [HarmonicTransfer.Return.Baseline] {d : ProbeBudget}

/-- The larger purse: no validity constraint yet. -/
def base (d : ProbeBudget) : AnalyticGauge Pose :=
  (AnalyticGauge.table d.D d.Speed).prod <| (AnalyticGauge.table univ d.Height).prod <|
    (coefficient d).prod (Repinning.packPurse d.dial d.tier.repin d.tier.issue d.tier.diagnose)

lemma in_base {x r} (hx : d.Money x r) : (base d).B x r :=
  ⟨hx.speed, hx.height, hx.alpha, hx.fee⟩

variable [Repinning.Purses]

lemma pack (c : d.Climate) :
    (Repinning.packPurse d.dial d.tier.repin d.tier.issue d.tier.diagnose).Firm :=
  Repinning.Purses.totalPack c.timing.dial (Real.exp_pos _).le (Real.exp_pos _).le (Real.exp_pos _).le

lemma components (c : d.Climate) {u x} (hl : (base d).Lim u x) :
    (Sheet.purse d.L.sheet AsymptoticVector3).Lim (fun n => (u n).v) x.v ∧
    (Sheet.purse (launchSheet d) 𝓡).Lim (fun n => (u n).p) x.p ∧
    Tendsto (fun n => (u n).α) atTop (𝓝 x.α) ∧
    Tendsto (fun n => (u n).b) atTop (𝓝 x.b) := by
  obtain ⟨v, t⟩ := AnalyticGauge.lim_prod hl
  obtain ⟨p, t⟩ := AnalyticGauge.lim_prod t
  obtain ⟨a, b⟩ := AnalyticGauge.lim_prod t
  exact ⟨AnalyticGauge.Lim.undiscount (C := d.tier.speed)
    (AnalyticGauge.lim_mono v fun _ _ h => h.loan) (Sheet.laws d.L.sheet _),
    AnalyticGauge.Lim.undiscount (C := pPrice)
      (AnalyticGauge.lim_mono p fun _ _ h => h.loan) (Sheet.laws (launchSheet d) _),
    firmAlpha.tends a, (pack c).tends b⟩

variable [HarmonicTransfer.FarApart]

section Pose

variable [NearlyInternal.ColKernelTheory] [VJet.ColFunctions] [Repinning.Sales] (h : d.World)
include h

lemma seal_valid : AnalyticGauge.Sealed (base d) (fun x _ => d.Valid x) := by
  let c := h.toClimate
  refine .pred (valid_zero c) (fun _ _ => valid_add) (fun _ => valid_smul) ?_
  intro u x r hx hl hu
  obtain ⟨v, p, _, b⟩ := components c hl
  have av : Approach d.L.sheet (fun n => (u n).v) x.v := ⟨hx.1.loan.reg c.sheet, v⟩
  have ap : Approach (launchSheet d) (fun n => (u n).p) x.p := ⟨space_regular hx.2.1.loan, p⟩
  refine ⟨av.current h (.of_forall fun n => (hu n).current) _ ?_,
    av.starts c ap (fun n => (hu n).start), ?_⟩
  · have bi := (Repinning.Sales.incident_continuous.tendsto _).comp b
    exact fun _ _ => tendsto_pi_nhds.mp (tendsto_pi_nhds.mp bi _) _
  · exact fun t ht => tendsto_nhds_unique_of_eventuallyEq (tendsto_pi_nhds.mp b.snd_nhds.fst_nhds t)
      (tendsto_pi_nhds.mp b.fst_nhds t) (.of_forall fun n => (hu n).pin ht)

lemma goodPose : d.pose.Good := by
  have g : (base d).Good :=
    (goodSpeed h.toClimate).prod (goodHeight.prod
      (firmAlpha.toGood.prod (pack h.toClimate).toGood))
  have m := (seal_valid h).enhance (b := d.Money) g fun _ _ =>
    ⟨fun hx => ⟨in_base hx, hx.valid⟩,
      fun ⟨⟨v, p, a, b⟩, w⟩ => ⟨w, v, p, a, b⟩⟩
  exact AnalyticGauge.repack m (fun _ _ => Iff.rfl) fun _ =>
    ⟨fun h => ⟨h.v, fun _ _ => h.p _, h.α, h.b⟩,
      fun ⟨v, p, a, b⟩ => ⟨v, fun _ => p _ trivial, a, b⟩⟩

end Pose

omit [HarmonicTransfer.Return.Baseline] [Repinning.Purses] in
lemma Approach.read_lim {u x} (h : Approach d.L.sheet u x) (c : d.Climate)
    {v : ℕ → 𝓡} {y} (hv : Tendsto v atTop (𝓝 y))
    {w : ℕ → Repinning.Pack} {z} (hw : Tendsto w atTop (𝓝 z)) :
    Tendsto (fun n => d.read (u n) (v n) (w n)) atTop (𝓝 (d.read x y z)) := by
  refine Tendsto.prodMk_nhds (tendsto_pi_nhds.mpr fun p => ?_) (hv.prodMk_nhds hw)
  by_cases hp : p ∈ d.D
  · simp only [indicator_of_mem hp]
    exact (h.curl c).get hp
  · simp only [indicator_of_notMem hp]
    exact tendsto_const_nhds

omit [HarmonicTransfer.Return.Baseline] [Repinning.Purses] in
lemma Approach.stress_lim {u x} (h : Approach d.L.sheet u x) (c : d.Climate) :
    Tendsto (fun n => d.stress (u n)) atTop (𝓝 (d.stress x)) :=
  (h.nsdiv c).read_lim c tendsto_const_nhds tendsto_const_nhds

lemma defect_cont (h : d.World) {u x} (hx : d.Spec x) (hl : d.defect.Lim u x) :
    Tendsto (fun n => d.σ (u n)) atTop (𝓝 (d.σ x)) := by
  let c := h.toClimate
  have f : Approach d.L.sheet (fun n => (u n).f) x.f :=
    ⟨hx.f, fun _ e => (hl _ e).mono fun _ m => m.raw.loan⟩
  have s : Approach d.L.sheet (fun n => (u n).S) x.S :=
    ⟨hx.S, fun _ e => (hl _ e).mono fun _ m => m.rough.loan⟩
  have t : Approach d.L.sheet (fun n => (u n).T) x.T :=
    ⟨hx.T, fun _ e => (hl _ e).mono fun _ m => m.body.loan⟩
  have a : (coefficient d).Lim (fun n => (u n).X) x.X :=
    fun _ e => (hl _ e).mono fun _ m => m.rough.alpha
  have b : (Repinning.packPurse d.dial d.tier.repin 1 1).Lim (fun n => (u n).b) x.b :=
    fun _ e => (hl _ e).mono fun _ m => pack_ball.mpr m.fee
  have ha := firmAlpha.tends a
  have sc := s.add_profile c.sheet ha (prestress h)
  have q : (Repinning.packPurse d.dial d.tier.repin 1 1).Firm :=
    Repinning.Purses.totalPack c.timing.dial (Real.exp_pos _).le zero_le_one zero_le_one
  have hb := q.tends b
  exact ((f.read_lim c ha hb).add (sc.stress_lim c)).add (t.stress_lim c)

variable [NearlyInternal.ColKernelTheory]

omit [Repinning.Purses] in
lemma self_converges (h : d.World) {u : ℕ → Pose} {x : Pose}
    (hv : Approach d.L.sheet (fun n => (u n).v) x.v)
    (ha : Tendsto (fun n => (u n).α) atTop (𝓝 x.α))
    (hu : ∀ᶠ n in atTop, d.Valid (u n)) (t : 𝓡) :
    ∀ ε > 0, ∀ᶠ n in atTop, ∀ y, ‖d.selfField (u n) t y - d.selfField x t y‖ ≤ ε := by
  let c := h.toClimate
  have off : Approach d.L.sheet
      (fun n => (u n).v - (u n).α • d.circleV) (x.v - x.α • d.circleV) := by
    simpa only [neg_smul, sub_eq_add_neg] using hv.add_profile c.sheet ha.neg (spin h).1
  have g := (off.glow_limit (i := fun n => d.incident (u n).b) h
    (hu.mono fun _ m => credit h m)).2
  intro ε he
  let k := max 1 ‖d.fade t‖
  have hk : 0 < k := lt_max_of_lt_left one_pos
  filter_upwards [g _ (div_pos he hk)] with n hn y
  unfold selfField
  rw [← smul_sub, norm_smul]
  exact (mul_le_mul_of_nonneg_right (le_max_right _ _) (norm_nonneg _)).trans
    ((le_div_iff₀' hk).mp (hn _))

variable [VJet.ColFunctions] [Repinning.Sales]

lemma pose_cont (h : d.World) {u x} (hx : d.Valid x) (hl : d.pose.Lim u x) :
    Tendsto (fun n => d.ρ (u n)) atTop (𝓝 (d.ρ x)) := by
  let c := h.toClimate
  obtain ⟨v, _, a, b⟩ := components c (AnalyticGauge.lim_mono hl fun _ _ => in_base)
  have hv : Approach d.L.sheet (fun n => (u n).v) x.v := ⟨hx.current.reg, v⟩
  have hu : ∀ᶠ n in atTop, d.Valid (u n) := by
    filter_upwards [hl _ one_pos] with n hn
    exact sub_add_cancel (u n) x ▸ valid_add hn.valid hx
  have emit : Tendsto (fun n => Repinning.emit (d.selfField (u n))) atTop
      (𝓝 (Repinning.emit (d.selfField x))) :=
    Repinning.Sales.emit_limit (hu.mono fun _ m => visible h m) (visible h hx) fun t _ _ he =>
      (self_converges h hv a hu t _ he).mono fun _ h y _ => h y
  exact (hv.recoil' c).read_lim c a (b.fst_nhds.prodMk_nhds
    (((Repinning.Sales.request_continuous.tendsto _).comp b).sub emit))

/-- Elementary transactions on an RI desk meeting the world hypotheses. -/
lemma open_office [HarmFrame] (h : d.World) : d.Office :=
  let c := h.toClimate
  let s := stress_linear c
  let r := force c
  let a := response h
  let b := debt h
  { pose := goodPose h
    defect := defect c
    spec := spec h
    zero := a.origin
    add := valid_add
    sub := valid_sub
    smul := fun _ _ hx => a.scale hx _
    ρ_zero := a.zero
    ρ_add := a.add
    ρ_sub := a.sub
    ρ_smul := a.smul
    σ_zero := b.zero
    σ_add := b.add
    σ_sub := b.sub
    σ_smul := b.smul
    ρ_lim := pose_cont h
    σ_lim := defect_cont h
    circle := circle h
    visible := visible h
    raw_zero := r.zero
    raw_add := r.add
    raw_sub := r.sub
    raw_smul := r.smul
    raw_congr := force_eq c
    stress_lim hx hl := Approach.stress_lim ⟨hx, hl⟩ c
    stress_zero := s.zero
    stress_add := s.add
    stress_sub := s.sub
    stress_smul := s.smul
    stress_congr := stress_eq c
    stress_dev := stress_deviator c
    speed := (goodSpeed c).toLaws
    height := (goodHeight (d := d)).toLaws
    alpha := (firmAlpha (d := d)).toLaws
    raw := (goodRaw c).toLaws
    rough := roughLaws
    body := (goodBody (d := d)).toLaws }

end ProbeBudget.Bureau

end PressureFeedback.StressInverse

end

end OAI.MathematicalPhysics.NavierStokes
