module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Global.Q.Common
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcCv
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcHigher
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcDom
public import Mathlib.Analysis.Calculus.ContDiff.RCLike
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcColumns
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcCvJetAlgebra
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcCvLip
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcSumInduction
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcFastAdditive

/-!
# Jets of two nearby fields

A small ordinary-gauge calculus for perturbative estimates in Q.
Compare an actual field (`f`, at `x`) and a reference (`g`, at `y`).
Both points, and both fields, may vary. Corresponding derivatives
have a common limit and differ by O(ε). This supports composition even
when the evaluation points move.

In particular:

* `Twin.smooth`: post-compose with a fixed smooth map. No axes on the
  intermediate space needed (convenient for larger tuples).
* `Twin.comp`: the outer pair can itself be a Twin (for an intermediate
  space with finitely many axes).
* `Twin.lift`: inverse jets by the same calculus.
* `Twin.segment`: transfer between nearby points for a field with bounds
  to one more order.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Global.Q

open scoped Accelerate FastAdditive

@[expose] public section
noncomputable section

set_option autoImplicit false

open Set Filter Topology

/-- Two values with common limit and difference O(ε). -/
structure Close {E : Type} [NormedAddCommGroup E] (ε : ℋ ℝ) (x y : ℋ E) : Prop where
  cv : ∃ z, Cv x z ∧ Cv y z
  error : ordinary.Dom (x - y) ε

/-- Two jets that are `Close` coefficient by coefficient. -/
structure Twin {E F ι : Type}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [Axes E ι]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    (k : ℕ) (ε : ℋ ℝ) (f g : ℋ (E → F)) (x y : ℋ E) : Prop where
  reg : Ev (CAt k f x)
  reg' : Ev (CAt k g y)
  jet (w : List ι) (_ : w.length ≤ k) : Close ε (pds w f x) (pds w g y)

variable {E F G ι κ : Type} {k m : ℕ} {ε δ : ℋ ℝ}
  [NormedAddCommGroup E] [NormedAddCommGroup F]
  [NormedAddCommGroup G] {x y : ℋ E}

/-! ## Values -/

namespace Close

theorem symm (h : Close ε x y) : Close ε y x :=
  ⟨h.cv.imp fun _ h => h.symm, h.error.neg.congr (Ev.all (neg_sub ..))⟩

theorem left (h : Close ε x y) {z : E} (hy : Cv y z) : Cv x z := by
  obtain ⟨z', hx, hy'⟩ := h.cv
  exact tendsto_nhds_unique hy' hy ▸ hx

theorem mono (h : Close ε x y) (hle : ordinary.Dom ε δ) : Close δ x y :=
  ⟨h.cv, h.error.trans hle⟩

theorem trans {z : ℋ E} (h : Close ε x y) (h' : Close ε y z) : Close ε x z := by
  obtain ⟨p, hx, hy⟩ := h.cv
  exact ⟨⟨p, hx, h'.symm.left hy⟩, (h.error.add h'.error).congr (Ev.all (sub_add_sub_cancel ..))⟩

theorem refl {z : E} (hx : Cv x z) : Close ε x x :=
  ⟨⟨_, hx, hx⟩, Gauge.Dom.zero.congr (Ev.all (sub_self _).symm)⟩

theorem const (z : E) : Close ε z z :=
  refl (z := z) tendsto_const_nhds

theorem congr {x' y' : ℋ E} (h : Close ε x y) (hx : Ev (x = x')) (hy : Ev (y = y')) :
    Close ε x' y' := by
  refine ⟨h.cv.imp (fun _ h => ⟨h.1.congr' hx, h.2.congr' hy⟩), h.error.congr ?_⟩
  evt [hx, hy]
  rw [hx, hy]

theorem prod {a b : ℋ F} (h : Close ε x y) (h' : Close ε a b) :
    Close ε (x, a) (y, b) := by
  obtain ⟨p, hx, hy⟩ := h.cv
  obtain ⟨q, ha, hb⟩ := h'.cv
  exact ⟨⟨(p, q), hx.prodMk_nhds ha, hy.prodMk_nhds hb⟩,
    Gauge.Dom.of_norm (h.error.norm.max h'.error.norm)⟩

theorem of_error {p : E} (hy : Cv y p) (he : Cv ε 0)
    (hxy : ordinary.Dom (x - y) ε) : Close ε x y :=
  ⟨⟨p, by simpa using (hxy.cv_zero he).add hy, hy⟩, hxy⟩

theorem dom (h : Close ε x y) : ordinary.Dom x 1 :=
  let ⟨_, hx, _⟩ := h.cv; hx.dom

variable [NormedSpace ℝ E] [NormedSpace ℝ F]

theorem smooth {L : E → F} (h : Close ε x y) {p : E}
    (hy : Cv y p) (hL : CAt 1 L p) : Close ε (L x) (L y) := by
  have hx := h.left hy
  exact ⟨⟨L p, hL.continuousAt.tendsto.comp hx, hL.continuousAt.tendsto.comp hy⟩,
    h.error.post_cv hL hx hy⟩

theorem smooth_all {L : E → F} (h : Close ε x y)
    (hL : ContDiff ℝ 1 L) : Close ε (L x) (L y) := by
  obtain ⟨_, _, hy⟩ := h.cv
  exact h.smooth hy hL.contDiffAt

end Close

variable [NormedSpace ℝ E] [NormedSpace ℝ F] [NormedSpace ℝ G]
  [Axes E ι] {f g : ℋ (E → F)}

namespace Twin

/-! ## Jet calculus -/

theorem val (h : Twin k ε f g x y) : Close ε (f x) (g y) :=
  h.jet [] (Nat.zero_le _)

theorem symm (h : Twin k ε f g x y) : Twin k ε g f y x :=
  ⟨h.reg', h.reg, fun w hw => (h.jet w hw).symm⟩

theorem mono (h : Twin k ε f g x y) (hle : ordinary.Dom ε δ) :
    Twin k δ f g x y :=
  ⟨h.reg, h.reg', fun w hw => (h.jet w hw).mono hle⟩

theorem lower (h : Twin k ε f g x y) (hm : m ≤ k) :
    Twin m ε f g x y :=
  ⟨h.reg.mono (fun h => h.lower (by exact_mod_cast hm)),
    h.reg'.mono (fun h => h.lower (by exact_mod_cast hm)),
    fun w hw => h.jet w (hw.trans hm)⟩

theorem trans {z : ℋ E} {a : ℋ (E → F)} (h : Twin k ε f g x y)
    (h' : Twin k ε g a y z) : Twin k ε f a x z :=
  ⟨h.reg, h'.reg', fun w hw => (h.jet w hw).trans (h'.jet w hw)⟩

theorem congr {a b : ℋ (E → F)} (h : Twin k ε f g x y)
    (ha : Ev (a =ᶠ[𝓝 x] f)) (hb : Ev (b =ᶠ[𝓝 y] g)) :
    Twin k ε a b x y := by
  refine ⟨?_, ?_, fun w hw => (h.jet w hw).congr (ha.mono fun ha => pds_congr w ha.symm)
      (hb.mono fun hb => pds_congr w hb.symm)⟩
  · evt [h.reg, ha] with h ha
    exact h.congr ha
  · evt [h.reg', hb] with h hb
    exact h.congr hb

theorem down (h : Twin (k + 1) ε f g x y) :
    Twin k ε f g x y := h.lower (Nat.le_succ _)

theorem congr_left {a : ℋ (E → F)} (h : Twin k ε f g x y)
    (ha : Ev (a =ᶠ[𝓝 x] f)) : Twin k ε a g x y :=
  h.congr ha (Ev.all (.refl ..))

theorem congr_right {a : ℋ (E → F)} (h : Twin k ε f g x y)
    (ha : Ev (a =ᶠ[𝓝 y] g)) : Twin k ε f a x y :=
  h.congr (Ev.all (.refl ..)) ha

theorem congr_pt {a b : ℋ E} (h : Twin k ε f g x y)
    (ha : Ev (x = a)) (hb : Ev (y = b)) :
    Twin k ε f g a b := by
  refine ⟨?_, ?_, fun w hw => (h.jet w hw).congr
      (ha.mono fun ha => congrArg _ ha) (hb.mono fun hb => congrArg _ hb)⟩
  · evt [h.reg, ha] with h ha
    exact ha ▸ h
  · evt [h.reg', hb] with h hb
    exact hb ▸ h

theorem reg_le (h : Twin k ε f g x y) (hm : m ≤ k) :
    Ev (CAt m f x) := (h.lower hm).reg

theorem slope (h : Twin (k + 1) ε f g x y) (i : ι) :
    Twin k ε (pd i f) (pd i g) x y := by
  refine ⟨h.reg.mono (fun h => h.pd i (by simp)),
    h.reg'.mono (fun h => h.pd i (by simp)), fun w hw => ?_⟩
  have := h.jet (w ++ [i]) (by simpa)
  simp only [pds_append, pds_cons, pds_nil] at this
  exact this

theorem intro (hf : Ev (CAt k f x)) (hg : Ev (CAt k g y))
    (hv : Close ε (f x) (g y)) (hd : 1 ≤ k →
      ∀ i : ι, Twin (k - 1) ε (pd i f) (pd i g) x y) :
    Twin k ε f g x y := by
  refine ⟨hf, hg, fun w hw => ?_⟩
  induction w using List.reverseRecOn with
  | nil => exact hv
  | append_singleton w i =>
    simp only [List.length_append, List.length_singleton] at hw
    simp only [pds_append, pds_cons, pds_nil]
    exact (hd (by omega) i).jet w (by omega)

theorem diff_ev (h : Twin k ε f g x y) (hk : 1 ≤ k) :
    Ev (∀ᶠ z in 𝓝 x, DifferentiableAt ℝ f z) :=
  h.reg.mono fun h => h.ev_nat.mono fun _ hz => hz.diff (by exact_mod_cast hk)

theorem prod {a b : ℋ (E → G)} (h : Twin k ε f g x y)
    (h' : Twin k ε a b x y) :
    Twin k ε (fun z => (f z, a z)) (fun z => (g z, b z)) x y := by
  refine ⟨?_, ?_, fun w hw => ((h.jet w hw).prod (h'.jet w hw)).congr ?_ ?_⟩
  · evt [h.reg, h'.reg] with p q
    exact p.prodMk q
  · evt [h.reg', h'.reg'] with p q
    exact p.prodMk q
  · evt [h.reg_le hw, h'.reg_le hw] with p q
    exact (pds_prod w p q).symm
  · evt [h.symm.reg_le hw, h'.symm.reg_le hw] with p q
    exact (pds_prod w p q).symm

theorem lin (h : Twin k ε f g x y) (A : F →L[ℝ] G) :
    Twin k ε (fun z => A (f z)) (fun z => A (g z)) x y := by
  refine ⟨h.reg.mono (fun p => p.clm A), h.reg'.mono (fun p => p.clm A), fun w hw =>
    ((h.jet w hw).smooth_all A.contDiff).congr
      ((h.reg_le hw).mono fun p => (pds_clm A w p).symm)
      ((h.symm.reg_le hw).mono fun p => (pds_clm A w p).symm)⟩

theorem add {a b : ℋ (E → F)} (h : Twin k ε f g x y) (h' : Twin k ε a b x y) :
    Twin k ε (fun z => f z + a z) (fun z => g z + b z) x y :=
  (h.prod h').lin (ContinuousLinearMap.fst ℝ F F + ContinuousLinearMap.snd ℝ F F)

theorem eval {a b : ℋ (E → (F →L[ℝ] G))}
    (ha : Twin k ε a b x y) (hf : Twin k ε f g x y) :
    Twin k ε (fun z => a z (f z)) (fun z => b z (g z)) x y := by
  induction k using Nat.strong_induction_on generalizing a b f g with
  | h k ih =>
    apply intro
    · evt [ha.reg, hf.reg] with p q
      exact p.clm_apply q
    · evt [ha.reg', hf.reg'] with p q
      exact p.clm_apply q
    · exact (ha.val.prod hf.val).smooth_all (L := fun p => p.1 p.2) (by fun_prop)
    intro hk i
    obtain _ | k := k
    · cases hk
    replace ih := @ih k (Nat.lt_succ_self _)
    refine ((ih (ha.slope i) hf.down).add
      (ih ha.down (hf.slope i))).congr ?_ ?_
    · evt [ha.diff_ev hk, hf.diff_ev hk] with p q
      filter_upwards [p, q] with z p q using pd_eval i p q
    · evt [ha.symm.diff_ev hk, hf.symm.diff_ev hk] with p q
      filter_upwards [p, q] with z p q using pd_eval i p q

private theorem post_reg (L : F → G) (h : Twin k ε f g x y) {p : F}
    (hf : Cv (f x) p) (hl : CAt k L p) :
    Ev (CAt k (fun z => L (f z)) x) := by
  evt [h.reg, hf.ev hl.ev_nat] with a b
  exact b.chain a

private theorem post_pd (L : F → G) (h : Twin k ε f g x y) {p : F}
    (hf : Cv (f x) p) (hl : CAt k L p) (hk : 1 ≤ k) (i : ι) :
    Ev (pd i (fun z => L (f z)) =ᶠ[𝓝 x]
      fun z => (fderiv ℝ L (f z)) (pd i f z)) := by
  evt [h.reg, hf.ev hl.ev_nat] with a b
  filter_upwards [a.ev_nat, a.continuousAt.eventually b.ev_nat] with z u v
  have l : 1 ≤ (k : ℕ∞) := by exact_mod_cast hk
  exact pd_chain i (v.diff l) (u.diff l)

/-- Post-compose by a fixed smooth map about the common limit of values. -/
theorem smooth (L : F → G) (h : Twin k ε f g x y) {p : F}
    (hg : Cv (g y) p) (hl : CAt (k + 1 : ℕ) L p) :
    Twin k ε (fun z => L (f z)) (fun z => L (g z)) x y := by
  induction k using Nat.strong_induction_on generalizing G with
  | h k ih =>
    have hf := h.val.left hg
    have h0 : CAt k L p := hl.lower (by exact_mod_cast Nat.le_succ k)
    refine intro (h.post_reg L hf h0) (h.symm.post_reg L hg h0)
      (h.val.smooth hg (hl.lower (by exact_mod_cast Nat.succ_pos k))) ?_
    intro hk i
    obtain _ | k := k
    · cases hk
    have t := ih k (Nat.lt_succ_self k) (fderiv ℝ L) h.down
      (hl.fderiv_c (by simp))
    exact (t.eval (h.slope i)).congr (h.post_pd L hf h0 hk i)
      (h.symm.post_pd L hg h0 hk i)

theorem smooth_all (h : Twin k ε f g x y) (L : F → G)
    (hl : ∀ p, CAt (k + 1 : ℕ) L p) :
    Twin k ε (fun z => L (f z)) (fun z => L (g z)) x y := by
  obtain ⟨p, _, hg⟩ := h.val.cv
  exact h.smooth L hg (hl p)

theorem const {a b : ℋ F} (h : Close ε a b) :
    Twin k ε (fun _ => a) (fun _ => b) x y := by
  refine ⟨Ev.all contDiffAt_const, Ev.all contDiffAt_const, fun w _ => ?_⟩
  by_cases hw : w = []
  · subst w
    exact h
  simp only [pds_const_of_ne_nil _ hw]
  exact Close.const _

theorem fixed_const (a : F) : Twin k ε (fun _ => a) (fun _ => a) x y :=
  const (Close.const a)

/-- Post-compose by a fixed globally smooth map. -/
theorem post (L : F → G) (h : Twin k ε f g x y)
    (hL : ContDiff ℝ (⊤ : ℕ∞) L) :
    Twin k ε (fun z => L (f z)) (fun z => L (g z)) x y :=
  h.smooth_all _ fun _ => CAt.lower hL.contDiffAt le_top

theorem fst {a b : ℋ (E → F × G)} (h : Twin k ε a b x y) :
    Twin k ε (fun z => (a z).1) (fun z => (b z).1) x y :=
  h.lin (ContinuousLinearMap.fst ℝ F G)

theorem snd {a b : ℋ (E → F × G)} (h : Twin k ε a b x y) :
    Twin k ε (fun z => (a z).2) (fun z => (b z).2) x y :=
  h.lin (ContinuousLinearMap.snd ℝ F G)

theorem apply {ν : Type} [Fintype ν] {a b : ℋ (E → ν → F)}
    (h : Twin k ε a b x y) (i : ν) :
    Twin k ε (fun z => a z i) (fun z => b z i) x y :=
  h.lin (ContinuousLinearMap.proj i)

theorem neg (h : Twin k ε f g x y) :
    Twin k ε (fun z => - f z) (fun z => - g z) x y :=
  h.post (-·) (by fun_prop)

theorem sub {a b : ℋ (E → F)} (h : Twin k ε f g x y) (ha : Twin k ε a b x y) :
    Twin k ε (fun z => f z - a z) (fun z => g z - b z) x y :=
  (h.prod ha).post (fun p => p.1 - p.2) (by fun_prop)

theorem smul {a b : ℋ (E → ℝ)} (ha : Twin k ε a b x y) (h : Twin k ε f g x y) :
    Twin k ε (fun z => a z • f z) (fun z => b z • g z) x y :=
  (ha.prod h).post (fun p => p.1 • p.2) (by fun_prop)

theorem mul {a b c d : ℋ (E → ℝ)} (ha : Twin k ε a b x y) (hc : Twin k ε c d x y) :
    Twin k ε (fun z => a z * c z) (fun z => b z * d z) x y :=
  ha.smul hc

theorem inv {a b : ℋ (E → ℝ)} (h : Twin k ε a b x y)
    {r : ℝ} (cv : Cv (b y) r) (hn : r ≠ 0) :
    Twin k ε (fun z => (a z)⁻¹) (fun z => (b z)⁻¹) x y :=
  h.smooth _ cv (contDiffAt_id.inv hn)

theorem id (h : Close ε x y) : Twin k ε (fun z => z) (fun z => z) x y := by
  refine intro (Ev.all contDiffAt_id) (Ev.all contDiffAt_id) h (fun _ i => ?_)
  refine (fixed_const (axis E i)).congr
    (Ev.all (Eventually.of_forall fun _ => pd_id i))
    (Ev.all (Eventually.of_forall fun _ => pd_id i))

theorem sum {a b : ℋ (κ → E → F)} (s : Finset κ)
    (h : ∀ i ∈ s, Twin k ε (a i) (b i) x y) :
    Twin k ε (fun z => ∑ i ∈ s, a i z) (fun z => ∑ i ∈ s, b i z) x y := by
  rw [← sum_fn₂, ← sum_fn₂]
  exact sum_induction₂ (fun a b => Twin k ε a b x y) (fun ha hb => ha.add hb) (fixed_const 0) h

theorem pi [Fintype κ] {a b : ℋ (κ → E → F)}
    (h : ∀ i, Twin k ε (a i) (b i) x y) :
    Twin k ε (fun z i => a i z) (fun z i => b i z) x y := by
  classical
  refine (sum Finset.univ (fun i _ => (h i).lin (ContinuousLinearMap.single ℝ (fun _ => F) i))).congr
    (Ev.all (Eventually.of_forall fun _ => ?_))
    (Ev.all (Eventually.of_forall fun _ => ?_))
  all_goals
    funext j
    simp [Finset.sum_apply, Pi.single_apply]

theorem deriv [Fintype ι] (h : Twin (k + 1) ε f g x y) :
    Twin k ε (fderiv ℝ f) (fderiv ℝ g) x y := by
  exact (sum Finset.univ (fun i _ => (h.slope i).lin (columnL E F i))).congr
    (Ev.all (Eventually.of_forall fun z => (sum_columnL_pd f z).symm))
    (Ev.all (Eventually.of_forall fun z => (sum_columnL_pd g z).symm))

theorem comp [Axes F κ] [Fintype κ] {a b : ℋ (F → G)}
    (ha : Twin k ε a b (f x) (g y)) (hf : Twin k ε f g x y) :
    Twin k ε (fun z => a (f z)) (fun z => b (g z)) x y := by
  induction k using Nat.strong_induction_on generalizing G with
  | h k ih =>
    refine intro ?_ ?_ ha.val ?_
    · evt [ha.reg, hf.reg] with p q
      exact p.chain q
    · evt [ha.reg', hf.reg'] with p q
      exact p.chain q
    intro hk i
    obtain _ | k := k
    · cases hk
    have t := ih k (Nat.lt_succ_self _) ha.deriv hf.down
    refine (t.eval (hf.slope i)).congr ?_ ?_
    · evt [hf.reg, hf.diff_ev hk, ha.diff_ev hk] with p q r
      filter_upwards [p.continuousAt.eventually r, q] with z u v using pd_chain i u v
    · evt [hf.reg', hf.symm.diff_ev hk, ha.symm.diff_ev hk] with p q r
      filter_upwards [p.continuousAt.eventually r, q] with z u v using pd_chain i u v

section lift
variable [CompleteSpace F] {a a' : ℋ (F → G)} {b b' : ℋ (E → G)}
  {p : F →L[ℝ] G}

private theorem lift_step (hf : Ev (CAt 1 f x)) (ha : Ev (CAt 1 a (f x)))
    (he : Ev ((fun z => a (f z)) =ᶠ[𝓝 x] b)) (hp : Cv (fderiv ℝ a (f x)) p)
    (hi : p.IsInvertible) (i : ι) :
    Ev (pd i f =ᶠ[𝓝 x] (fun z => (fderiv ℝ a (f z)).inverse (pd i b z))) := by
  have ho : IsOpen {p : F →L[ℝ] G | p.IsInvertible} := ContinuousLinearEquiv.isOpen
  have hin : Ev (fderiv ℝ a (f x)).IsInvertible :=
    hp (ho.mem_nhds hi)
  evt [hf, ha, he, hin]
  have hai : ContinuousAt (fderiv ℝ a) (f x) :=
    (ha.fderiv_c (l := 0) (by simp)).continuousAt
  have haa : ∀ᶠ y in 𝓝 (f x), (fderiv ℝ a y).IsInvertible :=
    hai (ho.mem_nhds hin)
  filter_upwards [hf.continuousAt.eventually haa,
      hf.continuousAt.eventually (ha.ev (by simp)), hf.ev (by simp), pd_congr_ev i he]
    with z hz ha hf he
  exact (hz.inverse_apply_eq.mpr (he.symm.trans (pd_chain i ha.diff1 hf.diff1))).symm

/-- Solve for the inner pair of fields from control on a composition.
In particular works for local inverse jets (take `b` and `b'` identity). -/
theorem lift [Axes F κ] [Fintype κ] (ha : Twin k ε a a' (f x) (g y))
    (hb : Twin k ε b b' x y)
    (hf : Ev (CAt k f x)) (hg : Ev (CAt k g y))
    (he : Ev ((fun z => a (f z)) =ᶠ[𝓝 x] b))
    (he' : Ev ((fun z => a' (g z)) =ᶠ[𝓝 y] b'))
    (hv : Close ε (f x) (g y))
    (hp : Cv (fderiv ℝ a' (g y)) p) (hi : p.IsInvertible) :
    Twin k ε f g x y := by
  induction k with
  | zero => exact intro hf hg hv (by simp)
  | succ k ih =>
    have hk₀ := Nat.le_succ k
    have hk₀' : (k : ℕ∞) ≤ (k + 1 : ℕ) := by exact_mod_cast hk₀
    have prev := ih ha.down hb.down
      (hf.mono fun h => h.lower hk₀') (hg.mono fun h => h.lower hk₀')
    refine intro hf hg hv (fun hk i => ?_)
    have d := ha.deriv.comp prev
    have hinv := d.smooth _ hp hi.contDiffAt_map_inverse
    have hk' : (1 : ℕ∞) ≤ (k + 1 : ℕ) := by exact_mod_cast hk
    exact (hinv.eval (hb.slope i)).congr
      (lift_step (hf.mono fun h => h.lower hk') (ha.reg_le hk) he (d.val.left hp) hi i)
      (lift_step (hg.mono fun h => h.lower hk') (ha.symm.reg_le hk) he' hp hi i)

end lift

end Twin

/-! ## Conversion to and from ordinary bounds -/

namespace OB

theorem intro {s : ℋ ℝ} (hf : Ev (CAt k f x))
    (hb : ∀ w : List ι, w.length ≤ k → ordinary.Dom (pds w f x) s) :
    OB k f x s := by
  refine ⟨fun n hn => hf.mono (fun h => h.lower hn), fun w hw _ => ?_⟩
  simpa using hb w (by exact_mod_cast hw)

theorem jet {k : ℕ∞} {s : ℋ ℝ} (h : OB k f x s) (w : List ι)
    (hw : w.length ≤ k) : ordinary.Dom (pds w f x) s := by
  simpa using h.bound w hw

theorem refl [ProperSpace F] (h : OB k f x 1) :
    Twin k ε f f x x := by
  refine ⟨h.uc _ le_rfl, h.uc _ le_rfl, fun w hw => ?_⟩
  obtain ⟨z, hz⟩ := (h.jet w (by exact_mod_cast hw)).exists_cv
  exact Close.refl hz

end OB

namespace Twin

theorem ob (h : Twin k ε f g x y) : OB k f x 1 :=
  OB.intro h.reg fun w hw => (h.jet w hw).dom

theorem error (h : Twin k ε f g x x) : OB k (fun z => f z - g z) x ε := by
  refine OB.intro ?_ (fun w hw => (h.jet w hw).error.congr ?_)
  · evt [h.reg, h.reg'] with p q
    exact p.sub q
  · evt [h.reg_le hw, h.symm.reg_le hw] with p q
    exact (pds_sub w p q).symm

theorem of_error [ProperSpace F] (he : Cv ε 0)
    (hg : OB k g x 1) (hd : OB k (fun z => f z - g z) x ε) :
    Twin k ε f g x x := by
  have hf : Ev (CAt k f x) := by
    evt [hd.uc _ le_rfl, hg.uc _ le_rfl] with p q
    simpa only [sub_add_cancel] using p.add q
  refine ⟨hf, hg.uc _ le_rfl, fun w hw => ?_⟩
  have hk : (w.length : ℕ∞) ≤ k := by exact_mod_cast hw
  have herror : ordinary.Dom (pds w f x - pds w g x) ε := by
    refine (hd.jet w hk).congr ?_
    evt [hf, hg.uc _ hk] with p q
    exact pds_sub w (p.lower hk) q
  obtain ⟨z, hz⟩ := (hg.jet w hk).exists_cv
  exact Close.of_error hz he herror

end Twin

theorem Twin.segment [Fintype ι] [ProperSpace F]
    (hxy : Close ε x y)
    (hf : ∀ z : ℋ E, Ev (z ∈ segment ℝ x y) → OB (k + 1 : ℕ) f z 1) :
    Twin k ε f f x y := by
  have hx := hf x (Ev.all (left_mem_segment ..))
  have hy := hf y (Ev.all (right_mem_segment ..))
  refine ⟨hx.uc k (by simp), hy.uc k (by simp), fun w hw => ?_⟩
  have h : ordinary.Dom (pds w f x - pds w f y) (1 * ‖x - y‖) := by
    refine Gauge.dom_segment fun z hz => ?_
    have h1 := hf z (hz.mono fun _ => by rwa [segment_symm])
    refine ⟨(h1.uc _ le_rfl).mono (fun h => (h.pds (l := 1) w ?_).diff1),
      fun i => h1.jet (i :: w) (by simpa)⟩
    simpa [add_comm (1 : ℕ∞)]
  simp only [one_mul] at h
  obtain ⟨_, cx, cy⟩ := hxy.cv
  have c : Cv (‖x - y‖) 0 := by simpa using (cx.sub cy).norm
  obtain ⟨z, cz⟩ := (hy.jet w (by exact_mod_cast hw.trans (Nat.le_succ _))).exists_cv
  exact (Close.of_error cz c h).mono hxy.error.norm

/-- Fixed smooth fields. -/
theorem Twin.fixed (L : E → F) (hxy : Close ε x y) {p : E}
    (hy : Cv y p) (hl : CAt (k + 1 : ℕ) L p) :
    Twin k ε L L x y :=
  (Twin.id hxy).smooth L hy hl

end
end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Global.Q
