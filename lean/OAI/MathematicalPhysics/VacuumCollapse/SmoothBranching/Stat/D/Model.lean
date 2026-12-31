module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stat.D.Blend
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Render.Gravity.GravityUltra
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Render.GravityBounds
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.UltraChord
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManCoordsMatrix
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stat.DRowFacts

/-!
# Vacuum model: algebra and crude estimates

* The model operator respects subtraction and simultaneous dilation
  (in particular scrolls) on regular inputs.
* We allow original finite frequencies to pay any polynomial cost,
  and two endpoints to be *very* close. At this scale, in addition
  to controlling variations in the state, we can use jets to bound
  the change when background and starting information are changed.
  Thus no separate continuous-dependence chain is needed for all the
  terms of a precise estimate.
* `Vague.Duo` here packages the polynomial costs in the finite-order
  cylinder jet norm; its postcomposition rule abstracts the
  ubiquitous coefficient calculus on polynomial jets of perturbed
  metrics. The coefficient estimates themselves use `UltraAPI` or
  standard halos and explicit formulas.
* `vac_cost` and `model_cost` are the resulting crude estimates for
  vacuum differences and model values. They give exactly the estimates
  in `Page.CrudeAPI` needed for continuity of fixed points at any
  (standard) target order sufficiently below the working regularity.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stat.D

set_option autoImplicit false

@[expose] public section
noncomputable section
open scoped VacuumCollapse.Extensions.Matrix
section

open Ultra Render
open scoped Matrix.Norms.Elementwise FastInstances FastInstances.Elementwise
sb_fix_matrix

open Cyl Render.Gravity
open scoped Render.ModuleShortcut

/-! ## Converting gauges to crude C-level estimates -/

section

variable [Freq]
local notation "N" => Freq.N

namespace Vague

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {a b : ℝ} {f : Hy (V 4 → E)} {r : Hy ℝ}

/-- Two-level budgets are polynomially equivalent to the higher
level by itself. -/
theorem two (hab : a ≤ b) :
    (f ≲g[poly, twoG N a b] r) ↔ (f ≲g[poly, hLoc b] r) := by
  rw [gbound_twoG Freq.huge.pos]
  have h := Freq.tame.rpow_posBase Freq.huge.pos (b-a)
  exact ⟨fun hf => hf.2.trans (by fgrow [h]), fun hf =>
    ⟨hf.map (.of_forall fun _ hx => LocBall.wmono hx (Micro.sob_mono hab)), hf.trans (by fgrow [h])⟩⟩

variable [SpaceHAPI] {i j : ℕ} {β : ℝ} {d : Hy Core} {C : Hy Calendar}
    {y : Hy Y}

theorem w (hi : j + 4 ≤ i) (hy : y ≲g[poly, yG N C β d i] r) :
    y.w ≲g[poly, cdGauge j] r := by
  have hw := ((gbound_wG Freq.huge.pos).mp (gbound_yG.mp hy).2.1).2.1
  refine (drop_hLoc_cd (by exact_mod_cast hi)).gbound
    (((two (Nat.cast_nonneg _)).mp hw).trans ?_)
  fgrow [Freq.tame.rpow_posBase Freq.huge.pos (-1 - sExp - β)]

theorem u (hi : j + 4 ≤ i) (hy : y ≲g[poly, yG N C β d i] r) :
    y.u ≲g[poly, cdGauge j] r := by
  simp only [Y.u_apply]
  refine cd_evValid.add ?_ (w hi hy)
  have hv := ((gbound_vG Freq.huge.pos).mp (gbound_yG.mp hy).1).2.2
  refine (drop_hLoc_cd ?_).gbound
    (((two (add_le_add_left (sExp_le (by omega : 1 ≤ 4+i)) _)).mp hv).trans ?_)
  · push_cast
    have hi' : (j:ℝ)+4 ≤ i := by exact_mod_cast hi
    linarith only [hi']
  · fgrow [Freq.tame.rpow_posBase Freq.huge.pos (5*β)]

theorem c (hi : j + 4 ≤ i) (hy : y ≲g[poly, yG N C β d i] r) :
    y.c ≲g[poly, cdGauge j] r :=
  (drop_hLoc_cd (by exact_mod_cast hi)).gbound
    ((two (sExp_le (by omega))).mp (gbound_yG.mp hy).2.2.2.1)

omit [SpaceHAPI] in
theorem launch (h : Calendar.Good C) (j : ℕ) (hy : y ≲g[poly, yG N C β d i] r) :
    y.H ≲g[poly, Gas.phaseGauge 1 j] r :=
  (gbound_yG.mp hy).2.2.2.2.2.map ((h.budget j).mono fun hi _ hx => Gas.PhaseBall.of_le hx hi)

theorem ctrl (h : Calendar.Good C) (hi : j + 4 ≤ i) (hy : y ≲g[poly, yG N C β d i] r) :
    y.ctrl ≲g[poly, ctrlC C.c j] r := by
  unfold ctrlC seedC
  have hl : EvValid (launchC C.c j) := .of_forall launchC_valid
  rw [(prod_evValid cd_evValid hl).prod_iff
        (prod_evValid (capG_evValid cd_evValid) cd_evValid),
      cd_evValid.prod_iff hl, (capG_evValid cd_evValid).prod_iff cd_evValid, gbound_capG]
  exact ⟨⟨u hi hy, (launch h _ hy).map (.of_forall fun _ h => ⟨fun e => (by cases e), h⟩)⟩,
    ⟨(gbound_yG.mp hy).2.2.1, c hi hy⟩, command h _ hy⟩

end Vague
end

section Algebra
variable {c : Mode} {d : Core} {x h : Tensor}

theorem deltaOp_sub {w v : Tensor} (hw : IsCd 2 w) (hv : IsCd 2 v) :
    deltaOp d h x (w-v) = deltaOp d h x w - deltaOp d h x v := by
  rw [deltaOp, deltaOp, deltaOp, (gravPrin_linear _).sub hw hv,
    (gravPrin_linear _).sub hw hv,
    rj1_linear.sub (hw.of_le (by decide)) (hv.of_le (by decide))]
  simp only [Pi.sub_apply, Prod.snd_sub, Matrix.mulVec_sub, Finset.sum_sub_distrib]
  rw [show ∀ f g : Tensor, puncture (fun z => f z - g z) = puncture f - puncture g from ?_]
  · abel
  intro f g
  funext z
  by_cases hz : z = 0 <;> simp [puncture, hz]

def RegularY (c : Mode) (y : Y) : Prop :=
  (ctrlC c 8).mem y.ctrl ∧ IsCd 2 y.w

theorem model_sub (hd : Render.Tune c d) {y z : Y} (hy : RegularY c y) (hz : RegularY c z) :
    model d x h (y-z) = model d x h y - model d x h z := by
  simp only [model, modelWith, map_sub]
  rw [hd.linOp_linear.sub hy.1 hz.1, deltaOp_sub hy.2 hz.2, add_sub_add_comm,
      add_right_inj, Prod.mk_sub_mk, sub_self]

theorem deltaOp_smul {w : Tensor} (r : ℝ) :
    deltaOp d h x (r • w) = r • deltaOp d h x w := by
  rw [deltaOp, deltaOp, (gravPrin_linear _).smul, (gravPrin_linear _).smul,
    rj1_linear.smul, smul_sub, smul_sub]
  congr 1
  funext z
  by_cases hz : z = 0
  · subst z; simp
  simp only [Pi.smul_apply, puncture_eq _ hz, Prod.smul_snd, Matrix.mulVec_smul, Finset.smul_sum]

theorem model_smul (hd : Render.Tune c d) {y : Y} (hy : RegularY c y) (r : ℝ) :
    model d x h (r • y) = r • model d x h y := by
  simp only [model, modelWith, map_smul, smul_add]
  rw [hd.linOp_linear.smul _ hy.1, deltaOp_smul]
  simp

theorem deltaOp_dilate (d : Core) (h x w : Tensor) {a : ℝ} (ha : 0 < a) :
    deltaOp (dilate a d) (dilate a h) (dilate a x) (dilate a w) =
    dilate a (deltaOp d h x w) := by
  simp only [deltaOp, map_sub, Core.g, dilate_fst, ← map_add, gravPrin_dilate ha,
    rj1_dilate ha.le, sub_right_inj]
  funext z
  by_cases hz : z = 0
  · subst z; simp [dilate_apply, puncture]
  have hz' := smul_ne_zero ha.ne' hz
  simp only [dilate_apply, puncture_eq _ hz, puncture_eq _ hz']

theorem model_scroll (hd : Render.Tune c d) {y : Y} (hy : RegularY c y) (j : ℤ) :
    model (scroll j d) (scroll j x) (scroll j h) (scroll j y) =
    scroll j (model d x h y) := by
  simp only [model, modelWith, map_add, Y.ctrl_scroll, hd.linOp_scroll hy.1, add_right_inj]
  rw [← map_add]
  exact Prod.ext (deltaOp_dilate _ _ _ _ (by positivity : (0:ℝ) < 2^j))
    (map_zero (scroll (E := VField) j)).symm
end Algebra

theorem RegularY.eventually [Freq] [SpaceHAPI] {C : Hy Calendar} (h : Calendar.Good C) {i : ℕ}
    (hi : 12 ≤ i) (β : ℝ) (d : Hy Core) :
    Ev (∀ y, (yG Freq.N C β d i).mem y → RegularY C.c y) := by
  refine ev_forall.mpr fun y => ev_imp.mpr fun hy => ?_
  obtain ⟨r, hy⟩ := ev_exists.mp hy
  have hy : y ≲g[poly, yG Freq.N C β d i] r := GBound.of_ball hy
  filter_upwards [(Vague.ctrl h hi hy (j := 8)).mem, (Vague.w (j := 2) (by omega) hy).mem]
    with _ hc hw using ⟨hc, cd_of_mem hw (by norm_num)⟩

theorem mkModel [SpaceHAPI] [Gas.BoundsAPI] : Page.ModelAPI where
  law := by
    intro _ _ C t d i h _ hd hi
    have hi : 12 ≤ i := (le_trans (by decide) bottomLevel_lb).trans hi.1
    filter_upwards [h.tune hd, h.loops hd, RegularY.eventually h.toGood hi t.beta d]
      with _ ht hd hr x u y hy
    refine ⟨fun z hz => model_sub ht (hr y hy) (hr z hz), model_smul ht (hr y hy), ?_⟩
    intro k hk hx hu hy'
    rw [Loops, ← model_scroll ht (hr y hy), hx.eq, hu.eq, hy'.eq, (hd.of_dvd hk).eq]

end

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.Stat.D.mkModel

section
namespace Vague
open SmoothBranching.Extensions

open Ultra Render
open scoped Matrix.Norms.Elementwise FastInstances FastInstances.Elementwise
sb_fix_matrix
open Cyl Render.Gravity
open scoped Render.ModuleShortcut

local notation "X" => V 4

variable [Freq] {E F : Type}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {k : ℕ} {τ : Hy ℝ} {f g : Hy (X → E)}

/-- Polynomial cost and modulus in the cylinder jet gauge. -/
structure Duo (k : ℕ) (τ : Hy ℝ) (f g : Hy (X → E)) : Prop where
  tiny : Tiny τ
  left : f ≲g[poly, cdGauge k] 1
  right : g ≲g[poly, cdGauge k] 1
  diff : f-g ≲g[poly, cdGauge k] τ

namespace Duo

variable {u v : Hy (X → E)}

theorem refl (ht : Tiny τ) (hf : f ≲g[poly, cdGauge k] 1) : Duo k τ f f :=
  ⟨ht, hf, hf, by simp only [sub_self]; exact cd_evValid.zero⟩

theorem base (ht : Tiny τ) (hf : f ≲g[poly, cdGauge k] τ) : Duo k τ f 0 :=
  ⟨ht, hf.trans (Budget.StrictBound.bound ht), cd_evValid.zero, by simpa only [sub_zero]⟩

theorem congr (h : Duo k τ f g) (hu : Ev (f = u)) (hv : Ev (g = v)) :
    Duo k τ u v :=
  ⟨h.tiny, h.left.congr hu, h.right.congr hv,
    h.diff.congr ((hu.and hv).mono fun a => congrArg₂ _ a.1 a.2)⟩

theorem lower {j : ℕ} (h : Duo k τ f g) (hj : j ≤ k) : Duo j τ f g :=
  ⟨h.tiny, (cdGauge_drop hj).gbound h.left, (cdGauge_drop hj).gbound h.right,
    (cdGauge_drop hj).gbound h.diff⟩

theorem add (h : Duo k τ f g) (h' : Duo k τ u v) : Duo k τ (f+u) (g+v) :=
  ⟨h.tiny, cd_evValid.add h.left h'.left, cd_evValid.add h.right h'.right,
    (cd_evValid.add h.diff h'.diff).congr (.of_forall (sub_add_sub_comm ..))⟩

theorem sub (h : Duo k τ f g) (h' : Duo k τ u v) : Duo k τ (f-u) (g-v) :=
  ⟨h.tiny, cd_evValid.sub h.left h'.left, cd_evValid.sub h.right h'.right,
    (cd_evValid.sub h.diff h'.diff).congr (.of_forall (sub_sub_sub_comm ..))⟩

private theorem prod_bound {g : Hy (X → F)} {r : Hy ℝ}
    (hf : f ≲g[poly, cdGauge k] r) (hg : g ≲g[poly, cdGauge k] r) :
    (fun x => (f x, g x)) ≲g[poly, cdGauge k] r :=
  ((cd_evValid.prod_iff cd_evValid (z := (f,g))).mpr ⟨hf, hg⟩).map
    (.of_forall fun _ h => CdBall.prodMk h.1 h.2)

theorem pair {u v : Hy (X → F)} (h : Duo k τ f g) (h' : Duo k τ u v) :
    Duo k τ (fun x => (f x, u x)) (fun x => (g x, v x)) :=
  ⟨h.tiny, prod_bound h.left h'.left, prod_bound h.right h'.right,
    prod_bound h.diff h'.diff⟩

omit [Freq] in
theorem val_bound {r : Hy ℝ} {b : Budget} (hf : f ≲g[b, cdGauge k] r) (x : Hy X) :
    ‖f x‖ ≲[b] r :=
  let ⟨_, h, hb⟩ := hf
  (Budget.Bound.of_le (.of_forall (norm_nonneg _)) (h.mono fun h => CdBall.eval h x)).trans hb

theorem touch (h : Duo k τ f g) (x : Hy X) : Tiny (dist (g x) (f x)) :=
  h.tiny.of_bound
    ((Budget.Bound.of_ev_eq (.of_forall ((dist_comm ..).trans (dist_eq_norm ..)))).trans
      (val_bound h.diff x))

open _root_.Filter
open scoped Topology

omit [Freq] in
private theorem ev_ne {x : X} (hx : x ≠ 0) :
    ∀ᶠ y in 𝓝 (dir x), rad x • y ≠ 0 :=
  (show ContinuousAt (fun y => rad x • y) (dir x) by fun_prop).eventually
    (eventually_ne_nhds ((rad_smul_dir x).trans_ne hx))

private theorem post_bound (hf : f ≲g[poly, cdGauge k] 1) (Φ : E → F)
    (hp : ∀ x : Hy X, Ev (x ≠ 0) → AllJetAt poly 1 Φ (f x)) :
    puncture (Φ ∘ f) ≲g[poly, cdGauge k] 1 := by
  obtain ⟨hc, hf⟩ := cd_jet.mp hf
  refine cd_jet.mpr ⟨?_, fun x hx => ?_⟩
  · have hcd : Ev (∀ x, x ≠ 0 → ContDiffAt ℝ k Φ (f x)) :=
      ev_forall.mpr fun x => ev_imp.mpr fun hx => (hp x hx k).cd
    filter_upwards [hc, hcd] with _ hc hp
    exact isCd_puncture fun x hx => (hp x hx).comp x (hc.contDiffAt hx)
  · refine ((hf x hx).comp_left (g := Φ) ?_ (.const _)).congr ?_
    · simpa only [rad_smul_dir] using hp x hx k
    · exact hx.mono fun hx => (ev_ne hx).mono fun _ hy => puncture_eq _ hy

variable [FiniteDimensional ℝ F]

@[elab_without_expected_type] theorem post (h : Duo k τ f g) (Φ : E → F)
    (hp : ∀ x : Hy X, Ev (x ≠ 0) → ∀ z : Hy E,
      Tiny (dist z (f x)) → ‖z‖ ≲[poly] 1 → AllJetAt poly 1 Φ z) :
    Duo k τ (puncture (Φ ∘ f)) (puncture (Φ ∘ g)) := by
  have hl := post_bound h.left Φ fun x hx =>
    hp x hx _ (by simp only [dist_self]; exact h.tiny.of_bound .zero) (val_bound h.left x)
  have hr := post_bound h.right Φ fun x hx =>
    hp x hx _ (h.touch x) (val_bound h.right x)
  refine ⟨h.tiny, hl, hr, cd_jet.mpr ⟨?_, fun x hx => ?_⟩⟩
  · exact ((cd_jet.mp hl).1.and (cd_jet.mp hr).1).mono fun a => a.1.sub a.2
  · have hseg (z : Hy E) (hz : Ev (z ∈ segment ℝ (f x) (g x))) :
        AllJetAt poly 1 Φ z := by
      have ht : Tiny (dist z (f x)) := (h.touch x).of_bound (.of_le (.of_forall dist_nonneg)
        (hz.mono fun hz => (convex_closedBall ..).segment_subset
          (Metric.mem_closedBall_self dist_nonneg) (Metric.mem_closedBall.mpr le_rfl) hz))
      have hu : Ev (‖z‖ ≤ ‖f x‖ + dist z (f x)) :=
        .of_forall (by intro; rw [dist_eq_norm]; linarith only [norm_sub_norm_le z (f x)])
      exact hp x hx z ht ((Budget.Bound.of_le (.of_forall (norm_nonneg _))
        hu).trans
          ((val_bound h.left x).add (Budget.StrictBound.bound ht)))
    have hs := JetAt.comp_sub ((cd_jet.mp h.diff).2 x hx)
      ((cd_jet.mp h.left).2 x hx) ((cd_jet.mp h.right).2 x hx)
      (h := Φ) (B := 1) (fun z hz => hseg z (by simpa only [rad_smul_dir] using hz) (k+1))
      (.const _)
    simp only [one_mul] at hs
    refine hs.congr (hx.mono fun hx => (ev_ne hx).mono fun y hy => ?_)
    dsimp only
    rw [Pi.sub_apply, puncture_eq _ hy, puncture_eq _ hy]
    rfl

variable [FiniteDimensional ℝ E]

omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ F] in
private theorem lin {n : ℕ} (h : Duo (k+n) τ f g) {op : (X → E) → X → F}
    (hb : ∃ C : ℝ, 0 < C ∧ ∀ ⦃f r⦄, cdGauge (k+n) f r → cdGauge k (op f) (C*r))
    (hl : Gravity.Linear n op) :
    Duo k τ (op f) (op g) := by
  obtain ⟨C, _, hb⟩ := hb
  have aux {r : Hy ℝ} {f : Hy (X → E)} (hf : f ≲g[poly, cdGauge (k+n)] r) :
      op f ≲g[poly, cdGauge k] r :=
    let ⟨s, hf, hs⟩ := hf
    ⟨C*s, hf.mono fun hf => hb hf, by fgrow [hs]⟩
  refine ⟨h.tiny, aux h.left, aux h.right, (aux h.diff).congr ?_⟩
  have hn : (n : WithTop ℕ∞) ≤ ((k+n:ℕ) : WithTop ℕ∞) := by
    exact_mod_cast Nat.le_add_left n k
  exact (h.left.mem.and h.right.mem).mono
    fun a => hl.sub (cd_of_mem a.1 hn) (cd_of_mem a.2 hn)

theorem jet₁ (h : Duo (k+1) τ f g) : Duo k τ (rj1 f) (rj1 g) :=
  h.lin (rj1_bound k) rj1_linear

theorem jet₂ (h : Duo (k+2) τ f g) : Duo k τ (rj2 f) (rj2 g) :=
  h.lin (rj2_bound k) rj2_linear

end Duo

open EAlg WJ _root_.Matrix

/-! ## Some polynomial jet operations -/

section

variable {m n : Type} [Fintype m] [Fintype n] {x : Hy E}

private theorem mv {a : Hy (E → Matrix m n ℝ)} {u : Hy (E → n → ℝ)}
    (ha : AllJetAt poly 1 a x) (hu : AllJetAt poly 1 u x) :
    AllJetAt poly 1 (fun y => a y *ᵥ u y) x := by
  simpa only [one_mul, mulVecB_apply] using ha.bilinear mulVecB hu

private theorem sm {a : Hy (E → ℝ)} {u : Hy (E → F)}
    (ha : AllJetAt poly 1 a x) (hu : AllJetAt poly 1 u x) :
    AllJetAt poly 1 (fun y => a y • u y) x := by
  simpa only [one_mul] using ha.smul hu

private theorem cons (z : F) : AllJetAt poly 1 (fun _ => z) x :=
  .const (by fgrow [])

end

namespace Duo

theorem direction (ht : Tiny τ) : Duo k τ dir dir :=
  .refl ht (cnice_dir.cdGauge k)

variable {b b' : Hy BlockField}

theorem gauge_z {u u' : Hy VField} (hb : Duo k τ b b') (hu : Duo (k+1) τ u u') :
    Duo k τ (gaugeZ b u) (gaugeZ b' u') := by
  simp only [gaugeZ]
  refine ((direction hb.tiny).pair (hb.pair hu.jet₁)).post
    (fun z => zJet z.1 z.2.1 z.2.2) ?_
  intro _ _ z _ hz
  have h := AllJetAt.id hz
  have hb := h.snd.fst
  have hu := h.snd.snd
  unfold zJet
  have hγ : AllJetAt poly 1 (fun y => (Block.gamma y.2.1)ᵀ) z :=
    hb.snd.snd.map transposeL
  refine mv ?_ ((mv hγ hu.fst).sub ?_)
  · exact hb.map Block.bMap
  refine AllJetAt.sum ?_
  exact fun i _ => mv (cons _) ((hu.snd.apply i).sub (sm (h.fst.apply i) hu.fst))

theorem gauge_c {u u' : Hy Tensor} (hb : Duo (k+1) τ b b') (hu : Duo (k+1) τ u u') :
    Duo k τ (gaugeC b u) (gaugeC b' u') := by
  simp only [gaugeC]
  refine (hb.jet₁.pair hu.jet₁).post (fun z => cJet z.1 z.2) ?_
  intro _ _ z _ hz
  have h := AllJetAt.id hz
  have hb := h.fst.fst
  have hu := h.snd
  simp only [cJet, cLow, cTop, Matrix.add_mulVec, Matrix.sum_mulVec, ← Matrix.mulVec_mulVec]
  refine mv (hb.map Block.aMap)
    (((mv hb.snd.snd (mv (hb.map Block.bMap) hu.fst)).add ?_).add ?_)
  · exact AllJetAt.sum fun i _ => mv (cons _) (mv ((h.fst.snd.apply i).map Block.bMap) hu.fst)
  · exact AllJetAt.sum fun i _ => mv (cons _) (mv (hb.map Block.bMap) (hu.snd.apply i))

end Duo

variable [Later]
local notation "T" => Ten ℝ
private theorem budget : sharp ≤ poly := sharp_le.trans subpow_le_poly
private theorem small {r : Hy ℝ} (h : Tiny r) : r ≺[sharp] 1 :=
  fun hr => h (hr.mono budget)

section
variable {y z : Hy (E × F)}
omit [NormedSpace ℝ E] [NormedSpace ℝ F] [Later] in
@[elab_without_expected_type] private theorem tf (h : Tiny (dist y z)) : Tiny (dist y.1 z.1) :=
  h.of_bound (.of_le (.of_forall dist_nonneg) (.of_forall (by intro; rw [Prod.dist_eq]; exact le_max_left ..)))
omit [NormedSpace ℝ E] [NormedSpace ℝ F] [Later] in
@[elab_without_expected_type] private theorem ts (h : Tiny (dist y z)) : Tiny (dist y.2 z.2) :=
  h.of_bound (.of_le (.of_forall dist_nonneg) (.of_forall (by intro; rw [Prod.dist_eq]; exact le_max_right ..)))
end

def MetricOK (a : Hy Tensor) : Prop :=
  ∀ x : Hy X, Ev (x ≠ 0) → Halo 2 {p : T | (mat p).det ≠ 0} (a x)

private theorem nd {p : Hy T} (h : Halo 2 {z : T | (mat z).det ≠ 0} p) :
    Nondeg poly p := by
  have hd := (h.allJetAt (f := fun z => (mat z).det⁻¹) (fun z hz =>
    (mat.contDiff.contDiffAt.matrix_det).inv hz)).val.mono budget
  have he : Ev ((mat p).det ≠ 0) := h.mem (isOpen_ne_fun mat.continuous.matrix_det continuous_const)
  unfold Nondeg
  fgrow [he, hd]

variable {a a' : Hy Tensor}

theorem MetricOK.nd {x : Hy X} {p : Hy T} (ha : MetricOK a) (hx : Ev (x ≠ 0))
    (hp : Tiny (dist p (a x))) : Nondeg poly p :=
  Vague.nd ((ha x hx).perturb (small hp))

section
variable [Gravity.UltraAPI]
namespace Duo

theorem gravity (ha : Duo (k+2) τ a a') (h : MetricOK a) :
    Duo k τ (grav a) (grav a') := by
  simp only [grav]
  exact ha.jet₂.post (ein 0)
    fun x hx _ ht hz => UltraAPI.ein_all hz (h.nd hx (tf (tf ht)))

variable {u u' s s' : Hy Tensor}

theorem gravityLin (ha : Duo (k+2) τ a a') (hu : Duo (k+2) τ u u') (h : MetricOK a) :
    Duo k τ (gravLin a u) (gravLin a' u') := by
  simp only [gravLin]
  refine (ha.jet₂.pair hu.jet₂).post (fun z => fderiv ℝ (ein 0) z.1 z.2) ?_
  intro x hx z ht hz
  have h0 := AllJetAt.id hz
  have hf := UltraAPI.ein_all h0.fst.val (h.nd hx (tf (tf (tf ht))))
  simpa only [one_mul] using (h0.fst.comp_left hf.fderiv).clm_apply h0.snd

theorem div (ha : Duo (k+1) τ a a') (hs : Duo (k+1) τ s s') (h : MetricOK a) :
    Duo k τ (divert a s) (divert a' s') := by
  simp only [divert]
  refine ((ha.jet₁.pair hs.jet₁).pair (direction ha.tiny)).post
    (fun z => dJet z.2 z.1.1 z.1.2) ?_
  intro x hx z ht hz
  have h0 := AllJetAt.id hz
  have hg := h0.fst.fst
  have hs := h0.fst.snd
  have hc := hg.comp_left (UltraAPI.chr_all hg.val (h.nd hx (tf (tf (tf ht)))))
  unfold dJet dvg
  refine ((mv hc hs.fst).add (.sum fun i _ => mv (cons _) (hs.snd.apply i))).sub ?_
  exact sm (cons _) (.sum fun i _ => sm (h0.snd.apply i) (mv (cons _) hs.fst))

theorem divLin (ha : Duo (k+1) τ a a') (hu : Duo (k+1) τ u u')
    (hs : Duo k τ s s') (h : MetricOK a) :
    Duo k τ (divertLin a u s) (divertLin a' u' s') := by
  simp only [divertLin]
  refine (ha.jet₁.pair (hu.jet₁.pair hs)).post
    (fun z => fderiv ℝ chr z.1 z.2.1 *ᵥ z.2.2) ?_
  intro x hx z ht hz
  have h0 := AllJetAt.id hz
  have hc := h0.fst.comp_left (UltraAPI.chr_all h0.fst.val (h.nd hx (tf (tf ht)))).fderiv
  refine mv ?_ h0.snd.snd
  simpa only [one_mul] using hc.clm_apply h0.snd.fst

variable {d d' : Hy Core}

omit [Gravity.UltraAPI] in
theorem correction (ha : Duo k τ d.g d'.g) (hs : Duo k τ d.stress d'.stress)
    (hu : Duo k τ u u') (h : MetricOK d.g)
    (hσ : ∀ x : Hy X, Halo 2 Set.univ (d.stress x)) :
    Duo k τ (impost d u) (impost d' u') := by
  simp only [impost]
  refine ((ha.pair hs).pair hu).post (fun z => stressJ z.1.1 z.1.2 *ᵥ z.2) ?_
  intro x hx z ht hz
  have h0 := AllJetAt.id hz
  refine mv (h0.fst.comp_left (g := fun y => stressJ y.1 y.2) ?_) h0.snd
  exact ((((h x hx).prod (hσ x)).perturb (small (tf ht))).allJetAt
    fun _ ha => stressJ_cd contDiffAt_id.fst contDiffAt_id.snd ha.1).mono_budget budget

omit [Freq] [Later] [UltraAPI] in
private theorem shift_form (d : Core) (a s : Tensor) :
    shiftDiv d a s = puncture (fun x => (mat (d.g x))⁻¹ *ᵥ mat (a x) *ᵥ divert a s x) := by
  funext x
  by_cases hx : x = 0
  · simp [hx, shiftDiv, divert]
  · exact (puncture_eq _ hx).symm

theorem shift (hd : Duo k τ d.g d'.g) (ha : Duo (k+1) τ a a') (hs : Duo (k+1) τ s s')
    (h : MetricOK d.g) (h' : MetricOK a) :
    Duo k τ (shiftDiv d a s) (shiftDiv d' a' s') := by
  simp only [shift_form]
  refine (hd.pair ((ha.lower (Nat.le_succ k)).pair (ha.div hs h'))).post
    (fun z => (mat z.1)⁻¹ *ᵥ mat z.2.1 *ᵥ z.2.2) ?_
  intro x hx z ht hz
  have h0 := AllJetAt.id hz
  refine mv (h0.fst.comp_left (g := fun v => (mat v)⁻¹) ?_) (mv (h0.snd.fst.map mat) h0.snd.snd)
  exact (((h x hx).perturb (small (tf ht))).allJetAt
    fun _ ha => mat.contDiff.contDiffAt.matrix_inv ha).mono_budget budget

omit [Later] in
private theorem ein_A {z : Hy E} {p : Hy (E → T)} (hp : AllJetAt poly 1 p z)
    (h : Nondeg poly (p z)) : AllJetAt poly 1 (fun y => einA (p y)) z := by
  have hp' := hp.prodMk (cons (0 : Block))
  have h' := hp'.comp_left (UltraAPI.linA_all hp'.val h)
  simpa only [linA, add_sub_cancel_right] using h'.sub (cons (fixA 0))

omit [Later] in
private theorem ein_B {z : Hy E} {p : Hy (E → Jet1 T)} (hp : AllJetAt poly 1 p z)
    (h : Nondeg poly (p z).1) : AllJetAt poly 1 (fun y => einB (p y)) z := by
  have hp' := hp.prodMk (cons (0 : Jet1 Block))
  have h' := hp'.comp_left (UltraAPI.linB_all hp'.val h)
  simpa only [linB, add_sub_cancel_right] using h'.sub (cons (fixB 0))

theorem principal (ha : Duo k τ a a') (hu : Duo (k+2) τ u u') (h : MetricOK a) :
    Duo k τ (gravPrin a u) (gravPrin a' u') := by
  simp only [gravPrin]
  refine (ha.pair hu.jet₂).post (fun z => prin z.1 z.2.2) ?_
  intro x hx z ht hz
  have h0 := AllJetAt.id hz
  have ha := ein_A h0.fst (h.nd hx (tf ht))
  unfold prin
  exact AllJetAt.neg (.sum fun i _ => .sum fun j _ =>
    mv ((ha.apply i).apply j) ((h0.snd.snd.apply i).apply j))

theorem delta (hd : Duo (k+1) τ d.g d'.g) (ha : Duo k τ a a') (hs : Duo (k+1) τ s s')
    (hu : Duo (k+2) τ u u')
    (h : MetricOK d.g) (hh : MetricOK (d.g+a)) (hX : MetricOK (d.g+s)) :
    Duo k τ (deltaOp d a s u) (deltaOp d' a' s' u') := by
  simp only [deltaOp]
  have h0 := hd.lower (Nat.le_succ k)
  refine (((h0.add ha).principal hu hh).sub (h0.principal hu h)).sub ?_
  refine (((hd.add hs).jet₁.pair hd.jet₁).pair
    ((hu.lower (Nat.le_succ _)).jet₁)).post (fun z =>
      ∑ i, (einB z.1.1 i - einB z.1.2 i) *ᵥ z.2.2 i) ?_
  intro x hx z ht hz
  have h0 := AllJetAt.id hz
  have h1 := ein_B h0.fst.fst (hX.nd hx (tf (tf (tf ht))))
  have h2 := ein_B h0.fst.snd (h.nd hx (tf (ts (tf ht))))
  exact .sum fun i _ => mv ((h1.apply i).sub (h2.apply i)) (h0.snd.snd.apply i)

end Duo

end

local notation "N" => Freq.N

variable {C : Hy Calendar} {t : Tune} {d : Hy Core} {y : Hy Y} {x : Hy Tensor} {i : ℕ}

omit [Freq] [Later] in
theorem metric (h : Calendar.Good C) (hd : Ev (d ∈ C.K)) : MetricOK d.g := by
  intro z hz
  refine ((h.bg hd).metric hz).mono ?_
  intro a ha h0
  have hn := Sliced.inv_neg ha
  rw [Matrix.nonsing_inv_apply_not_isUnit _ (by rw [h0]; simp)] at hn
  simp at hn

omit [Later] in
private theorem sup_wave (hx : CNice subpow N N⁻¹ x) :
    x ≲g[subpow, cdGauge 0] N⁻¹ := by
  have hn : Ev (1 ≤ N) := Freq.huge.one_lt.mono fun h => h.le
  simpa only [pow_zero, one_mul] using
    scC_at Freq.huge.pos (hx.scC hn 0) (.of_forall le_rfl)

omit [Later] in
private theorem sup_body (hy : BudgetY C t d i y) :
    y.u ≲g[subpow, cdGauge 0] radius N t.δ := by
  simpa only [pow_zero, one_mul] using scC_at Freq.huge.pos (peak_of_y hy.soft)
    (.of_forall (Nat.zero_le _))

private theorem perturb {r : Hy ℝ} (ha : MetricOK a)
    (hx : x ≲g[subpow, cdGauge 0] r) (hr : r ≺[subpow] 1) : MetricOK (a+x) := by
  intro z hz
  refine (ha z hz).perturb_norm ?_
  simp only [Pi.add_apply, add_sub_cancel_left]
  exact fun h => hr ((h.mono sharp_le).trans (Duo.val_bound hx z))

theorem metric_wave (h : Calendar.Good C) (hd : Ev (d ∈ C.K))
    (hx : CNice subpow N N⁻¹ x) : MetricOK (d.g + x) :=
  perturb (metric h hd) (sup_wave hx) (by dgrow [freq_hints])

theorem metric_new (h : Calendar.Good C) (ht : t.Good) (hd : Ev (d ∈ C.K))
    (hy : BudgetY C t d i y) (hx : CNice subpow N N⁻¹ x) :
    MetricOK (d.g + (y.u + x)) := by
  simp only [← add_assoc]
  exact perturb (perturb (metric h hd) (sup_body hy) (by dgrow [ht.powers]))
    (sup_wave hx) (by dgrow [freq_hints])

omit [Later] in
private theorem body (hy : BudgetY C t d i y) :
    y ≲g[poly, yG N C t.beta d i] 1 :=
  (hy.soft.mono subpow_le_poly).trans Page.radius_tame.1

omit [Later] in
private theorem wave (hx : CNice subpow N N⁻¹ x) (k : ℕ) : x ≲g[poly, cdGauge k] 1 :=
  (Page.nice_cost hx k).trans (by fgrow [Freq.tame])

/-- Crude estimate for both components of a force, without support. -/
def Cost (k : ℕ) (τ : Hy ℝ) (w : Hy Force) : Prop :=
  (w.1 ≲g[poly, cdGauge k] τ) ∧ (w.2 ≲g[poly, cdGauge k] τ)

variable [SpaceHAPI] [Gravity.UltraAPI]

theorem vac_cost {D₁ D₂ : Hy Page} (h : Calendar.Good C) (ht : t.Good)
    (hd : Ev (D₁.d ∈ C.K)) (hd' : Ev (D₂.d ∈ C.K)) (hi : RunLevel t i) (hk : k + 6 ≤ i)
    (he : Page.Drift C t D₁ D₂ τ) (hy : BudgetY C t D₁.d i y)
    (hx : CNice subpow N N⁻¹ (D₁.X y)) (hx' : CNice subpow N N⁻¹ (D₂.X y)) :
    Cost k τ (vacuum D₁.d (D₁.X y) y - vacuum D₂.d (D₂.X y) y) := by
  have ht0 := he.tiny
  have hm := he.macro_diff.bound
  have hl := (h.val hd).mono budget
  have hr := (h.val hd').mono budget
  have hg (j) : Duo j τ D₁.d.g D₂.d.g :=
    ⟨ht0, h.g_lower hl _, h.g_lower hr _, h.g_lower hm _⟩
  have hb (j) : Duo j τ D₁.d.block D₂.d.block :=
    ⟨ht0, h.block_lower hl _, h.block_lower hr _, h.block_lower hm _⟩
  have hs (j) : Duo j τ D₁.d.stress D₂.d.stress :=
    ⟨ht0, h.stress_lower hl _, h.stress_lower hr _, h.stress_lower hm _⟩
  have hw (j) : Duo j τ (D₁.X y) (D₂.X y) :=
    ⟨ht0, wave hx _, wave hx' _,
      (Page.nice_cost (he.wave (hy.bot hi)) _).trans (by fgrow [Freq.tame])⟩
  have h0 := metric h hd
  have h1 := metric_new h ht hd hy hx
  have hk₁ : k + 1 + 4 ≤ i := by omega
  have hy := body hy
  have hu := (Duo.refl ht0 (u (j := k+2) hk hy)).add (hw _)
  have ha := (hg _).add hu
  have hc := Duo.refl ht0 (c hk₁ hy)
  have hz := (hb k).gauge_z (((hb _).gauge_c hu).sub (Duo.refl ht0 (command h _ hy)))
  have hs' := ((hs _).add hc).add ((hg _).correction (hs _) (hw _) h0
    fun x => .univ_of_norm (Duo.val_bound (h.stress_lower (h.val hd) 0) x))
  simp only [vacuum]
  exact ⟨(((ha.gravity h1).sub (hs'.lower (Nat.le_succ k))).add hz).diff,
    ((hg k).shift (ha.lower (Nat.le_succ _)) hs' h0 h1).diff⟩

omit [SpaceHAPI] [UltraAPI] [Later] in
theorem Duo.bound_zero (h : Duo k τ f g) (hz : Ev (g = 0)) :
    f ≲g[poly, cdGauge k] τ :=
  h.diff.congr (hz.mono fun hz => by rw [hz, sub_zero])

omit [SpaceHAPI] [UltraAPI] [Later] [Freq] in
theorem deltaOp_zero (d : Core) (h x : Tensor) : deltaOp d h x 0 = 0 := by
  simpa using deltaOp_sub (d := d) (h := h) (x := x) IsCd.zero IsCd.zero

variable [Gas.BoundsAPI]

theorem model_cost {z : Hy Y} (h : Calendar.Good C) (ht : t.Good) (hd : Ev (d ∈ C.K))
    (hi : k + 20 ≤ i) (ht0 : Tiny τ)
    (hy : BudgetY C t d i y) (hx : CNice subpow N N⁻¹ x)
    (hz : z ≲g[poly, yG N C t.beta d (i-1)] τ) :
    Cost k τ (model d x y.u z) := by
  have hl := (h.val hd).mono budget
  have hg (j) := Duo.refl ht0 (h.g_lower hl j)
  have hb (j) := Duo.refl ht0 (h.block_lower hl j)
  have hs := Duo.refl ht0 (h.stress_lower hl k)
  have hw (j) := Duo.refl ht0 (wave hx j)
  have hnew := (Duo.refl ht0 (u (j := k) (by omega) (body hy))).add (hw k)
  have h0 := metric h hd
  have hu := Duo.base ht0 (u (j := k+2) (by omega) hz)
  have hc := Duo.base ht0 (c (j := k+1) (by omega) hz)
  have ha := Duo.base ht0 (command h (k+1) hz)
  simp only [model, modelWith, linOp, driver, stressLin]
  constructor
  · have he (j : ℕ) (hj : j+4 ≤ i-1) : z.ctrl.1 ≲g[poly, Gas.srcG 1 j] τ :=
      (cd_evValid.prod_iff (.of_forall Gas.phaseGauge_valid)).mpr ⟨u hj hz, launch h _ hz⟩
    have hgas := h.d_stress hd budget k (he 8 (by omega)).mem (he _ (by omega))
    have hδ := (hg _).delta hnew (hw _) (Duo.base ht0 (w (by omega) hz)) h0
      (metric_new h ht hd hy hx) (metric_wave h hd hx)
    refine (((((hg _).gravityLin hu h0).sub (Duo.base ht0 hgas)).sub (hc.lower (Nat.le_succ k))).add
      ((hb k).gauge_z (((hb _).gauge_c hu).sub ha)) |>.add hδ).bound_zero ?_
    exact .of_forall (by
      intro
      rw [(gravLin_linear _).zero, (gaugeC_linear _).zero, deltaOp_zero]
      simp only [sub_self]
      rw [(gaugeZ_linear _).zero, zero_add, zero_add])
  · simp only [Prod.snd_add, add_zero]
    refine (((hg _).div hc h0).add
      ((hg _).divLin (hu.lower (Nat.le_succ _)) hs h0)).bound_zero ?_
    exact .of_forall (by
      intro
      rw [(divert_linear _).zero, zero_add]
      exact (divertLin_linear ..).zero)

end Vague
end

section

open Render Ultra Vague
open scoped FastInstances Render.ModuleShortcut

private theorem close_cost [Freq] [SpaceHAPI] {t : Tune} {j : ℕ} {τ α : Hy ℝ} {v m : Hy Force}
    (hj : RunLevel t j) (hv : Cost j τ v) (hm : Cost j τ m)
    (hf : Ev (Cap α (v-m).2)) :
    v - m ≲g[poly, forceG Freq.N α j] τ := by
  have hj' := bottomLevel_lb.trans hj.1
  have hs : sExp ≤ j := sExp_le (by omega)
  have hj5 : (5 : ℝ) ≤ j := by exact_mod_cast (by omega : 5 ≤ j)
  exact gbound_forceG.mpr
    ⟨(two hs).mpr ((drop_cd_hLoc (by linarith only [hj5]) le_rfl).gbound
        (cd_evValid.sub hv.1 hm.1)), hf,
     (two (sub_le_sub hs le_rfl)).mpr
        ((drop_cd_hLoc (by linarith only [hj5]) (sub_le_self _ zero_le_one)).gbound
          (cd_evValid.sub hv.2 hm.2))⟩

theorem mkCrude [SpaceHAPI] [Gravity.UltraAPI] [Gas.BoundsAPI] : Page.CrudeAPI where
  regular := by
    intro _ _ C t d i y r hi hy
    have hi' := bottomLevel_lb.trans hi.1
    exact u (by omega) hy
  force := by
    intro _ _ C t D E j τ y z h ht hd hd' hj hjk he hy hx hx' hz f hf
    have hv := vac_cost h ht hd hd' (i := t.k) (k := j) ⟨hj.1.trans hj.2, le_rfl⟩
      (by omega) he hy hx hx'
    have hm := model_cost h ht hd (k := j) (by omega) he.tiny hy hx hz
    exact close_cost hj hv hm hf

end

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.Stat.D.mkCrude

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stat.D
