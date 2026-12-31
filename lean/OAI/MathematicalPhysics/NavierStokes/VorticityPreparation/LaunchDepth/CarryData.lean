module

public import OAI.MathematicalPhysics.NavierStokes.VorticityPreparation.LaunchDepth.FoldJet
public import OAI.MathematicalPhysics.NavierStokes.VorticityPreparation.LaunchDepth.Ball
import OAI.MathematicalPhysics.NavierStokes.VorticityPreparation.LaunchDepth.Inspection
import OAI.Analysis.AsymptoticField.AnalyticDisc.DCoeffDisc
import OAI.Analysis.AsymptoticField.Piola
import OAI.Analysis.AsymptoticField.Tropical.Trop.Tactic
import OAI.MathematicalPhysics.NavierStokes.VorticityPreparation.LaunchDepth.PolarMotion

/-!
# Carrying spool data

Transport of bands and discs, support, guard and force, as well as
the essential leafwise condition. We always work with a fold
conditioned by one pair of parameter choices (`Along`).

We then establish the crucial bounds to pass fitted data along
through the fold. We need to track displacement, impulse,
derivative of displacement, curl of impulse. We isolate conditions
on longitudinal components, which kick in at the smaller tension
disc used at the child node: double zeros from planar cancellation.
With only crude conditions, we still obtain `Good` on the raw
carried state (for starting Picard iteration).
-/

open OAI.Analysis.AsymptoticField.AnalyticDisc OAI.Analysis.AsymptoticField.PlanarIsometry
open OAI.Analysis.NormEstimates
open scoped OAI.Analysis.AsymptoticField.Hyperfinite

namespace OAI.MathematicalPhysics.NavierStokes

namespace VorticityPreparation.LaunchDepth

open Analysis.AsymptoticField Asymptotic.Wind Set Filter
open scoped Topology FastNormed FastCol FastMatrix Matrix Matrix.Norms.Elementwise

variable [Scale] {p : Pass} {e e' : EvalParams} {s : Spool} {w : State}
  {δ : ℝ}

namespace Pass

public lemma sample (p : Pass) (y) :
    (∀ {X : Type} [Zero X] (f : AsymptoticVector3 → X), p.load f y = 0) ∨
    ∃ q, ∀ {X : Type} [Zero X] (f : AsymptoticVector3 → X), p.load f y = f q := by
  classical
  unfold load Fold.load
  by_cases h : ∃ q ∈ tube (17 / 20), Same (p.E q) y
  · right
    exact ⟨h.choose, fun f => dite_eq_left h⟩
  · left
    exact fun f => dite_eq_right h

section
variable {X : Type*} [NormedAddCommGroup X]

lemma load_le {f : AsymptoticVector3 → X} {A} (p : Pass) (h : ∀ q, ‖f q‖ ≤ A) (x) :
    ‖p.load f x‖ ≤ A :=
  Fold.load_bound ((norm_nonneg _).trans (h x)) (fun q _ _ => h q) x

public lemma load_disc [NormedSpace 𝓡 X] [IsUltrametricDist X]
    {f : 𝓡 → AsymptoticVector3 → X} (p : Pass)
    (h : ∀ q, Disc (fun z => f z q)) (x) :
    Disc (fun z => p.load (f z) x) :=
  Fold.load_disc h x

end

public lemma Along.load_band (h : p.Along e e')
    {X : Type} {X₀ : ℕ → Type}
    [Model X X₀] [NormedAddCommGroup X] [NormedSpace 𝓡 X] [ModelVectorSpace X X₀]
    {A} {f : AsymptoticVector3 → X} (hf : Band e.R⁻¹ f A) (hs : InTube f (3 / 4)) :
    Band e'.R⁻¹ (p.load f) A := by
  rw [h.R_eq, mul_inv]
  exact h.ok.band (inv_le_one_of_one_le₀ e.R_gt.le) hf hs

/-! ## Carried state bands -/

public lemma half_wide : (1 : 𝓡) / 2 ≤ 3 / 4 := by norm_num

lemma OK.x_width (h : p.OK e) : e.L⁻¹ ^ 6 ≤ p.factor⁻¹ ^ 2 := by
  trop [h.ge, h.le]

namespace Along

lemma bx (h : p.Along e e') (hs : s.Fit e δ) (b) :
    Band e'.R⁻¹ ((s.w.carried p).x b) (e'.L⁻¹ ^ 6) := by
  rw [State.carried_x, h.L_eq]
  have a : e.L⁻¹ ^ 32 * δ ^ 2 ≤ e.L⁻¹ ^ 6 := by trop [e.one_lt, hs.pos, hs.small]
  exact h.load_band
    ((h.ok.bend_band ((hs.state.bx b).rebind (hs.x b)) (a.trans h.ok.x_width)).weaken
      (by trop [h.ok.ge, h.ok.le, hs.pos, hs.small]))
    (p.bend_supp (hs.state.supp_x b))

lemma bN (h : p.Along e e') (hw : w.OK e) (b) :
    Band e'.R⁻¹ ((w.carried p).N b) e'.R := by
  rw [State.carried_N]
  refine h.load_band ((h.ok.wrap_band (hw.bN b)).weaken ?_)
    (p.wrap_supp (hw.supp_N b))
  rw [h.R_eq, mul_comm]

lemma state (h : p.Along e e') (hs : s.Fit e δ)
    (hd : ∀ b q, ‖jacobianWithin univ ((s.w.carried p).x b) q‖ ≤ e'.L⁻¹ ^ 6) :
    (s.w.carried p).OK e' :=
  ⟨h.bx hs, h.bN hs.state, hd, fun _ => (h.ok.load_inTube _).mono half_wide⟩

end Along

end Pass

public lemma State.NIFam.carried {ι : Type} {ι₀ : ℕ → Type} [Model ι ι₀]
    {f : ι → State} {S : Set ι}
    (hf : State.NIFam f S) (ho : ∀ i ∈ S, (f i).OK e) (hp : p.OK e) :
    State.NIFam (fun i => (f i).carried p) S := by
  intro b
  let X i := (f i).x b
  let N i := (f i).N b
  have q : NearlyInternalOn Prod.snd (S ×ˢ (univ : Set AsymptoticVector3)) := NearlyInternalOn.id.snd
  have ni := hp.good.reg.ni
  have hX : NearlyInternalOn (fun t => p.load (p.bend (X t.1)) t.2) (S ×ˢ univ) :=
    hp.ni_load
      ((ni.comp (q.add (hf.x b)) (mapsTo_univ ..)).sub (ni.comp q (mapsTo_univ ..)))
      (fun _ hi => hp.bend_repeats ((ho _ hi).bx b).repeats)
      (fun _ hi => p.bend_supp ((ho _ hi).supp_x b))
  have hN : NearlyInternalOn (fun t => p.load (p.wrap (N t.1)) t.2) (S ×ˢ univ) :=
    hp.ni_load
      ((hp.band_cov.ni.comp q (mapsTo_univ ..)).mulVec (hf.N b))
      (fun _ hi => (hp.wrap_band ((ho _ hi).bN b)).repeats)
      (fun _ hi => p.wrap_supp ((ho _ hi).supp_N b))
  exact (hX.prod hN).congr fun t _ =>
    Prod.ext (congrFun (carried_x ..) _) (congrFun (carried_N ..) _)

/-! ## Force -/

public lemma Pass.safety (p : Pass) (hs : s.Fit e δ) (b y) :
    let G := s.F.carried p
    G.W b y 2 = 0 ∧
    max ‖G.W b y‖ ‖G.d b y‖ = 1 ∧
    (G.a b y ≠ 0 → G.d b y = 0) := by
  simp only [Force.carried, Pi.add_apply, Pi.one_apply]
  rcases p.sample y with h | ⟨q, h⟩
  · simp [h]
  · rw [h, h, h, Pi.sub_apply, Pi.one_apply, sub_add_cancel]
    exact ⟨hs.transverse .., hs.force.guard .., fun ha => hs.safe b q (right_ne_zero_of_mul ha)⟩

lemma Force.OK.bd_sub {F : Force} (h : F.OK e) (b) :
    Band e.R⁻¹ (F.d b - 1) 1 :=
  (h.bd b).sub (.const (inv_pos.mpr e.R_pos) norm_one.le)

namespace Pass.Along

lemma force (h : p.Along e e') (hs : s.Fit e δ) :
    (s.F.carried p).OK e' where
  ba b := by
    rw [Force.carried_a]
    have k := h.load_band ((hs.force.ba b).rebind (hs.tiny b)) (hs.force.supp b)
    exact (k.smul_le h.ok.slim).weaken (by trop [e.R_pos, h.R_eq, h.ok.ge, h.ok.le])
  bW b := h.load_band (hs.force.bW b) ((hs.supp_W b).mono half_wide)
  bd b := by
    rw [Force.carried_d]
    exact (h.load_band (hs.force.bd_sub b) ((hs.supp_d b).mono half_wide)).add
      (.const (inv_pos.mpr e'.R_pos) norm_one.le)
  thin b y := by
    rw [(p.safety hs b y).1, norm_zero]
    exact pow_nonneg (inv_pos.mpr e'.L_pos).le _
  guard b y := (p.safety hs b y).2.1
  supp b := (h.ok.load_inTube (fun q => p.h * s.F.a b q)).mono half_wide

end Pass.Along

lemma Pass.OK.supp_d (h : p.OK e) (F : Force) (b) :
    InTube ((F.carried p).d b - 1) (1 / 2) := by
  rw [Force.carried_d, add_sub_cancel_right]
  exact h.load_inTube _

/-! ## Parameter discs -/

public lemma Spool.Plot.carried {f : 𝓡 → Spool} (hf : Spool.Plot f)
    (hs : ∀ z, ‖z‖ < 1 → (f z).Fit e δ) (hp : p.OK e) :
    Spool.Plot (fun z => (f z).carried p) := by
  constructor
  · intro b y
    simp only [Spool.carried, State.carried]
    refine p.load_disc (fun q => Disc.prodMk ?_ ?_) y
    · exact hp.bend_disc q (.const _) (hf.1.x b q)
        (fun _ _ => by rw [sub_self, norm_zero]; exact hp.width_pos.le)
        (fun z hz => (((hs z hz).state.bx b).bound q).trans hp.x_width)
    · exact (Disc.const _).mulVec (hf.1.N b q)
  · exact {
      a := fun b => p.load_disc fun q => (Disc.const p.h).mul (hf.2.a b q)
      W := fun b => p.load_disc (hf.2.W b)
      d := fun b y => (p.load_disc (fun q => (hf.2.d b q).sub (.const 1)) y).add (.const 1) }

/-! ## Leaf -/

namespace Pass

namespace OK

variable (h : p.OK e) {T U : Leaf}
include h

lemma shift_bound {z : 𝓡} (hz : ‖z‖ < 1) : ‖p.m⁻¹ * z‖ < 1 := by
  trop [h.norm_m, h.ge, hz]

lemma fly_bound (T : Leaf) (q) {z : 𝓡} (hz : ‖z‖ < 1) :
    ‖T.fly (p.m⁻¹ * z) q - q‖ ≤ p.factor⁻¹ ^ 2 := by
  rw [Leaf.fly, add_sub_cancel_left]
  exact (T.small _ (h.shift_bound hz) q).trans (by trop [h.norm_m, h.ge, hz])

lemma scale_disc {X : Type} [NormedAddCommGroup X] [NormedSpace 𝓡 X]
    [IsUltrametricDist X] {f : 𝓡 → X} (hf : Disc f) :
    Disc (fun z => f (p.m⁻¹ * z)) :=
  hf.compose_open ((Disc.const _).mul Disc.id) fun _ => h.shift_bound

variable (hu : U.Periodic) (hp : p.E.Push (strip 0.9) T U)
include hu hp

lemma state_on (hw : w.OK e) (b) (hl : T.On (w b)) :
    U.On (w.carried p b) := by
  let path q t := T.fly (p.m⁻¹ * t) q
  have hd (q) : Disc (path q) := h.scale_disc (f := fun t => T.fly t q) ((Polar.fly T).disc q)
  have hs (q) : Disc (fun t => w b (path q t)) :=
    h.scale_disc (f := fun t => w b (T.fly t q)) (hl q)
  have hx : U.On ((w.carried p).x b) := by
    rw [State.carried_x]
    exact h.leaf (h.bend_repeats (hw.bx b).repeats) (p.bend_supp (hw.supp_x b))
      hu hp fun q => h.bend_disc q (hd q)
        (hs q).fst (fun _ => h.fly_bound _ _)
        (fun _ _ => ((hw.bx b).bound _).trans h.x_width)
  have hn : U.On ((w.carried p).N b) := by
    rw [State.carried_N]
    exact h.leaf (h.wrap_band (hw.bN b)).repeats (p.wrap_supp (hw.supp_N b))
      hu hp fun q => (h.cov_disc q (hd q)
        (fun _ => h.fly_bound _ _)).mulVec (hs q).snd
  exact fun q => (hx q).prodMk (hn q)

lemma transfer {X : Type} [NormedAddCommGroup X] [NormedSpace 𝓡 X]
    [IsUltrametricDist X] {f : AsymptoticVector3 → X} (hr : Repeats f) (hs : InTube f (1 / 2))
    (hl : T.On f) :
    U.On (p.load f) :=
  h.leaf hr (hs.mono half_wide) hu hp fun q => h.scale_disc (hl q)

end OK

lemma OK.leafy (h : p.OK e) {T : Bool → Leaf}
    (ht : ∀ b, (T b).Periodic) :
    ∃ U : Bool → Leaf, (∀ b, (U b).Periodic) ∧
      ∀ (s : Spool), s.Fit e δ → s.Leafy T → (s.carried p).Leafy U := by
  choose U hu hp using fun b => h.law.push h.fits (T b) (ht b)
  refine ⟨U, hu, fun s hs hl => ?_⟩
  refine ⟨fun b => h.state_on (hu b) (hp b) hs.state b (hl.state b), ?_, ?_, ?_⟩
  · intro b
    change (U b).On ((s.F.carried p).a b)
    rw [Force.carried_a]
    exact fun q => (Disc.const p.h).smul (h.transfer (hu b) (hp b)
      (hs.force.ba b).repeats (hs.supp_a b) (hl.a b) q)
  · exact fun b => h.transfer (hu b) (hp b) (hs.force.bW b).repeats (hs.supp_W b) (hl.W b)
  · exact fun b q =>
      (h.transfer (hu b) (hp b) (hs.force.bd_sub b).repeats (hs.supp_d b)
        (fun y => (hl.d b y).sub (.const 1)) q).add (.const 1)

variable {q : AsymptoticVector3}

public lemma tube_expanded (hq : q ∈ tube (4 / 5)) : tube (17 / 20) ∈ 𝓝 q :=
  tube_nhds (by norm_num) hq

namespace Along

variable (h : p.Along e e') (hs : s.Fit e δ)
include h hs

/-! ## Displacement derivative and impulse curl -/

lemma jac_x (b : Bool) (hq : q ∈ tube (4 / 5)) :
    jacobianWithin univ ((s.w.carried p).x b) (p.E q) =
    ((jacobianWithin univ p.E (s.w.X b q) - jacobianWithin univ p.E q) +
      jacobianWithin univ p.E (s.w.X b q) * jacobianWithin univ (s.w.x b) q) *
      (jacobianWithin univ p.E q)⁻¹ := by
  have dX : DifferentiableAt 𝓡 (s.w.X b) q :=
    ((hs.state.X_regular b).regAt univ_mem).diff
  have dx' : DifferentiableAt 𝓡 ((s.w.carried p).x b) (p.E q) :=
    ((h.bx hs b).reg.regAt univ_mem).diff
  have he : (s.w.carried p).x b ∘ p.E =ᶠ[𝓝 q] (p.E ∘ s.w.X b) - ⇑p.E :=
    mem_of_superset (tube_expanded hq) fun _ hr => hs.state.carried_x_at h.ok b hr
  have dE := h.ok.diff
  have k := jacobianWithin_congr he
  rw [jacobianWithin_comp dx' (dE _), jacobianWithin_sub ((dE _).comp q dX) (dE _),
    jacobianWithin_comp (dE _) dX, hs.state.X_jac, mul_add, mul_one, add_sub_right_comm] at k
  rw [← k, mul_assoc, Matrix.mul_nonsing_inv _ (h.ok.unit_det q), mul_one]

lemma curl_N (b : Bool) (hq : q ∈ tube (4 / 5)) :
    jacobianWithin univ p.E q *ᵥ ccurl univ (s.w.N b) q =
    (jacobianWithin univ p.E q).det • ccurl univ ((s.w.carried p).N b) (p.E q) := by
  have he : s.w.N b =ᶠ[𝓝 q]
      fun r => (jacobianWithin univ p.E r)ᵀ *ᵥ (s.w.carried p).N b (p.E r) := by
    filter_upwards [tube_expanded hq] with r hr
    rw [hs.state.carried_N_at h.ok b hr, Matrix.mulVec_mulVec, h.ok.cov_left, Matrix.one_mulVec]
  rw [ccurl_congr he, ccurl_pull (h.ok.good.reg.regAt univ_mem)
    ((h.bN hs.state b).reg.regAt univ_mem), Matrix.mulVec_mulVec, Matrix.mul_adjugate,
    Matrix.smul_mulVec, Matrix.one_mulVec]

lemma curl_le {b D} (hd : 0 ≤ D)
    (hc : ∀ q, ‖ccurl univ (s.w.N b) q‖ ≤ D * p.factor)
    (hz : ∀ q, ‖ccurl univ (s.w.N b) q 2‖ ≤ D * p.factor⁻¹ ^ 2)
    (x) :
    ‖ccurl univ ((s.w.carried p).N b) x‖ ≤ D := by
  by_cases hx : x ∈ Fold.Sat p.E (tube (4 / 5))
  · obtain ⟨q, hq, e⟩ := hx
    rw [← (h.bN hs.state b).ccurl.repeats.on_same e,
      ← one_mul ‖_‖, ← h.ok.norm_det q, ← norm_smul, ← h.curl_N hs b hq]
    exact (h.ok.jac_bound _ _).trans (by trop [hd, hc q, hz q, h.ok.factor_pos])
  · rw [State.carried_N, ccurl_congr
      (h.ok.off (p.wrap_supp (hs.state.supp_N b)) hx), ccurl_const, norm_zero]
    exact hd

lemma dx_le {b D} (hd : 0 ≤ D)
    (hj : ∀ q, ‖jacobianWithin univ (s.w.x b) q‖ ≤ D)
    (hr : ∀ q, ‖jacobianWithin univ (s.w.x b) q 2‖ ≤ D * p.factor⁻¹ ^ 3)
    (hz : ∀ q, ‖s.w.x b q 2‖ ≤ D * p.factor⁻¹ ^ 2)
    (x) :
    ‖jacobianWithin univ ((s.w.carried p).x b) x‖ ≤ D := by
  by_cases hx : x ∈ Fold.Sat p.E (tube (4 / 5))
  · obtain ⟨q, hq, e⟩ := hx
    rw [← (h.bx hs b).cjac.repeats.on_same e, h.jac_x hs b hq]
    apply norm_matrix_le_iff_asymptoticUnitVec.mpr
    intro j
    let v := (jacobianWithin univ p.E q)⁻¹ *ᵥ asymptoticUnitVec j
    have c := h.ok.inv_col _ (norm_asymptoticUnitVec j).le
    have hv : ‖v‖ ≤ p.factor := c.1.bound q
    have hvz : ‖v 2‖ ≤ p.factor⁻¹ ^ 2 := c.2 q
    have hp := h.ok.factor_pos
    rw [← Matrix.mulVec_mulVec, Matrix.add_mulVec, ← Matrix.mulVec_mulVec]
    refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le ?_ ?_)
    · refine (h.ok.jac_diff _ _ v).trans ?_
      rw [State.X, Pi.add_apply, add_sub_cancel_left]
      trop [hd, hp, hvz, hz q]
    · let A := jacobianWithin univ (s.w.x b) q
      refine (h.ok.jac_bound _ (A *ᵥ v)).trans (max_le ?_ ?_)
      · have w : ‖A‖ ≤ D := hj q
        trop [hd, hp, hv, w, norm_mulVec_le A v]
      · have w : ‖A 2‖ ≤ D * p.factor⁻¹ ^ 3 := hr q
        have hw : ‖(A *ᵥ v) 2‖ ≤ ‖A 2‖ * ‖v‖ := norm_dotProduct_le (A 2) v
        trop
  · rw [State.carried_x, jacobianWithin_congr
      (h.ok.off (p.bend_supp (hs.state.supp_x b)) hx), jacobianWithin_const_univ, norm_zero]
    exact hd

/-- Cruder form without parameter shrinking. -/
public lemma carried_good : (s.w.carried p).Good e' true := by
  have hlo := h.ok.ge
  have hhi := h.ok.le
  have hd := hs.pos
  have hds := hs.small
  refine (h.state hs fun b => ?_).good_big (fun b => ?_)
  · rw [h.L_eq]
    exact h.dx_le hs (by trop) (fun q => (hs.dx b q).trans (by trop))
      (fun q => (norm_le_pi_norm (fun j => jacobianWithin univ (s.w.x b) q j) _).trans
        ((hs.dx b q).trans (by trop)))
      (fun q => (norm_le_pi_norm _ _).trans ((hs.x b q).trans (by trop)))
  · rw [h.L_eq]
    exact h.curl_le hs (by trop) (fun q => (hs.curl b q).trans (by trop))
      (fun q => (norm_le_pi_norm _ _).trans ((hs.curl b q).trans (by trop)))

end Along

/-- Conditions on the input after squeezing parameter. -/
structure Prepared (e : EvalParams) (δ : ℝ) (p : Pass) (s : Spool) : Prop where
  x b q : ‖s.w.x b q‖ ≤ (e.L⁻¹ ^ 32 * δ ^ 2) * p.factor⁻¹ ^ 2
  z b q : ‖s.w.x b q 2‖ ≤ (e.L⁻¹ ^ 32 * δ ^ 2) * p.factor⁻¹ ^ 4
  dx b q : ‖jacobianWithin univ (s.w.x b) q‖ ≤ (e.L⁻¹ ^ 32 * δ) * p.factor⁻¹ ^ 2
  dz b q : ‖jacobianWithin univ (s.w.x b) q 2‖ ≤ (e.L⁻¹ ^ 32 * δ) * p.factor⁻¹ ^ 4
  nh b q : ‖hor (s.w.N b q)‖ ≤ (e.L⁻¹ ^ 48 * δ ^ 2) * p.factor⁻¹ ^ 4
  cz b q : ‖ccurl univ (s.w.N b) q 2‖ ≤ (e.L⁻¹ ^ 48 * δ) * p.factor⁻¹ ^ 4
  a b q : ‖s.F.a b q‖ ≤ (e.L⁻¹ ^ 64 * e.R⁻¹ ^ 3) * p.factor⁻¹ ^ 2

/-- With `Prepared` the derivative and curl estimates give the required
bounds at the child, even on the tighter amplitude budgets there. -/
lemma Along.fit (h : p.Along e e') (hs : s.Fit e δ)
    (k : p.Prepared e δ s) :
    (s.carried p).Fit e' (δ * p.factor⁻¹) := by
  have hp := h.ok.ge
  have hL := e.L_pos
  have hd := hs.pos
  have hds := hs.small
  refine {
    pos := by trop
    small := by trop
    floor := by rw [h.R_eq]; trop [hs.floor, e.R_pos, hp]
    state := (h.carried_good hs).ok
    force := h.force hs
    x := fun b => ?_
    dx := fun b => ?_
    N := fun b => ?_
    curl := fun b => ?_
    tiny := fun b q => ?_
    supp_N := fun b => by
      change InTube ((s.w.carried p).N b) _
      rw [State.carried_N]
      exact h.ok.load_inTube _
    supp_a := fun b => h.ok.load_inTube (fun q => p.h * s.F.a b q)
    supp_W := fun b => h.ok.load_inTube (s.F.W b)
    supp_d := h.ok.supp_d s.F
    safe := fun b y => (p.safety hs b y).2.2
    transverse := fun b y => (p.safety hs b y).1
  }
  · rw [h.L_eq, show (s.carried p).w = s.w.carried p from rfl, State.carried_x]
    exact p.load_le fun q => (h.ok.bend_bound _ _).trans (by
      have hx := k.x b q
      have hz := k.z b q
      trop)
  · rw [h.L_eq]
    exact h.dx_le hs (by trop) (fun q => (k.dx b q).trans (by trop))
      (fun q => (k.dz b q).trans (by trop))
      (fun q => (k.z b q).trans (by trop))
  · rw [h.L_eq, show (s.carried p).w = s.w.carried p from rfl, State.carried_N]
    refine p.load_le fun q => (h.ok.cov_bound _ _).trans ?_
    have hn := hs.N b q
    have hh := k.nh b q
    trop
  · rw [h.L_eq]
    exact h.curl_le hs (by trop) (fun q => (hs.curl b q).trans (by trop))
      (fun q => (k.cz b q).trans (by trop))
  · rw [h.L_eq, h.R_eq]
    change ‖p.load (fun q => p.h * s.F.a b q) q‖ ≤ _
    refine p.load_le (fun x => ?_) q
    rw [norm_mul, p.norm_h]
    trop [k.a b x, hp, hL, e.R_pos]

end Pass

/-! ## Using planar cancellation -/

namespace Spool

private lemma Plot.comp {f : 𝓡 → Spool} (h : Plot f) {g : 𝓡 → 𝓡} (hg : Disc g)
    (hb : ∀ z, ‖z‖ < 1 → ‖g z‖ < 1) :
    Plot (fun z => f (g z)) :=
  ⟨fun b p => (h.1 b p).compose_open hg hb, {
    a := fun b p => (h.2.a b p).compose_open hg hb
    W := fun b p => (h.2.W b p).compose_open hg hb
    d := fun b p => (h.2.d b p).compose_open hg hb }⟩

/-- Double zero at the parameter origin. -/
structure Double (f : 𝓡 → 𝓡) : Prop where
  disc : Disc f
  zero : f 0 = 0
  dot : deriv f 0 = 0

namespace Double

variable {f g : 𝓡 → 𝓡}

lemma trivial : Double (fun _ => 0) := ⟨.const _, rfl, deriv_const ..⟩

lemma dcoeff_eq (hf : Double f) : dcoeff f 1 = 0 := by rw [dcoeff_one, hf.dot]

lemma sub (hf : Double f) (hg : Double g) : Double (fun z => f z - g z) := by
  have d := hf.disc.sub hg.disc
  refine ⟨d, by rw [hf.zero, hg.zero, sub_zero], ?_⟩
  simpa only [sub_add_cancel, dcoeff_one, hf.dot, hg.dot, add_zero] using
    (d.dcoeff_add hg.disc 1).symm

lemma rescale (hf : Double f) (c : 𝓡) {a : 𝓡}
    (h : ∀ z, ‖z‖ < 1 → ‖a * z‖ < 1) : Double (fun z => c * f (a * z)) :=
  ⟨(Disc.const _).mul (hf.disc.compose_open ((Disc.const a).mul Disc.id) h),
    by rw [mul_zero, hf.zero, mul_zero],
    by rw [deriv_const_mul_field, deriv_comp_mul_left, mul_zero, hf.dot, smul_zero, mul_zero]⟩

/-- Double zeros persist under spatial differentiation because
it commutes with taking Taylor coefficients in the parameter. -/
lemma spatial {F : 𝓡 → AsymptoticVector3 → AsymptoticVector3} {r M i}
    (hb : ∀ z, ‖z‖ < 1 → Band r (F z) M)
    (hd : ∀ q, Disc (fun z => F z q))
    (h : ∀ q, Double (fun z => F z q i)) (d q) :
    Double (fun z => dirDerivWithin univ d (F z) q i) := by
  have e z (hz : ‖z‖ < 1) : dirDerivWithin univ d
    (fun q => F z q i) q = dirDerivWithin univ d (F z) q i :=
    ((hb z hz).reg.regAt univ_mem).cdr.dirDerivWithin_apply i d
  refine ⟨(Band.disc_dirDerivWithin hb hd d q).apply i, ?_, ?_⟩
  · have w : (fun q => F 0 q i) = fun _ => 0 := funext fun x => (h x).zero
    rw [← e 0 (by simp), w, dirDerivWithin_const]
  · have w : (fun q => dcoeff (fun z => F z q i) 1) = fun _ => 0 :=
      funext fun x => (h x).dcoeff_eq
    rw [← dcoeff_one, ← dcoeff_congr e,
      ← Band.dirDerivWithin_dcoeff (fun _ hz => (hb _ hz).apply i) (fun q => (hd q).apply i),
      w, dirDerivWithin_const]

end Double
end Spool

namespace Pass.OK

open Spool

variable (hp : p.OK e)
include hp

public lemma shrink {z : 𝓡} (hz : ‖z‖ < 1) : ‖p.squeeze * z‖ < 1 := by
  rw [norm_mul]
  exact (mul_le_of_le_one_left (norm_nonneg _) hp.squeeze_le).trans_lt hz

/-- One zero at the disc center yields factor⁻². -/
lemma gain {X : Type} [NormedAddCommGroup X] [NormedSpace 𝓡 X]
    [IsUltrametricDist X] [CompleteSpace X]
    {f : 𝓡 → X} {M z} (hz : ‖z‖ < 1) (hf : Disc f)
    (hb : ∀ z, ‖z‖ < 1 → ‖f z‖ ≤ M) (h0 : f 0 = 0) :
    ‖f (p.squeeze * z)‖ ≤ M * p.factor⁻¹ ^ 2 := by
  have b := hf.bdisc hb
  have k := b.norm_sub_le (hp.shrink hz) (y := 0) (by simp)
  rw [h0, sub_zero, sub_zero, norm_mul, p.norm_squeeze] at k
  refine k.trans ?_
  trop [hp.ge, b.nonneg, hz]

/-- A double zero yields factor⁻⁴. -/
lemma gain2 {f : 𝓡 → 𝓡} {M z} (hz : ‖z‖ < 1) (hf : Double f)
    (hb : ∀ z, ‖z‖ < 1 → ‖f z‖ ≤ M) :
    ‖f (p.squeeze * z)‖ ≤ M * p.factor⁻¹ ^ 4 := by
  have b := hf.disc.bdisc hb
  have k := b.norm_sub_sub_deriv_le (hp.shrink hz) (y := 0) (by simp)
  rw [hf.zero, hf.dot, smul_zero, sub_zero, sub_zero, sub_zero,
    norm_mul, p.norm_squeeze] at k
  refine k.trans ?_
  trop [hp.ge, b.nonneg, hz]

omit hp in
lemma hor_bound {v : AsymptoticVector3} {M : ℝ} (h : ∀ i : Fin 3, i ≠ 2 → ‖v i‖ ≤ M) :
    ‖hor v‖ ≤ M := by
  refine (pi_norm_le_iff_of_nonempty _).mpr fun i => ?_
  fin_cases i
  · exact h 0 (by decide)
  · exact h 1 (by decide)

end Pass.OK

namespace Spool.Launch

variable {f : 𝓡 → Spool} (h : Launch e δ f)
include h

lemma double_z (b q) : Double (fun z => (f z).w.x b q 2) :=
  ⟨(h.plot.1.x b q).apply _, h.planar.zero.1 _ _, h.planar.tangent ⟨b, q, .x, 2⟩ rfl⟩

lemma double_N (b q) {i} (hi : i ≠ 2) : Double (fun z => (f z).w.N b q i) :=
  ⟨(h.plot.1.N b q).apply _, h.planar.zero.2 _ _ _ hi, h.planar.tangent ⟨b, q, .n, i⟩ hi⟩

lemma prepared (hp : p.OK e) {z} (hz : ‖z‖ < 1) :
    p.Prepared e δ (f (p.squeeze * z)) := by
  have bx b (z : 𝓡) (k : ‖z‖ < 1) := (h.fit k).state.bx b
  constructor
  · exact fun b q => hp.gain hz (h.plot.1.x b q)
      (fun _ k => (h.fit k).x b q) (by rw [h.planar.x]; rfl)
  · exact fun b q => hp.gain2 hz (h.double_z b q)
      (fun _ k => (norm_le_pi_norm _ _).trans ((h.fit k).x b q))
  · exact fun b q => hp.gain hz (Band.disc_jacobianWithin (bx b) (h.plot.1.x b) q)
      (fun _ k => (h.fit k).dx b q) (by rw [h.planar.x]; exact jacobianWithin_const_univ _)
  · intro b q
    exact (pi_norm_le_iff_of_nonempty _).mpr fun j =>
      hp.gain2 hz (.spatial (bx b) (h.plot.1.x b) (h.double_z b) _ _)
        (fun _ k => (Matrix.norm_entry_le_entrywise_sup_norm _ (i := 2) (j := j)).trans
          ((h.fit k).dx b q))
  · exact fun b q => Pass.OK.hor_bound fun _ hi =>
      hp.gain2 hz (h.double_N b q hi)
        (fun _ k => (norm_le_pi_norm _ _).trans ((h.fit k).N b q))
  · intro b q
    refine hp.gain2 hz (f := fun z => ccurl univ ((f z).w.N b) q 2) ?_
      (fun _ k => (norm_le_pi_norm _ _).trans ((h.fit k).curl b q))
    have sp (i : Fin 3) (hi : i ≠ 2) :=
      Double.spatial (fun _ k => (h.fit k).state.bN b) (h.plot.1.N b)
        (fun q => h.double_N b q hi)
    exact (sp 1 (by decide) (asymptoticUnitVec 0) q).sub (sp 0 (by decide) (asymptoticUnitVec 1) q)
  · exact fun b q => hp.gain hz (h.plot.2.a b q)
      (fun _ k => (h.fit k).tiny b q) (by rw [h.stress]; rfl)

/-! ## Preservation on launches -/

lemma carried_zero_x (p : Pass) : ((f 0).carried p).w.x = 0 := by
  funext b y
  change ((f 0).w.carried p).x b y = 0
  rw [State.carried_x]
  rcases p.sample y with e | ⟨q, e⟩
  · exact e _
  · rw [e, Pass.bend, h.planar.x, Pi.zero_apply, Pi.zero_apply, add_zero, sub_self]

lemma planar_carried (hp : p.OK e) :
    Planar (fun z => (f (p.squeeze * z)).carried p) := by
  let g := fun z => ((f (p.squeeze * z)).carried p).w
  have gx (b y) : Double (fun z => (g z).x b y 2) := by
    change Double (fun z => ((f (p.squeeze * z)).w.carried p).x b y 2)
    rcases p.sample y with m | ⟨q, m⟩
    · simp only [State.carried_x, m]
      exact .trivial
    · simp only [State.carried_x, m, Pass.bend_formula, mk3_two]
      exact (h.double_z b q).rescale _ (fun _ => hp.shrink)
  have gn (b y i) (hi : i ≠ 2) : Double (fun z => (g z).N b y i) := by
    change Double (fun z => ((f (p.squeeze * z)).w.carried p).N b y i)
    rcases p.sample y with m | ⟨q, m⟩
    · simp only [State.carried_N, m]
      exact .trivial
    · simp only [State.carried_N, m, Pass.wrap, hp.cov_hor _ _ hi]
      exact (h.double_N b q hi).rescale _ (fun _ => hp.shrink)
  refine ⟨by simpa only [mul_zero] using h.carried_zero_x p,
    ⟨fun b y => (gx b y).zero, fun b y i hi => (gn b y i hi).zero⟩, ?_⟩
  rintro ⟨b, y, _ | _, i⟩ hi
  · change i = 2 at hi
    subst i
    exact (gx b y).dot
  · exact (gn b y i hi).dot

/-- A launch descends through the fold, after tension rescaling.
The leaf condition travels along the pushed foliation. -/
public lemma carried (hp : p.Along e e') :
    Launch e' (δ * p.factor⁻¹) (fun z => (f (p.squeeze * z)).carried p) where
  plot := (h.plot.carried (fun _ => h.fit) hp.ok).comp
    ((Disc.const p.squeeze).mul Disc.id) (fun _ => hp.ok.shrink)
  fit hz := hp.fit (h.fit (hp.ok.shrink hz)) (h.prepared hp.ok hz)
  planar := h.planar_carried hp.ok
  stress := by
    funext b y
    change p.load (fun q => p.h * (f (p.squeeze * 0)).F.a b q) y = 0
    rcases p.sample y with m | ⟨q, m⟩
    · exact m _
    · rw [m, mul_zero, h.stress, Pi.zero_apply, Pi.zero_apply, mul_zero]
  leaf := by
    obtain ⟨T, ht, w⟩ := h.leaf
    obtain ⟨U, hu, k⟩ := hp.ok.leafy (δ := δ) ht
    exact ⟨U, hu, fun _ hz =>
      k _ (h.fit (hp.ok.shrink hz)) (w _ (hp.ok.shrink hz))⟩

end Spool.Launch

end VorticityPreparation.LaunchDepth

end OAI.MathematicalPhysics.NavierStokes
