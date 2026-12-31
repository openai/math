module

public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.ChamberPackets.Ball
public import OAI.Analysis.VectorCalculus.Adjugate
public import OAI.Analysis.VectorCalculus.DifferentialOperators
import OAI.Analysis.NormEstimates.Absorption
import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.ChamberPackets.Moves

/-!
# Algebra of the soft ball

Algebraic operations. The re-entry lemma `Packet.enter` and bilinear lemma `Ball.bilin_le`
are primary. No slot loss.

* A packet representing a field through the `s` core
  helps it re-enter even if the probe degree has overshot the cutoff a bit,
  since the high part can be discarded as *bad*.
* Products can thus overshoot the probe cutoff during the calculation.
  To combine packets of charged degrees `a`, `b`, take output
  degree `a+b+1`, so the QC inflations multiply; and the extra
  discount costs little.

Derivative rules assuming the Jacobian tariff `c.Jac`.

* `Ball.fderiv` Wording as for `Strong.fderiv`: lose an order,
  pay a tariff times V, no slot loss.
* `Ball.advect` A better estimate **without V** for advection
  along vectors horizontal in the flat chart
  and supported in the core.
  Use a tiny slot weakening to release V from the bad error.
  The improvement on core packets is by horizontal interpolation.
  Exterior terms die in the estimate for `Ball.advect`.

For both estimates one needs the chart calculus: a pushed derivative
through the core transforms **exactly** by the chain rule, with
Jacobian in the ball. This works directly for a single global chart on the core.

We also include ball operations for vector calculus and scalar
reciprocal of a small perturbation of one.
-/

open OAI.Analysis.Calculus.RightDerivative OAI.Analysis.NormEstimates
open OAI.Analysis.VectorCalculus

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section

open Filter Set
open scoped ContDiff Topology

namespace PressureFeedback.ChamberPackets
open scoped FastNormed FastVector FastPacket

variable {p : CostBounds} [p.Ready] {c : Camera p} {s : Slot}

variable {E F : Type}
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

variable {k : ℕ} {f g : ℝ → R3 → E} {A B : ℝ}
variable [CompleteSpace E] [CompleteSpace F]

/-! ## Entering the ball -/

/-- If a Ball field is changed away from the core, only Strong needs
to be checked again. -/
theorem Ball.patch (hf : Ball c k s f A) (hg : Strong p k g B)
    (hc : c.Ok) (hs : s.Ok) (hk : k ≤ 400)
    (he : ∀ x ∈ s.core c, ∀ᶠ y in 𝓝 x, ∀ t, g t (c.e y) = f t (c.e y)) :
    Ball c k s g (B + p.a 880.12 * A) := by
  have hx : Ball c k s (g - f) (B + p.a 880.11 * A) := by
    refine ext (hg.sub (hf.strong hc hs hk)) fun x hx => hc.nearby (hc.C.mono hs.core_level.2 hx) ?_
    filter_upwards [he x hx] with y hy t using sub_eq_zero.mpr (hy _)
  refine ((hx.add' hf).congr (by simp)).weaken ?_
  rw [add_assoc]
  exact add_le_add le_rfl (by spend [hf.nonneg])

namespace Packet

variable {u : ℝ → World → E} {N : ℕ} {a : ℝ}

/-- Push a packet to wall labels, allowing a larger probe degree.
After clipping we have a core atom; pushed tail enters as bad. -/
theorem enter_core
    (hu : Packet c k (c.w s.tier) N u (s.discount a * B) (p.infl a * B))
    (hc : c.Ok) (hs : s.Ok) (hk : k ≤ 400) (hN : N ≤ 1000 * p.M) (ha : 0 ≤ a)
    (hl : ∀ t, Lives (u t) (c.C 200)) (hz : ∀ t, Zoned (u t) (s.wide c)) :
    Ball c k s (fun t => c.push (slice (u t) 0)) (p.a 701 * B) := by
  let v t := ChamberPackets.lowPass p.M (u t)
  have hc₁ : Ball c k s (fun t => c.push (slice (v t) 0)) (p.S ^ 2 * B) :=
    .core a ha ((hu.lowPass (hc.weights.law _) _).weaken (hc.weights.law _)
      (by spend [hu.cash]) (by spend [hu.cash]))
      (fun t => (hl t).lowPass _) (fun t => (hz t).lowPass _)
  have hc₂ : Ball c k s (fun t => c.push (slice (u t - v t) 0)) B := by
    have ht := (hu.raise hN).tail p.V_pos (hc.weights.law _)
      (by omega) (by spend []) (fun _ _ _ hm => hc.weights.high _ _ _ hm) 0
    refine .bad ((ht.push hc.toChartOk hk).weaken ?_)
    push_cast
    spend [hs.le_eps p, hu.cash, s.discount_le_one ha]
  exact ((hc₂.add hc₁).weaken (by spend [hu.cash])).congr (by simp [Camera.push, slice, smul_sub])

/-- Field represented by a packet around the core has ball price
controlled by the packet plus the field's own raw E price.
Mask the packet to this region, push via `enter_core`, and patch. -/
theorem enter
    (hu : Packet c k (c.w s.tier) N u (s.discount a * B) (p.infl a * B))
    (hf : Strong p k f A)
    (hc : c.Ok) (hs : s.Ok) (hk : k ≤ 400) (hN : N ≤ 1000 * p.M) (ha : 0 ≤ a)
    (hz : ∀ t, Zoned (u t) (s.wide c))
    (he : ∀ x ∈ s.core c, ∀ᶠ y in 𝓝 x, ∀ t, f t (c.e y) = u t (y, 0)) :
    Ball c k s f (A + p.a 880.13 * B) := by
  have h := hu.mask hc.C hs.core_level (hc.weights.law _) hk hN
  rw [mul_left_comm _ (s.discount a), mul_left_comm _ (p.infl a)] at h
  have hl := (hc.C.lives hs.core_level).mono (hc.C.mono (hs.past p))
  have h' := h.enter_core hc hs hk hN ha (fun _ => hl.smul _) (fun t => (hz t).mask _)
  refine (h'.patch hf hc hs hk ?_).weaken (add_le_add le_rfl (by spend [hu.cash]))
  intro x hx
  filter_upwards [he x hx, hc.C.one hs.core_level hx, hs.buffer hc.toFlatOk hx] with y hy h1 h2 t
  rw [hy, hc.push_e _ (hc.C.mono (by norm_num) h2)]
  simp only [slice, h1, one_smul]

theorem enter_push
    (hu : Packet c k (c.w s.tier) N u (s.discount a * B) (p.infl a * B))
    (hc : c.Ok) (hs : s.Ok) (hk : k ≤ 400) (hN : N ≤ 1000 * p.M) (ha : 0 ≤ a)
    (hz : ∀ t, Zoned (u t) (s.wide c)) :
    Ball c k s (fun t => c.push (slice (u t) 0)) (p.a 880.14 * B) := by
  refine (hu.enter (hu.bank hc hk (hc.weights.law _) hN 0) hc hs hk hN ha hz ?_).weaken
    (by spend [hu.cash, s.discount_le_one ha])
  intro x hx
  filter_upwards [hs.buffer hc.toFlatOk hx] with y hy t
  exact hc.push_e _ (hc.C.mono (by norm_num) hy)

omit [CompleteSpace E] in
/-- Basic way to obtain a degree budget: QC price equals the main price. -/
theorem degree_zero
    (hu : Packet c k (c.w s.tier) N u B B) (hc : c.Ok) :
    Packet c k (c.w s.tier) N u (s.discount 0 * B) (p.infl 0 * B) :=
  hu.weaken (hc.weights.law _) (by simp) (by spend [p.one_le_infl (le_refl 0), hu.nonneg])

theorem static_push {u : R3 → E} (hu : Ultra c k (blank u) A)
    (hc : c.Ok) (hs : s.Ok) (hk : k ≤ 400) :
    Ball c k s (fun _ => c.push u) (p.a 880.14 * A) :=
  ((static_blank (N := 0) (hc.weights.law _) hu).degree_zero hc).enter_push hc hs hk
    (Nat.zero_le _) le_rfl (fun _ => zoned_blank _)

end Packet

theorem Ball.param (hc : c.Ok) (hs : s.Ok) (hk : k ≤ 400)
    {u : ℝ → E} (hu : ContinuousOnR u univ) (ha : ∀ t, ‖u t‖ ≤ A) :
    Ball c k s (fun t _ => u t) (p.a 880.14 * A) := by
  have h : Strong p k (fun t (_ : R3) => u t) A := .param hu ha
  have hp := Packet.of_blank (c := c) (N := 0) (hc.weights.law s.tier) h
    (fun _ => (Ultra.const _).weaken (ha _))
  exact ((hp.degree_zero hc).enter h hc hs hk (Nat.zero_le _) le_rfl
    (fun _ => zoned_blank _) (fun _ _ => Eventually.of_forall fun _ _ => rfl)).weaken
    (by spend [h.nonneg])

theorem PlusBall.param (hc : c.Ok) (hs : s.Ok) (hk : k + 1 ≤ 400)
    {u : ℝ → E} (hu : ContinuousOnR u univ) (ha : ∀ t, ‖u t‖ ≤ A) :
    PlusBall c k s (fun t _ => u t) (p.a 880.14 * A) := by
  have h := Ball.param hc hs hk hu ha
  exact ⟨h, (Ball.zero' h.nonneg).congr (by simp)⟩

theorem Ball.const (hc : c.Ok) (hs : s.Ok) (hk : k ≤ 400) (v : E) :
    Ball c k s (fun _ _ => v) (p.a 880.14 * ‖v‖) :=
  .param hc hs hk (continuousOnR_of_continuousOn continuousOn_const) (fun _ => le_rfl)

theorem PlusBall.const (hc : c.Ok) (hs : s.Ok) (hk : k + 1 ≤ 400) (v : E) :
    PlusBall c k s (fun _ _ => v) (p.a 880.14 * ‖v‖) :=
  .param hc hs hk (continuousOnR_of_continuousOn continuousOn_const) (fun _ => le_rfl)

/-! ## Bilinear operations -/

section

variable {G : Type} [NormedAddCommGroup G] [NormedSpace ℝ G] [CompleteSpace G]

namespace Ball

/-- Bilinear tariff on a fixed slot. -/
theorem bilin_le {g : ℝ → R3 → F} (L : E →L[ℝ] F →L[ℝ] G)
    (hf : Ball c k s f A) (hg : Ball c k s g B)
    (hc : c.Ok) (hs : s.Ok) (hk : k ≤ 400) {r} (hr : ‖L‖ ≤ r) :
    Ball c k s (fun t x => L (f t x) (g t x)) (p.a 880.15 * r * (A * B)) := by
  have hR := (norm_nonneg _).trans hr
  -- Any bad or exterior factor forces the product into the same type,
  -- just using strong control of the other. Thus the main case is core/core.
  induction hf with
  | bad hf =>
    exact .bad ((hf.bilin L (hg.strong hc hs hk)).weaken (by spend [hf.cash, hg.nonneg, hr]))
  | ext hf hv =>
    refine .ext ((hf.bilin L (hg.strong hc hs hk)).weaken (by spend [hf.nonneg, hg.nonneg, hr]))
      fun x hx => ?_
    filter_upwards [hv x hx] with y hy t using by simp [hy]
  | add _ _ ih ih' =>
    rw [add_mul, mul_add]
    exact (ih.add ih').congr (by simp)
  | @core u A a ha hu lu zu =>
    have h := (core a ha hu lu zu).strong hc hs hk
    induction hg with
    | bad hg =>
      exact .bad ((h.bilin L hg).weaken (by spend [hu.cash, hg.cash, hr]))
    | ext hg hv =>
      refine .ext ((h.bilin L hg).weaken (by spend [hu.cash, hg.nonneg, hr])) fun x hx => ?_
      filter_upwards [hv x hx] with y hy t using by simp [hy]
    | add _ _ ih ih' =>
      rw [mul_add, mul_add]
      exact (ih.add ih').congr (by simp)
    | @core v B b hb hv _ zv =>
      -- Multiply as packets at degree a+b+1 with a doubled probe cutoff;
      -- then clip and return without changing slot.
      let C := p.S ^ 502 * r * (A * B)
      have hp : Packet c k (c.w s.tier) (p.M + p.M) (fun t x => L (u t x) (v t x))
          (s.discount (a + b + 1) * C) (p.infl (a + b + 1) * C) := by
        refine (hu.bilin_le L hv (hc.weights.law _) (by omega) (by omega) hr).weaken
          (hc.weights.law _) ?_ ?_
        · spend [hR, hu.cash, hv.cash, s.discount_add a b, s.discount_step (a + b)]
        · spend [hR, hu.cash, hv.cash, p.infl_mul a b]
      have h₂ := hp.enter_core hc hs hk (by omega) (by positivity)
        (fun t => (lu t).bilin L _) (fun t => (zu t).bilin L (zv t))
      refine (h₂.weaken (by spend [hu.cash, hv.cash, hR])).congr fun t x => ?_
      exact (congrFun (hc.push_bilin L _
        (((lu t).support 0).trans (hc.C.mono (by norm_num)))) x).symm

theorem bilin_one {g : ℝ → R3 → F} (L : E →L[ℝ] F →L[ℝ] G)
    (hf : Ball c k s f A) (hg : Ball c k s g B)
    (hc : c.Ok) (hs : s.Ok) (hk : k ≤ 400) (hr : ‖L‖ ≤ 1) :
    Ball c k s (fun t x => L (f t x) (g t x)) (p.a 880.15 * (A * B)) := by
  simpa only [mul_one] using hf.bilin_le L hg hc hs hk hr

open ContinuousLinearMap

theorem smul {u : ℝ → R3 → ℝ}
    (hu : Ball c k s u A) (hf : Ball c k s f B)
    (hc : c.Ok) (hs : s.Ok) (hk : k ≤ 400) :
    Ball c k s (fun t x => u t x • f t x) (p.a 880.15 * (A * B)) :=
  hu.bilin_one (lsmul ℝ ℝ) hf hc hs hk opNorm_lsmul_le

theorem mul {f g : ℝ → R3 → ℝ}
    (hf : Ball c k s f A) (hg : Ball c k s g B)
    (hc : c.Ok) (hs : s.Ok) (hk : k ≤ 400) :
    Ball c k s (f * g) (p.a 880.15 * (A * B)) :=
  hf.smul hg hc hs hk

theorem clm {g : ℝ → R3 → E →L[ℝ] F}
    (hg : Ball c k s g A) (hf : Ball c k s f B)
    (hc : c.Ok) (hs : s.Ok) (hk : k ≤ 400) :
    Ball c k s (fun t x => g t x (f t x)) (p.a 880.15 * (A * B)) :=
  hg.bilin_one (ContinuousLinearMap.id ℝ (E →L[ℝ] F)) hf hc hs hk norm_id_le

omit [CompleteSpace E] in
theorem clm_comp {f : ℝ → R3 → F →L[ℝ] G} {g : ℝ → R3 → E →L[ℝ] F}
    (hf : Ball c k s f A) (hg : Ball c k s g B)
    (hc : c.Ok) (hs : s.Ok) (hk : k ≤ 400) :
    Ball c k s (fun t x => (f t x).comp (g t x)) (p.a 880.15 * (A * B)) :=
  hf.bilin_one (compL ℝ E F G) hg hc hs hk (norm_compL_le ..)

end Ball

namespace PlusBall

theorem bilin_le {g : ℝ → R3 → F} (L : E →L[ℝ] F →L[ℝ] G)
    (hf : PlusBall c k s f A) (hg : PlusBall c k s g B)
    (hc : c.Ok) (hs : s.Ok) (hk : k + 1 ≤ 400) {r} (hr : ‖L‖ ≤ r) :
    PlusBall c k s (fun t x => L (f t x) (g t x)) (p.a 880.16 * r * (A * B)) := by
  have ha := hf.nonneg
  have hb := hg.nonneg
  have hL := (norm_nonneg _).trans hr
  constructor
  · exact (hf.scaled.bilin_le L hg.scaled hc hs hk hr).weaken (by spend [ha, hb, hL])
  have hk' : k ≤ 400 := by omega
  have h₁ := hf.ball.bilin_le _ hg.grad hc hs hk' ((L.norm_precompR_le R3).trans hr)
  have h₂ := hf.grad.bilin_le _ hg.ball hc hs hk' ((L.norm_precompL_le R3).trans hr)
  exact ((h₁.add h₂).weaken (by spend [ha, hb, hL])).congr fun t x =>
    L.fderiv_of_bilinear (hf.diff hc t x) (hg.diff hc t x)

theorem bilin_one {g : ℝ → R3 → F} (L : E →L[ℝ] F →L[ℝ] G)
    (hf : PlusBall c k s f A) (hg : PlusBall c k s g B)
    (hc : c.Ok) (hs : s.Ok) (hk : k + 1 ≤ 400) (hr : ‖L‖ ≤ 1) :
    PlusBall c k s (fun t x => L (f t x) (g t x)) (p.a 880.16 * (A * B)) := by
  simpa only [mul_one] using hf.bilin_le L hg hc hs hk hr

open ContinuousLinearMap

theorem smul {u : ℝ → R3 → ℝ}
    (hu : PlusBall c k s u A) (hf : PlusBall c k s f B)
    (hc : c.Ok) (hs : s.Ok) (hk : k + 1 ≤ 400) :
    PlusBall c k s (fun t x => u t x • f t x) (p.a 880.16 * (A * B)) :=
  hu.bilin_one (lsmul ℝ ℝ) hf hc hs hk opNorm_lsmul_le

theorem clm {g : ℝ → R3 → E →L[ℝ] F}
    (hg : PlusBall c k s g A) (hf : PlusBall c k s f B)
    (hc : c.Ok) (hs : s.Ok) (hk : k + 1 ≤ 400) :
    PlusBall c k s (fun t x => g t x (f t x)) (p.a 880.16 * (A * B)) :=
  hg.bilin_one (ContinuousLinearMap.id ℝ (E →L[ℝ] F)) hf hc hs hk norm_id_le

end PlusBall

end

/-! ## Shutters -/

namespace PlusBall

theorem patch (hf : PlusBall c k s f A) (hg : Strong p (k + 1) g B)
    (hd : Strong p k (fun t => fderiv ℝ (g t)) B)
    (hc : c.Ok) (hs : s.Ok) (hk : k + 1 ≤ 400)
    (he : ∀ x ∈ s.core c, ∀ᶠ y in 𝓝 x, ∀ t, g t (c.e y) = f t (c.e y)) :
    PlusBall c k s g (B + p.a 880.12 * A) := by
  refine ⟨hf.scaled.patch hg hc hs hk he, hf.grad.patch hd hc hs (by omega) fun x hx => ?_⟩
  have h : ∀ᶠ y in 𝓝 (c.e x), ∀ t, g t y = f t y :=
    hc.nearby (hc.C.mono hs.core_level.2 hx) (he x hx)
  filter_upwards [hc.e.continuous.continuousAt.eventually h.eventually_nhds] with y hy t
  exact EventuallyEq.fderiv_eq (hy.mono (fun _ h => h t))

/-- Shutters (cutoffs transitioning outside the core). Patch from the constant 1,
so we need only cheap E bounds. -/
theorem shutter (hc : c.Ok) (hs : s.Ok) (hk : k + 1 ≤ 400)
    {q r : ℝ} (hq : 1.4 ≤ q) (h : q + 0.0001 ≤ r) :
    PlusBall c k s (c.wall.shutter q r) (p.a 880.15) := by
  have hd : 1 ≤ c.wall.D := hc.radius.1
  have q₀ : 0 ≤ q := by linarith
  refine ((PlusBall.const hc hs hk (1 : ℝ)).patch
    (Wall.shutter_strong p hd q₀ h (by omega))
    (Wall.shutter_fderiv_strong p hd q₀ h (by omega))
    hc hs hk (fun x hx => ?_)).weaken (by rw [norm_one]; spend [])
  filter_upwards [hs.buffer hc.toFlatOk hx] with y hy t
  exact Wall.shutter_one hc.wall_pos (by linarith) _
    (hc.inside_of_le (hc.C.mono (by norm_num) hy) hq)

theorem taper (hc : c.Ok) (hs : s.Ok) (hk : k + 1 ≤ 400) :
    PlusBall c k s c.wall.taper (p.a 880.15) :=
  shutter hc hs hk (by norm_num) (by norm_num)

theorem lens (hc : c.Ok) (hs : s.Ok) (hk : k + 1 ≤ 400) :
    PlusBall c k s c.wall.lens (p.a 880.15) :=
  shutter hc hs hk (by norm_num) (by norm_num)

end PlusBall

/-! ## First derivatives -/

section

theorem Camera.Jac.ball (hj : c.Jac) (hc : c.Ok) (hs : s.Ok) (hk : k ≤ 400) :
    Ball c k s (fun _ => fderiv ℝ c.h) (p.a 880.8) :=
  (Ball.order hj hk).slot hc hs.zero_le

theorem Ball.push_fderiv (hf : Ball c k s (fun t => c.push (fderiv ℝ (f t))) A)
    (sf : ∀ t, ContDiff ℝ ∞ (f t))
    (hl : ∀ t, Function.support (f t) ⊆ c.C 1000)
    (hc : c.Ok) (hj : c.Jac) (hs : s.Ok) (hk : k ≤ 400) :
    Ball c k s (fun t => fderiv ℝ (c.push (f t))) (p.a 880.81 * A) :=
  ((hf.clm_comp (hj.ball hc hs hk) hc hs hk).weaken (by spend [hf.nonneg])).congr
    fun _ _ => congrFun (hc.push_fderiv (hl _) (sf _)) _

/-- Ordinary spatial derivative, paying V. For core atoms,
differentiate the flat representation and pay also
the cost of multiplying by the Jacobian (`Ball.push_fderiv`). -/
theorem Ball.fderiv (hf : Ball c (k + 1) s f A)
    (hc : c.Ok) (hj : c.Jac) (hs : s.Ok) (hk : k ≤ 400) :
    Ball c k s (fun t => fderiv ℝ (f t)) (p.a 880.82 * p.V * A) := by
  have hk' : (k : ℝ) ≤ 400 := by exact_mod_cast hk
  induction hf with
  | bad hf =>
    exact .bad (hf.fderiv.weaken (by spend [hk', hf.cash]))
  | ext hf hv =>
    refine .ext (hf.fderiv.weaken (by spend [hk', hf.nonneg])) fun x hx => ?_
    filter_upwards [(hv x hx).eventually_nhds] with y hy t
    exact (EventuallyEq.fderiv_eq (hy.mono fun _ h => h t)).trans (by simp)
  | @core g A a ha hg hl hz =>
    have h := hg.deriv_spatial p.V_pos
    rw [mul_left_comm _ (s.discount a), mul_left_comm _ (p.infl a)] at h
    have hb := Ball.core a ha h (fun t => (hl t).deriv_spatial (hc.C.closed _))
      (fun t => (hz t).deriv_spatial (hc.W.closed _))
    exact (Ball.push_fderiv (f := fun t => slice (g t) 0) hb ((hg.good.slice _).smooth)
      (fun t => ((hl t).support _).trans (hc.C.mono (by norm_num))) hc hj hs hk).weaken
      (by spend [hk', hg.cash])
  | add hf hg ih ih' =>
    rw [mul_add]
    exact (ih.add ih').congr fun _ _ => fderiv_fun_add (hf.diff hc _ _) (hg.diff hc _ _)

section
omit [p.Ready]

theorem Ball.column {f : ℝ → R3 → R3 →L[ℝ] E} (hf : Ball c k s f A) (i : Fin 3) :
    Ball c k s (fun t x => f t x (unitVec i)) A :=
  hf.map_one (ContinuousLinearMap.apply ℝ E (unitVec i : R3))
    (norm_apply_unitVec_le ℝ E i)

theorem Ball.component {d : ℕ} {f : ℝ → R3 → V d}
    (hf : Ball c k s f A) (i : Fin d) : Ball c k s (fun t x => f t x i) A :=
  hf.map_one (EuclideanSpace.proj i) (norm_euc_proj_le i)

end

theorem Ball.plus (hf : Ball c (k + 1) s f A)
    (hc : c.Ok) (hj : c.Jac) (hs : s.Ok) (hk : k ≤ 400) :
    PlusBall c k s f (p.a 880.82 * p.V * A) :=
  ⟨hf.weaken (by spend [hf.nonneg]), hf.fderiv hc hj hs hk⟩

/-! ## Horizontal advection -/

section
omit [CompleteSpace E] [p.Ready]
variable {S : Set R3} {g : World → E}

theorem Lives.diflat (hg : Lives g S) (h : IsClosed S) (u) :
    Lives (diflat u g) S :=
  (hg.deriv_spatial h).map (ContinuousLinearMap.apply ℝ E u)

theorem Zoned.diflat (hg : Zoned g S) (h : IsClosed S) (u) :
    Zoned (diflat u g) S :=
  (hg.deriv_spatial h).map (ContinuousLinearMap.apply ℝ E u)

end

/-- Spatial horizontal derivative of a core packet. Requires
moderate degree. Use `Packet.horizontal`; though that still charges
V for the QC component, we can get that V back by raising degree. -/
theorem Packet.horizontal_core {g : ℝ → World → E} {a : ℝ}
    (hg : Packet c (k + 1) (c.w s.tier) p.M g (s.discount a * A) (p.infl a * A))
    (hl : ∀ t, Lives (g t) (c.C 200)) (hz : ∀ t, Zoned (g t) (s.wide c))
    (hc : c.Ok) (hk : k ≤ 400) (ha : 0 ≤ a) (hb : a ≤ p.S ^ 3)
    (u : R3) (hu : u 2 = 0) :
    Ball c k s (fun t => c.push (slice (diflat u (g t)) 0)) (p.a 861 * ‖u‖ * A) := by
  have hk' : (k : ℝ) ≤ 400 := by exact_mod_cast hk
  refine .core (a + 1) (by linarith) ?_ (fun t => (hl t).diflat (hc.C.closed _) u)
    (fun t => (hz t).diflat (hc.W.closed _) u)
  have hw : ∀ t z m, m ≤ p.M → c.w s.tier t z m ≤ p.x 200 :=
    fun _ _ _ hm => (hc.weights.upper _ _ _ (by omega)).trans (by spend [])
  have h := hg.horizontal hc.toFlatOk (hc.weights.law _) hw (by omega)
    (by spend [hg.cash, p.infl_upper hb, s.discount_low hb]) hu
  exact h.weaken (hc.weights.law _)
    (by spend [hg.cash, s.discount_step a])
    (by spend [hg.cash, p.infl_step a, hk'])

/-- Apply a linear map to a horizontal vector. Need only
the two horizontal columns. -/
theorem Ball.apply_horizontal {f : ℝ → R3 → R3 →L[ℝ] E} {v : ℝ → R3 → R3}
    (hf : ∀ i : Fin 2, Ball c k s (fun t x => f t x (unitVec i.castSucc)) A)
    (hv : Ball c k s v B) (hor : ∀ t x, v t x 2 = 0)
    (hc : c.Ok) (hs : s.Ok) (hk : k ≤ 400) :
    Ball c k s (fun t x => f t x (v t x)) (p.a 880.16 * (A * B)) := by
  have h₀ := (hv.component 0).smul (hf 0) hc hs hk
  have h₁ := (hv.component 1).smul (hf 1) hc hs hk
  refine ((h₀.add h₁).weaken (by spend [(hf 0).nonneg, hv.nonneg])).congr fun t x => ?_
  conv_lhs => rw [← sum_unitVec (v t x), Fin.sum_univ_three, hor, zero_smul, add_zero,
    map_add, map_smul, map_smul]
  rfl

variable {s' : Slot} {v : ℝ → R3 → R3}

/-- Derivative tariff for advection of `f` by horizontal `v`.
The support restriction is only on `v`. We allow its estimate in
the already weakened slot. -/
theorem Ball.advect (hf : Ball c (k + 1) s f A) (hv : Ball c k s' v B)
    (hc : c.Ok) (hj : c.Jac) (hs : s.Ok) (hs' : s'.Ok) (hk : k + 1 ≤ 400)
    (ht : s.tier ≤ s'.tier) (hl : (p.S ^ (1.129 : ℝ))⁻¹ ≤ s'.loss - s.loss)
    (hsv : ∀ t, Function.support (v t) ⊆ c.e '' (s.core c))
    (hor : ∀ t x, _root_.fderiv ℝ c.h x (v t x) 2 = 0) :
    Ball c k s' (fun t x => _root_.fderiv ℝ (f t) x (v t x)) (p.a 880.84 * (A * B)) := by
  have hk' : k ≤ 400 := by omega
  have hkk : (k : ℝ) ≤ 400 := by exact_mod_cast hk'
  have hss : s ≤ s' := ⟨ht, sub_nonneg.mp (by spend [hl])⟩
  induction hf using Ball.casesSmall (E := E) hc hs hk with
  | bad hf =>
    refine .bad ((hf.fderiv.clm (hv.strong hc hs' hk')).weaken ?_)
    spend [Slot.eps_jump hl, hf.cash, hv.nonneg, hkk]
  | @ext f A hf he =>
    refine (Ball.zero' (by spend [hf.nonneg, hv.nonneg])).congr fun t y => ?_
    by_cases hy : v t y = 0
    · simp [hy]
    obtain ⟨x, hx, rfl⟩ := hsv t hy
    have hh : f t =ᶠ[𝓝 (c.e x)] 0 := (he x hx).mono (fun _ h => h t)
    simp [hh.fderiv_eq]
  | @core g A a ha hb hg hlive hz =>
    -- Chain rule applied to v: evaluate the pushed flat derivative
    -- at Jacobian times v, a horizontal vector. Pay for the two columns.
    let r t := slice (g t) 0
    let d t := c.push (_root_.fderiv ℝ (r t))
    have hd (i : Fin 2) : Ball c k s' (fun t x => d t x (unitVec i.castSucc)) (p.a 861 * A) := by
      have h := hg.horizontal_core hlive hz hc hk' ha hb (unitVec i.castSucc)
        (by fin_cases i <;> simp [unitVec])
      rw [norm_unitVec, mul_one] at h
      refine (h.slot hc hss).congr fun t x => ?_
      simp only [d, Camera.push, smul_apply, diflat_slice]
      rfl
    have hv' := (hj.ball hc hs' hk').clm hv hc hs' hk'
    refine ((Ball.apply_horizontal hd hv' hor hc hs' hk').weaken
      (by spend [hg.cash, hv.nonneg])).congr fun t x => ?_
    rw [hc.push_fderiv (((hlive t).support _).trans (hc.C.mono (by norm_num)))
      ((hg.good.slice _).smooth t)]
    rfl
  | add hf hg ih ih' =>
    rw [add_mul, mul_add]
    refine (ih.add ih').congr fun t x => ?_
    rw [fderiv_fun_add (hf.diff hc _ _) (hg.diff hc _ _)]
    rfl

/-! ## Flat masks -/

theorem Ultra.push_plus {u : R3 → E} (hu : Ultra c (k + 1) (blank u) A)
    (hd : Ultra c k (blank (fderiv ℝ u)) A)
    (hl : Function.support u ⊆ c.C 1000)
    (hc : c.Ok) (hj : c.Jac) (hs : s.Ok) (hk : k + 1 ≤ 400) :
    PlusBall c k s (fun _ => c.push u) (p.a 880.82 * A) := by
  have hk' : k ≤ 400 := by omega
  have su : ContDiff ℝ ∞ u :=
    hu.smooth.comp (contDiff_id.prodMk (contDiff_const (c := (0 : Ang))))
  exact ⟨(Packet.static_push hu hc hs hk).weaken (by spend [hu.nonneg]),
    (Ball.push_fderiv (f := fun _ => u) (Packet.static_push hd hc hs hk') (fun _ => su)
      (fun _ => hl) hc hj hs hk').weaken (by spend [hu.nonneg])⟩

/-- Push an inner-region cutoff into the plus ball:
it has QC estimates (and so does its flat derivative),
so it enters via a degree-zero packet,
and multiplying by the Jacobian pays for the wall derivative. -/
theorem Nest.Ok.plus {n : Nest} {i : ℝ} (hn : n.Ok c) (hi : i ∈ levels)
    (hl : n (i + p.tick) ⊆ c.C 1000)
    (hc : c.Ok) (hj : c.Jac) (hs : s.Ok) (hk : k + 1 ≤ 400) :
    PlusBall c k s (fun _ => c.push (n.cut i)) (p.a 880.83) :=
  (((hn.ultra hi).order hk).push_plus ((hn.grad hi).order (by omega))
    ((hn.supp hi).trans hl) hc hj hs hk).weaken (by spend [])

end

/-! ## Vector calculus -/

section
variable {u v : ℝ → R3 → R3} {w : ℝ → R3 → Mat 3 3}

namespace Ball

omit [p.Ready] in
theorem transp (hw : Ball c k s w A) :
    Ball c k s (fun t x => transp (w t x)) A :=
  hw.map_one (transpCLM ℝ) norm_transpCLM_le

omit [p.Ready] in
theorem mtrace (hw : Ball c k s w A) :
    Ball c k s (fun t x => mtrace (w t x)) (3 * A) := by
  simpa only [Nat.cast_ofNat, mtraceCLM_apply] using hw.map_le (mtraceCLM ℝ) norm_mtraceCLM_le

/-- Entrywise matrix product is *not* used: here multiplication
of matrices means composition. -/
theorem mat_mul {w' : ℝ → R3 → Mat 3 3} (hw : Ball c k s w A) (hw' : Ball c k s w' B)
    (hc : c.Ok) (hs : s.Ok) (hk : k ≤ 400) :
    Ball c k s (w * w') (p.a 880.15 * (A * B)) :=
  hw.clm_comp hw' hc hs hk

theorem adjug (hw : Ball c k s w A)
    (hc : c.Ok) (hs : s.Ok) (hk : k ≤ 400) :
    Ball c k s (fun t x => adjug (w t x)) (p.a 880.16 * A ^ 2) :=
  ((hw.bilin_le (adjug₃CLM ℝ) hw hc hs hk norm_adjug₃CLM_le).weaken
    (by spend [hw.nonneg])).congr (by simp)

theorem det (hw : Ball c k s w A)
    (hc : c.Ok) (hs : s.Ok) (hk : k ≤ 400) :
    Ball c k s (fun t x => (w t x).det) (p.a 880.17 * A ^ 3) := by
  have h := hw.mat_mul (hw.adjug hc hs hk) hc hs hk
  refine (((h.column 0).component 0).weaken (by spend [hw.nonneg])).congr fun t x => ?_
  simp [mul_adjug]

end Ball

end

namespace PlusBall

omit [p.Ready]

theorem diffOp {D : (R3 → E) → R3 → F} {L : Fin 3 → E →L[ℝ] F}
    (hf : PlusBall c k s f A) (hD : IsDiffOp D L) :
    Ball c k s (fun t => D (f t)) (3 * A) :=
  (hf.grad.map_le (diffCLM L) (by simpa using hD.norm_diffCLM)).congr
    fun _ _ => hD.clm_eq _ _

theorem divg {f : ℝ → R3 → R3} (hf : PlusBall c k s f A) :
    Ball c k s (fun t => coordDivergence (f t)) (3 * A) :=
  hf.diffOp coordDivergence_op

theorem curl {f : ℝ → R3 → R3} (hf : PlusBall c k s f A) :
    Ball c k s (fun t => curl (f t)) (3 * A) :=
  hf.diffOp curl_op

end PlusBall

/-! ## Absorption and scalar reciprocals -/

omit [CompleteSpace E] [p.Ready] in
/-- Rebill by contraction at a fixed slot. Doesn't assume a closed ball.
Strong puts us at some finite initial price (using the bad atom).
Use halving on the excess over `2*A`. -/
theorem Ball.absorb {X} (hf : Strong p k f X)
    (h : ∀ X, Ball c k s f X → Ball c k s f (A + X / 2)) (hb : 2 * A < B) :
    Ball c k s f B := by
  have start : Ball c k s f (X / s.eps p) := .bad (hf.weaken (by spend [hf.nonneg]))
  rcases le_total (X / s.eps p) B with lo | hi
  · exact start.weaken lo
  rw [← sub_add_cancel B (2 * A)]
  refine absorb_halving (P := fun r => Ball c k s f (r + 2 * A)) (sub_pos.mpr hb)
    (sub_le_sub_right hi _) (by simpa) fun r _ _ hr => ?_
  exact (h _ hr).weaken (by linarith [le_max_right (B - 2 * A) (r / 2)])

/-- Reciprocal of 1 plus a small Ball field. The reciprocal is
itself Strong by inversion at QC depth zero. Then absorb with
the same identity that gave QC inversion (see `Bridge`). -/
theorem Ball.inv {f : ℝ → R3 → ℝ} (hf : Ball c k s f A)
    (hc : c.Ok) (hs : s.Ok) (hk : k ≤ 400)
    (ha : A ≤ (p.a 880.16)⁻¹) :
    Ball c k s (1 + f)⁻¹ (p.a 880.15) := by
  have h := hf.strong hc hs hk
  have ha' : p.a 880.11 * A ≤ 1 / 4 := by spend [hf.nonneg, ha]
  have lo t x : 1 / 2 ≤ 1 + f t x := by
    linarith [(abs_le.mp ((h.norm_le t x).trans ha')).1]
  have pos t x : 0 < 1 + f t x := lt_of_lt_of_le (by norm_num) (lo t x)
  have hs' : Strong p k (1 + f)⁻¹ 3 :=
    ⟨((Good.const 1).add h.good).inv (by norm_num : (0 : ℝ) < 1 / 2)
        (fun t x => (lo t x).trans (le_abs_self _)),
      fun t => (h.sharp t).invSmall (h.good.smooth t) ha' (pos t)⟩
  refine Ball.absorb hs' (A := p.a 880.14) (fun X hx => ?_) (by spend [])
  rw [show (1 + f)⁻¹ = 1 - f * (1 + f)⁻¹ from
    funext fun t => funext fun x => inv_feedback (pos t x)]
  exact ((Ball.const hc hs hk (1 : ℝ)).sub (hf.mul hx hc hs hk)).weaken
    (add_le_add (by simp) (by spend [hf.nonneg, hx.nonneg, ha]))

end PressureFeedback.ChamberPackets

end

end OAI.MathematicalPhysics.NavierStokes
