module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Purify.Base
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.FifthPowerSym
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.MicroWFFields
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Scale.MicroWFAlgebra
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcPDiff
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.MicroWFDetect
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Scale.MicroWFWindows
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.VDom
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcEvRW
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.View.FifthCarrierRules
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.View.FourthViewBasic
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.FifthAffine
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcChord

/-!
# Spectral tests for purification

We use the same demodulated-field tests in both passes of purification.
* `Located`: no bad tests. This is the spectral goal.
* Fine pass uses the coarse result. We show how it sharpens admissible
  charge and frequency support of fine tests.
* `Before` and the maximal bad test.
* Scattering: before any such maximal bad test, all force observations
  are relatively tiny (`Worst.input_tiny`).

Reconstruction is separate (`Reconstruction`).
-/

@[expose] public section
noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Purify

set_option autoImplicit false
open scoped Accelerate FastAdditive

/-! ## Power calculus helpers -/

variable {K : Scale}

section
variable {E F ι : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [Axes E ι]
  {x : ℋ E} {f : ℋ (E → F)} {b d : ℝ}

theorem sym_diff (h : K.Sym d b f x) : Ev (DifferentiableAt ℝ f x) :=
  h.uc.diff le_top

theorem jet_sym (h : K.Sym d b f x) : K.JetMod f x :=
  ⟨h.uc, fun w => (h.kword w).modt⟩

end

theorem vol_four {N : ℋ (Fin 4 → ℝ)} {p : ℝ} (h : ∀ i, K.Mag p (N i)) :
    K.Mag (-(4*p)) (Axes.vol N) := by
  simpa using Scale.vol_mag (fun _ => p) h

/-! ## Tests -/

/-- Aperture frequency resolution exponent.
Chosen to have good phase behavior: linearization in coarse,
slow twist after exact demodulation in fine. -/
def Test.width : Test → ℝ
  | coarse => 0.55
  | fine => 0.02

variable {α ι : Type}

/-- Remove the carrier. -/
def demod {F : Type} [SMul ℂ F] (c : Carrier α) (q : α) (u : X 4 → F) (x : X 4) : F :=
  Carrier.cis (-c.phase q x) • u x

namespace Frame
open scoped Dominance EvRW Price VDom
variable (f : Frame α ι)

abbrev res (m : Test) : ℋ (Fin 4 → ℝ) := fun _ => f.K.val ^ m.width

variable (m : Test)

/-- Conditions to consider a spectral test. -/
structure Site (z : Node α) : Prop where
  core : f.core m z.x
  allowed : f.K.Allowed f.c z.q z.x
  low : m = .coarse → Ev (z.q = f.c.lf)
  upper : f.K.Bd (f.cap m + 0.0005) z.ξ

def signal (q : ℋ α) : ℋ (X 4 → ι → ℂ) := demod f.c q f.u

def input [Fintype ι] (q : ℋ α) : ℋ (X 4 → ι → ℂ) := demod f.c q f.force

/-- The goal for a pass. -/
def Located [Fintype ι] : Prop :=
  ∀ z : Node α, f.Site m z → f.K.Hit (f.res m) (f.signal z.q) z.x z.ξ → f.Good m z

/-- A bad test of exponent b. -/
structure Candidate [Fintype ι] (z : Node α) (b : ℝ) : Prop extends f.Site m z where
  bad : ¬ f.Good m z
  hit : f.K.HitLo (f.res m) (f.signal z.q) z.x z.ξ b

structure Pass [Fintype ι] [DecidableEq ι] : Prop extends f.Sound where
  prior : m = .fine → f.Located .coarse

lemma d_bd (m : Test) : 0.01 ≤ m.d := by
  cases m <;> dsimp only [Test.d] <;> price

lemma width_bd (m : Test) : 0.02 ≤ m.width := by
  cases m <;> dsimp only [Test.width] <;> price

theorem res_ok : f.K.Res (f.res m) := f.K.res_pow _

theorem vol : f.K.Mag (-(4*m.width)) (Axes.vol (f.res m)) :=
  vol_four fun _ => f.K.pow_mag _

variable {f m}
variable {p q : ℋ α} {x y : ℋ (X 4)}

theorem res_near (h : f.K.XNear (f.res m) x y) : f.K.Bd (-m.width) (y-x) :=
  (Scale.xNear_mag (fun _ => f.K.pow_mag m.width)).mp h.symm

theorem near (h : f.K.XNear (f.res m) x y) : f.K.Bd (-0.001) (y-x) :=
  (res_near h).mono (by price [width_bd m])

namespace Rooms
variable (s : f.Rooms)
include s

theorem dom (hx : f.core m x) : f.domain.has x :=
  s.margin (s.sub hx) .sub_diag

theorem core_near {n : Test} (hx : f.core m x) (h : f.K.XNear (f.res n) x y) : f.core m y :=
  s.stable hx (near h)

theorem dom_near {n : Test} (hx : f.core m x) (h : f.K.XNear (f.res n) x y) : f.domain.has y :=
  s.dom (s.core_near hx h)

theorem outer (hx : f.core .fine x) : f.core .coarse x :=
  s.nest (s.sub hx)

end Rooms

/-! ## Coarse aperture phase linearization -/

namespace Scene
variable (s : f.Scene)
include s

theorem grad_sym (hx : f.domain.has x) (hp : f.K.Allowed f.c p x) :
    f.K.Sym f.δ 1 (f.c.grad p) x := by
  simpa only [Scale.Sym, Real.rpow_one] using s.carrier.grad p x hx hp

theorem grad_global (hx : f.domain.has x) (hp : Ev (p ∈ f.c.charges)) :
    f.K.Sym 0.001 1.01 (f.c.grad p) x :=
  (s.carrier.grad_global p hp).bare_sym (by price) x hx

private theorem grad_change (hx : f.core m x) {a : ℝ} (ha : a ≤ -0.001)
    (hb : f.K.Bd a (y-x)) (hp : Ev (p ∈ f.c.charges)) :
    f.K.Bd (1.01 + 0.001 + a) (f.c.grad p y - f.c.grad p x) :=
  hb.wander_lip fun _ hz => (s.grad_global (s.dom (s.stable hx (hz.mono ha))) hp).drift

theorem mask_sym (hx : f.domain.has x) (hp : Ev (p ∈ f.c.charges)) :
    f.K.Sym 0.001 0 (f.c.mask p) x :=
  (s.carrier.mask_global p hp).bare_sym (by price) x hx

private theorem phase (hx : f.domain.has x) (hp : Ev (p ∈ f.c.charges)) :
    f.K.Wander 0.001 1.009 (f.c.phase p) x :=
  .kof_pd (s.carrier.phase _ hp x hx) fun i => ((s.grad_global hx hp).apply i).kmono (by price)

private theorem bent (hx : f.core .coarse x) (hp : Ev (p ∈ f.c.charges))
    (hy : f.K.XNear (f.res .coarse) x y) :
    f.K.Wander 0.55 0
      (fun z => f.c.phase p z - Axes.dot (f.c.grad p x) z) y := by
  have e [Cur] (z : X 4) : Axes.dot (f.c.grad p x) z = z ⬝ᵥ f.c.grad p x :=
    dotProduct_comm ..
  simp only [e]
  have hv : f.K.Bd (-0.55) (y-x) := res_near hy
  exact affine_near (fun _ hz => s.phase (s.dom (s.stable hx (hz.mono (by price)))) hp)
    (.all (fun _ => rfl)) hv (by price) (by price) (by price)

variable {F : Type} [NormedAddCommGroup F] [NormedSpace ℂ F] [FiniteDimensional ℂ F]
  {u : ℋ (X 4 → F)} {ξ : ℋ (X 4)}

/-- Shift a coarse test through a carrier wave. After subtracting the
linear part of the phase, the remainder is harmless at the test scale. -/
theorem of_wave (hx : f.core .coarse x) (hp : Ev (p ∈ f.c.charges)) {b : ℝ}
    (h : f.K.HitLo (f.res .coarse) (fun z => f.c.wave p z • u z) x ξ b) :
    f.K.HitLo (f.res .coarse) u x (ξ - f.c.grad p x) b := by
  apply (Scale.hitLo_wave_iff _).mp
  rw [← sub_zero b]
  refine Scale.HitLo.of_smul ?_ (f.res_ok _) (fun _ hy => (s.bent hx hp hy).kcis)
  refine h.change fun z _ => .all ?_
  intro
  change _ = Carrier.cis _ • Carrier.cis _ • u z
  rw [smul_smul, ← Carrier.cis_add, sub_add_cancel]
  rfl

theorem of_demod (hx : f.core .coarse x) (hp : Ev (p ∈ f.c.charges))
    (h : f.K.Hit (f.res .coarse) (demod f.c p u) x ξ) :
    f.K.Hit (f.res .coarse) u x (ξ + f.c.grad p x) := by
  refine Scale.Hit.of_smul ?_ (f.res_ok _) 0 (fun _ hy => (s.bent hx hp hy).neg.kcis)
  have h' : f.K.Hit (f.res .coarse) (fun z => Axes.wave (f.c.grad p x) z • demod f.c p u z)
      x (ξ + f.c.grad p x) := (Scale.hit_wave_iff _).mpr (by simpa using h)
  refine h'.change fun z _ => .all ?_
  intro
  change Carrier.cis _ • Carrier.cis _ • u z = Carrier.cis _ • _
  rw [smul_smul, ← Carrier.cis_add, neg_sub]
  rfl

theorem wave_sym (hx : f.domain.has x) (hp : Ev (p ∈ f.c.charges)) :
    f.K.Sym 1.01 0 (f.c.wave p) x ∧
    f.K.Sym 1.01 0 (fun z => Carrier.cis (-f.c.phase p z)) x := by
  have h : f.K.Wander 1.01 0 (f.c.phase p) x :=
    (s.phase hx hp).kpay (by price) (by price)
  exact ⟨h.kcis, h.neg.kcis⟩

end Scene

section
variable [Fintype ι] [DecidableEq ι]

/-! ## Signal cap and coarse locator -/

noncomputable def peak (f : Frame α ι) : ℝ :=
  Classical.epsilon fun b => f.domain.Band 0 f.M b f.u

namespace Sound
variable (s : f.Sound)
include s

theorem u_sym (hx : f.domain.has x) : f.K.Sym f.M f.peak f.u x := by
  have h : f.domain.Band 0 f.M f.peak f.u := Classical.epsilon_spec s.field_cap
  exact h.set_sym (by price [s.freq]) x hx

theorem signal_sym (hx : f.domain.has x) (hp : Ev (p ∈ f.c.charges)) :
    f.K.Sym f.M f.peak (f.signal p) x :=
  ((s.wave_sym hx hp).2.kcost (by price [s.freq])).ksmul₀ (s.u_sym hx)

theorem signal_low (hp : Ev (p = f.c.lf)) : Ev (f.signal p = f.u) := by
  evt [hp, s.carrier.phase_lf] with hp hf
  simp only [signal, hp]
  funext x
  simp [demod, hf, Carrier.cis]

theorem hit_bound {z : Node α} {b : ℝ} (h : f.Candidate m z b) :
    b ≤ f.peak := by
  refine h.hit.le (.of_val (f.res_ok _) (fun y hy => ?_))
  have hu := (s.signal_sym (s.dom_near h.core hy) h.allowed.mem).kval
  dominance only [f.vol m, hu, width_bd m]

end Sound

omit [Fintype ι] [DecidableEq ι] in
theorem basic_freq {F : Type} [NormedAddCommGroup F] [NormedSpace ℂ F]
    [FiniteDimensional ℂ F] {u : ℋ (X 4 → F)} {ξ : ℋ (X 4)} {a b : ℝ}
    (h : f.K.Hit (f.res m) u x ξ) (ha : m.width ≤ a)
    (hs : ∀ y : ℋ (X 4), f.K.XNear (f.res m) x y → f.K.Sym a b u y) :
    f.K.Bd a ξ := by
  have h₀ := h.freq (f.res_ok _) (f.K.res_pow (fun _ => a)) (fun i => by
    dsimp only [res]
    dominance) b hs
  simpa only [sub_zero] using (Scale.fNear_mag (fun _ => f.K.pow_mag a)).mp h₀

namespace Sound
variable (s : f.Sound)
include s
variable {ξ : ℋ (X 4)}

theorem coarse
    (prior : f.Located .coarse) (hx : f.core .coarse x)
    (h : f.K.Hit (f.res .coarse) f.u x ξ) :
    ∃ p : ℋ α, f.K.Allowed f.c p x ∧ f.K.Bd 0.92 (ξ - f.c.grad p x) := by
  have hb := basic_freq h (by dsimp only [Test.width]; price [s.freq]) fun _ hy =>
    s.u_sym (s.dom_near hx hy)
  have z : f.Site .coarse ⟨f.c.lf, x, ξ⟩ :=
    ⟨hx, s.carrier.low _ (s.dom hx), fun _ => .all rfl,
      hb.mono (by dsimp only [Game.cap]; price)⟩
  exact prior _ z (h.change fun _ _ => (s.signal_low (.all rfl)).mono fun he => by rw [he])

/-- At residual frequencies of exponent ≤ .95 with active mask, the coarse result
recovers that label and sharpens residual frequency to .92.
We allow the mask check at a nearby point. -/
theorem masked_coarse (prior : f.Located .coarse) (hx : f.core .coarse x)
    (hq : Ev (q ∈ f.c.charges)) (hy : f.K.Bd (-0.02) (y-x)) (hn : Ev (f.c.mask q y ≠ 0))
    (h : f.K.Hit (f.res .coarse) (f.signal q) x ξ) (hb : f.K.Bd 0.95 ξ) :
    f.K.Allowed f.c q x ∧ f.K.Bd 0.92 ξ := by
  obtain ⟨p, hp, hpx⟩ := s.coarse prior hx (s.of_demod hx hq h)
  have hpq : Ev (p = q) := by
    by_contra hne
    have hd := hy.mono (show _ ≤ -0.001 by price)
    have hdy := s.dom (s.stable hx hd)
    have hpy := s.carrier.stable _ _ _ (s.dom hx) hdy hp hd
    have hsep := s.carrier.sep _ _ _ hdy hpy hq (Ev.not_iff.mpr hne) (Ev.not_iff.mp
      (hn.mono fun h₀ e => h₀ e.eq_of_nhds))
    vdom [hpx, hb, s.grad_change hx (by price) hy hp.mem, s.grad_change hx (by price) hy hq, hsep]
  evrw [hpq] at hp
  evrw [hpq] at hpx
  exact ⟨hp, by simpa only [add_sub_cancel_right] using hpx⟩

/-- Mask test rule, fine version. Rezoom to coarse tests in order
to identify the label. -/
theorem masked_fine (prior : f.Located .coarse) (hx : f.core .coarse x)
    (hq : Ev (q ∈ f.c.charges)) (hy : f.K.Bd (-0.02) (y-x)) (hn : Ev (f.c.mask q y ≠ 0))
    (h : f.K.Hit (f.res .fine) (f.signal q) x ξ) (hb : f.K.Bd 0.95 ξ) :
    f.K.Allowed f.c q x ∧ f.K.Bd 0.92 ξ := by
  have hu : f.K.HitTame (f.res .fine) (f.signal q) x := fun _ hz =>
    jet_sym (s.signal_sym (s.dom_near hx hz) hq)
  obtain ⟨z, hz, hh⟩ := h.finer (f.res_ok _) (f.res_ok .coarse) hu fun i => by
    dsimp only [res, Test.width]; dominance
  have hz' : f.K.Bd (-0.02) (x-z) := res_near hz.symm
  have hzc := s.core_near hx hz
  obtain ⟨ha, b⟩ := s.masked_coarse prior hzc hq (y := y) (by vdom [hz', hy]) hn hh hb
  exact ⟨s.carrier.stable _ _ _ (s.dom hzc) (s.dom hx) ha (near hz.symm), b⟩

end Sound

namespace Pass

variable (s : f.Pass m)
include s

theorem sharp {z : Node α} {b : ℝ} (c : f.Candidate m z b) :
    f.K.Bd (f.cap m) z.ξ := by
  cases m with
  | coarse =>
    change f.K.Bd f.M _
    exact basic_freq c.hit.hit (by dsimp only [Test.width]; price [s.freq]) fun _ hy =>
      s.signal_sym (s.dom_near c.core hy) c.allowed.mem
  | fine =>
    have hn : Ev (f.c.mask z.q z.x ≠ 0) := by
      evt [s.carrier.mask _ _ (s.dom c.core) c.allowed] with h
      rw [h.eq_of_nhds]
      exact (one_ne_zero : (1 : ℝ) ≠ 0)
    exact (s.masked_fine (s.prior rfl) (s.outer c.core) c.allowed.mem
      (y := z.x) (by vdom) hn c.hit.hit
      (c.upper.mono (by dsimp only [Game.cap]; price))).2

end Pass

end

/-! ## Paths -/

variable {u v z : Node α} {L : Leg α}

def Step (f : Frame α ι) (m : Test) (u v : Node α) : Prop :=
  f.Kick m u v ∨ ∃ L : Leg α, f.Free m L ∧ u = L.start ∧ v = L.stop

/-- Travel by kicks and free legs. We'll maximize over such predecessors. -/
def Before (f : Frame α ι) (m : Test) : Node α → Node α → Prop :=
  Relation.ReflTransGen (f.Step m)

theorem Before.kick (h : f.Kick m u v) : f.Before m u v := .tail .refl (.inl h)

theorem Before.free (h : f.Free m L) : f.Before m L.start L.stop :=
  .tail .refl (.inr ⟨_, h, rfl, rfl⟩)

theorem Before.trans (h : f.Before m u v) (h' : f.Before m v z) : f.Before m u z :=
  Relation.ReflTransGen.trans h h'

namespace Scene
variable (s : f.Scene)
include s

theorem good_of_small (hx : f.core m z.x) (hb : f.K.Bd m.target z.ξ) : f.Good m z := by
  cases m with
  | coarse =>
    refine ⟨_, s.carrier.low _ (s.dom hx), ?_⟩
    evrw [s.carrier.grad_lf]
    simp only [Pi.zero_apply, sub_zero]; exact hb
  | fine => exact hb

theorem bad_lo (hx : f.core m z.x) (hb : ¬ f.Good m z) : f.K.Lo m.target z.ξ := by
  have h := mt (s.good_of_small hx) hb
  dominance

theorem kick_back (k : f.Kick m u v) (hv : f.core m v.x) : f.core m u.x :=
  s.stable hv (k.dx.sub_flip.mono (by price [d_bd m]))

private theorem transfer (hx : f.core m x) (hd : f.K.Bd (-0.30) (y-x))
    (hxq : f.K.Allowed f.c q x) :
    f.K.Allowed f.c q y ∧ f.K.Bd 0.70001 (f.c.grad q y - f.c.grad q x) := by
  have ha (z : ℋ (X 4)) (hz : f.K.Bd (-0.30) (z-x)) :
      f.domain.has z ∧ f.K.Allowed f.c q z := by
    have hm := hz.mono (show _ ≤ -0.001 by price)
    have hdz := s.dom (s.stable hx hm)
    exact ⟨hdz, s.carrier.stable _ _ _ (s.dom hx) hdz hxq hm⟩
  exact ⟨(ha _ hd).2, (hd.wander_lip
    (fun _ hz => (s.grad_sym (ha _ hz).1 (ha _ hz).2).drift)).mono (by price [s.tiny])⟩

private theorem merge (hx : f.core m x) (hp : f.K.Allowed f.c p x) (hq : f.K.Allowed f.c q x) :
    ∃ r : ℋ α, f.K.Allowed f.c r x ∧ f.K.Bd 0.5
      (f.c.grad p x + f.c.grad q x - f.c.grad r x) := by
  obtain ⟨r, hr⟩ := s.carrier.joins (s.dom hx) hp hq
  exact ⟨_, hr.out, hr.defect⟩

theorem kick_good (k : f.Kick m u v) (hu : f.core m u.x) (h : f.Good m u) :
    f.Good m v := by
  cases m with
  | fine =>
    change f.K.Bd 0.05 u.ξ at h
    change f.K.Bd 0.05 v.ξ
    have h' := k.dξ
    dsimp only at h'
    vdom [h, h']
  | coarse =>
    obtain ⟨p, hp, hpu⟩ := h
    obtain ⟨q, hq, hqv⟩ := k.dξ
    obtain ⟨r, hr, hru⟩ := s.merge hu hp hq
    obtain ⟨hv, hrv⟩ := s.transfer hu k.dx hr
    have hb : f.K.Bd 1 u.ξ := by vdom [hpu, (s.grad_sym (s.dom hu) hp).kval]
    have hb' : f.K.Bd 0.7001 (v.ξ - u.ξ - f.c.grad q u.x) := by dominance only [hb, hqv]
    exact ⟨_, hv, by vdom [hpu, hru, hrv, hb']⟩

theorem small_kick (hx : f.domain.has u.x)
    (dx : f.K.Bd (-m.d) (v.x - u.x))
    (dξ : f.K.g.Dom (v.ξ - u.ξ) (f.K.val ^ (-m.d) * ‖u.ξ‖)) : f.Kick m u v := by
  refine ⟨dx, ?_⟩
  cases m with
  | fine => exact dξ
  | coarse =>
    refine ⟨_, s.carrier.low _ hx, ?_⟩
    evrw [s.carrier.grad_lf]
    simp only [Pi.zero_apply, sub_zero]
    dsimp only [Test.d] at dξ
    exact dξ.trans (by dominance only)

theorem kick_refl (hu : f.core m u.x) : f.Kick m u u :=
  s.small_kick (s.dom hu) .sub_diag (by simp only [sub_self]; exact .zero)

/-- Consecutive kicks collapse. In coarse, merge labels at the initial
point and use the slack in the relative frequency tolerance to absorb
the shift error from moving between points. -/
theorem kick_trans (k₁ : f.Kick m u v) (k₂ : f.Kick m v z) (hv : f.core m v.x) :
    f.Kick m u z := by
  refine ⟨k₂.dx.sub_tri k₁.dx, ?_⟩
  cases m with
  | fine =>
    have h₁ := k₁.dξ
    have h₂ := k₂.dξ
    dsimp only at h₁ h₂ ⊢
    have hb : f.K.g.Dom v.ξ ‖u.ξ‖ := by vdom [h₁]
    simpa only [sub_add_sub_cancel] using
      (h₂.trans (by dominance only [hb])).add h₁
  | coarse =>
    obtain ⟨p, hp, h₁⟩ := k₁.dξ
    obtain ⟨q, hq, h₂⟩ := k₂.dξ
    have hu := s.kick_back k₁ hv
    obtain ⟨hq', hd⟩ := s.transfer hv k₁.dx.sub_flip hq
    obtain ⟨r, hr, hm⟩ := s.merge hu hp hq'
    refine ⟨_, hr, ?_⟩
    have hb : f.K.g.Dom (max f.K.val ‖v.ξ‖) (max f.K.val ‖u.ξ‖) := by
      vdom [h₁, (s.grad_sym (s.dom hu) hp).kval]
    have path := (h₂.trans (by dominance only [hb])).add h₁
    have shift := (hm.mono (by price)).sub hd
    refine (path.add (shift.dom.trans (by dominance only))).congr ?_
    evt []
    abel

theorem bad_before (h : f.Before m u v) (hv : f.core m v.x) (hn : ¬ f.Good m v) :
    f.core m u.x ∧ ¬ f.Good m u := by
  induction h with
  | refl => exact ⟨hv, hn⟩
  | tail h step ih =>
    rcases step with k | ⟨L, hL, rfl, rfl⟩
    · have ha := s.kick_back k hv
      exact ih ha (mt (s.kick_good k ha) hn)
    · exact ih (s.back hL hv) (mt ((s.path m).forward _ hL) hn)

private theorem bad_leg (h : f.Free m L) (hn : ¬ f.Good m L.stop) : f.Bad m L := by
  refine ⟨h, fun t ht => ?_⟩
  let R := { L with a := t }
  have hR : f.Free m R := by
    refine ⟨h.sign, ht.mono fun ht => ht.2, ?_, fun a ha => ?_⟩
    · change ordinary.Dom (L.b - t) _
      vdom [h.length, ht]
    · have hat : Ev (a ∈ Set.Icc L.a L.b) := by
        evt [ha, ht]
        exact ⟨ht.1.trans ha.1, ha.2⟩
      exact { h.valid a hat with }
  exact mt ((s.path m).forward R hR) hn

/-- With a bad destination in core we can normalize the path:
alternating kicks and bad free legs, hence subject to duration bounds. -/
private theorem chain (h : f.Before m u v) (hv : f.core m v.x) (hn : ¬ f.Good m v) :
    f.Kick m u v ∨ ∃ L R : Leg α, f.Bad m L ∧ f.Bad m R ∧
      Relation.ReflTransGen (f.Edge m) L R ∧ f.Kick m u L.start ∧ f.Kick m R.stop v := by
  induction h with
  | refl => exact .inl (s.kick_refl hv)
  | tail h step ih =>
    obtain ⟨ha, hn'⟩ := s.bad_before (.tail .refl step) hv hn
    rcases step with k | ⟨T, hT, rfl, rfl⟩
    · rcases ih ha hn' with k₁ | ⟨L, R, l, r, es, k₁, k₂⟩
      · exact .inl (s.kick_trans k₁ k ha)
      · exact .inr ⟨L, R, l, r, es, k₁, s.kick_trans k₂ k ha⟩
    · right
      have t := s.bad_leg hT hn
      rcases ih ha hn' with k | ⟨L, R, l, r, es, k₁, k₂⟩
      · exact ⟨T, T, t, t, .refl, k, s.kick_refl hv⟩
      · exact ⟨L, T, l, t, es.tail ⟨r, t, k₂⟩, k₁, s.kick_refl hv⟩

end Scene

/-- Normalized duration lower bound. -/
def Lag (f : Frame α ι) (u v : Node α) (a : ℝ) : Prop :=
  Ev (a * Real.log f.K.val ≤ v.time - u.time)

variable {a b : ℝ}

theorem Lag.trans (h : f.Lag u v a) (h' : f.Lag v z b) : f.Lag u z (a+b) := by
  evt [h, h']
  price

theorem log_pos (f : Frame α ι) : Ev (0 < Real.log f.K.val) :=
  .all (Real.log_pos f.K.one_lt)

theorem lag_small (hab : a < 0) {d : ℝ} (hd : d < 0) (hx : f.K.Bd d (v.x - u.x)) :
    f.Lag u v a := by
  have h : Ev (1 ≤ Real.log f.K.val) := by
    evt [f.K.large (Real.exp 1)] with h
    exact (Real.le_log_iff_exp_le f.K.pos).mpr h
  unfold Lag Node.time
  vdom [hx, hd, h, hab]

private theorem lag_kick (k : f.Kick m u v) (ha : a < 0) :
    f.Lag u v a ∧ f.Lag v u a :=
  let hd : -m.d < 0 := by price [d_bd m]
  ⟨lag_small ha hd k.dx, lag_small ha hd k.dx.sub_flip⟩

theorem Lag.mono (h : f.Lag u v a) (hb : b ≤ a) : f.Lag u v b := by
  evt [h, f.log_pos] with h hl
  price

theorem Lag.refl (u : Node α) : f.Lag u u 0 := by
  evt []
  price

theorem start_time (h : f.Free m L) : Ev (L.start.time = L.a) :=
  (h.valid _ (h.le.mono fun h => ⟨le_rfl, h⟩)).time

theorem stop_time (h : f.Free m L) : Ev (L.stop.time = L.b) :=
  (h.valid _ (h.le.mono fun h => ⟨h, le_rfl⟩)).time

theorem Before.lag (h : f.Before m u v) (ha : a < 0) : f.Lag u v a := by
  induction h generalizing a with
  | refl => exact (Lag.refl u).mono ha.le
  | tail _ step ih =>
    have h' : a/2 < 0 := by price
    rw [← add_halves a]
    apply (ih h').trans
    rcases step with k | ⟨L, h, rfl, rfl⟩
    · exact (lag_kick k h').1
    evt [start_time h, stop_time h, h.le, f.log_pos] with ha' hb hab hl
    price

theorem Scene.lag_bound (s : f.Scene) (hv : f.core m v.x) (hn : ¬ f.Good m v) :
    ∃ H, ∀ u, f.Before m u v → f.Lag v u (-H) := by
  obtain ⟨H, hH⟩ := (s.path m).bounded
  refine ⟨max 1 (H+2), fun u hu => ?_⟩
  have ht : (-1 : ℝ) < 0 := by price
  rcases s.chain hu hv hn with k | ⟨L, R, hL, hR, e, k₁, k₂⟩
  · exact (lag_kick k ht).2.mono (by price)
  have leg : f.Lag R.stop L.start (-H) := by
    evt [start_time hL.toFree, stop_time hR.toFree, hH L R hL e] with hl hr hd
    price
  exact (((lag_kick k₂ ht).2.trans leg).trans (lag_kick k₁ ht).2).mono (by price)

/-! ## Maximal test -/

/-- Pick a log-time horizon small enough to exploit the two-sided
frequency control in the path criterion. -/
structure Horizon (f : Frame α ι) (m : Test) (h : ℝ) : Prop where
  pos : 0 < h
  small : h ≤ 0.000001
  short (L : Leg α) (_ : f.Free m L) (_ : Ev (L.b - L.a ≤ h * Real.log f.K.val)) :
    f.K.g.Dom L.start.ξ (f.K.val ^ (0.0000001 : ℝ) * ‖L.stop.ξ‖) ∧
    f.K.g.Dom L.stop.ξ (f.K.val ^ (0.0000001 : ℝ) * ‖L.start.ξ‖)

variable [Fintype ι] [DecidableEq ι]

/-- A maximal bad test would exist if spectral location failed.
It gives us spectral bounds at all bad predecessors (regardless
of duration or proximity to characteristic). -/
structure Worst (f : Frame α ι) (m : Test) (z : Node α) (b h : ℝ) : Prop
    extends f.Pass m, f.Candidate m z b, f.Horizon m h where
  bound {u : Node α} {a : ℝ} (c : f.Candidate m u a) (path : f.Before m u z) :
    a ≤ b + 2 ∧ (f.Lag u z (h/2) → a ≤ b - 900*f.M)

/-- Selection by maximizing a log score among tests reaching some fixed
bad test. -/
theorem Pass.worst (s : f.Pass m) (hn : ¬ f.Located m) :
    ∃ z b h, f.Worst m z b h := by
  unfold Located at hn
  push Not at hn
  obtain ⟨v, hv, ⟨b, hb⟩, hn⟩ := hn
  obtain ⟨H, hH⟩ := s.lag_bound hv.core hn
  obtain ⟨h, hh⟩ : ∃ h, f.Horizon m h := by
    obtain ⟨h, hp, hs⟩ := (s.path m).short
    refine ⟨min h 0.000001, by price, by price,
      fun L hL len => hs L hL ?_⟩
    evt [len, f.log_pos] with len hl
    exact len.trans (mul_le_mul_of_nonneg_right (min_le_left ..) hl.le)
  obtain ⟨C, hC, hCh⟩ : ∃ C : ℝ, 0 < C ∧ C*h = 2000*f.M :=
    ⟨2000*f.M/h, div_pos (by price [s.freq]) hh.pos, div_mul_cancel₀ _ hh.pos.ne'⟩
  let S : Set ℝ := {x | ∃ u a t, f.Candidate m u a ∧ f.Before m u v ∧ f.Lag u v t ∧ x = a+C*t}
  have hs : S.Nonempty := ⟨_, v, b, 0, ⟨hv, hn, hb⟩, .refl, Lag.refl _, rfl⟩
  have hs' : BddAbove S := by
    refine ⟨f.peak+C*H, ?_⟩
    rintro x ⟨u, a, t, c, p, l, rfl⟩
    have ht : t ≤ H := by
      apply Ev.const_iff.mp
      evt [l.trans (hH u p), f.log_pos] with h hl
      price
    exact add_le_add (s.hit_bound c) (mul_le_mul_of_nonneg_left ht hC.le)
  obtain ⟨_, ⟨z, a, t, c, p, l, rfl⟩, hmax⟩ :=
    exists_lt_of_lt_csSup hs (show sSup S - 1 < sSup S by price)
  refine ⟨z, a, h, s, c, hh, ?_⟩
  intro u a' c' p'
  have ha' (t') (l' : f.Lag u z t') : a' ≤ a+1-C*t' := by
    have hle : a'+C*(t'+t) ≤ sSup S :=
      le_csSup hs' ⟨u, a', t'+t, c', p'.trans p, l'.trans l, rfl⟩
    price
  constructor
  · have hp := inv_pos.mpr hC
    have hle := ha' (-C⁻¹) (p'.lag (by price))
    rw [mul_neg, mul_inv_cancel₀ hC.ne'] at hle
    price
  · intro l'
    price [ha' _ l', s.freq]

/-! ## Scattering

At a bad point a test of the demodulated input force must come from a
scattering atom. It gives a test of the demodulated signal at a kick
predecessor. We first screen scalar atom contributions.
-/

namespace Sound
open scoped PD
variable (s : f.Sound)
include s

private theorem component_sym (hx : f.domain.has x) (i : ι) (w : List (Fin 4)) :
    f.K.Sym f.M (f.peak + f.M * w.length) (pds w (fun y => f.u y i)) x :=
  ((s.u_sym hx).apply i).kpds w

private theorem tame {v : ℋ (X 4 → ℂ)} {d : ℝ} (hz : f.Site m z)
    (hv : ∀ y : ℋ (X 4), f.domain.has y → f.K.Sym f.M d v y) :
    f.K.HitTame (f.res m) (demod f.c z.q v) z.x := by
  intro y hy
  have hd := s.dom_near hz.core hy
  exact jet_sym (((s.wave_sym hd hz.allowed.mem).2.kcost (by price [s.freq])).ksmul₀ (hv y hd))

/-- Extract a single carrier and gain the smallness of its envelope.
`v` will be 1 (source atom) or a derivative (scatter atom). -/
private theorem term (hz : f.Site m z) {B d : ℝ} {a : ℋ (α → X 4 → ℂ)}
    {v : ℋ (X 4 → ℂ)} (ha : f.domain.Env f.c 0.001 B a)
    (hv : ∀ y : ℋ (X 4), f.domain.has y → f.K.Sym f.M d v y)
    (h : f.K.HitLo (f.res m) (demod f.c z.q (f.c.realize a * v)) z.x z.ξ b) :
    ∃ p : ℋ α, f.K.Allowed f.c p z.x ∧
      f.K.HitLo (f.res m) (demod f.c z.q (f.c.wave p * v)) z.x z.ξ (b-B) := by
  have : Nonempty α := Ev.const_iff.mp (.all ⟨f.c.lf⟩)
  let w : ℋ (α → X 4 → ℂ) := fun p y => a p y • demod f.c z.q (f.c.wave p * v) y
  have h' : f.K.HitLo (f.res m) (fun y => ∑ p ∈ f.c.charges, w p y) z.x z.ξ b := by
    refine h.change fun y _ => ?_
    evt []
    simp only [demod, w, Pi.mul_apply, smul_eq_mul, Carrier.realize, Finset.sum_mul, Finset.mul_sum]
    exact Finset.sum_congr rfl fun p _ => by ac_rfl
  have hm : 1.01 ≤ f.M := by price [s.freq]
  have hu (p : ℋ α) (hp : Ev (p ∈ f.c.charges)) (y : ℋ (X 4)) (hy : f.domain.has y) :=
    ((s.wave_sym hy hz.allowed.mem).2.kcost hm).kmul₀
      (((s.wave_sym hy hp).1.kcost hm).kmul₀ (hv y hy))
  have ht (p : ℋ α) (hp : Ev (p ∈ f.c.charges)) : f.K.HitTame (f.res m) (w p) z.x := by
    intro y hy
    have hd := s.dom_near hz.core hy
    exact jet_sym ((((ha.band p hp).set_sym (by price) y hd).kcost (by price)).kmul
      (hu p hp y hd))
  obtain ⟨p, hp, t⟩ := Scale.HitLo.of_sum (w := w) h' (f.res_ok _) s.carrier.count ht
  rw [sub_zero] at t
  refine ⟨p, ?_, Scale.HitLo.of_smul (a := a p) t (f.res_ok _) (fun y hy =>
    ((ha.band p hp).set_sym (by price) y (s.dom_near hz.core hy)).kcost
      (by price [width_bd m]))⟩
  obtain ⟨y, hy, hn⟩ := t.hit.val (f.res_ok _)
  have hd := s.dom_near hz.core hy
  suffices hall : f.K.Allowed f.c p y from
    s.carrier.stable _ _ _ hd (s.dom hz.core) hall (near hy.symm)
  by_contra hn'
  apply hn
  have ha' : f.K.Negl (a p y) := fun c =>
    View.Bd.bare_val (d := f.domain.restrict (fun x => ¬ f.K.Allowed f.c p x))
      ((ha.support p hp).bd _) y ⟨hd, hn'⟩
  exact ha'.mul_modt (hu p hp y hd).kval.modt

/-- A merger at x is still a merger throughout the aperture, by separation. -/
private theorem join_near {r : ℋ α} (hx : f.core m x)
    (h : f.K.Joins f.c p q r x) (hy : f.K.XNear (f.res m) x y) :
    f.K.Joins f.c p q r y := by
  have hd := s.dom_near hx hy
  have shift (p : ℋ α) (hp : f.K.Allowed f.c p x) :=
    s.carrier.stable _ _ _ (s.dom hx) hd hp (near hy)
  obtain ⟨r', hj⟩ := s.carrier.joins hd (shift p h.left) (shift q h.right)
  have hb : f.K.Bd (-0.02) (y-x) :=
    (res_near hy).mono (by price [width_bd m])
  have diff (p : ℋ α) (hp : f.K.Allowed f.c p x) :=
    s.grad_change hx (by price) hb hp.mem
  have he : Ev (r = r') := by
    by_contra hn
    have he := s.carrier.sep_of_allowed hd (shift r h.out) hj.out (Ev.not_iff.mpr hn)
    have h₁ := h.defect
    have h₂ := hj.defect
    dsimp only [Carrier.defect] at h₁ h₂
    vdom [he, h₁, h₂, diff p h.left, diff q h.right, diff r h.out]
  evrw [he]
  exact hj

/-- Shift the test by a carrier. In coarse, linearize the wave and shift frequency.
In fine, shift charge via the merger rule. Both give a kick predecessor. -/
private theorem shift_term (hz : f.Site m z) {v : ℋ (X 4 → ℂ)}
    (hp : f.K.Allowed f.c p z.x)
    (h : f.K.HitLo (f.res m) (demod f.c z.q (f.c.wave p * v)) z.x z.ξ b) :
    ∃ u, f.Site m u ∧ f.Kick m u z ∧
      f.K.HitLo (f.res m) (demod f.c u.q v) u.x u.ξ b := by
  cases m with
  | coarse =>
    refine ⟨⟨z.q, z.x, z.ξ-f.c.grad p z.x⟩,
      ⟨hz.core, hz.allowed, hz.low, ?_⟩, ⟨.sub_diag, p, hp, ?_⟩, ?_⟩
    · exact hz.upper.sub ((s.grad_sym (s.dom hz.core) hp).kval.mono
        (by dsimp only [Game.cap]; price [s.freq]))
    · dsimp only; vdom
    · exact s.of_wave hz.core hp.mem (h.change (fun y _ => by
        evt []
        simp [demod, mul_left_comm]))
  | fine =>
    have hd := s.dom hz.core
    obtain ⟨q, hq⟩ := s.carrier.joins hd (s.carrier.flip_support _ _ hd hz.allowed) hp
    refine ⟨⟨f.c.flip q, z.x, z.ξ⟩,
      ⟨hz.core, s.carrier.flip_support _ _ hd hq.out, fun e => (by cases e), hz.upper⟩,
      ⟨.sub_diag, by dsimp only; vdom⟩, ?_⟩
    have he : f.K.HitLo (f.res .fine)
        (fun y => f.c.twist (f.c.flip z.q) p q y • demod f.c (f.c.flip q) v y) z.x z.ξ b := by
      refine h.change fun y _ => ?_
      evt [s.carrier.flip _ hq.out.mem, s.carrier.flip _ hz.allowed.mem] with e₁ e₂
      simp only [demod, Carrier.wave, Pi.mul_apply, Carrier.twist, e₁.2.2, e₂.2.2, Pi.neg_apply,
        smul_eq_mul, ← mul_assoc, ← Carrier.cis_add, neg_neg, sub_add_cancel]
    have ht (y : ℋ (X 4)) (hy : f.K.XNear (f.res .fine) z.x y) :
        f.K.Sym f.δ 0 (f.c.twist (f.c.flip z.q) p q) y := by
      simpa only [Scale.Sym, Real.rpow_zero] using
        s.carrier.twist (s.dom_near hz.core hy) (s.join_near hz.core hq hy)
    simpa only [sub_zero] using he.of_smul (p := 0) (f.res_ok _)
      (fun y hy => (ht y hy).kcost (by dsimp only [Test.width]; price [s.tiny]))

omit [Fintype ι] [DecidableEq ι] s in
private theorem freq_one {ξ : ℋ (X 4)}
    (h : f.K.Hit (f.res m) (1 : ℋ (X 4 → ℂ)) x ξ) : f.K.Bd m.width ξ :=
  basic_freq h le_rfl fun _ _ => .kfixed _

/-- Analogue of the mask argument for a constant signal:
a test in range is only possible at low charge and good frequency. -/
private theorem constant_good (hz : f.Site m z)
    (h : f.K.Hit (f.res m) (demod f.c z.q (1 : X 4 → ℂ)) z.x z.ξ) :
    f.Good m z := by
  have low : Ev (z.q = f.c.lf) := by
    cases m with
    | coarse => exact hz.low rfl
    | fine =>
      have ht : f.K.HitTame (f.res .fine) (demod f.c z.q (1 : X 4 → ℂ)) z.x :=
        s.tame hz (fun _ _ => .kfixed _)
      obtain ⟨y, hy, hh⟩ := h.finer (f.res_ok _) (f.res_ok .coarse) ht
        (fun i => by dsimp only [res, Test.width]; dominance)
      have cy := s.core_near hz.core hy
      have hb := freq_one (s.of_demod (s.outer cy) hz.allowed.mem hh)
      have ay := s.carrier.stable _ _ _ (s.dom hz.core) (s.dom cy) hz.allowed (near hy)
      by_contra hn
      have hlo := s.carrier.grad_lo (s.dom cy) ay (Ev.not_iff.mpr hn)
      have hi := hz.upper
      dsimp only [Game.cap] at hi
      dsimp only [Test.width] at hb
      vdom [hb, hi, hlo]
  apply s.good_of_small hz.core
  refine (freq_one (x := z.x) (m := m) (f := f) (h.change ?_)).mono ?_
  · intro y _
    evt [low, s.carrier.phase_lf] with low he
    simp [low, he, demod, Carrier.cis]
  · cases m <;> dsimp only [Test.width, Test.target] <;> price

omit s in
/-- Differentiation in demodulated variables. -/
private theorem peel {u : X 4 → ℂ} {φ : X 4 → ℝ} {x : X 4}
    (h : CAt 1 φ x) (hu : CAt 1 u x) (i : Fin 4) :
    Carrier.cis (-φ x) * pd i u x =
      pd i (fun y => Carrier.cis (-φ y) * u y) x +
      (Complex.I * pd i φ x) * (Carrier.cis (-φ x) * u x) := by
  unfold Carrier.cis
  pdiff
  simp only [Complex.ofReal_neg]
  ring

/-- Move derivatives off after the shift. -/
private theorem component (hz : f.Site m z) (j : ι) (w : List (Fin 4))
    (h : f.K.HitLo (f.res m) (demod f.c z.q (pds w (fun y => f.u y j))) z.x z.ξ b) :
    f.K.HitLo (f.res m) (f.signal z.q) z.x z.ξ (b - 2*f.M * w.length) := by
  induction w generalizing b with
  | nil =>
    refine (Scale.hitLo_pi_iff (f.res_ok _) (fun _ hy =>
      jet_sym (s.signal_sym (s.dom_near hz.core hy) hz.allowed.mem))).mpr ⟨j, ?_⟩
    exact h.mono (by simp)
  | cons i w ih =>
    let u : ℋ (X 4 → ℂ) := demod f.c z.q (pds w (fun y => f.u y j))
    let a : ℋ (X 4 → ℂ) := fun y => Complex.I * f.c.grad z.q y i
    have he : f.K.HitLo (f.res m) (pd i u + fun y => a y • u y) z.x z.ξ b := by
      refine h.change fun y hy => ?_
      have hd := s.dom_near hz.core hy
      evt [s.carrier.phase _ hz.allowed.mem _ hd 1 le_top,
        (s.component_sym hd j w).uc 1 le_top] with hp hu
      exact peel hp hu i
    suffices hu : f.K.HitLo (f.res m) u z.x z.ξ (b-2*f.M) from
      (ih hu).mono (by simp only [List.length_cons, Nat.cast_add, Nat.cast_one]; price)
    have hm := s.freq
    have ht : f.K.HitTame (f.res m) u z.x :=
      s.tame hz (fun _ hy => s.component_sym hy j w)
    rcases he.of_add (f.res_ok _) (fun y hy => (ht y hy).pd i) with hh | hh
    · have hb : f.K.Bd (2*f.M) z.ξ :=
        hz.upper.mono (by cases m <;> dsimp only [Game.cap] <;> price)
      exact hh.of_pd (f.res_ok _) ht ((f.K.pow_mag _).bd.mono
        (by cases m <;> dsimp only [Test.width] <;> price)) (by change f.K.Bd _ (z.ξ i); vdom [hb])
    · refine hh.of_smul (f.res_ok _) (fun y hy => ?_)
      change f.K.Sym m.width _ a y
      have hg := (s.grad_global (s.dom_near hz.core hy) hz.allowed.mem).apply i
      exact ((Gauge.Sym.kfixed Complex.I).kmul₀
        ((hg.clm Complex.ofRealCLM).kcost (by price [width_bd m]))).kmono (by price)

private theorem carrier_sym {a : ℋ (α → X 4 → ℂ)} {B : ℝ}
    (ha : f.domain.Env f.c 0.001 B a)
    (y : ℋ (X 4)) (hy : f.domain.has y) :
    f.K.Sym f.M B (f.c.realize a) y :=
  ((ha.realize s.carrier (by price)).set_sym (by price) y hy).kcost (by price [s.freq])

private theorem atoms (hz : f.Site m z) (hn : ¬ f.Good m z)
    {g : ℋ (X 4 → ℂ)} (hg : f.AtomSum g) :
    f.K.HitTame (f.res m) (demod f.c z.q g) z.x ∧
    (f.K.HitLo (f.res m) (demod f.c z.q g) z.x z.ξ b →
      ∃ u, f.Candidate m u (b+8000*f.M) ∧ f.Kick m u z) := by
  change @AtomSum _ _ f (@g) at hg
  induction hg with
  | source ha =>
    refine ⟨s.tame hz (s.carrier_sym ha), fun h => ?_⟩
    obtain ⟨p, hp, hh⟩ := s.term (v := 1) hz ha (fun _ _ => .kfixed _) (by simpa using h)
    obtain ⟨u, hu, k, t⟩ := s.shift_term hz hp hh
    exact (hn (s.kick_good k hu.core (s.constant_good hu t.hit))).elim
  | scatter j w ha hw =>
    refine ⟨s.tame hz (fun y hy => (s.carrier_sym ha y hy).kmul (s.component_sym hy j w)),
      fun h => ?_⟩
    obtain ⟨p, hp, hh⟩ := s.term hz ha (fun _ hy => s.component_sym hy j w) h
    obtain ⟨u, hu, k, t⟩ := s.shift_term hz hp hh
    exact ⟨u, ⟨hu, mt (s.kick_good k hu.core) hn,
      (s.component hu j w t).mono (by price [s.freq])⟩, k⟩
  | @add g g' _ _ i j =>
    have e : Ev (demod f.c z.q (g+g') = demod f.c z.q g + demod f.c z.q g') := by
      evt []
      funext y
      simp [demod, mul_add]
    evrw [e]
    exact ⟨fun y hy => (i.1 y hy).add (j.1 y hy), fun h =>
      (h.of_add (f.res_ok _) i.1).elim i.2 j.2⟩

/-- Scattering kick: a bad input test produces a signal test, with a large
power gain. -/
private theorem scatter (hz : f.Site m z) (hn : ¬ f.Good m z)
    (i : ι) (hi : f.K.HitLo (f.res m) (fun y => f.input z.q y i) z.x z.ξ b) :
    ∃ u, f.Candidate m u (b+8000*f.M) ∧ f.Kick m u z := by
  obtain ⟨g, hg, he⟩ := s.rhs i
  obtain ⟨ht, hh⟩ := s.atoms (b := b) hz hn hg
  refine hh (hi.congr (f.res_ok _) ht (fun y hy => ?_))
  have hn := he y (s.dom_near hz.core hy)
  intro c
  change f.K.Bd c (Carrier.cis _ * f.force y i - Carrier.cis _ * g y)
  simpa only [← mul_sub, Scale.Bd, norm_mul, Carrier.norm_cis, one_mul] using hn c

end Sound

theorem Worst.input_tiny {h a : ℝ} (w : f.Worst m z b h)
    {u : Node α} (hu : f.Site m u) (p : f.Before m u z)
    {i : ι} (hit : f.K.HitLo (f.res m) (fun y => f.input u.q y i) u.x u.ξ a) :
    a ≤ b - 5000*f.M := by
  obtain ⟨v, c, k⟩ := w.scatter hu (w.bad_before p w.core w.bad).2 i hit
  have hb := (w.bound c ((Before.kick k).trans p)).1
  price [w.freq]

end Frame

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Purify
