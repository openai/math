module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.Mem.Principal.Camp

/-!
# Writing out the leading system

In the helicity sum we may work throughout with a **mean plus
zero-mean oscillation** form of the classical delay. The latter
has no big logarithm, since the sources are even after summation.
This isolates the critical convolution term needed for primary
non-degeneracy. The fixed casting includes its phase offsets.

We give the abstract system `opera` for the leading equations in a
camp, and its linearization `score`. We cancel off the speeds where
possible at this stage. This lets us work directly with *any*
small displacements having the required bandwidth: only the
chamber-internal hypotheses of a camp matter. We'll link to actual
principal seats later.

-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.Mem.Principal

set_option autoImplicit false

@[expose] public section
noncomputable section

open ZoomCalc Ultra

open Pack Hart
open Classical

set_option genSizeOf false
set_option genInjectivity false
set_option linter.unusedSectionVars false

variable [Request] [Design] [Block] [Loom] [Selection] [Limit] [Hart.Theory]
variable [ArcTheory] [IntegrationTheory] [GenericTheory] [KIPTheory] [SobTheory]
  [FogTrapTheory] [QuadTheory] [ElemTheory] [GalTheory] [CLogTheory]

/-- Remove the constant harmonic. -/
def nc (f : K → K) := fun ψ => f ψ - integralZ circleZ f

section
open scoped OClear
variable (f g : K → K)

theorem mean_nc : integralZ circleZ (nc f) = 0 := by
  unfold nc
  rw [integralZ_sub,circleZ_const,sub_self]

theorem nc_eq {f} (h : integralZ circleZ f = 0) : nc f = f := by funext ψ; simp [nc,h]

theorem nc_nc : nc (nc f) = nc f := nc_eq (mean_nc f)

theorem nc_add : nc (f+g) = nc f + nc g := by
  funext ψ; unfold nc
  rw [show integralZ circleZ (f+g) = _ from integralZ_add ..,Pi.add_apply,Pi.add_apply]
  ring

theorem nc_const (c : K) : nc (fun _ => c) = 0 := by funext ψ; simp [nc,circleZ_const]

theorem nc_zero : nc 0 = 0 := nc_const _

theorem nc_sub : nc (f-g) = nc f - nc g :=
  eq_sub_iff_add_eq.mpr (by rw [←nc_add, sub_add_cancel])

theorem nc_smul (c : K) : nc (c • f) = c • nc f := by
  funext ψ
  simp only [Pi.smul_apply,nc,show integralZ circleZ (c • f) = _ from integralZ_smul ..,smul_sub]

theorem nc_shift {f} (hp : PeriodicAngle f) (hf : Lifts f) (a : K) :
    nc (fun ψ => f (ψ+a)) = fun ψ => nc f (ψ+a) := by
  funext ψ; rw [nc,nc,circleZ_translate a hp hf]

variable (a : K)

theorem hitLog_add : hitLog a (f+g) = hitLog a f + hitLog a g := by
  funext ψ; simp only [Pi.add_apply,hitLog,clog,smul_add,integralZ_add]

theorem hitLog_sub : hitLog a (f-g) = hitLog a f - hitLog a g :=
  eq_sub_iff_add_eq.mpr (by rw [←hitLog_add, sub_add_cancel])

theorem hitLog_shift (x : K) :
    hitLog a (fun ψ => f (ψ+x)) = fun ψ => hitLog a f (ψ+x) := by
  funext ψ; simp [hitLog, add_sub_right_comm ψ x]

theorem hitLog_smul (c : K) : hitLog a (c • f) = c • hitLog a f := by
  funext ψ; simp only [Pi.smul_apply, hitLog,clog,smul_comm _ c,integralZ_smul]

theorem hitLog_zero : hitLog a (0 : K → K) = 0 := by
  simpa only [zero_smul] using hitLog_smul 0 a 0

theorem ofK_mean : KC.ofK (integralZ circleZ f) = ∫ᶻ t, KC.ofK (f t) ∂circleZ := by
  simpa only [KC.smul_def,mul_one] using (integralZ_smul_const circleZ f (1:KC)).symm

theorem ofK_hit (ψ) : KC.ofK (hit f ψ) = hit (fun t => KC.ofK (f t)) ψ := by
  simp [hit,ofK_mean,KC.smul_def]

theorem map_hitLog : hitLog a (fun t => KC.ofK (f t)) = fun ψ => KC.ofK (hitLog a f ψ) := by
  funext ψ; simp [hitLog,clog,ofK_mean,KC.smul_def]

theorem mean_hitLog_zero {f : K → K} (hp : PeriodicAngle f) (hf : Lifts f)
    (hz : integralZ circleZ f = 0) : integralZ circleZ (hitLog a f) = 0 := by
  have e := modeZ_hitLog IntK.zero (hp.post KC.ofK) hf.ofK a
  simpa [map_hitLog,modeZ, ←ofK_mean,hz] using e

theorem hit_even {f : K → K} (hp : PeriodicAngle f) (hf : Lifts f)
    (he : ∀ ψ, f (ψ+K.pi) = f ψ) (ψ) : hit f ψ = integralZ circleZ f := by
  have l : Lifts (fun t => f (t+ψ)) := (LiftsOn.id.add (.const ψ)).post hf
  have p : PeriodicAngle (fun t => f (ψ-t)) := by
    simpa only [add_comm (-_) ψ, ←sub_eq_add_neg] using (hp.translate ψ).comp_neg
  have z : (∫ᶻ t, f (ψ-t) ∂circleZ) = integralZ circleZ f := by
    simpa only [add_comm (-_) ψ, ←sub_eq_add_neg] using
      (circleZ_neg (hp.translate ψ) l).trans (circleZ_translate ψ hp hf)
  have h : (∫ᶻ t, -(K.cos t * f (ψ-t)) ∂circleZ) = ∫ᶻ t, K.cos t * f (ψ-t) ∂circleZ := by
    rw [←circleZ_translate K.pi (PeriodicAngle.cos.mul p) (by oclear)]
    congr 1; funext t
    rw [K.cos_add,K.cos_pi,K.sin_pi,←he (ψ-(t+K.pi)),←sub_sub,sub_add_cancel]; ring
  rw [integralZ_neg] at h
  simp only [hit, smul_eq_mul, sub_mul, one_mul, integralZ_sub,z]
  linarith only [h]

end

/-- Classical part of the net delay, before using evenness. -/
def classicalPart (ℓ : K) (a b : Bowl) (f : K → K) (ψ : K) :=
  flatDelay ℓ a b f ψ - thruDelay f ψ

theorem classical_const (ℓ a b x ψ) :
    classicalPart ℓ a b (fun _ => x) ψ = (flatMean ℓ a b - 1/2) * x := by
  rw [classicalPart,flatDelay_const,thruDelay_const,sub_mul]; rfl

theorem classical_net (ℓ a b f ψ) :
    KC.ofK (classicalPart ℓ a b f ψ) = netDelay ℓ a b (fun t => KC.ofK (f t)) ψ := by
  unfold classicalPart netDelay flatDelay thruDelay
  split <;> simp [map_hitLog,←ofK_hit,KC.smul_def]

theorem classical_add (ℓ a b f g ψ) :
    classicalPart ℓ a b (f+g) ψ =
      classicalPart ℓ a b f ψ + classicalPart ℓ a b g ψ := by
  apply KC.ofK_injective
  rw [KC.ofK_add,classical_net,classical_net,classical_net,←Pi.add_apply,
    ←(net_delay ℓ a b).add,show (fun t => KC.ofK ((f+g) t)) = _ from
      funext fun t => KC.ofK_add (f t) (g t)]
  rfl

variable {T : Troupe}

/-- Noise kernel. -/
def Troupe.buzz (T : Troupe) (l r : T.Line) (f : K → K) : K → K :=
  if T.noise then
    hitLog K.pi (nc f) -
      (if r = T.opp l then 0 else hitLog (T.angle l r) (nc f))
  else 0

/-- Net classical delay for a camp. -/
def Camp.classic (p : Camp T) (l r : T.Line) (f : K → K) : K → K :=
  fun ψ => p.key l r * integralZ circleZ f + T.buzz l r f ψ

namespace Troupe
variable (T) (l r : T.Line)

theorem buzz_add (f g) : T.buzz l r (f+g) = T.buzz l r f + T.buzz l r g := by
  simp only [buzz,nc_add,hitLog_add]
  split_ifs <;> abel

theorem buzz_smul (x : K) (f) : T.buzz l r (x • f) = x • T.buzz l r f := by
  simp only [buzz,nc_smul,hitLog_smul]
  split_ifs <;> simp only [smul_zero,sub_zero,smul_sub]

theorem buzz_sub (f g) : T.buzz l r (f-g) = T.buzz l r f - T.buzz l r g :=
  eq_sub_iff_add_eq.mpr (by rw [←buzz_add,sub_add_cancel])

theorem buzz_const (x : K) : T.buzz l r (fun _ => x) = 0 := by simp [buzz,nc_const,hitLog_zero]

theorem buzz_mean {f : K → K} (hp : PeriodicAngle f) (hf : Lifts f) :
    integralZ circleZ (T.buzz l r f) = 0 := by
  have h (a) := mean_hitLog_zero a (f := nc f) (hp.sub (.const _)) (hf.sub (.const _)) (mean_nc f)
  unfold buzz
  split
  · split
    · rw [sub_zero]; exact h _
    · exact (integralZ_sub ..).trans (by rw [h,h,sub_self])
  · exact integralZ_zero _

theorem buzz_shift {f : K → K} (hp : PeriodicAngle f) (hf : Lifts f) (a) :
    T.buzz l r (fun ψ => f (ψ+a)) = fun ψ => T.buzz l r f (ψ+a) := by
  simp only [buzz,nc_shift hp hf,hitLog_shift]; split_ifs <;> rfl
end Troupe

namespace Camp
variable (p : Camp T) (l r : T.Line)

theorem classic_add (f g) : p.classic l r (f+g) = p.classic l r f + p.classic l r g := by
  funext ψ
  simp only [classic,T.buzz_add, show integralZ circleZ (f+g) = _ from integralZ_add ..,
    Pi.add_apply,mul_add]
  abel

theorem classic_sub (f g) : p.classic l r (f-g) = p.classic l r f - p.classic l r g :=
  eq_sub_iff_add_eq.mpr (by rw [←classic_add,sub_add_cancel])

theorem classic_smul (x : K) (f) : p.classic l r (x • f) = x • p.classic l r f := by
  funext ψ
  simp only [classic,T.buzz_smul,show integralZ circleZ (x • f) = _ from integralZ_smul ..,
    Pi.smul_apply, smul_eq_mul]
  ring

theorem classic_const (x ψ) : p.classic l r (fun _ => x) ψ = p.key l r * x := by
  rw [classic,circleZ_const,T.buzz_const,Pi.zero_apply,add_zero]

theorem classic_zero : p.classic l r 0 = 0 := by
  funext ψ; exact (p.classic_const l r 0 ψ).trans (mul_zero _)

theorem classic_shift {f : K → K} (hp : PeriodicAngle f) (hf : Lifts f) (a) :
    p.classic l r (fun ψ => f (ψ+a)) = fun ψ => p.classic l r f (ψ+a) := by
  funext ψ
  rw [classic,classic,circleZ_translate _ hp hf,T.buzz_shift _ _ hp hf]

theorem classic_eq {ℓ : K} {a b : Bowl}
    (opp : a.Opp b ↔ r = T.opp l)
    (key : p.key l r = flatMean ℓ a b - 1/2)
    (phase : T.noise = true → ¬a.Opp b → KC.phase (T.angle l r) = KC.phase (a.root b))
    {f : K → K} (hp : PeriodicAngle f) (hf : Lifts f)
    (he : ∀ ψ, f (ψ+K.pi) = f ψ)
    (flat : T.noise = false → ∀ ψ, f ψ = f 0) (ψ) :
    classicalPart ℓ a b f ψ = p.classic l r f ψ := by
  cases n : T.noise
  · rw [show f = fun _ => f 0 from funext (flat n),classical_const,classic_const,key]
  let c := integralZ circleZ f
  have hz : hit (nc f) ψ = 0 :=
    (hit_even (f := nc f) (hp.sub (.const _)) (hf.sub (.const _))
      (fun ψ => by rw [nc,nc,he]) ψ).trans (mean_nc f)
  rw [classic,key]
  nth_rw 1 [show f = (fun _ => c) + nc f from funext (fun _ => (add_sub_cancel ..).symm)]
  rw [classical_add,classical_const]
  congr 1
  unfold classicalPart flatDelay thruDelay Troupe.buzz
  rw [ite_eq_left n,hz]
  simp only [←opp]
  split
  · simp only [sub_zero,smul_zero]; abel
  · next e =>
      rw [hitLog_congr (m := nc f) (phase n e) (hp.sub (.const _))]
      simp only [sub_zero,smul_zero,add_zero,Pi.sub_apply]; abel

end Camp

section
open scoped ZoomCalc.KGrow
variable {P R : Type} [Reps P R] {s : Spot P} {M : K}
variable {f : P → K → K} {p : P → Camp T} (l r : T.Line)

theorem Gem.nc (h : Gem s M f) : Gem s M (fun x => Principal.nc (f x)) := h.sub h.mean

theorem Gem.buzz (h : Gem s M f) : Gem s M (fun x => T.buzz l r (f x)) := by
  unfold Troupe.buzz
  split
  · exact (h.nc.hitLog _).sub (by split; exact Gem.zero; exact h.nc.hitLog _)
  · exact Gem.zero

theorem Scene.classic (a : Scene s p) (h : Gem s M f) :
    Gem s (K.logSize * M) (fun x => (p x).classic l r (f x)) :=
  ((a.key l r).mul h.mean).add ((h.buzz l r).mono (by kgrow []))

end

/-! ## Aggregation -/

abbrev Chorus := Clr → Chirps
abbrev Swarm := Clr → Sheets

def Troupe.added (T : Troupe) := T.plays \ T.live

def crowd (S : Finset Clr) (m : Chorus) :=
  ∑ i ∈ S, ∑ j, integralZ circleZ (m i j)

def audience (S : Finset Clr) (m f : Chorus) :=
  crowd S (fun i j ψ => m i j ψ * f i j ψ)

def halfPair {A : Type} [Add A] [SMul K A] (f : Fin 2 → A) : A :=
  (2:K)⁻¹ • (f 0 + f 1)

/-- Harmonic combination (support first restricted to the players). -/
def Troupe.blend (T : Troupe) (w : Word) (f : Chorus) (ψ : K) : K :=
  ∑ i ∈ T.plays, w i * halfPair (fun j => f i j ψ)

/-- Ruling for a word supported there. -/
def Troupe.vox (T : Troupe) (w : Word) : T.Line :=
  epsilon (fun l => ∀ i, w i ≠ 0 → T.line i = l)

def Troupe.dial (T : Troupe) (i : Clr) (d ψ : K) :=
  pinLead (T.R (T.room i)) (T.σ i) d ψ

def Troupe.press (T : Troupe) (i : Clr) (d ψ : K) (g : Hart.Pin) (v : Orbital) :=
  ∑ k, g k • T.dial i d ψ k v

def Camp.chorus (p : Camp T) (S : Finset Clr) (m : Chorus) (l : T.Line) (ψ : K) :=
  ∑ i ∈ S, ∑ j, p.classic l (T.line i) (m i j) ψ

/-- Cost contributed by a set of sources on a given ruling's opposite. -/
def Troupe.massOp (T : Troupe) (S : Finset Clr) (d : List TrapD)
    (width m : Chorus) (u v : Swarm) (l : T.Line) (a ψ : K) (w : Orbital) :=
  ∑ i ∈ S with T.line i = T.opp l, ∑ j,
    send d (T.sign l) a (width i j) (m i j) (u i j) (v i j) ψ w

/-! ## Base carrier terms -/

namespace Camp
variable (p : Camp T)

abbrev mm : Chorus := fun i _ => p.m i
abbrev ff : Chorus := fun i _ => p.f i
abbrev uu : Swarm := fun i _ => p.u i
abbrev ww : Chorus := fun i _ => p.width i

def field (d : List TrapD) := T.massOp T.live d p.ww p.mm p.uu p.uu

def pole (i) (ψ) := T.dial i (p.D i ψ) ψ

def onSlot (d : List TrapD) (m : Chorus) (u v : Swarm) (i) (ψ) :=
  T.massOp T.live d p.ww m u v (T.line i) (p.width i ψ) ψ

def wall (d) := p.onSlot d p.mm p.uu p.uu

/-- Cost expectation; for the camp's undifferentiated wall it's an eigenvalue. -/
def expect (d) (i) (ψ) :=
  (kip2 (p.u i ψ) (p.wall d i ψ (p.u i ψ))).re

def cost := p.expect []

/-- Width correction. -/
def bump (i) (ψ) := p.expect [.s] i ψ / 2

def raised (i) (ψ) := p.h i ψ + p.bump i ψ

def tone (w : Word) (ψ : K) := T.blend w p.ff ψ

/-! ## Nonlinear terms

As in the principal seat system we perturb by chart variables.
-/

def tangent (u : Swarm) : Swarm := fun i j ψ => across (p.u i ψ) (u i j ψ)

def parallel (u : Swarm) : Swarm := fun i j ψ => alongside (p.u i ψ) (u i j ψ)

variable (lam : K) (z : Vars)

def load : Chorus := p.mm + z.m
def note : Chorus := p.ff + z.f

def spanD : Chorus :=
  fun i j ψ => T.scaleF (T.line i) (p.note z i j ψ)
def spanW : Chorus :=
  fun i j ψ => T.width (T.line i) (p.note z i j ψ)

def wave : Swarm := fun i j ψ =>
  let v := p.tangent z.u i j ψ
  v + K.sqrt (1 - (kip2 v v).re) • p.u i ψ

def cloud (S : Finset Clr) (d) :=
  T.massOp S d (p.spanW z) (p.load z) (p.wave z) (p.wave z)

def sky (d) (l) (a ψ) (v) :=
  p.cloud z T.live d l a ψ v + lam • p.cloud z T.added d l a ψ v

def call (d : List TrapD) : Swarm :=
  fun i j ψ => p.sky lam z d (T.line i) (p.spanW z i j ψ) ψ (p.wave z i j ψ)

def invoice (d : List TrapD) : Chorus :=
  fun i j ψ => (kip2 (p.wave z i j ψ) (p.call lam z d i j ψ)).re

def poke : Swarm :=
  fun i j ψ => T.press i (p.spanD z i j ψ) ψ (z.geo i) (p.wave z i j ψ)

def poise : Chorus :=
  fun i j ψ => (kip2 (p.wave z i j ψ) (p.poke z i j ψ)).re

def noiseDelta (l) (ψ) :=
  p.chorus T.live z.m l ψ + lam * p.chorus T.added (p.load z) l ψ

/-- Change in bare offer. -/
def raise : Chorus :=
  fun i j ψ => p.noiseDelta lam z (T.line i) ψ + p.cost i ψ - p.invoice lam z [] i j ψ

def bumpAt : Chorus :=
  fun i j ψ => (p.invoice lam z [.s] i j ψ - p.poise z i j ψ) / 2

/-- Numerator mismatch. Divide by a frequency to find the change
in `-nu / f`. -/
def discord : Chorus := fun i j ψ => z.f i j ψ * p.h i ψ - z.nu i

def errorNu : Chorus := fun i j ψ => p.discord z i j ψ / p.note z i j ψ

def fee : Chorus :=
  fun i j ψ => p.raise lam z i j ψ + p.poise z i j ψ - z.b + p.errorNu z i j ψ

/-- Change in the cadence. -/
def pulse : Chorus :=
  fun i j ψ =>
    p.load z i j ψ / p.note z i j ψ *
      (p.bumpAt lam z i j ψ - p.bump i ψ - p.errorNu z i j ψ) +
    (z.m i j ψ - p.m i ψ / p.f i ψ * z.f i j ψ) / p.note z i j ψ * p.raised i ψ

def station : Swarm :=
  fun i j ψ =>
    let u := p.wave z i j ψ
    across (p.u i ψ) (across u (p.poke z i j ψ -
      (p.call lam z [] i j ψ - p.cost i ψ • u))) + p.parallel z.u i j ψ

def moment (i k) :=
  ∑ j, ∫ᶻ ψ,
    let u := p.wave z i j ψ
    p.load z i j ψ * (kip2 u (T.dial i (p.spanD z i j ψ) ψ k u)).re
    ∂circleZ

/-- Offer relative to level minus half-mass. -/
def centered : Chorus := fun i _ ψ => p.relative i ψ + p.total / 2

/-- Change in the level readout at fixed occupations parameter (lam=0). -/
def elevation :=
  let e := crowd T.live z.m
  e / 2 + (audience T.live z.m p.centered +
    audience T.live (p.load z) (p.raise 0 z)) / (p.total + e)

def fan (w : Word) (ψ : K) := T.blend w (p.note z) ψ

def pitch (w : Word) (ψ : K) :=
  p.noiseDelta lam z (T.vox w) ψ - z.b +
    T.blend w (fun i j x => p.note z i j x * p.cost i x + p.discord z i j x) ψ / p.fan z w ψ

def tremble (w : Word) (j : Fin 2) (ψ : K) :=
  let l := T.vox w
  let v := z.harm w j ψ
  p.pitch lam z w ψ • v -
    p.sky lam z [] l (T.width l (p.fan z w ψ)) ψ v

end Camp

def Troupe.mask {A : Type} [Zero A] (T : Troupe) (x : Clr → A) : Clr → A :=
  fun i => if T.Play i then x i else 0

/-- Compile variables. -/
def Troupe.script (T : Troupe) (m f : Chorus) (u : Swarm) (nu : Word) (b : K)
    (geo : GeoVec) (harm : Word → Sheets) : Vars where
  m := T.mask m
  f := T.mask f
  u := T.mask u
  nu := T.mask nu
  b := b
  geo i := if T.Pin i then geo i else 0
  harm := harm

def Camp.opera (p : Camp T) (lock : Bool) (lam : K) (z : Vars) : Vars :=
  T.script (p.fee lam z) (fun i j => nc (p.pulse lam z i j)) (p.station lam z)
    z.energy (z.b - if lock then p.elevation z else 0) (p.moment z) (p.tremble lam z)

/-! ## Linearization

In its construction only live carriers enter as sources. We have made the
following simplifications:

* In varying the cost expectation, for target-state terms the eigen-equation
  and unit normalization give cancellation. For the width correction
  (involving `[.s]`), pair the target-state terms using Hermitian symmetry.
* Separate target width variation from source. The target width variation
  contributes the bump in `raised` multiplying `z.f`.
* Pin contribution at this order is only in transverse and moment rows:
  pin expectation in the base state is zero.
-/

namespace Camp
variable (p : Camp T)
variable (X Y : Chorus) (v : Swarm)

/-- Relative frequency increment. -/
def ratio : Chorus := fun i j ψ => Y i j ψ / p.f i ψ

def shrink : Chorus := fun i j ψ => -(p.ratio Y i j ψ) / 2

def knock (d) (i) (ψ) :=
  p.onSlot d X p.uu p.uu i ψ (p.u i ψ) +
    p.onSlot (.t::d) (p.mm * p.shrink Y) p.uu p.uu i ψ (p.u i ψ)

def trade (d) (i) (ψ) :=
  p.onSlot d p.mm v p.uu i ψ (p.u i ψ) +
    p.onSlot d p.mm p.uu v i ψ (p.u i ψ)

def source (d) (i) (ψ) := p.knock X Y d i ψ + p.trade v d i ψ

def voice (d) (i) (ψ) := (kip2 (p.u i ψ) (p.source X Y v d i ψ)).re

def pitchfork (i) (ψ) :=
  p.chorus T.live X (T.line i) ψ - p.voice X Y v [] i ψ

def target (Y : Chorus) (d : List TrapD) : Swarm :=
  fun i j ψ => p.shrink Y i j ψ • p.wall (.s::d) i ψ (p.u i ψ)

def arrival : Chorus :=
  fun i j ψ => p.pitchfork X Y v i ψ + p.ratio Y i j ψ * p.bump i ψ

def echoWidth : Chorus :=
  fun i j ψ =>
    (p.voice X Y v [.s] i ψ + p.shrink Y i j ψ * p.expect [.s,.s] i ψ) / 2 +
    (kip2 (v i j ψ) (p.wall [.s] i ψ (p.u i ψ))).re

def massRow (nu : Word) (b : K) : Chorus :=
  fun i j ψ => p.pitchfork X Y v i ψ - b + (Y i j ψ * p.raised i ψ - nu i) / p.f i ψ

/-- Part of the cadence row not depending on the local mass response
except through live sources. -/
def routed (nu : Word) : Chorus :=
  fun i j ψ => p.m i ψ / p.f i ψ *
    (p.echoWidth X Y v i j ψ + nu i / p.f i ψ -
      p.ratio Y i j ψ * (p.h i ψ + p.raised i ψ))

def clockRow (nu : Word) : Chorus :=
  fun i j ψ => X i j ψ / p.f i ψ * p.raised i ψ + p.routed X Y v nu i j ψ

def diagonal (i) (ψ) (w : Orbital) :=
  p.wall [] i ψ w - p.cost i ψ • w

def click (geo : GeoVec) (i) (ψ) :=
  T.press i (p.D i ψ) ψ (geo i) (p.u i ψ)

def stateRow (geo : GeoVec) : Swarm :=
  fun i j ψ =>
    across (p.u i ψ) (p.click geo i ψ - p.source X Y v [] i ψ - p.target Y [] i j ψ) -
      p.diagonal i ψ (v i j ψ)

def glance (i k) :=
  ∑ j, ∫ᶻ ψ,
    p.m i ψ * (2 * (kip2 (p.pole i ψ k (p.u i ψ)) (v i j ψ)).re) ∂circleZ

def readout :=
  crowd T.live X / 2 +
    (audience T.live X p.centered +
      audience T.live p.mm (p.arrival X Y v)) / p.total

def tollH (w : Word) (ψ : K) :=
  T.blend w (fun i _ x => p.f i x * p.cost i x) ψ / p.tone w ψ

def resonator (w : Word) (ψ : K) (v : Orbital) :=
  let l := T.vox w
  p.tollH w ψ • v - p.field [] l (T.width l (p.tone w ψ)) ψ v

/-- Explicit linearization of `opera` in chart variables. -/
def score (lock : Bool) (z : Vars) : Vars :=
  let v := p.tangent z.u
  T.script (p.massRow z.m z.f v z.nu z.b)
    (fun i j => nc (p.clockRow z.m z.f v z.nu i j))
    (p.stateRow z.m z.f v z.geo + p.parallel z.u)
    z.energy
    (z.b - if lock then p.readout z.m z.f v else 0)
    (p.glance v)
    (fun w j ψ => p.resonator w ψ (z.harm w j ψ))

end Camp

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.Mem.Principal
