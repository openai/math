module

public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Generic.Waves.Beam
public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Generic.Waves.Certify
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Generic.Waves.Complex
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Generic.Waves.Focus.Core
meta import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Names

namespace OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Generic.Waves

/-!
# Building one packet at a time

Cd3, Cf, Hj2, Xp2. Intermediate interface for `BeamAPI`. See `Beam`
and `Certify`. No mixed fields here; one pose only; only model fields,
not the final compared fields. As well as the real packets we see their
underlying **complex** fields, including through the generic variations.
All seen derivatives of the latter are controlled after demodulation,
so they will be suitable input for the mixed construction.

For PBH:
* A single TT target, at a pose event which can be post-focus;
* Real packets for Re and signed Im. Complex wave always exhibits the
  positive-phase convention, independent of the requested sign;
* Request extra demodulation control through X.

For genericity:
* Both normalized TT targets, pre-focus window;
* A musical tag, and tangent packet fields;
* The waveform data display the screen transmission, conformally to
  first order in the tag direction.
-/

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section
open scoped Extensions.Matrix
open SmoothBranching SmoothBranching.Generic SmoothBranching.Generic.Waves
open Set Filter SmoothBranching.Ultra Branching.EAlg SmoothBranching.EAlg EAlg.Reduced Branching.Stab SmoothBranching.Stab SmoothBranching.Stab.Laser Branching.Stab.Laser SmoothBranching.Stab.Laser.Ray Branching.Stab.Laser.Ray Branching.Wedge SmoothBranching.Wedge Cal
open scoped Topology Matrix Matrix.Norms.Elementwise
open scoped SmoothBranching.FastInstances SmoothBranching.FastInstances.Elementwise SmoothBranching.Weyl.Fast
open scoped SmoothBranching.FastInstances.Normed WaveFast

sb_fix_matrix

def Carrier.wave (c : Carrier) (r : ℕ) (i : Fin 2) : Hy (Sample → Ten ℂ) :=
  Focus.modulate (c.phase ∘ resize r) (c.amp i)

lemma Carrier.real_wave [UIdx] (c : Carrier) (r : ℕ) (i : Fin 2) :
    CVec.reV ∘ c.wave r i = c.signal r i := by
  ext y k
  change (Focus.tone _ * _).re = (oscillate K _ _ y).re
  unfold Focus.tone oscillate
  rw [Complex.ofReal_mul, mul_comm _ Complex.I, ← mul_assoc]

open Packet

variable {θ : Turf}
namespace Solo

abbrev Wave := V 4 → Ten ℂ

/-- All-jet control after demodulation, on a standard neighborhood. -/
def Demod (φ : V 4 → ℝ) (f : Hy Wave) (A : Hy ℝ) (x : V 4) : Prop :=
  ∃ W ∈ 𝓝 x, ∀ y : Hy (V 4), Ev (y ∈ W) → AllJetAt .base A (Focus.demod φ f) y

def Footprint (s : Show θ) (M : Mold) (S : Set (V 4)) (f : Wave) : Prop :=
  ∀ x ∈ M.cap 1, sp x ≠ (s.site.shell.red (x 0)).1 → x ∉ S → f =ᶠ[𝓝 x] 0

variable (s : Show θ) (M : Mold) (a : ℝ) (l : Pose) (d : Deployment)

structure Base (U : Set (V 4)) (f : Hy Wave) : Prop where
  echo : Ev (Function.Periodic f (tx s.P 0))
  support : Ev (Footprint s M (tree s l d a) f)
  demod : ∀ x ∈ U, Demod (shaft s l d) f 1 x

structure Tag (v : Voice) (r : ℕ) (U : Set (V 4)) (df : Hy (Cx Wave)) : Prop where
  twist : Ev (∀ x w, df w (x + tx s.P 0) = df (w * v.z) x)
  support : Ev (∀ w, Footprint s M (tree s l d a) (df w))
  demod (w : ℂ) : ∀ x ∈ U, Demod (shaft s l d) (df w) (K ^ (r + 1)) x

variable [Cusp.Engine]

structure PBHReady (t : Target) (col : Bool) (U X : Set (V 4))
    (g : Bool → Hy Single) (k : Ten ℝ) (f : Hy Wave) : Prop where
  lock : Packet.PBH.Lock s M a l d t col U g k
  clear (b) : Test.Clear s.toTake M (g b)
  base : Base s M a l d (closure U ∪ X) f
  re : Ev ((g false).2.uncurry = CVec.reV ∘ f)
  im : Ev ((g true).2.uncurry =
    if col then -(CVec.imV ∘ f) else CVec.imV ∘ f)

structure ModeReady [Tracks] (c : Choir) (U : Set (V 4)) (fr : Fin 2 → V 4)
    (G : DuoSet c) (f : Fin 2 → Hy Wave) (df : Fin 2 → Fin c.n → Hy (Cx Wave)) : Prop where
  manifests : Manifests s M c a l d U fr G
  clear (i) : Test.Clear s.toTake M (G.single i)
  shade (i k) : Test.Shade s.toTake M (G.single i) (c.voice k) (G.variation i k)
  base (i) : Base s M a l d (closure U) (f i)
  tag (i k) : Tag s M a l d (c.voice k) c.r (closure U) (df i k)
  re (i) : Ev ((G.single i).2.uncurry = CVec.reV ∘ (f i))
  dre (i k) : Ev (∀ w, (G.variation i k w).uncurry = CVec.reV ∘ (df i k w))
  agrees (i) : Ev (∀ x ∈ U,
    f i x = G.carrier.wave c.r i (0,x) ∧
    ∑ k, df i k 1 x = K ^ c.r • fderiv ℝ (G.carrier.wave c.r i) (0,x) (1,0))

end Solo

class SingleAPI [Stage] [Cusp.Engine] [Gear.Climate] [Tracks] : Prop where
  pbh {env : Cal.Env} {s : Show env.θ} {M : Mold}
      {a : ℝ} {l : Pose} {d : Deployment} {t : Target}
      (col : Bool) {U X : Set (V 4)} :
    Rendered env false s → Vocal s s.toTake M → Setup env false s M l d →
    t.Valid s.site.shell l → 0 < a → Cloud s M l d U 1 →
    IsCompact X → X ⊆ M.cap 1.65 →
    (∃ η, 0 < η ∧ ∀ x ∈ X, Deployment.Seen (d.fleet s l) 1 η x) →
    ∃ g k f, Solo.PBHReady s M a l d t col U X g k f

  mode {env : Cal.Env} {s : Show env.θ} {M : Mold} {c : Choir}
      {a : ℝ} {l : Pose} {d : Deployment} {U : Set (V 4)}
      {fr : Fin 2 → V 4} :
    Rendered env true s → Vocal s s.toTake M → Setup env true s M l d →
    Music s M c → 0 < a → Cloud s M l d U 1 →
    (∀ x ∈ closure U, x 0 < l.z 0) →
    IsScreen (body (encode (s.I l.e))) (l.q s.site.shell l.e) fr →
    ∃ G f df, Solo.ModeReady s M a l d c U fr G f df

end
end

end OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Generic.Waves
