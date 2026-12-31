module

public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Generic.Waves.StabLaserRayDeployment
public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.StabPlayWedgeRegularity
public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Generic.Waves.Cut
public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Generic.Waves.Report
public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Generic.Waves.Signal
meta import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Names

namespace OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Generic.Waves

open scoped Names

open_stabilization_methods

/-!
# Probing packets on a station

Cd3, Cf, Hj2, Xp2. Existence for finite families at frequency `K`.
Here we use the actual geometry of deployed poses. The resulting
fields are models through the cap of a mold, pre comparison.
The width for the windows is returned before final narrowing of
the packet footprints.

* Shared geometry: `Setup`, `Cloud`, `Stamp`.
* PBH: `PBH.Lock`, `PBH.Contact` use signed Re/Im pairs, with
  demodulated behavior as prescribed.
* For genericity we input `Music`: the song(s) varying the background.
  Those affect tag, phase shift, etc., and the packets have tangent fields.
  We only request poses landing at one common event pre focus, contact at
  single-hit pairs, both TT input polarizations.
* Packets have the required quality in pairs (`Joined`, `Linked`).
-/

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section
open scoped Extensions.Matrix
open SmoothBranching SmoothBranching.Generic
open Set Filter SmoothBranching.Ultra Branching.EAlg SmoothBranching.EAlg EAlg.Reduced Branching.Stab SmoothBranching.Stab SmoothBranching.Stab.Laser Branching.Stab.Laser SmoothBranching.Stab.Laser.Ray Branching.Stab.Laser.Ray Branching.Wedge SmoothBranching.Wedge Cal
open scoped Topology Matrix Matrix.Norms.Elementwise
open scoped SmoothBranching.FastInstances SmoothBranching.FastInstances.Elementwise SmoothBranching.Weyl.Fast

sb_fix_matrix

variable {θ : Turf}
namespace Packet

/-! ## From poses to clouds -/

structure Setup (e : Cal.Env) (laser : Bool) (s : Show e.θ) (M : Mold)
    (l : Pose) (d : Deployment) : Prop where
  valid : d.Valid e laser s l
  small : M.rad < d.ε
  high : d.cost < M.hi
  low : M.lo < -d.cost

variable (s : Show θ) (M : Mold)

structure Cloud (l : Pose) (d : Deployment) (U : Set (V 4)) (w : ℝ) : Prop where
  isOpen : IsOpen U
  compact : IsCompact (closure U)
  inside : closure U ⊆ M.cap (-1)
  event : l.e ∈ U
  seen : ∃ η, 0 < η ∧ ∀ x ∈ closure U, Deployment.Seen (d.fleet s l) w η x

def shaft (l : Pose) (d : Deployment) : V 4 → ℝ :=
  l.f ∘ (d.fleet s l).phase

abbrev tree (l : Pose) (d : Deployment) (a : ℝ) := (d.fleet s l).tree a

/-! ## Output estimates -/

structure StampOn (S : Set (V 4)) (time : Hy ℝ → Prop) (f : Hy Field) : Prop where
  jet {x : Hy (V 4)} : Ev (x ∈ M.cap 1) → time (x 0) →
    JetAt poly (precision θ) 1 f.uncurry x
  red : Ev (∀ x ∈ M.cap 1, sp x = (s.site.shell.red (x 0)).1 →
    jnorm (precision θ) f.uncurry x = 0)
  support : Ev (∀ x ∈ M.cap 1, sp x ≠ (s.site.shell.red (x 0)).1 →
    x ∉ S → f.uncurry =ᶠ[𝓝 x] 0)

abbrev Stamp (S : Set (V 4)) := StampOn s M S (fun _ => True)

structure Good (l : Pose) (d : Deployment) (a : ℝ) (p : Hy Single) : Prop where
  size (j : ℕ) : Weyl.size j p.1 ≲[poly] 1
  page : Ev (Function.support p.1 ⊆ (d.fleet s l).page s.toTake 0)
  stamp : Stamp s M (tree s l d a) p.2

/-! ## PBH-sign packets -/

namespace PBH

def up (x : Ten ℝ) : Ten ℂ := fun i => x i

def solo (φ : V 4 → ℝ) (col : Bool) (g : Bool → Hy Single) : Hy (V 4 → Ten ℂ) :=
  fun x => Distr.osc (K * if col then -φ x else φ x) •
    (up ((g false).2.uncurry x) + Complex.I • up ((g true).2.uncurry x))

def beat (φ ψ : V 4 → ℝ) (f : Bool → Bool → Hy Field) : Hy (V 4 → Ten ℂ) :=
  fun x => Distr.osc (K * (φ x - ψ x)) •
    ((up ((f false false).uncurry x) - up ((f true true).uncurry x)) +
      Complex.I • (up ((f false true).uncurry x) + up ((f true false).uncurry x)))

def regular (U : Set (V 4)) (h : Hy (V 4 → Ten ℂ)) : Prop :=
  ∀ x : Hy (V 4), Ev (x ∈ U) → AllJetAt .base 1 h x

variable (a : ℝ) (l l' : Pose) (d d' : Deployment)

structure Lock (t : Target) (col : Bool) (U : Set (V 4))
    (g : Bool → Hy Single) (k : Ten ℝ) : Prop where
  good (b) : Good s M l d a (g b)
  regular : regular U (solo (shaft s l d) col g)
  limit : Stack.leading (solo (shaft s l d) col g) l.e k
  hit : t.Hit s.site.shell l k

variable [Cut]

structure Contact (e : V 4) (U U' : Set (V 4))
    (g g' : Bool → Hy Single) (k k' : Ten ℝ)
    (f : Bool → Bool → Hy Field) : Prop where
  joined (b c) : Joined s M (g b) (g' c) (f b c)
  stamp (b c) : Stamp s M (tree s l d a ∩ tree s l' d' a) (f b c)
  regular : regular (U ∩ U') (beat (shaft s l d) (shaft s l' d') f)
  limit : Stack.leading (beat (shaft s l d) (shaft s l' d') f) e
    (cross (encode (s.site.shell.i e)) (l.q s.site.shell e) (-l'.q s.site.shell e) k k')

structure Family {ι : Type} (l : ι → Pose) (d : ι → Deployment) (t : ι → Target)
    (col : ι → Bool) (U : ι → Set (V 4))
    (g : ι → Bool → Hy Single) (k : ι → Ten ℝ) : Prop where
  packet (i) : Lock s M a (l i) (d i) (t i) (col i) (U i) (g i) (k i)
  pair {i j} : col i = false → col j = true →
    Pose.Pair s.site.shell (l i) (l j) → (l i).e = (l j).e →
    ∃ f : Bool → Bool → Hy Field,
      Contact s M a (l i) (l j) (d i) (d j) (l i).e (U i) (U j) (g i) (g j) (k i) (k j) f
  apart {i j} : Pose.Pair s.site.shell (l i) (l j) → Pose.Apart s.site.shell (l i) (l j) →
    ∀ b c, Joined s M (g i b) (g j c) 0

end PBH

/-! ## Annulus for continuation -/

def stripe : Set (V 4) :=
  {x | M.f x ∈ Ioo (-1) 0}

def Exit (l : Pose) (d : Deployment) (a : ℝ) (f : Hy Field) : Prop :=
  ∃ A : Hy (V 4 → Ten ℂ), Ev (Function.Periodic A (tx s.P 0)) ∧
    (∀ x : Hy (V 4), Ev (x ∈ stripe M) → AllJetAt .base 1 A x) ∧
    Ev (∀ x ∈ stripe M, (a < d.j.ρ x → A x = 0) ∧
      f.uncurry x = fun i => (Complex.exp (Complex.I * K * l.f (d.j.φ x)) * A x i).re)

/-! ## Mode packets -/

structure Music [Tracks] (c : Choir) : Prop where
  ok : c.OK s.toTake
  plays (i) :
    let v := c.voice i
    s.Wind v.z (v.tag θ s.tape) (v.song s.toTake)
  input (i w) :
    let v := c.voice i
    WInput .base s.toTake M.lo (v.song s.toTake w)
      (fun t => Real.exp (v.ν * s.rates.κ * t))

variable (c : Choir)

abbrev Variations := Fin c.n → Hy (Cx Field)

/-- A field and its variations displaying a model waveform on U. -/
structure Backs (S U : Set (V 4)) (signal : Hy (Sample → Ten ℝ)) (f : Hy Field)
    (df : Variations c) : Prop where
  mode (i w) : StampOn s M S (fun (t : Hy ℝ) => t ≲ 1) (df i w)
  agrees : Ev (∀ x ∈ U,
    f.uncurry x = signal (0, x) ∧
    ∑ i, (df i 1).uncurry x = K ^ c.r • fderiv ℝ signal (0, x) (1,0))

/-- One packet family for each test polarization. -/
structure DuoSet where
  carrier : Carrier
  single : Fin 2 → Hy Single
  variation : Fin 2 → Variations c

variable [Tracks]
variable (a : ℝ) (l l' : Pose) (d d' : Deployment) (U : Set (V 4))

structure Manifests (fr : Fin 2 → V 4) (G : DuoSet c) : Prop where
  good (i) : Good s M l d a (G.single i)
  exit (i) : Exit s M l d a (G.single i).2
  backs (i) :
    Backs s M c (tree s l d a) U (G.carrier.signal c.r i) (G.single i).2 (G.variation i)
  tag : ∃ T, Stretch T ∧ G.carrier.B =
    send T (c.symbol (Deployment.address s l) (grad (d.ink s l) (Deployment.address s l)))
  active : ∀ x ∈ U, G.carrier.Active x
  phase : ∀ x ∈ U, G.carrier.phase (0,x) = shaft s l d x
  muted : ∀ x ∈ U, x ∉ tree s l d a → G.carrier.Muted x
  flash : G.carrier.Flash c.r s.I (c.metric s.toTake) l.e fr

variable [Cut]

structure Link (G G' : DuoSet c) (sig : PairSignal) (i j : Fin 2)
    (f : Hy Field) (df : Variations c) : Prop where
  joined : Joined s M (G.single i) (G'.single j) f
  linked (k) : Linked s M (G.single i) (G'.single j) f (c.voice k)
    (G.variation i k) (G'.variation j k) (df k)
  stamp : Stamp s M (tree s l d a ∩ tree s l' d' a) f
  backs : Backs s M c (tree s l d a ∩ tree s l' d' a) U
    (sig.signal c.r G.carrier G'.carrier i j) f df
  exit : Ev (∀ x ∈ stripe M, f.uncurry x = 0)

structure Matchup (G G' : DuoSet c) (sig : PairSignal) : Prop where
  active : ∀ x ∈ U, sig.Active x
  muted : ∀ x ∈ U, x ∉ tree s l d a ∩ tree s l' d' a → sig.Muted x
  flash : sig.Flash c.r G.carrier G'.carrier s.I (c.metric s.toTake) l.e
  link (i j) : ∃ (f : Hy Field) (df : Variations c),
    Link s M c a l l' d d' U G G' sig i j f df

structure Ensemble {ι : Type} (l : ι → Pose) (d : ι → Deployment)
    (fr : ι → Fin 2 → V 4) (U : Set (V 4)) (G : ι → DuoSet c) : Prop where
  single (i) : Manifests s M c a (l i) (d i) U (fr i) (G i)
  pair {i j} :
    Pose.Pair s.site.shell (l i) (l j) →
    Pose.SingleHit (cap true) s.site.shell (l i) (l j) →
    ∃ sig, Matchup s M c a (l i) (l j) (d i) (d j) U (G i) (G j) sig

end Packet

open Packet

class BeamAPI [Cut] [Stage] [Cusp.Engine] [Gear.Climate] [Tracks] : Prop where
  pbh {env : Cal.Env} {s : Show env.θ} {M : Mold}
      {ι : Type} [Finite ι] {l : ι → Pose} {d : ι → Deployment}
      {t : ι → Target} (col : ι → Bool) :
    Rendered env false s → Vocal s s.toTake M →
    (∀ i, Setup env false s M (l i) (d i)) →
    (∀ i, (t i).Valid s.site.shell (l i)) →
    ∃ w > 0, ∀ {U : ι → Set (V 4)}, (∀ i, Cloud s M (l i) (d i) (U i) w) →
      ∀ a > 0, ∃ (g : ι → Bool → Hy Single) (k : ι → Ten ℝ),
        PBH.Family s M a l d t col U g k
  generic {env : Cal.Env} {s : Show env.θ} {M : Mold} {c : Choir}
      {ι : Type} [Finite ι] {l : ι → Pose} {d : ι → Deployment}
      {e : V 4} {fr : ι → Fin 2 → V 4} :
    Rendered env true s → Vocal s s.toTake M → Music s M c →
    (∀ i, Setup env true s M (l i) (d i)) →
    (∀ i, (l i).e = e) →
    (∀ i, IsScreen (body (encode (s.I e))) ((l i).q s.site.shell e) (fr i)) →
    ∃ w > 0, ∀ {U : Set (V 4)}, (∀ i, Cloud s M (l i) (d i) U w) →
      (∀ i, ∀ x ∈ closure U, x 0 < (l i).z 0) →
      ∀ a > 0, ∃ G, Ensemble s M c a l d fr U G

end
end

end OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Generic.Waves
