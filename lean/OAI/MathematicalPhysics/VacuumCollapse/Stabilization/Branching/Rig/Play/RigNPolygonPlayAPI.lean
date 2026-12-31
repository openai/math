module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Rig.RigNPolygonBooth
public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Rig.OpticTests
meta import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Names

namespace OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Rig.Play

/-!
# Optical placement to playing data

API for the leg setup in the strong rig. This part of the argument
takes the model scaffold as given and uses the optics of a placement
on it. All estimates here are on families (needed for continuity of
generated tests). We transfer the edge-solvers, the optical phase data
and some exterior comparisons from physical to chamber coordinates.
-/

set_option autoImplicit false

@[expose] public section
noncomputable section

open scoped Extensions.Matrix
open SmoothBranching SmoothBranching.Rig

open Set Filter SmoothBranching.Bichar SmoothBranching.Ultra
open SmoothBranching.Cyl (Fabric gi)
open scoped Matrix Matrix.Norms.Elementwise Topology ContDiff

sb_fix_matrix

/-! ## Model input -/

structure Ready (p : Drum) (m : Wick) (s : Tune) (d : Kit)
    (index : Tick → Lift) (P : Profile) (β shim : Tick → ℝ) : Prop where
  drum : p.Valid s
  wick : m.Valid p s (gi d.g)
  positions : p.Positions s (gi d.g)
  delay : m.Fits p s (gi d.g) shim
  shim_echo {t} : s.Leg t → ∀ z, shim (s.shift z t) = shim t
  cap : 0 ≤ d.cap
  period : s.P = Cyl.shift d.period
  labels : BijOn index {t | s.Spot t} {i | d.big i}
  vertex {t} : s.Spot t → d.vertex (index t) = (p.v t).phys
  shift {t} : s.Spot t → ∀ z, index (s.shift z t) = ((index t).1, (index t).2 - z)
  representative {t} : s.Spot t → s.Here t → (index t).2 = 0
  profile {t} : s.Spot t → d.profile (index t).1 = P
  amp {t} : s.Corner t → (d.amp (index (s.place t)).1)^2 = β t

/-- Compactness of model metric in local time windows. -/
def Soft (g : Hy Met) : Prop :=
  ∀ u : Hy ℝ, ∃ g₀ : Met,
    (∀ z ∈ Player.arena, Regular g₀ z) ∧
    (∀ t, g₀ (tx t 0) 0 0 < 0) ∧
    TendsCOn 4 uf (fun i => Bichar.shift (@u i) (@g i)) g₀ Player.arena

structure Style (p : Hy Drum) (m : Hy Wick) (s : Hy Tune) (M : ℝ) (d : Hy Kit) : Prop where
  soft : Soft (gi d.g)
  drum : Drum.Style p s M
  wick : Wick.Style m p s (gi d.g)
  setting : Drum.Setting p s (gi d.g)

/-! ## Families and placement input -/

/-- Regularity of both metrics. -/
structure MetricFamily (K : Set Param) (s : Tune) (g : Param → Fabric) : Prop where
  phys {x} : x ∈ K → ∀ z ∈ Cyl.X, Regular (Cyl.met (g x)) z
  safe {x} : x ∈ K → ∀ z ∈ Player.arena, Regular (gi (g x)) z
  metric : ∀ x ∈ K, TendsCOn 12 (𝓝[K] x)
    (fun y => gi (g y)) (gi (g x)) Player.arena
  echo {x} : x ∈ K → Bichar.shift s.P (gi (g x)) = gi (g x)

structure ModelFamily (K : Set Param) (p : Param → Drum) (m : Param → Wick) (s : Tune)
    (d : Param → Kit) (index : Tick → Lift) (P : Profile) (β shim : Param → Tick → ℝ) :
    Prop where
  ready {x} : x ∈ K → Ready (p x) (m x) s (d x) index P (β x) (shim x)
  drum : Drum.Family p K s
  wick : Wick.Family m K s
  metric : MetricFamily K s (fun x => (d x).g)

structure PlacementFamily (K : Set Param) (s : Tune) (d : Param → Kit)
    (B : ℝ) (H : Param → Optic.Phases) (G : Param → Fabric) : Prop where
  metric : MetricFamily K s G
  power {x} : x ∈ K → ∃ J ≥ 8, ∃ ph F,
    Optic.Power J ph B s.b s.r (d x) (G x) F (H x)
  phases {x l} : x ∈ K → l ∈ (d x).slots →
    EndPhase 8 s.b ((d x).strongAmp s.b l) ((d x).profile l) (((d x).v l).E 0) (H x l)
  tends {x l n} : x ∈ K → l ∈ (d x).slots → rad n = 1 →
    ∀ h z, TendsCAt 8 (𝓝[K] x ×ˢ 𝓝[{y | rad y = 1}] n)
      (fun q => H q.1 l h q.2) (H x l h n) z

/-! ## Output -/

structure PlayerFamily (K : Set Param) (q : Param → Player) (s : Tune)
    (P : Profile) (β shim : Param → Tick → ℝ) (g : Param → Met) : Prop where
  family : Player.Family q K s g
  valid {x} : x ∈ K → (q x).Valid s (g x)
  pulses {x} : x ∈ K → (q x).Pulses s P (β x) (shim x)

class API : Prop where
  play {K : Hy (Set Param)} {p : Hy (Param → Drum)} {m : Hy (Param → Wick)}
    {s : Hy Tune} {M : ℝ}
    {d : Hy (Param → Kit)} {index : Hy (Tick → Lift)}
    {P : Hy Profile} {β shim : Hy (Param → Tick → ℝ)}
    {B : Hy ℝ} {H : Hy (Param → Optic.Phases)} {G : Hy (Param → Fabric)}
    (tune : Tune.Style s) (M_min : 2 ≤ M)
    (model : Ev (ModelFamily K p m s d index P β shim))
    (style : ∀ x : Hy Param, Ev (x ∈ K) → Style (p x) (m x) s M (d x))
    (pos : Ev (0 < B)) (huge : 1 ≺[Budget.level 1] B)
    (place : Ev (PlacementFamily K s d B H G))
    (close : ∀ (x : Hy Param) (z : Hy (V 4)), Ev (x ∈ K) → Ev (z ∈ Player.arena) →
      dist (gi (G x) z) (gi (d x).g z) ≺ 1) :
    ∃ q : Hy (Param → Player),
      Ev ((∀ x, (q x).toDrum = p x) ∧ PlayerFamily K q s P β shim (fun x => gi (G x))) ∧
      ∀ x : Hy Param, Ev (x ∈ K) →
        Player.Style (q x) s M (gi (G x)) ∧ Live (q x) (m x) s (gi (d x).g) (gi (G x))

end
end

end OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Rig.Play
