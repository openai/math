module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Data.LaunchVac
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManTends
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManRadius
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PDE.CBall
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Constraint.ConstraintAdj
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.FastInstances.FastInstances

/-!
Room insertion (§21). Shared interfaces, independent of AF or spacetime arguments.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section

noncomputable section

namespace BlackHoleFormation.Joint
open SmoothBranching
open scoped Extensions.Matrix

open Filter Set SmoothBranching.PDE
open scoped ContDiff Topology SmoothBranching.FastInstances
open scoped Matrix Matrix.Norms.Elementwise SmoothBranching.FastInstances.Elementwise
sb_fix_matrix

/-- Coordinate ball, radius in the Euclidean norm `rad`. -/
structure Ball where
  c : V 3
  r : ℝ
  pos : 0 < r

def Ball.disk (B : Ball) := {x | rad (x - B.c) < B.r}

def Ball.closed (B : Ball) := {x | rad (x - B.c) ≤ B.r}

/-- Larger disk for specifying donors. -/
def Ball.outer (B : Ball) := {x | rad (x - B.c) < 4 * B.r}

/-- Donors need to look Euclidean here. -/
def Ball.rim (B : Ball) := {x | B.r < rad (x - B.c) ∧ rad (x - B.c) < 4 * B.r}

structure SmoothVacOn (U : Set (V 3)) (d : Data) : Prop where
  cd : ContDiffOn ℝ ∞ d U
  vac : ∀ x ∈ U, d.VacAt x

namespace Insert

def shell (c : V 3) (a b : ℝ) :=
  {x | a ≤ rad (x - c) ∧ rad (x - c) ≤ b}

def NoAdj (w : Data) (U : Set (V 3)) : Prop :=
  ∀ y, Constraint.AdjKernel 0 w y U → EqOn y 0 U

def Witness (w : Data) (D : Set (V 3)) : Prop :=
  ∃ U : Set (V 3), IsOpen U ∧ U.Nonempty ∧ U ⊆ D ∧ NoAdj w U

structure Donor (B : Ball) (n : ℕ) (ε : ℝ) (v : Data) : Prop extends
    SmoothVacOn B.outer v where
  small : CBall n B.rim (v - Data.euclidean) ε

/-- Donors smooth in a finite-dimensional family. -/
structure Donors (B : Ball) (n : ℕ) (ε : ℝ) {d : ℕ} (S : Set (V d))
    (v : V d → Data) : Prop where
  each : ∀ p ∈ S, Donor B n ε (v p)
  joint : ContDiffOn ℝ ∞ (Function.uncurry v) (S ×ˢ B.outer)

/-- Same as the base off K; moreover small perturbations still agree there with small
perturbations of the base. These properties are formulated on smooth vacuum data without
regard to behavior at infinity: in applications to compact K, the exterior agreement lets
one carry along additional conditions on tails. -/
structure Over (w : Data) (K : Set (V 3)) (u : Data) : Prop where
  vac : u.SmoothVac
  agree : EqOn u w Kᶜ
  restore {I : Type} {l : Filter I} {v : I → Data}
    (hv : ∀ᶠ i in l, (v i).SmoothVac) (ht : TendsCOn ∞ l v u univ) :
    ∃ z : I → Data, TendsCOn ∞ l z w univ ∧
      ∀ᶠ i in l, (z i).SmoothVac ∧ EqOn (v i) (z i) Kᶜ

/-- Disjoint balls in K admitting exact surgery for all donors at the given tolerance. -/
structure Ports (w : Data) (K : Set (V 3)) {ι : Type} (B : ι → Ball)
    (n : ℕ) (ε : ℝ) : Prop where
  pos : 0 < ε
  radii : ∀ i, 4 * (B i).r < 1
  sub : ∀ i, (B i).closed ⊆ K
  disjoint : Pairwise fun i j => Disjoint (B i).closed (B j).closed
  fill {d : ℕ} {S : Set (V d)} (ho : IsOpen S) (v : ι → V d → Data)
    (hv : ∀ i, Donors (B i) n ε S (v i)) :
    ∃ u : V d → Data,
      ContDiffOn ℝ ∞ (Function.uncurry u) (S ×ˢ univ) ∧
      ∀ p ∈ S, Over w K (u p) ∧ ∀ i, EqOn (u p) (v i p) (B i).closed

structure Room (w : Data) (K : Set (V 3)) : Prop where
  ports (ι : Type) [Finite ι] : ∃ (B : ι → Ball), ∃ n ε, Ports w K B n ε

end Insert

namespace Ball

variable (B : Ball)

theorem disk_sub : B.disk ⊆ B.closed := fun _ => le_of_lt (b := B.r)

theorem closed_sub : B.closed ⊆ B.outer :=
  fun _ hx => lt_of_le_of_lt (b := B.r) hx (by linarith [B.pos])

theorem rim_sub : B.rim ⊆ B.outer := fun _ hx => hx.2

theorem isOpen_disk : IsOpen B.disk :=
  isOpen_lt (continuous_rad.comp (continuous_id.sub continuous_const)) continuous_const

theorem isOpen_outer : IsOpen B.outer :=
  isOpen_lt (continuous_rad.comp (continuous_id.sub continuous_const)) continuous_const

theorem isOpen_rim : IsOpen B.rim :=
  (isOpen_lt continuous_const (continuous_rad.comp
    (continuous_id.sub continuous_const))).inter B.isOpen_outer

theorem center_mem : B.c ∈ B.disk := by
  simpa [disk] using B.pos

theorem compact_closed : IsCompact B.closed :=
  (Homeomorph.subRight B.c).isCompact_preimage.mpr (isCompact_rad_le _)

end Ball

namespace Insert

theorem compact_shell (c : V 3) (a b : ℝ) : IsCompact (shell c a b) :=
  ((Homeomorph.subRight c).isCompact_preimage.mpr (isCompact_rad_le b)).inter_left
    (isClosed_le continuous_const (continuous_rad.comp
      (continuous_id.sub continuous_const)))

theorem Witness.mono {w : Data} {D D' : Set (V 3)} (h : Witness w D)
    (s : D ⊆ D') : Witness w D' := by
  obtain ⟨_, o, n, b, h⟩ := h
  exact ⟨_, o, n, b.trans s, h⟩

theorem Donor.const {B : Ball} {n : ℕ} {ε : ℝ} {v : Data} (h : Donor B n ε v)
    {d : ℕ} (S : Set (V d)) : Donors B n ε S (fun _ => v) :=
  ⟨fun _ _ => h, h.cd.comp contDiff_snd.contDiffOn fun _ hx => hx.2⟩

end Insert

theorem _root_.OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Data.SmoothVac.on {w : Data} (h : w.SmoothVac)
    (U : Set (V 3)) : SmoothVacOn U w :=
  ⟨h.cd.contDiffOn, fun x _ => h.vac x⟩

theorem SmoothVacOn.univ {w : Data} (h : SmoothVacOn univ w) : w.SmoothVac :=
  ⟨contDiffOn_univ.mp h.cd, fun x => h.vac x trivial⟩

theorem SmoothVacOn.mono {w : Data} {U U' : Set (V 3)} (h : SmoothVacOn U w)
    (s : U' ⊆ U) : SmoothVacOn U' w :=
  ⟨h.cd.mono s, fun x hx => h.vac x (s hx)⟩

namespace Insert

/-- Internal step for making room. Supported surgery creates a flat disk. -/
class FlattenAPI : Prop where
  flatten {w : Data} {c : V 3} {a b : ℝ} (ha : 0 < a) (hab : a < b)
    (hw : w.SmoothVac) (wit : Witness w (shell c a b)) :
    ∃ z : Data, z.SmoothVac ∧ EqOn z w {x | b < rad (x - c)} ∧
      z =ᶠ[𝓝 c] Data.euclidean

/-- Breaking local Killing symmetries (§21.3a). -/
class GenericAPI : Prop where
  perturb {w : Data} {D : Set (V 3)} {c : V 3} (hw : w.SmoothVac)
    (hD : IsCompact D) (hc : c ∉ D) (wit : Witness w D) :
    ∃ (K : Set (V 3)) (v : ℕ → Data),
      IsCompact K ∧ TendsCOn ∞ atTop v w univ ∧ ∀ i,
      (v i).SmoothVac ∧ EqOn (v i) w Kᶜ ∧
        ∃ U ∈ 𝓝 c, ∀ T ⊆ U, (interior T).Nonempty → Witness (v i) T

/-- Room insertion including generic preperturbation (§21.3a,b). -/
class API : Prop where
  room {w : Data} {D K : Set (V 3)} {c : V 3} (hw : w.SmoothVac)
    (hD : IsCompact D) (hc : c ∉ D) (wit : Witness w D) (hk : c ∈ interior K) :
    ∃ (C : Set (V 3)) (v : ℕ → Data),
      IsCompact C ∧ TendsCOn ∞ atTop v w univ ∧ ∀ i,
      (v i).SmoothVac ∧ EqOn (v i) w Cᶜ ∧ Room (v i) K

end Insert

end BlackHoleFormation.Joint

end
end

end OAI.MathematicalPhysics.VacuumCollapse
