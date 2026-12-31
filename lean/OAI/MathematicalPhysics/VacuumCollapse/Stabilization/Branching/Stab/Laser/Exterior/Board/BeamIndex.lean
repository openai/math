module

public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.Laser.Exterior.Board.Audio
meta import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Names

namespace OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.Laser.Exterior.Board

open scoped Names

open_stabilization_methods

/-!
# Actual LC field

Distinguish the field input from the stem. In zoom expansions,
the operator follows the actual field in the sector, with ray
evaluation via the regular stem.
-/

set_option autoImplicit false

@[expose] public section
noncomputable section

open scoped Extensions.Matrix
open SmoothBranching SmoothBranching.Stab SmoothBranching.Stab.Laser
  SmoothBranching.Stab.Laser.Exterior

open Filter Set SmoothBranching.Ultra SmoothBranching.Stab.Laser.Next SmoothBranching.Stab.Laser.Ray Branching.Wedge SmoothBranching.Wedge Branching.WJ SmoothBranching.WJ Branching.EAlg SmoothBranching.EAlg
open scoped Topology Real ContDiff Matrix Matrix.Norms.Elementwise
open scoped SmoothBranching.FastInstances SmoothBranching.FastInstances.Elementwise
sb_fix_matrix

set_option genInjectivity false
set_option genSizeOf false
attribute [local irreducible] AllJetAt

variable {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]
variable {U : Set P} {p : Hy P}

variable {θ : Turf}

def gInput (B : Board θ) (l : Lilt θ) : Cusp.Input θ :=
  (B.muted l).inputWith l.g

def dgInput (B : Board θ) (dl : Lilt θ) : Cusp.Input θ :=
  (B.muteVar dl).inputWith dl.g

def actualLC (B : Board θ) (l : Lilt θ) :=
  withRay (B.gInput l).alc (B.stem l).alc

def dActualLC (B : Board θ) (l dl : Lilt θ) :=
  withRay ((B.gInput l).dalc (B.dgInput dl)) ((B.stem l).dalc (B.dStem dl))

lemma gInput_u (B : Board θ) (l) : (B.gInput l).u.uncurry = l.g :=
  Capsule.Packet.inputWith_u ..

lemma dgInput_u (B : Board θ) (dl) : (B.dgInput dl).u.uncurry = dl.g :=
  Capsule.Packet.inputWith_u ..

section

variable {S : Sector} {x : Sp}
variable {f g : Sp → LC SymIx ℝ}

lemma rayLC (f g : Sp → LC SymIx ℝ) : redLC (withRay f g) = redLC g := by
  funext t; simp [redLC,withRay]

lemma off_rayLC (hx : x ∈ S.domain) :
    withRay f g x = f x :=
  ite_eq_right (by intro e; have t := hx.2.2.2; simp [e,Sector.ρ] at t)

end

variable {S : Sector} {A : Hy (ℝ → ℝ)} {δ : ℝ}

lemma zoom_change {f g l : Hy (P → Sp → LC SymIx ℝ)}
    (h : JointZoom .base U S A δ (fun q => withRay (f q) (l q)))
    (ho : IsOpen U) (hs : S.Valid)
    (eq : Ev (∀ q ∈ U, EqOn (g q) (f q) S.domain)) :
    JointZoom .base U S A δ (fun q => withRay (g q) (l q)) where
  slice p hp := by
    refine (h.slice p hp).congr ?_ (.of_forall (by intro; rw [rayLC,rayLC]; exact fun _ _ => rfl))
    filter_upwards [eq,hp] with _ e hp
    intro x hx
    rw [off_rayLC hx,off_rayLC hx,e p hp hx]
  red p t hp ht := by simpa only [rayLC] using h.red p t hp ht
  error {p k x} hp hx := by
    refine (h.error hp hx).congr ?_
    filter_upwards [eq,hp,hx.domain] with _ e hp hx
    have i := (S.r.contDiff_roll (k := 0) k).continuous.continuousAt.eventually
      (hs.isOpen_domain.eventually_mem hx)
    filter_upwards [(ho.eventually_mem hp).prodMk_nhds i] with q h
    simp only [Frame.Rates.zLC, off_rayLC h.2, e _ h.1 h.2, topLC, rayLC]

section
open SmoothBranching.Extensions

variable {i j u v : Cusp.Input θ} {x : Sp}

structure CopyAt (i j : Cusp.Input θ) (x : Sp) : Prop where
  slot : i.q = j.q
  settings : i.s = j.s
  field : i.u.uncurry =ᶠ[𝓝 x] j.u.uncurry

open Branching.Frame SmoothBranching.Ultra.Frame SmoothBranching.Frame

lemma CopyAt.alc (h : CopyAt i j (chart i.frame x)) :
    i.alc x = j.alc x := by
  simp only [Cusp.Input.alc,Cusp.Input.al,Cusp.Input.lc,Cusp.Input.env,h.settings,j2_congr h.field]
  rw [show i.frame = j.frame from by funext; simp only [Cusp.Input.frame,h.slot]]

lemma CopyAt.dalc (h : CopyAt i j (chart i.frame x))
    (d : CopyAt u v (chart i.frame x)) :
    i.dalc u x = j.dalc v x := by
  have k : Tendsto (fun s : ℝ => chart (i + s • u).frame x) (𝓝 0) (𝓝 (chart i.frame x)) := by
    have c : ContDiffAt ℝ 0 (fun s : ℝ => (i + s • u).frame (x 0)) 0 :=
      contDiffAt_const.add (contDiffAt_id.smul contDiffAt_const)
    simpa using! (contDiffAt_const (c := x 0) |>.tx
      (Slot.cd_X c (contDiffAt_const (c := sp x)))).continuousAt.tendsto
  unfold Cusp.Input.dalc
  apply EventuallyEq.deriv_eq
  filter_upwards [k.eventually h.field.eventuallyEq_nhds, k.eventually d.field.eventuallyEq_nhds]
    with s e f
  exact CopyAt.alc ⟨congrArg₂ (· + s • ·) h.slot d.slot,
    congrArg₂ (· + s • ·) h.settings d.settings, e.add (f.const_smul s)⟩

end

end
end

end OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.Laser.Exterior.Board
