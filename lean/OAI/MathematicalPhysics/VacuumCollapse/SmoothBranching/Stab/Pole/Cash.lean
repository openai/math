module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stab.Pole.Mint
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stab.Pole.Projector
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stab.Pole.Rough
public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.Port.Control.SalonFuel
public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.StabRegAPI
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stab.Pole.Emitter
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stab.Laser.GlobalK.IVPoleFeed
import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.Laser.Dual.Teller
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.Budget.BudgetOps
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.GaugeDetection
import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Ultra.GBound
meta import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Names

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stab.Pole

open scoped Stabilization.Names

open_stabilization_methods

open Stabilization

/-!
# Paying for passive packet differences

Provider for `MintAPI`. We use the rough solver at a bordered pole,
with a smooth laser solve as a preconditioner on the slow part.
-/

set_option autoImplicit false

noncomputable section
section
open scoped Ultra.Grow Ultra.UPar
open Stabilization.Branching Stabilization.Branching.Stab Stabilization.Branching.Stab.Pole

open SmoothBranching.Ultra Stabilization.Branching.Ultra SmoothBranching.EAlg Stabilization.Branching.EAlg Pigment Iris SmoothBranching.Ground Stabilization.Branching.Ground
open SmoothBranching.Stab.Laser Stabilization.Branching.Stab.Laser SmoothBranching.Stab.Laser.Ray Stabilization.Branching.Stab.Laser.Ray SmoothBranching.Stab.Laser.GlobalK Stabilization.Branching.Stab.Laser.GlobalK SmoothBranching.Stab.Port.Control Stabilization.Branching.Stab.Port.Control
open scoped FastInstances Weyl.Fast Cx

local notation "G" => Ground (Ten ℝ)

lemma prompt_sub (P T : ℝ) (u v : G) (z : ℂ) :
    Probe.prompt P T (u-v) z = Probe.prompt P T u z - Probe.prompt P T v z :=
  Cx.ext fun w => by
    funext t
    simp [Probe.prompt, Emitter.send_apply, Probe.single, Emitter.times, smul_sub,
      Finset.sum_sub_distrib]

lemma prompt_smul (P T : ℝ) (a : ℝ) (u : G) (z : ℂ) :
    Probe.prompt P T (a • u) z = a • Probe.prompt P T u z :=
  Cx.ext fun w => by
    funext t
    simp [Probe.prompt, Emitter.send_apply, Probe.single, Emitter.times, smul_comm _ a,
      Finset.smul_sum]

variable [Base] [Layout]

section
variable {e : Cal.Env} {z : Hy ℂ} {δ : Hy ℝ} {w : Fin e.n × Fin e.n} {T : ℝ} {F : Tri.Triple G}
set_option quotPrecheck false in
local notation "P" => (Base.show0 e).P
local notation "t" => e.θ.tropical

omit [Base] [Layout] in
lemma negl {x : Hy ℝ} (h : ∀ n : ℕ, x ≲[pulse.sub] pulse.K⁻¹ ^ n) : x ≺₀[pulse.poly] 1 := by
  have : x ≺[pulse.poly] 1 := pulse.negl_iff.mpr fun n => by
    have h' := h (n+1)
    simp only [inv_pow, pow_succ] at h'
    ugrow [h', pulse.K_pos.mono fun h => pow_pos h n, pulse.K_sub]
  ugrow [this]

local notation "Q" => F Tri.Layer.hi - F Tri.Layer.mid

lemma fast [RegAPI] (h : Gift e δ w T F) (pos : 0 < P) (size : t+1 ≤ fee e.θ)
    (hz : ‖z‖ ≐ 1) :
    Probe.prompt P T (Q) z ≺₀g[pulse.poly, (DrumForce e.θ t (wide P)).cx] 1 := by
  have real (c : ℂ) : Probe.prompt P T (Q) z c ≺₀g[pulse.poly, DrumForce e.θ t (wide P)] 1 := by
    refine Dual.Theater.drum_of_iso (k := t) ?_ (Nat.le_succ _) (sub_le_self _ zero_le_one) ?_
    · filter_upwards [h.hi,h.mid] with _ hi mid l _ using
        Emitter.send_per (fun _ => (hi.sub (mid.of_le le_top)).per) _ _ _ _ l
    · refine GBound.iso_of_jet_rel (.of_forall (.Icc (by linarith))) fun x hx => ?_
      have small : x 0 ≲ 1 := bound_one_iff.mpr ⟨2*P, hx.mono fun hx =>
        abs_le.mpr ⟨(show -(2*P) ≤ -P by linarith only [pos]).trans hx.1, hx.2⟩⟩
      have short : Ev (Probe.single P T (Q)).Short := by
        filter_upwards [h.duration .hi, h.duration .mid] with _ hi mid _ l hl
        exact sub_eq_zero.mpr ((hi l hl).trans (mid l hl).symm)
      have jet (n : ℕ) : JetAt pulse.sub (t+1) (pulse.K⁻¹ ^ n)
          (Probe.prompt P T (Q) z c).uncurry x :=
        Emitter.jet pos (.const _) short
          (fun _ y => ((h.jet y).fast n).of_le (.of_forall size)) hz (.const _) (.const _) small
      exact ⟨(jet 0).cd, negl (fun n => (jet n).bound)⟩
  exact drum_valid.evValid.cx_iff.mpr ⟨real _,real _⟩

local notation "S" => δ⁻¹ • (F Tri.Layer.mid - F Tri.Layer.lo)

lemma slow (h : Gift e δ w T F) (pos : 0 < P) :
    Emitter.Charged pulse P (Probe.single P T (S)) := by
  refine Emitter.charged pos (.const _) ?_ fun _ y k =>
    (((h.jet y).slow k).const_smul (c := δ⁻¹) (.refl _)).mono ?_
  · filter_upwards [h.mid, h.lo, h.duration .mid, h.duration .lo] with _ mid lo f g
    refine ⟨fun _ => (mid.sub lo).smul _, fun _ l hl => ?_, by norm_num [Probe.single],
      by norm_num [Probe.single]⟩
    change δ⁻¹ • (F .mid l - F .lo l) = 0
    rw [f l hl, g l hl, sub_self, smul_zero]
  · ugrow []

lemma foot (h : Gift e δ w T F)
    (U : Set (V 4)) (op : IsOpen U)
    (sub : track (Base.show0 e).site.i (Layout.spot e (.win w)) T ⊆ U) :
    Ev (Ha.footprint (S) ⊆ U) := by
  filter_upwards [h.support .mid U op sub, h.support .lo U op sub] with _ f g x hx
  rcases tsupport_sub (F .mid).uncurry (F .lo).uncurry (tsupport_smul_subset_right
    (fun _ => δ⁻¹) _ hx.1) with a|a
  · exact f ⟨a,hx.2⟩
  · exact g ⟨a,hx.2⟩

omit [Base] [Layout] in
lemma annulus {r R : ℝ} (hz : Ev (‖z‖ ∈ Set.Icc (Real.exp r) R)) : ‖z‖ ≐ 1 := by
  ugrow [hz.mono And.left, hz.mono And.right, Real.exp_pos r]

end

variable [Keys] [Album.Base] [Plan] [Aperture.Data] [Fill.Rim]
    [CutD] [FixM] [Cusp.Engine] [Tracks] [Lamp] [Requested]
    [DarkAPI] [RoughAPI] [RegAPI]

public theorem mkMintAPI [Cal.SiteCore] [Cal.SiteData] [Stab.Stage] [Cal.HeaderFace]
    [StoryAPI] [RenderBaseAPI] [Layout.Basic] [Layout.ClearanceAPI] [PoolAPI] :
    MintAPI := by
  constructor
  intro e he p hp z hz δ small lower w T dur F h
  let P := (Base.show0 e).P
  have sz := annulus (hz.mono fun h => h.2.2.1)
  have r := RoughAPI.rough he hp
  have ⟨pos, size⟩ : 0 < P ∧ e.θ.tropical+1 ≤ fee e.θ := by
    obtain ⟨_, h⟩ := r.on.exists_point
    refine ⟨h.pos, ?_⟩
    unfold fee Iris.level Turf.tropical
    upar at h.valid.tower

  -- Send the mid-lo part through the laser.
  let S : Hy G := δ⁻¹ • (F .mid - F .lo)
  have fuel : Emitter.Fueled e (Probe.single P T S) :=
    (Salon.almanac he).fueled_of_charged (fun _ => .win w) (slow h pos) (fun _ U op sub =>
      foot h U op (by rw [dur]; exact sub))
  have target : Request.TargetOK (Base.show0 e) z (Probe.prompt P T S z) 0 :=
    .of_fuel fuel sz (.const _)
  obtain ⟨c, d, hc, hd⟩ := (DarkAPI.dark he).border r.lt (by
    filter_upwards [hz,r.power] with _ hz hr
    rwa [hr]) target
  obtain ⟨c₁,u,h₁,v,_⟩ := r.decode hz target hc hd

  -- Pay the remaining error by the rough solver only.
  have ne : Ev (‖z‖ ≠ 0) := by ugrow [sz]
  have twist : Ev (Cx.Twist P z (Probe.prompt P T (F .hi - F .mid) z)) :=
    ne.mono fun g => Emitter.send_twist _ pos (norm_ne_zero_iff.mp g) _
  obtain ⟨c₂,u',h₂,v'⟩ := r.subsidy hz twist (fast h pos size sz)

  refine ⟨u' + δ • u, c₂ + δ • c₁, ?_, ?_⟩
  · have f : ‖c₁-c‖ ≲[pulse.sub] 1 := by ugrow [h₁,pulse.sub_le]
    have g : ‖c₁‖ ≲[pulse.sub] 1 := by simpa using f.norm_add hc
    have j : ‖δ • c₁‖ ≺[pulse.sub] 1 := by
      simp only [← algebraMap_smul (R := ℝ) ℂ, norm_smul, Complex.coe_algebraMap,
        Complex.norm_real, Real.norm_eq_abs]
      ugrow [g,small]
    have i : ‖c₂‖ ≺[pulse.sub] 1 := by ugrow [h₂,pulse.sub_le]
    ugrow [i.norm_add j]
  · filter_upwards [v,v',lower,pulse.a_pos] with _ v v' h pos
    have g := v'.add (v.smul δ).kite
    dsimp only [S] at g
    rw [smul_add, ← prompt_smul, smul_inv_smul₀ (pos.trans_le h).ne',
      add_add_add_comm, prompt_sub, prompt_sub, sub_add_sub_cancel] at g
    rw [map_add, LinearMap.map_smul_of_tower]
    exact g

end

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.Stab.Pole.mkMintAPI

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stab.Pole
