module

public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.Port.KWF.Mist
public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.Port.KWF.API
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stab.Pigment.Spray
meta import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Names

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stab.Port.KWF

open scoped Stabilization.Names

open_stabilization_methods

open Stabilization

/-!
# Kernel identities for passive smooth sky sends

We first identify the geometric segment hypotheses, then test the push
against sequences representing the two measurements.

-/

set_option autoImplicit false
set_option genInjectivity false
set_option genSizeOf false

@[expose] public section
noncomputable section

open scoped VacuumCollapse.Extensions.Matrix
open Stabilization.Branching Stabilization.Branching.Stab Stabilization.Branching.Stab.Port
  Stabilization.Branching.Stab.Port.KWF
open Set Filter MeasureTheory
open Ultra SmoothBranching.Stab.Port Stabilization.Branching.Stab.Port SmoothBranching.Stab.Port.Control Stabilization.Branching.Stab.Port.Control Bichar SmoothBranching.EAlg Stabilization.Branching.EAlg
open scoped Topology ContDiff Matrix Matrix.Norms.Elementwise
open scoped FastInstances FastInstances.Elementwise

sb_fix_matrix

open Pigment Distr

attribute [local instance] calculus_thm parameters_thm

local notation "G" => Ten ℝ

variable {e : Cal.Env} {n : ℕ} {b : Scope e n} {z : Sky} {T : ℝ}

local notation "q" => b.s.u.uncurry

lemma Trip.cruise [Cal.SiteCore] (h : Trip b z T) (p : b.Hut) : Cruise b.s z T := by
  refine ⟨⟨h.pos,h.warm.livesTo,?_⟩,h.ne,?_,h.outside⟩
  · rintro _ ⟨d,hd,rfl⟩
    let x := (move b.g d z).1
    have hx : x ∈ b.warm := (h.throughAt hd).finish
    have r : ∀ᶠ y in 𝓝 x, rad (sp y) < 0.12 :=
      (continuous_rad.comp continuous_sp).continuousAt.eventually (gt_mem_nhds hx.2.1)
    filter_upwards [r,hx.2.2.2] with y hy sm
    have m : b.g y = Reduced.decode (q y) :=
      p.west (show sp y ∈ Ha.ki from hy.le.trans (by norm_num))
    exact ⟨hy, (Reduced.sliced_decode _).mp (m ▸ (p.regular hy).sliced), m, sm⟩
  · rintro _ ⟨d,hd,rfl⟩
    exact (h.throughAt hd).finish.1

lemma trip_of_cruise (h : Cruise b.s z T) : Trip b z T := by
  have mx {s} (hs : s ∈ uIcc z.t (z.t + T)) :
      (z.atTime b.g s).1 ∈ track b.g z T := by
    obtain ⟨d,rfl⟩ : ∃ d, z.t + d = s := ⟨_, add_sub_cancel ..⟩
    rw [Sky.LivesFor.elapsed_mem, uIcc_of_le h.pos.le] at hs
    exact ⟨d,hs,rfl⟩
  refine ⟨lt_add_of_pos_right _ h.pos, h.ne, ?_, h.outside, fun s hs => ?_⟩
  · exact Sky.throughTo_iff.mpr ⟨h.lives, fun _ hi =>
      ⟨h.punctured (mx hi), (h.path (mx hi)).self_of_nhds.1⟩⟩
  · have hi := Icc_subset_uIcc hs
    refine ⟨?_, (h.path (mx hi)).mono fun _ hx => hx.2.2.2⟩
    have hm := (h.toStroke.wet.sky.sub hi).finish
    filter_upwards [isOpen_interior.mem_nhds hm] with _ HX
    simpa using cd_region HX

variable {ρ : Sky → ℝ}

private lemma brief (h : Spray ⊤ b.g q T ρ) : Brief (Pigment.send b.g q T ρ) := by
  have c := (h.plume_compact.image continuous_fst).image (continuous_apply 0)
  obtain ⟨s,hs⟩ := c.bddBelow
  obtain ⟨t,ht⟩ := c.bddAbove
  exact ⟨h.profile,
    ⟨s-1, fun _ hu => h.silent fun _ hx =>
      ne_of_gt (lt_of_lt_of_le (lt_of_le_of_lt hu (sub_one_lt _)) (hs ⟨_,hx,rfl⟩))⟩,
    ⟨t+1, fun _ hu => h.silent fun _ hx =>
      ne_of_lt (lt_of_le_of_lt (ht ⟨_,hx,rfl⟩) (lt_of_lt_of_le (lt_add_one _) hu))⟩⟩

private lemma flash_eq (w : V 4 → G) :
    (∫ s in Icc 0 T, b.weight z s (w (b.path z s))) = flash b.g q w T z := by
  refine setIntegral_congr_fun measurableSet_Icc fun s _ => ?_
  have ee : b.emitCoef z (z.t + s) = stress b.g q s (move b.g s z) := by
    unfold Scope.emitCoef
    rw [show 2*(z.t + s)-2*z.t = 2*s by ring]
    rfl
  rw [Scope.weight, ee]
  exact dotProduct_comm (stress b.g q s (move b.g s z)) (w (b.path z s))

namespace Terrain
open SmoothBranching.Extensions
open Stabilization.Branching.Stab.Port.KWF.Terrain

attribute [local instance] sky_haar

variable [Tracks] [Cal.SiteCore] (p : Terrain b)
include p

local notation "K" => tsupport ρ

private lemma paired (h : Spray ⊤ b.g q T ρ) (ht : ∀ y ∈ K, Trip b y T)
    {u : Sq (V 4 → G)} {L : Ground G → ℝ} (r : b.Represents u L) (f : Sky → ℝ)
    (hu : ∀ y ∈ K, Shoots (Icc 0 T) u (b.path y) ∧
      Distr.line (Icc 0 T) u (b.path y) (b.weight y) = f y) :
    L (Pigment.send b.g q T ρ) = ∫ y in K, ρ y * f y := by
  have ck : IsCompact K := h.compact
  have test : Distr.Test (smear b.g q T ρ) univ :=
    ⟨h.cd_smear,h.compact_smear,subset_univ _⟩
  rw [← r.pair test (brief h) (fun x hx => h.central
    (lt_of_le_of_lt (norm_le_rad _) ((p.hut.radius hx).trans (by norm_num))))]
  have integ : (∫ y in K, ρ y * Distr.line (Icc 0 T) u (b.path y) (b.weight y))
      = ∫ y in K, ρ y * f y :=
    setIntegral_congr_fun ck.measurableSet fun y hy => by rw [(hu y hy).2]
  rw [← integ, dotPair]
  let v : Sq (Sky → ℝ) := fun y => ρ y * ∫ s in Icc 0 T, b.weight y s (u (b.path y s))
  apply Conv.sqlim_eq
  refine (conv_integral_tends (v := @v) ck (fun y hy => h.cd.contDiffAt.tendsCAt.mul
    ((hu y hy).1.line_tends (p.pathSm (ht y hy)) (p.weightSm (ht y hy))))).2.congr ?_
  intro i
  have cu (x : V 4) : ContinuousAt u x := (r.weak x).reps.cd.continuousAt
  calc
    _ = ∫ y in K, ρ y * flash b.g q u T y :=
      setIntegral_congr_fun ck.measurableSet fun _ _ => congrArg _ (flash_eq u)
    _ = ∫ y, ρ y * flash b.g q u T y :=
      setIntegral_eq_integral_of_forall_compl_eq_zero fun _ hy =>
        mul_eq_zero_of_left (image_eq_zero_of_notMem_tsupport hy) _
    _ = _ := (h.pair (fun x _ => cu x)).symm.trans
      (integral_congr_ae (.of_forall fun _ => dotProduct_comm _ _))

private lemma unstable (h : Spray ⊤ b.g q T ρ)
    (ht : ∀ y ∈ K, Trip b y T) (ho : K ⊆ b.O) :
    b.B (Pigment.send b.g q T ρ) = ∫ y, ρ y • b.S y := by
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := K)]
  swap
  · intro y hy
    rw [image_eq_zero_of_notMem_tsupport hy, zero_smul]
  have c : ContinuousOn (fun y => ρ y • b.S y) K := fun _ hy =>
    (h.cd.continuous.continuousAt.smul
      (p.reply.S_sm (ho hy)).cd.continuousAt).continuousWithinAt
  ext j
  let v : V n := Pi.single j 1
  have e := p.paired h ht (p.testing.B v) (fun y => b.S y ⬝ᵥ v)
    (fun y hy => p.reply.B_line (ho hy) (ht y hy) v)
  simp only [v,dotProduct_single_one] at e
  rw [e]
  exact (ContinuousLinearMap.proj (R := ℝ) j).integral_comp_comm
    (c.integrableOn_compact (μ := volume) h.compact)

lemma sends : KernelSends b (kernel b) := by
  intro z hz T cruise
  obtain ⟨U,⟨nh,c⟩,sub⟩ := (compact_basis_nhds z).mem_iff.mp
    ((p.trip_ev (trip_of_cruise cruise)).and (p.geom.O.isOpen.mem_nhds hz))
  refine ⟨U,nh,fun ρ cd support => ?_⟩
  have ht : ∀ y ∈ tsupport ρ, Trip b y T := fun _ hy => (sub (support hy)).1
  have h : Spray ⊤ b.g q T ρ :=
    ⟨cruise.pos,cd,c.of_isClosed_subset (isClosed_tsupport _) support,
      fun hy => ((ht _ hy).cruise p.hut).toStroke.wet⟩
  refine ⟨p.unstable h ht (fun _ hy => (sub (support hy)).2), fun w hw away => ?_⟩
  refine (p.paired h ht (p.testing.R hw) (fun y => kernel b y w)
    (fun y hy => p.hearsR hw (ht y hy) (away y hy))).trans ?_
  exact setIntegral_eq_integral_of_forall_compl_eq_zero fun _ hy =>
    mul_eq_zero_of_left (image_eq_zero_of_notMem_tsupport hy) _

end Terrain

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stab.Port.KWF
