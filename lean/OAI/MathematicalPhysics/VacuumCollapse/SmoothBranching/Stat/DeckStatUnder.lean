module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stat.End
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Render.Gas.Core
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.EAlg.GeometryAPI
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Render.Gas.GasConservation
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Render.SphereStress

/-!
# Cylinder input for closure

Given the effective album of Statistical Realization, read off the cylinder
properties used in closing the deck (`Cache.make`): regularity, physical
brightness transport and Einstein gas equation (latter in prescribed zone).
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stat

open scoped VacuumCollapse.Extensions.Matrix

set_option autoImplicit false

sb_fix_matrix

section

open Filter Cyl DeckStat Render Render.Gas
open scoped ContDiff Topology Matrix.Norms.Elementwise
open scoped FastInstances FastInstances.Elementwise

variable {n j : ℕ}

/-- Given a normalized transport solution with regularity. -/
lemma radiant {g : Tensor} {B : Launch} {U : Light}
    (s : Sol g B U) (reg : IsPhase 2 n U)
    (hs : Cyl.Good g) {x : V 4} (hx : x ≠ 0)
    (hc : DifferentiableAt ℝ (met g) x) :
    Radiant n (met g) (phys U) x where
  homo := promote_homo 2 U x
  zero := by simp [phys]
  cd hp := contDiffAt_promote (k := 2) hx hp (reg.contDiffAt hx)
  liouville {p} hp := by
    apply (mul_eq_zero.mp ?_).resolve_left (rad_eq_zero.not.mpr hx)
    rw [liouville_phys hc ((eventually_ne_nhds hx).mono hs) hx hp
      ((s.phase.contDiffAt hx).differentiableAt one_ne_zero),
      phys, s.eq _ _ hx (dir_eq_zero.not.mpr hp), zero_div]

lemma launch {μ : Album} (h : μ.Good j) {a} (ha : a ∈ μ.K) :
    (phaseGauge 1 j).mem (μ.σ a).2 := by
  obtain ⟨c, hc⟩ := h.mem ha
  exact ⟨c, hc.2.2⟩

lemma squared {L : Launch} (hl : (phaseGauge 1 j).mem L) :
    (phaseGauge 2 j).mem (L ^ 2) := by
  rw [sq]
  obtain ⟨_, h⟩ := hl
  exact ⟨_, PhaseBall.mul h h⟩

lemma regular_light {y : Seed}
    (mc : (cdGauge j).mem y.1) (l : (phaseGauge 1 j).mem y.2)
    (s : Sound j y.1) (hj : 8 ≤ j) (hn : n + 1 ≤ j) :
    let B := y.2 ^ 2
    let U := light y.1 B
    Sol y.1 B U ∧ IsPhase 2 n U := by
  refine ⟨s.sol (phase_mem_lower (squared l) (by omega)), ?_⟩
  obtain ⟨r, mr⟩ := (srcG_mem (d := y)).mpr ⟨mc, l⟩
  obtain ⟨_, hb⟩ := (s.law₁ (phase_mem_lower l hj)).reg (by omega) ⟨r, srcG_lower hn mr⟩
  exact hb.1.1

public lemma seed_under [CoreAPI] [CurvatureAPI] [EAlg.GeometryAPI]
    {y : Seed} {α : ℝ} {zone : Set (V 4)} {p : ℕ}
    (mc : (cdGauge j).mem y.1) (l : (phaseGauge 1 j).mem y.2)
    (hp : 0 < p) (e : Echo p y.1) (gentle : Damping.Gentle j y.1)
    (hs : Cyl.Good y.1) (eqn : ExactSeed α y)
    (z : ∀ x ∈ zone, x ≠ 0 → x ∈ region α)
    (hj : 8 ≤ j) (hn : n + 1 ≤ j) :
    Plan.Under n zone (met y.1) (phys (light y.1 (y.2 ^ 2))) := by
  have reg : IsCd j y.1 := by obtain ⟨_,h⟩ := mc; exact h.isCd
  have hc {x} (hx : x ≠ 0) : ContDiffAt ℝ j (met y.1) x :=
    EAlg.mat.contDiff.contDiffAt.comp x (reg.contDiffAt hx)
  obtain ⟨s,r⟩ := regular_light mc l
    (sound_of_echo hj hp e (reg.of_le (by exact_mod_cast hj)) gentle) hj hn
  have cd {x} (hx : x ≠ 0) : ContDiffAt ℝ n (met y.1) x :=
    (hc hx).of_le (by exact_mod_cast Nat.le_of_succ_le hn)
  have f {x} (hx : x ≠ 0) : Radiant n (met y.1) (phys (light y.1 (y.2 ^ 2))) x :=
    radiant s r hs hx ((hc hx).differentiableAt (by simp; omega))
  refine ⟨cd, fun hx => hs _ hx, f,
    fun hx => cd_tensor (cd hx) (hs _ hx) (fun _ => (f hx).cd) (WithTop.coe_le_coe.mpr le_top), ?_⟩
  have c2 : IsCd 2 y.1 := reg.of_le (by exact_mod_cast show 2 ≤ j by omega)
  exact fun x hx hz => (exactSeed_iff (y := y) hs c2 r.profile).mp eqn x (z x hz hx)

lemma under [CoreAPI] [CurvatureAPI] [EAlg.GeometryAPI]
    {μ : Album} (h : μ.Good j) {a} (ha : a ∈ μ.K)
    (hj : 8 ≤ j) (hn : n + 1 ≤ j) :
    Plan.Under n (region μ.α) (met (μ.g a)) (μ.b a) :=
  seed_under (y := μ.σ a) (h.g_mem ha) (launch h ha) h.hp (h.echo ha) (h.gentle ha)
    (h.good ha) (h.reg ha).exactSeed (fun _ hx _ => hx) hj hn

public theorem makeUnder [CoreAPI] [CurvatureAPI] [EAlg.GeometryAPI] : UnderAPI where
  under n := ⟨max 8 (n+1), fun _ h _ g => under g g.anchor
    ((le_max_left ..).trans h) ((le_max_right ..).trans h)⟩

end

public section
scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.Stat.makeUnder

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stat
