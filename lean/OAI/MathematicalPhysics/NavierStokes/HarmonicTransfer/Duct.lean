module

public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.SlabsInTransverseCoordinate
public import OAI.Analysis.AsymptoticField.Vector
public import OAI.Analysis.AsymptoticField.Flow.Definition
import OAI.Analysis.AsymptoticField.Flow.Peano
import OAI.Analysis.AsymptoticField.TimeDuringRest
import OAI.Analysis.AsymptoticField.TwoSidedCutoffs
import OAI.Analysis.AsymptoticField.Transport
import Mathlib.Analysis.Calculus.Deriv.Prod

/-!
# Trajectories in a band

Existence between any two times, for a bounded nearly-internal
velocity field respecting collars. Useful e.g. for maximum principles;
doesn't assume wellposedness of the ODE.

* In a collar where normal velocity is zero, a level can't be crossed.
* Extend velocity to unrestricted vertical labels, using the starting
  label as an additional parameter. The clamp used in the extension
  is regular and remains inactive along any resulting trajectory.
* Existence now follows by Peano; the same extension can be used to
  obtain regular dependence of the flow given stability estimates.
-/

open OAI.Analysis.AsymptoticField Flow
open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section
namespace HarmonicTransfer.Asymptotic.CTraj
open Set

variable [Scale] {I : Set 𝓡} {s t : 𝓡} {p : 𝓡 → AsymptoticVector3} {v}

/-- A path touching a stationary open band stays at that level. -/
theorem stuck (hp : CTraj v p I) (hI : I.OrdConnected) (hs : s ∈ I) (ht : t ∈ I)
    {U} (hU : IsOpen U) (hm : p s 2 ∈ U)
    (hz : ∀ r ∈ I, p r 2 ∈ U → v r (p r) 2 = 0) :
    p t 2 = p s 2 := by
  obtain ⟨d, dpos, sub⟩ := Metric.nhds_basis_closedBall.mem_iff.mp (hU.mem_nhds hm)
  by_contra ne
  let e := min d ‖p t 2 - p s 2‖
  have epos : 0 < e := lt_min dpos (norm_pos_iff.mpr (sub_ne_zero.mpr ne))
  have seg := hI.uIcc_subset hs ht
  apply not_lt_of_ge (min_le_right d ‖p t 2 - p s 2‖)
  refine (hp.ni.apply 2).stay (f' := fun r => v r (p r) 2)
    (fun r hr => hasDerivWithinAt_pi.mp (hp.deriv _ hr) 2) seg epos.le
    (A := 0) (by rw [mul_zero]; exact epos) ?_
  intro r hr h
  rw [hz _ (seg hr) (sub (by simpa [dist_eq_norm] using h.trans (min_le_left ..))), norm_zero]

theorem same_side (hp : CTraj v p I) (hI : I.OrdConnected) (hs : s ∈ I) (ht : t ∈ I)
    {c U} (hU : IsOpen U) (hc : c ∈ U)
    (hz : ∀ r ∈ I, p r 2 ∈ U → v r (p r) 2 = 0) :
    (p s 2 ≤ c → p t 2 ≤ c) ∧ (c ≤ p s 2 → c ≤ p t 2) := by
  have barrier (h : c ∈ uIcc (p s 2) (p t 2)) : p t 2 = c := by
    have sub := hI.uIcc_subset hs ht
    obtain ⟨u, hu, rfl⟩ := ((hp.ni.mono sub).apply 2).ivt h
    exact stuck hp hI (sub hu) ht hU hc hz
  constructor
  · exact fun hs => le_of_not_gt fun ht => ht.ne' (barrier (mem_uIcc.mpr (.inl ⟨hs, ht.le⟩)))
  · exact fun hs => le_of_not_gt fun ht => ht.ne (barrier (mem_uIcc.mpr (.inr ⟨ht.le, hs⟩)))

end HarmonicTransfer.Asymptotic.CTraj

namespace HarmonicTransfer
namespace Band
open Analysis.AsymptoticField Set Function
open scoped Topology

variable [Scale]

/-- Spatial strip. -/
def space (b : Band) : Set AsymptoticVector3 := {x | x 2 ∈ b.dom}

lemma open_space (b : Band) : IsOpen b.space :=
  b.isOpen_dom.preimage (continuous_apply 2)

/-- Velocity bounds for existence of trajectories. -/
structure Duct (b : Band) (I : Set 𝓡) (v : 𝓡 × AsymptoticVector3 → AsymptoticVector3) : Prop where
  ord : I.OrdConnected
  ni : NearlyInternalOn v (I ×ˢ b.space)
  bounded : ∃ C : ℝ, ∀ q ∈ I ×ˢ b.space, ‖v q‖ ≤ C
  collar : ∀ q ∈ I ×ˢ b.space, q.2 2 ∈ b.rims → v q 2 = 0

/-- Amplification bounded on paths in this band. -/
def Ferries (b : Band) (I : Set 𝓡) (v : 𝓡 → AsymptoticVector3 → AsymptoticVector3) (C : ℝ) : Prop :=
  ∀ s ∈ I, ∀ t ∈ I, ∀ p, CTraj v p (uIcc s t) → MapsTo p (uIcc s t) b.space →
    LinStable (clin v p) s t C

/-- A smooth clamp in height depending on the initial height. -/
structure IsBaffle (b : Band) (g : 𝓡 × 𝓡 → 𝓡) : Prop where
  reg : Regular g
  mem {x} : x ∈ b.dom → ∀ y, g (x, y) ∈ b.dom
  same {x y} : y ∈ Icc b.lo b.hi ∨ y = x → (fun z => g (x, z)) =ᶠ[𝓝 y] id

theorem exists_baffle (b : Band) : ∃ g, b.IsBaffle g := by
  let r := cpowN (Real.log b.margin)
  have pos : 0 < r := cpowN_pos _
  have small : ‖r‖ ≤ b.margin := by simp [r, Real.exp_log b.margin_pos]
  obtain ⟨σ, reg, mem, eq⟩ :=
    exists_smooth_clamp (sub_lt_self _ pos) b.lo_le (lt_add_of_pos_right _ pos)
  let c x y := ccut r (y - x)
  refine ⟨fun (x, y) => (1 - c x y) * σ y + c x y * y, ?_, ?_, ?_⟩
  · have := regular_ccut r
    unfold c
    fun_prop
  · intro x hx y
    have mm : σ y ∈ b.dom :=
      b.ordConnected.out (b.add_mem b.lo_mem (by simpa : ‖-r‖ ≤ b.margin))
        (b.add_mem b.hi_mem small) (mem y)
    rcases le_or_gt ‖y - x‖ ‖r‖ with le | gt
    · exact b.ordConnected.convex mm (b.move_mem hx (le.trans small))
        (sub_nonneg.mpr (ccut_le_one ..)) (ccut_nonneg ..) (sub_add_cancel ..)
    · simpa [c, ccut_eq_zero_of_lt pos gt]
  · rintro x y (h | rfl)
    · filter_upwards [eq y h] with z hz
      simp only [hz, id_eq]
      ring
    filter_upwards [Metric.ball_mem_nhds y (norm_pos_iff.mpr pos.ne')] with z hz
    simp [c, ccut_eq_one_of_lt pos (by simpa [dist_eq_norm] using hz)]

def narrow (g : 𝓡 × 𝓡 → 𝓡) (p : AsymptoticVector3 × AsymptoticVector3) : AsymptoticVector3 :=
  update p.2 2 (g (p.1 2, p.2 2))

variable {b : Band} {g} (hg : b.IsBaffle g)
namespace IsBaffle
include hg

theorem narrow_regular : Regular (narrow g) := by
  apply RegularOn.pi
  intro i
  by_cases h : i = 2
  · subst i; simp only [narrow, update_self]
    exact hg.reg.comp (by fun_prop) (mapsTo_univ ..)
  · simp only [narrow, update_of_ne h]
    fun_prop

theorem narrow_mem {x} (hx : x ∈ b.space) (y) : narrow g (x, y) ∈ b.space := by
  simpa [space, narrow] using hg.mem hx (y 2)

theorem narrow_eq {x y : AsymptoticVector3} (hy : y 2 ∈ Icc b.lo b.hi ∨ y 2 = x 2) :
    (fun z => narrow g (x, z)) =ᶠ[𝓝 y] id := by
  filter_upwards [(continuous_apply 2).continuousAt.eventually (hg.same hy)] with z hz
  simp [narrow, hz]

end IsBaffle

variable {I : Set 𝓡} {v} (h : b.Duct I v) {s t : 𝓡}
include h

theorem Duct.walk (hs : s ∈ I) (ht : t ∈ I) {x} (hx : x ∈ b.space) :
    ∃ p, p s = x ∧ CTraj (curry v) p (uIcc s t) ∧ MapsTo p (uIcc s t) b.space := by
  obtain ⟨g, hg⟩ := b.exists_baffle
  let w u y := v (u, narrow g (x, y))
  have sub := h.ord.uIcc_subset hs ht
  obtain ⟨C, bound⟩ := h.bounded
  have ni : NearlyInternalOn (uncurry w) (uIcc s t ×ˢ univ) :=
    h.ni.comp (.prod NearlyInternalOn.id.fst
      (hg.narrow_regular.ni.comp (.prod (.const x) NearlyInternalOn.id.snd) (mapsTo_univ ..)))
      fun _ hr => ⟨sub hr.1, hg.narrow_mem hx _⟩
  obtain ⟨p, hp, eq⟩ := NearlyInternalOn.exists_traj ni (fun _ hu _ =>
    bound _ ⟨sub hu, hg.narrow_mem hx _⟩) x
  subst x
  let U := b.rims ∩ interior {z | g (p s 2, z) = z}
  have o : IsOpen U := b.open_rim.inter isOpen_interior
  have zero (r) (hr : r ∈ uIcc s t) (hm : p r 2 ∈ U) : w r (p r) 2 = 0 := by
    apply h.collar _ ⟨sub hr, hg.narrow_mem hx _⟩
    have eq := interior_subset hm.2
    change g _ = _ at eq
    simpa [narrow, eq] using hm.1
  have lo : b.lo ∈ U :=
    ⟨b.lo_rim, mem_interior_iff_mem_nhds.mpr (hg.same (.inl ⟨le_rfl, b.lo_le⟩))⟩
  have hi : b.hi ∈ U :=
    ⟨b.hi_rim, mem_interior_iff_mem_nhds.mpr (hg.same (.inl ⟨b.lo_le, le_rfl⟩))⟩
  have fix (r) (hr : r ∈ uIcc s t) : narrow g (p s, p r) = p r := by
    refine (hg.narrow_eq ?_).eq_of_nhds
    rcases rimsOr hx with rim | ⟨l, u⟩
    · right
      exact Asymptotic.CTraj.stuck hp ordConnected_uIcc left_mem_uIcc hr o
        ⟨rim, mem_interior_iff_mem_nhds.mpr (hg.same (.inr rfl))⟩ zero
    · left
      exact ⟨(Asymptotic.CTraj.same_side hp ordConnected_uIcc left_mem_uIcc hr o lo zero).2 l.le,
        (Asymptotic.CTraj.same_side hp ordConnected_uIcc left_mem_uIcc hr o hi zero).1 u.le⟩
  refine ⟨p, rfl, ⟨hp.ni, fun r hr => ?_⟩, fun r hr => ?_⟩
  · rw [curry, ← fix r hr]
    exact hp.deriv r hr
  · rw [← fix r hr]
    exact hg.narrow_mem hx _

theorem Duct.freeze
    (hs : s ∈ I) (ht : t ∈ I) {p} (hp : CTraj (curry v) p (uIcc s t))
    (hm : MapsTo p (uIcc s t) b.space)
    (hr : p s 2 ∈ b.rims ∨ p t 2 ∈ b.rims) :
    p s 2 = p t 2 := by
  have key {a z} (ha : a ∈ uIcc s t) (hz : z ∈ uIcc s t) (e : p a 2 ∈ b.rims) :=
    Asymptotic.CTraj.stuck hp ordConnected_uIcc ha hz b.open_rim e
      (fun u hu => h.collar (u, p u) ⟨h.ord.uIcc_subset hs ht hu, hm hu⟩)
  exact hr.elim (fun l => (key left_mem_uIcc right_mem_uIcc l).symm)
    (key right_mem_uIcc left_mem_uIcc)

end Band

end HarmonicTransfer

end

end OAI.MathematicalPhysics.NavierStokes
