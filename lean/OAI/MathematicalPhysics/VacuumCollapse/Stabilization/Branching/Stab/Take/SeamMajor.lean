module

public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.SeamLaw
public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.StabSeamVenue
meta import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Names

namespace OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.Take

/-!
# Locality and translation lemmas for linear song flows
-/

set_option autoImplicit false

@[expose] public section
noncomputable section

open SmoothBranching SmoothBranching.Stab

open Set Branching.EAlg SmoothBranching.EAlg
open scoped SmoothBranching.FastInstances SmoothBranching.Weyl.Fast

class LawMajor [Cusp.Engine] [Tracks] : Prop where
  /-- If the body vanishes on an interval and tape and rates vanish,
  then so does each remainder slice there. -/
  silent {θ : Turf} {τ : Take θ} {fb : Bool} {s : Song θ} {T : Set ℝ} {t : ℝ}
    (h : τ.Basic) (hs : τ.TuneOn fb T s) (hT : Ground.Span T)
    (hr : s.rates = 0) (hp : s.tape = 0) (hu : EqOn s.u 0 T)
    (hq : EqOn s.slots 0 T) (ht : t ∈ T) :
    τ.slice t s = 0
  /-- Translate to an earlier or later prepared interval. -/
  shift {θ : Turf} {τ : Take θ} {fb : Bool} {a z : ℝ} {n : ℤ} {s : Song θ}
    (h : τ.Basic) (haz : a < z) (ha : τ.Start fb a)
    (hs : τ.FlowOn fb (Icc (a + n * τ.P) (z + n * τ.P)) s) :
    τ.FlowOn fb (Icc a z) (Song.shift τ.P n s)
  slice_shift {θ : Turf} {τ : Take θ} {fb : Bool} {a z t : ℝ} {n : ℤ} {s : Song θ}
    (h : τ.Basic) (haz : a < z) (ha : τ.Start fb a)
    (hs : τ.FlowOn fb (Icc (a + n * τ.P) (z + n * τ.P)) s)
    (hp : τ.Spool s.tape) (ht : t ∈ Icc a z) :
    τ.slice t (Song.shift τ.P n s) = τ.slice (t + n * τ.P) s
  /-- Outside forcing cannot enter a smaller disk. -/
  disk {θ : Turf} {τ : Take θ} {s : Song θ} {a r : ℝ}
    (h : τ.Basic) (hs : τ.Flows s) (hr : s.rates = 0)
    (hu : EqOn s.u 0 (Iic a)) (hq : EqOn s.slots 0 (Iic a))
    (hr' : r ∈ Icc 0.132 0.1326) (hf : ∀ t x, rad x ≤ r → s.force t x = 0) :
    s.slots = 0 ∧ ∀ t x, rad x ≤ r → s.u t x = 0

variable [Cusp.Engine] {θ : Turf} {τ : Take θ} {fb : Bool}

theorem Start.add_period {a : ℝ} (ha : τ.Start fb a) (h : τ.Basic) (n : ℤ) :
    τ.Start fb (a + n * τ.P) := by
  intro hfb
  obtain ⟨i,rfl⟩ := ha hfb
  obtain ⟨j,hj⟩ := Start.period_mul h n hfb
  exact ⟨i+j, by rw [Int.cast_add, add_mul, hj]⟩

variable [Tracks] [StateAPI] [LawAPI] [LawMajor]

/-- Kick locality: no input on the chamber during this period. -/
theorem kick_accel_germ {f : Ground (Ten ℝ)}
    (h : τ.Basic) (v : τ.Ready)
    (hf : ∀ t ∈ τ.slab, EqOn (f t) 0 Ha.ki) :
    τ.kick (Drive.accel f) = 0 := by
  let s : Song θ := Song.mk (Drive.accel f) 0
  have hT : τ.StageOn true τ.slab := .zero
  have h0 : τ.FlowOn true τ.slab 0 := Submodule.zero_mem _
  have ht := h0.tune h hT
  have hs : τ.TuneOn true τ.slab s :=
    ⟨ht.smooth, ht.per, ht.fits, ht.slots, ht.law, fun t tT =>
      (ht.eqn t tT).trans (hf t tT).symm⟩
  have e := v.step (hs.flow h hT)
  have hz : ∀ t ∈ τ.slab, τ.slice t s = 0 := fun _ =>
    LawMajor.silent h hs (.Icc v.pos) rfl rfl (fun _ _ => rfl) (fun _ _ => rfl)
  rw [hz 0 ⟨le_rfl, v.pos.le⟩, map_zero, zero_add, hz _ ⟨v.pos.le, le_rfl⟩] at e
  exact e.symm

end
end

end OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.Take
