module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Canals.RRoomCanals
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.AxK.ExteriorEllAxialKAPI
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Canals.Euclid

/-!
# Reservoir helper

A lifting, invariant score gives an invariant raw region between
its strict and weak positive superlevel sets.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Canals

set_option autoImplicit false

@[expose] public section
noncomputable section

set_option genSizeOf false
set_option genInjectivity false

open ZoomCalc Ultra Ell AxK

variable [Zoom]

structure Rating (g : KV 4 → K) (c : ℝ) : Prop where
  lifts : LiftsOn g Set.univ
  time : ∀ x, AxK.StationaryAt g x
  axial : ∀ z x, g (AxK.rot z x) = g x
  rev : ∀ x, g (AxK.rev x) = g x
  strict : ∀ x, 0 < g x → |AxK.srad x - 3| < K.real c
  shell : c ≤ 0.4

structure Rated (g : KV 4 → K) (c : ℝ) (S : Hy (Set (V 4))) : Prop where
  region : Ev (Region S)
  shell : Ev (S ⊆ {x | |Ax.srad x - 3| ≤ c})
  lower : ∀ x, 0 < g x → x ∈ kernel S
  upper : ∀ x ∈ hull S, 0 ≤ g x

variable [AxK.Theory]

def rayK (r z : K) : KV 4 := vec4 0 r 0 z

omit [AxK.Theory] in
private theorem reads_ray {r z} {u v : Hy ℝ} (p : Reads r u) (q : Reads z v) :
    Reads (rayK r z) (ray u v) := by
  intro i
  fin_cases i
  · exact Reads.zero
  · exact p
  · exact Reads.zero
  · exact q

theorem presentK (x : KV 4) : ∃ z,
    shiftT (x 0) (rot z (rayK (cylrad x) (x 3))) = x := by
  let y : Hy (V 4) := rep x
  have rx := Reads.rep x
  let zz : Hy ℝ := (present y).choose

  have m : Moderate zz := (Moderate.const Real.pi).of_bound
    (.of_abs_le (.of_forall ((present y).choose_spec.1.trans (le_abs_self _))))
  obtain ⟨z, rz⟩ := m.exists_value
  have r := reads_ray (model_cylrad (Set.mem_univ _) rx) (rx.apply 3)
  have q := model_rot (Set.mem_univ _) (rz.pair r)
  have v := model_shiftT (Set.mem_univ _) ((rx.apply 0).pair q)
  exact ⟨z, (v.congr (.of_forall (present y).choose_spec.2)).uniq rx⟩

def toeK (x : KV 4) : KV 4 := rayK (cylrad x) |x 3|

theorem via_toeK {A : Type*} {g : KV 4 → A}
    (time : ∀ x, StationaryAt g x) (axial : ∀ z x, g (rot z x) = g x)
    (turn : ∀ x, g (rev x) = g x) (x) :
    g (toeK x) = g x := by
  obtain ⟨z, e⟩ := presentK x
  have v := congrArg g e
  rw [time, axial] at v
  rw [toeK, ← v]
  rcases le_total 0 (x 3) with p|p
  · rw [abs_of_nonneg p]
  · rw [abs_of_nonpos p, show rayK _ _ = rev (rayK (cylrad x) (x 3)) by simp [rayK, rev], turn]

theorem score_region {g : KV 4 → K} {c : ℝ} (h : Rating g c) : ∃ S, Rated g c S := by
  obtain ⟨f, m⟩ := h.lifts
  have reads {x} {y : Hy (V 4)} (r : Reads x y) : Reads (g x) (f (toe y)) := by
    rw [← via_toeK h.time h.axial h.rev x]
    exact m (Set.mem_univ _) (reads_ray (model_cylrad (Set.mem_univ _) r) (r.apply 3).abs)
  let S : Hy (Set (V 4)) := {x | |Ax.srad x - 3| ≤ c ∧ 0 < f (toe x)}
  refine ⟨S, .of_forall (fun [_] => ?_), .of_forall (fun [_] => fun _ v => v.1), ?_, ?_⟩
  · refine Symm.region (symm_of_spin ?_) ?_
    · intro a x hx
      have e : toe (a.fn x) = toe x := by rw [toe, a.cyl, a.height]; rfl
      exact ⟨by rw [a.srad_eq]; exact hx.1, by rw [e]; exact hx.2⟩
    · intro x hx
      have p := abs_le.mp (hx.1.trans h.shell)
      constructor <;> linarith only [p]
  · intro x hx y r
    have q := ((model_srad (Set.mem_univ _) r).sub (.ofNat 3)).abs.ev_lt (.real c) (h.strict x hx)
    exact (q.mono fun k => k.le).and (Reads.zero.ev_lt (reads r) hx)
  · rintro x ⟨y, r, p⟩
    exact Reads.zero.le (reads r) (p.mono fun k => k.2.le)

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Canals
