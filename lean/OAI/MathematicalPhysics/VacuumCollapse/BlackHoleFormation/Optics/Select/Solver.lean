module

public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Kerr.Secant
public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Backdrop.Backdrop
import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Kerr.BnormTools

/-!
# Exterior solver

Request a regime of applicability for optical or other results
(`good`, a property late in `Backdrop.spinning`).
The exterior theorem lets us set up uniform parameters to
evolve the slab inputs, landing in this regime.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Optics.Select

set_option autoImplicit false
@[expose] public section
noncomputable section

open Set Filter
open scoped Topology ContDiff

open SmoothBranching
open scoped Extensions.Matrix

open Kerr

abbrev Slab := V 4 → Mat 4 4

/-- Small with spin to spare. -/
structure Ready (δ : ℝ) (p : V 4) (η : ℝ) : Prop where
  small : ‖p‖ ≤ δ
  pos : 0 < η
  size : η ≤ δ
  spin : η ≤ δ * rad (Model.spin p)

structure Delivered (good : Backdrop → Prop) (C : ℝ)
    (p : V 4) (η : ℝ) (g : Slab) (d : Backdrop) : Prop where
  success : good d
  param : d.p = p
  scale : d.ε = C * η
  agree : ∀ z ∈ Cylinder, z 0 < 0.001 → d.g z = g z

section
open SmoothBranching.Ultra
open scoped Matrix Matrix.Norms.Elementwise
sb_fix_matrix

/-- Exterior solver configured to land in the requested regime.
The backdrop metric has stability and secant properties. -/
structure Solver (good : Backdrop → Prop) where
  k : ℕ
  δ : ℝ
  δ_pos : 0 < δ
  C : ℝ
  Cp : 0 < C
  E : V 4 → ℝ → Slab → Backdrop
  deliver {p η g} : Ready δ p η → Input k p g η →
    Delivered good C p η g (E p η g)
  lip {p η g g' r} : Ready δ p η → Input k p g η → Input k p g' η → InClose k g g' r →
    OutClose 40 (E p η g).g (E p η g').g (C * r)
  calm {p η θ} {g : Hy (Four → Slab)} : Ready δ p η → Ev (∀ a, Input k p (g a) η) →
    Quad.Tame θ (InClose k) g → θ.Calm InSlab g →
      θ.Calm Cylinder (fun a => (E p η (g a)).g)

end

abbrev Solver.Ready {good} (s : Solver good) (p : V 4) (η : ℝ) := Select.Ready s.δ p η

variable {k : ℕ} {p : V 4} {g g' : Slab} {η r : ℝ}

lemma input_mono (h : Input k p g η) (le : η ≤ r) : Input k p g r :=
  ⟨h.smooth, fun _ hz => (h.close _ hz).trans le, h.approx⟩

section Norms

open scoped Matrix Matrix.Norms.Elementwise
sb_fix_matrix

lemma out_lower (h : OutClose k g g' r) {k'} (le : k' ≤ k) : OutClose k' g g' r :=
  fun _ hz => (bnorm2_mono le).trans (h _ hz)

lemma in_refl (hr : 0 ≤ r) : InClose k g g r := by
  intro z hz
  rw [sub_self, bnorm2_zero]; exact hr

lemma in_trans {g'' : Slab} {r' : ℝ}
    (h : Input k p g η) (h' : Input k p g' η) (h'' : Input k p g'' η)
    (c : InClose k g g' r) (c' : InClose k g' g'' r') :
    InClose k g g'' (r + r') :=
  fun z hz => (bnorm2_triangle (hz.2.2.trans (by norm_num)) (h.smooth z hz)
    (h'.smooth z hz) (h''.smooth z hz)).trans (add_le_add (c z hz) (c' z hz))

end Norms

lemma Solver.choose [FlowAPI] (good : Backdrop → Prop) (k₀ : ℕ)
    (suc : ∀ᶠ d in Backdrop.spinning, good d) :
    ∃ s : Solver good, k₀ ≤ s.k := by
  obtain ⟨n, r, rp, suc⟩ := Backdrop.eventually_spinning.mp suc
  let m := max (max n k₀) 40
  obtain ⟨k, C, u, le, cp, up, ev⟩ := FlowAPI.evolve m
  let δ := min (min r u) (r / C)
  have δp := lt_min (lt_min rp up) (div_pos rp cp)
  have δr : δ ≤ r := (min_le_left ..).trans (min_le_left ..)
  have δu : δ ≤ u := (min_le_left ..).trans (min_le_right ..)
  have Cδ : C * δ ≤ r := (le_div_iff₀' cp).mp (min_le_right ..)
  -- Pick metric evolution and settlement witness functions.
  let : Nonempty Kerr.Motion := ⟨⟨0, 0, 0⟩⟩
  choose! F hF using ev
  let motion p η g :=
    Classical.epsilon (fun M => Settles m p (F p g) M (C * η))
  let E p η g : Backdrop := ⟨m, p, F p g, motion p η g, C * η⟩
  refine ⟨⟨k, δ, δp, C, cp, E, ?_, ?_, ?_⟩,
    (le_max_right n k₀).trans ((le_max_left ..).trans le)⟩
  · intro p η g hd i
    obtain ⟨eq, setl⟩ := (hF p (hd.small.trans δu)).solves g η (hd.size.trans δu) i
    refine ⟨suc _ ?_, rfl, rfl, eq⟩
    refine ⟨⟨(le_max_left n k₀).trans (le_max_left ..), hd.small.trans δr, mul_pos cp hd.pos,
      (mul_le_mul_of_nonneg_left hd.size cp.le).trans Cδ, Classical.epsilon_spec setl⟩, ?_⟩
    refine (mul_le_mul_of_nonneg_left hd.spin cp.le).trans ?_
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right Cδ (rad_nonneg _)
  · intro p η g g' r hd i i' c
    have vu := hd.size.trans δu
    exact out_lower ((hF p (hd.small.trans δu)).lip g g' r (input_mono i vu)
      (input_mono i' vu) c) (le_max_right ..)
  · intro p η θ g hd i
    exact (hF p (hd.small.trans δu)).secant θ g
      (i.mono fun v a => input_mono (v a) (hd.size.trans δu))

end
end

end OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Optics.Select
