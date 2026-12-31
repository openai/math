module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Render.API
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Cyl.Cyc.Cyc

/-!
# Retraction data at a point for surgery

Use a single spacetime retraction around a compact family, at both
the low probe and high surgery levels.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Surgery

set_option autoImplicit false

@[expose] public section
noncomputable section

open SmoothBranching
open scoped VacuumCollapse.Extensions.Matrix
open SmoothBranching.Render SmoothBranching.Cyl Filter
open scoped Topology Matrix.Norms.Elementwise SmoothBranching.FastInstances SmoothBranching.FastInstances.Elementwise
sb_fix_matrix

/-! ## Local property -/

abbrev Space (p k : ℕ) := Cyc p k (EAlg.Ten ℝ)

/-- Cube-regularity depth for fourth derivatives. -/
def depth : ℕ := 6
def input (n : ℕ) := n + Render.loss depth

/-- Witness at one base and low order `n` (input regularity `input n`). -/
structure Retraction (p n : ℕ) (R : Tensor → Tensor)
    (F : Tensor × Tensor → Tensor) (g : Tensor) : Prop where
  reg : Render.Reg 2 p g
  cd : IsCd (input n) g
  near : ∀ᶠ h in (Cyc.gauge p (input n)).around g,
    Retracts 2 p depth (input n) R F h

/-!
## Common retraction and regularity
-/

open SmoothBranching.Damping Set

namespace Retraction

variable {p n : ℕ} {R : Tensor → Tensor} {F : Tensor × Tensor → Tensor}

theorem le_input : n ≤ input n := Nat.le_add_right ..

theorem input_mono : Monotone input := fun _ _ h => Nat.add_le_add_right h _

theorem common [RetractAPI]
    {X : Type} [TopologicalSpace X] {s : Set X} {lo hi : ℕ} (hs : IsCompact s)
    (hp : 0 < p) (hl : coreLevel ≤ lo) (hh : lo ≤ hi)
    {b : X → Space p (input hi)}
    (hc : ContinuousOn b s) (hr : ∀ x ∈ s, Render.Reg 2 p (b x).val)
    (hd : ∀ x ∈ s, Damped (input hi) (b x).val) :
    ∃ R F, ∀ x ∈ s, ∀ n ∈ Icc lo hi, Retraction p n R F (b x).val := by
  let a : X → Space p (input lo) := Cyc.lower (input_mono hh) ∘ b
  let K := (Cyc.val ∘ b) '' s
  have e : Cyc.val ∘ b = Cyc.val ∘ a := funext fun x => ((b x).val_lower _).symm
  have hk : (cdGauge (input lo)).Compact K := by
    unfold K
    rw [e]
    exact Gauge.compact_image hs (fun x _ => ⟨_, (a x).ball⟩)
      fun x hx => Cyc.tendsto_gauge_iff.mp
        ((Cyc.lower _).continuous.continuousAt.tendsto.comp (hc x hx))
  obtain ⟨ε, hε, R, F, h⟩ := RetractAPI.vac (α := 2) (d := depth)
    (.inr one_lt_two) hp (by decide) (Nat.add_le_add_right hl _) (input_mono hh) hk
    (forall_mem_image.mpr hr) (forall_mem_image.mpr hd)
  refine ⟨R, F, fun x hx n hn => ?_⟩
  have cd := ((b x).ball.lower (input_mono hn.2)).isCd
  refine ⟨hr x hx, cd, ?_⟩
  have hm := Cyc.mem_of_echo hp (b x).echo cd
  filter_upwards [(Cyc.valid ..).around_mem hm, (Cyc.valid ..).around_ball hε] with g hg hε
  obtain ⟨_, he, hb⟩ := hg
  exact h _ ⟨input_mono hn.1, input_mono hn.2⟩ _ he hb.isCd
    ⟨_, ⟨x, hx, rfl⟩, CdBall.lower hε.2 (input_mono hn.1)⟩

theorem fixes {g : Tensor} (h : Retraction p n R F g) :
    R g = g :=
  ((Cyc.valid ..).around_self h.near).fixes h.reg.vac

theorem map_nhds {k : ℕ} (b : Space p k) :
    (𝓝 b).map Cyc.val = (Cyc.gauge p k).around b.val := by
  have e := (Cyc.valid ..).map_nhds_space (Cyc.spaceEquiv b)
  have m : (𝓝 b).map Cyc.spaceEquiv = 𝓝 (Cyc.spaceEquiv b) :=
    Cyc.spaceEquiv.toHomeomorph.map_nhds_eq b
  rw [← m, map_map,
    Cyc.val_spaceEquiv] at e
  have v : Gauge.Valid.Space.val ∘ Cyc.spaceEquiv =
      (Cyc.val : Space p k → _) := funext Cyc.val_spaceEquiv
  rwa [v] at e

theorem near_space {b : Space p (input n)} (h : Retraction p n R F b.val) :
    ∀ᶠ v in 𝓝 b, Retracts 2 p depth (input n) R F v.val := by
  have hn := h.near
  rwa [← map_nhds, eventually_map] at hn

/-- On retraction input space. -/
def out (p n : ℕ) (R : Tensor → Tensor) (e : Space p (input n)) : Space p n :=
  Cyc.lift p n (R e.val)

theorem near_out {b : Space p (input n)} (h : Retraction p n R F b.val) :
    ∀ᶠ v in 𝓝 b, (out p n R v).val = R v.val ∧ Render.Reg 2 p (out p n R v).val := by
  filter_upwards [h.near_space] with v hv
  have hc := hv.cd
  have e : input n - Render.loss depth = n := Nat.add_sub_cancel ..
  rw [e] at hc
  have he : (out p n R v).val = R v.val :=
    Cyc.val_lift hv.reg.hp hv.reg.loops.echo hc
  exact ⟨he, he.symm ▸ hv.reg⟩

end Retraction

end
end

end OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Surgery
