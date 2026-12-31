module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Outward.Exact.Bog.API
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRSOutwardExactCoreRooms
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.Shadow
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Cyl.Jets

/-!
# Room estimates for a supported divergence inverse

Let the connection differ to below level 1 from that of a reference
metric on the seam. The reference is standard at level 1, with the
recurrent no-Killing witness. The target metric need not be standard
or close on the whole spacetime; its connection must have a high
norm within budget.

Transfer the clearance of the reference to obtain a single internal
right inverse within budget on all desired Sobolev levels, respecting
echo shifts and hence twists.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Outward.Exact.Bog

set_option autoImplicit false
@[expose] public section
noncomputable section

open scoped VacuumCollapse.Extensions.Matrix

open Set Cyl Render Micro
open scoped ContDiff Matrix.Norms.Elementwise FastInstances FastInstances.Elementwise

sb_fix_matrix

open Filter Ultra

structure Gale (b : Budget) (G : Hy Tensor) (s : ℕ) (B : Hy (VField →ₗ[ℝ] Tensor)) : Prop where
  holds : ∃ C : Hy ℝ, C ≲[b] 1 ∧ Ev (Inverse seam G s B C ∧
    ∀ p, Echo p G → ∀ f, B (scroll p f) = scroll p (B f))

variable {b : Budget} {G : Hy Tensor} {s : ℕ} {p : Hy ℕ}

theorem gale [API] (hb : Budget.level 1 ≤ b) (hs : 5 ≤ s) {raw : Hy Tensor} (hr : Std 1 raw)
    (hw : Ev (0 < p ∧ Echo p raw ∧ Good raw ∧ IsCd 16 raw ∧ SeamWitness raw))
    (hc : ∀ x : Hy (V 4), Ev (x ∈ seam) →
      ‖gamma G x - gamma raw x‖ ≺[Budget.level 1] 1)
    (hg : gamma G ≲g[b, cdGauge s] 1) :
    ∃ B : Hy (VField →ₗ[ℝ] Tensor), Gale b G s B := by
  -- Pay for clearance at level 1.
  obtain ⟨ec, hec, h⟩ := (hr.map (fun g (ec : ℝ × ℝ) =>
    0 < ec.1 ∧ Clearance {g} s ec.1 ec.2)).ev_exists.mp (by
      filter_upwards [hw] with _ h
      obtain ⟨hp, he, hg, hd, hs'⟩ := h
      obtain ⟨ε, hε, C, -, h⟩ := API.resilient hp hs
        ((cdGauge_valid _).compact_singleton (he.cd_mem hp (hd.of_le (by norm_num))))
        (by rintro _ rfl; exact ⟨hg, he, hd, hs'⟩)
      exact ⟨(ε, C), hε, h⟩)
  have he : Ev (∀ x ∈ seam, ‖gamma G x - gamma raw x‖ ≤ ec.1) := by
    refine ev_forall.mpr fun x => ev_imp.mpr fun hx => ?_
    exact (Budget.infinitesimal_level_iff.mp (hc x hx) ec.1 (hec.map _) (h.mono And.left)).mono
      fun h => (le_abs_self _).trans h.le
  obtain ⟨r, hg, hr⟩ := hg
  let M : Hy ℝ := max 1 r
  have hM : M ≲[b] 1 :=
    b.bound_one.mpr (b.max_ok (b.const 1) (b.bound_one.mp hr))
  have hb' : Ev (∃ B, Inverse seam G s B (ec.2 * M ^ s) ∧
      ∀ p, Echo p G → ∀ f, B (scroll p f) = scroll p (B f)) := by
    filter_upwards [h, he, hg] with _ h he hg
    exact h.2 raw rfl G M (le_max_left ..) (CdBall.mono hg (le_max_right ..)) he
  obtain ⟨B, hB⟩ := ev_exists.mp hb'
  refine ⟨B, ⟨_, ?_, hB⟩⟩
  simpa only [one_pow, mul_one] using
    ((hec.map Prod.snd).level_bound.mono hb).mul (hM.pow s)

variable {B : Hy (VField →ₗ[ℝ] Tensor)} {t : ℕ} {R : Hy ℝ → Hy ℝ → Prop}
variable [GRel R b] {a : Hy ℝ}

theorem Gale.rooms (h : Gale b G s B) (hp : Ev (Echo p G)) (ht : 5 ≤ t) (hs : t ≤ s)
    {z : Hy Circle} {f : Hy (Fin 2 → VField)} (hf : GBound R (rooms p z seam t) f a) :
    GBound R (rooms p z seam (t + 1)) (fun i => B (f i)) a ∧
      Ev (∀ i, divert G (B (f i)) = f i) := by
  obtain ⟨C, hC, hi⟩ := h.holds
  obtain ⟨r, hf, hr⟩ := hf
  have hm : R (C * r) a := by simpa only [one_mul] using GRel.mul_right hC hr
  have hw : Ev (Exact.rooms p z seam (t + 1) (fun i => B (f i)) (C * r) ∧
      ∀ i, divert G (B (f i)) = f i) := by
    filter_upwards [hp, hi, hf] with _ hp hi hf
    have hx (i : Fin 2) := hi.1.solves ht hs (hf.2.1 i) (hf.2.2 i)
    rw [← Nat.cast_add_one] at hx
    refine ⟨⟨fun i => ?_, fun i => (hx i).1, fun i => (hx i).2.1⟩, fun i => (hx i).2.2⟩
    rw [← hi.2 p hp (f i), hf.1.eq, cscale_apply, cscale_apply, map_sum]
    simp only [map_smul]
  exact ⟨⟨C * r, hw.mono And.left, hm⟩, hw.mono And.right⟩

theorem Gale.room (h : Gale b G s B) (hp : Ev (Echo p G)) (ht : 5 ≤ t) (hs : t ≤ s)
    {f : Hy VField} (hf : GBound R (room p seam t) f a) :
    GBound R (room p seam (t + 1)) (B f) a ∧ Ev (divert G (B f) = f) := by
  obtain ⟨hb, he⟩ := h.rooms hp ht hs (f := fun _ => f) (rooms_one_gbound.mpr fun _ => hf)
  exact ⟨rooms_one_gbound.mp hb 0, he.mono fun h => h 0⟩

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Outward.Exact.Bog
