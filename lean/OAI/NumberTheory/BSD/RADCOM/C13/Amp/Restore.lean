module
public import OAI.NumberTheory.BSD.RADCOM.C13.Amp.LiftRank
import OAI.NumberTheory.BSD.RADCOM.Pencil.Cut.Bundle
import OAI.NumberTheory.BSD.RADCOM.EC.Tower.Basic

/-!
# Restoring a fixed multiplier
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.C13.Amp

open Sheet OAI.NumberTheory.HeckeWeil.AR Pen

variable {T : Tower} {W : Coh} {d : ℕ}
variable {M : Marks d} {B : Pen T W.C} {N : HMat ℕ → W.G.Cut}
variable {ta tw : ℚ} {ν ρ : ℝ}

namespace Context

variable (h : Context M B ta tw ν ρ N) (r : Row B)
variable [W.Metric] [T.Laws]
include h

private lemma span_factor {u J w} (hu : u ∈ B.dom) (hv : u+J-r.y ∈ B.dom)
    (hw : w-r.y ∈ B.dom) (hJ : J.Step)
    (hle : ∃ p : ℝ, 2 < p ∧ p • J ≤ w-u) {s t} (hp : T.Pencil J s t)
    (x) (xs : B.gen.map u (u+J) s x ∈ r.span N (u+J))
    (xt : B.gen.map u (u+J) t x ∈ r.span N (u+J))
    {g} (hg : g ∈ T.H (w-u)) :
    B.gen.map u w g x ∈ r.span N w := by
  obtain ⟨a,ha,b,hb,rfl⟩ := T.pencil_lift hp hJ hg hle
  have hv' := h.of_mid r hv
  have hw' := h.of_mid r hw
  have has := Tower.mul_mem ha hp.left
  have hbt := Tower.mul_mem hb hp.right
  rw [sub_add_cancel] at has hbt
  rw [sub_sub] at ha hb
  rwₒ [mul_comm s, mul_comm t, h.ex.map_add hu hw' has hbt, Arr.add_apply,
    ← h.ex.map_comp hu hv' hw' (hp.left_at _) ha,
    ← h.ex.map_comp hu hv' hw' (hp.right_at _) hb,
    Arr.comp_apply, Arr.comp_apply]
  exact (r.span N w).add_mem
    (h.span_action r hv hw ha (Arr.mem_map_of_mem _ xs))
    (h.span_action r hv hw hb (Arr.mem_map_of_mem _ xt))

lemma restore [Steps] {u J v P} (hu : u ∈ B.dom) (hm : u+J-r.y ∈ B.dom)
    (hv : v-r.y ∈ B.dom) (hJ : J.Step) (hP : P.Step) (hon : P.On M.free)
    (hle : ∃ p : ℝ, 2 < p ∧ p • J ≤ v-u+P)
    {s t} (hp : T.Pencil J s t) {g} (hg : g ∈ T.H (v-u)) :
    r.miss N u v g ≤ r.miss N u (u+J) s + r.miss N u (u+J) t := by
  unfold Row.miss Row.lift
  rw [← gap_eq, ← gap_eq, ← gap_eq]
  refine le_trans ?_ (gap_inf_le ..)
  rw [inf_idem]
  apply gap_anti_right
  intro x hx
  obtain ⟨xs, xt⟩ := Cut.mem_inf.mp hx
  rw [Arr.mem_comap, src_map] at xs xt ⊢
  refine ⟨xs.1, ?_⟩
  have hv' := h.of_mid r hv
  have hw : P+v-r.y ∈ B.dom := by
    rw [add_comm, add_sub_right_comm]
    exact h.add_step hv (hon.mono h.free) hP
  have mem0 : (0 : HMat ℕ) ∈ (B.gen.slice M.free v).dom := ⟨.zero, by simpa using hv'⟩
  have memP : (0 : HMat ℕ)+P ∈ (B.gen.slice M.free v).dom := by
    rw [zero_add]
    exact ⟨hP.width hon, h.of_mid r hw⟩
  obtain ⟨a,b,hq⟩ := T.exists_pencil hP
  have det := detect_iff.mp ((h.span_free r hv).detect mem0 memP hP hq)
  simp only [slice_map, slice_obj, zero_add] at det
  have hy {c} (hc : c ∈ T.H P) :
      B.gen.map v (P+v) c (B.gen.map u v g x) ∈ r.span N (P+v) := by
    rw [← Arr.comp_apply,
      h.ex.map_comp hu hv' (h.of_mid r hw) hg (by simpa using hc)]
    apply h.span_factor r hu hm hw hJ _ hp x xs.2 xt.2
    · rw [add_sub_assoc]
      exact Tower.mul_mem hc hg
    · rwa [add_sub_assoc, add_comm]
  exact det _ ((B.gen.map_on ..).apply_mem _) (hy hq.left) (hy hq.right)

end Context
end OAI.NumberTheory.BSD.RADCOM.C13.Amp
