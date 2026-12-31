module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Down.Palette

/-! Column tests (on one or several simultaneous row probes)
and their polarization formula. -/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Down

open Spindle Var

variable {ι : Type}

/-- Send a row probe to the column direction (r,s). -/
def castRay (r s : ℝ) : (ι → ℝ) →ₗ[ℝ] (ι × Fin 2 → ℝ) where
  toFun x i := x i.1 * (if i.2 = 0 then r else s)
  map_add' _ _ := funext fun _ => add_mul ..
  map_smul' _ _ := funext fun _ => mul_assoc ..

theorem castRay_apply (r s : ℝ) (x : ι → ℝ) (i) :
    castRay r s x i = x i.1 * (if i.2 = 0 then r else s) := rfl

theorem castRay_split (r s : ℝ) (x : ι → ℝ) :
    castRay r s x = r • castRay 1 0 x + s • castRay 0 1 x := by
  ext i
  simp only [castRay_apply,Pi.add_apply,Pi.smul_apply,smul_eq_mul]
  split <;> ring

def rods (xs : List (ι → ℝ)) (r s) := xs.map (castRay r s)

theorem Rich.spanned {xs : List (ι → ℝ)} (h : Rich xs) (r s : ℝ) (x) :
    castRay r s x ∈ Submodule.span ℝ {z | z ∈ rods xs r s} := by
  let f := castRay (ι := ι) r s
  have le : Submodule.span ℝ {z | z ∈ xs} ≤
      Submodule.comap f (Submodule.span ℝ {z | z ∈ rods xs r s}) :=
    Submodule.span_le.mpr (fun _ hb => Submodule.subset_span (List.mem_map_of_mem hb))
  exact le (rich_iff.mp h x)

theorem Rich.axes {xs : List (ι → ℝ)} (h : Rich xs) :
    Rich (rods xs 1 0 ++ rods xs 0 1) := by
  refine rich_iff.mpr fun x => ?_
  rw [show x = castRay 1 0 (fun i => x (i,0)) + castRay 0 1 (fun i => x (i,1)) by
    ext ⟨i,j⟩; fin_cases j <;> simp [castRay_apply]]
  apply Submodule.add_mem
  · exact Submodule.span_mono (fun _ hu => List.mem_append_left _ hu) (h.spanned 1 0 _)
  · exact Submodule.span_mono (fun _ hu => List.mem_append_right _ hu) (h.spanned 0 1 _)

theorem Rich.swap {xs ys : List (ι → ℝ)} (h : Rich (xs ++ ys)) :
    Rich (ys ++ xs) := by
  simpa [Rich, or_comm] using h

theorem slide_rods (xs : List (ι → ℝ)) {a b c d a' b' : ℝ} (t)
    (h : a' = a + t * c) (k : b' = b + t * d) :
    Slide (rods xs a b) (rods xs c d) (rods xs a' b') := by
  unfold Slide rods
  rw [List.forall₂_map_left_iff,List.forall₂_map_right_iff,List.forall₂_same]
  intro x hx
  rw [show castRay a' b' x - castRay a b x = t • castRay c d x by
    ext i; simp [castRay_apply,h,k]; split <;> ring]
  exact Submodule.smul_mem _ _ (Submodule.subset_span (List.mem_map_of_mem hx))

theorem ray_formula (Q : QuadraticForm ℝ (ι × Fin 2 → ℝ)) (r s : ℝ) (x : ι → ℝ) :
    Q (castRay r s x) =
      r^2 * Q (castRay 1 0 x) + s^2 * Q (castRay 0 1 x) +
      (r*s) * (Q (castRay 1 1 x) - Q (castRay 1 0 x) - Q (castRay 0 1 x)) := by
  rw [castRay_split r, castRay_split 1 1, one_smul, one_smul]
  set u := castRay 1 0 x
  set v := castRay 0 1 x
  have qadd y z : Q (y+z) = Q y + Q z + Q.polarBilin y z := QuadraticMap.map_add Q ..
  rw [qadd,qadd,Q.map_smul,Q.map_smul,map_smul,map_smul,LinearMap.smul_apply]
  simp only [smul_eq_mul]
  ring

/-- Fixed mask frame: phase and list of row probes. Directions remain
selectable. -/
structure Grip (M : ModeAlg) (w : Tree) where
  p : Phase M w
  xs : List (w.pos → ℝ)

variable {M : ModeAlg} {w : Tree}

namespace Grip

variable (b : Grip M w)

abbrev Wide := Rich b.xs

abbrev shot (r s : ℝ) : Ticket M w := ⟨b.p,rods b.xs r s⟩

abbrev x := b.shot 1 0
abbrev y := b.shot 0 1
abbrev z := b.shot 1 1

def total : Ticket M w := ⟨b.p,b.x.probes ++ b.y.probes⟩

def mix (r : ℝ) : Ticket M w := Ticket.blend b.p b.x.probes b.y.probes r

theorem mix_one : b.mix 1 = b.total := by simp [mix,Ticket.blend,total]

end Grip
namespace Currency.Legal

variable {f : Ticket M w → ℝ} (h : Legal f) (b : Grip M w)
include h

theorem shot (r s : ℝ) :
    f (b.shot r s) = r ^ 2 * f b.x + s ^ 2 * f b.y + (r*s) * (f b.z - f b.x - f b.y) := by
  obtain ⟨p,xs⟩ := b
  simp only [Grip.x,Grip.y,Grip.z,Grip.shot,h.sum p (rods xs _ _)]
  induction xs with
  | nil => simp [rods]
  | cons u xs ih =>
    obtain ⟨Q, hq⟩ := h.at_phase p
    have step t t' : rods (u :: xs) t t' = castRay t t' u :: rods xs t t' := rfl
    simp only [step,List.map_cons,List.sum_cons,hq] at *
    rw [ray_formula Q r]
    linear_combination ih

theorem total : f b.total = f b.x + f b.y := h.append ..

theorem total_twice :
    f b.z + f (b.shot 1 (-1)) = 2 * f b.total := by
  rw [h.shot b 1 (-1), h.total]
  ring

theorem mix {r} (hr : 0 ≤ r) : f (b.mix r) = f b.x + r * f b.y :=
  h.blend _ _ _ hr

end Currency.Legal
end OAI.NumberTheory.Langlands.FundamentalCurve.Down
