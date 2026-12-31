module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcSphereHarmDef
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcSphereAngular

/-!
# Basic angular eigenfunction calculus

Elementary facts about the eigenvalue numbers `angEig` and the
eigenfunction predicate `IsAngEig`, including invariance and the
implication to `IsHarm` by duality. The converse implication for
d ≥ 2 under C² regularity is in `Harmonic`.
-/

@[expose] public section

noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors

set_option autoImplicit false

open scoped Accelerate FastAdditive

variable {d l m : ℕ}

@[simp] lemma angEig_zero (d : ℕ) : angEig d 0 = 0 := by simp [angEig]

lemma angEig_three (l : ℕ) : angEig 3 l = l * ((l : ℝ) + 1) := by
  unfold angEig; push_cast; ring

lemma angEig_four (l : ℕ) : angEig 4 (2*l) = 4 * angEig 3 l := by
  unfold angEig; push_cast; ring

lemma angEig_sub (d l m : ℕ) :
    angEig d l - angEig d m = ((l : ℝ) - m) * ((l : ℝ) + m + d - 2) := by
  unfold angEig; ring

lemma angEig_strictMono (hd : 2 ≤ d) : StrictMono (angEig d) := by
  intro m l h
  rw [← sub_pos, angEig_sub]
  have h' : (m : ℝ) < l := by exact_mod_cast h
  have hd' : (2 : ℝ) ≤ d := by exact_mod_cast hd
  exact mul_pos (sub_pos.mpr h') (by linarith only [h', hd', Nat.cast_nonneg (α := ℝ) m])

lemma angEig_nonneg (hd : 2 ≤ d) (l) : 0 ≤ angEig d l :=
  angEig_zero d ▸ (angEig_strictMono hd).monotone l.zero_le

lemma angEig_pos (hd : 2 ≤ d) (hl : 0 < l) : 0 < angEig d l :=
  angEig_zero d ▸ angEig_strictMono hd hl

namespace IsAngEig

variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  {f g : X d → E}

lemma continuousOn (hf : IsAngEig l f) : ContinuousOn f (shell d) :=
  hf.reg.continuousOn

lemma congr (hf : IsAngEig l f) (h : Set.EqOn f g (shell d)) (hg : COn 2 g (shell d)) :
    IsAngEig l g := by
  refine ⟨hg, fun x hx => ?_⟩
  rw [← angLap_congr hx (hf.reg x hx) (hg x hx) h.eventuallyEq_nhdsWithin, hf.lap x hx, h hx]

lemma zero : IsAngEig l (fun _ : X d => (0 : E)) :=
  ⟨fun _ _ => CAt.const _, by simp⟩

lemma const (c : E) : IsAngEig 0 (fun _ : X d => c) :=
  ⟨fun _ _ => CAt.const _, by simp⟩

lemma add (hf : IsAngEig l f) (hg : IsAngEig l g) : IsAngEig l (fun x => f x + g x) := by
  refine ⟨fun x hx => (hf.reg x hx).add (hg.reg x hx), fun x hx => ?_⟩
  rw [angLap_add (hf.reg x hx) (hg.reg x hx), hf.lap x hx, hg.lap x hx, smul_add]

lemma clm (hf : IsAngEig l f) (A : E →L[ℝ] F) : IsAngEig l (fun x => A (f x)) := by
  refine ⟨fun x hx => (hf.reg x hx).clm A, fun x hx => ?_⟩
  rw [angLap_clm A (hf.reg x hx), hf.lap x hx, map_smul]

lemma smul (hf : IsAngEig l f) (c : ℝ) : IsAngEig l (fun x => c • f x) :=
  hf.clm (c • ContinuousLinearMap.id ℝ E)

lemma smul_right {g : X d → ℝ} (hg : IsAngEig l g) (v : E) :
    IsAngEig l (fun x => g x • v) :=
  hg.clm ((ContinuousLinearMap.id ℝ ℝ).smulRight v)

lemma sum {ι : Type*} {s : Finset ι} {f : ι → X d → E}
    (h : ∀ i ∈ s, IsAngEig l (f i)) : IsAngEig l (fun x => ∑ i ∈ s, f i x) := by
  refine ⟨fun x hx => .sum fun i hi => (h i hi).reg x hx, fun x hx => ?_⟩
  rw [angLap_sum (fun i hi => (h i hi).reg x hx), Finset.smul_sum]
  exact Finset.sum_congr rfl fun i hi => (h i hi).lap x hx

lemma comp_map (hf : IsAngEig l f) (U : X d →L[ℝ] X d) (hU : ∀ x, len (U x) = len x) :
    IsAngEig l (fun x => f (U x)) := by
  have h x (hx : x ∈ shell d) : U x ∈ shell d := (hU x).trans hx
  refine ⟨fun x hx => (hf.reg _ (h x hx)).chain U.contDiff.contDiffAt, fun x hx => ?_⟩
  rw [angLap_map U hU (hf.reg _ (h x hx)), hf.lap _ (h x hx)]

lemma harm (hf : IsAngEig l f) : IsHarm l f := by
  intro ι s x a _ h
  refine SeparatingDual.eq_zero_of_forall_dual_eq_zero (R := ℝ) fun A => ?_
  simp only [map_sum, map_smul]
  exact h _ (hf.clm A)

lemma rot (hf : IsAngEig l f) (hr : COn 3 f (shell d)) (i j : Fin d) :
    IsAngEig l (rot i j f) := by
  refine ⟨hr.rot i j le_rfl, fun x hx => ?_⟩
  have h : Set.EqOn (angLap f) (fun y => (-angEig d l) • f y) (shell d) :=
    fun y hy => hf.lap y hy
  have dh := (hf.reg x hx).diff (by decide)
  rw [angLap_rot i j (hr x hx),
    rot_congr i j hx ((hr x hx).angLap le_rfl).diff1 (dh.const_smul _)
      h.eventuallyEq_nhdsWithin]
  exact rot_const_smul i j _ dh

end IsAngEig

lemma IsHarm.comp_map {E : Type*} [AddCommGroup E] [Module ℝ E] {f : X d → E}
    (hf : IsHarm l f) (U : X d →L[ℝ] X d) (hU : ∀ x, len (U x) = len x) :
    IsHarm l (fun x => f (U x)) := by
  intro ι s x a hx h
  exact hf s (fun i => U (x i)) a (fun i hi => (hU _).trans (hx i hi))
    (fun g hg => h _ (hg.comp_map U hU))

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors
