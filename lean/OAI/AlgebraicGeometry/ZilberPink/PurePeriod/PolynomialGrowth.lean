/-
The original formalization records similarities to the sources cited below.
Their notices are reproduced here.

Mathlib.Analysis.Calculus.ContDiff.Operations
Copyright (c) 2019 Sébastien Gouëzel. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sébastien Gouëzel, Floris van Doorn

Mathlib.Geometry.Manifold.VectorBundle.ContMDiffSection
Copyright (c) 2023 Heather Macbeth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Heather Macbeth, Floris van Doorn, Michael Rothgang

Mathlib.Topology.Semicontinuity.Basic
Copyright (c) 2021 Sébastien Gouëzel. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sébastien Gouëzel, Antoine Chambert-Loir, Anatole Dedecker
-/

module

public import Mathlib.Analysis.Matrix.Normed

/-!
# Polynomial growth

A basic asymptotics language for polynomial bounds over arbitrary filters.
Compare prior infrastructure on ultrafilters and growing scales
(`OAI.NumberTheory.Transcendence.Shared.ExpScale`, `OAI.NumberTheory.Transcendence.PadicSchanuel.GrowthScale`
etc.). Also compare `OAI.AlgebraicGeometry.ZilberPink.Coefficients.Growth.Bound`.
-/

@[expose] public section
noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink.PurePeriod

open Matrix Set Filter Topology
open scoped Matrix.Norms.Operator

variable {α β E F ι : Type*}

namespace Soft

/-- RegisterControl. -/
def cap (r : ℝ) := max 2 ‖r‖

lemma two_le_cap (r : ℝ) : 2 ≤ cap r := le_max_left _ _
lemma one_le_cap (r : ℝ) : 1 ≤ cap r := one_le_two.trans (two_le_cap _)
lemma cap_nonneg (r : ℝ) : 0 ≤ cap r := zero_le_one.trans (one_le_cap _)
lemma norm_le_cap (r : ℝ) : ‖r‖ ≤ cap r := le_max_right _ _

lemma cap_of_ge {r : ℝ} (h : 2 ≤ r) : cap r = r := by
  rw [cap, Real.norm_of_nonneg (zero_le_two.trans h), max_eq_right h]

end Soft

/-- Polynomial growth in B. -/
def Soft [Norm E] (l : Filter α) (B : α → ℝ) (f : α → E) : Prop :=
  ∃ N : ℕ, ∀ᶠ x in l, ‖f x‖ ≤ Soft.cap (B x)^N

namespace Soft

variable {l : Filter α} {B : α → ℝ}

section Norm
variable [Norm E] [Norm F] {f : α → E}

lemma iff (h : ∀ᶠ x in l, 2 ≤ B x) :
    Soft l B f ↔ ∃ N : ℕ, ∀ᶠ x in l, ‖f x‖ ≤ B x^N :=
  exists_congr fun _ => eventually_congr (h.mono fun x hx => by rw [cap_of_ge hx])

lemma top_iff (h : ∀ x, 2 ≤ B x) :
    Soft ⊤ B f ↔ ∃ N : ℕ, ∀ x, ‖f x‖ ≤ B x^N := by
  rw [iff (.of_forall h)]
  simp

lemma mono {l' : Filter α} (hf : Soft l B f) (h : l' ≤ l) :
    Soft l' B f := hf.imp fun _ e => e.filter_mono h

lemma mono_norm {g : α → F} (hf : Soft l B f) (h : ∀ᶠ x in l, ‖g x‖ ≤ ‖f x‖) :
    Soft l B g := hf.imp fun _ e => (h.and e).mono fun _ hx => hx.1.trans hx.2

lemma congr {g : α → E} (hf : Soft l B f) (h : f =ᶠ[l] g) : Soft l B g :=
  hf.mono_norm (h.mono fun _ hx => (congrArg norm hx).ge)

lemma of_le {g : α → ℝ} (hg : Soft l B g) (h : ∀ᶠ x in l, ‖f x‖ ≤ g x) : Soft l B f :=
  hg.mono_norm (h.mono fun _ hx => hx.trans (Real.le_norm_self _))

lemma eventually_pow (hf : Soft l B f) :
    ∀ᶠ N : ℕ in atTop, ∀ᶠ x in l, ‖f x‖ ≤ cap (B x)^N := by
  obtain ⟨n, hn⟩ := hf
  exact (eventually_ge_atTop n).mono fun m hm =>
    hn.mono fun _ hx => hx.trans (pow_le_pow_right₀ (one_le_cap _) hm)

lemma both {g : α → F} (hf : Soft l B f) (hg : Soft l B g) :
    ∃ N : ℕ, ∀ᶠ x in l, ‖f x‖ ≤ cap (B x)^N ∧ ‖g x‖ ≤ cap (B x)^N :=
  ((hf.eventually_pow.and hg.eventually_pow).mono fun _ hx => hx.1.and hx.2).exists

lemma const (e : E) : Soft l B (fun _ => e) := by
  obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt ‖e‖ one_lt_two
  exact ⟨n, .of_forall fun _ => hn.le.trans (pow_le_pow_left₀ (by norm_num) (two_le_cap _) _)⟩

lemma self : Soft l B B := ⟨1, .of_forall fun _ => by rw [pow_one]; exact norm_le_cap _⟩

lemma trans {C : α → ℝ} (hf : Soft l B f) (h : Soft l C B) :
    Soft l C f := by
  obtain ⟨n, hn⟩ := hf
  obtain ⟨m, hm⟩ := h.both (.const (2:ℝ))
  refine ⟨m*n, ?_⟩
  filter_upwards [hn, hm] with x hx hm
  rw [pow_mul]
  exact hx.trans (pow_le_pow_left₀ (cap_nonneg _)
    (max_le ((Real.le_norm_self _).trans hm.2) hm.1) _)

lemma comp {k : Filter β} {p : β → α} (hf : Soft l B f) (hp : Tendsto p k l) :
    Soft k (fun x => B (p x)) (fun x => f (p x)) :=
  hf.imp fun _ h => hp.eventually h

lemma pull {k : Filter β} {p : β → α} {C : β → ℝ}
    (hf : Soft l B f) (hp : Tendsto p k l) (h : Soft k C (fun x => B (p x))) :
    Soft k C (fun x => f (p x)) := (hf.comp hp).trans h

lemma map_iff {k : Filter β} {p : β → α} :
    Soft (map p k) B f ↔ Soft k (fun x => B (p x)) (fun x => f (p x)) := Iff.rfl

/-- Prove on each ultrafilter separately. -/
lemma ultra (h : ∀ u : Ultrafilter α, (u : Filter α) ≤ l → Soft ↑u B f) : Soft l B f := by
  by_contra hf
  let s (n : ℕ) := {x | ¬ ‖f x‖ ≤ cap (B x)^n}
  let k (n : ℕ) := l ⊓ 𝓟 (s n)
  have hk (n) : (k n).NeBot :=
    frequently_iff_neBot.mp (not_eventually.mp fun he => hf ⟨n, he⟩)
  have : Nonempty α := (hk 0).nonempty
  have ha : Antitone k := fun _ _ h =>
    inf_le_inf le_rfl (principal_mono.mpr fun x hx e =>
      hx (e.trans (pow_le_pow_right₀ (one_le_cap _) h)))
  have : (⨅ n, k n).NeBot := iInf_neBot_of_directed ha.directed_ge hk
  let u := Ultrafilter.of (⨅ n, k n)
  have le (n) : (u : Filter α) ≤ k n := (Ultrafilter.of_le _).trans (iInf_le _ _)
  obtain ⟨n, hn⟩ := h u ((le 0).trans inf_le_left)
  have h' : ∀ᶠ x in (u : Filter α), x ∈ s n :=
    le_principal_iff.mp ((le n).trans inf_le_right)
  obtain ⟨x,hx,hx'⟩ := (hn.and h').exists
  exact hx' hx

lemma compact [TopologicalSpace β] [CompactSpace β] (p : α → β)
    (h : ∀ y, Soft (l ⊓ comap p (𝓝 y)) B f) : Soft l B f :=
  ultra fun u hu => (h (u.map p).lim).mono
    (le_inf hu (map_le_iff_le_comap.mp (u.map p).le_nhds_lim))

end Norm

section Group

variable [SeminormedAddCommGroup E] {f g : α → E}

protected lemma norm (hf : Soft l B f) : Soft l B (fun x => ‖f x‖) :=
  hf.mono_norm (.of_forall fun _ => (norm_norm _).le)

lemma of_norm (hf : Soft l B (fun x => ‖f x‖)) : Soft l B f :=
  hf.mono_norm (.of_forall fun _ => (norm_norm _).ge)

lemma of_tendsto {e : E} (h : Tendsto f l (𝓝 e)) : Soft l B f :=
  (const (‖e‖+1)).of_le (h.norm.eventually_le_const (lt_add_one _))

lemma add (hf : Soft l B f) (hg : Soft l B g) :
    Soft l B (fun x => f x + g x) := by
  obtain ⟨n,h⟩ := hf.both hg
  refine ⟨n+1, ?_⟩
  filter_upwards [h] with x hx
  rw [pow_succ']
  refine (norm_add_le _ _).trans ((add_le_add hx.1 hx.2).trans ?_)
  rw [← two_mul]
  exact mul_le_mul_of_nonneg_right (two_le_cap _) (pow_nonneg (cap_nonneg _) _)

lemma neg (hf : Soft l B f) : Soft l B (fun x => -f x) :=
  hf.mono_norm (.of_forall fun _ => (norm_neg _).le)

lemma sub (hf : Soft l B f) (hg : Soft l B g) :
    Soft l B (fun x => f x - g x) := by
  simpa [sub_eq_add_neg] using hf.add hg.neg

lemma sum {s : Finset ι} {f : ι → α → E} (h : ∀ i ∈ s, Soft l B (f i)) :
    Soft l B (fun x => ∑ i ∈ s, f i x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa only [Finset.sum_empty] using (const (l := l) (B := B) (0:E))
  | @insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    exact (h _ (Finset.mem_insert_self ..)).add
      (ih fun i hi => h _ (Finset.mem_insert_of_mem hi))

end Group

lemma mul [NonUnitalSeminormedRing E] {f g : α → E}
    (hf : Soft l B f) (hg : Soft l B g) : Soft l B (fun x => f x * g x) := by
  obtain ⟨n,h⟩ := hf.both hg
  refine ⟨n+n, ?_⟩
  filter_upwards [h] with x hx
  rw [pow_add]
  exact (norm_mul_le _ _).trans (mul_le_mul hx.1 hx.2 (norm_nonneg _)
    (pow_nonneg (cap_nonneg _) _))

lemma pow [SeminormedRing E] {f : α → E} (hf : Soft l B f)
    (n : ℕ) : Soft l B (fun x => (f x)^n) := by
  induction n with
  | zero => simp only [pow_zero]; exact const _
  | succ n ih => simp only [pow_succ]; exact ih.mul hf

section

variable [SeminormedAddCommGroup E] [SeminormedAddCommGroup F] {f : α → E} {g : α → F}

lemma smul [SMulZeroClass E F] [IsBoundedSMul E F] (hf : Soft l B f) (hg : Soft l B g) :
    Soft l B (fun x => f x • g x) :=
  (hf.norm.mul hg.norm).of_le (.of_forall fun _ => norm_smul_le _ _)

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜] [NormedSpace 𝕜 E] [NormedSpace 𝕜 F]

lemma clm_apply {L : α → E →L[𝕜] F} (hL : Soft l B L) (hf : Soft l B f) :
    Soft l B (fun x => L x (f x)) :=
  (hL.norm.mul hf.norm).of_le (.of_forall fun x => (L x).le_opNorm _)

lemma clm (hf : Soft l B f) (L : E →L[𝕜] F) : Soft l B (fun x => L (f x)) :=
  (const L).clm_apply hf

lemma lin [CompleteSpace 𝕜] [FiniteDimensional 𝕜 E] [T2Space E]
    (hf : Soft l B f) (L : E →ₗ[𝕜] F) : Soft l B (fun x => L (f x)) :=
  hf.clm L.toContinuousLinearMap

end

section

variable {G : ι → Type*} [∀ i, SeminormedAddCommGroup (G i)] [Fintype ι]
variable {v : α → ∀ i, G i}

lemma apply (hv : Soft l B v) (i) : Soft l B (fun x => v x i) :=
  hv.mono_norm (.of_forall fun x => norm_le_pi_norm (v x) i)

lemma pi (hv : ∀ i, Soft l B (fun x => v x i)) : Soft l B v := by
  obtain ⟨n,h⟩ := (eventually_all.mpr fun i => (hv i).eventually_pow).exists
  exact ⟨n, (eventually_all.mpr h).mono fun x hx =>
    (pi_norm_le_iff_of_nonneg (pow_nonneg (cap_nonneg _) _)).mpr hx⟩

end

section Matrix

variable {m n k : Type*} [Fintype m] [Fintype n] [Fintype k] {f : α → Matrix m n ℂ}

lemma entry (hf : Soft l B f) (i j) : Soft l B (fun x => f x i j) :=
  ((hf.lin (Matrix.ofLinearEquiv ℂ).symm.toLinearMap).apply i).apply j

lemma matrix (hf : ∀ i j, Soft l B (fun x => f x i j)) : Soft l B f := by
  have : Soft l B (fun x i j => f x i j) := pi fun i => pi fun j => hf i j
  exact this.lin (Matrix.ofLinearEquiv ℂ).toLinearMap

lemma matmul {g : α → Matrix n k ℂ} (hf : Soft l B f) (hg : Soft l B g) :
    Soft l B (fun x => f x * g x) :=
  (hf.norm.mul hg.norm).of_le (.of_forall fun _ => linfty_opNorm_mul _ _)

lemma mulVec {v : α → n → ℂ} (hf : Soft l B f) (hv : Soft l B v) :
    Soft l B (fun x => f x *ᵥ v x) :=
  (hf.norm.mul hv.norm).of_le (.of_forall fun _ => linfty_opNorm_mulVec _ _)

lemma transpose (hf : Soft l B f) : Soft l B (fun x => (f x)ᵀ) :=
  matrix fun i j => hf.entry j i

end Matrix
end Soft
end OAI.AlgebraicGeometry.ZilberPink.PurePeriod
