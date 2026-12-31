module

public import Mathlib.Analysis.InnerProductSpace.Dual
public import OAI.NumberTheory.Langlands.UFrame.NSABasic

/-!
# A few weak limit lemmas for real Hilbert spaces
-/

@[expose] public section

namespace OAI.NumberTheory.Langlands.BlochKato

open Filter InnerProductSpace
open scoped Topology RealInnerProductSpace

variable {I H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- Weak flashes of a Hilbert field. -/
def Flashes (l : Filter I) (u : I → H) (v : H) : Prop :=
  ∀ a, Tendsto (fun i => ⟪u i, a⟫) l (𝓝 ⟪v, a⟫)

namespace Flashes

variable {l : Filter I} {u v : I → H} {x y : H}

lemma of_tendsto (h : Tendsto u l (𝓝 x)) : Flashes l u x :=
  fun _ => h.inner tendsto_const_nhds

lemma inner_left (h : Flashes l u x) (a) :
    Tendsto (fun i => ⟪a, u i⟫) l (𝓝 ⟪a, x⟫) := by
  simp only [← real_inner_comm a]; exact h a

lemma congr (h : Flashes l u x) (he : u =ᶠ[l] v) : Flashes l v x :=
  fun a => (h a).congr' (he.mono fun _ hi => by rw [hi])

lemma unique [l.NeBot] (h : Flashes l u x) (k : Flashes l u y) : x = y :=
  ext_inner_right ℝ fun a => tendsto_nhds_unique (h a) (k a)

lemma add (h : Flashes l u x) (k : Flashes l v y) :
    Flashes l (fun i => u i + v i) (x + y) := by
  intro a
  simp only [inner_add_left]
  exact (h a).add (k a)

lemma sub (h : Flashes l u x) (k : Flashes l v y) :
    Flashes l (fun i => u i - v i) (x - y) := by
  intro a
  simp only [inner_sub_left]
  exact (h a).sub (k a)

lemma close (h : Flashes l u x)
    (hd : Tendsto (fun i => dist (v i) (u i)) l (𝓝 0)) : Flashes l v x := by
  have : Flashes l (fun i => v i - u i) 0 := of_tendsto
    (tendsto_iff_dist_tendsto_zero.mpr (by simpa [dist_eq_norm] using hd))
  simpa using this.add h

lemma norm_le [l.NeBot] (h : Flashes l u x) {r : I → ℝ} {s}
    (hr : Tendsto r l (𝓝 s)) (hb : ∀ᶠ i in l, ‖u i‖ ≤ r i) : ‖x‖ ≤ s := by
  rcases (norm_nonneg x).eq_or_lt with e|p
  · exact e.symm.trans_le (ge_of_tendsto hr (hb.mono fun _ hi => (norm_nonneg _).trans hi))
  have he := h x
  rw [real_inner_self_eq_norm_mul_norm] at he
  exact le_of_mul_le_mul_right (le_of_tendsto_of_tendsto he (hr.mul_const ‖x‖)
    (hb.mono fun _ hi =>
      (real_inner_le_norm ..).trans (mul_le_mul_of_nonneg_right hi (norm_nonneg x)))) p

variable [CompleteSpace H]

lemma test (h : Flashes l u x) (T : H →L[ℝ] ℝ) :
    Tendsto (fun i => T (u i)) l (𝓝 (T x)) := by
  simpa only [toDual_symm_apply] using h.inner_left ((toDual ℝ H).symm T)

lemma map {H' : Type*} [NormedAddCommGroup H'] [InnerProductSpace ℝ H']
    (h : Flashes l u x) (T : H →L[ℝ] H') :
    Flashes l (fun i => T (u i)) (T x) := by
  intro a
  simp only [real_inner_comm a]
  exact h.test ((toDualMap ℝ H' a).comp T)

lemma exists_of_bounded {U : UFrame I} {r : ℝ} (h : ∀ᶠ i in U.f, ‖u i‖ ≤ r) :
    ∃ x, Flashes U.f u x := by
  have he (a : H) : ∃ s : ℝ, ‖s‖ ≤ r * ‖a‖ ∧ Tendsto (fun i => ⟪u i, a⟫) U.f (𝓝 s) := by
    let C := r * ‖a‖
    obtain ⟨s,hs,he⟩ := (isCompact_Icc (a := -C) (b := C)).ultrafilter_le_nhds'
      (U.ultra.map fun i => ⟪u i, a⟫)
      (h.mono fun _ hi => abs_le.mp ((abs_real_inner_le_norm ..).trans
        (mul_le_mul_of_nonneg_right hi (norm_nonneg a))))
    exact ⟨_, abs_le.mpr hs, he⟩
  choose f hb hf using he
  let L : H →ₗ[ℝ] ℝ := {
    toFun := f
    map_add' a b := tendsto_nhds_unique (hf (a+b))
      (by simp only [inner_add_right]; exact (hf a).add (hf b))
    map_smul' c a := tendsto_nhds_unique (hf (c • a))
      (by simp only [real_inner_smul_right]; exact (hf a).const_mul c) }
  refine ⟨(toDual ℝ H).symm (L.mkContinuous r hb), fun a => ?_⟩
  rw [toDual_symm_apply]
  exact hf a

end Flashes
end OAI.NumberTheory.Langlands.BlochKato
