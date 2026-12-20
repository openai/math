module

public import OAI.NumberTheory.HeckeWeil.AR.WBT

/-!
# Calls, elementary

Basic API for `call` (translated gap, thought of as integrated positive part
above a strike). Includes triangle inequality, parity, continuity,
joint convexity (`call_chord_le` in WBT) and scaling along a segment.
For the bridge to displacement measures see `CallLaw`.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.HeckeWeil.AR

open Filter
open scoped unitInterval Topology

section
variable {X : Type*} [ShiftLat X]

lemma call_nonneg (x y : X) (s : ℝ) : 0 ≤ call x y s := gap_nonneg ..

@[simp] lemma call_zero (x y : X) : call x y 0 = gap y x := by rw [call, shift_zero]

lemma call_left (x y : X) (s : ℝ) : call x y s = gap (shift y (-s)) x :=
  gap_shift_right ..

lemma call_sub_rev (x y : X) (s : ℝ) :
    call x y s - call y x (-s) = len y - len x - rate X * s := by
  rw [call, call_left, neg_neg, gap_sub_rev, len_shift]
  ring

lemma call_triangle (x y z : X) (s t : ℝ) :
    call x z (s + t) ≤ call x y s + call y z t := by
  rw [call, shift_add, call, call, add_comm, ← gap_shift y _ t]
  exact gap_triangle ..

lemma call_shift_left (x y : X) (s t : ℝ) :
    call (shift x s) y t = call x y (s + t) := by rw [call, shift_shift, call]

lemma call_shift_right (x y : X) (s t : ℝ) :
    call x (shift y s) t = call x y (t - s) := by
  rw [call, gap_shift_left, shift_shift, call, sub_eq_add_neg]

@[simp] lemma call_shift (x y : X) (s t : ℝ) :
    call (shift x s) (shift y s) t = call x y t := by
  rw [call_shift_left, call_shift_right, add_sub_cancel_left]

lemma call_self_nonneg (x : X) {s : ℝ} (h : 0 ≤ s) : call x x s = 0 :=
  gap_of_le (le_shift x h)

lemma call_self (x : X) (s : ℝ) : call x x s = rate X * max (-s) 0 := by
  rcases le_total 0 s with h | h
  · rw [call_self_nonneg _ h, max_eq_right (neg_nonpos.mpr h), mul_zero]
  · rw [max_eq_left (neg_nonneg.mpr h), call, gap_of_ge (shift_le x h), len_shift]
    ring

lemma antitone_call (x y : X) : Antitone (call x y) :=
  fun _ _ h => gap_anti_right _ (monotone_shift x h)

lemma call_sort (x y z w : X) (s : ℝ) :
    call (x ⊓ y) (z ⊓ w) s + call (x ⊔ y) (z ⊔ w) s ≤ call x z s + call y w s := by
  rw [call, call, shift_inf, shift_sup]
  exact gap_sort ..

lemma gap_distance {L : Type*} [ValLat L] (x y z w : L) :
    |gap x y - gap z w| ≤ d1 x z + d1 y w := by
  unfold d1
  apply abs_le.mpr
  constructor
  · linarith [gap_triangle z x w, gap_triangle x y w, gap_nonneg x z, gap_nonneg w y]
  · linarith [gap_triangle x z y, gap_triangle z w y, gap_nonneg z x, gap_nonneg y w]

lemma call_distance (x y z w : X) (s : ℝ) :
    |call x y s - call z w s| ≤ d1 x z + d1 y w := by
  refine (gap_distance ..).trans_eq ?_
  rw [d1_shift, add_comm]

lemma call_slope (x y : X) (s t : ℝ) :
    |call x y s - call x y t| ≤ rate X * |s - t| := by
  refine (gap_distance ..).trans_eq ?_
  rw [d1_shift_self, d1_self, zero_add]

end

section
variable {X : Type*} [WBT X]

@[fun_prop] lemma continuous_call : Continuous (fun p : X × X × ℝ => call p.1 p.2.1 p.2.2) :=
  (continuous_fst.comp continuous_snd).gap
    (continuous_fst.shift (continuous_snd.comp continuous_snd))

lemma _root_.Filter.Tendsto.call {ι : Type*} {l : Filter ι}
    {f : ι → X} {g : ι → X} {h : ι → ℝ} {a : X} {b : X} {c : ℝ}
    (hf : Tendsto f l (𝓝 a)) (hg : Tendsto g l (𝓝 b)) (hh : Tendsto h l (𝓝 c)) :
    Tendsto (fun i => call (f i) (g i) (h i)) l (𝓝 (call a b c)) :=
  let hh := (continuous_call.tendsto _).comp (hf.prodMk_nhds (hg.prodMk_nhds hh))
  hh

@[fun_prop] lemma _root_.Continuous.call {ι : Type*} [TopologicalSpace ι]
    {f : ι → X} {g : ι → X} {h : ι → ℝ}
    (hf : Continuous f) (hg : Continuous g) (hh : Continuous h) :
    Continuous (fun i => call (f i) (g i) (h i)) :=
  let hh := continuous_call.comp (hf.prodMk (hg.prodMk hh))
  hh

lemma gap_chord_le (x y z w : X) (u : I) :
    gap (chord x y u) (chord z w u) ≤ (1 - (u : ℝ)) * gap x z + u * gap y w := by
  have h : chord (x ⊓ z) (y ⊓ w) u ≤ chord x y u ⊓ chord z w u :=
    le_inf (chord_mono inf_le_left inf_le_left u) (chord_mono inf_le_right inf_le_right u)
  rw [gap_eq]
  refine (sub_le_sub le_rfl (len_mono h)).trans_eq ?_
  rw [len_chord, len_chord, gap_eq, gap_eq]
  ring

lemma call_chord_le (x y z w : X) (u : I) (s t : ℝ) :
    call (chord x y u) (chord z w u) ((1 - (u : ℝ)) * s + u * t) ≤
    (1 - (u : ℝ)) * call x z s + u * call y w t := by
  rw [call, ← chord_shift]
  exact gap_chord_le ..

lemma call_chord (x y : X) (u : I) (s : ℝ) :
    call x (chord x y u) (u * s) = u * call x y s := by
  have h₁ := call_chord_le x x x y u 0 s
  have h₂ := call_chord_le x y y y u s 0
  simp only [chord_same, mul_zero, zero_add, add_zero, call_zero, gap_self] at h₁ h₂
  have h := call_triangle x (chord x y u) y (u * s) ((1 - u) * s)
  rw [show u * s + (1 - u) * s = s by ring] at h
  linarith

lemma call_chord' (x y : X) (u : I) (s : ℝ) :
    call (chord x y u) x (u * s) = u * call y x s := by
  have h := call_sub_rev x (chord x y u) (u * -s)
  have h' := call_sub_rev x y (-s)
  rw [call_chord, mul_neg, neg_neg, len_chord] at h
  rw [neg_neg] at h'
  linear_combination (u : ℝ) * h' - h

end

lemma call_dil {X : Type*} [WBTCone X] (x y : X) {u : ℝ} (hu : 0 ≤ u) (s : ℝ) :
    call (dil u x) (dil u y) (u * s) = u * call x y s := by
  rw [call, ← dil_shift hu, gap_dil hu, call]

end OAI.NumberTheory.HeckeWeil.AR
