module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SobIntWeak
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.RawSpace.SobIntRaw

/-!
# Integer Sobolev seminorm estimates

`hNorm` is the ℓ² sum of the L² norms through order `n`, over ordered
words in coordinate partials. The words let us recurse exactly
(`hNorm_sq_succ`): separate off the empty word, partition the rest by the
*last* letter (innermost derivative).

To get a usable estimate even though `hNorm` uses fixed representatives of
the weak partials (`wpds`), supply any weak jet — see `WJet.norm_sq`.
In particular we get a seminorm on the space of fields satisfying
`MemH`. This is a `RawSpace`, so we can switch to the bundled seminormed
space `(memHSpace ..).El` as needed.
-/

public section
noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors

set_option autoImplicit false
open scoped Accelerate FastAdditive

open Filter MeasureTheory Set
open scoped ContDiff Topology

/-! ## Words and recursion -/

variable {d : ℕ} {E F : Type}
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  {s t : Set (X d)} {f g : X d → E} {n m : ℕ}

@[simp] lemma mem_hWords {w : List (Fin d)} : w ∈ hWords d n ↔ w.length ≤ n := by
  induction n generalizing w with
  | zero => simp [hWords]
  | succ n ih =>
    cases w with
    | nil =>
      exact iff_of_true (by rw [hWords]; exact Finset.mem_insert_self ..) (Nat.zero_le _)
    | cons i w => simp [hWords, ih]

lemma hNorm_nonneg (n : ℕ) (f : X d → E) (s : Set (X d)) :
    0 ≤ hNorm n f s := Real.sqrt_nonneg _

lemma hNorm_sq (n : ℕ) (f : X d → E) (s : Set (X d)) :
    hNorm n f s ^ 2 = ∑ w ∈ hWords d n, lpNorm (wpds s w f) 2 (volIn s) ^ 2 :=
  Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)

lemma lpNorm_wpds_le (f : X d → E) (s : Set (X d))
    {w : List (Fin d)} (hw : w.length ≤ n) :
    lpNorm (wpds s w f) 2 (volIn s) ≤ hNorm n f s := by
  apply le_of_sq_le_sq _ (hNorm_nonneg ..)
  rw [hNorm_sq]
  exact Finset.single_le_sum (f := fun v => lpNorm (wpds s v f) 2 (volIn s) ^ 2)
    (fun _ _ => sq_nonneg _) (mem_hWords.mpr hw)

lemma lpNorm_le_hNorm (n : ℕ) (f : X d → E) (s : Set (X d)) :
    lpNorm f 2 (volIn s) ≤ hNorm n f s :=
  lpNorm_wpds_le f s (w := []) (Nat.zero_le _)

lemma hNorm_wpds_le (f : X d → E) (s : Set (X d))
    {w : List (Fin d)} (hw : m + w.length ≤ n) :
    hNorm m (wpds s w f) s ≤ hNorm n f s := by
  apply le_of_sq_le_sq _ (hNorm_nonneg ..)
  rw [hNorm_sq, hNorm_sq]
  have hs : (hWords d m).image (· ++ w) ⊆ hWords d n := by
    intro l hl
    obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hl
    rw [mem_hWords, List.length_append]
    exact le_trans (Nat.add_le_add_right (mem_hWords.mp hv) _) hw
  refine le_of_eq_of_le ?_ (Finset.sum_le_sum_of_subset_of_nonneg hs (fun _ _ _ => sq_nonneg _))
  rw [Finset.sum_image (by intro v _ u _ h; simpa using h)]
  simp_rw [wpds_append]

lemma hNorm_of_le (f : X d → E) (s : Set (X d)) (hm : m ≤ n) :
    hNorm m f s ≤ hNorm n f s :=
  hNorm_wpds_le f s (w := []) hm

lemma hNorm_wpd_le (n : ℕ) (f : X d → E) (s : Set (X d)) (i : Fin d) :
    hNorm n (wpd s i f) s ≤ hNorm (n+1) f s :=
  hNorm_wpds_le f s (w := [i]) le_rfl

lemma hNorm_bound (n : ℕ) (f : X d → E) (s : Set (X d)) {B : ℝ}
    (h : ∀ w : List (Fin d), w.length ≤ n → lpNorm (wpds s w f) 2 (volIn s) ≤ B) :
    hNorm n f s ≤ Real.sqrt (hWords d n).card * B := by
  have hB := lpNorm_nonneg.trans (h [] (Nat.zero_le _))
  apply le_of_sq_le_sq _ (mul_nonneg (Real.sqrt_nonneg _) hB)
  rw [hNorm_sq, mul_pow, Real.sq_sqrt (Nat.cast_nonneg _)]
  exact le_trans (Finset.sum_le_sum fun w hw =>
    pow_le_pow_left₀ lpNorm_nonneg (h w (mem_hWords.mp hw)) 2) (by simp)

lemma sum_hWords_succ (n : ℕ) {M : Type*} [AddCommMonoid M]
    (a : List (Fin d) → M) :
    ∑ w ∈ hWords d (n+1), a w =
      a [] + ∑ i, ∑ w ∈ hWords d n, a (w ++ [i]) := by
  rw [← Finset.add_sum_erase _ _ (show [] ∈ hWords d (n+1) from by simp),
    ← Finset.sum_product']
  refine congrArg (a [] + ·) ?_
  symm
  refine Finset.sum_bij (fun p _ => p.2 ++ [p.1]) ?_ ?_ ?_ (fun _ _ => rfl)
  · rintro ⟨i, w⟩ hw
    simpa using hw
  · rintro ⟨i, w⟩ _ ⟨j, v⟩ _ h
    simpa using congrArg List.reverse h
  · intro w hw
    induction w using List.reverseRecOn with
    | nil => simp at hw
    | append_singleton w i =>
      exact ⟨(i, w), by simpa using hw, rfl⟩

lemma hNorm_sq_succ (n : ℕ) (f : X d → E) (s : Set (X d)) :
    hNorm (n+1) f s ^ 2 =
      lpNorm f 2 (volIn s) ^ 2 + ∑ i : Fin d, hNorm n (wpd s i f) s ^ 2 := by
  simp_rw [hNorm_sq, sum_hWords_succ, wpds_append]
  rfl

lemma hNorm_order_zero (f : X d → E) (s : Set (X d)) :
    hNorm 0 f s = lpNorm f 2 (volIn s) := by
  simp [hNorm, hWords, wpds, Real.sqrt_sq lpNorm_nonneg]

lemma hNorm_succ_le (n : ℕ) (f : X d → E) (s : Set (X d)) :
    hNorm (n+1) f s ≤ lpNorm f 2 (volIn s) + ∑ i, hNorm n (wpd s i f) s := by
  have hp : 0 ≤ ∑ i, hNorm n (wpd s i f) s := Finset.sum_nonneg (fun _ _ => hNorm_nonneg ..)
  apply le_of_sq_le_sq _ (add_nonneg lpNorm_nonneg hp)
  rw [hNorm_sq_succ, add_sq]
  exact add_le_add (le_add_of_nonneg_right
      (mul_nonneg (mul_nonneg (by norm_num) lpNorm_nonneg) hp))
    (Finset.sum_sq_le_sq_sum_of_nonneg fun _ _ => hNorm_nonneg ..)

/-! ## Jets and linearity -/

variable [CompleteSpace E] [CompleteSpace F]

lemma WJet.norm_sq {j : List (Fin d) → X d → E} (h : WJet n s f j) :
    hNorm n f s ^ 2 = ∑ w ∈ hWords d n, lpNorm (j w) 2 (volIn s) ^ 2 := by
  rw [hNorm_sq]
  exact Finset.sum_congr rfl fun w hw => by rw [mae_lp (h.ae (mem_hWords.mp hw))]

omit [CompleteSpace F] in
/-- To dominate the norm by another field's (on possibly different set),
suffices to compare the L² norms for an explicit weak jet. -/
lemma WJet.norm_le_mul {j : List (Fin d) → X d → E} (h : WJet n s f j)
    {u : X d → F} {c : ℝ} (hc : 0 ≤ c)
    (hb : ∀ w : List (Fin d), w.length ≤ n →
      lpNorm (j w) 2 (volIn s) ≤ c * lpNorm (wpds t w u) 2 (volIn t)) :
    hNorm n f s ≤ c * hNorm n u t := by
  apply le_of_sq_le_sq _ (mul_nonneg hc (hNorm_nonneg ..))
  rw [h.norm_sq, mul_pow, hNorm_sq, Finset.mul_sum]
  refine Finset.sum_le_sum fun w hw => ?_
  rw [← mul_pow]
  exact pow_le_pow_left₀ lpNorm_nonneg (hb w (mem_hWords.mp hw)) _

lemma MemH.norm_congr (hf : MemH n f s) (he : f =ᵐ[volIn s] g) :
    hNorm n f s = hNorm n g s := by
  apply (sq_eq_sq₀ (hNorm_nonneg ..) (hNorm_nonneg ..)).mp
  rw [(hf.jet_congr he).norm_sq, hNorm_sq]

lemma MemH.norm_mono_interior (hf : MemH n f s) (ht : interior t ⊆ interior s) :
    hNorm n f t ≤ hNorm n f s := by
  rw [← one_mul (hNorm n f s)]
  refine (hf.jet_mono ht).norm_le_mul zero_le_one fun w hw => ?_
  rw [one_mul]
  exact mono_measure_lp (hf.lp_wpds hw) (Measure.restrict_mono ht le_rfl)

lemma MemH.norm_mono (hf : MemH n f s) (ht : t ⊆ s) :
    hNorm n f t ≤ hNorm n f s := hf.norm_mono_interior (interior_mono ht)

@[simp] lemma hNorm_zero : hNorm n (0 : X d → E) s = 0 := by
  apply (sq_eq_sq₀ (hNorm_nonneg ..) le_rfl).mp
  rw [jet_zero.norm_sq]
  simp

lemma MemH.norm_add_le (hf : MemH n f s) (hg : MemH n g s) :
    hNorm n (f + g) s ≤ hNorm n f s + hNorm n g s := by
  apply le_of_sq_le_sq _ (add_nonneg (hNorm_nonneg ..) (hNorm_nonneg ..))
  rw [(hf.jet_add hg).norm_sq, add_sq, hNorm_sq n f, hNorm_sq n g]
  refine le_trans (Finset.sum_le_sum fun w hw => pow_le_pow_left₀ lpNorm_nonneg
    (lpNorm_add_le (hf.lp_wpds (mem_hWords.mp hw)) (by norm_num)) 2) ?_
  simp_rw [add_sq, Finset.sum_add_distrib, mul_assoc, ← Finset.mul_sum]
  exact add_le_add_left (add_le_add_right
    (mul_le_mul_of_nonneg_left (Real.sum_mul_le_sqrt_mul_sqrt ..) (by norm_num)) _) _

lemma MemH.norm_smul (hf : MemH n f s) (c : ℝ) :
    hNorm n (c • f) s = |c| * hNorm n f s := by
  apply (sq_eq_sq₀ (hNorm_nonneg ..) (mul_nonneg (abs_nonneg _) (hNorm_nonneg ..))).mp
  rw [(hf.jet_smul c).norm_sq, mul_pow, hNorm_sq]
  simp_rw [lpNorm_const_smul, mul_pow, ← Finset.mul_sum]
  rfl

lemma MemH.norm_neg (hf : MemH n f s) : hNorm n (-f) s = hNorm n f s := by
  simpa using hf.norm_smul (-1)

lemma MemH.norm_sub_le (hf : MemH n f s) (hg : MemH n g s) :
    hNorm n (f - g) s ≤ hNorm n f s + hNorm n g s := by
  rw [sub_eq_add_neg, ← hg.norm_neg]
  exact hf.norm_add_le hg.neg

lemma MemH.norm_eq_zero (hf : MemH n f s) :
    hNorm n f s = 0 ↔ f =ᵐ[volIn s] 0 := by
  refine ⟨fun h => (lpNorm_eq_zero hf.lp (by norm_num)).mp
      (le_antisymm ((lpNorm_le_hNorm ..).trans_eq h) lpNorm_nonneg),
    fun h => (hf.norm_congr h).trans hNorm_zero⟩

/-- Raw space of fields of Sobolev class `n`. No continuity requirement. -/
@[expose]
def memHSpace (n : ℕ) (s : Set (X d)) (G : Type)
    [NormedAddCommGroup G] [NormedSpace ℝ G] [CompleteSpace G] :
    RawSpace (X d → G) where
  Has f := MemH n f s
  size f := hNorm n f s
  zero := memH_zero
  add := MemH.add
  smul c _ hf := hf.smul c
  nonneg _ := hNorm_nonneg ..
  add_le := MemH.norm_add_le
  size_smul c _ hf := hf.norm_smul c

lemma MemH.norm_clm (hf : MemH n f s) (L : E →L[ℝ] F) :
    hNorm n (L ∘ f) s ≤ ‖L‖ * hNorm n f s :=
  (hf.jet_clm L).norm_le_mul (norm_nonneg _) fun _ hw =>
    mono_mul_lp (hf.lp_wpds hw) (norm_nonneg _) (.of_forall fun _ => L.le_opNorm _)

lemma MemH.norm_pd_le (h : MemH (n+1) f s) (hc : COn 1 f (interior s)) (i : Fin d) :
    hNorm n (pd i f) s ≤ hNorm (n+1) f s := by
  rw [← h.pd_eq hc]
  exact hNorm_wpd_le ..

lemma MemH.norm_succ_le (h : MemH (n+1) f s) (hc : COn 1 f (interior s)) :
    hNorm (n+1) f s ≤ lpNorm f 2 (volIn s) + ∑ i, hNorm n (pd i f) s := by
  simp_rw [← h.pd_eq hc]
  exact hNorm_succ_le ..

/-! ## Sums and components -/

variable {ι : Type}

lemma memH_sum {a : Finset ι} {u : ι → X d → E} (h : ∀ i ∈ a, MemH n (u i) s) :
    MemH n (∑ i ∈ a, u i) s :=
  (memHSpace n s E).submodule.sum_mem h

lemma hNorm_sum_le {a : Finset ι} {u : ι → X d → E} (h : ∀ i ∈ a, MemH n (u i) s) :
    hNorm n (∑ i ∈ a, u i) s ≤ ∑ i ∈ a, hNorm n (u i) s := by
  classical
  induction a using Finset.induction_on with
  | empty => simp
  | @insert i a hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi]
    have h' : ∀ j ∈ a, MemH n (u j) s := fun _ hj => h _ (Finset.mem_insert_of_mem hj)
    exact ((h i (Finset.mem_insert_self ..)).norm_add_le (memH_sum h')).trans
      (add_le_add_right (ih h') _)

variable [Fintype ι] {G : ι → Type}
  [∀ i, NormedAddCommGroup (G i)] [∀ i, NormedSpace ℝ (G i)] [∀ i, CompleteSpace (G i)]
  {u : X d → (i : ι) → G i}

lemma MemH.apply (h : MemH n u s) (i : ι) : MemH n (fun x => u x i) s :=
  h.clm (ContinuousLinearMap.proj i)

/-- Reassemble a Sobolev field from finitely many components. -/
lemma memH_of_decomp {v : ∀ i, X d → G i} (L : ∀ i, G i →L[ℝ] E)
    (h : ∀ i, MemH n (v i) s) (he : ∀ x, f x = ∑ i, L i (v i x)) :
    MemH n f s ∧ hNorm n f s ≤ ∑ i, ‖L i‖ * hNorm n (v i) s := by
  have e : f = ∑ i, L i ∘ v i := funext fun x => by rw [Finset.sum_apply]; exact he x
  rw [e]
  exact ⟨memH_sum fun i _ => (h i).clm _,
    (hNorm_sum_le fun i _ => (h i).clm (L i)).trans
      (Finset.sum_le_sum fun i _ => (h i).norm_clm _)⟩

lemma MemH.norm_apply (h : MemH n u s) (i : ι) :
    hNorm n (fun x => u x i) s ≤ hNorm n u s :=
  (h.norm_clm (ContinuousLinearMap.proj i)).trans
    (mul_le_of_le_one_left (hNorm_nonneg ..)
      (ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x => by
        rw [one_mul]
        exact norm_le_pi_norm x i))

private lemma pi_bound (h : ∀ i, MemH n (fun x => u x i) s) :
    MemH n u s ∧ hNorm n u s ≤ ∑ i, hNorm n (fun x => u x i) s := by
  classical
  have a : ∀ x, u x = ∑ i, ContinuousLinearMap.single ℝ G i (u x i) :=
    fun x => (Finset.univ_sum_single (u x)).symm
  obtain ⟨hm, hb⟩ := memH_of_decomp _ h a
  exact ⟨hm, hb.trans (Finset.sum_le_sum fun i _ =>
    mul_le_of_le_one_left (hNorm_nonneg ..) (ContinuousLinearMap.norm_single_le_one ..))⟩

lemma memH_pi : MemH n u s ↔ ∀ i, MemH n (fun x => u x i) s :=
  ⟨MemH.apply, fun h => (pi_bound h).1⟩

lemma MemH.norm_pi (h : MemH n u s) :
    hNorm n u s ≤ ∑ i, hNorm n (fun x => u x i) s :=
  (pi_bound h.apply).2

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors
