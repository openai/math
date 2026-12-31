module

public import OAI.Analysis.AsymptoticField.Periodic
public import OAI.Analysis.AsymptoticField.StepCount
import OAI.Analysis.AsymptoticField.FrequencyBand
import OAI.Analysis.AsymptoticField.Param

/-!
# Multi-angle periodic Fourier coefficients

Iterating the 1-dimensional projection. For separate frequency supports in
an internal box, exact reconstruction with a *single* internal sum over
that box (`mpcf_inversion`). No representative needed here.

Our functions are NI (near-internal), not on the sequence space; we
work on the collapsed field. In particular, `isum` (summation over
integers, both endpoints included) needs joint near-internality for
some of its rules. Likewise we carry joint near-internality through
the projections. This allows coefficients to be used later with
internal summation bounds, with no requirement of standard cardinality
for the spectrum. The number of angles *is* standard finite.
-/

open scoped OAI.Analysis.NormEstimates

namespace OAI.Analysis

public noncomputable section

namespace AsymptoticField

open Set
open scoped FastCol

variable [Scale] {ι : Type} [Fintype ι] [DecidableEq ι]

local notation "Θ" => ι → 𝓡

namespace MultiPCF

/-- Project in a single angle. -/
def axis (i : ι) (k : 𝓡) (f : Θ → 𝓒) (x : Θ) : 𝓒 :=
  pcf 1 (fun t => f (x + Pi.single i t)) k

/-- Successive projection. -/
def project (l : List ι) (m : Θ) (f : Θ → 𝓒) : Θ → 𝓒 :=
  l.foldr (fun i => axis i (m i)) f

section

omit [Fintype ι]

theorem axis_apply (i : ι) (k : 𝓡) (f : Θ → 𝓒) (x : Θ) :
    axis i k f x = pcf 1 (fun t => f (x + Pi.single i t)) k := by rfl

theorem project_empty (m : Θ) (f : Θ → 𝓒) : project [] m f = f := by rfl

theorem project_cons (i : ι) (l : List ι) (m : Θ) (f : Θ → 𝓒) :
    project (i :: l) m f = axis i (m i) (project l m f) := by rfl

end

end MultiPCF
open MultiPCF

/-- Period-one Fourier coefficient on a finite product. -/
def mpcf (f : Θ → 𝓒) (m : Θ) : 𝓒 :=
  project Finset.univ.toList m f 0

/-! ## Regularity with parameters -/

section

variable {X : Type} {X₀ : ℕ → Type} [Model X X₀] {S : Set X}
variable {f : X → (ι → 𝓡) → 𝓒} {m : X → (ι → 𝓡)}

omit [Fintype ι] in
theorem NearlyInternalOn.pi_single {k : X → 𝓡} (hk : NearlyInternalOn k S) (i : ι) :
    NearlyInternalOn (fun x => (Pi.single i (k x) : Θ)) S := by
  refine NearlyInternalOn.pi fun j => ?_
  by_cases e : j = i
  · simpa only [e, Pi.single_eq_same]
  · simp only [Pi.single_eq_of_ne e]
    exact .const _

theorem MultiPCF.ni_project (hf : NearlyInternalOn (fun p : X × Θ => f p.1 p.2) (S ×ˢ univ))
    (hm : NearlyInternalOn m S) (l : List ι) :
    NearlyInternalOn (fun p : X × Θ => project l (m p.1) (f p.1) p.2) (S ×ˢ univ) := by
  induction l with
  | nil => exact hf
  | cons i l ih =>
    simp only [project_cons, axis]
    have hm' : NearlyInternalOn (fun p : X × Θ => m p.1 i) (S ×ˢ univ) :=
      (hm.apply i).comp NearlyInternalOn.id.fst fun _ h => h.1
    exact NearlyInternalOn.pcf (P := 1)
      (F := fun (p : X × Θ) t => project l (m p.1) (f p.1) (p.2 + (Pi.single i t : Θ)))
      (ih.comp (NearlyInternalOn.id.fst.fst.prod
        (NearlyInternalOn.id.fst.snd.add (NearlyInternalOn.id.snd.pi_single i)))
        fun _ h => ⟨h.1.1, trivial⟩) hm'

theorem NearlyInternalOn.mpcf (hf : NearlyInternalOn (fun p : X × Θ => f p.1 p.2) (S ×ˢ univ))
    (hm : NearlyInternalOn m S) : NearlyInternalOn (fun x => mpcf (f x) (m x)) S := by
  unfold AsymptoticField.mpcf
  exact (ni_project (f := f) hf hm Finset.univ.toList).comp
    (f := fun x => (x, 0)) (.prod .id (.const 0)) fun _ h => ⟨h, trivial⟩

variable [NormedAddCommGroup X] [NormedSpace 𝓡 X]

theorem RegularOn.pi_single {k : X → 𝓡} (hk : RegularOn k S) (i : ι) :
    RegularOn (fun x => (Pi.single i (k x) : Θ)) S := by
  refine RegularOn.pi fun j => ?_
  by_cases e : j = i
  · simpa only [e, Pi.single_eq_same]
  · simp only [Pi.single_eq_of_ne e]
    exact .const _

variable [ModelVectorSpace X X₀] [FiniteDimensional 𝓡 X]

theorem RegularOn.pcf_one {F : X → 𝓡 → 𝓒} {k : X → 𝓡}
    (hf : RegularOn (fun p : X × 𝓡 => F p.1 p.2) (S ×ˢ uIcc 0 1))
    (hk : RegularOn k S) (hs : IsOpen S) :
    RegularOn (fun x => pcf 1 (F x) (k x)) S := by
  have hk' : RegularOn (fun p : X × 𝓡 => k p.1) (S ×ˢ uIcc 0 1) :=
    hk.comp RegularOn.id.fst fun _ h => h.1
  simp only [pcf, inv_one, one_smul]
  exact intervalIntegral_const_open (((hk'.neg).cchar 1 RegularOn.id.snd).mul hf) hs

private theorem reg_project (hf : RegularOn (fun p : X × Θ => f p.1 p.2) (S ×ˢ univ))
    (hm : RegularOn m S) (hs : IsOpen S) (l : List ι) :
    RegularOn (fun p : X × Θ => project l (m p.1) (f p.1) p.2) (S ×ˢ univ) := by
  induction l with
  | nil => exact hf
  | cons i l ih =>
    simp only [project_cons, axis]
    have hm' : RegularOn (fun p : X × Θ => m p.1 i) (S ×ˢ univ) :=
      (hm.apply i).comp RegularOn.id.fst fun _ h => h.1
    exact RegularOn.pcf_one
      (F := fun (p : X × Θ) t => project l (m p.1) (f p.1) (p.2 + (Pi.single i t : Θ)))
      (ih.comp (RegularOn.id.fst.fst.prod (RegularOn.id.fst.snd.add (RegularOn.id.snd.pi_single i)))
        fun _ h => ⟨h.1.1, trivial⟩) hm' (hs.prod isOpen_univ)

theorem RegularOn.mpcf (hf : RegularOn (fun p : X × Θ => f p.1 p.2) (S ×ˢ univ))
    (hm : RegularOn m S) (hs : IsOpen S) : RegularOn (fun x => mpcf (f x) (m x)) S := by
  unfold AsymptoticField.mpcf
  exact (reg_project (f := f) hf hm hs Finset.univ.toList).comp
    (f := fun x => (x, 0))
    (.prod .id (.const 0)) fun _ h => ⟨h, trivial⟩

variable {x : X} {P : Set X} {A : ℝ}

theorem JetBound.pcf_one {F : X → 𝓡 → 𝓒}
    (hf : RegularOn (fun p : X × 𝓡 => F p.1 p.2) (S ×ˢ uIcc 0 1))
    (hs : IsOpen S) (hx : x ∈ S)
    (hj : ∀ t ∈ uIcc 0 1, JetBound P (fun y => F y t) x A)
    (k : 𝓡) :
    JetBound P (fun y => pcf 1 (F y) k) x A := by
  let G (y : X) (t : 𝓡) := cchar 1 (-k) t * F y t
  have hr : RegularOn (fun p : X × 𝓡 => G p.1 p.2) (S ×ˢ uIcc 0 1) :=
    .mul (.cchar 1 (.const _) RegularOn.id.snd) hf
  have hb : ∀ t ∈ uIcc 0 1, JetBound P (fun y => G y t) x A := by
    intro t ht
    simpa only [norm_cchar, one_mul] using (const (cchar 1 (-k) t)).mul (hj t ht)
  simpa only [pcf, inv_one, one_smul, sub_zero, norm_one, one_mul] using
    ci (f := G) hr hs hx hb

/-- Taking a fixed coefficient preserves jet bounds in parameters. -/
theorem JetBound.mpcf (hf : RegularOn (fun p : X × Θ => f p.1 p.2) (S ×ˢ univ))
    (hs : IsOpen S) (hx : x ∈ S)
    (hj : ∀ z, JetBound P (fun y => f y z) x A) (v : Θ) :
    JetBound P (fun y => mpcf (f y) v) x A := by
  suffices ∀ l z, JetBound P (fun y => project l v (f y) z) x A from
    this Finset.univ.toList 0
  intro l
  induction l with
  | nil => exact hj
  | cons i l ih =>
    intro z
    simp only [project_cons, axis]
    refine pcf_one (F := fun y t => project l v (f y) (z + (Pi.single i t : Θ)))
      ?_ hs hx (fun t _ => ih (z + (Pi.single i t : Θ))) (v i)
    exact (reg_project (f := f) hf (.const v) hs l).comp
      (f := fun p : X × 𝓡 => (p.1, z + (Pi.single i p.2 : Θ)))
      (.prod RegularOn.id.fst ((RegularOn.const z).add (RegularOn.id.snd.pi_single i)))
      fun _ h => ⟨h.1, trivial⟩

end

variable {f g : (ι → 𝓡) → 𝓒}

private theorem project_ni (hf : NearlyInternal f) (l : List ι) (m : Θ) :
    NearlyInternal (project l m f) := by
  have he := ni_project (X := 𝓡) (S := univ) (f := fun _ => f)
    (hf.after NearlyInternalOn.id.snd) (.const m) l
  exact he.comp (f := fun x => (0, x)) (.prod (.const 0) .id) fun _ _ => ⟨trivial, trivial⟩

private theorem ni_slice (hf : NearlyInternal f) (i : ι) (x : Θ) :
    NearlyInternal (fun t => f (x + Pi.single i t)) :=
  hf.after ((NearlyInternalOn.const x).add (NearlyInternalOn.pi_single .id i))

/-! ## Linearity and bounds -/

private theorem ni_slice' (hf : NearlyInternal f) (i : ι) (x : Θ) :
    NearlyInternalOn (fun t => f (x + Pi.single i t)) (uIcc 0 1) :=
  (ni_slice hf i x).mono (subset_univ _)

theorem mpcf_add (hf : NearlyInternal f) (hg : NearlyInternal g) (m : Θ) :
    mpcf (fun x => f x + g x) m = mpcf f m + mpcf g m := by
  suffices ∀ l x, project l m (fun z => f z + g z) x = project l m f x + project l m g x from
    this Finset.univ.toList 0
  intro l
  induction l with
  | nil => exact fun _ => rfl
  | cons i l ih =>
    intro x
    simp only [project_cons, axis, ih]
    exact pcf_add (ni_slice' (project_ni hf l m) i x) (ni_slice' (project_ni hg l m) i x) (m i)

theorem mpcf_cmul (z : 𝓒) (hf : NearlyInternal f) (m : Θ) :
    mpcf (fun x => z * f x) m = z * mpcf f m := by
  suffices ∀ l x, project l m (fun x => z * f x) x = z * project l m f x from
    this Finset.univ.toList 0
  intro l
  induction l with
  | nil => exact fun _ => rfl
  | cons i l ih =>
    intro x
    simp only [project_cons, axis, ih]
    exact pcf_cmul z (ni_slice' (project_ni hf l m) i x) (m i)

theorem mpcf_smul (c : 𝓡) (hf : NearlyInternal f) (m : Θ) :
    mpcf (fun x => c • f x) m = c • mpcf f m := by
  simp only [Algebra.smul_def, mpcf_cmul _ hf]

private theorem norm_axis_le (hf : NearlyInternal f) {A : ℝ} (h : ∀ x, ‖f x‖ ≤ A)
    (i : ι) (k : 𝓡) (x : Θ) : ‖axis i k f x‖ ≤ A :=
  norm_pcf_le one_ne_zero (ni_slice' hf i x) (fun _ _ => h _) _

theorem norm_mpcf_le (hf : NearlyInternal f) {A : ℝ} (h : ∀ x, ‖f x‖ ≤ A) (m : Θ) :
    ‖mpcf f m‖ ≤ A := by
  suffices ∀ l x, ‖project l m f x‖ ≤ A from this Finset.univ.toList 0
  intro l
  induction l with
  | nil => exact h
  | cons i l ih => exact norm_axis_le (project_ni hf l m) ih i _

/-! ## Translation law -/

section

omit [Fintype ι]

private theorem project_translate (l : List ι) (m a : Θ) (f : Θ → 𝓒) :
    ∀ x, project l m (fun z => f (z + a)) x = project l m f (x + a) := by
  induction l with
  | nil => exact fun _ => rfl
  | cons i l ih =>
    intro x
    simp only [project_cons, axis, ih, add_right_comm x _ a]

private theorem project_periodic {a : Θ} (hp : Function.Periodic f a)
    (l : List ι) (m : Θ) : Function.Periodic (project l m f) a := by
  intro x
  rw [← project_translate, funext hp]

private theorem per_slice {i : ι} (hp : Function.Periodic f (Pi.single i 1)) (x : Θ) :
    Function.Periodic (fun t : 𝓡 => f (x + (Pi.single i t : Θ))) 1 := by
  intro t
  dsimp only
  rw [Pi.single_add, ← add_assoc, hp]

end

theorem MultiPCF.project_single (hf : NearlyInternal f) {i : ι}
    (hp : Function.Periodic f (Pi.single i 1)) {m : Θ} (hm : m i ∈ cInt)
    (t : 𝓡) {l : List ι} (hi : i ∈ l) :
    ∀ x, project l m f (x + Pi.single i t) = cchar 1 (m i) t * project l m f x := by
  induction l with
  | nil => simp at hi
  | cons j l ih =>
    intro x
    simp only [project_cons, axis]
    rcases List.mem_cons.mp hi with rfl | hi
    · simp only [add_assoc, ← Pi.single_add]
      exact pcf_translate (ni_slice (project_ni hf l m) _ x)
        (per_slice (project_periodic hp l m) x) hm t
    · simp only [add_right_comm x (Pi.single i t : Θ), ih hi]
      exact pcf_cmul _ (ni_slice' (project_ni hf l m) j x) (m j)

private theorem project_full (hf : NearlyInternal f) (hp : ∀ i, Function.Periodic f (Pi.single i 1))
    {m : Θ} (hm : ∀ i, m i ∈ cInt) (a : Θ) :
    project Finset.univ.toList m f a = cchar 1 1 (m ⬝ᵥ a) * mpcf f m := by
  let r (s : Finset ι) : Θ := ∑ i ∈ s, Pi.single i (a i)
  suffices ∀ s, project Finset.univ.toList m f (r s) =
      cchar 1 1 (m ⬝ᵥ r s) * mpcf f m from
    (show r Finset.univ = a from Finset.univ_sum_single a) ▸ this Finset.univ
  intro s
  induction s using Finset.induction with
  | empty => simp [r, mpcf]
  | @insert i s hi ih =>
    have hr : r (insert i s) = Pi.single i (a i) + r s := Finset.sum_insert hi
    have he : cchar 1 1 (m i * a i) = cchar 1 (m i) (a i) := by
      simp only [cchar, div_one, mul_one, mul_assoc]
    rw [hr, dotProduct_add, dotProduct_single, cchar_add, he,
      add_comm _ (r s), project_single hf (hp i) (hm i) _ (by simp), ih, mul_assoc]

theorem mpcf_translate (hf : NearlyInternal f) (hp : ∀ i, Function.Periodic f (Pi.single i 1))
    {m : Θ} (hm : ∀ i, m i ∈ cInt) (a : Θ) :
    mpcf (fun z => f (z + a)) m = cchar 1 1 (m ⬝ᵥ a) * mpcf f m := by
  rw [mpcf, project_translate, zero_add, project_full hf hp hm]

/-! ## Commutation of single-axis projections and bandwidth -/

theorem MultiPCF.axis_comm (hf : NearlyInternal f) (i j : ι) (k l : 𝓡) :
    axis i k (axis j l f) = axis j l (axis i k f) := by
  funext x
  simp only [axis]
  rw [pcf_swap (F := fun t u => f (x + (Pi.single i t : Θ) + (Pi.single j u : Θ)))]
  · simp only [add_right_comm]
  · exact hf.after
      (((NearlyInternalOn.const x).add (NearlyInternalOn.id.fst.pi_single i)).add
        (NearlyInternalOn.id.snd.pi_single j))

private theorem axis_project_bound (hf : NearlyInternal f) {A : ℝ} {i : ι} {k : 𝓡}
    (h : ∀ x, ‖axis i k f x‖ ≤ A) (l : List ι) (m : Θ) :
    ∀ x, ‖axis i k (project l m f) x‖ ≤ A := by
  induction l with
  | nil => exact h
  | cons j l ih =>
    rw [project_cons, axis_comm (project_ni hf l m)]
    have n : NearlyInternal (axis i k (project l m f)) := by
      simpa only [project_cons, project_empty] using
        project_ni (project_ni hf l m) [i] (fun _ => k)
    exact norm_axis_le n ih j _

private theorem project_bound_via (hf : NearlyInternal f) (i : ι) (m : Θ) {A : ℝ}
    (h : ∀ x, ‖axis i (m i) f x‖ ≤ A) {l : List ι} (hi : i ∈ l) :
    ∀ x, ‖project l m f x‖ ≤ A := by
  induction l with
  | nil => simp at hi
  | cons j l ih =>
    rcases List.mem_cons.mp hi with rfl | hi
    · exact axis_project_bound hf h l m
    · exact norm_axis_le (project_ni hf l m) (ih hi) j _

/-- A bound on the coefficient via any one angular projection. -/
theorem norm_mpcf_via (hf : NearlyInternal f) (j : ι) (m : Θ)
    {B : ℝ} (h : ∀ x : Θ,
      ‖pcf 1 (fun t => f (x + (Pi.single j t : Θ))) (m j)‖ ≤ B) :
    ‖mpcf f m‖ ≤ B :=
  project_bound_via hf j m h (by simp) _

theorem mpcf_eq_zero (hf : NearlyInternal f) (m : Θ) (i : ι)
    (h : ∀ x : Θ, pcf 1 (fun t => f (x + (Pi.single i t : Θ))) (m i) = 0) : mpcf f m = 0 :=
  norm_le_zero_iff.mp (norm_mpcf_via hf i m fun x => norm_le_zero_iff.mpr (h x))

/-! ## Enumerating integer boxes -/

namespace MultiPCF

/-- Extract frequencies from successive digits in base `2 N + 1`. -/
def digits (N : 𝓡) : List ι → 𝓡 → Θ
  | [], _ => 0
  | i :: l, k =>
    let b := 2 * N + 1
    Function.update (digits N l (iquot k b)) i (irem k b - N)

/-- One index for the whole spectrum. -/
def encode (N k : 𝓡) : Θ :=
  digits N Finset.univ.toList k

variable {N : 𝓡}

theorem base_mem (hn : N ∈ cInt) : 2 * N + 1 ∈ cInt := by
  rw [two_mul]
  exact cInt.add_mem (cInt.add_mem hn hn) cInt.one_mem

theorem base_pos (hn : 0 ≤ N) : 0 < 2 * N + 1 :=
  add_pos_of_nonneg_of_pos (mul_nonneg zero_le_two hn) zero_lt_one

/-- Bounding the cost of summation over a frequency box. -/
theorem norm_size_le {A : ℝ} (hA : 1 ≤ A) (h : ‖N‖ ≤ A) {d d' : ℕ} (hd : d ≤ d') :
    ‖(2 * N + 1) ^ d‖ ≤ A ^ d' := by
  have hb : ‖2 * N + 1‖ ≤ A := by
    rw [two_mul]
    exact um_add (um_add h h) (norm_one.trans_le hA)
  rw [norm_pow]
  exact (pow_le_pow_left₀ (norm_nonneg _) hb d).trans (pow_le_pow_right₀ hA hd)

omit [Fintype ι] in
theorem ni_digits (hn : N ∈ cInt) (hn0 : 0 ≤ N) (l : List ι) :
    NearlyInternalOn (digits N l) (cInt : Set 𝓡) := by
  induction l with
  | nil => simp only [digits]; exact .const _
  | cons i l ih =>
    refine NearlyInternalOn.pi fun j => ?_
    simp only [digits]
    by_cases e : j = i
    · simp only [e, Function.update_self]
      exact (NearlyInternalOn.id.irem (.const _) (fun _ h => h) (fun _ _ => base_mem hn)
        (fun _ _ => base_pos hn0)).sub (.const _)
    · simp only [Function.update_of_ne e]
      exact (ih.apply j).comp
        (NearlyInternalOn.id.iquot (.const _) (fun _ h => h) (fun _ _ => base_mem hn)
          (fun _ _ => base_pos hn0)) (fun _ _ => iquot_mem ..)

theorem ni_encode (hn : N ∈ cInt) (hn0 : 0 ≤ N) :
    NearlyInternalOn (encode (ι := ι) N) (cInt : Set 𝓡) :=
  ni_digits hn hn0 Finset.univ.toList

private theorem shift_bounds {k : 𝓡} : -N ≤ k - N ∧ k - N ≤ N ↔ 0 ≤ k ∧ k ≤ 2 * N := by
  rw [le_sub_iff_add_le, sub_le_iff_le_add, neg_add_cancel, two_mul]

omit [Fintype ι] in
private theorem digits_spec (hn : N ∈ cInt) {k : 𝓡} (hk : k ∈ cInt) (l : List ι) (j : ι) :
    digits N l k j ∈ cInt ∧ (0 ≤ N → -N ≤ digits N l k j ∧ digits N l k j ≤ N) := by
  induction l generalizing k with
  | nil => rw [digits]; exact ⟨zero_mem _, fun h => ⟨neg_nonpos.mpr h, h⟩⟩
  | cons i l ih =>
    simp only [digits]
    by_cases e : j = i
    · simp only [e, Function.update_self]
      have u := irem_mem hk (base_mem hn)
      refine ⟨sub_mem u hn, fun h => shift_bounds.mpr ?_⟩
      have d := (mem_irange_sub_one (a := 0) (base_mem hn)).mpr
        ⟨u, irem_nonneg _ (base_pos h), irem_lt _ (base_pos h)⟩
      rw [add_sub_cancel_right] at d
      exact d.2
    · rw [Function.update_of_ne e]
      exact ih (iquot_mem ..)

theorem encode_mem (hn : N ∈ cInt) {k : 𝓡} (hk : k ∈ cInt) (j : ι) :
    encode N k j ∈ cInt :=
  (digits_spec hn hk Finset.univ.toList j).1

omit [Fintype ι] in
theorem digits_mem (hn : N ∈ cInt) (hn0 : 0 ≤ N) {k : 𝓡} (hk : k ∈ cInt)
    (l : List ι) (j : ι) : digits N l k j ∈ irange (-N) N := by
  exact ⟨(digits_spec hn hk l j).1, (digits_spec hn hk l j).2 hn0⟩

omit [Fintype ι] in
theorem digits_off (k : 𝓡) {l : List ι} {j} (hj : j ∉ l) : digits N l k j = 0 := by
  induction l generalizing k <;> simp_all [digits]

end MultiPCF

/-! ## Reconstruction -/

variable {N : 𝓡}

-- One-dimensional inversion, after multiplying the signal by
-- a character to put its spectrum into the digit interval.
private theorem invert_single {g : 𝓡 → 𝓒} (hg : NearlyInternal g) (hp : Function.Periodic g 1)
    (hn : N ∈ cInt) (hv : ∀ k ∈ cInt, k ∉ irange (-N) N → pcf 1 g k = 0) :
    isum 0 (2 * N + 1 - 1) (fun k => pcf 1 g (k - N)) = g 0 := by
  let h (t) := cchar 1 N t * g t
  have hh : NearlyInternal h := .mul (.cchar 1 (.const _) .id) hg
  have hp' : Function.Periodic h 1 := (cchar_periodic 1 hn).mul hp
  have hv' : ∀ k ∈ cInt, k ∉ irange 0 (2 * N) → pcf 1 h k = 0 := by
    intro k hk hkr
    rw [pcf_shift_freq]
    exact hv _ (sub_mem hk hn) fun e => hkr ⟨hk, shift_bounds.mp e.2⟩
  simpa only [h, cchar_zero, one_mul, pcf_shift_freq, add_sub_cancel_right] using
    pcf_inversion hh hp' zero_lt_one hv' 0

omit [Fintype ι] in
private theorem project_update (f : Θ → 𝓒) (m : Θ) {i : ι} {l : List ι}
    (hi : i ∉ l) (k : 𝓡) :
    project l (Function.update m i k) f = project l m f := by
  induction l with
  | nil => simp only [project_empty]
  | cons j l ih =>
    simp only [List.mem_cons, not_or] at hi
    rw [project_cons, project_cons, ih hi.2, Function.update_of_ne (Ne.symm hi.1)]

-- The axis band bound survives taking arbitrary further projections
-- (commutation); hence we can invert even after projecting.
private theorem axis_recover (hf : NearlyInternal f)
    {i : ι} (hp : Function.Periodic f (Pi.single i 1))
    (hn : N ∈ cInt)
    (hv : ∀ k ∈ cInt, k ∉ irange (-N) N → axis i k f = fun _ => 0)
    (l : List ι) (m : Θ) (x : Θ) :
    isum 0 (2 * N + 1 - 1) (fun k => axis i (k - N) (project l m f) x) = project l m f x := by
  have h := invert_single (ni_slice (project_ni hf l m) i x)
    (per_slice (project_periodic hp l m) x) hn fun k hk hkn =>
      norm_le_zero_iff.mp (axis_project_bound hf
        (fun y => norm_le_zero_iff.mpr (congrFun (hv k hk hkn) y)) l m x)
  simpa only [axis, Pi.single_zero, add_zero] using h

private theorem ni_project_digits (hf : NearlyInternal f) (hn : N ∈ cInt) (hn0 : 0 ≤ N)
    (l : List ι) (x : Θ) :
    NearlyInternalOn (fun k => project l (digits N l k) f x) (cInt : Set 𝓡) := by
  have h := ni_project (f := fun _ => f)
    (hf.after NearlyInternalOn.id.snd) (ni_digits hn hn0 l) l
  exact h.comp (f := fun k => (k, x)) (.prod .id (.const x)) fun _ hk => ⟨hk, trivial⟩

/-- Exact partial reconstruction, at an arbitrary point. Bandwidth and
periodicity only in the selected angles are needed. -/
theorem MultiPCF.recover {l : List ι} (hf : NearlyInternal f)
    (hp : ∀ i ∈ l, Function.Periodic f (Pi.single i 1))
    (hn : N ∈ cInt) (hn0 : 0 ≤ N)
    (hv : ∀ i ∈ l, ∀ k ∈ cInt, k ∉ irange (-N) N → axis i k f = fun _ => 0)
    (x : Θ) (hl : l.Nodup) :
    isum 0 ((2 * N + 1) ^ l.length - 1) (fun k => project l (digits N l k) f x) = f x := by
  induction l with
  | nil =>
    rw [List.length_nil, pow_zero, sub_self, isum_singleton cInt.zero_mem]
    rfl
  | cons i l ih =>
    obtain ⟨hi, hl⟩ := List.nodup_cons.mp hl
    have hb := base_mem hn
    have hb' := (base_pos hn0).le
    -- Separate the least significant digit, as an inner sum.
    rw [List.length_cons, pow_succ,
      isum_blocks (cInt.pow_mem hb _) hb (pow_nonneg hb' _) hb'
        ((ni_project_digits hf hn hn0 (i :: l) x).mono fun _ h => h.1)]
    refine Eq.trans (isum_congr ?_) (ih (fun j hj => hp j (List.mem_cons_of_mem i hj))
      (fun j hj => hv j (List.mem_cons_of_mem i hj)) hl)
    intro k hk
    refine Eq.trans (isum_congr ?_) (axis_recover hf (hp i List.mem_cons_self)
      hn (hv i List.mem_cons_self) l (digits N l k) x)
    intro j hj
    obtain ⟨hq, hr⟩ := iquot_irem_mul_add _ hk.1 hj
    dsimp only
    rw [project_cons, digits]
    simp only [hq, hr, Function.update_self, project_update f _ hi]

/-- Exact reconstruction by sum over one internal integer interval,
given separate periodicity and bandwidth `N` in each angle. -/
theorem mpcf_inversion (hf : NearlyInternal f) (hp : ∀ i, Function.Periodic f (Pi.single i 1))
    (hn : N ∈ cInt) (hn0 : 0 ≤ N)
    (hv : ∀ (i : ι) (x : Θ), ∀ k ∈ cInt, k ∉ irange (-N) N →
      pcf 1 (fun t => f (x + (Pi.single i t : Θ))) k = 0)
    (a : Θ) :
    isum 0 ((2 * N + 1) ^ (Fintype.card ι) - 1)
      (fun k => cchar 1 1 (encode N k ⬝ᵥ a) * mpcf f (encode N k)) = f a := by
  have h := recover hf (fun i _ => hp i) hn hn0
    (fun i _ k hk hkn => funext fun x => hv i x k hk hkn)
    a (Finset.nodup_toList Finset.univ)
  rw [Finset.length_toList, Finset.card_univ] at h
  refine Eq.trans (isum_congr ?_) h
  intro k hk
  exact (project_full hf hp (encode_mem hn hk.1) a).symm

end AsymptoticField

end

end OAI.Analysis
