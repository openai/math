module

public import OAI.NumberTheory.Langlands.BlochKato.Tone
public import OAI.NumberTheory.Langlands.EN.Slice
public import OAI.NumberTheory.Langlands.EN.GeoBasic
public import Mathlib.Data.Fintype.BigOperators
import OAI.NumberTheory.Langlands.CAT0Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import OAI.NumberTheory.Langlands.EN.ReadLine

/-!
# Tone coordinate calculations

Includes the state well-definedness and product rules below.

A useful principle: `ofParts_le` characterizes the tone by bounds tests.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.BlochKato.Tone

open Lab EN
open scoped Classical

variable {A B : Lab finiteKit}
  {ι κ : Type} [Fintype ι] [Fintype κ] {L : ι → Lab finiteKit} {K : κ → Lab finiteKit}

@[simp] lemma ofParts_self (p : Parts A L) (s : ι → ℝ) (a : A) :
    ofParts p s a a = 0 := by
  simp [ofParts]

private lemma diff_nonempty (p : Parts A L) {a b : A} (h : a ≠ b) :
    (Finset.univ.filter (fun i => p.get i a ≠ p.get i b)).Nonempty := by
  have : ¬ ∀ i, p.get i a = p.get i b := fun he => h (p.eq_of_get_eq he)
  simpa [Finset.Nonempty] using not_forall.mp this

lemma ofParts_le (p : Parts A L) (s : ι → ℝ) {a b : A} (h : a ≠ b) {c : ℝ} :
    ofParts p s a b ≤ c ↔ ∀ i, p.get i a ≠ p.get i b → s i ≤ c := by
  simp [ofParts, diff_nonempty p h, Finset.sup'_le_iff]

lemma le_ofParts (p : Parts A L) (s : ι → ℝ) {a b : A} {i : ι}
    (hi : p.get i a ≠ p.get i b) : s i ≤ ofParts p s a b :=
  (ofParts_le p s (fun he => hi (congrArg _ he))).mp le_rfl i hi

lemma ofParts_eq (p : Parts A L) (s : ι → ℝ) {a b : A} (h : a ≠ b) :
    ∃ i, p.get i a ≠ p.get i b ∧ ofParts p s a b = s i := by
  simp [ofParts, diff_nonempty p h]
  simpa using Finset.exists_mem_eq_sup' (diff_nonempty p h) s

/-- Monotone temperature change, preserves realization. -/
def remap (f : ℝ → ℝ) (t : Tone A) : Tone A :=
  fun a b => if a = b then 0 else f (t a b)

lemma remap_ofParts (p : Parts A L) (s : ι → ℝ) {f : ℝ → ℝ} (hf : Monotone f) :
    remap f (ofParts p s) = ofParts p (f ∘ s) := by
  funext a b
  by_cases h : a = b
  · simp [h, remap]
  simp only [remap, ite_eq_right h]
  obtain ⟨i, hi, he⟩ := ofParts_eq p s h
  apply le_antisymm
  · rw [he]
    exact le_ofParts p (f ∘ s) hi
  · exact (ofParts_le p _ h).mpr fun _ hj => hf (le_ofParts p s hj)

lemma shift_ofParts (p : Parts A L) (s : ι → ℝ) (c : ℝ) :
    shift (ofParts p s) c = ofParts p (fun i => s i + c) :=
  remap_ofParts p s (monotone_id.add_const c)

lemma smul_ofParts (p : Parts A L) (s : ι → ℝ) {c : ℝ} (hc : 0 ≤ c) :
    c • ofParts p s = ofParts p (fun i => c * s i) := by
  have e := remap_ofParts p s (f := (c * ·)) fun _ _ h => mul_le_mul_of_nonneg_left h hc
  refine Eq.trans ?_ e
  funext a b
  by_cases h : a = b <;> simp [h, remap]

lemma ofParts_const (p : Parts A L) (c : ℝ) :
    ofParts p (fun _ => c) = full A c :=
  (remap_ofParts p 0 (f := fun _ => c) monotone_const).symm

@[simp] lemma full_zero (A : Lab finiteKit) : full A 0 = 0 := by
  funext a b; simp [full]

@[simp] lemma ofParts_zero (p : Parts A L) : ofParts p 0 = 0 :=
  (ofParts_const p 0).trans (full_zero A)

/-- Every nontrivial lane is visible. -/
lemma exists_read_lane (p : Parts A L) (i : ι) [Nontrivial (L i)] :
    ∃ a b : A, a ≠ b ∧ ∀ s, ofParts p s a b = s i := by
  let x (j) : L j := Classical.ofNonempty
  obtain ⟨y, hy⟩ := exists_ne (x i)
  let a := p.equiv.symm (Function.update x i y)
  let b := p.equiv.symm x
  have hi : p.get i a ≠ p.get i b := by simpa [a, b] using hy
  have h : a ≠ b := fun he => hi (congrArg _ he)
  refine ⟨a, b, h, fun s => ?_⟩
  obtain ⟨j, hj, he⟩ := ofParts_eq p s h
  by_cases hj' : j = i
  · rwa [hj'] at he
  simp [a, b, hj'] at hj

lemma ofParts_congr (p : Parts A L) {s t : ι → ℝ}
    (h : ∀ i, Nontrivial (L i) → s i = t i) :
    ofParts p s = ofParts p t := by
  funext a b
  by_cases hab : a = b
  · simp [hab]
  apply le_antisymm
  · apply (ofParts_le p s hab).mpr
    intro i hi
    rw [h i ⟨_, _, hi⟩]
    exact le_ofParts p t hi
  · apply (ofParts_le p t hab).mpr
    intro i hi
    rw [← h i ⟨_, _, hi⟩]
    exact le_ofParts p s hi

/-- Changing carrier. -/
def via (e : Gate A B) (p : Parts B L) : Parts A L where
  get i a := p.get i (e a)
  isMap _ := trivial
  bij := p.bij.comp e.toEquiv.bijective

lemma pull_ofParts (e : Gate A B) (p : Parts B L) (s : ι → ℝ) :
    pull e (ofParts p s) = ofParts (via e p) s := by
  rfl

/-- The single-lane presentation. -/
def unitParts (A : Lab finiteKit) : Parts A (fun _ : Unit => A) where
  get _ a := a
  isMap _ := trivial
  bij := ⟨fun _ _ h => congrFun h (), fun x => ⟨x (), rfl⟩⟩

lemma good_full (A : Lab finiteKit) (c : ℝ) : Good (full A c) :=
  ofParts_const (unitParts A) c ▸ good_ofParts ..

lemma good_zero : Good (0 : Tone A) :=
  full_zero A ▸ good_full ..

variable {t : Tone A}

lemma Good.self (ht : Good t) (a : A) : t a a = 0 := by
  obtain ⟨_, _, _, _, _, rfl⟩ := ht
  exact ofParts_self ..

lemma Good.remap (ht : Good t) {f : ℝ → ℝ} (hf : Monotone f) : Good (remap f t) := by
  obtain ⟨_, _, _, _, _, rfl⟩ := ht
  rw [remap_ofParts _ _ hf]
  exact good_ofParts ..

lemma Good.shift (ht : Good t) (c : ℝ) : Good (shift t c) :=
  ht.remap (monotone_id.add_const c)

lemma Good.smul (ht : Good t) {c : ℝ} (hc : 0 ≤ c) : Good (c • t) := by
  obtain ⟨_, _, _, _, _, rfl⟩ := ht
  rw [smul_ofParts _ _ hc]
  exact good_ofParts ..

lemma Good.pull (ht : Good t) (e : Gate B A) : Good (pull e t) := by
  obtain ⟨_, _, _, _, _, rfl⟩ := ht
  rw [pull_ofParts]
  exact good_ofParts ..

end OAI.NumberTheory.Langlands.BlochKato.Tone

/-!
# Tone states are well defined

If two presentations have the same tone, all thresholds give identical readings
(by the control axiom, via matching fibers). Build up the states from these by
interpolation, in lockstep. This proves equality for arbitrary signed temperatures.
-/

namespace OAI.NumberTheory.Langlands.BlochKato.Tone

open Lab EN
open scoped Classical

variable {A B : Lab finiteKit}
  {ι κ : Type} [Fintype ι] [Fintype κ] {L : ι → Lab finiteKit} {K : κ → Lab finiteKit}

variable (G : Geo finiteKit)

/-- The flat of temperature vectors. -/
def flat (p : Parts A L) (s : ι → ℝ) : State G A :=
  tensPi p (fun i => anchor G _ (s i))

section

variable (p : Parts A L)

lemma flat_const (c : ℝ) : flat G p (fun _ => c) = anchor G A c := tensPi_anchor ..

/-- Read all lanes above the threshold. -/
abbrev threshold (s : ι → ℝ) (r : ℝ) := Piece.slice p (fun i => r < s i)

lemma threshold_eq (s : ι → ℝ) (r : ℝ) {a b : A} (h : a ≠ b) :
    threshold p s r a = threshold p s r b ↔ ofParts p s a b ≤ r := by
  rw [threshold, Piece.slice_eq, ofParts_le p s h]
  constructor
  · exact fun hh i hi => le_of_not_gt fun hn => hi (hh i hn)
  · exact fun hh i hi => by_contra fun hn => not_le.mpr hi (hh i hn)

lemma flat_step (s : ι → ℝ) (r d : ℝ) :
    flat G p (fun i => if r < s i then d else 0) = readLine G (threshold p s r) d := by
  rw [flat, threshold, readLine_slice]
  congr 1
  funext i
  split <;> simp

lemma flat_dist_sq (s t : ι → ℝ) :
    dist (flat G p s) (flat G p t) ^ 2 = ∑ i, (s i - t i) ^ 2 * rate G (L i) := by
  rw [flat, flat, dist_tensPi]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [dist_anchor_sq, dist_anchor_zero_sq, lon_anchor]
  ring

lemma flat_interp (s t u : ι → ℝ) {x : ℝ} (hx : 0 ≤ x) (hx' : x ≤ 1)
    (h : ∀ i, s i = (1 - x) * t i + x * u i) :
    flat G p s = interp (flat G p t) (flat G p u) x := by
  have := sub_nonneg.mpr hx'
  apply eq_interp hx hx'
  all_goals
    apply (sq_le_sq₀ dist_nonneg (by positivity)).mp
    rw [flat_dist_sq, mul_pow, flat_dist_sq, Finset.mul_sum]
    apply le_of_eq
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [h]
    ring

private lemma flat_raise (s : ι → ℝ) (a r c : ℝ) (hr : r ≤ a)
    (h : ∀ i, s i ≤ r ∨ a ≤ s i) :
    flat G p (fun i => c * min (s i) a) =
      interp (flat G p (fun i => (2 * c) * min (s i) r))
        (readLine G (threshold p s r) (2 * c * (a - r))) (1 / 2) := by
  rw [← flat_step]
  apply flat_interp G p _ _ _ (by norm_num) (by norm_num)
  intro i
  by_cases hi : s i ≤ r
  · rw [ite_eq_right (not_lt.mpr hi), min_eq_left (hi.trans hr), min_eq_left hi]; ring
  · have hi' := (h i).resolve_left hi
    rw [ite_eq_left (not_le.mp hi), min_eq_right hi', min_eq_right (hr.trans hi')]; ring

end

section

variable (p : Parts A L) (s : ι → ℝ) (q : Parts A K) (t : κ → ℝ)

private lemma capped_eq
    (h : ∀ r d : ℝ, 0 ≤ d →
      readLine G (threshold p s r) d = readLine G (threshold q t r) d)
    (z : Finset ℝ) (a c : ℝ) (hc : 0 ≤ c)
    (ha : ∀ x ∈ z, x ≤ a)
    (hs : ∀ i, s i ∈ z ∨ a ≤ s i)
    (ht : ∀ i, t i ∈ z ∨ a ≤ t i) :
    flat G p (fun i => c * min (s i) a) = flat G q (fun i => c * min (t i) a) := by
  induction z using Finset.induction_on_max generalizing a c with
  | empty =>
    simp only [Finset.notMem_empty, false_or] at hs ht
    simp only [min_eq_right (hs _), min_eq_right (ht _), flat_const]
  | insert r z hz ih =>
    have hra := ha r (Finset.mem_insert_self ..)
    have ord (x : ℝ) (hx : x ∈ insert r z ∨ a ≤ x) : x ≤ r ∨ a ≤ x := by
      apply hx.imp _ id
      intro hm
      rcases Finset.mem_insert.mp hm with rfl | hm
      · exact le_rfl
      · exact (hz x hm).le
    have mem (x : ℝ) (hx : x ∈ insert r z ∨ a ≤ x) : x ∈ z ∨ r ≤ x := by
      rcases hx with hx | hx
      · rcases Finset.mem_insert.mp hx with rfl | hx
        · exact Or.inr le_rfl
        · exact Or.inl hx
      · exact Or.inr (hra.trans hx)

    have := sub_nonneg.mpr hra
    rw [flat_raise G p s a r c hra (fun i => ord _ (hs i)),
      flat_raise G q t a r c hra (fun i => ord _ (ht i)),
      ih r _ (by positivity) (fun x hx => (hz x hx).le)
        (fun i => mem _ (hs i)) (fun i => mem _ (ht i)),
      h _ _ (by positivity)]

end

lemma flat_eq (p : Parts A L) (s : ι → ℝ) (q : Parts A K) (t : κ → ℝ)
    (h : ofParts p s = ofParts q t) : flat G p s = flat G q t := by
  let z := Finset.univ.image s ∪ Finset.univ.image t
  obtain ⟨a, ha⟩ := z.bddAbove
  have hs (i) : s i ∈ z := by simp [z]
  have ht (i) : t i ∈ z := by simp [z]
  have hs' (i) := ha (hs i)
  have ht' (i) := ha (ht i)
  have hth : ∀ r d : ℝ, 0 ≤ d →
      readLine G (threshold p s r) d = readLine G (threshold q t r) d := by
    intro r d hd
    refine readLine_eq G _ _ (fun x y => ?_) hd
    by_cases hxy : x = y
    · simp [hxy]
    rw [threshold_eq _ _ _ hxy, threshold_eq _ _ _ hxy, h]
  simpa only [one_mul, min_eq_left (hs' _), min_eq_left (ht' _)] using
    capped_eq G p s q t hth z a 1 zero_le_one (fun _ hx => ha hx)
      (fun i => .inl (hs i)) (fun i => .inl (ht i))

lemma rate_parts (p : Parts A L) : rate G A = ∑ i, rate G (L i) := by
  simpa [flat_const, ← rate_eq] using flat_dist_sq G p (fun _ => 1) (fun _ => 0)

lemma state_eq_flat (p : Parts A L) (s : ι → ℝ) :
    state G (ofParts p s) = flat G p s := by
  rw [state, ite_eq_left (good_ofParts ..)]
  let P (x : State G A) := ∃ (κ : Type) (_ : Fintype κ) (K : κ → Lab finiteKit)
    (q : Parts A K) (t : κ → ℝ), ofParts q t = ofParts p s ∧ flat G q t = x
  obtain ⟨_, _, _, q, t, h, he⟩ :=
    Classical.epsilon_spec (p := P) ⟨_, ι, inferInstance, L, p, s, rfl, rfl⟩
  exact he.symm.trans (flat_eq G q t p s h)

/-- A tone unambiguously determines its state regardless of coordinates. -/
lemma state_ofParts (p : Parts A L) (s : ι → ℝ) :
    state G (ofParts p s) = tensPi p (fun i => anchor G _ (s i)) :=
  state_eq_flat ..

@[simp] lemma state_full (A : Lab finiteKit) (c : ℝ) :
    state G (full A c) = anchor G A c := by
  rw [← ofParts_const (unitParts A), state_eq_flat, flat_const]

@[simp] lemma state_zero : state G (0 : Tone A) = 0 := by
  rw [← full_zero, state_full, anchor_zero]

lemma state_shift {t : Tone A} (ht : Good t) (c : ℝ) :
    state G (shift t c) = warm (state G t) c := by
  obtain ⟨_, _, _, p, s, rfl⟩ := ht
  rw [shift_ofParts, state_ofParts, state_ofParts, warm_tensPi]
  simp only [warm_anchor]

open Canvas in
lemma state_pull (e : Gate A B) {t : Tone B} (ht : Good t) :
    state G (pull e t) = push e.symm (state G t) := by
  obtain ⟨_, _, _, p, s, rfl⟩ := ht
  rw [pull_ofParts, state_ofParts, state_ofParts,
    ← tile_id_eq, tile_id_tensPi, tile_push, tile_tensPi]
  rfl

private lemma scale_tensor [IsCone G] (p : Parts A L) (x : ∀ i, State G (L i)) (r : ℝ) :
    dilate r (tensPi p x) = tensPi p (fun i => dilate r (x i)) := by
  exact tensPi_induct p (fun _ _ g => dilate r (g G x) = g G (fun i => dilate r (x i)))
    (Subsingleton.elim ..)
    (fun _ _ _ _ _ ih => by dsimp only; rw [dilate_tens, ih])
    (fun _ _ _ ih => by dsimp only; rw [← push_dilate, ih])

lemma state_smul [IsCone G] {t : Tone A} (ht : Good t) {r : ℝ} (hr : 0 ≤ r) :
    state G (r • t) = dilate r (state G t) := by
  obtain ⟨_, _, _, p, s, rfl⟩ := ht
  rw [smul_ofParts p s hr, state_ofParts, state_ofParts, scale_tensor]
  simp only [dilate_anchor _ _ _ hr]

end OAI.NumberTheory.Langlands.BlochKato.Tone

/-!
# Tensoring tones and single readings
-/

namespace OAI.NumberTheory.Langlands.BlochKato.Tone

open Lab EN
open scoped Classical

variable {A B : Lab finiteKit}
  {ι κ : Type} [Fintype ι] [Fintype κ] {L : ι → Lab finiteKit} {K : κ → Lab finiteKit}

section
omit [Fintype ι] [Fintype κ]

variable (p : Parts A L) (q : Parts B K)

/-- Concatenate lanes (independent registers). -/
def join : Parts (A.prod B) (Sum.elim L K) where
  get
    | .inl i, x => p.get i x.1
    | .inr i, x => q.get i x.2
  isMap _ := trivial
  bij := by
    constructor
    · exact fun _ _ h => Prod.ext
        (p.eq_of_get_eq fun i => congrFun h (.inl i))
        (q.eq_of_get_eq fun i => congrFun h (.inr i))
    · intro y
      obtain ⟨a, ha⟩ := p.bij.surjective (fun i => y (.inl i))
      obtain ⟨b, hb⟩ := q.bij.surjective (fun i => y (.inr i))
      refine ⟨(a, b), ?_⟩
      funext i
      cases i with
      | inl i => exact congrFun ha i
      | inr i => exact congrFun hb i

lemma join_inl (i : ι) (a : A.prod B) : (join p q).get (.inl i) a = p.get i a.1 := rfl
lemma join_inr (i : κ) (a : A.prod B) : (join p q).get (.inr i) a = q.get i a.2 := rfl

end

lemma product_le (t : Tone A) (u : Tone B) {a b : A.prod B} (h : a ≠ b) (c : ℝ) :
    product t u a b ≤ c ↔
      (a.1 ≠ b.1 → t a.1 b.1 ≤ c) ∧ (a.2 ≠ b.2 → u a.2 b.2 ≤ c) := by
  by_cases h₁ : a.1 = b.1
  · have h₂ : a.2 ≠ b.2 := fun hh => h (Prod.ext h₁ hh)
    simp [product, h₁, h₂]
  by_cases h₂ : a.2 = b.2 <;> simp [product, h₁, h₂]

lemma ofParts_le' (p : Parts A L) (s : ι → ℝ) (a b : A) (c : ℝ) :
    (a ≠ b → ofParts p s a b ≤ c) ↔
      ∀ i, p.get i a ≠ p.get i b → s i ≤ c := by
  by_cases h : a = b
  · simp [h]
  rw [ofParts_le _ _ h, imp_iff_right h]

lemma product_ofParts (p : Parts A L) (s : ι → ℝ) (q : Parts B K) (t : κ → ℝ) :
    product (ofParts p s) (ofParts q t) = ofParts (join p q) (Sum.elim s t) := by
  funext a b
  by_cases h : a = b
  · simp [product, h]
  apply eq_of_forall_ge_iff
  intro c
  rw [product_le _ _ h, ofParts_le', ofParts_le', ofParts_le _ _ h, Sum.forall]
  rfl

variable (G : Geo finiteKit) {t : Tone A} {u : Tone B}

lemma Good.product (ht : Good t) (hu : Good u) : Good (product t u) := by
  obtain ⟨_, _, _, _, _, rfl⟩ := ht
  obtain ⟨_, _, _, _, _, rfl⟩ := hu
  rw [product_ofParts]
  exact good_ofParts ..

open Canvas in
lemma state_product (ht : Good t) (hu : Good u) :
    state G (product t u) = state G t ⊗ₑ state G u := by
  obtain ⟨_, _, _, _, _, rfl⟩ := ht
  obtain ⟨_, _, _, _, _, rfl⟩ := hu
  rw [product_ofParts, state_ofParts, state_ofParts, state_ofParts,
    ← tile_id_eq, tile_id_tensPi, Fintype.prod_sum_type, tile_tens, tile_tensPi, tile_tensPi]
  rfl

lemma single_eq (p : Piece A B) {c : ℝ} (hc : 0 ≤ c) :
    single p c = pull p.coord (product (full B c) 0) := by
  funext a b
  by_cases h : p a = p b <;> simp [single, pull, product, p.coord_fst, h, full, hc]

lemma good_single (p : Piece A B) {c : ℝ} (hc : 0 ≤ c) : Good (single p c) := by
  rw [single_eq p hc]
  exact ((good_full ..).product good_zero).pull _

lemma state_single (p : Piece A B) {c : ℝ} (hc : 0 ≤ c) :
    state G (single p c) = readLine G p c := by
  rw [single_eq p hc, state_pull _ _ ((good_full ..).product good_zero),
    state_product _ (good_full ..) good_zero, state_full, state_zero]
  rfl

end OAI.NumberTheory.Langlands.BlochKato.Tone
