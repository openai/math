module

public import OAI.NumberTheory.ABC.Cost.FocusDefs
import OAI.NumberTheory.Transcendence.Tensor.Layout.Restrictions
import Mathlib.Algebra.BigOperators.Fin

/-!
# Playing a test

Tensor-algebra part of activation (§12.2). We work with n + 1
positions, with n positive. The marked tensor has the distinguished
position as an index at site M. At A and T we have test tags,
obtained as endpoints of a wire, so only tensor entries with
equal test tags can be nonzero.

* We test a factor at the position given by these tags, so
  only the agreement of A and T is needed for carrying out
  this test (not that M knows the test position).
* To compare to the ideal, we then group the errors by test
  position and hit/miss (test of the distinguished factor or
  otherwise). For each group it is *free* to attach those tags
  in the output index type.
-/

namespace OAI.NumberTheory.ABC.Cost.Focus

open OAI.NumberTheory.Transcendence.Tensor

variable {S X B K : Type} {n : ℕ}

/-- Marked tensor indices, A- and T-test tags, and packet indices. -/
public abbrev Output (n : ℕ) (X B : Type) :=
  FocusIdx (n + 1) X × B × B

/-- Output layout; the final two indices belong at A and T. -/
public abbrev scene (L : Layout S X) (M A T : S) (n : ℕ) (B : Type) :=
  (focal L M A T (n + 1)).prod (Layout.wire A T B)

noncomputable section

variable [CommRing K]

/-! ## Separating a position -/

def word (U C : X → K) (k i : Fin (n + 1)) :=
  if i = k then C else U

def rest (U C : X → K) (k j : Fin (n + 1)) (x : Fin (n + 1) → X) : K :=
  ∏ i, word U C k (j.succAbove i) (x (j.succAbove i))

lemma markedTensor_split (U C : X → K) (k j : Fin (n + 1)) (x : Fin (n + 1) → X) :
    markedTensor (n + 1) U C (k, x) = word U C k j (x j) * rest U C k j x :=
  Fin.prod_univ_succAbove (fun i => word U C k i (x i)) j

lemma rest_hit (U C : X → K) (j : Fin (n + 1)) (x : Fin (n + 1) → X) :
    rest U C j j x = tpow U n (x ∘ j.succAbove) := by
  simp [rest, word, Fin.succAbove_ne]

/-- Relabel after deleting j. Arbitrary at j. -/
def relabel [NeZero n] (j : Fin (n + 1)) : Fin (n + 1) → Fin n :=
  j.insertNth 0 id

lemma rest_miss [NeZero n] (U C : X → K) (k j : Fin (n + 1))
    (x : Fin (n + 1) → X) (h : k ≠ j) :
    rest U C k j x = markedTensor n U C (relabel j k, x ∘ j.succAbove) := by
  cases k using j.succAboveCases
  · exact (h rfl).elim
  · simp [rest, word, markedTensor, relabel]

/-! ## Splitting off errors -/

section
variable (U C : X → K) (test : (X → K) → X × B × B → K)

/-- Actual output. k at M is the distinguished tag. a, t are test
tags at A, T. bb are the packet indices. -/
public def actual : Output n X B → K
  | (((k, x), a, t), bb) =>
    if a = t then test (word U C k a) (x a, bb) * rest U C k a x else 0

def term (j : Fin (n + 1)) (hit : Bool) (bad : X × B × B → K) :
    Output n X B → K
  | (((k, x), a, t), bb) =>
    if a = j ∧ t = j ∧ decide (k = j) = hit then
      bad (x j, bb) * rest U C k j x
    else 0

/-- The error grouped for one test position j and one hit/miss bit. -/
public def flaw (p : Fin (n + 1) × Bool) : Output n X B → K :=
  term U C p.1 p.2
    (if p.2 then test C - tmul C (wire B K) else test U)

public lemma sum_flaw :
    (∑ p : Fin (n + 1) × Bool, flaw U C test p) =
      actual U C test - tmul (focus (n + 1) U C) (wire B K) := by
  funext ⟨⟨⟨k, x⟩, a, t⟩, bb⟩
  rw [Finset.sum_apply, Fintype.sum_eq_single (a, decide (k = a))]
  · simp only [flaw, term, Pi.sub_apply, actual, tmul_apply, focus]
    rcases eq_or_ne k a with rfl | h
    · rw [markedTensor_split U C k k]
      by_cases h : t = k
      · simp [word, h]
        rw [sub_mul, mul_right_comm _ (wire B K bb)]
      · simp [h, Ne.symm h]
    · simp [h, Ne.symm h, word, eq_comm]
  · rintro ⟨j, hit⟩ ne
    simp only [flaw, term]
    refine ite_eq_right ?_
    rintro ⟨rfl, _, eq⟩
    exact ne (Prod.ext rfl eq.symm)
end

/-! ## Restrictions of tensors for error groups -/

section
variable (L : Layout S X) (M A T : S)

def mask (j : Fin (n + 1)) (hit : Bool) : Output n X B → K
  | (((k, _), a, t), _) =>
    (if a = j then 1 else 0) *
    (if t = j then 1 else 0) *
    (if decide (k = j) = hit then 1 else 0)

lemma mask_pure (j : Fin (n + 1)) (hit : Bool) :
    (scene L M A T n B).Pure (mask (K := K) j hit) := by
  let layout := scene L M A T n B
  have hA : layout.At A (fun y => if y.1.2.1 = j then 1 else (0 : K)) :=
    fun y z h => by dsimp only; rw [h.1.2.1 rfl]
  have hT : layout.At T (fun y => if y.1.2.2 = j then 1 else (0 : K)) :=
    fun y z h => by dsimp only; rw [h.1.2.2 rfl]
  have hM : layout.At M
      (fun y => if decide (y.1.1.1 = j) = hit then 1 else (0 : K)) :=
    fun y z h => by dsimp only; rw [h.1.1.1 rfl]
  exact (hA.pure.mul hT.pure).mul hM.pure

variable [Finite X] [Finite B]
variable (U C : X → K)

/-- If `rest` can be read locally from `r` in the relevant hit/miss
case, the term is a restriction of the factor error times `r`.
All relabelings are for a *fixed* test tag. -/
lemma res_term
    (j : Fin (n + 1)) (hit : Bool) (bad : X × B × B → K)
    {Z : Type} [Finite Z] {N : Layout S Z} {r : Z → K}
    (readout : Fin (n + 1) × (Fin (n + 1) → X) → Z)
    (hl : (wave L M (n + 1)).Local N readout)
    (hr : ∀ k x, decide (k = j) = hit → rest U C k j x = r (readout (k, x))) :
    ((L.prod (Layout.wire A T B)).prod N).Res (tmul bad r)
      (scene L M A T n B) (term U C j hit bad) := by
  let f : Output n X B → (X × B × B) × Z :=
    fun (((k, x), _, _), bb) => ((x j, bb), readout (k, x))
  have loc : (scene L M A T n B).Local ((L.prod (Layout.wire A T B)).prod N) f :=
    fun s _ _ h => ⟨⟨h.1.1.2 j, h.2⟩, hl s h.1.1⟩
  have eq : term U C j hit bad = fun y => tmul bad r (f y) * mask j hit y := by
    funext ⟨⟨⟨k, x⟩, a, t⟩, bb⟩
    by_cases h : decide (k = j) = hit
    · by_cases ht : t = j <;> simp [term, f, mask, h, hr k x h, ht]
    · simp [term, mask, h]
  rw [eq]
  exact Layout.res_pull_mul _ loc (mask_pure ..)

variable (test : (X → K) → X × B × B → K)

/-- A hit-group is a restriction of the hit error times n copies of U. -/
public lemma res_hit (j : Fin (n + 1)) :
    ((L.prod (Layout.wire A T B)).prod (L.pow n)).Res
      (tmul (test C - tmul C (wire B K)) (tpow U n))
      (scene L M A T n B) (flaw U C test (j, true)) := by
  apply res_term L M A T U C j true _ (fun z => z.2 ∘ j.succAbove)
  · exact fun s _ _ h i => h.2 _
  · intro k x e; have := of_decide_eq_true e
    subst k
    exact rest_hit ..

/-- A miss-group is a restriction of the miss error times one shorter
marked tensor. Thus all distinguished positions k ≠ j are handled together. -/
public lemma res_miss [NeZero n] (j : Fin (n + 1)) :
    ((L.prod (Layout.wire A T B)).prod (wave L M n)).Res
      (tmul (test U) (markedTensor n U C))
      (scene L M A T n B) (flaw U C test (j, false)) := by
  apply res_term L M A T U C j false _
    (fun z => (relabel j z.1, z.2 ∘ j.succAbove))
  · intro s y z h
    exact ⟨fun e => congrArg (relabel j) (h.1 e), fun _ => h.2 _⟩
  · exact fun k x e => rest_miss U C k j x (of_decide_eq_false e)

end

/-! ## Local execution of the actual test -/

section
variable {H V : Type}

/-- Replace the tested position's probe row to read the input entry. -/
def replace (x : Fin (n + 1) → X × H) (t : Fin (n + 1)) (h : H)
    (i : Fin (n + 1)) : X × H :=
  ((x i).1, if i = t then h else (x i).2)

lemma replace_local {D : Layout S X} {T : S}
    {x x' : Fin (n + 1) → X × H} {t t' : Fin (n + 1)} {h h' : H} {s : S}
    (hx : ((D.prod (Layout.atom T H)).pow (n + 1)).rel s x x')
    (ht : s = T → t = t') (hh : s = T → h = h') :
    ((D.prod (Layout.atom T H)).pow (n + 1)).rel s (replace x t h) (replace x' t' h') := by
  intro i
  refine ⟨(hx i).1, fun e => ?_⟩
  simp only [replace, ht e, hh e, (hx i).2 e]

lemma rest_replace (U C : X × H → K) (k j : Fin (n + 1))
    (x : Fin (n + 1) → X × H) (h : H) :
    rest U C k j (replace x j h) = rest U C k j x := by
  simp [rest, replace, Fin.succAbove_ne]

variable (f : X × H → B → V → K) (g : X × H → B → V → H → K)

/--
Hidden contraction indices: the two ends of the V-wire and the input row.
For pulling from the input, only the *T-side* test tag controls row replacement.
-/
def feed :
    Output n (X × H) B × ((V × V) × H) →
      FocusIdx (n + 1) (X × H) × V × V
  | ((((k, x), a, t), _), (vv, h)) => (((k, replace x t h), a, t), vv)

def factorA : Output n (X × H) B × ((V × V) × H) → K
  | ((((_, x), a, _), bb), (vv, _)) => f (x a) bb.1 vv.1

def factorT : Output n (X × H) B × ((V × V) × H) → K
  | ((((_, x), _, t), bb), (vv, h)) => g (x t) bb.2 vv.2 h

variable {L : Layout S (X × H)} {A M T : S}

def jointly (L : Layout S (X × H)) (M A T : S) (n : ℕ) (B V : Type) :=
  (scene L M A T n B).prod ((Layout.wire A T V).prod (Layout.atom T H))

lemma feed_local (D : Layout S X) :
    let L := D.prod (Layout.atom T H)
    (jointly L M A T n B V).Local (scene L M A T n V) feed := by
  intro L s z z' hz
  have hc := hz.1.1.1  -- marked tensor
  have hp := hz.1.1.2  -- position tags
  exact ⟨⟨⟨hc.1, replace_local hc.2 hp.2 hz.2.2⟩, hp⟩, hz.2.1⟩

omit [CommRing K] in
lemma factorA_at (hf : L.At A f) :
    (jointly L M A T n B V).At A (factorA f) := by
  rintro ⟨⟨⟨⟨k, x⟩, a, t⟩, bb⟩, vv, h⟩ ⟨⟨⟨⟨k', x'⟩, a', t'⟩, bb'⟩, vv', h'⟩ hz
  have ef : f (x a) = f (x' a') := by
    have ea : a = a' := hz.1.1.2.1 rfl
    rw [ea]
    exact hf _ _ (hz.1.1.1.2 _)
  simp only [factorA]
  exact congr (congr ef (hz.1.2.1 rfl)) (hz.2.1.1 rfl)

omit [CommRing K] in
lemma factorT_at (hg : L.At T g) :
    (jointly L M A T n B V).At T (factorT g) := by
  rintro ⟨⟨⟨⟨k, x⟩, a, t⟩, bb⟩, vv, h⟩ ⟨⟨⟨⟨k', x'⟩, a', t'⟩, bb'⟩, vv', h'⟩ hz
  have eg : g (x t) = g (x' t') := by
    have et : t = t' := hz.1.1.2.2 rfl
    rw [et]
    exact hg _ _ (hz.1.1.1.2 _)
  simp only [factorT]
  exact congr (congr (congr eg (hz.1.2.2 rfl)) (hz.2.1.2 rfl)) (hz.2.2 rfl)

variable [Fintype V] [Fintype H]

lemma actual_eq (U C : X × H → K) (y : Output n (X × H) B) :
    actual U C (act f g) y =
      ∑ z, tmul (tmul (markedTensor (n + 1) U C) (wire (Fin (n + 1)) K)) (wire V K) (feed (y, z)) *
        (factorA f (y, z) * factorT g (y, z)) := by
  rcases y with ⟨⟨⟨k, x⟩, a, t⟩, bb⟩
  simp only [actual, Fintype.sum_prod_type, tmul_apply, feed, wire, factorA, factorT]
  rcases eq_or_ne a t with rfl | ne
  · simp [act, Finset.sum_mul]
    refine Finset.sum_congr rfl fun v _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun h _ => ?_
    rw [Fintype.sum_eq_single v]
    · rw [ite_eq_left rfl, markedTensor_split U C k a, rest_replace]
      simp only [replace, ↓reduceIte]
      ac_rfl
    · exact fun _ ne => ite_eq_right (Ne.symm ne)
  · simp [ne]

/-- The actual test is a restriction of the marked tensor times two wires. -/
public lemma res_actual [Finite X]
    (shape : ∃ D : Layout S X, L = D.prod (Layout.atom T H))
    (hf : L.At A f) (hg : L.At T g)
    (U C : X × H → K) :
    (scene L M A T n V).Res
      (tmul (tmul (markedTensor (n + 1) U C) (wire (Fin (n + 1)) K)) (wire V K))
      (scene L M A T n B) (actual U C (act f g)) := by
  obtain ⟨D, rfl⟩ := shape
  rw [funext (actual_eq f g U C)]
  exact Layout.res_pull_contract _ (feed_local D)
    ((factorA_at f hf).pure.mul (factorT_at g hg).pure)

end
end
end OAI.NumberTheory.ABC.Cost.Focus
