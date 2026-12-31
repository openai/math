module

import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.TacticTangent
import Mathlib.Analysis.ODE.ExistUnique
import Mathlib.Analysis.Calculus.VectorField
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Future.Jets
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManWeyl
public import OAI.MathematicalPhysics.VacuumCollapse.Extensions.Matrix
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.FastInstances.FastInstances
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.LorConeFrame
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.LorSpaceIso
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.RealArith
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.TensorRing.Gen
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.EmitterCurvatureResult

/-!
# Faithfulness of curvature jet coordinates

Order-zero readings and completeness/naturality for the Future jets.
We use the electric-magnetic decomposition for any algebraic Einstein
tensor; so it works for Riemann itself (pure trace allowed), and for
differences and derivatives (vanishing trace).

To prove completeness we take the difference of jets against a reference
with equal readings. At the first nonvanishing order, we can freely permute
all derivative slots by Ricci commutation. Treat words with the fewest
spatial derivatives first. Then differential Bianchi makes the tide
components symmetric not just in those derivatives but across their two
tidal indices as well, for both electric and magnetic (error involves
fewer spatial derivatives). Also they are tracefree; thus known exactly by
the corresponding reading. This logical core is proved in `Shape.inject`.

We check these hypotheses and naturality working directly on the frame
bundle via horizontal and vertical derivatives and bracket identities.
This avoids a general formalism of high-rank tensor covariant derivatives.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Future.Jet

set_option autoImplicit false

noncomputable section

open scoped VacuumCollapse.Extensions.Matrix RealArith TensorRing.Gen
open Set Filter Coord
open scoped Topology ContDiff Matrix Matrix.Norms.Elementwise
open scoped FastInstances FastInstances.Elementwise FastInstances.Normed
sb_fix_matrix

local notation "η" => eta 4

/-- Algebraic curvature of Einstein type in a Lorentz orthonormal frame. -/
structure Algebraic (Λ : ℝ) (T : T4 4) : Prop where
  skew₁ i j k l : T i j k l = -T j i k l
  skew₂ i j k l : T i j k l = -T i j l k
  swap i j k l : T i j k l = T k l i j
  cyclic i j k l : T i j k l + T i k l j + T i l j k = 0
  trace j l : -T 0 j 0 l + ∑ i : Fin 3, T i.succ j i.succ l = Λ * η j l

/-- Electric/magnetic components. -/
def part (T : T4 4) (m : Bool) (a b : Fin 3) : ℝ :=
  T (pair m a).1 (pair m a).2 0 b.succ

def spatial (T : T4 4) (a b : Fin 3) : ℝ :=
  T (a + 1).succ (a + 2).succ (b + 1).succ (b + 2).succ

namespace Algebraic
variable {T : T4 4} {Λ : ℝ} (h : Algebraic Λ T)
include h

lemma part_trace (m : Bool) : ∑ a, part T m a a = if m then 0 else -Λ := by
  cases m
  · have e := h.trace 0 0
    rw [show η 0 0 = -1 by simp [eta], mul_neg_one] at e
    rw [ite_eq_right (by decide), ← e]
    change ∑ a : Fin 3, T 0 a.succ 0 a.succ = _
    tensor_ring [h.skew₁, h.skew₂]
  · rw [Fin.sum_univ_three, ite_eq_left rfl]
    change T 2 3 0 1 + T 3 1 0 2 + T 1 2 0 3 = 0
    rw [h.swap, h.swap 3, h.swap 1]
    exact h.cyclic ..

omit h in lemma rot (a : Fin 3) (f : Fin 3 → ℝ) :
    ∑ b, f b = f a + f (a + 1) + f (a + 2) := by
  rw [← Equiv.sum_comp (Equiv.addLeft a) f, Fin.sum_univ_three]
  simp

omit h in lemma tri (a b : Fin 3) : b = a ∨ b = a + 1 ∨ a = b + 1 := by
  revert a b; decide

lemma part_swap (m : Bool) (a b : Fin 3) : part T m a b = part T m b a := by
  cases m
  · exact h.swap ..
  have f (a : Fin 3) : part T true a (a + 1) = part T true (a + 1) a := by
    change T (a + 1).succ (a + 2).succ 0 (a + 1).succ = T (a + 1 + 1).succ (a + 1 + 2).succ 0 a.succ
    rw [add_assoc, add_assoc a 1 2, show (1 : Fin 3) + 2 = 0 from rfl, add_zero,
      show (1 : Fin 3) + 1 = 2 from rfl]
    have e := h.trace (a + 2).succ 0
    rw [rot a, show η (a + 2).succ 0 = 0 by simp [eta], mul_zero] at e
    symm
    rw [← sub_eq_zero, ← e]
    tensor_ring! [h.skew₁, h.skew₂]
  rcases tri a b with rfl|rfl|rfl
  · rfl
  · exact f _
  · exact (f _).symm

lemma diagonal (a : Fin 3) :
    part T false a a + spatial T a a = (∑ b, spatial T b b) - Λ := by
  have e := h.trace a.succ a.succ
  rw [rot a, show η a.succ a.succ = 1 by simp [eta], mul_one] at e
  rw [rot a, ← e]
  simp only [spatial, part, pair, Bool.false_eq_true, ↓reduceIte, add_assoc,
    show (1 : Fin 3) + 2 = 0 from rfl, show (2 : Fin 3) + 1 = 0 from rfl, add_zero,
    show (1 : Fin 3) + 1 = 2 from rfl, show (2 : Fin 3) + 2 = 1 from rfl]
  tensor_ring! [h.skew₁, h.skew₂]

lemma spatial_eq (a b : Fin 3) : spatial T a b = -part T false a b := by
  have f (a : Fin 3) : spatial T a (a + 1) = -part T false a (a + 1) := by
    have e := h.trace a.succ (a + 1).succ
    rw [rot a, show η a.succ (a + 1).succ = 0 by
      simp [eta], mul_zero] at e
    change T (a + 1).succ (a + 2).succ (a + 1 + 1).succ (a + 1 + 2).succ = -T 0 a.succ 0 (a + 1).succ
    rw [add_assoc, add_assoc a 1 2, show (1 : Fin 3) + 2 = 0 from rfl, add_zero,
      show (1 : Fin 3) + 1 = 2 from rfl]
    symm
    rw [← sub_eq_zero, ← e]
    tensor_ring! [h.skew₁, h.skew₂, h.swap]
  rcases tri a b with rfl|rfl|rfl
  · have e := Finset.sum_congr rfl (fun i (_ : i ∈ Finset.univ) => h.diagonal i)
    rw [Finset.sum_add_distrib, h.part_trace, ite_eq_right (by decide),
      Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_ofNat] at e
    rarith [e, h.diagonal b]
  · exact f _
  · rw [h.part_swap, ← f]
    exact h.swap ..

omit h in lemma pair_sum (f : Fin 4 → Fin 4 → ℝ)
    (swap : ∀ i j, f i j = f j i) (diag : ∀ i, f i i = 0) :
    ∑ i, ∑ j, f i j = 2 * ∑ a : Fin 3, (f 0 a.succ + f (a + 1).succ (a + 2).succ) := by
  simp only [Fin.sum_univ_four, Fin.sum_univ_three, diag]
  change _ = 2 * (f 0 1 + f 2 3 + (f 0 2 + f 3 1) + (f 0 3 + f 1 2))
  tensor_ring [swap]

def wt (u : ℝ) (i : Fin 4) : ℝ := if i = 0 then u else 1

lemma square (u : ℝ) (hu : u ^ 2 = 1) :
    ∑ i, ∑ j, ∑ k, ∑ l, wt u i * wt u j * wt u k * wt u l * T i j k l ^ 2 =
      8 * ∑ a, ∑ b, (part T false a b ^ 2 + u * part T true a b ^ 2) := by
  let f i j k l := wt u i * wt u j * wt u k * wt u l * T i j k l ^ 2
  have e i j := pair_sum (f i j) (by intro k l; unfold f; tensor_ring [h.skew₂])
    (by intro k; unfold f; tensor_ring [h.skew₂])
  change ∑ i, ∑ j, ∑ k, ∑ l, f i j k l = _
  rw [pair_sum]
  case swap => intro i j; unfold f; tensor_ring [h.skew₁]
  case diag => intro i; unfold f; tensor_ring [h.skew₁]
  simp only [e]
  have d (a b : Fin 3) : T (a + 1).succ (a + 2).succ (b + 1).succ (b + 2).succ = -T 0 a.succ 0 b.succ :=
    h.spatial_eq ..
  rw [sq] at hu
  simp only [f, wt, Fin.succ_ne_zero, d, part, pair, Bool.false_eq_true, ↓reduceIte,
    mul_one, one_mul, hu]
  tensor_ring! [h.swap]

lemma eq_zero (p : ∀ m a b, part T m a b = 0) : T = 0 := by
  have e := h.square 1 (by simp)
  simp [wt, p] at e
  funext i j k l

  simp (disch := intro i _; positivity) only [Finset.sum_eq_zero_iff_of_nonneg] at e
  simpa using e i (Finset.mem_univ _) j (Finset.mem_univ _) k (Finset.mem_univ _) l (Finset.mem_univ _)

open Curvature

lemma k_eq : k η T = 8 * ∑ a, ∑ b, (part T false a b ^ 2 - part T true a b ^ 2) := by
  have e : η = Matrix.diagonal (wt (-1)) := by
    simp [eta, wt]
  simp only [k, contract, raise, swapped, (inv_eta 4).trans e]
  simp only [Matrix.diagonal_apply, ite_mul, zero_mul, mul_ite, mul_zero]
  simp
  exact Eq.trans (by tensor_ring) ((h.square (-1) (by norm_num)).trans (by tensor_ring))

end Algebraic

section
variable [CurvatureAPI] {Λ : ℝ} {g : Fld} {x : V 4}

lemma algebraic_base (hg : IsMetricAt 2 g x) (he : g x = η)
    (hr : ricci g x = Λ • η) : Algebraic Λ (riemann g x) := by
  refine ⟨hg.riemann_skew_left, hg.riemann_skew_right, hg.riemann_swap, hg.bianchi, fun j l => ?_⟩
  change _ = (Λ • η) j l
  rw [← hr, Coord.ricci_eq hg.det_ne, he, inv_eta]
  simp [eta, Matrix.diagonal_apply]
  conv_rhs => rw [Fin.sum_univ_succ]
  simp

lemma algebraic (hg : IsMetricAt 2 g x) (hr : ricci g x = Λ • g x) {b : Mat 4 4}
    (he : pull (g x) b = η) : Algebraic Λ (pull4 (riemann g x) b) := by
  let L := (Matrix.toLin' b).toContinuousLinearMap
  let f y := x + L y
  have hz : f 0 = x := by simp [f]
  have cf : ContDiffAt ℝ 3 f 0 := contDiffAt_const.add L.contDiff.contDiffAt
  have jac : jacmat f 0 = b := Matrix.ext_of_mulVec_single fun i => by
    rw [jacmat_mulVec, (L.hasFDerivAt.const_add x).fderiv]
    rfl
  have det := jac.symm ▸ det_ne_of_pull_eta he
  have hg' : IsMetricAt 2 g (f 0) := hz.symm ▸ hg
  rw [← jac, ← hz, ← hg'.riemann_pullback cf det]
  refine algebraic_base (hg'.pullback cf det) ?_ ?_
  · rwa [pullback, hz, jac]
  · rw [hg'.ricci_pullback cf det, pullback, hz, hr, smul_pull, jac, he]

end

/-! ## Projected coordinates determine everything -/

lemma raw_slots (c : Word → T4 4) (q l : ℕ) (m : Bool) (a b : Fin 3) (v) :
    raw c q l m (slots a b v) = part (c (word q v)) m a b := rfl

public lemma slots_all {l : ℕ} (s : Slots l) : ∃ a b v, s = slots a b v := by
  refine ⟨s 0, s 1, fun i => s i.succ.succ, ?_⟩
  funext i
  cases i using Fin.cases with
  | zero => rfl
  | succ i => cases i using Fin.cases <;> rfl

public lemma length_word {l q : ℕ} (h : l ≤ q) (v : Fin l → Fin 3) : (word q v).length = q := by
  simp [word, Nat.add_sub_of_le h]

lemma perm_word (w : Word) : ∃ l ≤ w.length, ∃ v : Fin l → Fin 3,
    w.Perm (word w.length v) := by
  induction w with
  | nil => exact ⟨0, le_rfl, Fin.elim0, by simp [word]⟩
  | cons a w ih =>
    obtain ⟨l, h, v, p⟩ := ih
    rw [List.length_cons]
    cases a using Fin.cases with
    | zero =>
      refine ⟨l, by omega, v, (p.cons _).trans ?_⟩
      rw [word, word, show w.length + 1 - l = w.length - l + 1 by omega, List.replicate_succ]
      exact List.perm_middle.symm
    | succ a =>
      refine ⟨l + 1, by omega, Fin.cons a v, (p.cons _).trans ?_⟩
      simp [word, List.ofFn_succ]

def dropSlot {l : ℕ} (i : Fin (l + 1)) (v : Fin (l + 1) → Fin 3) (j : Fin l) :=
  v (Equiv.swap 0 i j.succ)

lemma drop_update {l : ℕ} (i : Fin (l + 1)) (v : Fin (l + 1) → Fin 3) (b) :
    dropSlot i (Function.update v i b) = dropSlot i v := by
  funext j
  have h : Equiv.swap 0 i j.succ ≠ i :=
    (Equiv.swap 0 i).injective.ne j.succ_ne_zero |>.trans_eq (Equiv.swap_apply_left ..)
  simp [dropSlot, h]

lemma drop_word {l q : ℕ} (i : Fin (l + 1)) (v : Fin (l + 1) → Fin 3) :
    (word q v).Perm (word (q - 1) (dropSlot i v) ++ [(v i).succ]) := by
  have p := (Equiv.swap 0 i).ofFn_comp_perm fun j => (v j).succ
  rw [List.ofFn_succ, Function.comp_apply, Equiv.swap_apply_left] at p
  rw [word, word, show q - 1 - l = q - (l + 1) by omega]
  exact (p.symm.append_right _).trans (List.perm_append_comm (l₁ := [_]))

lemma drop_time {l q : ℕ} (h : l + 1 ≤ q) (v : Fin l → Fin 3) :
    word (q - 1) v ++ [0] = word q v := by
  simp [word, ← List.replicate_succ', show q - 1 - l + 1 = q - l by omega]

public lemma mem_stf {l : ℕ} {t : Tensor l} (symm : ∀ a b v, t (slots b a v) = t (slots a b v))
    (trace : ∀ v, ∑ a, t (slots a a v) = 0)
    (exchange : ∀ a b v i, t (slots a (v i) (Function.update v i b)) = t (slots a b v)) :
    t ∈ stf l := by
  refine ⟨fun s i => ?_, trace⟩
  obtain ⟨a, b, v, rfl⟩ := slots_all s
  have h (j : Fin l) : j.succ.succ ≠ 1 := fun e => j.succ_ne_zero (Fin.succ_inj.mp e)
  have ext {v w : Slots l} (e : v 0 = w 0) (f : v 1 = w 1)
      (g : ∀ j : Fin l, v j.succ.succ = w j.succ.succ) : t v = t w :=
    congrArg _ (funext (Fin.cases e (Fin.cases f g)))
  refine Fin.cases ?_ (Fin.cases ?_ (fun i => ?_)) i
  · refine Eq.trans (ext ?_ ?_ (fun j => ?_)) (symm a b v)
    · rw [Function.comp_apply, Equiv.swap_apply_left]; rfl
    · rw [Function.comp_apply, Equiv.swap_apply_right]; rfl
    · rw [Function.comp_apply, Equiv.swap_apply_of_ne_of_ne (Fin.succ_ne_zero _) (h j)]; rfl
  · simp
  refine Eq.trans (ext ?_ ?_ (fun j => ?_)) (exchange a b v i)
  · rw [Function.comp_apply, Equiv.swap_apply_of_ne_of_ne (Ne.symm (Fin.succ_ne_zero _)) zero_ne_one]
    rfl
  · rw [Function.comp_apply, Equiv.swap_apply_right]; rfl
  rw [Function.comp_apply]
  by_cases e : j = i
  · subst j; rw [Equiv.swap_apply_left]; simp [slots]
  · rw [Equiv.swap_apply_of_ne_of_ne (by simpa) (h j)]; simp [slots, e]

/-- Differences when lower jets agree: Weyl type, derivative-symmetric, Bianchi.
Only the symmetry is needed just at order q. -/
structure Shape (c : Word → T4 4) (q : ℕ) : Prop where
  alg (w) : Algebraic 0 (c w)
  perm {w w' : Word} : w.length = q → w.Perm w' → c w = c w'
  bianchi w i j k l a :
    c (w++[a]) i j k l + c (w++[k]) i j l a + c (w++[l]) i j a k = 0

namespace Shape
variable {c : Word → T4 4} {q : ℕ} (hc : Shape c q)
include hc

lemma raw_stf {l : ℕ} (h : l ≤ q)
    (low : ∀ d < l, ∀ v : Fin d → Fin 3, c (word q v) = 0)
    (m : Bool) : raw c q l m ∈ stf l := by
  refine mem_stf (fun a b v => (hc.alg _).part_swap ..) (fun v => ?_) ?_
  · simp only [raw_slots, (hc.alg _).part_trace, neg_zero, ite_self]
  cases l with
  | zero => exact fun a b v i => Fin.elim0 i
  | succ l =>
    intro a b v i
    rw [raw_slots, raw_slots, hc.perm (length_word h v) (drop_word i v),
      hc.perm (length_word h _) (drop_word i (Function.update v i b)), drop_update, Function.update_self]
    -- Exchange derivative with last curvature slot. Error has one fewer spatial derivative.
    have e := hc.bianchi (word (q - 1) (dropSlot i v)) (pair m a).1 (pair m a).2 0 (v i).succ b.succ
    rw [drop_time h, low _ (by omega), (hc.alg (_ ++ [(v i).succ])).skew₂] at e
    simpa [part, ← sub_eq_add_neg, sub_eq_zero] using e

end Shape

public lemma project_eq {l : ℕ} {x : Tensor l} (hx : x ∈ stf l) :
    project l x = ⟨x, hx⟩ := (stf l).orthogonalProjectionOnto_mem_subspace_eq_self ⟨x, hx⟩

theorem Shape.inject {c d : Word → T4 4} {m q : ℕ} (s : Shape (c - d) q)
    (h : q ≤ m) (he : projected m c = projected m d) {w : Word} (hw : w.length = q) :
    c w = d w := by
  have aux (l : ℕ) (hl : l ≤ q) (v : Fin l → Fin 3) : (c - d) (word q v) = 0 := by
    induction l using Nat.strong_induction_on with
    | h l ih =>
      refine (s.alg _).eq_zero fun mag a b => ?_
      have r := s.raw_stf hl (fun d hd => ih d hd (hd.le.trans hl)) mag
      have z : project l (raw (c - d) q l mag) = 0 := by
        change project l (raw c q l mag - raw d q l mag) = _
        rw [map_sub, sub_eq_zero]
        exact congrArg (fun x => decode m x ⟨⟨q, Nat.lt_succ_of_le h⟩, ⟨l, Nat.lt_succ_of_le hl⟩, mag⟩) he
      rw [project_eq r] at z
      exact congrArg (fun t : stf l => t.val (slots a b v)) z
  obtain ⟨l, hl, v, p⟩ := perm_word w
  rw [hw] at hl p
  exact sub_eq_zero.mp ((s.perm hw p).trans (aux l hl v))

/-! ## Order zero -/

@[expose] public def block {m : ℕ} (i : Index m) : Readings m →L[ℝ] stf i.2.1.val :=
  (PiLp.proj 2 _ i).comp (decode m).toContinuousLinearEquiv.toContinuousLinearMap

def entry (m : Bool) (a b : Fin 3) : Readings 0 →L[ℝ] ℝ :=
  (PiLp.proj 2 _ (slots a b Fin.elim0)).comp
    ((stf 0).subtypeL.comp (block (m := 0) ⟨0, 0, m⟩))

def model (Λ : ℝ) : T4 4 := kulkarni η ((Λ / 6) • η)

lemma frame_weyl {g : Fld} {x : V 4} (hg : IsMetricAt 2 g x) {Λ : ℝ}
    (hr : ricci g x = Λ • g x) {b : Mat 4 4} (he : pull (g x) b = η) :
    pull4 (weyl g x) b = pull4 (riemann g x) b - model Λ := by
  rw [weyl, sub_pull4, pull4_kulkarni, (hg.schouten_eq_iff Λ).mpr hr, smul_pull, he, model]

lemma part_model (T : T4 4) (Λ : ℝ) (m : Bool) (a b) :
    part (T - model Λ) m a b =
    part T m a b + (if m then 0 else Λ / 3) * (if a = b then 1 else 0) := by
  cases m <;> simp [part, pair, model, kulkarni, eta, Matrix.diagonal_apply]
  split <;> rarith

lemma entry_eq (c : Word → T4 4) {T : T4 4} {Λ}
    (h : Algebraic Λ T) (e : c [] = T - model Λ) (m : Bool) (a b) :
    entry m a b (projected 0 c) =
    part T m a b + (if m then 0 else Λ / 3) * (if a = b then 1 else 0) := by
  have r (a b v) : raw c 0 0 m (slots a b v) =
      part T m a b + (if m then 0 else Λ / 3) * (if a = b then 1 else 0) := by
    rw [raw_slots, show word 0 v = [] from rfl, e, part_model]
  change (project 0 (raw c 0 0 m)).val (slots a b Fin.elim0) = _
  rw [project_eq]
  · exact r ..
  · refine mem_stf ?_ ?_ (fun a b v i => Fin.elim0 i)
    · intro a b v
      rw [r, r, h.part_swap]
      simp only [eq_comm]
    · intro v
      simp only [r, ↓reduceIte, mul_one, Finset.sum_add_distrib, h.part_trace]
      cases m <;> simp
      rarith

lemma frame_data [CurvatureAPI] {Λ : ℝ}
    {N : Mfd 4} {g : Lor N} {U} {x} {b}
    (hg : g.Einstein Λ ∞ U) (hx : x ∈ U) (hb : pull (g.mat x) b = η) :
    Algebraic Λ (pull4 (N.riemann g.mat x) b) ∧
    ∀ m i j, entry m i j (curvatureJet 0 g x b) =
      part (pull4 (N.riemann g.mat x) b) m i j +
        (if m then 0 else Λ / 3) * (if i = j then 1 else 0) := by
  have hx' := N.mem x
  have mg := (hg.two.isMetricAt hx).inChart_of_contDiffAt
    ((hg.reg₂.of_le (by decide)).isChart x) hx' (hg.two.smooth x hx x hx')
  have ric : ricci (N.inChart g.mat (N.chart x)) (N.chart x x) =
      Λ • N.inChart g.mat (N.chart x) (N.chart x x) := by
    rw [N.inChart_center]; exact hg.ricci x hx
  rw [← N.inChart_center g.mat x] at hb
  have ha := algebraic mg ric hb
  exact ⟨ha, entry_eq (components g x b) ha (frame_weyl mg ric hb)⟩

/-- A sample pure-electric reading. -/
lemma sample (v : V 3) (hv : v ⬝ᵥ v = 1) :
    ∃ x, ∀ m i j, entry m i j x =
      if m then 0 else v i * v j - (if i = j then 1 else 0) / 3 := by
  let t : Tensor 0 := WithLp.toLp 2 fun s =>
    v (s 0) * v (s 1) - (if s 0 = s 1 then 1 else 0) / 3
  have ht : t ∈ stf 0 := by
    refine mem_stf ?_ ?_ (fun _ _ _ i => Fin.elim0 i)
    · intro a b _
      change v b * v a - (if b = a then 1 else 0) / 3 = v a * v b - (if a = b then 1 else 0) / 3
      simp only [mul_comm, eq_comm]
    · intro _
      change ∑ i, (v i * v i - (if i = i then 1 else 0) / 3) = 0
      rw [Finset.sum_sub_distrib, ← dotProduct, hv]
      norm_num
  let s (i : Index 0) : stf i.2.1.val :=
    (show 0 = i.2.1.val by omega) ▸ (if i.2.2 then 0 else ⟨t, ht⟩ : stf 0)
  refine ⟨(decode 0).symm (WithLp.toLp 2 s), ?_⟩
  rintro (_|_) i j <;> rfl

public theorem tide [CurvatureAPI] (Λ : ℝ) (v : V 4) (hz : v 0 = 0) (hu : bil η v v = 1) :
    ∃ (L : Readings 0 →L[ℝ] ℝ) (d : ℝ), L ≠ 0 ∧
      ∀ {N : Mfd 4} {g : Lor N} {U : Set N} {x : N} {b : Mat 4 4},
        g.Einstein Λ ∞ U → x ∈ U → pull (g.mat x) b = η →
        N.riemannApply g.mat x (b.col 0) (b *ᵥ v) (b.col 0) (b *ᵥ v) =
          L (curvatureJet 0 g x b) + d := by
  let L := ∑ i, ∑ j, (sp v i * sp v j) • entry false i j
  have hv : sp v ⬝ᵥ sp v = 1 := by simpa only [bil_eta, hz, zero_mul, neg_zero, zero_add] using hu
  obtain ⟨y, hy⟩ := sample _ hv
  unfold dotProduct at hv
  refine ⟨L, -Λ / 3, ?_, ?_⟩
  · intro h
    have e : L y = 2 / 3 := by
      simp only [L, sum_apply, smul_apply, hy,
        Bool.false_eq_true, ↓reduceIte]
      tensor_ring! [hv]
    rw [h, zero_apply] at e
    norm_num at e
  intro N g U x b hg hx hb
  have hm := (frame_data hg hx hb).2
  rw [Mfd.riemannApply, show b.col 0 = b *ᵥ Pi.single 0 1 by simp, ← eval4_pull4]
  simp only [L, sum_apply, smul_apply, hm,
    Bool.false_eq_true, ↓reduceIte]
  generalize pull4 _ _ = T
  conv_lhs => simp [eval4, Fin.sum_univ_succ (n := 3), hz]
  change ∑ i, ∑ j, part T false i j * sp v i * sp v j = _
  tensor_ring! [hv]

public theorem kretsch [CurvatureAPI] :
    ∃ f : Readings 0 → ℝ, Continuous f ∧ Dense {x | f x ≠ 0} ∧
      ∀ {N : Mfd 4} {g : Lor N} {Λ : ℝ} {U : Set N} {x : N} {b : Mat 4 4},
        g.Einstein Λ ∞ U → x ∈ U → pull (g.mat x) b = η →
        g.kretsch x - 8 * Λ ^ 2 / 3 = f (curvatureJet 0 g x b) := by
  let f x := 8 * ∑ i, ∑ j, (entry false i j x ^ 2 - entry true i j x ^ 2)
  refine ⟨f, by unfold f; fun_prop, ?_, ?_⟩
  · let v : V 3 := Pi.single 0 1
    have hv : v ⬝ᵥ v = 1 := by simp [v]
    obtain ⟨y, hy⟩ := sample v hv
    have fy : f y = 16 / 3 := by
      simp only [f, hy, Bool.false_eq_true, ↓reduceIte]
      unfold dotProduct at hv
      tensor_ring! [hv]
    intro x
    by_contra h
    have e : ∀ᶠ z in 𝓝 x, f z = 0 := by simpa only [mem_closure_iff_frequently,
      not_frequently, mem_ofPred, not_not] using h
    have q := (tendsto_id (x := 𝓝 (0 : ℝ))).smul_const y
    have hp : Tendsto (fun t : ℝ => x + t • y) (𝓝 0) (𝓝 x) := by
      simpa using (tendsto_const_nhds (x := x)).add q
    have hm : Tendsto (fun t : ℝ => x - t • y) (𝓝 0) (𝓝 x) := by
      simpa using (tendsto_const_nhds (x := x)).sub q
    obtain ⟨t, ⟨a, b⟩, c⟩ := (((hp.eventually e).and (hm.eventually e)).filter_mono
      nhdsWithin_le_nhds |>.and (self_mem_nhdsWithin (s := Ioi 0))).exists
    have r : f (x + t • y) + f (x - t • y) = 2 * f x + 2 * t ^ 2 * f y := by
      simp only [f, map_add, map_sub, map_smul]
      tensor_ring
    rw [fy, a, b, e.self_of_nhds] at r
    rarith [r, sq_pos_of_pos (show 0 < t from c)]
  intro N g Λ U x b hg hx hb
  obtain ⟨ha, hr⟩ := frame_data hg hx hb
  rw [Lor.kretsch, ← Curvature.k_pull b _ (det_ne_of_pull_eta hb), hb, ha.k_eq]
  simp only [f, hr, Bool.false_eq_true, ↓reduceIte]
  have tr := ha.part_trace false
  rw [ite_eq_right (by decide)] at tr
  tensor_ring! [tr]

/-! ## Frame calculus -/
namespace Frame
open SmoothBranching.Extensions
open scoped SmoothAt TangentTactic
variable {g : Fld} {p : Phase}

/-- Elementary vertical motion, bth column += ath. -/
def vertical (a b : Fin 4) (p : Phase) : Phase :=
  (0, Matrix.of fun i j => (if b = j then 1 else 0 : ℝ) * p.2 i a)

public lemma hor_smooth (hg : IsMetricAt ∞ g p.1) (i) :
    ContDiffAt ℝ ∞ (hor g i) p := by
  have hc : ContDiffAt ℝ ∞ (christ g) p.1 := hg.christ_contDiffAt (by decide)
  unfold hor christApply Matrix.col
  smooth_at

lemma vertical_smooth (a b) : ContDiffAt ℝ ∞ (vertical a b) p := by
  unfold vertical
  smooth_at

open VectorField

lemma bracket_vertical (hg : IsMetricAt ∞ g p.1) (a b i) :
    lieBracket ℝ (vertical a b) (hor g i) p =
      (if b = i then 1 else 0 : ℝ) • hor g a p := by
  have hc : DifferentiableAt ℝ (christ g) p.1 :=
    (hg.christ_contDiffAt (s := 1) (by decide)).differentiableAt_one
  unfold lieBracket vertical hor christApply Matrix.col
  tangent_deriv (disch := exact hc)
  ext <;> simp only [Prod.fst_sub, Prod.snd_sub, Prod.smul_fst, Prod.smul_snd, map_zero, Pi.zero_apply,
    Matrix.transpose_apply, Matrix.of_apply, Pi.sub_apply, Matrix.sub_apply, Pi.smul_apply,
    Matrix.smul_apply] <;> tensor_ring

lemma bracket_hor_base [CurvatureAPI] (hg : IsMetricAt ∞ g p.1) (i j) :
    lieBracket ℝ (hor g i) (hor g j) p =
      (0, Matrix.of fun a b => -riemannOp g p.1 (p.2.col b) (p.2.col i) (p.2.col j) a) := by
  have hc : DifferentiableAt ℝ (christ g) p.1 :=
    (hg.christ_contDiffAt (s := 1) (by decide)).differentiableAt_one
  have hs := (hg.of_le (show 1 ≤ (∞ : ℕ∞ω) by decide)).christ_symm
  unfold lieBracket hor christApply riemannOp riemannUp Matrix.col
  tangent_deriv (disch := exact hc)
  ext <;> simp only [Prod.fst_sub, Prod.snd_sub, Matrix.transpose_apply, fderiv_apply_eq_sum_pd,
    Finset.sum_apply, Pi.smul_apply, Matrix.of_apply, Matrix.sub_apply, Pi.sub_apply, Pi.zero_apply] <;>
    tensor_ring! [hs]

lemma bracket_hor [CurvatureAPI] (hg : IsMetricAt ∞ g p.1) (hp : pull (g p.1) p.2 = η) (i j) :
    lieBracket ℝ (hor g i) (hor g j) p =
      ∑ a, ∑ b, ∑ c, -η a c • pull4 (riemann g p.1) p.2 c b i j • vertical a b p := by
  have hm : p.2 * (η * (p.2ᵀ * g p.1)) = 1 := by
    rw [mul_eq_one_comm, mul_assoc, ← pull, hp, eta_mul_eta]
  have h k l := congrArg (fun A : Mat 4 4 => A k l) hm
  simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply] at h
  rw [bracket_hor_base hg]
  ext
  · simp [vertical, Prod.fst_sum]
  simp only [Prod.snd_sum, Prod.smul_snd, Matrix.sum_apply, Matrix.smul_apply, vertical,
    Matrix.of_apply, pull4, ← riemannApply.eq_def, ← bil_riemannOp, bil, dotProduct, Matrix.mulVec, Matrix.col_apply]
  rename_i u v
  calc
    _ = ∑ k, -(if u = k then 1 else 0 : ℝ) * riemannOp g p.1 (p.2.col v) (p.2.col i) (p.2.col j) k :=
      by tensor_ring
    _ = _ := by simp_rw [← h u]; tensor_ring!

variable {T : V 4 → T4 4}

def comp (T : V 4 → T4 4) (i j k l : Fin 4) (p : Phase) :=
  pull4 (T p.1) p.2 i j k l

lemma smooth_comp (h : ContDiffAt ℝ ∞ T p.1) (i j k l) :
    ContDiffAt ℝ ∞ (comp T i j k l) p := by
  unfold comp pull4 eval4 Matrix.col
  smooth_at

lemma D_comp (h : DifferentiableAt ℝ T p.1) (m i j k l) :
    D g m (comp T i j k l) p = ∑ a, p.2 a m * pull4 (nabla4 g T p.1 a) p.2 i j k l := by
  unfold D comp pull4 eval4 Matrix.col
  tangent_deriv (disch := exact h)
  simp only [hor, christApply, Matrix.col_apply, fderiv_apply_eq_sum_pd, Finset.sum_apply,
    Pi.smul_apply, Matrix.transpose_apply, Matrix.of_apply, nabla4]
  tensor_ring!

lemma vertical_comp (h : DifferentiableAt ℝ T p.1) (a b i j k l) :
    fderiv ℝ (comp T i j k l) p (vertical a b p) =
    (if b = i then 1 else 0 : ℝ) * comp T a j k l p +
    (if b = j then 1 else 0 : ℝ) * comp T i a k l p +
    (if b = k then 1 else 0 : ℝ) * comp T i j a l p +
    (if b = l then 1 else 0 : ℝ) * comp T i j k a p := by
  unfold comp pull4 eval4 Matrix.col
  tangent_deriv (disch := exact h)
  simp only [vertical, map_zero, Pi.zero_apply, Matrix.transpose_apply, Matrix.of_apply]
  tensor_ring!

lemma bianchi [BianchiAPI] (hg : IsMetricAt ∞ g p.1) (i j k l a) :
    D g a (comp (riemann g) i j k l) p + D g k (comp (riemann g) i j l a) p +
    D g l (comp (riemann g) i j a k) p = 0 := by
  have hs := (hg.of_le (show 3 ≤ (∞ : ℕ∞ω) by decide)).differential_bianchi
  simp only [D_comp (hg.riemann_contDiffAt (by decide)).differentiableAt_one, pull4, eval4,
    Matrix.col_apply]
  let N := nabla4 g (riemann g) p.1
  calc
    _ = ∑ r, ∑ s, ∑ t, ∑ u, ∑ v,
        p.2 r i * p.2 s j * p.2 t k * p.2 u l * p.2 v a *
        (N v r s t u + N t r s u v + N u r s v t) := by unfold N; tensor_ring
    _ = 0 := by simp [N, hs]

def gram (g : Fld) (p : Phase) := pull (g p.1) p.2

lemma gram_hor [CurvatureAPI] (hg : IsMetricAt ∞ g p.1) (i) :
    HasTan p (hor g i p) (gram g) 0 := by
  have hs := (hg.of_le (show 1 ≤ (∞ : ℕ∞ω) by decide)).nabla_metric
  have h a b c := congrFun (congrFun (congrFun hs a) b) c
  simp only [nabla, Pi.zero_apply, sub_eq_zero] at h
  unfold gram pull
  tangent_deriv
  · ext
    simp only [hor, christApply, Matrix.col_apply, fderiv_apply_eq_sum_pd, Matrix.add_apply,
      Matrix.mul_apply, Matrix.transpose_apply, Matrix.of_apply, Matrix.sum_apply, Matrix.smul_apply, h,
      Matrix.zero_apply]
    tensor_ring!
  · exact hg.contDiffAt.differentiableAt (by decide)

lemma D_eq [CurvatureAPI] (hg : ∀ᶠ z : Phase in 𝓝 p, IsMetricAt ∞ g z.1)
    (hp : gram g p = η) (i)
    {f f' : Phase → ℝ} (hf : DifferentiableAt ℝ f p) (hf' : DifferentiableAt ℝ f' p)
    (he : ∀ᶠ z in 𝓝 p, gram g z = η → f z = f' z) :
    D g i f p = D g i f' p := by
  obtain ⟨u, hu⟩ := ((hor_smooth hg.self_of_nhds i).of_le (by decide)).exists_eventually_eq_hasDerivAt 0
  have e := (tendsto_const_nhds.prodMk tendsto_id).eventually hu
  obtain ⟨h0, hd⟩ := e.self_of_nhds
  change u p 0 = p at h0
  have ht : Tendsto (u p) (𝓝 0) (𝓝 p) := by simpa [ContinuousAt, h0] using hd.continuousAt
  have h : ∀ᶠ t in 𝓝 0, HasDerivAt (gram g ∘ u p) 0 t := by
    filter_upwards [e, ht.eventually hg] with t ht hm
    rw [← (gram_hor hm i).eq]
    exact (gram_hor hm i).diff.hasFDerivAt.comp_hasDerivAt t ht.2
  obtain ⟨r, hr, h⟩ := Metric.eventually_nhds_iff.mp h
  have hu : ∀ᶠ t in 𝓝 0, gram g (u p t) = η := by
    filter_upwards [Metric.ball_mem_nhds (0 : ℝ) hr] with t ht
    have H := Metric.isOpen_ball.is_const_of_deriv_eq_zero (convex_ball ..).isPreconnected
      (fun s hs => (h hs).differentiableAt.differentiableWithinAt)
      (fun s hs => (h hs).deriv) ht (Metric.mem_ball_self hr)
    simpa [h0, hp] using H
  have eqn : f ∘ u p =ᶠ[𝓝 0] f' ∘ u p :=
    hu.mp (ht.eventually he)
  have r (k : Phase → ℝ) (hk : DifferentiableAt ℝ k p) :
      deriv (k ∘ u p) 0 = D g i k p := by
    have d : DifferentiableAt ℝ k (u p 0) := by rwa [h0]
    simpa [h0, D] using (d.hasFDerivAt.comp_hasDerivAt 0 hd).deriv
  rw [← r f hf, ← r f' hf', eqn.deriv_eq]

/-! ## Algebra of component functions

Use a single function algebra, depending on both the metric and the point
in phase space. Derivatives are global linear operators; equality is often
asserted just on Einstein orthonormal frames.
-/

def Good (g : Fld) (p : Phase) := ∀ᶠ z : Phase in 𝓝 p, IsMetricAt ∞ g z.1

lemma Good.metric (hp : Good g p) : IsMetricAt ∞ g p.1 := by unfold Good at hp; exact hp.self_of_nhds

lemma Good.eventually (hp : Good g p) : ∀ᶠ z in 𝓝 p, Good g z := eventually_eventually_nhds.mpr hp

def smooth : Subalgebra ℝ (Fld → Phase → ℝ) where
  carrier := {f | ∀ g p, Good g p → ContDiffAt ℝ ∞ (f g) p}
  add_mem' hf hk g p hp := (hf g p hp).add (hk g p hp)
  mul_mem' hf hk g p hp := (hf g p hp).mul (hk g p hp)
  algebraMap_mem' _ _ _ _ := contDiffAt_const

def A := ↥smooth

local instance : CommRing A := inferInstanceAs (CommRing smooth)
local instance : Algebra ℝ A := inferInstanceAs (Algebra ℝ smooth)

def A.val (f : A) : Fld → Phase → ℝ := f.1

lemma A.property (f : A) (g p) (hp : Good g p) : ContDiffAt ℝ ∞ (f.val g) p := f.2 g p hp

def R (i j k l : Fin 4) : A :=
  ⟨fun g => comp (riemann g) i j k l,
   fun g p hp => smooth_comp (hp.metric.riemann_contDiffAt (by decide)) i j k l⟩

def W (i j k l : Fin 4) : A :=
  ⟨fun g => comp (weyl g) i j k l,
   fun g p hp => smooth_comp (hp.metric.weyl_contDiffAt (by decide)) i j k l⟩

lemma diff (f : A) (hp : Good g p) : DifferentiableAt ℝ (f.val g) p :=
  (f.property g p hp).differentiableAt (by decide)

structure Flow where
  v : Fld → Phase → Phase
  smooth g p : Good g p → ContDiffAt ℝ ∞ (v g) p

open Classical in
def act (v : Flow) (g : Fld) (p : Phase) (f : Phase → ℝ) :=
  if Good g p then fderiv ℝ f p (v.v g p) else 0

open Classical in
def op (v : Flow) : A →ₗ[ℝ] A where
  toFun f := ⟨fun g p => act v g p (f.val g),
    fun g p hp => (((f.property g p hp).fderiv_right (by decide)).clm_apply
      (v.smooth g p hp)).congr_of_eventuallyEq (hp.eventually.mono fun _ hz => ite_eq_left hz)⟩
  map_add' f k := by
    apply Subtype.ext
    funext g p
    change act v g p (f.val g + k.val g) = act v g p (f.val g) + act v g p (k.val g)
    unfold act
    split
    · rename_i hp
      rw [fderiv_add (diff f hp) (diff k hp)]
      rfl
    · simp
  map_smul' c f := by
    apply Subtype.ext
    funext g p
    change act v g p (c • f.val g) = c • act v g p (f.val g)
    unfold act
    split
    · rename_i hp
      rw [fderiv_const_smul (diff f hp)]
      rfl
    · simp

lemma op_apply (v : Flow) (f : A) (hp : Good g p) :
    (op v f).val g p = fderiv ℝ (f.val g) p (v.v g p) := ite_eq_left hp

open Classical in
lemma op_mul (v : Flow) (f k : A) : op v (f * k) = op v f * k + f * op v k := by
  apply Subtype.ext
  funext g p
  change act v g p (f.val g * k.val g) = act v g p (f.val g) * k.val g p + f.val g p * act v g p (k.val g)
  unfold act
  split
  · rename_i hp
    rw [fderiv_mul (diff f hp) (diff k hp)]
    simp
    rarith
  · simp

lemma bracket (v w : Flow) (f : A) (hp : Good g p) :
    (op v (op w f)).val g p - (op w (op v f)).val g p =
    fderiv ℝ (f.val g) p (lieBracket ℝ (v.v g) (w.v g) p) := by
  have d (v : Flow) := (v.smooth g p hp).differentiableAt (by decide)
  have h (v : Flow) : (op v f).val g =ᶠ[𝓝 p] fun x => fderiv ℝ (f.val g) x (v.v g x) :=
    hp.eventually.mono fun _ hx => op_apply v f hx
  rw [op_apply _ _ hp, op_apply _ _ hp, (h v).fderiv_eq, (h w).fderiv_eq,
    fderiv_apply_lieBracket (f.property g p hp) (by simp) (d _) (d _)]

def hflow (i : Fin 4) : Flow := ⟨fun g => hor g i, fun _ _ hp => hor_smooth hp.metric i⟩
def vflow (a b : Fin 4) : Flow := ⟨fun _ => vertical a b, fun _ _ _ => vertical_smooth a b⟩

def H (i) := op (hflow i)
def Y (a b) := op (vflow a b)

def L : Word → A →ₗ[ℝ] A
  | [] => LinearMap.id
  | i :: w => H i ∘ₗ L w

lemma L_append (w v : Word) (f) : L (w++v) f = L w (L v f) := by
  induction w with
  | nil => rfl
  | cons i w ih => simp [L, ih]

lemma L_apply (w : Word) (f) (hp : Good g p) :
    (L w f).val g p = DList g w (f.val g) p := by
  induction w generalizing p with
  | nil => rfl
  | cons i w ih =>
    have e : (L w f).val g =ᶠ[𝓝 p] DList g w (f.val g) :=
      hp.eventually.mono fun _ hz => ih hz
    change (op (hflow i) _).val g p = _
    rw [op_apply _ _ hp, e.fderiv_eq]
    rfl

/-- Orthonormal frame in an Einstein neighborhood. -/
structure Pt (Λ : ℝ) where
  g : Fld
  p : Phase
  good : Good g p
  ein : ∀ᶠ z : Phase in 𝓝 p, ricci g z.1 = Λ • g z.1
  ortho : gram g p = η

variable {Λ : ℝ} (x y : Pt Λ)

def eval : A →ₐ[ℝ] ℝ where
  toFun f := f.val x.g x.p
  map_one' := rfl
  map_zero' := rfl
  map_mul' _ _ := rfl
  map_add' _ _ := rfl
  commutes' _ := rfl

def gap (w : Word) : A →ₗ[ℝ] ℝ :=
  ((eval x).toLinearMap - (eval y).toLinearMap) ∘ₗ L w

lemma eval_H (i f) : eval x (H i f) = D x.g i (f.val x.g) x.p := op_apply _ _ x.good

lemma eval_congr [CurvatureAPI] {f k : A} (h : ∀ z : Pt Λ, eval z f = eval z k) (w) :
    eval x (L w f) = eval x (L w k) := by
  induction w generalizing x with
  | nil => exact h x
  | cons i w ih =>
    simp only [L, LinearMap.comp_apply, eval_H]
    refine D_eq x.good x.ortho i (diff _ x.good) (diff _ x.good) ?_
    filter_upwards [x.good.eventually, eventually_eventually_nhds.mpr x.ein] with z hz he ho
    exact ih ⟨_, _, hz, he, ho⟩

lemma gap_congr [CurvatureAPI] (w) {f k : A} (h : ∀ z : Pt Λ, eval z f = eval z k) :
    gap x y w f = gap x y w k :=
  congrArg₂ (· - ·) (eval_congr x h w) (eval_congr y h w)

lemma gap_one (w) : gap x y w 1 = 0 := by
  cases w using List.reverseRecOn with
  | nil => exact sub_self (1 : ℝ)
  | append_singleton w i =>
    have e : H i 1 = 0 := by simpa [H] using op_mul (hflow i) 1 1
    unfold gap
    rw [LinearMap.comp_apply, L_append]
    rw [show L [i] 1 = 0 from e, map_zero, map_zero]

/-- Agreement up to (excluding) order q. -/
def through (q : ℕ) : Submodule ℝ A where
  carrier := {f | ∀ w : Word, w.length < q → gap x y w f = 0}
  zero_mem' _ _ := map_zero _
  add_mem' hf hk w hw := by rw [map_add, hf w hw, hk w hw, add_zero]
  smul_mem' c _ hf w hw := by rw [map_smul, hf w hw, smul_zero]

lemma gap_append (w v : Word) (f) : gap x y (w++v) f = gap x y w (L v f) := by
  simp only [gap, LinearMap.comp_apply, L_append]

section
variable {x y} {q m : ℕ} {f k : A}

lemma restrict (hm : m ≤ q) (hf : f ∈ through x y q) : f ∈ through x y m :=
  fun w hw => hf w (hw.trans_le hm)

lemma L_mem (v : Word) (hm : m + v.length ≤ q) (hf : f ∈ through x y q) :
    L v f ∈ through x y m := by
  intro w hw
  rw [← gap_append]
  apply hf
  rw [List.length_append]
  omega

lemma H_mem (i) (hf : f ∈ through x y (q + 1)) : H i f ∈ through x y q :=
  L_mem [i] le_rfl hf

lemma congr_mem [CurvatureAPI] (h : ∀ z : Pt Λ, eval z f = eval z k) (hk : k ∈ through x y q) :
    f ∈ through x y q :=
  fun w hw => (gap_congr x y w h).trans (hk w hw)

lemma mul_mem (hf : f ∈ through x y q) (hk : k ∈ through x y q) :
    f * k ∈ through x y q := by
  induction q generalizing f k with
  | zero => exact fun w hw => by omega
  | succ q ih =>
    intro w hw
    cases w using List.reverseRecOn with
    | nil =>
      exact sub_eq_zero.mpr (congrArg₂ (· * ·) (sub_eq_zero.mp (hf [] hw)) (sub_eq_zero.mp (hk [] hw)))
    | append_singleton w i =>
      rw [gap_append]
      change gap x y w (op (hflow i) (f * k)) = _
      rw [op_mul, map_add]
      simp at hw
      change gap x y w (H i f * k) + gap x y w (f * H i k) = _
      rw [ih (H_mem i hf) (restrict (by omega) hk) _ hw,
        ih (restrict (by omega) hf) (H_mem i hk) _ hw, add_zero]

end

lemma eval_Y (a b f) :
    eval x (Y a b f) = fderiv ℝ (f.val x.g) x.p (vertical a b x.p) := op_apply _ _ x.good

lemma eval_YH (a b i f) :
    eval x (Y a b (H i f)) = eval x (H i (Y a b f) + (if b = i then 1 else 0 : ℝ) • H a f) := by
  rw [map_add, map_smul, ← sub_eq_iff_eq_add', eval_H x a]
  have e := bracket (vflow a b) (hflow i) f x.good
  simp only [vflow, hflow, bracket_vertical x.good.metric, map_smul] at e
  exact e

lemma eval_HH [CurvatureAPI] (i j f) :
    eval x (H i (H j f) - H j (H i f)) =
      eval x (∑ a, ∑ b, ∑ c, -η a c • (R c b i j * Y a b f)) := by
  have e := bracket (hflow i) (hflow j) f x.good
  simp only [hflow, bracket_hor x.good.metric x.ortho, map_sum, map_smul] at e
  simp only [map_sub, map_sum, map_smul, map_mul, eval_Y]
  exact e

section
variable [CurvatureAPI] {q : ℕ} (low : ∀ i j k l, R i j k l ∈ through x y q)
include low

lemma Y_R (a b i j k l) : Y a b (R i j k l) ∈ through x y q := by
  let d (i : Fin 4) : ℝ := if b = i then 1 else 0
  refine congr_mem (k := d i • R a j k l + d j • R i a k l + d k • R i j a l + d l • R i j k a) ?_ ?_
  · intro z
    simp only [eval_Y, map_add, map_smul]
    exact vertical_comp (z.good.metric.riemann_contDiffAt (by decide)).differentiableAt_one a b i j k l
  · repeat' first | apply Submodule.add_mem | apply Submodule.smul_mem | apply low

lemma Y_mem (a b i j k l) (w : Word) {m : ℕ} (hw : m + w.length ≤ q) :
    Y a b (L w (R i j k l)) ∈ through x y m := by
  induction w generalizing m with
  | nil => exact restrict hw (Y_R x y low a b i j k l)
  | cons t w ih =>
    rw [List.length_cons] at hw
    have h : m + 1 + w.length ≤ q := by omega
    exact congr_mem (fun z => eval_YH z a b t _) ((through x y m).add_mem (H_mem t (ih h))
      ((through x y m).smul_mem _ (H_mem a (L_mem w h (low i j k l)))))

lemma swap (u v : Word) (a b i j k l) (hw : u.length + (v.length + 2) = q) :
    gap x y (u ++ a :: b :: v) (R i j k l) = gap x y (u ++ b :: a :: v) (R i j k l) := by
  rw [gap_append, gap_append, ← sub_eq_zero, ← map_sub]
  suffices L (a :: b :: v) (R i j k l) - L (b :: a :: v) (R i j k l) ∈
      through x y (u.length + 1) from this u (by omega)
  refine congr_mem (fun z => eval_HH z a b (L v (R i j k l))) ?_
  refine Submodule.sum_mem _ fun _ _ => Submodule.sum_mem _ fun _ _ => Submodule.sum_mem _ fun _ _ =>
    Submodule.smul_mem _ _ (mul_mem (restrict (by omega) (low _ _ _ _)) ?_)
  apply Y_mem x y low
  omega

lemma perm (i j k l) (u) {w w' : Word} (p : w.Perm w') (hw : u.length + w.length = q) :
    gap x y (u ++ w) (R i j k l) = gap x y (u ++ w') (R i j k l) := by
  induction p generalizing u with
  | nil => rfl
  | cons a _ ih =>
    rw [List.length_cons] at hw
    simpa using ih (u ++ [a]) (by rw [List.length_append, List.length_singleton]; omega)
  | swap => exact swap x y low _ _ _ _ _ _ _ _ hw
  | trans h _ ih ih' => exact (ih u hw).trans (ih' u (by rwa [← h.length_eq]))

end

def rawW (w) := weylD x.g w x.p

lemma alg [CurvatureAPI] :
    Algebraic Λ (fun i j k l => eval x (R i j k l)) :=
  algebraic (x.good.metric.of_le (by decide)) x.ein.self_of_nhds x.ortho

variable [CurvatureAPI]

lemma gap_const (w) (f) (c : ℝ) (hf : ∀ z : Pt Λ, eval z f = c) : gap x y w f = 0 := by
  rw [gap_congr x y w (k := c • 1) (fun z => by rw [hf, map_smul, map_one, smul_eq_mul, mul_one]),
    map_smul, gap_one, smul_zero]

lemma delta (w i j k l) : (rawW x - rawW y) w i j k l = gap x y w (R i j k l) := by
  have h (z : Pt Λ) : rawW z w i j k l = eval z (L w (W i j k l)) :=
    (L_apply w (W i j k l) z.good).symm
  simp only [Pi.sub_apply, h]
  change gap x y w (W i j k l) = _
  rw [← sub_eq_zero, ← map_sub]
  apply gap_const x y w _ (- model Λ i j k l)
  intro z
  have e := frame_weyl (z.good.metric.of_le (by decide)) z.ein.self_of_nhds z.ortho
  change pull4 (weyl z.g z.p.1) z.p.2 i j k l - pull4 (riemann z.g z.p.1) z.p.2 i j k l = _
  simp [e]

lemma alg_delta (w) : Algebraic 0 ((rawW x - rawW y) w) := by
  constructor <;> intros <;> simp only [delta]
  · rw [← map_neg]
    exact gap_congr _ _ _ fun z => (alg z).skew₁ ..
  · rw [← map_neg]
    exact gap_congr _ _ _ fun z => (alg z).skew₂ ..
  · exact gap_congr _ _ _ fun z => (alg z).swap ..
  · rw [← map_add, ← map_add]
    exact gap_const _ _ _ _ 0 fun z => (alg z).cyclic ..
  · rename_i j l
    rw [← map_sum, ← map_neg, ← map_add, zero_mul]
    apply gap_const x y w _ (Λ * η j l)
    intro z
    rw [map_add, map_neg, map_sum]
    exact (alg z).trace ..

lemma complete [BianchiAPI] {m : ℕ} (h : projected m (rawW x) = projected m (rawW y))
    (q : ℕ) (hq : q ≤ m) {w : Word} (hw : w.length = q) : rawW x w = rawW y w := by
  induction q using Nat.strong_induction_on generalizing w with
  | h q ih =>
    refine Shape.inject ⟨alg_delta x y, ?_, ?_⟩ hq h hw
    · intro u v hu p
      funext i j k l
      rw [delta, delta]
      refine perm x y (q := q) ?_ i j k l [] p (by simpa)
      intro a b c d t ht
      rw [← delta, Pi.sub_apply, ih _ ht (ht.le.trans hq) (w := t) rfl, sub_self]
      rfl
    · intro u i j k l a
      simp only [delta, gap_append, L, LinearMap.comp_apply, LinearMap.id_apply, ← map_add]
      apply gap_const x y u _ 0
      intro z
      simp only [map_add, eval_H]
      exact bianchi z.good.metric i j k l a

/-! ## Naturality, descent to manifolds -/

variable {s h : Fld} {f : V 4 → V 4}

def lift (f : V 4 → V 4) (p : Phase) : Phase := (f p.1, jacmat f p.1 * p.2)

lemma lift_hor (hh : IsMetricAt 1 h (f p.1)) (hf : ContDiffAt ℝ 2 f p.1)
    (hd : (jacmat f p.1).det ≠ 0) (he : g =ᶠ[𝓝 p.1] pullback f h) (i) :
    HasTan p (hor g i p) (lift f) (hor h i (lift f p)) := by
  unfold lift
  tangent_deriv
  · apply Prod.ext
    · exact (jacmat_mulVec f _ _).symm
    · apply Matrix.ext
      intro a j
      have e := congrFun (hh.christApply_pullback hf hd (p.2.col i) (p.2.col j)) a
      rw [← sub_eq_zero] at e ⊢
      rw [← neg_zero, ← e]
      simp [hor, Matrix.mul_apply, Matrix.mulVec, dotProduct, christApply, christ_congr he]
      tensor_ring!
  · exact hf.differentiableAt (by decide)
  · exact (hf.jacmat (by decide)).differentiableAt_one

lemma naturality (hg : Good g p) (hh : Good h (lift f p)) (hf : ContDiffAt ℝ 3 f p.1)
    (hd : (jacmat f p.1).det ≠ 0) (he : g =ᶠ[𝓝 p.1] pullback f h) (w i j k l) :
    (L w (W i j k l)).val h (lift f p) = (L w (W i j k l)).val g p := by
  induction w generalizing p with
  | nil =>
    change pull4 (weyl h (f p.1)) (_ * _) i j k l = pull4 (weyl g p.1) p.2 i j k l
    have h₂ : IsMetricAt 2 h (f p.1) := hh.metric.of_le (by decide)
    rw [pull4_mul, weyl_congr he, h₂.weyl_pullback hf hd]
  | cons a w ih =>
    have ht := lift_hor (hh.metric.of_le (by decide)) (hf.of_le (by decide)) hd he a
    let F := L w (W i j k l)
    have e : F.val h ∘ lift f =ᶠ[𝓝 p] F.val g := by
      have ht₁ : Tendsto Prod.fst (𝓝 p) (𝓝 p.1) := continuous_fst.continuousAt
      have ht₂ := ht.diff.continuousAt.tendsto
      have hdet := (hf.jacmat (r := 0) (by decide)).continuousAt.matrix_det.eventually_ne hd
      filter_upwards [hg.eventually, ht₂.eventually hh.eventually, ht₁.eventually (hf.eventually (by decide)),
        ht₁.eventually hdet, ht₁.eventually he.eventuallyEq_nhds] with z hg' hh' hf' hd' he'
      exact ih hg' hh' hf' hd' he'
    simp only [L, LinearMap.comp_apply, H]
    rw [op_apply _ _ hh, op_apply _ _ hg, ← e.fderiv_eq,
      fderiv_comp p (diff F hh) ht.diff, ContinuousLinearMap.comp_apply]
    simp [F, hflow, ht.eq]

variable {M : Mfd 4} {G : Lor M} {U : Set M} {u : M}

omit [CurvatureAPI] in
lemma in_chart (hu : U ∈ 𝓝 u) (b : Mat 4 4) {P : V 4 → Prop}
    (h : ∀ z ∈ U, z ∈ (M.chart u).source → P (M.chart u z)) :
    ∀ᶠ z in 𝓝 (M.chart u u, b), P z.1 := by
  apply continuous_fst.continuousAt.eventually
  rw [← (M.chart u).map_nhds_eq (M.mem u), eventually_map]
  filter_upwards [hu, (M.chart u).open_source.mem_nhds (M.mem u)] using h

omit [CurvatureAPI] in
lemma good_chart (hg : G.Regular ∞ U) (hu : u ∈ U) (b) :
    Good (M.inChart G.mat (M.chart u)) (M.chart u u, b) :=
  in_chart (hg.isOpen.mem_nhds hu) b fun z hz h => (hg.isMetricAt hz).inChart_of_contDiffAt
    (M.isChart u) h (hg.smooth z hz u h)

def chart (hg : G.Einstein Λ ∞ U) (hu : u ∈ U) {b} (hb : pull (G.mat u) b = η) : Pt Λ where
  g := M.inChart G.mat (M.chart u)
  p := (M.chart u u, b)
  good := good_chart hg.toRegular hu b
  ortho := by simpa only [gram, M.inChart_center]
  ein := in_chart (hg.isOpen.mem_nhds hu) b (P := fun a =>
    ricci (M.inChart G.mat (M.chart u)) a = Λ • M.inChart G.mat (M.chart u) a) fun z hz h => by
    have hd := cdAt_chart_symm (hg.reg.cdAt (hg.isOpen.mem_nhds hz)) h
    rw [(hg.two.isMetricAt hz).ricci_inChart (M.isChart u) h (hd.of_le (by decide))]
    simp [Mfd.inChart, Mfd.pullback, (M.chart u).left_inv h, hg.ricci z hz, smul_pull]

public theorem faithful [BianchiAPI] : Faithful where
  complete hg hh hx hy ha hb e w hw :=
    complete (chart hg hx ha) (chart hh hy hb) e _ hw rfl
  natural := by
    intro M N g h U V f x hg hh hf hx b
    let F := inCharts M N f x (f x)
    have hu := hg.isOpen.mem_nhds hx
    have hd := hf.cd.cdAt hu
    have d : ContDiffAt ℝ 3 F (M.chart x x) :=
      (hd.contDiffAt (M.mem x) (N.mem _)).of_le (by decide)
    have he : g.mat =ᶠ[𝓝 x] M.pullback N f h.mat := by
      filter_upwards [hu] with z hz
      exact congrArg Cone.g (hf.cone z hz).symm
    have e := (M.inChart_congr he (M.mem x)).trans
      (Mfd.inChart_pullback (hd.of_le (by decide)) (M.mem x) (N.mem _) h.mat)
    have j : jacmat F (M.chart x x) = jac M N f x := by rfl
    have l : lift F (M.chart x x, b) = (N.chart (f x) (f x), jac M N f x * b) := by
      simp [lift, j]
      simp [F, inCharts, (M.chart x).left_inv (M.mem x)]
    have gh := good_chart hh (hf.mapsTo hx) (jac M N f x * b)
    rw [← l] at gh
    have gg := good_chart hg hx b
    funext w i j' k l'
    have a := naturality gg gh d (j.symm ▸ hf.det x hx) e w i j' k l'
    rw [L_apply _ _ gh, L_apply _ _ gg, l] at a
    exact a

end Frame

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Future.Jet
