module
public import OAI.NumberTheory.BSD.RADCOM.C04.First.Row
import OAI.NumberTheory.RankCircuits.Place.Uniformizer

/-!
# Integral factorization through matrix rank at a rational prime

Even when K has multiple places, there is no need to choose one.
-/

noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.First.IMat
open Tape OAI.NumberTheory.RankCircuits Filter
open scoped NumberField

variable {K : NF} {p : Nat.Primes}

private lemma bump_nf (x y : K) :
    ∃ a : 𝓞 K, ∀ v : FinEmb K p, max ‖v x‖ ‖v y‖ ≤ ‖v (x+a*y)‖ := by
  let b (v : FinEmb K p) : K := if padAV v y ≤ padAV v x then 0 else 1
  have hb v w (h : padAV v = padAV w) : b v = b w := by unfold b; rw [h]
  have hle v : ‖(v : FinEmb K p) (b v)‖ ≤ 1 := by unfold b; split <;> simp
  obtain ⟨a,ha⟩ := weak_int b hb hle (fun _ => 1) (fun _ => zero_lt_one)
  refine ⟨a,fun v => ?_⟩
  specialize ha v
  change ‖v _ - v (if ‖v y‖ ≤ ‖v x‖ then 0 else 1)‖ < 1 at ha
  rw [map_add, map_mul]
  split at ha
  next h =>
    rw [max_eq_left h]
    obtain h'|h' := le_or_gt ‖v x‖ 0
    · exact h'.trans (norm_nonneg _)
    apply ge_of_eq
    apply cp_norm_eq_of_sub_lt
    rw [map_zero, sub_zero] at ha
    rw [add_sub_cancel_left, norm_mul]
    exact (mul_le_mul_of_nonneg_left h (norm_nonneg _)).trans_lt
      (by simpa using mul_lt_mul_of_pos_right ha h')
  next h =>
    push Not at h
    rw [map_one] at ha
    have he : ‖v a * v y‖ = ‖v y‖ := by
      have e : ‖v a‖ = ‖(1 : Cp p)‖ := cp_norm_eq_of_sub_lt (by simpa using ha)
      rw [norm_mul, e, norm_one, _root_.one_mul]
    rw [max_eq_right h.le, ← he]
    apply ge_of_eq
    apply cp_norm_eq_of_sub_lt
    rwa [add_sub_cancel_right, he]

private def ring (K : NF) (p : Nat.Primes) : Subring KB :=
  K.field.toSubring ⊓ ⨅ (v : FinEmb KB p), (cpInt p).toSubring.comap v

private lemma mem_ring {x : KB} :
    x ∈ ring K p ↔ x ∈ K ∧ ∀ v : FinEmb KB p, ‖v x‖ ≤ 1 := by
  rw [ring, Subring.mem_inf, Subring.mem_iInf]
  rfl

private lemma bump {x y : KB} (hx : x ∈ ring K p) (hy : y ∈ ring K p) :
    ∃ a ∈ ring K p, ∀ v : FinEmb KB p, max ‖v x‖ ‖v y‖ ≤ ‖v (x+a*y)‖ := by
  obtain ⟨a,ha⟩ := bump_nf (p := p) (K := K) ⟨x,(mem_ring.mp hx).1⟩ ⟨y,(mem_ring.mp hy).1⟩
  let res (v : FinEmb KB p) : FinEmb K p := v.comp K.field.toSubring.subtype
  exact ⟨a.val, mem_ring.mpr ⟨a.val.2, fun v => finEmb_norm_le_one (res v) a⟩,
    fun v => ha (res v)⟩

section
variable {d e : Type}

private lemma pivot (A : Matrix d e KB) (hA : ∀ i j, A i j ∈ ring K p)
    (j : e) (s : Finset d) :
    ∃ y ∈ Submodule.span KB (Set.range A.row), (∀ l, y l ∈ ring K p) ∧
      ∀ i ∈ s, ∀ v : FinEmb KB p, ‖v (A i j)‖ ≤ ‖v (y j)‖ := by
  classical
  induction s using Finset.induction with
  | empty => exact ⟨0, by simp, fun _ => zero_mem _, by simp⟩
  | @insert i s _ ih =>
    obtain ⟨x,hx,hxr,hxj⟩ := ih
    obtain ⟨a,ha,hv⟩ := bump (hxr j) (hA i j)
    refine ⟨x+a • A.row i, add_mem hx (Submodule.smul_mem _ _ (Submodule.subset_span ⟨i,rfl⟩)),
      fun l => add_mem (hxr l) (mul_mem ha (hA i l)), ?_⟩
    intro k hk v
    apply le_trans _ (hv v)
    obtain rfl | h := Finset.mem_insert.mp hk
    · exact le_max_right ..
    · exact (hxj k h v).trans (le_max_left ..)

private lemma factor_aux [Fintype d] [Fintype e]
    (r : ℕ) (A : Matrix d e KB) (hA : ∀ i j, A i j ∈ ring K p)
    (hr : Module.finrank KB (Submodule.span KB (Set.range A.row)) ≤ r) :
    ∃ (S : Matrix d (Fin r) KB) (R : Matrix (Fin r) e KB),
      (∀ i j, S i j ∈ ring K p) ∧ (∀ i j, R i j ∈ ring K p) ∧ S*R = A := by
  induction r using Nat.strong_induction_on generalizing A with
  | h r ih =>
    by_cases h0 : ∀ i j, A i j = 0
    · exact ⟨0,0,fun _ _ => zero_mem _,fun _ _ => zero_mem _,
        by rw [Matrix.zero_mul]; exact (Matrix.ext h0).symm⟩
    push Not at h0
    obtain ⟨i₀,j,hij⟩ := h0
    obtain ⟨y,hy,hyr,h⟩ := pivot A hA j Finset.univ
    simp only [Finset.mem_univ, forall_true_left] at h
    have hyj : y j ≠ 0 := by
      obtain ⟨v⟩ : Nonempty (FinEmb KB p) := inferInstance
      exact (map_ne_zero v).mp <| norm_pos_iff.mp <|
        (norm_pos_iff.mpr ((map_ne_zero v).mpr hij)).trans_le (h i₀ v)
    let c i := A i j / y j
    have hc i : c i ∈ ring K p := by
      refine mem_ring.mpr ⟨K.field.div_mem (mem_ring.mp (hA i j)).1 (mem_ring.mp (hyr j)).1, ?_⟩
      intro v
      dsimp only [c]
      rw [map_div₀, norm_div]
      exact div_le_one_of_le₀ (h i v) (norm_nonneg _)
    let B := Matrix.of fun i l => A i l - c i * y l
    have hB i l : B i l ∈ ring K p := sub_mem (hA i l) (mul_mem (hc i) (hyr l))
    have hlt : Submodule.span KB (Set.range B.row) < Submodule.span KB (Set.range A.row) := by
      constructor
      · rw [Submodule.span_le]
        rintro _ ⟨i,rfl⟩
        change A.row i - c i • y ∈ Submodule.span KB (Set.range A.row)
        exact sub_mem (Submodule.subset_span ⟨i,rfl⟩) (Submodule.smul_mem _ _ hy)
      · have hw : Submodule.span KB (Set.range B.row) ≤
            LinearMap.ker (LinearMap.proj j) := by
          rw [Submodule.span_le]
          rintro _ ⟨i,rfl⟩
          change A i j - c i * y j = 0
          simp [c, hyj]
        exact fun h' => hyj (LinearMap.mem_ker.mp (hw (h' hy)))
    have hlt' := (Submodule.finrank_lt_finrank_of_lt hlt).trans_le hr
    cases r with
    | zero => exact False.elim (Nat.not_lt_zero _ hlt')
    | succ r =>
      obtain ⟨S,R,hS,hR,hEq⟩ := ih r (Nat.lt_succ_self _) B hB (Nat.lt_succ_iff.mp hlt')
      refine ⟨Matrix.of (fun i => Fin.cons (c i) (S i)), Matrix.of (Fin.cons y R), ?_, ?_, ?_⟩
      · intro i l
        cases l using Fin.cases with
        | zero => exact hc _
        | succ k => simpa using hS i k
      · intro i l
        cases i using Fin.cases with
        | zero => exact hyr _
        | succ k => simpa using hR k l
      · ext i l
        simp only [Matrix.mul_apply, Fin.sum_univ_succ, Matrix.of_apply,
          Fin.cons_zero, Fin.cons_succ]
        rw [← Matrix.mul_apply, hEq]
        exact add_sub_cancel ..

end

variable {M : WeightPlan} {d e : Dim M}

private lemma integralAt_iff_mem (A : IMat d e) :
    A.IntegralAt K p ↔ ∀ᶠ i in limFilter, ∀ j l, A i j l ∈ ring K p :=
  ⟨fun h => (h.over.and h.local_le).mono fun _ hi j l =>
    mem_ring.mpr ⟨hi.1 j l, fun v => hi.2 v j l⟩,
   fun h => ⟨h.mono fun _ hi j l => (mem_ring.mp (hi j l)).1,
     h.mono fun _ hi v j l => (mem_ring.mp (hi j l)).2 v⟩⟩

public lemma IntegralAt.factor {A : IMat d e} (hA : A.IntegralAt K p) :
    ∃ (f : Dim M) (S : IMat d f) (R : IMat f e),
      f.ratio = A.row.ratio ∧ S.IntegralAt K p ∧ R.IntegralAt K p ∧
      ∀ᶠ i in limFilter, S.mul R i = A i := by
  let f : Dim M := {
    idx i := Fin (Module.finrank KB (A.row i))
    bd := by
      obtain ⟨a,ha⟩ := e.bd
      refine ⟨a, ?_⟩
      filter_upwards [ha] with i hi
      refine le_trans (div_le_div_of_nonneg_right ?_ (by positivity)) hi
      rw [Fintype.card_fin, ← Module.finrank_pi KB]
      exact_mod_cast Submodule.finrank_le _
  }
  have hx i (hi : ∀ j l, A i j l ∈ ring K p) :
      ∃ (S : Matrix (d.idx i) (f.idx i) KB) (R : Matrix (f.idx i) (e.idx i) KB),
        (∀ j l, S j l ∈ ring K p) ∧ (∀ j l, R j l ∈ ring K p) ∧ S*R = A i :=
    factor_aux _ (A i) hi le_rfl
  choose! S R h using hx
  have hh := (integralAt_iff_mem _).mp hA
  refine ⟨f,S,R,?_,
    (integralAt_iff_mem _).mpr (hh.mono fun i hi => (h i hi).1),
    (integralAt_iff_mem _).mpr (hh.mono fun i hi => (h i hi).2.1),
    hh.mono fun i hi => (h i hi).2.2⟩
  apply tendsto_nhds_unique f.tendsto_ratio
  simpa [f] using A.row.tendsto_ratio

end OAI.NumberTheory.BSD.RADCOM.First.IMat
