module

public import OAI.NumberTheory.BSD.RADCOM.C02.TPM.Bench

/-!
# Accounting
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BSD.RADCOM.TPM

open OAI.NumberTheory.Transcendence.Tensor
open OAI.NumberTheory.Transcendence.Schanuel.TensorPrice (Raw Obj)
open OAI.NumberTheory.RankCircuits
open scoped Classical

open Filter Topology

variable {I X Y : Type}

lemma size_ge (X : Type) [Finite X] [Nonempty X] : 1 ≤ (Nat.card X : ℝ) := by
  exact_mod_cast Nat.card_pos (α := X)

lemma size_pos (X : Type) [Finite X] [Nonempty X] : 0 < (Nat.card X : ℝ) :=
  one_pos.trans_le (size_ge X)

lemma logsize_nn (X : Type) [Finite X] [Nonempty X] : 0 ≤ logsize X :=
  Real.log_nonneg (size_ge X)

lemma logsize_mono [Finite X] [Nonempty X] (h : Nat.card X ≤ Nat.card Y) :
    logsize X ≤ logsize Y :=
  Real.log_le_log (size_pos X) (by exact_mod_cast h)

lemma logsize_prod (X Y : Type) [Finite X] [Nonempty X] [Finite Y] [Nonempty Y] :
    logsize (X × Y) = logsize X + logsize Y := by
  rw [logsize,Nat.card_prod,Nat.cast_mul,Real.log_mul (size_pos X).ne' (size_pos Y).ne']
  rfl

lemma logsize_pi [Fintype I] (X : I → Type) [∀ i, Finite (X i)] [∀ i, Nonempty (X i)] :
    logsize (∀ i, X i) = ∑ i, logsize (X i) := by
  rw [logsize,Nat.card_pi,Nat.cast_prod,Real.log_prod (fun i _ => (size_pos (X i)).ne')]
  rfl

lemma logsize_fun (I X : Type) [Finite I] [Finite X] [Nonempty X] :
    logsize (I → X) = (Nat.card I : ℝ) * logsize X := by
  let := Fintype.ofFinite I
  simp [logsize_pi,Nat.card_eq_fintype_card]

lemma logsize_pow (n : ℕ) (X : Type) [Finite X] [Nonempty X] :
    logsize (Fin n → X) = n * logsize X := by simp [logsize_fun]

lemma overhead_ge (n) : 1 ≤ overhead n :=
  le_add_of_nonneg_right (Real.log_nonneg (by simp))

lemma overhead_nn (n) : 0 ≤ overhead n := zero_le_one.trans (overhead_ge n)

lemma overhead_log (n : ℕ) : Real.log (n+1) ≤ overhead n :=
  le_add_of_nonneg_left zero_le_one

lemma overhead_mono : Monotone overhead :=
  fun _ _ h => add_le_add le_rfl
    (Real.log_le_log (by positivity) (add_le_add (by exact_mod_cast h) le_rfl))

lemma overhead_small : Tendsto (fun n : ℕ => overhead n / n) atTop (𝓝 0) := by
  have s : Tendsto (fun n : ℕ => (n:ℝ)+1) atTop atTop :=
    tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop
  have h := Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp s
  have t : Tendsto (fun n : ℕ => 1/(n:ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  have w := t.add (h.mul (t.const_add 1))
  rw [zero_mul,add_zero] at w
  refine w.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with n hn
  simp only [overhead,Function.comp_apply,id]
  field_simp

variable {K S : Type} [Field K] [MetricSpace S] [Zero S] [SMul ℝ S]
variable {P : Parent S K}

namespace Bench

variable (t : Bench P)

lemma sum_add (f g) : t.sum (fun d => f d + g d) = t.sum f + t.sum g := by
  simp only [sum,Finset.sum_add_distrib]

lemma sum_mul (f) (a : ℝ) : t.sum f * a = t.sum (fun d => f d * a) := by
  simp only [sum,Finset.sum_mul]

lemma mul_sum (f) (a : ℝ) : a * t.sum f = t.sum (fun d => a * f d) := by
  simp only [sum,Finset.mul_sum]

lemma sum_le {f g} (h : ∀ d, f d ≤ g d) : t.sum f ≤ t.sum g :=
  Finset.sum_le_sum fun d _ => Finset.sum_le_sum fun _ _ => h d

lemma sum_nn {f} (h : ∀ d, 0 ≤ f d) : 0 ≤ t.sum f :=
  Finset.sum_nonneg fun d _ => Finset.sum_nonneg fun _ _ => h d

lemma sum_comm [Fintype I] (f : I → t.D → ℝ) :
    ∑ i, t.sum (f i) = t.sum (fun d => ∑ i, f i d) := by
  unfold sum
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_comm

lemma copies_nn (l) : 0 ≤ t.copies l :=
  t.sum_nn fun _ => Nat.cast_nonneg _

lemma fee_letters (l) : logsize t.A ≤ t.fee l :=
  le_add_of_nonneg_right
    (mul_nonneg (Nat.cast_nonneg _) (t.sum_nn (fun _ => overhead_nn _)))

lemma fee_bulk (l) :
    Nat.card P.J * t.sum (fun d => overhead (l d)) ≤ t.fee l :=
  le_add_of_nonneg_left (logsize_nn _)

lemma fee_nn (l) : 0 ≤ t.fee l := (logsize_nn _).trans (t.fee_letters l)

lemma fee_units (l) : t.sum (fun _ => 1) ≤ t.fee l := by
  refine le_trans ?_ (t.fee_bulk l)
  rw [mul_sum]
  exact t.sum_le (fun _ => one_le_mul_of_one_le_of_one_le (size_ge _) (overhead_ge _))

lemma fee_mono : Monotone t.fee :=
  fun _ _ h => add_le_add le_rfl
    (mul_le_mul_of_nonneg_left (t.sum_le fun d => overhead_mono (h d)) (Nat.cast_nonneg _))

lemma copies_const (n) :
    t.copies (fun _ => n) = t.sum (fun _ => 1) * n := by
  simp [copies, t.sum_mul]

lemma fee_const (n) :
    t.fee (fun _ => n) =
      logsize t.A + Nat.card P.J * (t.sum (fun _ => 1) * overhead n) := by
  simp [fee, t.sum_mul]

end Bench

section Flat

variable {E J : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [Fintype J] [Nonempty J]

abbrev Parent.flat (H : Frost (Duet S E) K) (h : Lists (dist 0) H.ice)
    (u : J → E) (hu : ∀ j, ‖u j‖ = 1) : Parent S K where
  Y := Duet S E
  J := J
  H := H
  lists := h
  base x := WithLp.toLp _ (x,0)
  fold j x := WithLp.toLp _ (x.fst, x.snd • u j)
  common := by simp
  cone j := by
    have i : ConeMap (id : S → S) := ⟨isometry_id,rfl,fun _ _ _ => rfl⟩
    exact i.prod (.lin (LinearIsometry.toSpanSingleton ℝ _ (hu j)))

end Flat

lemma Rich.parent (r : Rich S K) : Nonempty (Parent S K) := by
  obtain ⟨H,h⟩ := r ℝ
  exact ⟨.flat H h (fun _ : Unit => 1) (fun _ => norm_one)⟩

end OAI.NumberTheory.BSD.RADCOM.TPM
