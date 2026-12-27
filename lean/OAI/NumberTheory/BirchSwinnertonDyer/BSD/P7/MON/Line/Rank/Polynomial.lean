module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P7.MON.Line.Rank.Height
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Gal

/-!
# Auxiliary polynomial and grid extrapolation
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P7.MON.Line.Rank

open Filter Topology
open Nat (Primes)

variable {ι : Type} [Fintype ι] {p : Primes}
  {R : Type} [NormedCommRing R] [NormedAlgebra ℚ_[p] R]
  {F : Type} [NontriviallyNormedField F]

open IsUltrametricDist
open scoped Classical

variable [LocalFld F]

lemma digit (p : Primes) (F : Type) [NontriviallyNormedField F] [LocalFld F]
    [NormedAlgebra ℚ_[p] F] :
    ∃ c : ℕ, ∀ n : ℕ, ∃ (J : Type) (_ : Fintype J), Fintype.card J ≤ 2^(c*n) ∧
      ∃ g : {x : F // ‖x‖ ≤ 1} → J, ∀ x y, g x = g y → ‖x.val - y.val‖ ≤ q p ^ n := by
  obtain ⟨t,-,ft,ht⟩ := (isCompact_closedBall (0:F) 1).finite_cover_balls (qp p)
  let B := {x : F // ‖x‖ ≤ 1}
  let := ft.fintype
  have near (x : B) : ∃ y : t, ‖x.val - y.val‖ ≤ q p := by
    obtain ⟨y,hy,h⟩ := Set.mem_iUnion₂.mp (ht (show x.val ∈ _ by simpa using x.property))
    exact ⟨⟨y,hy⟩, by rw [← dist_eq_norm]; exact (Metric.mem_ball.mp h).le⟩
  choose d hd using near
  let a := algebraMap ℚ_[p] F ((p:ℕ):ℚ_[p])
  have na : ‖a‖ = q p := by rw [norm_algebraMap', Padic.norm_p]
  let r (x : B) : B := ⟨(x.val - (d x).val) / a, by
    rw [norm_div, na, div_le_one (qp p)]; exact hd x⟩
  use Fintype.card t
  intro n
  induction n with
  | zero =>
    refine ⟨Unit, inferInstance, by simp, fun _ => (), fun x y _ => ?_⟩
    rw [pow_zero, sub_eq_add_neg]
    exact (norm_add_le_max ..).trans (max_le x.property (by rw [norm_neg]; exact y.property))
  | succ n ih =>
    obtain ⟨J,_,card,g,hg⟩ := ih
    refine ⟨J × t, inferInstance, ?_, fun x => (g (r x), d x), fun x y h => ?_⟩
    · rw [Fintype.card_prod, Nat.mul_succ, pow_add]
      exact Nat.mul_le_mul card (Nat.lt_two_pow_self).le
    · obtain ⟨e,e'⟩ := Prod.mk.inj h
      have l := hg _ _ e
      dsimp only [r] at l
      rwa [e', ← sub_div, sub_sub_sub_cancel_right, norm_div, na, div_le_iff₀ (qp p),
        ← pow_succ] at l

variable {D d : ℕ}

lemma value_small (P : Index ι D → ℤ) {y : ι → F} (h : ∀ i, ‖y i‖ ≤ 1) :
    ‖value P y‖ ≤ 1 := by
  refine norm_sum_le_of_forall_le_of_nonneg zero_le_one (fun b _ => ?_)
  rw [norm_mul, norm_prod]
  refine _root_.le_trans (_root_.mul_le_of_le_one_left (by positivity) (norm_le_one_of_integral_int (isIntegral_intCast (R := ℤ) _)))
    (Finset.prod_le_one₀ (by intros; positivity) (fun i _ => ?_))
  rw [norm_pow]
  exact pow_le_one₀ (norm_nonneg _) (h i)

lemma start [NormedAlgebra ℚ_[p] F] (y : (Fin d → ℕ) → ι → F)
    (hy : ∀ t i, ‖y t i‖ ≤ 1) (hd : Fintype.card ι = d + 1) :
    ∀ᶠ k : ℕ in atTop,
      let D := k ^ (d + 2)
      let L := k ^ (d + 2 + 1)
      ∃ P : Index ι D → ℤ, P ≠ 0 ∧ (∀ b, |P b| ≤ 2^D) ∧
        ∀ t, (∀ i, t i < L) → ‖value P (y t)‖ ≤ q p ^ L := by
  obtain ⟨c,hc⟩ := digit p F
  filter_upwards [eventually_gt_atTop c] with k hk
  intro D L
  obtain ⟨J,_,card,g,hg⟩ := hc L
  let X := Index ι D → Fin (2^D)
  let z (x : X) (b) : ℤ := (x b).val
  let val (x : X) (t) := (⟨value (z x) (y t), value_small _ (hy t)⟩
    : {x : F // ‖x‖ ≤ 1})
  let code (x : X) (t : Fin d → Fin L) := g (val x (fun i => t i))
  have kp : 0 < k := by omega
  have less : Fintype.card ((Fin d → Fin L) → J) < Fintype.card X := by
    simp only [X, Index, Fintype.card_fun, Fintype.card_fin, hd]
    refine (Nat.pow_le_pow_left card _).trans_lt ?_
    rw [← pow_mul, ← pow_mul 2 D]
    apply pow_lt_pow_right₀ (by decide)
    rw [mul_assoc, ← pow_succ', ← pow_succ']
    unfold D L
    rw [← pow_mul, ← pow_mul, show (d+2)*(d+1+1) = (d+2+1)*(d+1)+1 by ring,
      pow_succ' k ((d+2+1)*(d+1))]
    exact Nat.mul_lt_mul_of_pos_right hk (by positivity)
  obtain ⟨x,w,ne,eq⟩ := Fintype.exists_ne_map_eq_of_card_lt code less
  refine ⟨fun b => z x b - z w b, ?_, ?_, ?_⟩
  · intro e
    refine ne (funext fun b => Fin.ext ?_)
    exact Int.ofNat_inj.mp (sub_eq_zero.mp (congrFun e b))
  · intro b
    have l (x : X) : 0 ≤ z x b ∧ z x b ≤ 2^D :=
      ⟨Int.natCast_nonneg _, by unfold z; exact_mod_cast (x b).isLt.le⟩
    exact abs_sub_le_iff.mpr ⟨by linarith [l x,l w], by linarith [l x,l w]⟩
  · intro t ht
    have l := hg (val x t) (val w t) (congrFun eq (fun i => ⟨_,ht i⟩))
    simpa [val, value, sub_mul, Finset.sum_sub_distrib] using l

lemma Jet.value {n : ℕ} (P : Index ι D → ℤ) {y : ℕ → ι → F}
    (jy : ∀ i, Jet p n 1 (fun t => y t i)) : Jet p n 1 (fun t => Rank.value P (y t)) := by
  refine Jet.sum _ (fun b => ?_)
  rw [← mul_one (1:ℝ)]
  exact (Jet.const (norm_le_one_of_integral_int (isIntegral_intCast (R := ℤ) _))).mul
    (Jet.prod _ (fun i => (jy i).pow _))

omit [LocalFld F] in
lemma spread {L : ℕ} {z : (Fin d → ℕ) → F}
    (jet : ∀ t i n, Jet p n 1 (fun m => z (Function.update t i m)))
    (exactify : ∀ t T, L ≤ T → (∀ i, t i ≤ T) → ‖z t‖ ≤ q p ^ T → z t = 0)
    (init : ∀ t, (∀ i, t i < L) → ‖z t‖ ≤ q p ^ L) (t : Fin d → ℕ) : z t = 0 := by
  induction t using (measure (fun t : Fin d → ℕ => ∑ i : Fin d, t i)).wf.induction with
  | h t ih =>
    by_cases small : ∀ i, t i < L
    · exact exactify t L le_rfl (fun i => (small i).le) (init t small)
    push Not at small
    obtain ⟨i,hi⟩ := small
    obtain ⟨j,_,mx⟩ := Finset.exists_max_image Finset.univ t ⟨i,Finset.mem_univ _⟩
    refine exactify t (t j) (hi.trans (mx _ (Finset.mem_univ _)))
      (fun i => mx _ (Finset.mem_univ _)) ?_
    have van (m : ℕ) (hm : m < t j) : z (Function.update t j m) = 0 := by
      apply ih
      change (∑ k, Function.update t j m k) < ∑ k, t k
      refine Finset.sum_lt_sum (fun k _ => ?_) ⟨j,Finset.mem_univ _,by simpa⟩
      by_cases e : k = j
      · subst k; simpa using hm.le
      · simp [e]
    simpa using (jet t j (t j)).extrapolate van

lemma grid_relation [NormedAlgebra ℚ_[p] F] (h : F →+* ℂ)
    (y : (Fin d → ℕ) → ι → F) (hd : Fintype.card ι = d + 1)
    (hy : ∀ t i, ‖y t i‖ ≤ 1)
    (jet : ∀ t j n i, Jet p n 1 (fun m => y (Function.update t j m) i))
    (c : ℕ)
    (batch : ∀ᶠ T : ℕ in atTop, ∀ t, (∀ i, t i ≤ T) →
      Batch (fun i => h (y t i)) (2*(d+2)+2) T c) :
    ∃ (D : ℕ) (P : Index ι D → ℤ), P ≠ 0 ∧ ∀ t, value P (y t) = 0 := by
  obtain ⟨n,hn⟩ := eventually_atTop.1 (batch.and (room (d+2) (weight c (Fintype.card ι))))
  obtain ⟨k,hk,hk',P,hP,hP',ini⟩ :=
    ((eventually_ge_atTop 2).and ((eventually_ge_atTop n).and
      (start (p:=p) y hy hd))).exists
  refine ⟨_,P,hP,spread (fun t j n => Jet.value P (jet t j n)) ?_ ini⟩
  intro t T hT ht small
  have le : k ≤ T := (Nat.le_self_pow (by omega) _).trans hT
  obtain ⟨g,r⟩ := hn T (hk'.trans le)
  have kp : 1 ≤ k := by omega
  exact vanish (g t ht) (one_le_pow₀ kp)
    ((pow_le_pow_right₀ kp (Nat.le_succ _)).trans hT) (hk.trans le)
    hP' small (r k hT)

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P7.MON.Line.Rank
