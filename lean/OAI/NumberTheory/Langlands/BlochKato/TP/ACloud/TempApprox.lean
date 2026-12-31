module

public import OAI.NumberTheory.Langlands.BlochKato.TP.ACloud.Finite
public import OAI.NumberTheory.Langlands.BlochKato.TP.ACloud.Approx.Approx
import OAI.NumberTheory.Langlands.BlochKato.TP.ACloud.Range
import OAI.NumberTheory.Langlands.BlochKato.TP.ACloud.Sharp

/-!
# Denseness from temperature

If approximating by images at some precision has cost bounded below,
then at precision increasing exponentially the cost grows linearly
at least. Consequently there's a cost even on temperature to be in
the image.
-/

@[expose] public section

noncomputable section

open Set Filter
open scoped ENNReal NNReal Topology Pointwise
open OAI.NumberTheory.Langlands.BlochKato.TP.Scale

namespace OAI.NumberTheory.Langlands.BlochKato.TP.ACloud

variable {E : Point} {X : Type} [AddCommGroup X] [Module E.R X]
  {Y : Type} [AddCommGroup Y] [Module E.R Y]

section
/-! A two-gauge cost amplification lemma. -/

variable (B R : ACloud E Y) (r δ : ℝ≥0) (c : ℝ≥0∞)

private lemma scale_cost {q : ℕ} (pq : 0 < q) (d e s : ℝ≥0) :
    E.h (B.ball (q*d)) (B.ball (q*e) + R.ball (q*s)) ≤
    E.h (B.ball d) (B.ball e + R.ball s) := by
  apply E.h_le.mpr
  intro y hy
  obtain ⟨z,hz,rfl⟩ := B.root pq hy
  apply le_trans _ (E.le_h hz _)
  apply E.valid.anti
  rintro m ⟨u,hu,v,hv,h⟩
  refine ⟨_,B.nsmul q hu,_,R.nsmul q hv,?_⟩
  dsimp only at h ⊢
  rw [← smul_add, h]
  exact (smul_comm m q z).symm

private lemma camp
    (fin : B.rank ≠ ⊤)
    (gap : ∀ s, c ≤ E.h (B.ball r) (B.ball δ + R.ball s))
    (q : ℕ) (pq : 0 < q) (t : ℝ≥0)
    (small : t+t ≤ δ) (cheap : 2*r/q ≤ t) (cheap' : 2*r/q ≤ r) :
    ∀ n : ℕ, ∀ e s : ℝ≥0, (q:ℝ≥0)^n * e ≤ t →
      n*c ≤ E.h (B.ball (2*r)) (B.ball e + R.ball s) := by
  intro n
  induction n with
  | zero => intros; simp
  | succ n ih =>
    intro e s he
    have tiny : e ≤ t :=
      le_trans (le_mul_of_one_le_left' (one_le_pow₀ (by exact_mod_cast pq))) he
    let T := B.ball e + R.ball s
    have tc : E.Compact T := by
      change E.Compact (image2 (·+·) _ _)
      rw [← image_uncurry_prod]
      exact (B.stone.compact_prod R.stone (B.compact e) (R.compact s)).image
        fun m p => (smul_add ..).symm
    refine le_trans ?_ ((B.tether fin r).shear B.stone (B.stable _) (B.compact (2*r/q))
      (B.nonempty _) (B.nonempty _) ?_ tc)
    · rw [Nat.cast_succ, add_mul, one_mul, add_comm]
      apply add_le_add
      · apply (gap s).trans
        apply E.h_mono .rfl
        rintro _ ⟨_,⟨u,hu,v,hv,rfl⟩,w,hw,rfl⟩
        exact ⟨_,B.mono ((add_le_add tiny cheap).trans small) (B.sub hu hw),_,hv,
          sub_add_eq_add_sub ..⟩
      · apply le_trans _ (scale_cost B R pq _ _ _)
        rw [mul_div_cancel₀ _ (by positivity)]
        apply ih
        rwa [← mul_assoc, ← pow_succ]
    · intro u hu v hv
      rw [two_mul]
      exact B.add hu (B.mono cheap' hv)

variable {epochIndex : Unit} [epoch : TP.Epoch epochIndex]

private lemma amplify
    (fin : B.rank ≠ ⊤) (dpos : 0 < δ) (cpos : 0 < c)
    (gap : ∀ s, c ≤ E.h (B.ball r) (B.ball δ + R.ball s))
    (small : ∀ a, 0 < a →
      Tendsto (fun n => weight n * E.h (B.ball (2*r))
        (B.ball (a * 2⁻¹^(n+1)) + R.ball 1)) uf.f (𝓝 0)) :
    False := by
  let t := δ / 2
  have tp : 0 < t := by unfold t; positivity
  obtain ⟨k,hk⟩ := pow_unbounded_of_one_lt (max 2 (2*r/t)) (show (1:ℝ≥0)<2 by norm_num)
  have kp : 0 < k := Nat.pos_of_ne_zero (by
    rintro rfl
    have := (max_lt_iff.mp hk).1
    norm_num at this)
  let a := t * (2^k)⁻¹
  have tend := ENNReal.Tendsto.const_mul (small a (by unfold a; positivity))
    (Or.inr (ENNReal.natCast_ne_top k))
  rw [mul_zero] at tend
  refine not_le.mpr (show 0 < ENNReal.ofReal ((Real.log 2)⁻¹) * c by positivity)
    (ge_of_tendsto tend (Eventually.of_forall fun n => ?_))
  let m := (n+1)/k + 1
  have low : n+1 ≤ k*m := by
    unfold m
    rw [mul_add,mul_one]
    have := Nat.mod_add_div (n+1) k
    have := Nat.mod_lt (n+1) kp
    omega
  have high : k*m ≤ k+(n+1) := by
    unfold m
    rw [mul_add,mul_one,add_comm]
    exact Nat.add_le_add_left (Nat.mul_div_le _ _) _

  rw [← mul_assoc, mul_comm (k:ℝ≥0∞), mul_assoc]
  have init : weight n * ((n+1:ℕ) * c) = ENNReal.ofReal ((Real.log 2)⁻¹) * c := by
    rw [← mul_assoc, melt_weight, ← Nat.cast_one (R := ℝ≥0∞), ← Nat.cast_add,
      mul_assoc (ENNReal.ofReal _),
      ENNReal.inv_mul_cancel (by positivity) (by simp), mul_one]
  rw [← init]
  apply mul_le_mul_right
  refine le_trans (mul_le_mul_left (Nat.cast_le.mpr low) c) ?_
  rw [Nat.cast_mul,mul_assoc]
  apply mul_le_mul_right
  refine camp B R r δ c fin gap (2^k) (by positivity) t
    (add_halves δ).le ?_ ?_ m _ _ ?_
  · push_cast
    exact (div_le_iff₀' (by positivity)).mpr
      ((div_le_iff₀ tp).mp (max_lt_iff.mp hk).2.le)
  · push_cast
    exact (div_le_iff₀' (by positivity)).mpr
      (mul_le_mul_left (max_lt_iff.mp hk).1.le _)
  · push_cast
    unfold a
    rw [mul_assoc, inv_pow, ← mul_inv, ← pow_add, mul_left_comm,
      ← pow_mul, ← div_eq_mul_inv]
    exact mul_le_of_le_one_right' ((div_le_one (by positivity)).mpr
      (pow_le_pow_right₀ (by norm_num) high))

end

variable {epochIndex : Unit} [epoch : TP.Epoch epochIndex]
variable (A : ACloud E X) (T : Zoom E) (B : ACloud E Y)
  (f : A.tame →ₗ[E.R] B.tame)

theorem approx_of_tmap (ha : A.rank ≠ ⊤) (hb : B.rank ≠ ⊤)
    (surj : Function.Surjective (A.tmap T B f)) :
    A.Approx B f := by
  intro r δ dpos c cpos
  by_contra! bad
  let R := A.range B f
  apply amplify B R r δ c hb dpos cpos
  · intro s
    apply le_trans (bad s).le
    apply E.h_mono .rfl
    rintro _ ⟨v,hv,_,⟨u,hu,rfl⟩,rfl⟩
    exact ⟨u, hu, by simpa⟩
  intro a ap
  let S := fun _ : ℕ => B.ball (2*r)
  let D := fun n : ℕ => B.ball (a * 2⁻¹^(n+1)) + R.ball 1
  have s : ∀ᶠ n in uf.f, E.Stable (S n) := Eventually.of_forall fun _ => B.stable _
  have d : ∀ᶠ n in uf.f, E.Stable (D n) := Eventually.of_forall fun _ => by
    rintro m _ ⟨u,hu,v,hv,rfl⟩
    exact ⟨_,B.stable _ m hu, _,R.stable _ m hv,(smul_add m u v).symm⟩
  suffices T.set S ⊆ T.set D by
    have e := T.tendsto_h s d
    rwa [(T.stable_set s).h_subset this] at e
  intro y sy
  have mem : y ∈ B.warm T := by
    let b := 2*r + 1
    refine ⟨uf.std (b:ℝ), ?_, qp_std _, ?_⟩
    · ultra; exact Eventually.of_forall fun _ => by unfold b; positivity
    · rw [mul_one, T.floe_as _ (show uf.cls (fun _ => (b:ℝ)) = uf.std _ from rfl)]
      simp only [Real.toNNReal_coe]
      exact sy.mono fun _ h => B.mono (le_add_of_nonneg_right zero_le_one) h
  obtain ⟨z,zp⟩ := surj (B.pack T ⟨y,mem⟩)
  obtain ⟨x,rfl⟩ := A.pack_surjective T z
  rw [A.tmap_pack] at zp
  let v := A.wmap T B f x
  have cold := (B.pack_eq_zero T (⟨y,mem⟩ - v)).mp (by rw [map_sub]; exact sub_eq_zero.mpr zp.symm)
  change y - v.val ∈ (B.cold T : Set _) at cold
  rw [B.cold_eq_mul T hb ap] at cold
  have warm : x.val ∈ (A.warm T : Set _) := x.property
  rw [A.warm_eq T ha] at warm
  filter_upwards [cold,warm,T.rep_sub y v.val,A.rep_wmap T B f x] with ω u w sub h
  obtain ⟨t,e⟩ := h
  exact ⟨_,u,_,⟨_,w,e.symm⟩,(sub_eq_iff_eq_add.mp sub.symm).symm⟩

end OAI.NumberTheory.Langlands.BlochKato.TP.ACloud
