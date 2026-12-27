module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Depth.Thin
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Depth.Biproduct
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Cruise
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Bound.Tactic.Tactic

/-!
# Linear width and exponential decay

Stronger estimates useful for the long-window hypothesis and for
deducing the general thinness bounds. Width is estimated as a function
of a control parameter v (often the horizon). Decay is in n
(lane number).
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open BSD.Bound
open scoped ENNReal

variable {I : Type*}

/-! ## Linear rank growth by radius; exponentially thin -/

namespace BSD.Depth

variable {D E : Type*}

/-- A linear-in-radius estimate on thickness of a sequence. Uniform
factor exp-linear in `v`; exponential decay in `n`. For just a linear
width estimate use `n = 0`. -/
def Slender (r : D → ℝ≥0∞) (v n : I → ℝ) (X : I → DSeq D) : Prop :=
  ∃ M > 0, ∃ δ > 0, ∀ i h, 0 ≤ h →
    radiusRank r (X i) h ≤ ENNReal.ofReal
      (Real.exp (M * (1 + |v i|) - δ * |n i|) * (1 + h))

namespace Slender

variable {v n : I → ℝ} {r : D → ℝ≥0∞} {s : E → ℝ≥0∞}
variable {X Y : I → DSeq D} {Z : I → DSeq E}

lemma reindex (hx : Slender r v n X) {J : Type*} (f : J → I) :
    Slender r (v ∘ f) (n ∘ f) (X ∘ f) :=
  let ⟨_,hm,_,hd,h⟩ := hx
  ⟨_,hm,_,hd,fun j => h (f j)⟩

lemma of_le (hx : Slender r v n X) (h : ∀ i a, 0 ≤ a →
      radiusRank s (Z i) a ≤ radiusRank r (X i) a) :
    Slender s v n Z :=
  let ⟨_,hm,_,hd,e⟩ := hx
  ⟨_,hm,_,hd,fun i a ha => (h i a ha).trans (e i a ha)⟩

lemma mono (hx : Slender r v n X) {v' n' : I → ℝ}
    (hv : Lin v' v) (hn : Lin (fun i => |v' i| + |n i|) n') :
    Slender r v' n' X := by
  obtain ⟨M,hM,d,hd,hx⟩ := hx
  obtain ⟨A,hA,ha⟩ := hv
  obtain ⟨B,hB,hb⟩ := hn
  refine ⟨M*(1+A)+d,by positivity,d/(B+1),by positivity,fun i h hh =>
    (hx i h hh).trans (ENNReal.ofReal_le_ofReal ?_)⟩
  gcongr ?_ * _
  rw [Real.exp_le_exp]
  have p : d/(B+1) * |n' i| ≤ d * (1 + (|v' i| + |n i|)) := by
    rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity), mul_assoc]
    gcongr
    rw [mul_comm]
    exact (hb i).trans (by rw [abs_of_nonneg (by positivity)]; gcongr; linarith)
  linarith [mul_le_mul_of_nonneg_left (ha i) hM.le,
    mul_nonneg hM.le (abs_nonneg (v' i))]

lemma no_decay (hx : Slender r v n X) : Slender r v 0 X :=
  hx.mono (.refl _) (.const ..)

/-- Adding the log degree to the basic parameter is harmless. -/
lemma absorb (hx : Slender r (fun i => |v i| + ell (n i)) n X) :
    Slender r v n X := by
  obtain ⟨M,hM,d,hd,hx⟩ := hx
  let c := 2*M/d
  have hc : 0 < c := by unfold c; positivity
  let M' := M*(1+|Real.log c|)+d/2
  refine ⟨M', by unfold M'; positivity,d/2,by positivity,fun i h hh =>
    (hx i h hh).trans (ENNReal.ofReal_le_ofReal ?_)⟩
  gcongr ?_ * _
  rw [Real.exp_le_exp,abs_of_nonneg (by positivity)]
  have e : M * ell (n i) ≤ M * |Real.log c| + d/2 * (1 + |n i|) := by
    rw [← show M/c = d/2 by unfold c; field_simp, div_mul_eq_mul_div,
      mul_div_assoc, ← mul_add]
    gcongr
    have g := Real.log_le_sub_one_of_pos (show 0 < (1+|n i|)/c by positivity)
    rw [Real.log_div (by positivity) hc.ne'] at g
    unfold ell
    linarith [le_abs_self (Real.log c)]
  have hM' : M ≤ M' := by unfold M'; nlinarith [abs_nonneg (Real.log c)]
  unfold M' at *
  linarith [mul_le_mul_of_nonneg_right hM' (abs_nonneg (v i))]

lemma sum (hx : Slender r v n X) (hy : Slender r v n Y) :
    Slender r v n (fun i => (X i).sum (Y i)) := by
  obtain ⟨M,hM,d,hd,hx⟩ := hx
  obtain ⟨N,hN,e,he,hy⟩ := hy
  refine ⟨max M N + 1,by positivity,min d e,by positivity,fun i h hh => ?_⟩
  rw [radiusRank_sum]
  refine (add_le_add (hx i h hh) (hy i h hh)).trans ?_
  rw [← ENNReal.ofReal_add (by positivity) (by positivity), ← add_mul]
  refine ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right ?_ (by positivity))
  rw [add_mul,one_mul,add_sub_right_comm,Real.exp_add]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (show 2 ≤ _ by
    linarith [Real.add_one_le_exp (1+|v i|),abs_nonneg (v i)]) (Real.exp_pos _).le)
  rw [mul_two]
  gcongr <;> simp

lemma map_double (hx : Slender r v n X) (f : D → E)
    (h : ∀ i x, s (f ((X i).obj x)) ≤ 2 * r ((X i).obj x)) :
    Slender s v n (fun i => (X i).map f) := by
  refine (hx.sum hx).of_le fun i b _ => ?_
  rw [radiusRank_sum, ← two_mul]
  unfold radiusRank
  rw [← ENNReal.tsum_mul_left]
  refine ENNReal.tsum_le_tsum fun x => ?_
  split
  · exact h i x
  · exact bot_le

lemma thin {u : I → ℝ} (hx : Slender r (fun i => ell (u i)) n X) :
    ThinSeq r u n X := by
  obtain ⟨M,hM,d,hd,hx⟩ := hx
  constructor
  · have ha : ExpLin (fun i => ell (u i)) (fun i => Real.exp (M*(1+|ell (u i)|))) :=
      Lin.exp (by growth_bound)
    obtain ⟨P,hP⟩ := ha.poly_ell
    refine ⟨P*(1+Growth.id),fun i h hh => (hx i h hh).trans
      (ENNReal.ofReal_le_ofReal ?_)⟩
    simp
    gcongr
    · refine (Real.exp_le_exp.mpr (sub_le_self _ (by positivity))).trans
        ((le_abs_self _).trans ((hP i).trans (P.mono (by simpa))))
    · exact le_max_of_le_right (by simp)
  · refine ⟨Growth.const ((M+1)/d) * (1+Growth.id),
      fun i h t hh ht hi => (hx i h hh).trans (ENNReal.ofReal_le_ofReal ?_)⟩
    simp [max_eq_right (by positivity : 0 ≤ |u i| + ell h + t)] at hi
    rw [abs_of_nonneg (by positivity), div_mul_eq_mul_div, div_lt_iff₀ hd] at hi
    rw [show 1+h = Real.exp (ell h) by rw [exp_ell,abs_of_nonneg hh],
      ← Real.exp_add, Real.exp_le_exp,abs_of_nonneg (by positivity)]
    have : 1 + ell (u i) ≤ 1 + (|u i| + ell h + t) := by
      linarith [ell_le (u i),ell_nonneg h]
    linarith [mul_le_mul_of_nonneg_left this hM.le, abs_nonneg (u i)]

/-- Exponential decay winning against polynomial factors. -/
lemma thin_log (hx : Slender r (fun i => ell (n i)) n X) : ThinSeq r 0 n X :=
  thin (absorb (by simpa))


/-- It suffices to bound with an arbitrary exponential-linear coefficient. -/
lemma of_bound {k : I → ℝ} {δ : ℝ} (hk : ExpLin v k) (hd : 0 < δ)
    (b : ∀ i h, 0 ≤ h → radiusRank r (X i) h ≤ ENNReal.ofReal
      (k i * Real.exp (-δ * |n i|) * (1+h))) :
    Slender r v n X := by
  obtain ⟨C,hC,h⟩ := hk.bound
  refine ⟨C+1,by positivity,δ,hd,fun i a ha =>
    (b i a ha).trans (ENNReal.ofReal_le_ofReal ?_)⟩
  rw [sub_eq_add_neg,Real.exp_add,← neg_mul]
  gcongr
  exact (le_abs_self _).trans ((h i).trans (by gcongr; linarith))

lemma bound (hx : Slender r v n X) :
    ∃ k : I → ℝ, (∀ i, 0 < k i) ∧ ExpLin v k ∧
      ∃ δ > 0, ∀ i h, 0 ≤ h → radiusRank r (X i) h ≤ ENNReal.ofReal
        (k i * Real.exp (-δ * |n i|) * (1+h)) := by
  obtain ⟨M,hM,d,hd,b⟩ := hx
  exact ⟨_, fun _ => Real.exp_pos _, (((Lin.const v 1).add (Lin.refl _).abs).const_mul M).exp,
    d,hd,fun i h hh => by rw [← Real.exp_add,neg_mul]; exact b i h hh⟩

/-- One may add a copy of an exponentially bounded prefix for free. -/
lemma add_prefix (hx : Slender r v n X)
    {w : I → ℝ} (hw : ExpLin v w)
    (h : ∀ i b, 0 ≤ b → radiusRank s (Z i) b ≤
      radiusRank r (X i) (w i) + radiusRank r (X i) b) :
    Slender s v n Z := by
  obtain ⟨k,p,hk,d,hd,hx⟩ := hx.bound
  refine of_bound (hk.mul ((ExpLin.const _ 2).add hw.abs)) hd ?_
  intro i b hb
  refine (h i b hb).trans ((add_le_add
    ((radiusRank_mono r _ (le_abs_self _)).trans (hx i _ (abs_nonneg _)))
    (hx i _ hb)).trans ?_)
  have hp := p i
  rw [← ENNReal.ofReal_add (by positivity) (by positivity), ← mul_add, mul_right_comm
    (k i) (2+|w i|), mul_assoc (_ * _) (2 + _)]
  exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left
    (by nlinarith [abs_nonneg (w i)]) (by positivity))

lemma map (hx : Slender r v n X) (f : D → E)
    (h : ∀ i x, s (f ((X i).obj x)) ≤ r ((X i).obj x)) :
    Slender s v n (fun i => (X i).map f) :=
  hx.of_le fun i _ _ => radiusRank_map_le _ _ _ _ _ (h i)

lemma sigma_rank {A : Type} [Fintype A] (U : A → DSeq D) (b : ℝ) :
    radiusRank r (.sigma U) b = ∑ a, radiusRank r (U a) b :=
  (ENNReal.tsum_sigma (fun a x =>
    if |((U a).d x : ℝ)| ≤ b then r ((U a).obj x) else 0)).trans (tsum_fintype _)

lemma sigma {A : I → Type} [∀ i, Finite (A i)]
    (hc : ExpLin v (fun i => Nat.card (A i)))
    {U : ∀ i, A i → DSeq D}
    (hu : Slender r (v ∘ Sigma.fst) (n ∘ Sigma.fst)
      (fun j : Sigma A => U j.1 j.2)) :
    Slender r v n (fun i => .sigma (U i)) := by
  obtain ⟨M,_,d,hd,h⟩ := hu
  refine of_bound (hc.mul
    ((((Lin.const v 1).add (Lin.refl _).abs).const_mul M).exp)) hd ?_
  intro i b hb
  let := Fintype.ofFinite (A i)
  rw [sigma_rank,mul_assoc (_ * _) _ _,mul_assoc (↑(Nat.card _):ℝ),
    ENNReal.ofReal_mul (by positivity),ENNReal.ofReal_natCast,
    Nat.card_eq_fintype_card, ← nsmul_eq_mul]
  exact Finset.sum_le_card_nsmul _ _ _ fun x _ => by
    rw [← mul_assoc,← Real.exp_add,neg_mul]
    exact h ⟨i,x⟩ b hb

end Slender
end BSD.Depth

end OAI.NumberTheory.BirchSwinnertonDyer
