module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Comp.Motif
public import OAI.NumberTheory.Langlands.FundamentalCurve.Comp.Tile
import OAI.NumberTheory.Langlands.FundamentalCurve.Comp.RackPie
import OAI.NumberTheory.Langlands.Union
import OAI.NumberTheory.Langlands.Sb.SbPairTensor

/-! The upper estimate obtained with arbitrarily fine grids. -/

@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands.FundamentalCurve.Comp
open ArithmeticIntersections Arith ArithmeticIntersections.Toric _root_.Finset
open scoped Ac

variable {B : Base} [Coherent B.R] {A U : B.R.Bundle}
  {d : ℕ}

def averageStep (n : ℕ) (f : ℕ → ℝ) := (∑ i ∈ range n, f i)/n

structure Survey (v : Loom A.gen (Fin d)) (m : Motif U (Fin d))
    (e h : ℝ) (n : ℕ) (β : ℝ → ℝ) : Prop where
  woven : m.Woven v
  unit i : v.width i = 1
  pos : 0 < h
  steps : 0 < n
  size (i : ℕ) : i ≤ n → rk (v.base.age (i*h)) = A.rank*i/n
  share (a : Fin d → DyadRoot) (t) :
    Tile.Part U (m.span (Site.ofDyad ∘ a) t) (β t)
  prop t : β t ∈ Set.Icc (0 : ℝ) 1

namespace Survey

def high (e h : ℝ) (i : ℕ) := e+h-i*h
def low (e h : ℝ) (i : ℕ) := e-(i+3)*h

variable {v : Loom A.gen (Fin d)} {m : Motif U (Fin d)}
  {e h : ℝ} {n : ℕ} {β : ℝ → ℝ} (k : Survey v m e h n β)

section
variable (A U) (x : ℕ → A.Cut) (y : ℕ → U.Cut)
private lemma stairs (m : Monotone x) (a : Antitone y) (z : x 0 = ⊥) (n : ℕ) :
    rk (⨆ i<n, (x (i+1)).tensor (y i)) ≤
    ∑ i ∈ range n, (rk (x (i+1))-rk (x i))*rk (y i) := by
  induction n with
  | zero => simp
  | succ n ih =>
    let T := ⨆ i<n, (x (i+1)).tensor (y i)
    let Z := (x (n+1)).tensor (y n)
    have h : (x n).tensor (y n) ≤ T ⊓ Z := by
      refine le_inf ?_ (Sb.tensor_mono (m (Nat.le_succ n)) le_rfl)
      cases n with
      | zero => simp [z]
      | succ n => exact le_iSup₂_of_le n (Nat.lt_succ_self _) (Sb.tensor_mono le_rfl (a (Nat.le_succ n)))
    have j := rk_mono h
    rw [Sb.rk_tensor] at j
    refine le_trans (rk_mono (b:=T ⊔ Z) (iSup₂_le fun i l => ?inc)) ?_
    swap
    · rw [sum_range_succ]
      apply le_trans _ (add_le_add_left ih _)
      linarith only [j,rk_sup_add_rk_inf T Z, show rk Z = _ from Sb.rk_tensor ..]
    case inc =>
      rcases Nat.lt_succ_iff_lt_or_eq.mp l with a|rfl
      · exact (le_iSup₂ (f:=fun i (_:i<n) => (x (i+1)).tensor (y i)) i a).trans le_sup_left
      · exact le_sup_right
end

include k

lemma zero : v.base.age ((0 : ℕ) * h) = ⊥ :=
  (eq_of_le_of_rk_ge bot_le (by rw [k.size _ (Nat.zero_le _)]; simp)).symm

lemma full : v.base.age (n*h) = ⊤ :=
  eq_of_le_of_rk_ge le_top (by
    rw [Sb.rk_top,k.size _ le_rfl,mul_div_cancel_right₀ _ (Nat.cast_ne_zero.mpr k.steps.ne')]
    exact le_refl A.rank)

lemma place {u : ℝ} (z : 0 ≤ u) :
    ∃ i < n, (i:ℝ)*h ≤ u ∧ v.base.age u ≤ v.base.age (((i+1 : ℕ) : ℝ)*h) := by
  let i := ⌊u/h⌋₊
  have l : (i:ℝ)*h ≤ u := (le_div_iff₀ k.pos).mp (Nat.floor_le (div_nonneg z k.pos.le))
  rcases lt_or_ge i n with b|b
  · refine ⟨i,b,l,v.base.mono ?_⟩
    rw [Nat.cast_add,Nat.cast_one]
    exact (div_le_iff₀ k.pos).mp (Nat.lt_floor_add_one _).le
  · refine ⟨n-1, Nat.sub_lt k.steps Nat.zero_lt_one, ?_, ?_⟩
    · exact (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr ((Nat.sub_le _ _).trans b)) k.pos.le).trans l
    · rw [Nat.sub_add_cancel k.steps,k.full]; exact le_top

lemma station (a : Fin d → DyadRoot) {r} (l : r ∈ Set.Icc (0:ℝ) 1) :
    let s := Site.ofDyad ∘ a
    rk (⨆ i<n, (v.foot (((i+1 : ℕ) : ℝ)*h) s (fun _ => r)).tensor
      (m.span s (high e h i))) ≤
    (r^d)*(A.tensor U).rank*averageStep n (β ∘ high e h) := by
  intro s
  have q : v.share (fun _ => r) = r^d := by
    rw [v.share_eq _ (fun i => by rw [k.unit]; exact l)]
    simp [k.unit]
  refine le_trans (stairs A U (fun i => v.foot (i*h) s (fun _ => r))
    (fun i => m.span s (high e h i)) ?_ ?_ ?_ n) ?_
  · exact fun _ _ b => v.foot_mono (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr b) k.pos.le) le_rfl
  · exact fun _ _ b => m.mono_span _ (sub_le_sub le_rfl
      (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr b) k.pos.le))
  · rw [Loom.foot,k.zero,inf_bot_eq]
  · rw [averageStep,sum_div,mul_sum,ext_rank]
    exact sum_le_sum fun i b => by
      rw [v.foot_rank,v.foot_rank,q,k.size _ (mem_range.mp b), k.size _ (mem_range.mp b).le,
        show rk (m.span s _) = _ from k.share a _,Nat.cast_succ,Function.comp_apply]
      exact le_of_eq (by ring)

lemma fine {w : ℝ} (wp : 0 < w)
    (wide : ∀ i, 1 + m.width i/v.base.freq.lo < w) :
    rk (m.cut v e) ≤ w^d*(A.tensor U).rank*averageStep n (β ∘ high e h) := by
  obtain ⟨N,hN⟩ := exists_nat_gt (max w (d*v.base.L*w/h))
  have wN := (max_lt_iff.mp hN).1
  have np : 0 < (N:ℝ) := wp.trans wN
  let r := w / N
  let y := fun _ : Fin d => r
  have yN : N*r = w := mul_div_cancel₀ _ np.ne'
  have cheap : v.tax y ≤ h := by
    simp only [Loom.tax,y,r,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul, ← mul_div_assoc]
    rw [div_le_iff₀ np]
    linarith [(div_lt_iff₀ k.pos).mp (max_lt_iff.mp hN).2]
  let j := (Fin.valEmbedding (n:=N)).trans (Infinite.natEmbedding DyadRoot)
  let a := fun z : Fin d → Fin N => j ∘ z
  let s := fun z => Site.ofDyad ∘ a z
  let W z := ⨆ i<n, (v.foot (((i+1:ℕ):ℝ)*h) (s z) y).tensor (m.span (s z) (high e h i))
  have inc : m.cut v e ≤ ⨆ z, W z := by
    refine k.woven.upper (T:=Site.ofDyad ∘ j) (Site.ofDyad_injective.comp j.injective)
      (fun i => by intro h; cases h) (d:=y) (fun i => ?_) ?_
    · rw [k.unit,Fintype.card_fin,yN]; exact wide i
    intro u hu z t l

    obtain ⟨i,b,u₁,u₂⟩ := k.place hu
    exact le_iSup_of_le z (le_iSup₂_of_le i b (Sb.tensor_mono (inf_le_inf le_rfl u₂)
      (m.mono_span (s z) (show t ≤ high e h i by unfold high; linarith))))
  have ok : r ∈ Set.Icc (0:ℝ) 1 := ⟨(div_pos wp np).le,(div_le_one np).mpr wN.le⟩
  refine (rk_mono inc).trans ((rk_iSup_le_sum W).trans ?_)
  refine le_trans (sum_le_sum fun z _ => k.station (a z) ok) ?_
  rw [sum_const,card_univ,Fintype.card_fun,Fintype.card_fin,Fintype.card_fin,nsmul_eq_mul,
    Nat.cast_pow,←mul_assoc,←mul_assoc,←mul_pow,yN]


end Survey

lemma averageStep_const {n} (p : 0 < n) (c) : averageStep n (fun _ => c) = c := by
  simp [averageStep]
  field_simp

lemma averageStep_le {n} {f g : ℕ → ℝ} (h : ∀ i < n, f i ≤ g i) :
    averageStep n f ≤ averageStep n g :=
  div_le_div_of_nonneg_right (sum_le_sum (fun i b => h i (mem_range.mp b))) (by positivity)

lemma averageStep_drop {n} {f g : ℕ → ℝ} (k : ℕ)
    (u : ∀ i, f i ∈ Set.Icc (0:ℝ) 1) (l : ∀ i, f (k+i) = g i) :
    averageStep n f ≤ averageStep n g + k/n := by
  rw [averageStep,averageStep,←add_div]
  apply div_le_div_of_nonneg_right _ (by positivity)
  refine le_trans (sum_le_sum_of_subset_of_nonneg
    (range_mono (Nat.le_add_left n k)) (fun i _ _ => (u i).1)) ?_
  rw [sum_range_add,add_comm]
  exact add_le_add (sum_le_sum fun i _ => (l i).le)
    ((sum_le_sum fun i _ => (u i).2).trans (by simp))

namespace Survey

lemma excess {v : Loom A.gen (Fin d)} {m : Motif U (Fin d)}
    {e h : ℝ} {n : ℕ} {β : ℝ → ℝ} (k : Survey v m e h n β)
    {w η : ℝ} (wp : 0 < w) (wide : ∀ i, 1 + m.width i/v.base.freq.lo < w)
    (p : 0 ≤ η) (we : w^d ≤ 1+η) :
    rk (m.cut v e) ≤ (A.tensor U).rank*(averageStep n (β ∘ low e h)+ (η + 4/n)) := by
  have z : 0 ≤ averageStep n (β ∘ high e h) :=
    (averageStep_const k.steps 0).ge.trans (averageStep_le fun _ _ => (k.prop _).1)
  have u : averageStep n (β ∘ high e h) ≤ 1 := by
    rw [← averageStep_const k.steps 1]
    exact averageStep_le fun _ _ => (k.prop _).2
  have l : averageStep n (β ∘ high e h) ≤ averageStep n (β ∘ low e h)+4/n := by
    norm_cast
    exact averageStep_drop 4 (fun _ => k.prop _) (fun i => by
      simp only [Function.comp_apply,high,low]; congr 1; push_cast; ring)
  apply le_trans (k.fine wp wide)
  rw [mul_comm (w ^ d), mul_assoc]
  apply mul_le_mul_of_nonneg_left _ ((rk_nonneg (⊤ : (A.tensor U).Cut)).trans (Sb.rk_top _).le)
  linarith only [l,mul_le_mul_of_nonneg_right we z,mul_le_mul_of_nonneg_left u p]

end OAI.NumberTheory.Langlands.FundamentalCurve.Comp.Survey
