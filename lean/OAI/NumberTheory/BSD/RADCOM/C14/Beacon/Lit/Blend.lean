module
public import OAI.NumberTheory.BSD.RADCOM.C14.NFlag.Action
public import OAI.NumberTheory.BSD.RADCOM.C14.Sector.Generic
import OAI.NumberTheory.BSD.RADCOM.C14.NFlag.Layer

/-!
Compare a flag to a sector average by layer integrals. We use only
the cuts of the sector sum; no need to prove it forms a flag here.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.C14.Beacon.Blend
open Coh Sheet NFlag OAI.NumberTheory.HeckeWeil.AR MeasureTheory

variable {W : Coh} [W.Metric] {A : W.C.Ob}
variable {ι : Type} [Fintype ι]

/-- Domination of sector sums. -/
structure Below (A : W.C.Ob) (Z : Sector W ι) (x : ι → W.G.Back.NFlag)
    (y : W.G.Back.NFlag) : Prop where
  pos : 0 < W.r A
  even : Z.Even
  host (i) : (x i).host = W.H A
  mean (i) : (x i).mean = 0
  total : y.host = W.H (A * Z.E)
  le (t) : Z.sum (fun i => (x i).cut t) ≤ y.cut t

private def Integral (f : ℝ → ℝ) (c : ℝ) : Prop := Integrable f ∧ (∫ t, f t) = c

variable {f g : ℝ → ℝ} {a b : ℝ}

private lemma Integral.sub (h : Integral f a) (h' : Integral g b) : Integral (fun t => f t - g t) (a-b) :=
  ⟨h.1.sub h'.1, by rw [integral_sub h.1 h'.1,h.2,h'.2]⟩

private lemma Integral.mul (h : Integral f a) (c : ℝ) : Integral (fun t => f t * c) (a*c) :=
  ⟨h.1.mul_const _, by rw [integral_mul_const,h.2]⟩

private lemma Integral.sum {f : ι → ℝ → ℝ} {a : ι → ℝ} (h : ∀ i, Integral (f i) (a i)) :
    Integral (fun t => ∑ i, f i t) (∑ i, a i) :=
  ⟨integrable_finsetSum _ fun i _ => (h i).1, by
    rw [integral_finsetSum _ (fun i _ => (h i).1)]
    exact Finset.sum_congr rfl (fun i _ => (h i).2)⟩

private lemma Integral.error (h : Integral f a) (h' : Integral g b)
    (hle : ∀ t, |f t| ≤ g t) : |a| ≤ b := by
  rw [← h.2,← h'.2]
  exact abs_integral_le_integral_abs.trans (integral_mono h.1.abs h'.1 hle)

section

variable {C : Sheet} [C.Length] [C.Complete]

private def offset (X : C.Ob) (t : ℝ) : ℝ := if t ≤ 0 then X.rk else 0

private lemma meanInt {X : C.Ob} {x : C.NFlag} (hx : x.host = X) (h : 0 < X.rk) :
    Integral (fun t => len (x.cut t) - offset X t) (X.rk * x.mean) := by
  have he := pair_layer_diff hx (host_anchor X 0) le_rfl
  rw [pair_full hx, pair_full (host_anchor X 0), mean_anchor h, sub_zero] at he
  have hf {y : C.NFlag} (hy : y.host = X) (t : ℝ) : y.cut t ⊓ X.full = y.cut t :=
    inf_of_le_left (by wt)
  have ha (t) : len ((X.anchor 0).cut t) = offset X t := by
    rw [NFlag.cut_anchor,offset]
    split_ifs
    · rfl
    · exact Cut.len_bot
  simp_rw [hf hx,hf (host_anchor X 0),ha] at he
  exact he

private lemma motionInt {X : C.Ob} {x : C.NFlag} (hx : x.host = X)
    {f : C.Arr} (hf : f :ₒ X ⟶ X) (hi : f.Iso) :
    Integral (fun t => dist (x.cut t) (f.map (x.cut t))) (X.rk * x.d₁ (f.act x)) := by
  have hx' : (f.act x).host = X := by wt
  have he : Integral (fun t => dist (x.cut t) ((f.act x).cut t)) (X.rk * x.d₁ (f.act x)) :=
    ⟨integrable_dist (hx.trans hx'.symm), integral_dist hx hx'⟩
  simpa only [hi.cut_act (by wt : x.host = f.src)] using he

end

namespace Below
variable [BackAPI] [W.Strict] {Z : Sector W ι} {x : ι → W.G.Back.NFlag}
  {y : W.G.Back.NFlag} (h : Below A Z x y)
include h

omit [BackAPI] in
private lemma positive : 0 < W.r (A * Z.E) := by
  rw [r_mul]
  exact mul_pos h.pos h.even.pos

omit [W.Strict] in
private lemma weight (q : ℝ) :
    ∑ i, q * len (Z.part i) = q * W.r Z.E := by
  rw [← Finset.mul_sum, ← rk_H, h.even.direct.rk_eq]

omit [BackAPI] [W.Strict] in
private lemma valid (i : ι) (t : ℝ) : (x i).cut t ≤ (W.H A).full := by
  rw [← h.host i]
  wt

private lemma avgInt :
    Integral (fun t => len (Z.sum (fun i => (x i).cut t)) - offset (W.H (A * Z.E)) t) 0 := by
  have hr : 0 < (W.H A).rk := by rw [rk_H]; exact h.pos
  have hp := Integral.sum (fun i => (meanInt (h.host i) hr).mul (len (Z.part i)))
  have oe (t) : offset (W.H A) t * W.r Z.E = offset (W.H (A * Z.E)) t := by
    unfold offset
    split_ifs <;> simp
  simpa only [h.mean, mul_zero, zero_mul, Finset.sum_const_zero,
    sub_mul, Finset.sum_sub_distrib, h.weight, oe,
    h.even.len_sum (fun i => h.valid i _)] using hp

private lemma defectInt :
    Integral (fun t => len (y.cut t) - len (Z.sum (fun i => (x i).cut t)))
      (W.r (A * Z.E) * y.mean) := by
  have hr : 0 < (W.H (A * Z.E)).rk := by rw [rk_H]; exact h.positive
  simpa only [rk_H, sub_sub_sub_cancel_right, sub_zero] using (meanInt h.total hr).sub h.avgInt

private lemma movingInt
    {f : W.G.Back.Arr} (hf : f :ₒ W.H A ⟶ W.H A) (hi : f.Iso)
    {m : ℝ} (hm : ∀ i, (x i).d₁ (f.act (x i)) = m) :
    Integral
      (fun t =>
        let z := Z.sum (fun i => (x i).cut t)
        dist z ((f * (W.H Z.E).id).map z))
      (W.r (A * Z.E) * m) := by
  have hx (i t) : (x i).cut t ≤ f.src.full := by rw [hf.src]; exact h.valid i t
  have hfx (i t) : f.map ((x i).cut t) ≤ (W.H A).full := by rw [← hf.tgt]; wt
  have hp := Integral.sum (fun i => (motionInt (h.host i) hf hi).mul (len (Z.part i)))
  simp only [hm, rk_H,h.weight] at hp
  dsimp only
  simp_rw [h.even.map_sum (fun i => hx i _), Cut.dist_eq,
    h.even.d1_sum (fun i => h.valid i _) (fun i => hfx i _)]
  rw [r_mul, mul_right_comm]
  exact hp

omit h [BackAPI] in
private lemma error {C : Sheet} [C.Length] (f : C.Arr) {u v : C.Cut} (h : u ≤ v) :
    |dist u (f.map u) - dist v (f.map v)| ≤ (len v - len u) * 2 := by
  have : dist u v = len v - len u := by simp [Cut.dist_eq,d1,OAI.NumberTheory.HeckeWeil.AR.gap,h]
  calc
    _ ≤ dist u v + dist (f.map u) (f.map v) := by
      exact (abs_sub_le _ (dist v (f.map u)) _).trans (add_le_add (abs_dist_sub_le ..)
        (by rw [dist_comm v, dist_comm v]; exact abs_dist_sub_le ..))
    _ ≤ _ := by linarith [f.dist_map_le u v]

lemma motion
    {f : W.G.Back.Arr} (hf : f :ₒ W.H A ⟶ W.H A) (hi : f.Iso)
    {m : ℝ} (hm : ∀ i, (x i).d₁ (f.act (x i)) = m) :
    |m - y.d₁ ((f * (W.H Z.E).id).act y)| ≤ y.mean * 2 := by
  have ht : f * (W.H Z.E).id :ₒ W.H (A * Z.E) ⟶ W.H (A * Z.E) := by wt
  have hp := motionInt h.total ht (by wt)
  rw [rk_H] at hp
  apply le_of_mul_le_mul_left _ h.positive
  rw [← mul_assoc, ← abs_of_pos h.positive, ← abs_mul, abs_of_pos h.positive, mul_sub]
  exact ((h.movingInt hf hi hm).sub hp).error (h.defectInt.mul 2) (fun t => error _ (h.le t))

omit h [BackAPI] in
private lemma strip {f : ℝ → ℝ} {a b s r : ℝ} (hf : Integral f a)
    (h : ∀ t, 0 ≤ f t) (hr : 0 < r) (hb : ∀ t ∈ Set.Ioc (s-r) s, b ≤ f t) :
    b ≤ a / r := by
  rw [le_div_iff₀ hr, ← hf.2]
  calc
    _ = ∫ _ in Set.Ioc (s-r) s, b := by
      simp [Real.volume_real_Ioc_of_le (show s-r ≤ s by linarith), mul_comm]
    _ ≤ ∫ t in Set.Ioc (s-r) s, f t :=
      setIntegral_mono_on (integrableOn_const (by simp)) hf.1.integrableOn measurableSet_Ioc hb
    _ ≤ _ := setIntegral_le_integral hf.1 (Filter.Eventually.of_forall h)

lemma bound {s r θ : ℝ} (hr : 0 < r)
    (hb : ∀ i, len ((x i).cut (s-r)) / W.r A ≤ θ) :
    len (y.cut s) ≤ W.r (A * Z.E) * (θ + y.mean / r) := by
  rw [mul_add, ← mul_div_assoc, ← sub_le_iff_le_add']
  refine strip (s := s) h.defectInt
    (fun t => sub_nonneg.mpr (len_mono (h.le t))) hr (fun t ht => ?_)
  apply sub_le_sub (len_mono (y.anti ht.2))
  rw [h.even.len_sum (fun i => h.valid i _), r_mul, mul_right_comm, ← h.weight]
  apply Finset.sum_le_sum
  intro i _
  apply mul_le_mul_of_nonneg_right _ (Cut.len_nonneg _)
  rw [mul_comm]
  exact (len_mono ((x i).anti ht.1.le)).trans ((div_le_iff₀ h.pos).mp (hb i))

end Below
end OAI.NumberTheory.BSD.RADCOM.C14.Beacon.Blend
