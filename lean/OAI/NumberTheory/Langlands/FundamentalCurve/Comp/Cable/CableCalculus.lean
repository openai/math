module

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-! Elementary real-variable lemmas on the half-line. -/

@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands.FundamentalCurve.Comp.Cable
open MeasureTheory Set

def Falling (f : ℝ → ℝ) := AntitoneOn f (Ici 0)
def Area (f F : ℝ → ℝ) : Prop :=
  ∀ ⦃a b⦄, 0 ≤ a → a ≤ b → (b-a)*f b ≤ F b-F a ∧ F b-F a ≤ (b-a)*f a

variable {f g F G : ℝ → ℝ} {a b : ℝ}
lemma Falling.integrable (h : Falling f) (ha : 0 ≤ a) (hab : a ≤ b) :
    IntervalIntegrable f volume a b :=
  (h.mono (show uIcc a b ⊆ Ici 0 by rw [uIcc_of_le hab]; exact fun _ i => ha.trans i.1)).intervalIntegrable

lemma Falling.integral (h : Falling f) : Area f (fun x => ∫ t in 0..x, f t) := by
  intro a b ha hab
  have i := h.integrable ha hab
  dsimp only
  rw [←intervalIntegral.integral_add_adjacent_intervals (h.integrable le_rfl ha) i,
      add_sub_cancel_left]
  constructor
  · simpa using intervalIntegral.integral_mono_on hab (f:=fun _ => f b)
      intervalIntegrable_const i (fun _ j => h (ha.trans j.1) (ha.trans hab) j.2)
  · simpa using intervalIntegral.integral_mono_on hab (g:=fun _ => f a)
      i intervalIntegrable_const (fun _ j => h ha (ha.trans j.1) j.1)

lemma Area.mesh (h : Area f F) {d} (hd : 0 ≤ d) (n : ℕ) :
    F (n*d) - F 0 ≤ ∑ i ∈ Finset.range n, d*f (i*d) ∧
    ∑ i ∈ Finset.range n, d*f (i*d) ≤ F (n*d)-F 0+d*(f 0-f (n*d)) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ,Nat.cast_succ,add_mul,one_mul]
    have r := h (a:=n*d) (by positivity) (le_add_of_nonneg_right hd)
    rw [add_sub_cancel_left] at r
    constructor <;> linarith

lemma dilute {x y K b : ℝ} (hb : 0 ≤ b)
    (h : ∀ (n : ℕ) (d : ℝ), 0 < n → 0 ≤ d → (0 < b → 0 < d) → n*d = b → x ≤ y+d*K) :
    x ≤ y := by
  by_contra! c
  obtain ⟨n,hn⟩ := exists_nat_gt (max (b*K / (x-y)) 0)
  obtain ⟨a,p⟩ := max_lt_iff.mp hn
  specialize h n (b/n) (by exact_mod_cast p) (by positivity)
    (fun t => by positivity) (by field_simp)
  rw [div_lt_iff₀ (sub_pos.mpr c)] at a
  field_simp at h
  linarith
lemma Area.total (h : Area f F) (r : Falling f) (hb : 0 ≤ b) :
    ∫ t in 0..b, f t = F b - F 0 := by
  have aux (X Y) (x : Area f X) (y : Area f Y) : X b - X 0 ≤ Y b - Y 0 :=
    dilute (K:=f 0-f b) hb fun n d _ hd _ e => by
      rw [←e]; exact (x.mesh hd n).1.trans (y.mesh hd n).2
  simpa using le_antisymm (aux _ _ r.integral h) (aux _ _ h r.integral)

/-- Averages detect interleaving on prefixes of left intervals. -/
lemma interlace (hf : Falling f) (hg : Falling g) (le : ∀ x, 0 ≤ x → f x ≤ g x)
    {z} (he : (∫ x in 0..z, g x) ≤ ∫ x in 0..z, f x)
    (ha : 0 ≤ a) (hab : a < b) (hb : b ≤ z) :
    g b ≤ f a := by
  have mono {x y} (p : 0 ≤ x) (q : x ≤ y) :=
    intervalIntegral.integral_mono_on q (hf.integrable p q) (hg.integrable p q)
      (fun u hu => le u (p.trans hu.1))
  have b0 := ha.trans hab.le
  rw [←intervalIntegral.integral_add_adjacent_intervals (hg.integrable le_rfl b0)
        (hg.integrable b0 hb),
      ←intervalIntegral.integral_add_adjacent_intervals (hf.integrable le_rfl b0)
        (hf.integrable b0 hb)] at he
  apply le_of_mul_le_mul_left _ (sub_pos.mpr hab)
  linarith [(hg.integral ha hab.le).1,(hf.integral ha hab.le).2,mono le_rfl ha,mono b0 hb]
lemma propn (h : ∀ x, 0 ≤ x → 0 ≤ f x)
    (s : ∀ x y, 0 ≤ x → 0 ≤ y → f (x+y) = f x + f y) (hb : 0 ≤ b) :
    f b = b * f 1 := by
  have mono {x y} (p : 0 ≤ x) (q : x ≤ y) : f x ≤ f y := by
    have e := s x (y-x) p (sub_nonneg.mpr q)
    rw [add_sub_cancel] at e
    linarith [h (y-x) (sub_nonneg.mpr q)]
  have nat (n : ℕ) {x} (hx : 0 ≤ x) : f (n*x) = n*f x := by
    induction n with
    | zero =>
      simp only [Nat.cast_zero,zero_mul]
      have := s 0 0 le_rfl le_rfl; rw [add_zero] at this; linarith
    | succ n ih =>
      rw [Nat.cast_succ,add_mul,one_mul,s _ _ (by positivity) hx,ih]
      ring
  have on (n : ℕ) : f n = n * f 1 := by simpa using nat n zero_le_one
  have e (n : ℕ) : (n:ℝ) * |f b - b*f 1| ≤ f 1 := by
    have r : 0 ≤ n*b := by positivity
    have a := Nat.floor_le r
    have c : n*b ≤ ↑(⌊(n:ℝ)*b⌋₊+1 : ℕ) := by
      push_cast; exact (Nat.lt_floor_add_one _).le
    have i := mono (by positivity) a
    have j := mono r c
    rw [on,nat n hb] at i j
    push_cast at j c
    rw [←abs_of_nonneg (show 0 ≤ (n:ℝ) by positivity), ←abs_mul]
    apply abs_le.mpr
    constructor <;> linarith [mul_le_mul_of_nonneg_right a (h 1 zero_le_one),
      mul_le_mul_of_nonneg_right c (h 1 zero_le_one)]
  by_contra q
  obtain ⟨n,hn⟩ := exists_nat_gt (f 1 / |f b - b*f 1|)
  exact (e n).not_gt ((div_lt_iff₀ (abs_pos.mpr (sub_ne_zero.mpr q))).mp hn)

end OAI.NumberTheory.Langlands.FundamentalCurve.Comp.Cable
