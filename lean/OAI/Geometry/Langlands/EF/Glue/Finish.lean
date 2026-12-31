module

public import OAI.Geometry.Langlands.EF.Glue.Blemish
public import OAI.Geometry.Langlands.EF.Glue.Coeff
public import OAI.Geometry.Langlands.EF.Glue.Align
import OAI.Geometry.Langlands.EF.Glue.Cancel
import OAI.Geometry.Langlands.EF.PrecisionLemmas
import OAI.Geometry.Langlands.EF.XorOps

/-!
# Violation at one scale
-/

@[expose] public section

noncomputable section

namespace OAI.Geometry.Langlands.EF.Glue

def cap (s : Scale) (c : ℕ) : ℕ := (c+8+3) * s.e

abbrev TripleIndex (s : Scale) := State s × Query s × Dial s
abbrev DoubleIndex (s : Scale) := State s × s.Cost

structure Bounds (s : Scale) (k c m : ℕ) : Prop where
  growth : c+40 ≤ s.e
  triple : width (TripleIndex s) ≤ shyness s m
  double : width (DoubleIndex s) ≤ s.e
  cost : width s.Cost ≤ s.e
  payload : width (Payload s) ≤ s.tiny 3 / s.H
  divides : s.T ^ 20 ∣ width (Payload s)
  exterior : width (Exterior s k) ≤ s.e * s.t^20 / s.H
  input : inputVol s k ≤ s.e * s.t^20 / s.H
  compile : compileVol s ≤ s.tiny 7
  rule : ruleVol s ≤ s.tiny 6

variable {s : Scale} {k c m : ℕ} {δ : ℝ} {β : Type} [Bits β]
  {l : Layout s k} {w : Shell s k β} {o : Shrink.Output s} {u : Board s}
  {f : Coeff s} {t : Tag.Output s k β} {d : Code s}

private theorem tiny_le (s : Scale) (i : ℕ) : s.tiny i ≤ s.e := by
  rw [s.tiny_eq]; exact Nat.div_le_self ..

private theorem count {α : Type} [Bits α] {n : ℕ} (h : width α ≤ n) :
    Nat.card α ≤ 2^n := by
  rw [Bits.card]; exact Nat.pow_le_pow_right (by decide) h

private theorem cap_le (hb : Bounds s k c m) : cap s c ≤ s.e^2 := by
  rw [sq]
  exact Nat.mul_le_mul_right _ ((Nat.add_le_add_left (show 8+3 ≤ 40 by decide) c).trans hb.growth)

private theorem tame_C (hb : Bounds s k c m) (hf : Assembled l w o m (cap s c) f)
    (q : Query s) (a : Dial s) :
    Tame (↑(cap s c) + s.e + s.e) (C f q a) := by
  refine Tame.finsum (fun j => ?_) _ (count hb.cost)
  by_cases h : f (q,a,j) = 0
  · rw [h, Int.cast_zero, mul_zero]
    exact .zero _
  exact (Tame.pow_two (by have := (hf.support _ _ _ h).2; rw [abs_le]; omega)).mul
    ((tame_tv hf.tv _).mono (Int.ofNat_le.mpr (tiny_le ..)))

private theorem legal_C (hf : Assembled l w o m (cap s c) f)
    (q : Query s) (a : Dial s) (h : C f q a ≠ 0) : w.Legal m a := by
  obtain ⟨j, hj⟩ := FS.exists_ne_of_sum_ne h
  exact (hf.support q a j (by intro he; simp [he] at hj)).1

private theorem price_bound (hp : 8*(k:ℝ) ≤ δ * 2^m) :
    (2*(k:ℝ)-δ)*s.e + 2*k*shyness s m + 2*k*shyness s m ≤
      (2*(k:ℝ)-δ/2)*s.e := by
  have h : (shyness s m : ℝ) * 2^m ≤ s.e := by
    exact_mod_cast Nat.div_mul_le_self s.e (2^m)
  have hd : 0 ≤ δ := nonneg_of_mul_nonneg_left (le_trans (by positivity) hp) (by positivity)
  linarith only [mul_le_mul_of_nonneg_right hp (Nat.cast_nonneg (shyness s m)),
    mul_le_mul_of_nonneg_left h hd]

private theorem height_bound (hb : Bounds s k c m) :
    (s.e : ℤ)^2 + shyness s m + (↑(cap s c) + s.e + s.e + s.e) + shyness s m ≤
      (s.e : ℤ)^3 := by
  have hc : (cap s c : ℤ) ≤ (s.e : ℤ)^2 := by exact_mod_cast cap_le hb
  have he : 4 ≤ (s.e : ℤ) := by have := hb.growth; omega
  have hs : (shyness s m : ℤ) ≤ s.e := Int.ofNat_le.mpr (Nat.div_le_self ..)
  linarith only [hc, he, hs, mul_le_mul_of_nonneg_right he (Int.natCast_nonneg s.e),
    mul_le_mul_of_nonneg_right he (sq_nonneg (s.e : ℤ))]

private theorem tag_bound (hb : Bounds s k c m) :
    (c:ℤ)*s.e + 1 ≤
      ↑(2*c+40 : ℕ)*s.e - shyness s m - (↑(cap s c) + s.e + s.e + s.e) - shyness s m := by
  have he : 4 ≤ (s.e : ℤ) := by have := hb.growth; omega
  have hs : (shyness s m : ℤ) ≤ s.e := Int.ofNat_le.mpr (Nat.div_le_self ..)
  unfold cap
  push_cast
  linarith only [he, hs]

private theorem shrink_bound (hb : Bounds s k c m) :
    (c:ℤ)*s.e + 1 ≤ ↑((c+8)*s.e : ℕ) - s.e - s.e := by
  have he : 4 ≤ (s.e : ℤ) := by have := hb.growth; omega
  push_cast
  linarith only [he]

private theorem diagonal (hb : Bounds s k c m) (hp : 8*(k:ℝ) ≤ δ * 2^m)
    (ht : Tag.Err s k ((2*(k:ℝ)-δ)*s.e) ((s.e:ℤ)^2) (↑(2*c+40 : ℕ)*s.e) (miss w t))
    (hf : Assembled l w o m (cap s c) f)
    (hd : Aligned u d f t.coeff)
    (hn : ∀ j x, Noise ↑((c+8)*s.e : ℕ)
      (wt j * N w t.body u x - o.eval j (l.pins x))) :
    Flaw ((2*(k:ℝ)-δ/2)*s.e) ((s.e:ℤ)^3) ((c:ℤ)*s.e) (@frameTarget s k) := by
  let left (i : TripleIndex s) (r : Frame s k) :=
    blemish w t d i.2.2 i.1 r * (C f i.2.1 i.2.2 * U u d i.2.1 i.1)
  let right (i : DoubleIndex s) (r : Frame s k) :=
    (wt i.2 * N w t.body u (port r d i.1) - G l o r d i.2 i.1) * U u d (regular i.2) i.1
  have eq : @frameTarget s k = fun r => (∑ᶠ i, left i r) + ∑ᶠ i, right i r := by
    funext r
    rw [FS.sum_prod_type, FS.sum_prod_type (κ := s.Cost)]
    simp only [FS.sum_prod_type (ι := Query s) (κ := Dial s)]
    exact cancel queryId regular wt _ (fun p => N w t.body u (port r d p)) (C f)
      (B t.coeff) (U u d) (H w r d) (T w t.body r d) (G l o r d)
      hd.unit hd.regulars (hf.decomp r d) (con w _ _ _ _)
  rw [eq, ← add_sub_cancel_right ((c:ℤ)*s.e) 1]
  refine Flaw.add_noise (Flaw.mono (Flaw.sum (count hb.triple) ?_)
    (price_bound hp) (height_bound hb) (tag_bound hb)) ?_
  · rintro ⟨p,q,a⟩
    dsimp only [left]
    by_cases h : C f q a = 0
    · simp only [h, zero_mul, mul_zero]
      exact Flaw.zero
    exact (blemish_flaw w t d a p ht (legal_C hf q a h)).mul
      ((tame_C hb hf q a).mul (hd.small q p))
  · intro r
    refine Noise.mono (Noise.finsum ?_ _ (count hb.double)) (shrink_bound hb)
    rintro ⟨p,j⟩
    exact (hn j (port r d p)).mul (hd.small _ _)

theorem finish (hb : Bounds s k c m) (hp : 8*(k:ℝ) ≤ δ * 2^m)
    (ha : Assembly.At s k m)
    (ht : Tag.At s k δ (2*c+40))
    (hs : Shrink.At s (c+8) (m+8))
    (hu : BoardGood u) (comb : Combine s) (z : s.Cost) (hz : s.exp z = 0) :
    Flaw ((2*(k:ℝ)-δ/2)*s.e) ((s.e:ℤ)^3) ((c:ℤ)*s.e) (@frameTarget s k) := by
  obtain ⟨l, approx⟩ := hs _ hb.exterior
  obtain ⟨β, _, w, hw⟩ := ha _ hb.payload hb.divides l
  obtain ⟨t, gt, he⟩ := ht β w.small w.R w.tags
  obtain ⟨o, go, hn⟩ := approx _ ((xv_N w t.body u gt.xv hu.xv).mono hb.input)
  obtain ⟨f, hf⟩ := assemble hw go hb.compile z hz
  obtain ⟨d, hd⟩ := align comb hb.rule (tiny_le ..) hu hf.tv
    (fun q a j h => (hf.support q a j h).2.trans (cap_le hb)) gt.tv gt.support
  exact diagonal hb hp he hf hd hn

end OAI.Geometry.Langlands.EF.Glue
