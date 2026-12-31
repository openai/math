module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Pixel.ReceiptProof
public import OAI.NumberTheory.Langlands.BlochKato.TP.Pixel.Toll
public import OAI.NumberTheory.Langlands.BlochKato.TP.Spray

/-!
# Pixel: span duration

P9 TP.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Pixel

set_option linter.unusedSectionVars false

open Real TimeGroup Set Filter _root_.Topology
open scoped NNReal

variable {K : Type} [Group K] [TopologicalSpace K] [GalCompact K] [Stabilizers K]
  [MeasurableSpace K] [BorelSpace K] [SecondCountableTopology K] [HasContact K]

open Studio


open Light

variable {F : Profile K} {p : Seam K} {s t : Pin} {l u h : ℝ} {i j : ℕ}

lemma Span.print (b : Span p l u h) : ∃ F, Print p F ∧ Span F l u h := by
  have c : p.InBox (max (-l) u) := by
    intro z hz
    obtain ⟨x,y⟩ := b.support z (lt_of_le_of_ne' (b.nonneg z) hz)
    exact abs_le.mpr ⟨(neg_le.mp (le_max_left ..)).trans x,y.trans (le_max_right ..)⟩
  exact ⟨_,print_profile _ b.nonneg ⟨_,c⟩, b⟩

private lemma pays_debt {x : PlacePt K} (b : Span F l u h) {d} (p : 0 < d)
    (toll : ∀ y : PinPoint, y.rational = x.rational →
      debt l u h x.rational d ≤ t y) :
    Pays x ((2 : ℝ≥0) • F) (2*d) t
      (((u-l) + 3*(x.rational.period+1))/(3/4)) (1-3/4)⁻¹ := by
  intro a ha
  have pp := x.hasPeriod.nonneg
  have hm := b.height
  have len := sub_nonneg.mpr b.length
  let r := x.rational.period
  let w := u-l+r+1
  have w₀ : 0 ≤ w := by unfold w r; linarith

  apply le_trans _ (toll _ (PlacePt.rational_smul _ _))
  change max (_ * (2 * F a)) (_ / scale a) ≤ 10 * (h*w + d*exp (-l))
  have af : 0 < F a := pos_of_mul_pos_right ha (by simp)
  rw [mul_add (10:ℝ)]
  refine max_le (le_add_of_le_of_nonneg ?_ (by positivity))
    (le_add_of_nonneg_of_le (by positivity) ?_)
  · rw [← mul_assoc]
    convert mul_le_mul
      (show ((u-l)+3*(r+1))/(3/4)*2 ≤ 10*w by unfold w r; linarith)
      (b.upper a) af.le (by positivity) using 1
    ring
  · rw [div_eq_mul_inv _ (scale a), ← mul_assoc, ← mul_assoc]
    have e : (scale a)⁻¹ ≤ exp (-l) := by
      rw [scale, ← exp_neg]
      exact exp_le_exp.mpr (neg_le_neg (b.support _ af).1)
    exact mul_le_mul (mul_le_mul_of_nonneg_right (by norm_num) p.le) e
      (inv_nonneg.mpr (scale_pos a).le) (by positivity)


variable [HaveSpray]

lemma spray_toll (f : Gentle F) (b : Span F l u h)
    (ht : 0 ≤ t) (g : Toll l u h s t) :
    ConeSpray ((2 : ℝ≥0) • F) ((2 : ℝ≥0) • s) t := by
  refine ConeSpray.of_pos ht (fun x p =>
    (HaveSpray.rules x (f.smul 2).continuous p ht).long (η := 3/4)
      (sub_nonneg.mpr b.length) ?_ (by norm_num) (by norm_num) ?_)
  · refine ⟨l,fun a ha => ?_⟩
    rw [add_sub_cancel]
    exact b.support a (pos_of_mul_pos_right ha (by simp))
  · have q : 0 < s x.pinPoint := pos_of_mul_pos_right p (by simp)
    exact pays_debt b q (g x.pinPoint q)

lemma pulse_toll (f : Gentle F) (b : Span F l u h) (hs : 0 ≤ s)
    (ht : 0 ≤ t) (g : Toll l u h s t) (R : Rates K) :
    ∃ r, R.catalog.PulseGuard (F,0)
      (0, Pi.single true (Pole.pin K s)) (0, Pi.single false (Pole.pin K t)) r := by
  refine mist f hs ht (by norm_num) (by norm_num) halves ?_ R
  simpa using spray_toll f b ht g


lemma coupon (f : Gentle F) (b : Span F.dual l u h) (hs : 0 ≤ s)
    (ht : 0 ≤ t) (g : Toll l u h s t) :
    Covered F (Pole.pin K s) (Pole.pin K t) := by
  intro R
  obtain ⟨_,p⟩ := pulse_toll f.dual b hs ht g R
  exact ⟨_,by simpa using Rates.pulse_flip p⟩

lemma erase (ij : i ≠ j) (b : Span p l u h)
    (hs : 0 ≤ s) (ht : 0 ≤ t) (g : Toll l u h s t) :
    Eligible (seam i j p) (mark j (Pole.pin K s)) (mark i (Pole.pin K t)) := by
  obtain ⟨_,f,b⟩ := b.print
  exact ⟨_,_,ij,_,_,_,f.ticket,.right (by simpa),.left (by simpa),
    pulse_toll f.gentle b hs ht g⟩

end OAI.NumberTheory.Langlands.BlochKato.TP.Pixel
