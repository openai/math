module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Realization.Sweep
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.TidyDial

/-!
# Splitting a swing

An operator charged at a saving in finite background gives two additive
halves of scalar cropping: a swing at that reduced charge and a complementary
swing without saving.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Odd

open _root_.OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory P2 P4 Log SharedCat BSD.Bound Pole

variable (R : Realization) [R.World]

structure Tone (x : ℝ) where
  n : ℕ
  h : ℝ
  nn : 0 ≤ h
  save : Pole
  saving : 0 ≤ save
  top : R.Operator (realAxis x)
  admits : top.Admits (h • H - save)

namespace Tone
variable {R} {x : ℝ} (f : Tone R x)

abbrev base := f.h • H

abbrev fee := f.base - f.save

lemma base_nonneg : 0 ≤ f.base := smul_nonneg f.nn H_nonneg

lemma fee_le : f.fee ≤ f.base := sub_le_self _ f.saving

def rest := f.n - f.top

def crest : R.OSat (realAxis x) f.fee := f.admits.choose

@[simp] lemma crest_motion : f.crest.motion = f.top := f.admits.choose_spec

def trough : R.OSat (realAxis x) f.base :=
  f.n • (Sat.id _).relax f.base_nonneg - f.crest.relax f.fee_le

@[simp] lemma trough_motion : f.trough.motion = f.rest := by
  simp [trough, rest]

variable (P : Primary)

def high (s t s' t' : ℝ) := R.swing x P.obj.ι s t s' t' f.crest

def low (s t s' t' : ℝ) := R.swing x P.obj.ι s t s' t' f.trough

variable {s t s' t' : ℝ}

lemma high_over {S : Set ℝ} (h : x ∈ S) :
    (f.high P s t s' t').over (R.live S) :=
  R.swing_over _ h

lemma low_over {S : Set ℝ} (h : x ∈ S) :
    (f.low P s t s' t').over (R.live S) :=
  R.swing_over _ h

lemma can (hs : s' ≤ s-f.h) (ht : t' ≤ t-f.h) : f.base.CanSwing s t s' t' :=
  .arch (by linarith) (by linarith)

lemma recombine (hs : s' ≤ s-f.h) (ht : t' ≤ t-f.h) :
    f.low P s t s' t' + f.high P s t s' t' = f.n • R.cropL x P.obj.ι s t s' t' := by
  rw [low, high, trough, map_sub, map_nsmul, R.swing_relax _ _ (f.can hs ht),
    R.swing_relax _ _ (f.can hs ht), sub_add_cancel,
    R.swing_id (by linarith [f.nn] : s' ≤ s)]

@[reassoc]
lemma crop_high {u v} (hs : s' ≤ s-f.h) (ht : t' ≤ t-f.h) (hu : s ≤ u) (hv : t ≤ v) :
    R.cropL x P.obj.ι u v s t ≫ f.high P s t s' t' = f.high P u v s' t' :=
  R.cropL_swing _ hu hv ((f.can hs ht).mono f.fee_le)

@[reassoc]
lemma high_crop {u v} (hs : s' ≤ s-f.h) (ht : t' ≤ t-f.h) (hu : u ≤ s') (hv : v ≤ t') :
    f.high P s t s' t' ≫ R.cropL x P.obj.ι s' t' u v = f.high P s t u v :=
  R.swing_cropL _ ((f.can hs ht).mono f.fee_le) hu hv

@[reassoc]
lemma crop_low {u v} (hs : s' ≤ s-f.h) (ht : t' ≤ t-f.h) (hu : s ≤ u) (hv : t ≤ v) :
    R.cropL x P.obj.ι u v s t ≫ f.low P s t s' t' = f.low P u v s' t' :=
  R.cropL_swing _ hu hv (f.can hs ht)

@[reassoc]
lemma low_crop {u v} (hs : s' ≤ s-f.h) (ht : t' ≤ t-f.h) (hu : u ≤ s') (hv : v ≤ t') :
    f.low P s t s' t' ≫ R.cropL x P.obj.ι s' t' u v = f.low P s t u v :=
  R.swing_cropL _ (f.can hs ht) hu hv

lemma depth {b b' : Backdrop} {d : Pole} (k : b.pole - d ≤ b'.pole)
    (hs : s' ≤ s - f.h) : b.atDepth s + (f.base - d) ≤ b'.atDepth s' := by
  have r : s' • H ≤ (s-f.h) • H := smul_le_smul_of_nonneg_right hs H_nonneg
  refine le_trans ?_ (sub_le_sub k r)
  rw [sub_smul]
  change _ - s • H + (_ - _) ≤ _
  unfold base
  exact le_of_eq (by abel)

lemma high_sheet {b b' : Backdrop} {a a' : ℝ} (lo : P.obj.DRWeights 0 1)
    (ha : 0 < a) (ha' : 0 < a')
    (w : s ≤ b.mass) (w' : s' ≤ b'.mass)
    (hs : s' ≤ s-f.h) (ht : t' ≤ t-f.h)
    (pin : b.pole - f.save ≤ b'.pole)
    (p : Nat.Primes) (n : ℕ)
    (gap : ∀ h : a' < a,
      (R.ops (realAxis x)).Plays (PGood p) f.top ⟨(a',a), h.le⟩ 0) :
    (R.sheet x P b a s t p n).push ((R.eye p n).map (f.high P s t s' t')) ≤
      R.sheet x P b' a' s' t' p n := by
  refine R.swing_sheet_low _ _ _ _ _ lo ha ha' w w' ?_ ((f.can hs ht).mono f.fee_le).right
    (by simpa using gap)
  exact f.depth pin hs

lemma low_sheet {b b' : Backdrop} {a a' : ℝ} (lo : P.obj.DRWeights 0 1)
    (ha : 0 < a) (ha' : 0 < a')
    (w : s ≤ b.mass) (w' : s' ≤ b'.mass)
    (hs : s' ≤ s-f.h) (ht : t' ≤ t-f.h)
    (pin : b.pole ≤ b'.pole)
    (p : Nat.Primes) (n : ℕ)
    (gap : ∀ h : a' < a,
      (R.ops (realAxis x)).Plays (PGood p) f.rest ⟨(a',a), h.le⟩ 0) :
    (R.sheet x P b a s t p n).push ((R.eye p n).map (f.low P s t s' t')) ≤
      R.sheet x P b' a' s' t' p n := by
  refine R.swing_sheet_low _ _ _ _ _ lo ha ha' w w' ?_ (f.can hs ht).right
    (by simpa using gap)
  simpa using f.depth (show b.pole - 0 ≤ b'.pole by simpa) hs

end Tone
namespace Tone

variable {R} {I : Type} {x : I → ℝ}

structure Budgeted (b : Budget I) (f : ∀ i, Tone R (x i)) : Prop where
  weight : ScaledModerate b.v b.T (fun i => (f i).n)
  shift : ScaledModerate b.v b.T (fun i => (f i).h)
  top : TidyMotion R.plot b (fun i => (f i).top)

namespace Budgeted

variable {b : Budget I} {f : ∀ i, Tone R (x i)} (h : Budgeted b f)
include h

lemma pull {J : Type} (r : J → I) : Budgeted (b.comp r) (fun j => f (r j)) :=
  ⟨h.weight.comp r,h.shift.comp r,h.top.pull r⟩

lemma ok : WidthOK b (fun i => (f i).base) :=
  .of_bound h.shift (by intro i; change Pole.width _ ≤ _; simp [base])

lemma crest : TidySat R.plot b (fun i => (f i).crest) :=
  h.top.toSat (R.tidy_sWire ..) (h.ok.of_le (fun i => (f i).fee_le)) (fun i => (f i).crest_motion)

lemma trough : TidySat R.plot b (fun i => (f i).trough) :=
  ((TidyMotion.natCast (R.tidy_sWire ..) h.weight).sub h.top).toSat
    (R.tidy_sWire ..) h.ok (fun i => (f i).trough_motion)

variable (P : Primary)
    {s t u v : I → ℝ}
    (sw : ScaledModerate b.v b.T (fun i => (t i - s i)⁺))
    (tw : ScaledModerate b.v b.T (fun i => (v i - u i)⁺))
    (le₁ : ∀ i, u i ≤ s i - (f i).h)
    (le₂ : ∀ i, v i ≤ t i - (f i).h)

include sw tw le₁ le₂

lemma high :
    R.plot.Good b (fun i => ((f i).high P (s i) (t i) (u i) (v i)).matrix) :=
  R.good_swing (Budget.room ..) sw tw h.crest
    (fun i => ((f i).can (le₁ i) (le₂ i)).mono (f i).fee_le)

lemma low :
    R.plot.Good b (fun i => ((f i).low P (s i) (t i) (u i) (v i)).matrix) :=
  R.good_swing (Budget.room ..) sw tw h.trough
    (fun i => (f i).can (le₁ i) (le₂ i))

end Budgeted
end Tone

namespace Recoup

section
variable (r : Recoup) (x : ℝ) (d : Drop) (t : Thin)

def tone : Tone R x where
  n := (r.refund d.k).n
  h := (r.refund d.k).c * d.a
  nn := mul_nonneg (zero_le_one.trans (r.refund d.k).one_le) d.a_pos.le
  save := d.a • r.F
  saving := smul_nonneg d.a_pos.le r.nonneg
  top := r.highOp d t (R.ops (realAxis x))
  admits := r.high_admits d t (R.costs _)

lemma tone_high (p) :
    (R.ops (realAxis x)).Plays (PGood p) (r.tone R x d t).top (r.high d) 0 :=
  r.high_plays d t (R.costs _)

lemma tone_low (p) :
    (R.ops (realAxis x)).Plays (PGood p) (r.tone R x d t).rest (low d t) 0 :=
  r.low_plays d t (R.costs _) pgood_natCast

end

lemma Budgeted.tone {I : Type} {r : Recoup} {b : Budget I}
    {d : I → Drop} {t : I → Thin} (h : r.Budgeted b d)
    (x : I → ℝ) (ht : ScaledModerate b.v b.T (fun i => (t i).δ⁻¹)) :
    Tone.Budgeted b (fun i => r.tone R (x i) (d i) (t i)) where
  weight := h.n
  shift := h.price.mul h.cutoff
  top := R.tidy_recoup _ h ht

end Recoup
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Odd
