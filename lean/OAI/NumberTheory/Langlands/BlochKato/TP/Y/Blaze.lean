module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Y.Spire
public import OAI.NumberTheory.Langlands.BlochKato.TP.Shape.Discount
public import OAI.NumberTheory.Langlands.BlochKato.TP.Principle
import OAI.NumberTheory.Langlands.BlochKato.TP.Shape.Discount.DiscountLemmas
import OAI.NumberTheory.Langlands.BlochKato.TP.Budget.GaugeLemmas

/-!
# Igniting a lamp

A passive coupon for the beam vector (already combined with
a putatively low representation) can trigger width separation,
uniformly in extra shifts of the beam.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Y

open ED Cap Shape Bins

variable {R U ι : Type} [CommRing R] [AddCommGroup U] [Lattice U] [Module ℝ U]
  [IsOrderedAddMonoid U] [PosSMulMono ℝ U]
variable {B : Budget R U}

theorem dark_eq (hc : B.Closed) : dark B = B.ear 0 := by
  ext x
  rw [Budget.mem_ear hc]
  simp only [smul_zero, Budget.family_const]
  exact ⟨fun h => ⟨x.val_mem,h⟩, And.right⟩

section
variable [RadAPI] [IsReduced R]
  {E : Point} [Module E.R R] [B.toSpectrum.Resonates E] [B.FiniteLength E]

theorem vision (h : B.Radial E) : Vision B := by
  have van (J : Band) {x y : R} {a : U} {t : ℝ}
      (hx : x ∈ B.box a) (hy : B.Below t y) (z : x*y=0) :
      B.slice J x * y = 0 := by
    rw [Spectrum.slice_apply,sub_mul,h.day.orth hx hy z,h.day.orth hx hy z,sub_zero]
  constructor
  · rintro x y fx fy ⟨a,hx⟩ ⟨b,hy⟩ z
    rw [mul_comm]
    apply van _ hy (B.below_slice ..)
    rw [mul_comm]
    exact van _ hx fy z
  · intro x idem dark low
    rw [dark_eq h.closed] at dark
    have tame : B.Tame x := ⟨0,(Budget.mem_ear h.closed).mp dark⟩
    refine (h.day.gap idem tame Band.high_pos le_rfl ?_).mpr ?_
    · change 2 * ((1:ℝ)/2) ≤ 1; norm_num
    · exact B.slice_zero_of_below low

end

variable [Algebra K0 R] [Quartic] [Package] [Fintype ι]

structure Hearth (M : ℕ) (l : Lamp B ι) (d L a pin : U) (h : ℝ) : Prop where
  base : 0 ≤ d
  aux : 0 ≤ a
  spare : 0 ≤ L
  nice : (unary B (h • pin)).Regular
  high : 1 ≤ h
  debit (r s t : ℝ) : 0 ≤ r → 0 ≤ s → 0 ≤ t →
    l.width ((d + r • L + s • a - t • pin) ⊓ 0) = -t
  shift (i : ι) (r : ℚ) :
    (unary B (h • pin)).Discount d L a 0 (0 : Pulse B (J M)) (l.beam i r)

namespace Hearth

variable {M : ℕ} {l : Lamp B ι} {d L a pin : U} {h : ℝ}
variable [B.Scalar] [NeZero M]

theorem light (hh : Hearth M l d L a pin h)
    {g : ℕ} (s : Shift ι g 1) {δ : ℝ} (hδ : 0 ≤ δ) (le : δ ≤ 1)
    (deep : 1 + 2*s.ceiling < δ/2*h)
    {x : Pulse B (J M)} (hx : x ∈ B.pulse (J M) 0) {r : ℚ} {z : ι → Label B.Trunc ℤ}
    {f : ℝ} (hf : 0 ≤ f) (ok : 100*f ≤ δ/2)
    (coupon : (unary B (h • pin)).Discount d L a f x (∑ i, zap (z i) (l.beam i r))) :
    ∃ y : Label B.Trunc (J M), Label.Meas (dark B) y ∧ l.Bright s δ r z y := by

  obtain ⟨y,meas,rep⟩ := Color.mem_part.mp hx
  rw [dark_eq hh.nice.costs_closed]
  refine ⟨-y,meas.neg,fun i u => ?_⟩
  have plus := coupon.add hh.nice hh.aux hh.spare hf
    ((hh.shift i (s.step u)).mono hh.nice hh.spare le_rfl hf)
  rw [add_zero] at plus
  obtain ⟨t,ht,p,cap,low⟩ :=
    plus.label hh.nice hh.aux hh.spare (by positivity) y rep
  refine ⟨p,_,?_,?_,fun i j => credit hδ le (add_nonneg (add_nonneg hh.base hh.spare)
    (smul_nonneg ht hh.aux)) ?_ (low i j)⟩
  · rwa [map_neg, add_right_comm, ← sub_eq_add_neg]
  · have v : d + L + t • a + ((10*(10*f)) • L + t • a) =
        d + (1+100*f) • L + (2*t) • a := by module
    rw [v,hh.debit _ _ _ (by positivity) (by positivity)
      (mul_nonneg (by positivity) (zero_le_one.trans hh.high))]
    exact neg_lt_neg deep
  · linarith only [ok]

end Hearth

end OAI.NumberTheory.Langlands.BlochKato.TP.Y
