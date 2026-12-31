module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Pack.YPack
public import OAI.NumberTheory.Langlands.BlochKato.TP.Shape.Regular.RouteCost

/-!
# The entropy price of erasing the tail of a packet in the strip
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Pack

private lemma tariff {I : Band} (lo : 0 < I.lo) (small : I.span ≤ I.lo)
    {w b : ℝ} (hw : 0 ≤ w) (hb : 0 ≤ b) :
    b / I.lo * w * I.mass 0 ≤ 2 * w * (b / I.lo - b / I.hi) := by
  have hi := I.hi_pos
  have log : I.mass 0 ≤ I.span / I.lo := by
    rw [Band.mass_zero lo, ← Real.log_div hi.ne' lo.ne', Band.span, sub_div, div_self lo.ne']
    exact Real.log_le_sub_one_of_pos (by positivity)
  have hi2 : I.hi / I.lo ≤ 2 := by
    rw [div_le_iff₀ lo]
    linarith only [show I.hi - I.lo ≤ I.lo from small]
  calc
    _ ≤ b / I.lo * w * (I.span / I.lo) := by gcongr
    _ = (I.hi / I.lo) * w * (b / I.lo - b / I.hi) := by rw [Band.span]; field_simp
    _ ≤ _ := by
      have : 0 ≤ b / I.lo - b / I.hi := sub_nonneg.mpr (by gcongr; exact I.lo_le_hi)
      gcongr

open ED Cap

variable {R U : Type} [CommRing R] [AddCommGroup U] [Lattice U] [Module ℝ U]
variable {B : Budget R U} {M : ℕ}

variable [IsOrderedAddMonoid U] [PosSMulMono ℝ U]
variable {ι κ : Type} {P : Pack B ι κ}

variable {E : Point} [Module E.R R] [B.toSpectrum.Resonates E]
variable {w b : ℝ}

/-- The left route and (lossy) right routes. -/
structure Across (P : Pack B ι κ) (b : ℝ) (x : B.Trunc) : Prop where
  left : x ∈ P.L.route P.v 0 0
  right (i n) : ∃ a ∈ P.D i n, x ∈ (P.T i n).route a 0 b

namespace Across

variable (h : P.Regular) (hw : P.Width E w) (hb : 0 < b)
include h hw hb

omit [B.toSpectrum.Resonates E] in
lemma erase {x : B.Trunc} (hx : P.Across b x)
    {I : Band} (hu : I ≤ Band.unit) (hl : b < I.lo) :
    E.Force (2 * w * (b / I.lo - b / I.hi)) (fun m => m • B.slice I x.val = 0) := by
  refine I.induction_small (fun J =>
      E.Force (2 * w * (b / J.lo - b / J.hi)) (fun m => m • B.slice J x.val = 0))
    hb (fun J hJ small => ?_) (fun J _ L H hs il ih => ?_)
  · have hl' := hl.trans_le hJ.1
    have lo := hb.trans hl'
    have hd := div_pos hb lo
    have hd1 := (div_lt_one lo).mpr hl'
    refine Point.Force.mono ?_ (tariff lo (small.trans hl'.le) hw.nonneg hb.le)
    refine Point.Force.of_h (B := {0})
      (mul_nonneg (mul_nonneg hd.le hw.nonneg) (Band.mass_nonneg lo _))
      (hw.bound J (hJ.trans hu) lo _ hd hd1) ?_
    constructor
    · simpa using h.left.slice_route_cone hx.left (I := J) (le_refl 0) (by rw [zero_mul])
    · intro i n
      obtain ⟨a, ha, hm⟩ := hx.right i n
      exact ⟨a, ha, (h.test i n).slice_route_cone hm hd.le
        (div_mul_cancel₀ _ lo.ne').ge⟩
  · refine ((il.and ih).mono ?_).imp ?_
    · rw [hs.mid, hs.lo, hs.hi, ← mul_add, sub_add_sub_cancel]
    · rintro m ⟨l, r⟩
      rw [B.slice_split hs, smul_add, l, r, add_zero]

lemma low {x : B.Trunc} (hx : P.Across b x) {H : ℝ} (hH : 1 < H) :
    E.Force (2 * w / H) (fun m => B.Below (H * b) (m • x).val) := by
  have hw0 := hw.nonneg
  have hH0 : 0 < H := one_pos.trans hH
  by_cases hu : H * b ≤ 1
  · let I : Band := ⟨H * b, 1, by positivity, hu, one_pos⟩
    refine ((hx.erase h hw hb (I := I) ⟨I.lo_nonneg, le_rfl⟩
      (lt_mul_of_one_lt_left hb hH)).mono ?_).imp ?_
    · rw [div_eq_mul_inv (2 * w)]
      gcongr
      exact sub_le_self _ (by have := I.hi_pos; positivity) |>.trans
        (show b / (H * b) ≤ H⁻¹ from le_of_eq (by field_simp))
    · intro m hm
      rw [B.slice_apply, x.below.eq, smul_sub] at hm
      rw [Spectrum.Below, B.val_smul, B.equiv_cut E]
      exact (sub_eq_zero.mp hm).symm
  · exact (Point.Force.zero (fun m => (m • x).below.mono (le_of_not_ge hu))).mono (by positivity)

end Across
end OAI.NumberTheory.Langlands.BlochKato.TP.Pack
