module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Y.Fire
public import OAI.NumberTheory.Langlands.BlochKato.TP.Budget.Gauge.Detect
public import OAI.NumberTheory.Langlands.BlochKato.TP.Budget.GaugeAct

/-!
# Core radii
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Y

open ED Pad Budget
open Cap hiding Cost

variable {R : Type} [CommRing R] [Algebra K0 R] [IsReduced R]
variable {P : Type} [AddCommGroup P] [Lattice P] [Module ℝ P]
variable [IsOrderedAddMonoid P] [PosSMulMono ℝ P]
variable {A : Chart P} {w : Widths} {B : Budget R (Cost P)}
variable {E : Point} [Module E.R R]
variable [B.toSpectrum.Resonates E] [B.FiniteLength E] [B.Scalar]
variable [SMulCommClass K0 E.R R] [Quartic] [Package] [RadAPI]
variable {M : ℕ} [NeZero M]

variable (pack : Pack.Statement) (h : Excellent A w B E) {C : ℕ}
variable (spark : CatalystInput A w B E M C)

omit [Quartic] [Package] [RadAPI] in
lemma eight_le : 8 ≤ (2 * C + 400 : ℝ) := by linarith [(C.cast_nonneg (α := ℝ))]

include h pack spark

lemma gaugeRadius {d : Cost P} {z : ℕ} (hz : A.wide w (.inl z) d = 1) :
    Scale.Radius E M (A.vol w d) (2 * C + 400 : ℝ)
      (fun r => {x : B.slot E (J M) d | B.Gauge d r x.1}) where
  nonneg := A.vol_nonneg ..
  one_le := by linarith [four_le C]
  zero := Gauge.zero h.radial.closed zero_le_one
  stable _ g _ hx := Gauge.act E hx h.radial.closed g
  mono _ le _ hx := Gauge.mono hx h.radial.closed le
  add hr _ _ hx hy := (Gauge.add hx hy h.radial.closed).mono h.radial.closed
    (mul_le_mul_of_nonneg_right (four_le C) (zero_le_one.trans hr))
  zsmul hr n _ _ hx := (Gauge.zsmul hx h.radial.closed n).mono h.radial.closed
    (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (by linarith [four_le C]) (abs_nonneg _))
      (zero_le_one.trans hr))
  detect hr _ hd le _ hx := Subtype.ext (Gauge.detect hx h.radial hd (one_pos.trans_le hr)
    ((mul_le_mul_of_nonneg_right eight_le (zero_le_one.trans hr)).trans le.le))
  cover _ hd _ high := by
    obtain ⟨m, e⟩ := hd
    refine Point.Force.h_le (fun x _ =>
      (residue pack h spark hz e high x.prop).imp ?_)
    rintro g ⟨y, hy, fit⟩
    exact ⟨⟨y, hy⟩, fit⟩

omit pack spark [Quartic] [Package] [RadAPI] [B.Scalar] [SMulCommClass K0 E.R R]
  [Algebra K0 R] [IsReduced R] [NeZero M] in
lemma boundedRadius (d : Cost P) :
    Scale.Radius E M (A.vol w d) (2 * C + 400 : ℝ)
      (fun r => {x : B.slot E (ZMod M) d | B.Bounded d r x.1}) where
  nonneg := A.vol_nonneg ..
  one_le := by linarith [four_le C]
  zero := Bounded.zero zero_le_one
  stable _ g _ hx := Bounded.act E hx h.radial.closed g
  mono _ le _ hx := Bounded.mono hx le
  add hr _ _ hx hy := (Bounded.add hx hy).mono (by rw [← two_mul]; gcongr; linarith [four_le C])
  zsmul hr n _ _ hx := (Bounded.zsmul hx n).mono
    (mul_le_mul_of_nonneg_right (le_mul_of_one_le_left (abs_nonneg _) (by linarith [four_le C]))
      (zero_le_one.trans hr))
  detect hr _ hd le _ hx := Subtype.ext (Bounded.detect hx hd
    ((show _ ≤ _ by rw [← two_mul]; gcongr; linarith [four_le C]).trans_lt le))
  cover hp _ _ high := by
    apply le_trans (b := 0) _ bot_le
    apply E.h_le.mpr
    intro x _
    rw [← ENNReal.ofReal_zero]
    refine (Point.Force.zero fun g => ?_).2
    obtain ⟨y, hy, fit⟩ := Bounded.cover
      ((mem_slot h.radial.closed).mp (g • x).prop) hp.pos
    exact ⟨⟨y, (mem_slot h.radial.closed).mpr hy⟩,
      fit.mono (affordable (by linarith) (by exact_mod_cast hp.pos) (by linarith [four_le C]))⟩

theorem center : CoreRadius A w B E M (2 * C + 400 : ℝ) where
  one_le := by linarith [four_le C]
  unary := get_unary M pack h
  gauge d _ hz W hw := by
    rw [← slot_add (E := E) h.radial.closed] at hw
    rw [Submodule.toAddSubgroup_injective hw]
    exact gaugeRadius pack h spark hz
  bounded d W hw := by
    rw [← slot_add (E := E) h.radial.closed] at hw
    rw [Submodule.toAddSubgroup_injective hw]
    exact boundedRadius h d

end OAI.NumberTheory.Langlands.BlochKato.TP.Y
