module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Budget.Tints
public import OAI.NumberTheory.Langlands.BlochKato.TP.Y.CoreRadius
public import OAI.NumberTheory.Langlands.BlochKato.TP.Pad.Rest
public import OAI.NumberTheory.Langlands.BlochKato.TP.Budget.Wax
public import OAI.NumberTheory.Langlands.BlochKato.TP.Scale.Fit

/-!
# Pullback to pigment swatch
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Budget

open Studio ED Pad
open Cap hiding Cost
open Y Filter

variable {K : Type} [Group K] [TopologicalSpace K] [IsTopologicalGroup K] [CompactSpace K]
variable [MeasurableSpace K] [BorelSpace K]
variable {R : Type} [CommRing R] [Algebra K0 R]
variable {A : Chart (Pole K)} {w : Widths} {B : Budget R (Cost (Pole K))}
variable {E : Point} [Module E.R R]
variable [B.toSpectrum.Resonates E] [B.FiniteLength E]
variable [Quartic] [Package]
variable {M : ℕ} [NeZero M]

variable {C : ℝ} (h : CoreRadius A w B E M C) (hc : B.Closed)

include h hc

lemma ember_radius : Scale.Radius E M 1 C (B.ember E w M) := by
  have t := h.bounded 0 (B.slot E (ZMod M) 0) (B.slot_add hc _)
  rw [A.vol_zero] at t
  exact t.pull _ (B.includeX_bijective E w (.of (ZMod M)) 0)

variable (ha : A.width = Pole.width)
include ha

lemma dye_radius (freq : ∃ᶠ x in atTop, w.b x = 1) (d) :
    Scale.Radius E M (boxVol w.b d) C ((B.dye E w).onBox M d) := by
  obtain ⟨n, hn⟩ := d.support.finite_toSet.bddAbove
  obtain ⟨z, hz, lt⟩ := (freq.and_eventually (eventually_gt_atTop n)).exists
  have hz' : d z = 0 := Finsupp.notMem_support_iff.mp fun e => lt.not_ge (hn e)
  have eq : A.wide w (.inl z) (bench d) = 1 := by
    rw [Chart.wide_bench w ha, boxWidth, hz, hz', map_zero, add_zero]
  rw [← Chart.vol_bench w ha]
  have t := h.gauge _ _ eq (B.slot E (J M) _) (B.slot_add hc _)
  exact t.pull _ (B.includeX_bijective E w (Coef.pair M) d)

variable [B.Scalar] [SMulCommClass K0 E.R R]

lemma dye_swatch (freq : ∃ᶠ x in atTop, w.b x = 1) (c : 32 ≤ C) :
    Swatch E w.b ((B.cadre E w).X (Coef.pair M)) M C ((B.dye E w).low M) where
  one_le := h.one_le
  mem _ _ _ _ hx := (mem_X_pulse hc).mpr (mem_dye.mp hx).mem
  larger _ le _ _ _ hx := mem_dye.mpr ((mem_dye.mp hx).larger hc ⟨le, le_rfl⟩)
  ball _ := gauge_ball E M hc _ (B.includeCadre E w (Coef.pair M))
  radius _ := dye_radius h hc ha freq _
  patch {d} _ i {g} hg crit {r} hr x hx read {H} hH := by
    apply force_dye
    have eq : A.width (∑ p : g, p.1) = A.wide w (.inl i) (bench d) := by
      rw [Chart.wide_bench w ha, ha, ← crit, Grid.whole]
      exact congrArg Pole.width (Finset.sum_attach g (fun p => p))
    have h20 : 1 < H := by linarith
    have hr0 : 0 < r := one_pos.trans_le hr
    rw [← Chart.vol_bench w ha]
    refine ((h.unary i (bench d) (fun p : g => p.1) (fun p => hg.nonneg _ p.2)
      (fun p q ne => hg.pairwise p.2 q.2 (Subtype.coe_injective.ne ne)) eq
      h20 hr0 ((mem_X_pulse hc).mp hx) (fun p => ?_)).mono ?_).imp ?_
    · obtain ⟨a, y, apart, low, match_⟩ := read p.1 p.2
      refine ⟨a, apart ▸ inf_le_left, by rwa [inf_comm], B.includeCadre E w _ y, ?_, ?_⟩
      · rw [← bench_single, ← map_add]
        exact mem_dye.mp low
      · rw [← map_sub, ← bench_single, ← map_add, ← bench_single, ← map_sub]
        exact (mem_X_pulse hc).mp match_
    · exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right c (A.vol_nonneg ..))
        (zero_lt_one.trans h20).le
    · intro _ hx
      apply hx.mono hc
      apply mul_le_mul_of_nonneg_right _ hr0.le
      refine le_trans ?_ (Real.rpow_le_rpow_of_exponent_le h20.le (show 8 ≤ C by linarith))
      norm_num; rw [pow_succ]
      exact mul_le_mul_of_nonneg_right ((show (100 : ℝ) ≤ 2 ^ 7 by norm_num).trans
        (pow_le_pow_left₀ (by norm_num) hH _)) (zero_lt_one.trans h20).le

end OAI.NumberTheory.Langlands.BlochKato.TP.Budget
