module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Y.Port
public import OAI.NumberTheory.Langlands.BlochKato.TP.Y.Casting
public import OAI.NumberTheory.Langlands.BlochKato.TP.Y.Fare
import OAI.NumberTheory.Langlands.BlochKato.TP.TriTransfer
import OAI.NumberTheory.Langlands.BlochKato.TP.Shape.SoundOps
import OAI.NumberTheory.Langlands.BlochKato.TP.MeasuredOps

/-!
# High-band glue conditions from casting
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Y

open Filter Shape
variable {R U : Type} [CommRing R] [AddCommGroup U] [Lattice U] [Module ℝ U]
  [IsOrderedAddMonoid U] [PosSMulMono ℝ U]
variable {B : Budget R U} {ι : Type} [Fintype ι] [Nonempty ι]
variable (E : Point) [Module E.R R] [B.toSpectrum.Resonates E] [B.FiniteLength E]

namespace Port
variable (P : Port B ι)

/-- High-band length conditions uniformly upon widening.
`q`: base slot scale; `s`: depth on each wall branch;
`r`: spare width increment; `t`: auxiliary width increment. -/
def Reel (d a L : U) (v : ℝ → ℝ) : Prop :=
  ∀ (q r s : ℝ), 1 ≤ q → 0 ≤ r → 0 < s → s < 1+r →
  ∀ᶠ t : ℝ in atTop,
    let D := d+r • L+t • a
    ∀ I : Band, I.Pos →
      Casting E (B.ray I D) (P.band I D q)
        (fun i => (P.wall i).cone I D s) (v q * I.mass 0) (1+r) s

variable {E P} {d a L : U} {v : ℝ → ℝ}

omit [IsOrderedAddMonoid U] [PosSMulMono ℝ U] [Nonempty ι]
  [B.toSpectrum.Resonates E] [B.FiniteLength E] in
private theorem Reel.move (h : P.Reel E d a L v) (t q r s : ℝ)
    (hq : 1 ≤ q) (hr : 0 ≤ r) (hs : 0 < s) (lt : s < 1+r) :
    ∀ᶠ u : ℝ in atTop,
      let D := d+u • a+r • (L+t • a)
      ∀ I : Band, I.Pos →
        Casting E (B.ray I D) (P.band I D q)
          (fun i => (P.wall i).cone I D s) (v q * I.mass 0) (1+r) s := by
  filter_upwards [(tendsto_atTop_add_const_right _ (r*t) tendsto_id).eventually
    (h q r s hq hr hs lt)] with u hu
  rw [smul_add,← mul_smul,add_add_add_comm d,← add_smul]
  exact hu

theorem cone_ray {X : Shape B ℝ} (g : X.Regular) (I D s) :
    X.cone I D s ≤ B.ray I D := by
  change _ ≤ B.family I (fun r => r • D)
  rw [← g.cone_pos I D s, ← g.cone_nonpos (le_refl 0)]
  exact g.cone_mono le_rfl le_rfl (posPart_nonneg s)

theorem Reel.pier (h : P.Reel E d a L v) (bound : v 2 ≤ 4*v 1)
    (g : P.Sound E) (base : P.score.Sound E) (p : Fare) (t : ℝ) :
    ∀ᶠ u : ℝ in atTop, ∀ n ≤ p.regatta.stop,
      Bay E P.score (fun i => P.combined p.S (P.wall i))
        (d + u • a) (L + t • a) (p.regatta.S n) (v 1) := by
  change ∀ᶠ u : ℝ in atTop, ∀ n ∈ Set.Iic p.regatta.stop, Bay E P.score
    (fun i => P.combined p.S (P.wall i)) (d + u • a) (L + t • a) (p.regatta.S n) (v 1)
  rw [eventually_all_finite (Set.finite_Iic _)]
  intro n hn
  let s := p.regatta.S n
  have large : 16 ≤ s := p.regatta.strong _
  have le : s ≤ p.S := p.regatta.ordered hn
  have pos : 0 < s := p.regatta.S_pos _
  have one := one_div_pos.mpr pos
  have two := div_pos (by norm_num : (0:ℝ) < 2) pos
  have test : 0 < 1 - 8/s := sub_pos.mpr ((div_lt_one pos).mpr (by linarith))
  have lt : 1-8/s < 1+2/s := (sub_lt_self _ (by positivity)).trans (by linarith)
  have high (i) (I D) :=
    g.regular.high_band (wall := P.wall i) (show 8 ≤ s by linarith) le
      I D (g.first.triangle_cone g.second I D)
      ((base.change (rate_smul p.S_pos.le)).triangle_cone (g.wall i) I D)
  filter_upwards [h.move t p.S (1/s) 1 (by linarith [p.S_large]) one.le one_pos (by linarith),
    h.move t 2 (2/s) (1-8/s) (by norm_num) two.le test lt]
    with u reach tax

  have both {q w s D v'} (I : Band) (hi : I.Pos)
      (h : Casting E (B.ray I D) (P.band I D q)
        (fun i => (P.wall i).cone I D s) v' w s) (lt : s < w) :=
    h.use lt ((B.measured E).tidy_ray hi D)
      ((g.first.tidy_cone hi _ _).sup (g.second.tidy_cone hi _ _))
      (fun i => (g.wall i).tidy_cone hi _ _)
      (sup_le (cone_ray g.first.toRegular ..) (cone_ray g.second.toRegular ..))
      (fun i => cone_ray (g.wall i).toRegular ..)
  constructor
  · intro c w x hx
    obtain ⟨z,hz,solve⟩ := (both c.band c.pos (reach _ c.pos) (by linarith)).1 x hx
    exact ⟨z,hz,fun i => g.regular.band_wall p.S_pos.le (g.wall i).toRegular _ _ (solve i)⟩
  · intro I hi w x hx
    have pay : v 2 * I.mass 0 * (1+2/s-(1-8/s)) ≤ v 1 * (40 * I.mass 0 / s) := by
      calc
        _ ≤ 4*v 1 * I.mass 0 * (1+2/s-(1-8/s)) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right bound (Band.mass_nonneg hi _))
            (sub_nonneg.mpr lt.le)
        _ = _ := by ring
    refine (((both I hi (tax I hi) lt).2 x (fun i => high i _ _ (hx i))).mono pay).imp ?_
    exact fun _ h => g.regular.band _ _ _ h

end Port

end OAI.NumberTheory.Langlands.BlochKato.TP.Y
