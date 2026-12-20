module

public import OAI.NumberTheory.BSD.C06.Pair.Estimate
public import OAI.NumberTheory.BSD.C07.Pair.Plus.Fee
import OAI.NumberTheory.BSD.C06.Pair.Row
import OAI.NumberTheory.BSD.AG.FMat.Order
import OAI.NumberTheory.RankCircuits.Cash

/-!
# Grid for site reconstruction and scaling of cost bound

Grid of widths for which the normalized cost needs to tend to zero;
application template for single-cone cost bound.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.BSD.C06.Pair
open scoped ComplexOrder

variable {c : Color} {ι : Type} {δ s : ℚ}

/-- Grid point. -/
@[ext]
structure Dock (ι : Type) where
  a : ι → ℚ
  b : ι → ℚ
  ha : ∀ i, 1 ≤ a i
  hb : ∀ i, 1 ≤ b i

namespace Dock

instance [Finite ι] : Countable (Dock ι) :=
  Function.Injective.countable (f := fun p : Dock ι => (p.a, p.b)) fun _ _ h =>
    Dock.ext (Prod.mk.inj h).1 (Prod.mk.inj h).2

instance : Inhabited (Dock ι) := ⟨⟨1, 1, fun _ => le_rfl, fun _ => le_rfl⟩⟩

variable (d : Dock ι)

def width (S : Span c ι) : Width := S.diag d.a d.b

theorem a_pos (i) : 0 < d.a i := zero_lt_one.trans_le (d.ha i)
theorem b_pos (i) : 0 < d.b i := zero_lt_one.trans_le (d.hb i)

theorem ready (h : Tiny δ) (A) : Ready δ A d.a d.b := by
  have h' : 3 * δ ≤ 1 := by exact_mod_cast show 3 * (δ : ℝ) ≤ 1 from by cash unfold [Tiny]
  exact Ready.big h (fun i => h'.trans (d.ha i)) (fun i => h'.trans (d.hb i))

theorem good (S : Span c ι) : GoodWidthIn S.scope (d.width S) :=
  S.diag_goodIn _ _

theorem pd (S : Span c ι) : (d.width S).PD S.scope :=
  S.diag_pd d.a_pos d.b_pos

end Dock

namespace Span
variable (S : Span c ι)

/-- Width grid. -/
def dock : Set Width := Set.range (fun d : Dock ι => d.width S)

theorem dock_nonempty : S.dock.Nonempty := Set.range_nonempty _

theorem diag_decomp {W : Width} (h : DiagonalWidth W) (hs : W.In S.scope) :
    ∃ a b, 0 ≤ a ∧ 0 ≤ b ∧ W = S.diag a b := by
  have h0 (i) : ∃ q : ℚ, 0 ≤ q ∧ W i i = q := by
    obtain ⟨q, hq⟩ := (h.rat i i).1
    have hw : 0 ≤ W i i := FMat.diag_le_diag h.nonneg i
    exact ⟨q, Rat.cast_nonneg (K := ℝ) |>.mp (hq ▸ hw.1), by apply Complex.ext <;> simp [hq, ← hw.2]⟩
  choose f hf he using h0
  refine ⟨f ∘ S.y, f ∘ S.z, fun _ => hf _, fun _ => hf _, ?_⟩
  apply S.diag_ext hs (S.diag_in _ _) h.off (fun _ _ => S.diag_off _ _) <;>
    simp [he]

theorem dock_add {W V} (h : W ∈ S.dock) (hv : DiagonalWidth V) (hs : V.In S.scope) :
    W + V ∈ S.dock := by
  obtain ⟨a, b, ha, hb, rfl⟩ := S.diag_decomp hv hs
  obtain ⟨d, rfl⟩ := h
  exact ⟨⟨d.a + a, d.b + b,
      fun i => (d.ha i).trans (le_add_of_nonneg_right (ha i)),
      fun i => (d.hb i).trans (le_add_of_nonneg_right (hb i))⟩,
    S.diag_add ..⟩

end Span

open MeasureTheory
open scoped ENNReal

theorem Single.deep (x : Single δ s) (d : Dock ι) (i) :
    4 * x.e <
      C07.harm (x.B.band.lower * ((s • d.a) i : ℝ)) ((((x.r * s) • d.b) i) : ℝ) := by
  have da : (1 : ℝ) ≤ d.a i := by exact_mod_cast d.ha i
  have db : (1 : ℝ) ≤ d.b i := by exact_mod_cast d.hb i
  have hd : 3 * (δ : ℝ) ≤ 1 / 4 := by cash only [x.small.2]
  have h : Fits δ ((d.a i : ℝ) / 4) ((d.b i : ℝ) / 4) :=
    x.small.fits (hd.trans (by gcongr)) (hd.trans (by gcongr))
  have hlo := x.e_lt h
  simp only [Pi.smul_apply, smul_eq_mul, Rat.cast_mul]
  dsimp only at hlo
  rw [← mul_div_assoc, ← mul_div_assoc, ← mul_div_assoc] at hlo
  apply lt_of_lt_of_eq (mul_lt_mul_of_pos_left hlo (by norm_num))
  rw [C07.harm, ← add_div, div_div_eq_mul_div]
  ring

namespace Forecast
variable (f : Forecast δ)

theorem window_eq (σ) :
    f.window σ = Set.Ioo (f.stop σ - f.step σ) (f.stop σ) := by
  rw [f.stop_sub]
  rfl

theorem step_lt (σ) : f.step σ < f.stop σ := by
  rw [← sub_pos, f.stop_sub]
  exact f.start_pos σ

theorem deep (d : Dock ι) (i) (σ : Scale) :
    4 * f.stop σ <
      C07.harm (f.band.lower * ((σ.s • d.a) i : ℝ)) ((((f.r * σ.s) • d.b) i) : ℝ) :=
  (f.last σ).deep d i

/-- Fee budget term for the singleton. -/
def slice (d : Dock ι) (i : ι) (σ : Scale) : ℝ :=
  C07.singleFee (f.B σ) ((σ.s • d.a) i) (((f.r * σ.s) • d.b) i) (f.step σ)

theorem slice_eq (d : Dock ι) (i) (σ) : f.slice d i σ = σ.s * f.slice d i .one := by
  rw [slice, slice, ← C07.singleFee_scale (B := f.B .one) (B' := f.B σ) σ.pos.ne' rfl]
  · simp only [Scale.one, Pi.smul_apply, smul_eq_mul, one_mul, mul_one,
      Rat.cast_mul, step, start, Rat.cast_one]
    congr 1 <;> ring
  · simp [B, Scale.one, mul_comm]

end Forecast

variable [Fintype ι]

/-- Normalize by the same length unit. -/
def scaled (n : ℕ) (L : Fee δ) : Fee δ :=
  fun _ x => ENNReal.ofReal (x.unit n)⁻¹ * L _ x

def Single.room (x : Single δ s) (d : Dock ι) : ℝ :=
  (x.B.m * ∏ i, ((s • d.a) i : ℝ)) * ∏ i, (((x.r * s) • d.b) i : ℝ)

theorem cheap_single {f : Forecast δ} {L : Fee δ}
    (d : Dock ι) (i) (K : ℝ)
    (h : ∀ σ, ∃ g : ℝ → ℝ≥0∞,
      (∀ e he, L _ (f.trial' σ e he) ≤ g e) ∧
      AEMeasurable g (volume.restrict (f.window σ)) ∧
      (∫⁻ e in f.window σ, g e) ≤
        ENNReal.ofReal (f.step σ * (f.last σ).room d * K * f.slice d i σ)) :
    Cheap f (scaled (Fintype.card ι) L) := by
  let C := idle δ Finset.univ d.a d.b * K * f.slice d i .one
  refine ⟨max C 0, le_max_right .., fun σ => ?_⟩
  let x := f.last σ
  let z := (x.unit (Fintype.card ι))⁻¹
  obtain ⟨g, gl, gm, gi⟩ := h σ
  refine ⟨fun e => ENNReal.ofReal z * g e, ?_, aemeasurable_const.mul gm, ?_⟩
  · intro e he
    exact mul_le_mul_right (gl e he) _
  rw [lintegral_const_mul'' _ gm]
  apply (mul_le_mul_right gi _).trans
  have hu := x.unit_pos (Fintype.card ι)
  have hz : 0 ≤ z := by dsimp [z]; positivity
  rw [← ENNReal.ofReal_mul hz, f.slice_eq d i σ, Single.room, x.scaled_ambient]
  apply ENNReal.ofReal_le_ofReal
  apply le_trans _ (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (le_max_left C 0) σ.pos.le) (f.step_pos σ).le)
  apply le_of_eq
  dsimp only [C, z, x] at hu ⊢
  field_simp

theorem cheap_combined {f : Forecast δ} {L : Fee δ}
    (L₀ : ι → Fee δ)
    (h : ∀ i, Cheap f (scaled (Fintype.card ι) (L₀ i)))
    (le : ∀ s x, L s x ≤ ∑ i, L₀ i s x) :
    Cheap f (scaled (Fintype.card ι) L) := by
  apply (Cheap.sum Finset.univ _ (fun i _ => h i)).mono
  intro s x
  dsimp only [scaled]
  rw [← Finset.mul_sum]
  exact mul_le_mul_right (le s x) _

open Filter Topology

omit [Fintype ι] in
/-- Finite cost eventually and normalized cost negligible. -/
theorem cost_negligible {J : Type} {l : Filter J} {n}
    {δ s : J → ℚ} {L : ∀ j, Fee (δ j)} {x : ∀ j, Single (δ j) (s j)}
    (h : Tendsto (fun j => scaled n (L j) _ (x j)) l (𝓝 0)) :
    (∀ᶠ j in l, L j _ (x j) < ∞) ∧
    Tendsto (fun j => ((x j).unit n)⁻¹ * (L j _ (x j)).toReal) l (𝓝 0) := by
  have hp (j) := inv_pos.mpr ((x j).unit_pos n)
  constructor
  · filter_upwards [h.eventually_lt_const (show (0 : ℝ≥0∞) < ∞ from ENNReal.zero_lt_top)]
      with j hj
    by_contra! hn
    rw [scaled, top_le_iff.mp hn, ENNReal.mul_top (ENNReal.ofReal_pos.mpr (hp j)).ne'] at hj
    exact lt_irrefl _ hj
  · simpa [Function.comp_def, scaled, ENNReal.toReal_mul, fun j => (hp j).le] using
      ENNReal.tendsto_toReal ENNReal.zero_ne_top |>.comp h

end OAI.NumberTheory.BSD.C06.Pair
