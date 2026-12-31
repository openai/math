module

public import OAI.NumberTheory.Langlands.BlochKato.Section.Fam.Unary
public import OAI.NumberTheory.Langlands.BlochKato.Section.Fam.Boundary

/-!
# First-axis normalization
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.Section

open Filter Topology
open scoped ENNReal
open ENNReal (ofReal)

theorem ofReal_max_zero (a : ℝ) : ofReal (max a 0) = ofReal a := by
  simp

theorem ofReal_vol (i : Bool) (w) : ofReal (vol w) = ofReal (w i) * ofReal (w (!i)) := by
  rw [vol_eq i, ENNReal.ofReal_mul (le_max_right ..), ofReal_max_zero, ofReal_max_zero]

namespace Fam

variable {D : DivSys} (F : Fam D)

theorem unary_ell (i a) : F.Unary (!i) (fun b => F.ell (wp i a b)) where
  lower _ := F.lower _
  cut b {_ _} hp x y := by rw [ell_cut, hp, wp_flip, wp_sub, sub_zero]
  pr p := by
    refine ⟨ofReal (a - D.deg p i), ENNReal.ofReal_ne_top, fun b => ?_⟩
    rw [ell_pr, ofReal_vol i]
    simp only [Pi.sub_apply, wp_self, wp_not]
    exact mul_comm ..

theorem band_mean (i a) : F.band i a = mean (fun b => F.ell (wp i a b)) := by
  rw [band_def]; rfl

theorem band_limit (i a) {x} (hx : F.Small x) (y) :
    Gap.HasLimit atTop (scaled (fun b => F.ell (wp i a b))) (F.band i a) x y := by
  rw [band_mean]
  exact (F.unary_ell i a).limit hx y

theorem band_finite (i a) {x} (hx : F.Small x) (y) : F.band i a x y < ⊤ :=
  lt_top_iff_ne_top.mpr (F.band_limit i a hx y).fin

theorem band_cut (i a p x y) :
    F.band i a (F.cut p x) (F.cut p y) = F.band i (a - D.deg p i) x y := by
  rw [band_mean, band_mean]
  apply (F.unary_ell ..).mean_cut (F.unary_ell ..) p (D.deg p (!i)) _ x y
  intro b u v
  rw [ell_cut, ← wp_sub, wp_eta]

theorem ell_upper (i : Bool) (w) {p : D.pr} {x} (hx : x ≤ F.scalar p) :
    F.ell w x ⊥ ≤ ofReal (w (!i) - D.deg p (!i)) * F.band i (w i) x ⊥ := by
  rw [band_mean]
  simpa only [wp_eta] using (F.unary_ell i (w i)).upper hx (w (!i))

theorem ell_le_band (i : Bool) (w) {x} (hx : x ≤ F.scalar 0) :
    (F.ell w x ⊥).toReal ≤ max (w (!i)) 0 * (F.band i (w i) x ⊥).toReal := by
  rw [← ENNReal.toReal_ofReal', ← ENNReal.toReal_mul]
  apply ENNReal.toReal_mono
  · exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top (F.band_finite _ _ ⟨0,hx⟩ _).ne
  · simpa using F.ell_upper i w (p := 0) hx

theorem band_pr (i a) (p : D.pr) :
    F.band i a (F.scalar p) ⊥ = ofReal (a - D.deg p i) := by
  apply tendsto_nhds_unique (F.band_limit i a (F.small_scalar _) _).lim
  refine (Packs.ratio_mul tendsto_id (D.deg p (!i)) tendsto_const_nhds).congr fun b => ?_
  simp only [id, scaled, Gap.smul_apply, ell_pr, ofReal_vol i,
    Pi.sub_apply, wp_self, wp_not]
  rw [mul_comm (ofReal (a - _))]

end Fam

namespace DivSys

variable (D : DivSys)

theorem upperSeq (i : Bool) (d : D) :
    ∃ q : ℕ → D.pr, (∀ n, d ≤ q n) ∧ Tendsto (fun n => D.deg (q n) i) atTop (𝓝 (D.deg d i)) := by
  obtain ⟨ε, -, h, lim⟩ := exists_seq_strictAnti_tendsto (0:ℝ)
  choose q hq l using fun n => D.majorize i d (h n)
  refine ⟨q,hq, tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ?_
    (fun n => D.deg_mono (hq n) i) (fun n => (l n).le)⟩
  simpa using lim.const_add (D.deg d i)

theorem lowerSeq (i : Bool) (d : D) :
    ∃ p : ℕ → D.pr, (∀ n, (p n : D) ≤ d) ∧
      Tendsto (fun n => D.deg (p n) i) atTop (𝓝 (D.deg d i)) := by
  obtain ⟨q,hq,l⟩ := D.upperSeq i (-d)
  refine ⟨fun n => -q n, fun n => neg_le.mp (hq n), ?_⟩
  simpa using l.neg

end DivSys

/-- Convert normalized convergence from ℝ≥0∞ to ℝ. -/
theorem tendsto_real_scaled {ι : Type*} {l : Filter ι} {u : ι → ℝ≥0∞} {v : ι → ℝ}
    (hv : ∀ᶠ i in l, 0 ≤ v i) {c : ℝ≥0∞} (hc : c ≠ ⊤)
    (lim : Tendsto (fun i => ofReal (1 / v i) * u i) l (𝓝 c)) :
    Tendsto (fun i => (u i).toReal / v i) l (𝓝 c.toReal) := by
  refine ((ENNReal.tendsto_toReal hc).comp lim).congr' ?_
  filter_upwards [hv] with i hi
  rw [Function.comp_apply, ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (one_div_nonneg.mpr hi), one_div, inv_mul_eq_div]

namespace Fam

variable {D : DivSys} (F : Fam D)

theorem band_scalar (i a d) :
    F.band i a (F.scalar d) ⊥ = ofReal (a - D.deg d i) := by
  apply le_antisymm
  · obtain ⟨p,hp,l⟩ := D.lowerSeq i d
    refine ge_of_tendsto' (ENNReal.tendsto_ofReal (tendsto_const_nhds.sub l)) fun n => ?_
    rw [← band_pr]
    exact Gap.mono_left _ (F.scalar_anti (hp n))
  · obtain ⟨q,hq,l⟩ := D.upperSeq i d
    refine le_of_tendsto' (ENNReal.tendsto_ofReal (tendsto_const_nhds.sub l)) fun n => ?_
    rw [← band_pr]
    exact Gap.mono_left _ (F.scalar_anti (hq n))

theorem tendsto_band (i a) {x} (hx : F.Small x) (y) :
    Tendsto (fun b => (F.ell (wp i a b) x y).toReal / b)
      atTop (𝓝 (F.band i a x y).toReal) :=
  tendsto_real_scaled (eventually_ge_atTop 0) (F.band_limit i a hx y).fin
    (F.band_limit i a hx y).lim

theorem unary_band (i) : F.Unary i (F.band i) where
  lower := F.lower_band i
  cut a {_ _} hp x y := by rw [band_cut, hp, wp_self]
  pr p := ⟨1,ENNReal.one_ne_top, fun _ => by rw [band_pr,mul_one]⟩

end Fam

end OAI.NumberTheory.Langlands.BlochKato.Section
