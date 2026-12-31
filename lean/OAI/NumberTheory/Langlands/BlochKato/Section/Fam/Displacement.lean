module

public import OAI.NumberTheory.Langlands.BlochKato.Section.Fam.Beta
public import OAI.NumberTheory.Langlands.BlochKato.Section.GenericLimit
public import OAI.NumberTheory.Langlands.BlochKato.Section.Rate.StepRate

/-!
# Displacement under principal cuts
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.Section

open Filter Topology
open scoped ENNReal
open ENNReal (ofReal)

namespace Fam

variable {D : DivSys} (F : Fam D) (i : Bool) {p : D.pr} {x : F}

theorem rate (hx : F.Small x) :
    Rate (fun a => (F.band i a x ⊥).toReal) (rk (F.gen x)) := by
  unfold Rate
  simpa [gap] using F.tendsto_gen i hx ⊥

theorem band_displacement (hx : F.Small x) (hp : 0 ≤ p) (a) :
    (F.band i a x (F.cut p x)).toReal =
      (F.band i a x ⊥).toReal - (F.band i (a - D.deg p i) x ⊥).toReal := by
  rw [eq_sub_iff_add_eq, ← F.band_cut, OrderIso.map_bot,
      ← ENNReal.toReal_add (F.band_finite i a hx _).ne (F.band_finite i a (hx.cut p) _).ne,
      Gap.add _ (F.cut_le hp x) bot_le]

theorem beta_displacement_small (hx : F.Small x) (hp : 0 ≤ p) :
    F.beta i x (F.cut p x) ≤ ofReal (D.deg p i * rk (F.gen x)) :=
  (F.beta_le_liminf ..).trans ((F.rate i hx).liminf_le (D.deg_nonneg hp i)
    (fun _ => (F.band_finite i _ hx _).ne) (F.band_displacement i hx hp))

theorem beta_displacement (hp : 0 ≤ p) (x) :
    F.beta i x (F.cut p x) ≤ ofReal (D.deg p i * rk (F.gen x)) := by
  nth_rw 1 [← F.exhaust_inf x]
  rw [F.lower_beta i (F.inf_pr_dir x)]
  refine iSup_le fun q => ?_
  refine ((F.beta i).anti_right ((F.cut p).monotone (inf_le_left (b := F.scalar q)))).trans ?_
  refine (F.beta_displacement_small i ⟨q,inf_le_right⟩ hp).trans (ENNReal.ofReal_le_ofReal ?_)
  exact mul_le_mul_of_nonneg_left (rk_mono (F.gen_mono inf_le_left)) (D.deg_nonneg hp i)

theorem beta_spec_cut (hx : F.Small x) (hl : F.Large x)
    (hp : 0 ≤ p) {y} (hy : F.Actual y) :
    F.beta i (x ⊓ F.rep y) (F.cut p x) = ofReal (D.deg p i * rk y) := by
  let z := x ⊓ F.rep y
  have hz : F.Small z := hx.mono inf_le_left
  have r := F.rate i hz
  have e : F.gen z = y := by
    rw [gen_inf, hy.eq, F.gen_large hl, top_inf_eq]
  rw [e] at r
  rw [← ENNReal.ofReal_toReal (F.beta_finite i hz (hl.cut p)).ne]
  congr 1
  refine r.diff_limit (D.deg_nonneg hp i) ((F.tendsto_beta i hz (hl.cut p)).congr ?_)
  intro a
  rw [← F.band_displacement i hz hp]
  unfold z
  rw [OrderIso.map_inf, cut_rep, Gap.inf_diag]

end Fam

end OAI.NumberTheory.Langlands.BlochKato.Section
