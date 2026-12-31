module

public import OAI.NumberTheory.Langlands.BlochKato.Section.Band
import OAI.NumberTheory.Langlands.BlochKato.Section.Symmetry

/-!
# Boundary rank on finite windows
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.Section

open Filter Topology
open scoped ENNReal
open ENNReal (ofReal)

namespace Fam

variable {D : DivSys} (F : Fam D)

/-- A disjoint scalar window at d, with top scalar t, pulls back by p. -/
theorem scalar_window {t d : D} {p : D.pr} (dis : (d - t) ⊓ (p : D) = 0) :
    F.scalar d ⊓ F.cut p (F.scalar t) = F.cut p (F.scalar d) := by
  have e : (d - t) ⊔ (p : D) = d - t + (p : D) := by
    simpa only [dis,zero_add] using inf_add_sup (d - t) (p : D)
  have h := congrArg (· + t) e
  rw [sup_add, sub_add_cancel] at h
  rw [cut_scalar, cut_scalar, ← scalar_sup, h, add_comm (d - t), add_assoc, sub_add_cancel]

variable {x : F} {t d : D} (i : Bool)

theorem band_out_mono (hx : x ≤ F.scalar t) (ht : t ≤ d) :
    Monotone fun a => F.band i a x (F.scalar d) := by
  intro a b h
  obtain ⟨p,hp,dis,e⟩ := D.fresh i (sub_nonneg.mpr ht) (sub_nonneg.mpr h)
  calc
    F.band i a x (F.scalar d)
        = F.band i b (F.cut p x) (F.cut p (F.scalar d)) := by
          rw [band_cut, e, wp_self, sub_sub_cancel]
    _ ≤ _ := by
      rw [← F.scalar_window dis, Gap.trim_inf _ ((F.cut p).monotone hx)]
      exact Gap.mono_left _ (F.cut_le hp _)

theorem band_scalar_window (ht : t ≤ d) {a} (ha : D.deg d i ≤ a) :
    F.band i a (F.scalar t) (F.scalar d) = ofReal (D.deg d i - D.deg t i) := by
  apply (ENNReal.add_left_inj (F.band_finite i a (F.small_scalar d) ⊥).ne).mp
  rw [Gap.add _ (F.scalar_anti ht) bot_le, band_scalar, band_scalar,
    ← ENNReal.ofReal_add (sub_nonneg.mpr (D.deg_mono ht i)) (sub_nonneg.mpr ha),
    add_comm (_ - _), sub_add_sub_cancel]

private theorem band_out_fin (hx : x ≤ F.scalar t) (ht : t ≤ d) :
    (⨆ a, F.band i a x (F.scalar d)) ≠ ⊤ := by
  refine ne_top_of_le_ne_top (b := ofReal (D.deg d i - D.deg t i)) ENNReal.ofReal_ne_top ?_
  refine iSup_le fun a => ?_
  rw [← F.band_scalar_window i ht (le_max_left _ a)]
  exact (F.band_out_mono i hx ht (le_max_right ..)).trans (Gap.mono_left _ hx)

/-- The rank limit on a window. -/
theorem beta_out (hx : x ≤ F.scalar t) (ht : t ≤ d) :
    F.beta i x (F.scalar d) = ⨆ a, F.band i a x (F.scalar d) := by
  rw [beta_def]
  let r y := ⨆ a, F.band i a (y ⊓ F.scalar t) (F.scalar d)
  have e : (⨆ a, F.band i a x (F.scalar d)) = r x := by simp [r, inf_eq_left.mpr hx]
  rw [e]
  refine Gap.reg_rank (r := r)
    (fun y => tendsto_atTop_iSup (F.band_out_mono i inf_le_right ht))
    (fun _ => band_out_fin F i inf_le_right ht) ?_ hx
  intro κ _ y dir
  have dir' : Directed (· ≤ ·) fun k => y k ⊓ F.scalar t :=
    dir.mono_comp _ (g := (· ⊓ F.scalar t)) (fun _ _ h => inf_le_inf h le_rfl)
  unfold r
  refine iSup_le fun a => ?_
  rw [iSup_inf_dir dir, F.lower_band _ _ dir']
  exact iSup_mono fun _ => le_iSup_of_le a le_rfl

theorem beta_out_limit (hx : x ≤ F.scalar t) (ht : t ≤ d) :
    Gap.HasLimit atTop (F.band i) (F.beta i) x (F.scalar d) := by
  constructor
  · rw [F.beta_out i hx ht]; exact band_out_fin F i hx ht
  · rw [F.beta_out i hx ht]
    exact tendsto_atTop_iSup (F.band_out_mono i hx ht)

theorem beta_limit {x y} (hx : F.Small x) (hy : F.Large y) :
    Gap.HasLimit atTop (F.band i) (F.beta i) x y := by
  obtain ⟨p,hp⟩ := hx
  obtain ⟨q,hq⟩ := hy
  obtain ⟨r,pr,qr⟩ := exists_ge_ge p q
  exact .gap ((F.scalar_anti qr).trans hq) (F.beta_out_limit i hp pr)
    (F.beta_out_limit i (inf_le_left.trans hp) pr)

theorem beta_finite {x y} (hx : F.Small x) (hy : F.Large y) : F.beta i x y < ⊤ :=
  lt_top_iff_ne_top.mpr (F.beta_limit i hx hy).fin

theorem tendsto_beta {x y} (hx : F.Small x) (hy : F.Large y) :
    Tendsto (fun a => (F.band i a x y).toReal) atTop (𝓝 (F.beta i x y).toReal) :=
  (ENNReal.tendsto_toReal (F.beta_limit i hx hy).fin).comp (F.beta_limit i hx hy).lim

theorem beta_scalar (ht : t ≤ d) :
    F.beta i (F.scalar t) (F.scalar d) = ofReal (D.deg d i - D.deg t i) :=
  tendsto_nhds_unique (F.beta_out_limit i le_rfl ht).lim
    (tendsto_const_nhds.congr' ((eventually_ge_atTop _).mono
      (fun _ ha => (F.band_scalar_window i ht ha).symm)))

theorem beta_cut (p x y) : F.beta i (F.cut p x) (F.cut p y) = F.beta i x y := by
  rw [beta_def]
  refine Gap.reg_eq_of_cost _ ?_ x y
  intro x y
  simp only [Gap.cost, band_cut]
  change liminf ((fun a => F.band i a x y) ∘ OrderIso.subRight (D.deg p i)) atTop = _
  rw [liminf_comp, OrderIso.map_atTop]

theorem beta_le_liminf (x y) : F.beta i x y ≤ liminf (fun a => F.band i a x y) atTop := by
  rw [beta_def]
  exact (Gap.minor_reg ..).le x y

end Fam

end OAI.NumberTheory.Langlands.BlochKato.Section
