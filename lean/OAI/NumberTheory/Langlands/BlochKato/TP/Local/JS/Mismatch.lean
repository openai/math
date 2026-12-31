module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Local.Clock
public import OAI.NumberTheory.Langlands.BlochKato.TP.Local.Badge
public import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Fabric.Vibrato.FrameVibrato
import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Fabric.Vibrato.LocalVibrato
import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Fabric.Op

/-!
# Contact vanishes on mismatched badges
-/

public noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Local.JS

open Studio Studio.Fabric DC

variable {K : Type} [Group K] [TopologicalSpace K] [GalCompact K]
  [MeasurableSpace K] [BorelSpace K]
  {R : Type} [Ring R] {p : ℕ} [Fact p.Prime] {F : Fabric R (Paint K)}
  {x y : ℕ} {e : Seam K} {l h b : ℝ} {L : GField} {σ : L.G}
  {S : Set (Paint K)} {d : Paint K}

private lemma off (clock : Clock p F (tack K)) (r : L.G)
    (sx : F.Seen (timer p (tack K x)) S d) {a : Paint K}
    (miss : F.Seen ((badgeSpot p L r)ᶜ.stepper (tack K x)) (insert a S) d) (z) :
    (F.cut S a d).f (((clock.lit x).act sx (badge p L r).ind).f z) = 0 := by
  rw [cut, (clock.lit x).res sx miss.timer, badge, (clock.place x).off _ miss]
  simp

lemma mismatch (clock : Clock p F (tack K)) (v : F.Vibrato) (ne : x ≠ y)
    (clear : Clear F (tack K x)) (he : e.Sash l h b) (hue : e.MonoHue L σ)
    (r s : L.G) (no : ∀ g, label p L r s g ≠ σ)
    (guard : F.Guard S (seam x y e))
    (sx : F.Seen (timer p (tack K x)) S d)
    (sy : F.Seen (timer p (tack K y)) S d) :
    (clock.lit x).act sx (badge p L r).ind *
      (clock.lit y).act sy (badge p L s).ind = 0 := by
  let u := r • L.visible (base p)
  let U := Spot.cell (p:=p) L u
  let V := Spot.cell (p:=p) L (σ⁻¹ • u)
  have over : u.restrict (algebraMap ℚ L) = rat p :=
    ((L.visible _).restrict_smul _).trans (FinPlace.p_injective (by
      erw [FinPlace.p_restrict, L.p_visible, rat, FinPlace.p_ratEquiv_symm]))
  have miss : V ≤ (badgeSpot p L s)ᶜ := by
    intro w hw hs
    have eq := (Spot.mem_cell.mp (badgeSpot_cell p s hs)).symm.trans (Spot.mem_cell.mp hw)
    obtain ⟨g,hg⟩ := (exists_label p r s σ).mpr (by rw [eq, smul_inv_smul])
    exact no g hg
  obtain ⟨t,ht,i⟩ := id sx
  ext z
  rw [Hom.zero_f, LinearMap.zero_apply]
  apply clear.spot_pair_ext U ht i
  · rw [map_zero, (clock.comm x y sx sy _ _).eq, Hom.mul_f, LinearMap.comp_apply]
    apply off
    refine Seen.spot_mono ?_ miss
    refine ⟨_, mul_nonneg (Real.exp_pos h).le (add_nonneg he.thick ht), ?_⟩
    let a := U.stepper (tack K x) t
    have c : F.Covers {seam x y e, a} (insert a S) := by
      apply Covers.ofGuards
      rintro _ (rfl|rfl) hn
      · exact (F.covers_subset (Set.subset_insert ..)).guard guard
      · exact F.guard_mem (Set.mem_insert _ _) hn
    have g := c.guard (v.cell_flip p ne he hue u over ht)
    simpa only [V,sub_add_cancel] using g.le (d - V.stepper (tack K y) (Real.exp h * (b+t)))
  · rw [map_zero, Hom.mul_f, LinearMap.comp_apply]
    exact off _ _ _ ((F.seen_insert _ ht).spot_mono (compl_le_compl (badgeSpot_cell p r))) _

end OAI.NumberTheory.Langlands.BlochKato.TP.Local.JS
