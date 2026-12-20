module
public import OAI.NumberTheory.BSD.RADCOM.C04.Jet.Rig

/-!
# Cone independence over the box
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.Jet

open First OAI.NumberTheory.HeckeWeil.AR C04.FA Tape Set Filter Topology
open scoped ENNReal

namespace Bargain

variable {κ : Type} [Fintype κ]


private lemma fleet {L : Type*} [RankLat L] (b : L) (s o : κ → L)
    (ho : iSupIndep o)
    (hcov : ∑ j, len (o j ⊓ b) = len b)
    (hlo : ∀ j, o j ⊓ b ≤ s j) (hhi : ∀ j, s j ≤ o j ⊔ b) :
    b ≤ ⨆ j, s j ∧
    len (b ⊔ ⨆ j, s j) - len b = ∑ j, (len (b ⊔ s j) - len b) := by
  have hc : ⨆ j, o j ⊓ b = b :=
    eq_of_len (iSup_le fun _ => inf_le_right)
      ((ho.mono (fun _ => inf_le_left)).len_iSup.trans hcov).ge
  refine ⟨hc.ge.trans (iSup_mono hlo), ?_⟩
  let z j := (b ⊔ s j) ⊓ o j
  have hz (j) : z j ⊔ b = b ⊔ s j := by
    rw [show z j ⊔ b = _ from inf_sup_assoc_of_le _ le_sup_left]
    exact inf_eq_left.mpr (sup_le le_sup_right (hhi j))
  have hb : b ≤ ⨆ j, z j :=
    hc.ge.trans (iSup_mono fun _ => le_inf (inf_le_right.trans le_sup_left) inf_le_left)
  have he : ⨆ j, z j = b ⊔ ⨆ j, s j := by
    apply le_antisymm
    · exact iSup_le fun j => inf_le_left.trans (sup_le_sup le_rfl (le_iSup s j))
    exact sup_le hb (iSup_le fun j =>
      le_sup_right.trans ((hz j).ge.trans (sup_le (le_iSup z j) hb)))

  have H := ho.gap_iSup (x := z) (y := fun j => o j ⊓ b)
    (fun _ => inf_le_right) (fun _ => inf_le_left)
  rw [hc, gap_eq, inf_eq_right.mpr hb, he] at H
  refine H.trans (Finset.sum_congr rfl fun j _ => ?_)
  rw [← hz, ← gap_eq_sup, gap_eq, gap_eq,
    ← inf_assoc, inf_eq_left.mpr (show z j ≤ o j from inf_le_right)]

private lemma lim_indep {Ω : Type} {l : Filter Ω} [l.NeBot] {L : Ω → Type*} {M : Type*}
    [∀ i, RankLat (L i)] [RankLat M] (c : RankCone l L M)
    (x : κ → ∀ i, L i)
    (h : ∀ᶠ i in l, len (⨆ j, x j i) = ∑ j, len (x j i)) :
    iSupIndep (fun j => c.lim (x j)) := by
  have hm : c.lim (⨆ j, x j) = ⨆ j, c.lim (x j) := by
    rw [← Finset.sup_univ_eq_iSup, ← Finset.sup_univ_eq_iSup]
    exact map_finset_sup c.hom _ _
  rw [iSupIndep_iff_len, ← hm]
  refine tendsto_nhds_unique (c.tendsto_len' _)
    ((tendsto_finsetSum _ fun j _ => c.tendsto_len' (x j)).congr' ?_)
  exact h.mono fun _ hi => (by dsimp only; rwa [iSup_apply, eq_comm])


namespace Stage

variable {E : Curve} {k : ℕ} {C D a w : ℝ} {c : C04.FA.Color E k}
variable [JetRowThm] [GeometryAPI]
variable (G : Stage C D a c w) (R : Rig a) (hw : R.outer.mass ≤ w)
include hw

lemma sail_inside (P : Label E k) :
    G.run (R.sail P) ≤ G.run (brim R.outer P R.d) ⊔ G.run (bare R.B) := by
  rw [run, run, run, ← G.X.cone.lim_sup]
  apply G.X.cone.mono
  filter_upwards [G.base] with n ⟨_,h⟩
  rw [← G.hull_eq R P h hw]
  apply le_trans _ (h.page.event_union hw _ (named h.sub P)
    ((brim R.outer P R.d).desc _) ((R.hull P).desc _)).le
  apply h.page.event_le hw le_rfl _ (named h.sub P) ((R.sail P).desc _)
  · exact fun _ _ _ he => Or.imp id (fun ht => he.trans ht)
  · intro u _ y _ hit
    rcases le_total u R.B.h with hle|hle
    · exact .inr hle
    · exact .inl (R.hit_outside hle hit)

omit [GeometryAPI] in
lemma brim_restrict (P : Label E k) :
    G.run (brim R.outer P R.d) ⊓ G.run (bare R.B) = G.run (brim R.B P R.d) := by
  rw [run, run, ← G.X.cone.lim_inf]
  apply G.X.cone.congr
  filter_upwards [G.base] with n ⟨_,h⟩
  rw [G.cut_bare n (R.narrow hw)]
  exact h.page.event_restrict hw R.le Subset.rfl (named h.sub P) ((brim R.outer P R.d).desc _)


lemma flotilla (P : κ → Label E k) (inj : Function.Injective P)
    (card : Fintype.card κ * R.d = a) :
    let b := G.run (bare R.B)
    let s := fun j => G.run (R.sail (P j))
    b ≤ ⨆ j, s j ∧
    len (b ⊔ ⨆ j, s j) - len b = ∑ j, (len (b ⊔ s j) - len b) := by
  refine fleet _ _ (fun j => G.run (brim R.outer (P j) R.d)) ?_ ?_ ?_
    (fun j => G.sail_inside R hw (P j))
  · unfold run
    apply lim_indep
    filter_upwards [G.base] with n ⟨_,h⟩
    exact h.page.geo.front_free hw _ _ _ (fun j _ => rational h.sub (P j))
      (fun _ _ => Subtype.val_injective.comp inj) (fun _ => R.d) (fun _ => R.pos.le)
      (by rw [h.span]; simpa using card.le)
  · simp only [G.brim_restrict R hw,
      G.len_brim _ (R.narrow hw) ⟨R.pos.le,R.lt.le⟩, G.len_bare (R.narrow hw),
      Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    rw [mul_left_comm, ← mul_div_assoc, card, div_self G.pos.ne', mul_one]
  · intro j
    rw [G.brim_restrict R hw]
    apply (G.brim_le R _ (R.narrow hw)).trans
    rw [← G.run_piece R _ hw]
    exact inf_le_left

end Stage
end Bargain

end OAI.NumberTheory.BSD.RADCOM.Jet
