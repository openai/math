module

public import OAI.NumberTheory.BSD.RADCOM.C04.Slot.SharpDefs
public import OAI.NumberTheory.BSD.RADCOM.C03.Loc.Loss.Sum
public import OAI.NumberTheory.BSD.RADCOM.C03.Loc.Loss.Defect
public import OAI.NumberTheory.BSD.RADCOM.C03.Loc.Loss.Generic

/-!
# Total defect along isogenies
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BSD.RADCOM.Coh.Isogeny
open Sheet Coh Filter Topology

variable {W : Coh} [W.Strict]

variable {A B C D : W.C.Ob} {f g : W.C.Arr} (hf : W.Isogeny A B f)
  (hg : W.Isogeny B C g) (v : W.Place)
include hf

theorem defect_le_total {d : ℝ} (hd : 0 ≤ d) : v.defect d f ≤ v.totalDefect f :=
  v.defect_le_total hf.on.tgt hf.target hd

theorem total_le : v.totalDefect f ≤ W.d B - W.d A :=
  ciSup_le fun d ↦ (v.defect_le_loss d.prop hf.on.tgt hf.target).trans_eq hf.loss

theorem total_nonneg : 0 ≤ v.totalDefect f :=
  v.totalDefect_nonneg hf.on.tgt hf.target

theorem total_zero_iff : v.totalDefect f = 0 ↔ v.LocalIso f := by
  constructor
  · intro e d hd
    exact (hf.defect_zero v hd).mp
      (le_antisymm ((hf.defect_le_total v hd).trans_eq e)
        (v.defect_nonneg hd hf.on.tgt hf.target))
  · exact fun l ↦ le_antisymm
      (ciSup_le fun d ↦ ((hf.defect_zero v d.prop).mpr (l _ d.prop)).le) (hf.total_nonneg v)

section
include hg

theorem total_comp_le :
    v.totalDefect (g ⊚ f) ≤ v.totalDefect g + v.totalDefect f := by
  refine ciSup_le ?_
  rintro ⟨d,hd⟩
  refine le_trans ?_ (add_le_add (hg.defect_le_total v hd) (hf.defect_le_total v hd))
  change v.defect d _ ≤ _
  rwₒ [(hg.comp hf).defect_eq_ker v hd, hf.defect_eq_ker v hd, hg.defect_eq_ker v hd,
    Place.redArr_comp, Arr.ker_comp, W.charge.comap]
  exact add_le_add ((v.tor_red hd B).strict.mono_le (by wt) inf_le_right) le_rfl

theorem total_post (l : v.LocalIso g) : v.totalDefect (g ⊚ f) = v.totalDefect f := by
  unfold Place.totalDefect
  congr 1
  funext d
  rwₒ [(hg.comp hf).defect_eq_ker v d.prop, hf.defect_eq_ker v d.prop,Place.redArr_comp,
    (l _ d.prop).mono.ker_comp]

theorem total_pre (l : v.LocalIso f) : v.totalDefect (g ⊚ f) = v.totalDefect g := by
  unfold Place.totalDefect
  congr 1
  funext d
  rwₒ [v.defect_of_eta_epi d.prop (hg.comp hf).on.tgt hg.target (hg.comp hf).generic.epi,
    v.defect_of_eta_epi d.prop hg.on.tgt hg.target hg.generic.epi,Place.redArr_comp,
    (l _ d.prop).epi.im_comp]

end

theorem total_square {i j f' : W.C.Arr}
    (hi : W.Isogeny A C i) (hj : W.Isogeny B D j)
    (hf' : W.Isogeny C D f')
    (li : v.LocalIso i) (lj : v.LocalIso j)
    (e : j ⊚ f = f' ⊚ i) :
    v.totalDefect f = v.totalDefect f' := by
  rw [← hf.total_post hj v lj, e, hi.total_pre hf' v li]

end OAI.NumberTheory.BSD.RADCOM.Coh.Isogeny
