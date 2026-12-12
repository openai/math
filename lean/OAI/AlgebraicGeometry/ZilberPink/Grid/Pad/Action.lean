module

public import OAI.AlgebraicGeometry.ZilberPink.Grid.Pad.Product

/-!
This follows the Hodge grid (§§L1–3) and wire calculus (§F) of the Zilber–Pink
manuscript and uses the formalization of *Arithmetic estimates*.
-/

@[expose] public noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink.Grid.PadCalculus
open OAI.NumberTheory.Transcendence.PeriodBounds

open Nonstandard ValuedLattice
variable [M : World] [Arith M] [BandRules M]
variable {k : ★ ℝ} {a : ★ Arena} {t : Temp} {b : PadCalculus k a t}

open Matrix

section
variable {I : Type} [FrameIx I] [Fintype I] [DecidableEq I]
variable {g : Matrix I I (★ ℂ)} (hg : g.det ≠ 0)
include hg

theorem play_le_play {X Y : b.Orb I} : play g X ≤ play g Y ↔ X ≤ Y := by
  rw [← gap_zero,gap_play hg,gap_zero]

theorem play_mono : Monotone (play (b := b) g) := fun _ _ => (play_le_play hg).mpr

omit [FrameIx I] [BandRules M] in
lemma inv_det_ne : g⁻¹.det ≠ 0 := by
  simpa [det_nonsing_inv] using hg

theorem play_inv_play (X : b.Orb I) : play g⁻¹ (play g X) = X := by
  rw [← play_mul (inv_det_ne hg) hg,nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hg),play_one]

theorem play_play_inv (X : b.Orb I) : play g (play g⁻¹ X) = X := by
  rw [← play_mul hg (inv_det_ne hg),mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hg),play_one]

def playIso (hg : g.det ≠ 0) : b.Orb I ≃o b.Orb I where
  toFun := play g
  invFun := play g⁻¹
  left_inv := play_inv_play hg
  right_inv := play_play_inv hg
  map_rel_iff' := play_le_play hg

theorem play_le {X Y : b.Orb I} : play g X ≤ Y ↔ X ≤ play g⁻¹ Y :=
  (playIso hg).le_symm_apply.symm

theorem le_play {X Y : b.Orb I} : Y ≤ play g X ↔ play g⁻¹ Y ≤ X :=
  (playIso hg).symm.le_symm_apply

theorem play_sup (X Y : b.Orb I) : play g (X ⊔ Y) = play g X ⊔ play g Y :=
  (playIso hg).map_sup X Y

theorem play_inf (X Y : b.Orb I) : play g (X ⊓ Y) = play g X ⊓ play g Y :=
  (playIso hg).map_inf X Y

omit hg

def act (g : GL I (★ ℂ)) : b.Orb I ≃o b.Orb I := playIso g.det_ne_zero

theorem act_apply (g : GL I (★ ℂ)) (X : b.Orb I) : act g X = play g X := rfl

@[simp] theorem act_one (X : b.Orb I) : act 1 X = X := play_one X

theorem act_mul (g h : GL I (★ ℂ)) (X : b.Orb I) : act (g*h) X = act g (act h X) :=
  play_mul g.det_ne_zero h.det_ne_zero X

@[simp] theorem act_symm (g : GL I (★ ℂ)) : (act (b := b) g).symm = act g⁻¹ := by
  ext X
  rw [← OrderIso.apply_eq_iff_eq (act g),OrderIso.apply_symm_apply, ← act_mul,mul_inv_cancel,act_one]

@[simp] theorem gap_act (g : GL I (★ ℂ)) (X Y : b.Orb I) :
    gap (act g X) (act g Y) = gap X Y :=
  gap_play g.det_ne_zero X Y

theorem ht_act (g : GL I (★ ℂ)) (X : b.Orb I) :
    tally (act g X) = tally X + 2 * zoom (sLog k) (sLog (cnorm g.val.det)) :=
  ht_play g.det_ne_zero X

end

variable {I : Type} [FrameIx I] [Finite I]

@[gcongr] theorem conj_mono : Monotone (conj (b := b) (I := I)) := by
  intro X Y le
  rw [le_iff]
  intro K
  obtain ⟨f,_,p⟩ := b.band_conj K I
  rw [p,p]
  exact push_mono _ (band_mono K le)

@[simp] theorem conj_le_conj {X Y : b.Orb I} : conj X ≤ conj Y ↔ X ≤ Y :=
  ⟨fun h => by simpa using conj_mono h, fun h => conj_mono h⟩

def conjIso : b.Orb I ≃o b.Orb I where
  toFun := conj
  invFun := conj
  left_inv := conj_conj
  right_inv := conj_conj
  map_rel_iff' := conj_le_conj

@[simp] theorem conj_sup (X Y : b.Orb I) : conj (X ⊔ Y) = conj X ⊔ conj Y :=
  conjIso.map_sup X Y

@[simp] theorem conj_inf (X Y : b.Orb I) : conj (X ⊓ Y) = conj X ⊓ conj Y :=
  conjIso.map_inf X Y

@[simp] theorem gap_conj (X Y : b.Orb I) : gap (conj X) (conj Y) = gap X Y := by
  simp only [gap, ← conj_sup,ht_conj]

@[simp] theorem size_band_conj (K : Band) (X : b.Orb I) :
    size (band K (conj X)) = size (band K X) := by
  obtain ⟨f,h,p⟩ := b.band_conj K I
  rw [p,size_push_inj h.inj]

theorem Resolved.conj {K : Band} {X Y : b.Orb I} (r : Resolved K X Y) :
    Resolved K (conj X) (conj Y) :=
  ⟨conj_mono r.le, by simp [r.eq]⟩

end OAI.AlgebraicGeometry.ZilberPink.Grid.PadCalculus
