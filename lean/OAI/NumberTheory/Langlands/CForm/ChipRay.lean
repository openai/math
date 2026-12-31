module

public import OAI.NumberTheory.Langlands.CForm.Chip
public import OAI.NumberTheory.Langlands.Tits.TitsDefs
import OAI.NumberTheory.Langlands.BTEnergy

/-! # The ray of a chip -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.CForm
open scoped Ac
open EBT
universe u
variable [GenericSeed.{u}]
variable {C : Ac.{u}} [Abel C] [TauDepth C] [Measured C] [LengthComplete C]
variable {P : FG C}
variable (U : Sb P) (x : CForm P) {s t : ℝ}

theorem chip_bounds (ht : 0 ≤ t) : chip x U t ≤ eshift x t :=
  (chip_le ..).mpr ⟨by simpa using eshift_mono (le_refl x) ht,le_rfl⟩

theorem chip_mono {V : Sb P} {y : CForm P} (h : x ≤ y) (e : U ≤ V) (k : s ≤ t) :
    chip x U s ≤ chip y V t :=
  (chip_le ..).mpr ⟨h.trans (le_chip ..),restrict_le_of _ V.incl_monic (by simpa)
    ((mono_restrict _ (eshift_mono h k)).trans ((chip_le ..).mp le_rfl).2)⟩

theorem chip_nonpos (ht : t ≤ 0) : chip x U t = x := by
  refine le_antisymm ((chip_le ..).mpr ⟨le_rfl, mono_restrict _ ?_⟩) (le_chip ..)
  simpa using eshift_mono (le_refl x) ht

theorem restrict_chip (ht : 0 ≤ t) :
    restrict U.incl_monic (chip x U t) = eshift (restrict U.incl_monic x) t := by
  rw [← restrict_eshift]
  exact le_antisymm (mono_restrict _ (chip_bounds _ _ ht)) ((chip_le ..).mp le_rfl).2

theorem project_chip (t : ℝ) :
    project U.proj_epic (chip x U t) = project U.proj_epic x := by
  refine le_antisymm ?_ (mono_project _ (le_chip ..))
  rw [project_le, chip, integral_from_push]
  exact ⟨by simp; exact integral_zero .., integral_project_self ..⟩

theorem egap_chip {y : CForm P} (t : ℝ) :
    egap (chip x U t) (chip y U t) ≤ egap x y := by
  rcases le_total t 0 with ht | ht
  · rw [chip_nonpos _ _ ht,chip_nonpos _ _ ht]
  refine (egap_mono (chip_mono _ _ (le_sup_left (b := y)) le_rfl le_rfl) le_rfl).trans ?_
  rw [← egap_sup x y,egap_restrict_project U.short (chip_mono _ _ le_sup_right le_rfl le_rfl),
    egap_restrict_project U.short le_sup_right,restrict_chip _ _ ht, restrict_chip _ _ ht,
    project_chip,project_chip,egap_eshift]

/-- Call equality on a chip ray: for positive strikes it equals
the corresponding call on the restriction. -/
theorem egap_chip_call (hs : 0 ≤ s) {t : ℝ} {u : ℝ} (hu : 0 ≤ u) :
    egap (chip x U t) (eshift (chip x U s) u) =
      egap (eshift (restrict U.incl_monic x) t) (eshift (restrict U.incl_monic x) (s+u)) := by
  let b := eshift (chip x U s) u
  have h : x ≤ b := by simpa using eshift_mono (le_chip (x := x) U s) hu
  have e : restrict U.incl_monic b = eshift (restrict U.incl_monic x) (s+u) := by
    rw [show b = _ from rfl, restrict_eshift, restrict_chip _ _ hs,eshift_add]
  have eq : chip x U t ⊔ b = chip b U (t - (s+u)) := by
    refine eq_of_forall_ge_iff fun y => ?_
    rw [sup_le_iff,chip_le,chip_le, restrict_eshift,restrict_eshift,e,eshift_add,
      add_sub_cancel]
    exact ⟨fun a => ⟨a.2,a.1.2⟩,fun a => ⟨⟨h.trans a.1,a.2⟩,a.1⟩⟩
  change egap _ b = _
  rw [← egap_sup, eq]
  rcases le_total t (s+u) with k | k
  · rw [chip_nonpos _ _ (by linarith),egap_zero.mpr (eshift_mono le_rfl k),egap_zero.mpr le_rfl]
  rw [egap_restrict_project U.short (le_chip ..),restrict_chip _ _ (by linarith),project_chip,
    e,eshift_add, add_sub_cancel, egap_zero.mpr (le_refl (project _ _)),add_zero]


section Cell
open Set MeasureTheory
variable {o : CForm P} (p q : Cell o)

/-- Advance along a generic cut in the cell. -/
def chipPath (t : ℝ) : Cell o where
  val := chip p.val U t
  same := by
    rcases le_total t 0 with h|h
    · rw [chip_nonpos _ _ h]; exact p.same
    exact Same.between (le_chip ..) (chip_bounds _ _ h)
      p.same ((same_eshift ..).trans p.same)

omit [GenericSeed] in
private theorem dist_aux {X Y : Type*} [Lattice X] [Ranked X] [BT X]
    [Lattice Y] [Ranked Y] [BT Y] {x x' : X} {y y' : Y}
    (h : ∀ u, 0 ≤ u → gap x (shift x' u) ≤ gap y (shift y' u))
    (h' : ∀ u, 0 ≤ u → gap x' (shift x u) ≤ gap y' (shift y u)) :
    d₂ x x' ≤ d₂ y y' :=
  Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left (add_le_add
    (setIntegral_mono_on (BT.integrable_gap ..) (BT.integrable_gap ..) measurableSet_Ici h')
    (setIntegral_mono_on (BT.integrable_gap ..) (BT.integrable_gap ..) measurableSet_Ici h)) (by norm_num))

theorem dist_chipPath_le (t : ℝ) : dist (chipPath U p t) (chipPath U q t) ≤ dist p q := by
  have h (p q : Cell o) (u : ℝ) :
      gap (chipPath U p t) (shift (chipPath U q t) u) ≤ gap p (shift q u) := by
    rw [Cell.gap_eq, Cell.gap_eq]
    apply ENNReal.toReal_mono (Cell.finite _ _)
    change egap _ (eshift (chip _ _ _) _) ≤ _
    rw [← chip_eshift]
    exact egap_chip ..
  rw [dist_eq_d₂,dist_eq_d₂]
  exact dist_aux (fun _ _ => h ..) (fun _ _ => h ..)

private abbrev corePt := (0 : Cell (restrict U.incl_monic p.val))

private theorem gap_chipPath (hs : 0 ≤ s) (t : ℝ) {u : ℝ} (hu : 0 ≤ u) :
    gap (chipPath U p t) (shift (chipPath U p s) u) =
      gap (shift (corePt U p) t) (shift (shift (corePt U p) s) u) := by
  rw [Cell.gap_eq,shift_shift,Cell.gap_eq]
  exact congrArg ENNReal.toReal (egap_chip_call _ _ hs hu)

theorem dist_chipPath (hs : 0 ≤ s) (ht : 0 ≤ t) :
    dist (chipPath U p s) (chipPath U p t) = |s - t| * √(rk U) := by
  have e : rk U = BT.mass (Cell (restrict U.incl_monic p.val)) :=
    LForm.mass.symm
  rw [dist_eq_d₂,e,mul_comm,← d₂_shift_shift_self (corePt U p)]
  exact le_antisymm
    (dist_aux (fun _ h => (gap_chipPath _ _ ht _ h).le) (fun _ h => (gap_chipPath _ _ hs _ h).le))
    (dist_aux (fun _ h => (gap_chipPath _ _ ht _ h).ge) (fun _ h => (gap_chipPath _ _ hs _ h).ge))

theorem rk_chipPath (ht : 0 ≤ t) : rk (chipPath U p t) = rk p + rk U * t := by
  have e : rk U = BT.mass (Cell (restrict U.incl_monic p.val)) := LForm.mass.symm
  have h := gap_chipPath U p (s := 0) le_rfl t (u := 0) le_rfl
  rw [shift_zero,shift_zero,shift_zero,
    show chipPath U p 0 = p from Cell.ext (chip_nonpos _ _ le_rfl)] at h
  have l : p ≤ chipPath U p t := le_chip ..
  have r : corePt U p ≤ shift (corePt U p) t := by
    simpa using shift_mono (le_refl (corePt U p)) ht
  rw [gap, inf_eq_right.mpr l,gap,inf_eq_right.mpr r,rk_shift,← e] at h
  linarith

/-- Direction of a generic cut. -/
def chipRay (U : Sb P) (o : CForm P) : Tits (Cell o) where
  ray := chipPath U
  ray_nonpos _ _ ht := Cell.ext (chip_nonpos _ _ ht)
  ray_dist_le := dist_chipPath_le _
  exists_speed := ⟨_,Real.sqrt_nonneg (rk U), fun p _ _ => dist_chipPath _ p⟩

@[simp] theorem val_chipRay (t : ℝ) :
    ((chipRay U o).ray p t).val = chip p.val U t := rfl

end Cell
end OAI.NumberTheory.Langlands.CForm
