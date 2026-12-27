module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.AQSupport
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Refinement.Palette
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.CellGlass
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Refinement.PaletteTower

/-!
# Rational and tower glasses

We put the plus palette on physical names by ignoring axis 0:
it is reserved in the refinement. Thus comparison with ordinary
support is for sets avoiding 0, e.g. live palettes.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory

namespace BSD.P2.Realization
open Log P3 P4

variable (R : Realization) [R.World] (p : Nat.Primes)

/-- Plus palette on reductions (physical names excluding 0). -/
def modPlus (n : ℕ) : Support ℝ (End (R.Wmod (p.val ^ n))) where
  atSet s := (R.refine p).palettePlus n (Subtype.val ⁻¹' s)
  mono _ _ h := ((R.refine p).palettePlus n).mono (Set.preimage_mono h)
  commute h := ((R.refine p).palettePlus n).commute (Disjoint.preimage _ h)

theorem modPlus_apply (n) (s : Set ℝ) :
    R.modPlus p n s = (R.refine p).palettePlus n (Subtype.val ⁻¹' s) := rfl

theorem modPlus_image (n) (s : Set (Refinement.Axis 0)) :
    R.modPlus p n (Subtype.val '' s) = (R.refine p).palettePlus n s := by
  rw [modPlus_apply, Set.preimage_image_eq _ Subtype.val_injective]

theorem modPlus_live_apply (n) (s : Set ℝ) :
    (R.modPlus p n).live s = (R.refine p).palettePlus n (phy '' s) :=
  R.modPlus_image p ..

theorem le_modPlus (n) {s} (hs : 0 ∉ s) :
    R.paletteMod (p.val ^ n) s ≤ R.modPlus p n s := by
  have e : Subtype.val '' (Subtype.val ⁻¹' s : Set (Refinement.Axis 0)) = s :=
    Set.Subset.antisymm (Set.image_preimage_subset ..)
      (fun x hx ↦ ⟨⟨x, by rintro rfl; contradiction⟩, hx, rfl⟩)
  rw [←e,modPlus_image]
  exact (R.refine p).le_plus ..

theorem modPlus_le (n) (s) :
    R.modPlus p n s ≤ R.paletteMod (p.val ^ n) (insert 0 s) :=
  ((R.refine p).plus_le ..).trans ((R.paletteMod _).mono
    (Set.insert_subset_insert (Set.image_preimage_subset ..)))

theorem red_mem_modPlus {m n} (h : m ≤ n) {s x} (hx : x ∈ R.modPlus p n s) :
    R.red (pow_dvd_pow p.val h) x ∈ R.modPlus p m s :=
  (R.refine p).red_mem h hx

def FsupportPlus (s : Set ℝ) : Subalgebra ℚ_[p] (R.F p) :=
  (R.tower p).support (fun k ↦ R.modPlus p k s)

def paletteFPlus : Log.Support ℝ (R.F p) :=
  (R.tower p).palette (R.modPlus p)

def paletteFiPlus : Log.Support ℝ (R.Fi p) :=
  (R.tower p).paletteInt (R.modPlus p)

variable {s : Set ℝ}

theorem mem_paletteFPlus (x : R.F p) :
    x ∈ R.paletteFPlus p s ↔ x ∈ R.FsupportPlus p s := .rfl

theorem mem_paletteFiPlus (x : R.Fi p) :
    x ∈ R.paletteFiPlus p s ↔ ∀ k, R.redF p k x ∈ R.modPlus p k s := .rfl

theorem mem_paletteFiPlus_live (x : R.Fi p) :
    x ∈ (R.paletteFiPlus p).live s ↔
      ∀ k, R.redF p k x ∈ (R.refine p).palettePlus k (phy '' s) := by
  simp_rw [← modPlus_live_apply]
  rfl

theorem FsupportPlus_mono : Monotone (R.FsupportPlus p) :=
  fun _ _ h ↦ (R.paletteFPlus p).mono h

theorem FsupportPlus_comm {t} (h : Disjoint s t)
    {x y : R.F p} (hx : x ∈ R.FsupportPlus p s) (hy : y ∈ R.FsupportPlus p t) :
    Commute x y :=
  (R.paletteFPlus p).commute h _ hx _ hy

theorem mem_paletteFPlus_of_int {x : R.Fi p} (hx : x ∈ R.paletteFiPlus p s) :
    (x : R.F p) ∈ R.paletteFPlus p s :=
  (R.tower p).mem_palette_of_int (R.modPlus p) x hx

theorem le_paletteFPlus (hs : 0 ∉ s) :
    R.paletteF p s ≤ R.paletteFPlus p s :=
  (R.tower p).support_mono (fun k ↦ R.le_modPlus p k hs)

theorem le_paletteFiPlus (hs : 0 ∉ s) :
    R.paletteFi p s ≤ R.paletteFiPlus p s :=
  (R.tower p).intSupport_mono (fun k ↦ R.le_modPlus p k hs)

theorem paletteFPlus_le (s) :
    R.paletteFPlus p s ≤ R.paletteF p (insert 0 s) :=
  (R.tower p).support_mono (fun k ↦ R.modPlus_le p k s)

theorem paletteFiPlus_le (s) :
    R.paletteFiPlus p s ≤ R.paletteFi p (insert 0 s) :=
  (R.tower p).intSupport_mono (fun k ↦ R.modPlus_le p k s)

theorem le_FsupportPlus (hs : 0 ∉ s) :
    R.Fsupport p s ≤ R.FsupportPlus p s :=
  R.le_paletteFPlus p hs

theorem FsupportPlus_le (s) :
    R.FsupportPlus p s ≤ R.Fsupport p (insert 0 s) :=
  R.paletteFPlus_le p s

theorem le_paletteFPlus_live (s) :
    (R.paletteF p).live s ≤ (R.paletteFPlus p).live s :=
  R.le_paletteFPlus p (zero_notMem_physical _)

theorem le_paletteFiPlus_live (s) :
    (R.paletteFi p).live s ≤ (R.paletteFiPlus p).live s :=
  R.le_paletteFiPlus p (zero_notMem_physical _)


theorem FsupportPlus_saturated (s) :
    (R.tower p).Saturated (fun k ↦ R.modPlus p k s) :=
  (R.refine p).saturated _

theorem mem_FsupportPlus (x : R.Fi p) :
    (x : R.F p) ∈ R.FsupportPlus p s ↔
      ∀ k, R.redF p k x ∈ R.modPlus p k s :=
  (R.FsupportPlus_saturated p s).iff x

@[simp] theorem coe_mem_paletteFPlus (x : R.Fi p) :
    (x : R.F p) ∈ R.paletteFPlus p s ↔ x ∈ R.paletteFiPlus p s :=
  R.mem_FsupportPlus p x

end BSD.P2.Realization

namespace BSD.P4
open Log P2

namespace Glaze

variable (R : Realization) (p : Nat.Primes)

abbrev rat : Glaze where
  K := R.AQ
  palette := R.paletteAQ
  plot := R.W.plotAQ

abbrev tower : Glaze where
  K := R.F p
  palette := R.paletteF p
  plot := R.plotF p

abbrev towerInt : Glaze where
  K := R.Fi p
  palette := R.paletteFi p
  plot := R.plotFi p

variable [R.World]

abbrev towerPlus : Glaze where
  K := R.F p
  palette := R.paletteFPlus p
  plot := R.plotF p

abbrev towerIntPlus : Glaze where
  K := R.Fi p
  palette := R.paletteFiPlus p
  plot := R.plotFi p

end Glaze

namespace Glass

variable (R : Realization) (p : Nat.Primes)

abbrev rat : Glass R :=
  ⟨Glaze.rat R, R.W.aAQHom, fun _ _ h ↦ h⟩

abbrev ratTower : (rat R).Over :=
  ⟨Glaze.tower R p, R.afHom p, fun _ x h ↦ (R.af_mem_paletteF p x).mpr h⟩

abbrev towerInt : Glass R :=
  ⟨Glaze.towerInt R p, R.afiHom p, fun _ x h ↦ (R.afi_mem_paletteFi p x).mpr h⟩

abbrev towerInc : (towerInt R p).Over :=
  ⟨Glaze.tower R p, R.fiHom p, fun _ x h ↦ (R.coe_mem_paletteF p x).mpr h⟩

/-- Via AQ, for strict agreement along that route. -/
abbrev tower : Glass R :=
  (rat R).trans (ratTower R p)

theorem tower_eq :
    (towerInt R p).trans (towerInc R p) = tower R p := by
  unfold tower
  unfold Glaze.Chg.trans
  congr 1
  exact R.afiHom_trans_fiHom p

theorem rat_f : (rat R).f = R.W.aAQ := rfl

theorem ratTower_f : (ratTower R p).f = R.af p := rfl

theorem towerInt_f : (towerInt R p).f = R.afi p := rfl

theorem towerInc_f : (towerInc R p).f = (R.fi p).subtype := rfl

theorem tower_f : (tower R p).f = (R.af p).comp R.W.aAQ := rfl


variable [R.World]

abbrev withPalette (g : Glaze) (s : Support ℝ g.K) (h : ∀ t, g.live t ≤ s.live t) : g.Chg :=
  ⟨{ g with palette := s }, PlotHom.id _, fun t _ hx ↦ h t hx⟩

abbrev allowPlus : (tower R p).Over :=
  withPalette (Glaze.tower R p) (R.paletteFPlus p) (R.le_paletteFPlus_live p)

abbrev allowIntPlus : (towerInt R p).Over :=
  withPalette (Glaze.towerInt R p) (R.paletteFiPlus p) (R.le_paletteFiPlus_live p)

abbrev towerIntPlus : Glass R :=
  (towerInt R p).trans (allowIntPlus R p)

abbrev towerPlus : Glass R :=
  (tower R p).trans (allowPlus R p)

abbrev ratTowerPlus : (rat R).Over :=
  (ratTower R p).trans (allowPlus R p)

abbrev towerIncPlus : (towerIntPlus R p).Over :=
  ⟨Glaze.towerPlus R p, R.fiHom p, fun _ _ h ↦ R.mem_paletteFPlus_of_int p h⟩

theorem towerPlus_eq_rat :
    (rat R).trans (ratTowerPlus R p) = towerPlus R p := rfl

theorem towerPlus_eq :
    (towerIntPlus R p).trans (towerIncPlus R p) = towerPlus R p := by
  unfold towerIntPlus towerPlus Glaze.Chg.trans
  congr 1
  exact R.afiHom_trans_fiHom p

end Glass
end BSD.P4

end OAI.NumberTheory.BirchSwinnertonDyer
