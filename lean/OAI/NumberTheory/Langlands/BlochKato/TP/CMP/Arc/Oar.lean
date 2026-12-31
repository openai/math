module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Illustrated
public import OAI.NumberTheory.Langlands.BlochKato.TP.CMP.Arc.Float
public import OAI.NumberTheory.Langlands.BlochKato.TP.CMP.Benchmark
import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Seam.SeamLip

/-!
# Single-color arcs as tests
-/

@[expose] public section

noncomputable section
open scoped Classical
namespace OAI.NumberTheory.Langlands.BlochKato.TP.CMP

open Studio
open scoped DC

namespace Arc

open TopologicalSpace

abbrev verte (i) := (Fan.vertex i).test

/-- Two-axis arc with a clopen tint. -/
def oar (i j : ℕ) (C : Clopens (AbsGal ℚ)) (w : Win) : Test where
  root := i
  face := {i,j}
  rooted := by simp
  win := Function.update (fun _ => 0) j w
  tint := fun _ => C

variable {i j : ℕ} {C : Clopens (AbsGal ℚ)} {B : ℝ} {w : Win}

lemma oar_leaves (ne : i ≠ j) : (oar i j C w).leaves = {j} := by
  simp [oar,Fan.leaves,ne]

lemma oar_Labels (ne : i ≠ j) (φ) :
    φ ∈ (oar i j C w).labels ↔ φ j * (φ i)⁻¹ ∈ C := by
  simp [Test.labels,oar_leaves ne]
  rfl

lemma oar_short (ne : i ≠ j) (h : w.Short B) : (oar i j C w).Short B := by
  simp [Fan.Short,oar_leaves ne]
  simpa [oar]

lemma oar_mono (ne : i ≠ j) : Monotone (oar i j C) := by
  intro x y h
  refine ⟨Fan.mk_le le_rfl ?_,fun _ => id⟩
  simpa [ne]

abbrev Chip (N : Level) := AbsGal ℚ ⧸ N.toSubgroup

abbrev chip (N : Level) : AbsGal ℚ →* Chip N := QuotientGroup.mk' _

lemma chip_lc (N) : IsLocallyConstant (chip N) :=
  fun _ => (isOpen_discrete _).preimage QuotientGroup.continuous_mk

variable {N : Level}

/-- Recording root against leaf (inverse of the star hue). -/
def wheel (u : Chip N) : Clopens (AbsGal ℚ) :=
  ⟨{g | chip N g = u⁻¹},(isClopen_discrete {u⁻¹}).preimage QuotientGroup.continuous_mk⟩

lemma wheel_Labels (u : Chip N) (ne : i ≠ j) (φ) :
    φ ∈ (oar i j (wheel u) w).labels ↔ chip N (φ i * (φ j)⁻¹) = u := by
  rw [oar_Labels ne]
  change chip N _ = _ ↔ _
  rw [← inv_inj,← map_inv]
  simp

variable (K : Type) [Group K] [TopologicalSpace K] [GalCompact K]

@[simp] lemma oar_edge :
    (oar i j C w).edge K j = (w.run K).tint C := by simp [Test.edge,oar]

def cask (N : Level) : OpenNormalSubgroup K :=
  ⟨N.toOpenSubgroup.comap (GalCompact.gal K) (GalCompact.gal K).continuous,
    Subgroup.Normal.comap (inferInstanceAs N.toSubgroup.Normal) _⟩

def back (u : Chip N) : K :=
  (GalCompact.gal_surjective K u⁻¹.out).choose

lemma back_in (u : Chip N) : GalCompact.gal K (back K u) ∈ wheel u := by
  rw [back,(GalCompact.gal_surjective K _).choose_spec]
  exact Quotient.out_eq _

variable {K} {u : Chip N}

lemma cask_iff (k : K) :
    (back K u)⁻¹ * k ∈ cask K N ↔ GalCompact.gal K k ∈ wheel u := by
  change GalCompact.gal K _ ∈ N.toSubgroup ↔ chip N _ = u⁻¹
  rw [map_mul,map_inv,← QuotientGroup.eq]
  exact eq_comm.trans (by rw [← show chip N (GalCompact.gal K (back K u)) = _ from back_in K u]; rfl)

abbrev Bottle (K : Type) [Group K] [TopologicalSpace K] [GalCompact K] (u : Chip N) (B) :=
  Swell (cask K N) (back K u) B

def glass (a : Bottle K u B) : Win where
  f t := a.val (Multiplicative.ofAdd t, back K u)
  nonneg _ := a.property.1.nonneg _
  smooth := by exact Seam.smooth a.val _
  compact := by
    obtain ⟨l,r,_,h⟩ := a.property.2
    exact HasCompactSupport.of_support_subset_isCompact isCompact_Icc (fun _ m => h _ m)

lemma glass_short (a : Bottle K u B) : (glass a).Short B := by
  obtain ⟨l,r,d,h⟩ := a.property.2
  exact ⟨l,r,d,fun t m => h (_,_) m.ne'⟩

lemma in_glass (a : Bottle K u B) :
    ((glass a).run K).tint (wheel u) = a.val := by
  ext ⟨t,k⟩
  rw [Seam.tint_apply]
  split
  · next h =>
    have l := a.property.1.level t (back K u) _ ((cask_iff k).mpr h)
    rw [mul_inv_cancel_left] at l
    exact l.symm
  · next h =>
    exact (not_ne_iff.mp (fun n => h ((cask_iff k).mp (a.property.1.mono _ n)))).symm

lemma in_cut [MeasurableSpace K] [BorelSpace K] (ne : i ≠ j) (a : Bottle K u B) :
    (oar i j (wheel u) (glass a)).cut K = {warp i j a.val} := by
  simp [Test.cut,oar_leaves ne,in_glass]; rfl

lemma tint_short (K : Type) [Group K] [TopologicalSpace K] [GalCompact K]
    (C) (h : w.Short B) :
    ((w.run K).tint C).Short B := by
  obtain ⟨l,r,d,h⟩ := h
  refine ⟨l,r,d,fun z m => h _ (lt_of_le_of_ne' (w.nonneg _) ?_)⟩
  intro k
  simp [Seam.tint_apply,k] at m

lemma fill (K : Type) [Group K] [TopologicalSpace K] [GalCompact K]
    (u : Chip N) (h : w.Short B) :
    ∃ a : Bottle K u B, glass a = w := by
  refine ⟨⟨_,⟨Seam.tint_nonneg (wheel u) (w.run_nonneg K),?_,?_,?_⟩,tint_short K _ h⟩,?_⟩
  · refine HasCompactSupport.of_support_subset_isCompact (w.run_compact K) (fun z m => ?_)
    apply subset_tsupport
    intro k
    exact m (by rw [Seam.tint_apply]; split; exact k; rfl)
  · intro s g k m
    have e : chip N (GalCompact.gal K k) = 1 := (QuotientGroup.eq_one_iff _).mpr m
    have t : TimeGroup.gal K (s,g*k) ∈ wheel u ↔ TimeGroup.gal K (s,g) ∈ wheel u := by
      change chip N (GalCompact.gal K (g*k)) = _ ↔ _
      rw [map_mul,map_mul,e,mul_one]; rfl
    rw [Seam.tint_apply,Seam.tint_apply]
    simp only [t]
    rfl
  · intro z m
    apply (cask_iff _).mpr
    exact of_not_not (fun n => m (by rw [Seam.tint_apply]; exact ite_eq_right n))
  · ext t
    change (w.run K).tint (wheel u) _ = _
    rw [Seam.tint_apply]
    split
    · rfl
    · next n => exact (n (back_in K u)).elim

end Arc
end OAI.NumberTheory.Langlands.BlochKato.TP.CMP
