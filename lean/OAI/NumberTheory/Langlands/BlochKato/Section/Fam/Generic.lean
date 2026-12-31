module

public import OAI.NumberTheory.Langlands.BlochKato.Section.Fam.Boundary
public import OAI.NumberTheory.Langlands.BlochKato.Section.Gap.Realization

/-!
# Generic cuts

The rank completion of the generic gap, with the map from F and
its right adjoint. `Actual` cuts have actual representatives.

-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.Section

open Filter Set Topology
open scoped RankMetric ENNReal

namespace Fam

variable {D : DivSys} (F : Fam D)

theorem finite_genGap : F.genGap.Finite := ⟨F.genGap_finite⟩

/-- A choice of rank completion (implementation detail). -/
def genChoice : F.genGap.Realization := Classical.choice F.finite_genGap.realization

/-- Generic cuts. -/
def Generic := F.genChoice.carrier

instance : CompleteLattice F.Generic := F.genChoice.lattice
instance : Ranked F.Generic := F.genChoice.ranked
instance : MetricSpace F.Generic := F.genChoice.metric
instance : RankMetric F.Generic := F.genChoice.compat
instance : CutOK F.Generic := F.genChoice.ok
instance : CompleteSpace F.Generic := by infer_instance

/-- The generic cut of a family. -/
def gen : F → F.Generic := F.genChoice.proj

theorem dense_gen : DenseRange F.gen := F.genChoice.dense

@[simp] theorem gen_sup (x y) : F.gen (x ⊔ y) = F.gen x ⊔ F.gen y := F.genChoice.proj_sup ..
@[simp] theorem gen_inf (x y) : F.gen (x ⊓ y) = F.gen x ⊓ F.gen y := F.genChoice.proj_inf ..
@[simp] theorem gen_bot : F.gen ⊥ = ⊥ := F.genChoice.proj_bot
@[simp] theorem gen_top : F.gen ⊤ = ⊤ := F.genChoice.proj_top
theorem gen_mono : Monotone F.gen := F.genChoice.mono
theorem rk_gen (x) : rk (F.gen x) = (F.genGap x ⊥).toReal := F.genChoice.rk_proj _

theorem gap_gen (x y) : gap (F.gen x) (F.gen y) = (F.genGap x y).toReal :=
  F.genChoice.gap_proj F.finite_genGap _ _

theorem gen_le_gen {x y} : F.gen x ≤ F.gen y ↔ F.genGap x y = 0 :=
  F.genChoice.proj_le F.finite_genGap

@[simp] theorem gen_bd (x) : F.gen (F.bd x) = F.gen x :=
  le_antisymm (F.gen_le_gen.mpr (F.genGap_bd x)) (F.gen_mono (F.le_bd _))

/-- The largest representative below a generic cut. -/
def rep (x : F.Generic) := ⨆ t : {t // F.gen t ≤ x}, t.val

theorem le_rep_of {t x} (h : F.gen t ≤ x) : t ≤ F.rep x :=
  le_iSup_of_le (⟨_,h⟩ : {t // F.gen t ≤ x}) le_rfl

theorem gen_rep_le (x) : F.gen (F.rep x) ≤ x := by
  let v := F.gen (F.rep x) ⊓ x
  suffices h : rk (F.gen (F.rep x)) ≤ rk v from
    (eq_of_le_of_rk_ge inf_le_left h).symm.trans_le inf_le_right
  rw [rk_gen, ← ENNReal.le_ofReal_iff_toReal_le (F.genGap_finite ..).ne (rk_nonneg v)]
  nth_rw 1 [rep]
  rw [F.lower_gen]
  · refine iSup_le fun i => ?_
    rw [ENNReal.le_ofReal_iff_toReal_le (F.genGap_finite ..).ne (rk_nonneg v), ← rk_gen]
    exact rk_mono (le_inf (F.gen_mono (F.le_rep_of i.prop)) i.prop)
  · rintro ⟨u,hu⟩ ⟨t,ht⟩
    exact ⟨⟨u ⊔ t, by rw [gen_sup]; exact sup_le hu ht⟩, le_sup_left, le_sup_right⟩

theorem gen_gc : GaloisConnection F.gen F.rep :=
  fun _ _ => ⟨F.le_rep_of, fun h => (F.gen_mono h).trans (F.gen_rep_le _)⟩

theorem rep_mono : Monotone F.rep := F.gen_gc.monotone_u

theorem le_rep_gen (x) : x ≤ F.rep (F.gen x) := F.le_rep_of le_rfl

theorem gen_iSup {ι : Sort*} (t : ι → F) : F.gen (⨆ i, t i) = ⨆ i, F.gen (t i) := F.gen_gc.l_iSup

@[simp] theorem rep_inf (x y) : F.rep (x ⊓ y) = F.rep x ⊓ F.rep y := F.gen_gc.u_inf
@[simp] theorem rep_top : F.rep ⊤ = ⊤ := F.gen_gc.u_top

@[simp] theorem bd_rep (x) : F.bd (F.rep x) = F.rep x :=
  le_antisymm (F.le_rep_of (by rw [gen_bd]; exact F.gen_rep_le _)) (F.le_bd _)

/-- Actual cuts, i.e. those represented in F. -/
def Actual (x) := F.gen (F.rep x) = x

theorem actual_gen (t) : F.Actual (F.gen t) := F.gen_gc.l_u_l_eq_l t

theorem actual_bot : F.Actual ⊥ := F.gen_bot ▸ F.actual_gen _
theorem actual_top : F.Actual ⊤ := F.gen_top ▸ F.actual_gen _

theorem actual_iff {x} : F.Actual x ↔ x ∈ range F.gen :=
  ⟨fun h => ⟨_,h⟩, by rintro ⟨_,rfl⟩; exact F.actual_gen _⟩

variable {F} {x y : F.Generic}

theorem Actual.eq (hx : F.Actual x) : F.gen (F.rep x) = x := hx

theorem Actual.rep_le_rep (hx : F.Actual x) :
    F.rep x ≤ F.rep y ↔ x ≤ y := by
  rw [← F.gen_gc, hx.eq]

theorem Actual.inf (hx : F.Actual x) (hy : F.Actual y) : F.Actual (x ⊓ y) := by
  rw [← hx.eq, ← hy.eq, ← F.gen_inf]; exact F.actual_gen _

theorem Actual.sup (hx : F.Actual x) (hy : F.Actual y) : F.Actual (x ⊔ y) := by
  rw [← hx.eq, ← hy.eq, ← F.gen_sup]; exact F.actual_gen _

theorem actual_iSup {ι : Sort*} {x : ι → F.Generic} (h : ∀ i, F.Actual (x i)) :
    F.Actual (⨆ i, x i) := by
  refine F.actual_iff.mpr ⟨⨆ i, F.rep (x i), ?_⟩
  rw [gen_iSup]
  exact iSup_congr h

end Fam

end OAI.NumberTheory.Langlands.BlochKato.Section
