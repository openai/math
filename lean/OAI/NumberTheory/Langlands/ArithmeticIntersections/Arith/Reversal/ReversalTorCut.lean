module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Reversal.ReversalTorAnti
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.TorsionRanked
public import Mathlib.Topology.MetricSpace.Isometry

/-!
# Reversal of torsion subobjects
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Reversal

open scoped Ac

variable {R : Arith} {S : Arith} (r : Reversal R S)

variable {X Y : R.C} [IsTorsion X] [IsTorsion Y]

/-- Annihilator in torsion category. -/
def torCut (U : Sb X) : Sb (r.tor X) := (r.tmap U.proj).range

theorem torCut_eq_ker (U : Sb X) : r.torCut U = (r.tmap U.incl).ker :=
  (r.exact_tmap.mpr U.short.exact).range

theorem torCut_ker (f : Mor X Y) : r.torCut f.ker = (r.tmap f).range := by
  rw [torCut_eq_ker]
  exact (r.exact_tmap.mpr f.exact_ker).range.symm

theorem torCut_range (f : Mor X Y) : r.torCut f.range = (r.tmap f).ker :=
  (r.exact_tmap.mpr f.exact_range).range

theorem torCut_push (f : Mor X Y) (U : Sb X) :
    r.torCut (f.push U) = (r.tmap f).pull (r.torCut U) := by
  rw [← U.range_incl, ← Mor.range_seq, torCut_range, tmap_seq, Mor.ker_seq, torCut_range]

theorem torCut_pull (f : Mor X Y) (V : Sb Y) :
    r.torCut (f.pull V) = (r.tmap f).push (r.torCut V) := by
  rw [← V.ker_proj, ← Mor.ker_seq, torCut_ker, tmap_seq, Mor.range_seq, torCut_ker]

theorem torCut_le_torCut {U V : Sb X} : r.torCut U ≤ r.torCut V ↔ V ≤ U := by
  rw [torCut_eq_ker r V, torCut, Mor.range_le_ker_iff, ← tmap_seq,
    ← tmap_zero, r.tmap_injective.eq_iff, ← Mor.range_le_ker_iff, U.ker_proj, V.range_incl]

theorem symm_torCut_torCut (U : Sb X) :
    r.symm.torCut (r.torCut U) = (r.torBounce X).hom.push U := by
  rw [← U.range_incl, torCut_range, torCut_ker, ← Mor.range_seq, r.torBounce_nat,
    (r.torBounce U.obj).hom_epic.range_seq]

theorem torCut_surjective : Function.Surjective (r.torCut (X := X)) := by
  intro V
  refine ⟨(r.torBounce X).hom.pull (r.symm.torCut V), ?_⟩
  rw [torCut_pull]
  rw [torTri]
  change (r.symm.torBounce _).inv.push (r.symm.symm.torCut (r.symm.torCut V)) = _
  rw [r.symm.symm_torCut_torCut, ← Mor.seq_push, IsoA.hom_inv, Mor.aid_push]

def torCutEquiv (X : R.C) [IsTorsion X] : Sb X ≃o (Sb (r.tor X))ᵒᵈ where
  toFun U := r.torCut U
  invFun T := (r.torBounce X).hom.pull (r.symm.torCut T)
  left_inv U := by
    dsimp only
    rw [symm_torCut_torCut, (r.torBounce X).hom_monic.pull_push]
  right_inv := by
    intro T
    obtain ⟨U, h⟩ := r.torCut_surjective T
    subst T
    dsimp only
    rw [symm_torCut_torCut, (r.torBounce X).hom_monic.pull_push]
  map_rel_iff' := r.torCut_le_torCut

theorem torCut_injective : Function.Injective (r.torCut (X := X)) :=
  (r.torCutEquiv X).injective

@[simp] theorem torCut_bot : r.torCut (⊥ : Sb X) = ⊤ :=
  (r.torCutEquiv X).map_bot

@[simp] theorem torCut_top : r.torCut (⊤ : Sb X) = ⊥ :=
  (r.torCutEquiv X).map_top

@[simp] theorem torCut_inf (U T : Sb X) : r.torCut (U ⊓ T) = r.torCut U ⊔ r.torCut T :=
  (r.torCutEquiv X).map_inf U T

@[simp] theorem torCut_sup (U T : Sb X) : r.torCut (U ⊔ T) = r.torCut U ⊓ r.torCut T :=
  (r.torCutEquiv X).map_sup U T

def torCutObjIso (U : Sb X) : IsoA (r.tor U.quot) (r.torCut U).obj :=
  (r.monic_tmap.mpr U.proj_epic).iso (r.torCut U).incl_monic
    (by rw [Sb.range_incl]; rfl)

@[simp] theorem torCutObjIso_incl (U : Sb X) :
    (r.torCutObjIso U).hom ≫ₐ (r.torCut U).incl = r.tmap U.proj := Mor.Monic.iso_hom ..

def torCutQuotIso (U : Sb X) : IsoA (r.tor U.obj) (r.torCut U).quot :=
  (r.epic_tmap.mpr U.incl_monic).iso (r.torCut U).proj_epic
    (by rw [Sb.ker_proj, ← torCut_eq_ker])

@[simp] theorem incl_torCutQuotIso (U : Sb X) :
    r.tmap U.incl ≫ₐ (r.torCutQuotIso U).hom = (r.torCut U).proj := Mor.Epic.iso_hom ..

theorem rk_torCut (U : Sb X) :
    Ranked.rk (r.torCut U) = R.deg X - Ranked.rk U := by
  rw [rk_sb, rk_sb, ← S.deg_iso (r.torCutObjIso U), deg_tor, R.deg_quot]

theorem gap_torCut (U V : Sb X) : gap (r.torCut U) (r.torCut V) = gap V U := by
  rw [gap_eq, ← torCut_inf, rk_torCut, rk_torCut, gap, inf_comm]
  abel

theorem isometry_torCut : Isometry (r.torCut (X := X)) :=
  Isometry.of_dist_eq fun U V => by
    change gap _ _ + gap _ _ = gap _ _ + gap _ _
    rw [gap_torCut, gap_torCut, add_comm]

def torCutIsom (X : R.C) [IsTorsion X] : Sb X ≃ᵢ Sb (r.tor X) :=
  ⟨(r.torCutEquiv X).toEquiv, r.isometry_torCut⟩

include r in
theorem complete [Complete R] : Complete S :=
  ⟨fun X _ => (r.symm.torCutIsom X).completeSpace⟩

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Reversal
