module

public import OAI.CategoryTheory.Langlands.Prolongation.ProlongBasic
public import OAI.CategoryTheory.Langlands.SeqA.SeqLimit
public import OAI.CategoryTheory.Langlands.SeqA.Diag
import OAI.CategoryTheory.Langlands.SeqA.SeqQuo
import OAI.NumberTheory.Langlands.Length.LengthBasic

/-!
# Exact sequential colimits in prolongations
-/

@[expose] public noncomputable section

namespace OAI.CategoryTheory.Langlands.Prolongation

open NumberTheory.Langlands

open scoped Ac

universe u

open SeqA Double

variable [Serre.Available.{u}] {C : Ac.{u}} [Abel C] [Measured C]

omit [Serre.Available] in
theorem diag_live (X : Double C) (i) :
    live (diag C X) i ≤ live (ev i X) i :=
  le_live _ fun j h => (live_le _ h).trans (ENNReal.ofReal_le_ofReal (by
    rw [diag_tr]
    exact (len C).rk_seq_le_left _ _))

theorem zero_test {X : SeqA C} :
    IsZeroA (Q C X) ↔ ∀ i, live X i ≤ 0 := by
  rw [← (faithful C).eq_zero,length_Q,length_eq]
  exact (le_antisymm_iff.trans (and_iff_left zero_le)).trans iSup_le_iff

theorem diag_null (X : Double C) (i) (h : ∀ j, i ≤ j → IsZeroA (Q C (ev j X))) :
    IsZeroA (Q C (diag C X)) :=
  zero_test.mpr fun j =>
    (live_monotone _ (le_max_left j i)).trans ((diag_live _ _).trans
      (zero_test.mp (h _ (le_max_right ..)) _))

theorem Q_finite : KillsFinite (Q C) := by
  intro X i h
  exact zero_test.mpr fun j => (live_monotone _ (le_max_left j i)).trans
    ((live_le_len ..).trans (by rw [(len C).isZero (h _ (le_max_right ..))]; simp))


/-- Rows can be lifted through the Serre quotient. -/
theorem lift_row : (map (Q C)).EssSurj := map_essSurj (quotient C)

variable {F : AF (SeqA (Prolongation C)) (Prolongation C)}
  (a : AI ((map (Q C)).seq F) ((diag C).seq (Q C)))

include a

private theorem finite : KillsFinite F := by
  intro X i h
  obtain ⟨Y,⟨e⟩⟩ := lift_row X
  exact (diag_null Y i fun j hj => (h j hj).of_iso ((ev j).iso e)).of_iso
    ((F.iso e.symm).trans (a.app Y))

private theorem cone (X) :
    ∃ (A : Prolongation C) (f : Mor X (const _ A)), (F.map f).IsIso := by
  obtain ⟨Y,⟨e⟩⟩ := lift_row X
  have h : ((map (Q C)).map (out Y)).IsIso :=
    shape.iso_iff.mpr fun i => Q_finite.map_isIso (Q_exact C) ((ev i).map (out Y)) i
      (fun _ hij => step_isIso Y _ _ (min_eq_left hij) rfl)
  let f := (map (Q C)).map (across Y)
  have hf : (F.map f).IsIso := by
    change (((map (Q C)).seq F).map (across Y)).IsIso
    refine .of_seq_left ?_ (a.app _).hom_isIso
    rw [a.natural]
    exact (a.app _).hom_isIso.seq ((Q C).map_isIso (across_iso Y))
  refine ⟨Q C (diag C Y),e.inv ≫ₐ h.iso.inv ≫ₐ f, ?_⟩
  erw [AF.map_seq,AF.map_seq]
  exact (F.map_isIso e.inv_isIso).seq ((F.map_isIso h.iso.inv_isIso).seq hf)


private theorem epsilon : Nonempty (AI ((const _).seq F) (.id _)) := by
  let a' : AI ((Q C).seq ((const _).seq F)) ((Q C).seq (.id _)) :=
    (a.pre (const _)).trans (constIso.post (Q C))
  exact ⟨⟨fun X => a'.app (repr X), (quotient C).rightFrac.natural ((const _).seq F) (.id _)
    (fun X => (a'.app (repr X)).hom) (fun f => a'.natural f)⟩⟩

omit a

theorem exists_limit :
    ∃ L : ExactLimit (Prolongation C),
      Nonempty (AI ((map (Q C)).seq L.F) ((diag C).seq (Q C))) := by
  obtain ⟨F,he,⟨a⟩⟩ := map_desc (quotient C) (diag_exact.seq (Q_exact C))
    (fun X h => diag_null X 0 fun i _ => h i)
  obtain ⟨ε⟩ := epsilon a
  exact ⟨⟨F,he,ε,fun X A => by
    obtain ⟨B,f,h⟩ := cone a X
    exact cone_bij he (finite a) ε X B f h A⟩,⟨a⟩⟩

variable (C)

/-- Exact sequential direct limits in the prolongation. -/
def limit : ExactLimit (Prolongation C) := (exists_limit (C := C)).choose

def limit_diag : AI ((map (Q C)).seq (limit C).F) ((diag C).seq (Q C)) :=
  (exists_limit (C := C)).choose_spec.some

end OAI.CategoryTheory.Langlands.Prolongation
