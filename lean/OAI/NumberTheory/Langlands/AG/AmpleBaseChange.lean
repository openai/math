module

public import OAI.NumberTheory.Langlands.AG.AmpleDefs
public import OAI.NumberTheory.Langlands.AG.QC.Line.BaseChange
public import OAI.NumberTheory.Langlands.AG.LinePic
import OAI.NumberTheory.Langlands.AG.MorphismsBaseChange
import OAI.NumberTheory.Langlands.AG.QuasiCompact

/-!
# Base change of ample lines
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.AG

open _root_.CategoryTheory

variable {k l : Type} [CommRing k] [CommRing l] (σ : k →+* l) {X Y : Space k}

namespace Pic

/-- Base change on the Picard group. -/
def baseChange : Pic X →+ Pic (X.baseChange σ) where
  toFun := lift (fun L => (L.baseChange σ).cls)
    (fun _ _ e => QC.Line.cls_eq ((QC.baseChange σ).mapIso e))
  map_zero' := rfl
  map_add' x y := by
    induction x; induction y
    rfl

@[simp] lemma baseChange_cls (L : QC.Line X) :
    baseChange σ L.cls = (L.baseChange σ).cls := rfl

lemma baseChange_pull (f : Y ⟶ X) (x : Pic X) :
    baseChange σ (pull f x) = pull (f.baseChange σ) (baseChange σ x) := by
  induction x
  rfl

end Pic

open Space QC

lemma Ample.baseChange {L : Line X} (h : Ample L) : Ample (L.baseChange σ) := by
  have := h.isScheme
  have := h.compact
  refine ⟨inferInstance, ?_, ?_⟩
  · exact ((quasiCompact_toPt _).mp
      (((quasiCompact_toPt _).mpr (isQuasiCompact X)).baseChange σ)).compact
  intro p
  induction p with
  | point A x p =>
    obtain ⟨n, s, hn, hx, ha⟩ := h.cover (point (X := X) (A := restrictAlg σ A) x p)
    let t : ((L.pow n).baseChange σ).sheaf.Sec :=
      ⟨fun y => s.eval y, fun φ hf => s.naturality (restrictMap σ φ) hf⟩
    refine ⟨n, t, hn, ?_, ?_⟩
    · apply (t.point_mem_nonvanishing (Line.isLine _).isBundle x p).mpr
      exact (s.point_mem_nonvanishing (Line.isLine _).isBundle _ _).mp hx
    let U : Subsp (X.baseChange σ) :=
      ⟨fun y => s.away.mem y, fun φ => s.away.map (restrictMap σ φ)⟩
    have hu : t.away = U := Subsp.ext fun B y =>
      (t.away_mem_iff (Line.isLine _).isBundle y).trans
        (s.away_mem_iff (Line.isLine _).isBundle y).symm
    change IsAffine t.away.space
    rw [hu]
    exact ha.baseChange σ

end OAI.NumberTheory.Langlands.AG
