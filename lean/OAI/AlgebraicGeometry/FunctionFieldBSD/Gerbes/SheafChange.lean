module
public import OAI.AlgebraicGeometry.FunctionFieldBSD.Gerbes.SheafMap
public import OAI.AlgebraicGeometry.FunctionFieldBSD.Gerbes.Operations

/-!
# Change of coordinates
-/

@[expose] public section
noncomputable section
open CategoryTheory OAI.NumberTheory.Transcendence

namespace AlgebraicGeometry.Scheme
open Matrix Function

namespace TB
variable {X : Scheme.{0}} {i j : Type} {M : X.Mod}

lemma Coord.ext_raw {c d : Coord i M} (h : ∀ s, c.raw s = d.raw s) : c = d := by
  have e : c.stalk = d.stalk := by
    ext p v
    obtain ⟨s,_,rfl⟩ := M.exists_regAt v
    rw [← eval_raw,← eval_raw,h]
  cases c; cases d; exact congrArg Coord.mk e

def Coord.reindex (c : Coord i M) (e : i ≃ j) : Coord j M where
  stalk p := (LinearMap.pi fun a ↦ LinearMap.proj (e.symm a)).comp (c.stalk p)

lemma Coord.raw_reindex (c : Coord i M) (e : i ≃ j) (s) :
    (c.reindex e).raw s = c.raw s ∘ e.symm := rfl

variable [Fintype i] {c : Coord i M} {F : Matrix j i X.R0}

def Coord.left (c : Coord i M) (F : Matrix j i X.R0) : Coord j M where
  stalk p := (mulVecLin (F.map p.r0)).comp (c.stalk p)

lemma Coord.raw_left (c : Coord i M) (F : Matrix j i X.R0) (s) :
    (c.left F).raw s = F *ᵥ c.raw s :=
  R0.vec_ext fun _ ↦ by rw [eval_raw,rmap_mulVec,eval_raw]; rfl

variable [Fintype j]

lemma Coord.IsBC.left (hc : c.IsBC) (hF : F.IsEquiv) : (c.left F).IsBC := fun p ↦
  ((OAI.NumberTheory.Transcendence.IsBC.iff_bijective_id (mulVecLin _)).mpr (hF.map p.r0)).comp (hc p)

variable [DecidableEq i] [DecidableEq j] {A : X.TB i} {B : X.TB j}

lemma Rep.left (ha : A.Rep c) (h : A.Iso B F) : B.Rep (c.left F) := by
  refine .mk' ha.vb (ha.bc.left h.equiv) ?_
  intros
  rw [Coord.raw_left]
  exact h.hom.regAt (ha.regAt ‹_›)

lemma Rep.gauge (ha : A.Rep c) (h : F.IsEquiv) : (A.gauge h).Rep (c.left F) :=
  ha.left (A.iso_gauge h)

lemma Rep.reindex (ha : A.Rep c) (e : i ≃ j) : (A.reindex e).Rep (c.reindex e) := by
  convert ha.left (A.iso_reindex e) using 1
  refine Coord.ext_raw (fun s ↦ ?_)
  rw [Coord.raw_reindex,Coord.raw_left]
  simpa using (submatrix_mulVec_equiv 1 (c.raw s) e.symm (Equiv.refl i)).symm

lemma Rep.unique {A' : X.TB i} (ha : A.Rep c) (ha' : A'.Rep c) : A = A' := by
  have h := ((Coord.hasMatrix_id c).hom ha ha').eq
  exact TB.ext (by simpa only [rmap_one,Matrix.mul_one,Matrix.one_mul] using h)

lemma Rep.change (ha : A.Rep c) {d : Coord j M} (hd : d.IsBC) :
    ∃ B : X.TB j, B.Rep d := by
  obtain ⟨F,h⟩ := ha.bc.exists_matrix d (ModSh.Hom.id M)
  have e : d = c.left F :=
    Coord.ext_raw (fun s ↦ by rw [Coord.raw_left]; exact h s)
  have hF := (h.bijective_iff ha.bc hd).mp fun _ ↦ bijective_id
  exact ⟨_,e.symm ▸ ha.gauge hF⟩

end TB
end AlgebraicGeometry.Scheme
