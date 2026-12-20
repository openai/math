module

public import OAI.NumberTheory.BSD.RADCOM.EC.C11.Stage
public import OAI.NumberTheory.BSD.RADCOM.EC.AG.Relative.Boundary

/-! Bundle families of stacks, and interpretation of rows. -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BSD.RADCOM.C11EC

open CategoryTheory AG AG.Space

variable {I J K : Type} {X Y : Space KB} {R : LR KB}

namespace Stack

variable [Fintype I] {F : Type} [CommRing F]
variable {w : I → ℤ} (s : Stack w) (T : Matrix I I ℤ)
variable (L : Fin s.k → Line (M.prod (mp I)))

abbrev sections :=
  LinFam.pi fun i => (L i).sectionFam

abbrev samples :=
  LinFam.pi fun i => LinFam.pi fun x : s.S i =>
    ((L i).restrictFam (tor (X := pt KB) x)).sectionFam

/-- Stack used with a particular presentation of its lines. -/
structure Tests : Prop where
  symm : T.IsSymm
  valid : s.ValidAt T
  eq (i : Fin s.k) : s.testLine T i = L i

abbrev eval (i : Fin s.k) : Matrix Unit (s.block T i) (M.prod (mp I)).Fn :=
  relRow (s.testLine T i) (s.deg T i).toNat

namespace Tests

variable {s T L} (h : Tests s T L)
include h

lemma fiber (i : Fin s.k) (x : s.S i) :
    torLine (s.site ⟨i,x⟩) =
      ((L i).restrictFam (tor (X := pt KB) x)).pull ((mp I).toPt.pair (𝟙 _)) := by
  rw [← h.eq]
  exact (family_path_at (s.a i) w (h.valid.isTwist h.symm i) x).symm

section

variable [DecidableEq Γ]

lemma exists_isoA :
    ∃ e : s.Ambient.fam.Iso (s.samples L),
      ∀ {F} [CommRing F] (q : FiberPt (mp I) F) (y : s.Ambient.fam q)
        (i : Fin s.k) (x : s.S i),
        (e.app q y i x).val = y.val ⟨i,x⟩ () := by
  let N := fun z : s.ambient => (L z.1).restrictFam (tor (X := pt KB) z.2)
  obtain ⟨e,he⟩ := Bundle.exists_linesFam N s.Ambient
    (congrArg Bundle.lines (funext fun z => h.fiber z.1 z.2))
  exact ⟨e.trans (LinFam.curryIso _), fun q y i x => he q y ⟨i,x⟩⟩

def isoA := h.exists_isoA.choose

lemma isoA_val (q : FiberPt (mp I) F) (y : s.Ambient.fam q)
    (i : Fin s.k) (x : s.S i) :
    (h.isoA.app q y i x).val = y.val ⟨i,x⟩ () :=
  h.exists_isoA.choose_spec q y i x

end

variable [PathFacts]

lemma rel (i : Fin s.k) : RelRow (L i) (s.Block T i) (s.eval T i) := by
  rw [← h.eq]
  exact PathFacts.hasRel_path (h.valid.isTwist h.symm i) (h.valid.pos i) _ _

def isoS : (s.Src T).fam.Iso (s.sections L) :=
  (Bundle.sigmaFam (s.Block T)).trans (LinFam.piIso fun i => (h.rel i).iso)

lemma isoS_val (q : FiberPt (mp I) F) (z : (s.Src T).fam q) (i : Fin s.k) :
    (h.isoS.app q z i).val =
      ((s.eval T i).map (q.spec M) * (Mat.srow z.val i).map (toPt (M.base q.φ)).comap) () () := rfl

variable [DecidableEq Γ]

lemma rows_mem : s.rows T ∈ (s.Src T).hom s.Ambient :=
  h.valid.rows_mem h.symm

lemma rows_val (q : FiberPt (mp I) F) (z : (s.Src T).fam q)
    (i : Fin s.k) (x : s.S i) :
    ((Bundle.famMap h.rows_mem).app q z).val ⟨i,x⟩ () =
      ((tor (X := pt KB) x).base q.φ).comap (h.isoS.app q z i).val := by
  let f := ((tor (X := pt KB) x).base q.φ).comap
  rw [Bundle.famMap_val, ← Mat.srow_apply ((s.rows T).map q.ev * z.val),
    rows, Matrix.blockDiagonal'_map _ _ (map_zero q.ev),
    Mat.srow_block_mul, isoS_val]
  have k := Matrix.map_mul (f := f) (L := (s.eval T i).map (q.spec M))
    (M := (Mat.srow z.val i).map (toPt (M.base q.φ)).comap)
  exact (Matrix.ext_iff.mpr k.symm () () : _)

end Tests
end Stack
end OAI.NumberTheory.BSD.RADCOM.C11EC
