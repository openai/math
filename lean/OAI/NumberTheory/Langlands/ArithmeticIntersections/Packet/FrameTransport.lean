module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.FrameSumAction
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.CutNominal
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.Cut.CutMapSpan

/-!
# Transporting frames
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet

namespace FrameSum

variable {S T : PP Mat} {κ : Type}

def map (f : S.Hom T) (F : FrameSum S κ) : FrameSum T κ where
  inc i := (F.inc i).map f
  proj i := (F.proj i).map f

variable [Fintype κ] (f : S.Hom T)

theorem Good.map {F : FrameSum S κ} {I J} (h : F.Good I J) :
    (F.map f).Good (I.map f) (fun i => (J i).map f) where
  inc_hom i := (h.inc_hom i).map f
  proj_hom i := (h.proj_hom i).map f
  inc_proj i := by
    simpa [FrameSum.map] using congrArg (Cut.map f) (h.inc_proj i)
  inc_proj_ne ne := by
    simpa [FrameSum.map] using congrArg (Cut.map f) (h.inc_proj_ne ne)
  full := by
    simpa [FrameSum.map] using congrArg (Cut.map f) h.full

variable (F F' : FrameSum S κ) (X : κ → Cut S)

@[simp] theorem map_zip : (F.zip X).map f = (F.map f).zip (fun i => (X i).map f) := by
  simp [zip, map]

@[simp] theorem map_zipRel :
    (F.zipRel F' X).map f = (F.map f).zipRel (F'.map f) (fun i => (X i).map f) := by
  simp [zipRel, map]

end FrameSum


variable {A : Type} [CommRing A] [LinearOrder A] {S : MobilePP A} {κ : Type}

theorem Cut.smul_finset_sup (g : Sym) {ι : Type*} (s : Finset ι) (f : ι → Cut S) :
    g • s.sup f = s.sup fun i => g • f i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert _ _ h ih => simp [ih]

namespace FrameSum

variable [Fintype κ] (g : Sym)

theorem Good.smul {F : FrameSum S κ} {I J} (h : F.Good I J) :
    (g • F).Good (g • I) (fun i => g • J i) where
  inc_hom i := (h.inc_hom i).smul g
  proj_hom i := (h.proj_hom i).smul g
  inc_proj i := by
    simpa [smul_inc, smul_proj] using congrArg (g • ·) (h.inc_proj i)
  inc_proj_ne ne := by
    simpa [smul_inc, smul_proj] using congrArg (g • ·) (h.inc_proj_ne ne)
  full := by
    simpa [Cut.smul_finset_sup, smul_inc] using congrArg (g • ·) h.full

variable (F F' : FrameSum S κ) (X : κ → Cut S)

@[simp] theorem smul_zip : g • F.zip X = (g • F).zip (fun i => g • X i) := by
  simp [zip, Cut.smul_finset_sup, smul_inc]

@[simp] theorem smul_zipRel :
    g • F.zipRel F' X = (g • F).zipRel (g • F') (fun i => g • X i) := by
  simp [zipRel, Cut.smul_finset_sup, smul_inc]

end FrameSum

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet
