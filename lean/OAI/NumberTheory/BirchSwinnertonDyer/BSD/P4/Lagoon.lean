module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.WalkData
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Mooring
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Sense.BaseIso
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.QSlot.Compare

/-!
# Slots in the scalar slice

At cuts with no leg components, the empty word slot at leg twist zero
agrees with the bare scalar slot. Transfer conditions on the cuts down
to this slice.
-/

public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory

namespace BSD.P4

open P2 P3 SharedCat LegTwist
open scoped SharedCat.Cut

variable {p : Nat.Primes} {I : Type}

/-- Bare cuts up to the leg twist. -/
abbrev shallow (ps : List (Cut (SBase p I))) : List (Cut (STw p I)) :=
  ps.map STw.plainCut

namespace Sense

variable {R : Realization} [R.World]
variable [Finite I] [LinearOrder I] (S : Sense R p I)
variable {ps qs : List (Cut (SBase p I))}

def lagoon (ps) :
    S.pond ps ≅ (LegTwist.slice 0).functor ⋙ S.slot 1 (shallow ps) :=
  QSlot.mapIso _ S.base ≪≫ QSlot.reindex (S.X 1) _ (LegTwist.slice 0)

abbrev lagoonAt (ps t) :
    (S.pond ps).obj t ≅ (S.slot 1 (shallow ps)).obj (plain t) :=
  (S.lagoon ps).app t

abbrev baseZero (t) :
    S.mat.obj t ≅ (S.X 1).obj (plain t) :=
  S.base.app t

@[reassoc] lemma π_lagoon (ps t) :
    (QSlot.π S.mat ps).app t ≫ (S.lagoonAt ps t).hom =
    (S.baseZero t).hom ≫ (S.π 1 (shallow ps)).app (plain t) := by
  change _ ≫ (S.lagoon ps).hom.app t = S.base.hom.app t ≫ _
  rw [lagoon, Iso.trans_hom, NatTrans.comp_app]
  erw [QSlot.π_map_app_assoc, QSlot.π_reindex_hom_app]
  rfl

@[reassoc] lemma map_lagoon (ps) {t u} (f : t ⟶ u) :
    (S.pond ps).map f ≫ (S.lagoonAt ps u).hom =
    (S.lagoonAt ps t).hom ≫ (S.slot 1 (shallow ps)).map
      (show plain t ⟶ plain u from homOfLE (plain.monotone' (leOfHom f))) :=
  (S.lagoon ps).hom.naturality f

variable {S}

lemma Killed.pond {p' : Cut (SBase p I)}
    (h : S.Killed (shallow ps) (STw.plainCut p')) :
    QSlot.Killed (S.pond ps) p' :=
  (QSlot.Killed.reindex (LegTwist.slice 0) (h 1)).of_iso (S.lagoon ps).symm

lemma Restr.pond (h : S.Restr (shallow ps) (shallow qs)) :
    QSlot.Restr S.mat ps qs :=
  fun _ hi => (h.killed (List.mem_map_of_mem hi)).pond

@[reassoc] lemma res_lagoon (h : S.Restr (shallow ps) (shallow qs)) (t) :
    (QSlot.res S.mat ps qs h.pond).app t ≫ (S.lagoonAt qs t).hom =
    (S.lagoonAt ps t).hom ≫ (S.res 1 h).app (plain t) := by
  rw [← cancel_epi ((QSlot.π S.mat ps).app t), QSlot.π_res_app_assoc, π_lagoon, π_lagoon_assoc]
  rw [QSlot.π_res_app]

variable {x y : I}

lemma Flood.pond {N : ℕ} (h : S.Flood (shallow ps) x N) :
    QSlot.Killed (S.pond ps) (N • S.unet.c x) := by
  apply Killed.pond
  rw [map_nsmul]
  exact h.net

lemma Moored.pondNil (h : S.Moored (shallow ps) x) :
    QSlot.Nil (S.pond ps) (S.unet.c x) :=
  let ⟨_,u⟩ := h
  ⟨_,u.pond⟩

lemma Moored.pond (h : S.Moored (shallow ps) x) :
    QSlot.Live S.mat [S.unet.c x] ps :=
  QSlot.Live.single h.pondNil

lemma Moored.pondPair (h : S.Moored (shallow ps) x) (k : S.Moored (shallow ps) y) :
    QSlot.Live S.mat [S.unet.c x, S.unet.c y] ps := by
  simp [QSlot.Live, h.pondNil, k.pondNil]

lemma Killed.wade {E : Cut Seam} (h : S.Killed (shallow ps) (edgeCut x y E))
    (hx : S.Moored (shallow ps) x) (hy : S.Moored (shallow ps) y) :
    S.Wade x y E ps :=
  ⟨hx.pondPair hy, Killed.pond h⟩

end Sense
end BSD.P4

end OAI.NumberTheory.BirchSwinnertonDyer
