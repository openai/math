module

public import OAI.NumberTheory.Langlands.BlochKato.Square.Viewer.FilmBadge
public import OAI.NumberTheory.Langlands.BlochKato.Inset.InsetSym
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.ChartSupport

/-!
# Triangular films
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato

namespace Square.Viewer

open Section Fam ArithmeticIntersections.Packet

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
  {ι : Type} {S : Space} {A : Slots G ι S} {B : Surface G}
  {F : Fam B.D} [Scene F] (V : Viewer A F) (P : Post G ι) (i : Bool)

local notation "U" => A.obj (P.get i)
local notation "D" => A.obj (P.get (!i))

variable {Q : Pack}

def bite (Q : Pack) (f : Profile G) : F :=
  F.scalar 0 ⊓ (⨅ z : Inset.Idx ι f, V.tile i Q z.1 z.2.val.1 z.2.val.2)

theorem triangle_bite (Q : Pack) (f) :
    V.triangle i Q f = F.scalar 0 ⊓ (⨅ n : ℕ, V.bite i Q (f.trunc n).toProfile) := by
  apply eq_of_forall_le_iff
  intro x
  simp [triangle,bite,Inset.Idx]
  intro hx
  simp only [hx,true_and]

theorem smul_bar (g : Sym) (u) :
    g • V.bar u = V.bar (g • u) := by
  unfold bar
  rw [val_free, smul_eq_ren, (F.ren g).iso.map_inf, ← smul_eq_ren,
      smul_scalar, ← smul_eq_ren, ← V.ext.inc_smul]
  rfl

variable (h : A.Mobile)
include h

theorem smul_tile (g : Sym) (Q : Pack) (j s t) :
    g • V.tile i Q j s t = V.tile i (g • Q) j s t := by
  unfold tile
  rw [smul_eq_ren, (F.ren g).iso.map_sup, ← smul_eq_ren, ← smul_eq_ren,
    V.smul_slot, smul_bar, h g]

theorem smul_bite (g : Sym) (Q : Pack) (f : Profile G) :
    g • V.bite i Q f = V.bite i (g • Q) f := by
  unfold bite
  rw [smul_eq_ren, (F.ren g).iso.map_inf, (F.ren g).iso.map_iInf]
  simp only [← smul_eq_ren, smul_scalar, smul_tile V i h]

theorem smul_triangle (g : Sym) (Q : Pack) (f) :
    g • V.triangle i Q f = V.triangle i (g • Q) f := by
  rw [triangle_bite, triangle_bite, smul_eq_ren, (F.ren g).iso.map_inf,
    (F.ren g).iso.map_iInf]
  simp only [← smul_eq_ren, smul_scalar, smul_bite V i h]

omit h
variable (a : A.Seams) (d : Apart P Q)
include a d

theorem film_tile (j s t) :
    V.FilmStrip P i (V.tile i Q j s t) (Inset.tile A (P.get i) Q j s t) :=
  (FilmStrip.slot _ P i a _).bar a (d.map (A.core · _) fun g => (a.mobile g ..).symm)

private theorem pair :
    Apart (D) (P.get i, Q) :=
  (a.mobile.apart_obj
    ((Chart.apart_iff.mpr (P.wire_ne i).symm).prod (d.symm.getP _).symm).symm).symm

theorem film_bite (f : Profile G) :
    V.FilmStrip P i (V.bite i Q f) (Inset.tri A (P.get i) Q f) := by
  refine film_span a ?_ ?_ (fun _ => film_tile V P i a d ..)
  · exact d.map (fun Q (z : Inset.Idx ι f) => V.tile i Q z.1 z.2.val.1 z.2.val.2)
      fun g => funext fun _ => (smul_tile V i a.mobile g ..).symm
  · exact (pair P i a d).map (fun z => Inset.tri A z.1 z.2 f)
      fun g => (Inset.smul_tri _ _ a.mobile a.mds g _).symm

theorem film_triangle (f) :
    V.FilmStrip P i (V.triangle i Q f) (Inset.triangle A (P.get i) Q f) := by
  rw [triangle_bite, ← sup_of_le_right (Inset.has_triangle (P.get i) Q a.mds f).1]
  refine film_span a ?_ ?_ (fun n => film_bite V P i a d (f.trunc n).toProfile)
  · exact d.map (fun Q (n : ℕ) => V.bite i Q (f.trunc n).toProfile)
      fun g => funext fun _ => (smul_bite V i a.mobile g ..).symm
  · change Apart (D) ((U).lo ⊔ Inset.triangle A (P.get i) Q f)
    rw [sup_of_le_right (Inset.has_triangle (P.get i) Q a.mds f).1]
    exact (pair P i a d).map (fun z => Inset.triangle A z.1 z.2 f)
      fun g => (Inset.smul_triangle _ _ a.mobile a.mds g _).symm

end Square.Viewer
end OAI.NumberTheory.Langlands.BlochKato
