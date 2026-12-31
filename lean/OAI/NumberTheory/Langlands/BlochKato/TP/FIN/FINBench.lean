module

public import OAI.NumberTheory.Langlands.BlochKato.TP.FIN.Beam
public import OAI.NumberTheory.Langlands.BlochKato.TP.FIN.Rim
public import OAI.NumberTheory.Langlands.BlochKato.TP.FIN.Route
public import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Stage
public import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Spools.SpoolsWarp
public import OAI.NumberTheory.Langlands.BlochKato.TP.ENV.Staff

/-!
# FIN diagram

The two auxiliary-place test will use these slots. Data only (Staff
maps total; in applications need eligibility and coverage to impose laws).
Notation:
* Points: vm → vx at a vertex.
* Edges: vm restrictions mx,my; vx restrictions xx,xy.
* Target y on an edge (root side).
* enter: xx to y. travel: xy to y. east and west respective composites
  from mx and my.

All the naturality that doesn't need eligibility, e.g., width
naturality for east, is also proved here.

-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.FIN

open Studio Local CMP

variable {K : Type} [Group K] [TopologicalSpace K] [IsTopologicalGroup K]
  [CompactSpace K] [MeasurableSpace K] [BorelSpace K]
  {A : Stage K} {p : ℕ} [Fact p.Prime]
  {I : Type} [Fintype I] [DecidableEq I]

structure Bench (A : Stage K) (p : ℕ) [Fact p.Prime]
    (I : Type) [Fintype I] [DecidableEq I] extends Route where
  tier : ENV.Staff (A.spools.warp p) I

def fare (K : Type) [Group K] [TopologicalSpace K] [IsTopologicalGroup K]
    [CompactSpace K] [MeasurableSpace K] [BorelSpace K]
    (x y : ℕ) (d d' : Holes) : Paint K :=
  -drip K x d' - -drip K y d

lemma fare_le (x y : ℕ) (d d' : Holes) :
    -drip K y d + fare K x y d d' ≤ -drip K x d' := (add_sub_cancel ..).le


namespace Bench

variable (Q : Bench A p I)

def socket (x : ℕ) (r : ℝ) (k : Set (Paint K)) : Node K A.E.R :=
  ⟨Q.tier.patch x r Q.b.C,k,x⟩

def jump (x : ℕ) (r s : ℝ) (k : Set (Paint K)) (d) :
    Beam (Q.socket x r k) d (Q.socket x s k) d :=
  .op ((Q.tier.raise x r Q.b.C s Q.b.C).cut (Set.empty_subset k)) (add_zero _).le

lemma fits_jump (x r s k d d') :
    (Q.jump x r s k d).Fits (Q.jump x r s k d') :=
  Beam.fits_op _ (add_zero _).le (add_zero _).le

abbrev vm (x : ↥Q.J) := Q.socket x Q.b.a ∅
abbrev vx (x : ↥Q.J) := Q.socket x Q.b.C ∅

def restore (x : ↥Q.J) (d) : Beam (Q.vm x) d (Q.vx x) d :=
  .op (Q.tier.raise x Q.b.a Q.b.C Q.b.C Q.b.C) (add_zero _).le

lemma fits_restore (x d d') : (Q.restore x d).Fits (Q.restore x d') :=
  Beam.fits_op _ (add_zero _).le (add_zero _).le

variable (e : Edge Q.J)

abbrev mx := Q.socket e.x Q.b.a (Q.b.rim K e)
abbrev my := Q.socket e.y Q.b.a (Q.b.rim K e)
abbrev xx := Q.socket e.x Q.b.C (Q.b.rim K e)
abbrev xy := Q.socket e.y Q.b.C (Q.b.rim K e)
abbrev y := Q.socket e.x Q.b.B (Q.b.rim K e)


def left (d) : Beam (Q.vm e.x) d (Q.mx e) d :=
  (Q.vm e.x).res (Set.empty_subset _) d

def right (d) : Beam (Q.vm e.y) d (Q.my e) d :=
  (Q.vm e.y).res (Set.empty_subset _) d

def leftX (d) : Beam (Q.vx e.x) d (Q.xx e) d :=
  (Q.vx e.x).res (Set.empty_subset _) d

def rightX (d) : Beam (Q.vx e.y) d (Q.xy e) d :=
  (Q.vx e.y).res (Set.empty_subset _) d

def growX (d) : Beam (Q.mx e) d (Q.xx e) d :=
  Q.jump e.x Q.b.a Q.b.C _ d

def growY (d) : Beam (Q.my e) d (Q.xy e) d :=
  Q.jump e.y Q.b.a Q.b.C _ d

def enter (d) : Beam (Q.xx e) d (Q.y e) d :=
  Q.jump e.x Q.b.C Q.b.B _ d

lemma fits_left (d d') : (Q.left e d).Fits (Q.left e d') :=
  Beam.fits_res _ (Set.empty_subset _) _ _

lemma fits_right (d d') : (Q.right e d).Fits (Q.right e d') :=
  Beam.fits_res _ (Set.empty_subset _) _ _

lemma fits_leftX (d d') : (Q.leftX e d).Fits (Q.leftX e d') :=
  Beam.fits_res _ (Set.empty_subset _) _ _

lemma fits_rightX (d d') : (Q.rightX e d).Fits (Q.rightX e d') :=
  Beam.fits_res _ (Set.empty_subset _) _ _

lemma fits_growX (d d') : (Q.growX e d).Fits (Q.growX e d') :=
  Q.fits_jump _ _ _ _ _ _

lemma fits_growY (d d') : (Q.growY e d).Fits (Q.growY e d') :=
  Q.fits_jump _ _ _ _ _ _

lemma fits_enter (d d') : (Q.enter e d).Fits (Q.enter e d') :=
  Q.fits_jump _ _ _ _ _ _


lemma growX_left (d) :
    (Q.growX e d).comp (Q.left e d) =
      (Q.leftX e d).comp (Q.restore e.x d) :=
  Beam.ext ((Q.tier.raise e.x Q.b.a Q.b.C Q.b.C Q.b.C).cut_res
    (Set.empty_subset _) (add_zero _).le)

lemma growY_right (d) :
    (Q.growY e d).comp (Q.right e d) =
      (Q.rightX e d).comp (Q.restore e.y d) :=
  Beam.ext ((Q.tier.raise e.y Q.b.a Q.b.C Q.b.C Q.b.C).cut_res
    (Set.empty_subset _) (add_zero _).le)


def travel (d d') : Beam (Q.xy e) d (Q.y e) d' :=
  .op (Q.tier.move e.x e.y (Q.b.ribbon K e) Q.b.B Q.b.C Q.b.C Q.b.C
    (fare K e.x e.y d d')) (fare_le ..)

def east (d) : Beam (Q.mx e) d (Q.y e) d :=
  (Q.enter e d).comp (Q.growX e d)

def west (d d') : Beam (Q.my e) d (Q.y e) d' :=
  (Q.travel e d d').comp (Q.growY e d)

lemma fits_east (d d') : (Q.east e d).Fits (Q.east e d') :=
  fun h _ => (Q.fits_enter e d d').comp (Q.fits_growX e d d') h h h

lemma fits_west {d d' w w'}
    (h : (Q.travel e d d').Fits (Q.travel e w w')) :
    (Q.west e d d').Fits (Q.west e w w') :=
  fun s t => h.comp (Q.fits_growY e d w) s s t

end Bench

end OAI.NumberTheory.Langlands.BlochKato.TP.FIN
