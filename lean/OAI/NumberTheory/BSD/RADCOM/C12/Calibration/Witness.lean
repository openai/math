module

public import OAI.NumberTheory.BSD.RADCOM.C12.Calibration.Base
public import OAI.NumberTheory.BSD.RADCOM.C12.Diag.Bare

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.C12.CalBase
open scoped Quaternion
open Coh Diag Sheet

variable [UPTheory] {ι : Type*} [Small.{1} ι] {U : Ultrafilter ι}
  {W V D : Coh} [W.Here] [V.Strict] {f : W.Strong V} {L : Joint U V D}
  {G : QGroup} {Φ : CoreAction W G}

variable {a : ℕ} {I : Type} [Fintype I]

structure Packs (c : CalBase D a I (ZSeq G ι)) (f : W.Strong V) (L : Joint U V D) where
  /-- Neutral presentation. -/
  P : Pack f L
  /-- Horizontal presentations. -/
  H : ℍˣ → AG.Line c.X → Pack f L
  /-- Vertical presentation shift. -/
  shift : ℍˣ → ι → ℝ

variable {c : CalBase D a I (ZSeq G ι)}

structure Packs.Valid (p : c.Packs f L) (M : Rig f L Φ) : Prop where
  nl : p.P.NL
  tgt : p.P.tgt = c.N
  Y (S) : p.P.Graph p.P (c.Y.proj S)
  R (S) : (p.P * p.P).Graph (p.P * p.P) (c.R.proj S)
  tgt_hor (q l) : (p.H q l).tgt = (c.F (.hor q)).obj l
  Y_hor (q l S) : (p.H q l).Graph (p.H q l) (c.Y.proj S)
  R_hor (q l S) : (p.H q l * p.P).Graph (p.H q l * p.P) (c.R.proj S)
  map_hor (q) (l m : AG.Line c.X) {s} : s ∈ (m-l).sects →
    (p.H q l).Graph (p.H q m) (D.η.arr ((c.F (.hor q)).map l m s))
  ready (q l) : M.Ready (p.shift q) p.P fun z => (c.F (.vert q z)).obj l
  map_vert (q) (l m : AG.Line c.X) {s} : s ∈ (m-l).sects →
    ∃ g, p.P.Graph p.P g ∧ ∀ z, D.η.arr ((c.F (.vert q z)).map l m s) = g

/-- Full calibration hypothesis. -/
structure Valid [D.C.Linear KB] (c : CalBase D a I (ZSeq G ι))
    (M : Rig f L Φ) : Prop where
  good : c.Good (fun z => (z.lim U).s)
  linear : c.Linear
  witnesses : ∃ p : c.Packs f L, p.Valid M ∧ c.Prefix p.P.Wit

end OAI.NumberTheory.BSD.RADCOM.C12.CalBase
