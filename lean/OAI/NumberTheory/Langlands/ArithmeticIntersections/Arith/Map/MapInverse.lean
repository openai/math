module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Iso
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.ExtensionSeq
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.BundleTI
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.TMap.Iso.IsoOps
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.TokenRange
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.ExtensionSlice
import OAI.NumberTheory.Langlands.EquivExact
import OAI.NumberTheory.Langlands.TFun.EquivBack

/-! # Inverse of an arithmetic equivalence -/

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Map

open scoped Ac

variable {R S : Arith} (m : Map R S) (h : m.IsEquiv)

public theorem strong_of_isEquiv (he : m.IsEquiv) : m.Strong :=
  Slice.strong ⟨fun _ => he.c.sub_surjective, fun _ => he.g.sub_surjective⟩

private abbrev c' : TFun S.C R.C := m.cT.inverse h.c
private abbrev g' : TFun S.G R.G := m.gT.inverse h.g

private def i : TI ((c' m h).seq R.ηT) (S.ηT.seq (g' m h)) := by
  let c := c' m h
  let g := g' m h
  let b := (m.fiberTI.symm.pre c).post g
  let a : TI (c.seq R.ηT) ((c.seq (R.ηT.seq m.gT)).seq g) :=
    ((m.gT.η h.g).pre (c.seq R.ηT)).copyEnds (TFun.seq_id _)
      (by simp only [TFun.seq_assoc]; rfl)
  let d : TI ((c.seq (m.cT.seq S.ηT)).seq g) (S.ηT.seq g) :=
    (((m.cT.ε h.c).post S.ηT).post g).copyEnds (by rw [← TFun.seq_assoc c])
      (by rw [TFun.id_seq])
  exact a.trans (b.trans d)


public def inverse : Map S R where
  c := (c' m h).toAF
  g := (g' m h).toAF
  fiber := (i m h).toAI
  exactC := h.c.equiv.symm.isEquiv.exact
  exactG := h.g.equiv.symm.isEquiv.exact
  isBundle {X} _ := by
    have : IsBundle (m.c (c' m h X)) := IsBundle.of_iso ((m.cT.ε h.c).app X)
    exact m.isBundle_of_c (c' m h X)
  tc := (c' m h).monoidal
  tg := (g' m h).monoidal
  fiber_mul X Y := by
    rw [← Mor.seq_assoc]
    exact (i m h).mul X Y
  fiber_unit := by
    rw [← Mor.seq_assoc]
    exact (i m h).unit
  rank_eq P := by rw [← m.rank_eq]; exact S.rank_iso ((m.gT.ε h.g).app P)
  deg_eq X := by rw [← m.deg_eq]; exact S.deg_iso ((m.cT.ε h.c).app X)

public theorem inverse_isEquiv : (m.inverse h).IsEquiv :=
  ⟨h.c.equiv.symm.isEquiv, h.g.equiv.symm.isEquiv⟩

public def inverseUnit : MapIso (id R) (m.seq (m.inverse h)) where
  c := m.cT.η h.c
  g := m.gT.η h.g
  fiber X := by
    let u := (m.cT.η h.c).app X
    let e := (m.cT.ε h.c).app (m.c X)
    let t := m.gT.η h.g
    let L := c' m h (m.c X)
    let G := (g' m h).toAF
    have tr : m.c.map u.hom ≫ₐ e.hom = aid _ := by
      have k : m.c.map u.hom = e.inv := m.cT.map_η h.c X
      rw [k]; exact e.inv_hom
    have k : m.g.map (R.η.map u.hom) ≫ₐ
        (m.fiber.app L).inv ≫ₐ S.η.map e.hom ≫ₐ (m.fiber.app X).hom = aid _ := by
      have j : S.η.map (m.c.map u.hom) ≫ₐ (m.fiber.app L).hom =
          (m.fiber.app X).hom ≫ₐ m.g.map (R.η.map u.hom) := m.fiber.natural _
      apply (m.fiber.app X).hom_isIso.cancel_left.mp
      rw [← Mor.seq_assoc, ← j, Mor.seq_assoc]
      rw [← Mor.seq_assoc (m.fiber.app L).hom, IsoA.hom_inv, Mor.aid_seq]
      erw [← Mor.seq_assoc, ← AF.map_seq, tr, AF.map_aid, Mor.aid_seq, Mor.seq_aid]
    have j : R.η.map u.hom ≫ₐ (t.app (R.η L)).hom =
        (t.app _).hom ≫ₐ G.map (m.g.map (R.η.map u.hom)) := t.natural _
    change R.η.map u.hom ≫ₐ ((t.app (R.η L)).hom ≫ₐ G.map (m.fiber.app L).inv
      ≫ₐ G.map (S.η.map e.hom)) ≫ₐ G.map (m.fiber.app X).hom =
        aid _ ≫ₐ (t.app _).hom
    simp only [Mor.seq_assoc]
    rw [← Mor.seq_assoc, j, Mor.seq_assoc]
    simp only [← G.map_seq, k, Mor.aid_seq]
    erw [G.map_aid, Mor.seq_aid]

public def inverseCounit : MapIso ((m.inverse h).seq m) (id S) where
  c := m.cT.ε h.c
  g := m.gT.ε h.g
  fiber X := by
    let L := c' m h X
    let f := m.fiber.app L
    let z := S.η.map ((m.cT.ε h.c).app X).hom
    let e := m.gT.ε h.g
    let u := (m.gT.η h.g).app (R.η L)
    let G := (g' m h).toAF
    have k : m.g.map u.hom = (e.app (m.g (R.η L))).inv :=
      m.gT.map_η h.g _
    have j : m.g.map (G.map (f.inv ≫ₐ z)) ≫ₐ (e.app (S.η X)).hom =
        (e.app (m.g (R.η L))).hom ≫ₐ (f.inv ≫ₐ z) :=
      e.natural (f.inv ≫ₐ z)
    change z ≫ₐ aid _ = (f.hom ≫ₐ m.g.map (u.hom ≫ₐ G.map f.inv ≫ₐ G.map z)) ≫ₐ
      (e.app (S.η X)).hom
    erw [Mor.seq_aid, ← G.map_seq, AF.map_seq, k, Mor.seq_assoc, Mor.seq_assoc, j,
      IsoA.inv_hom_seq, IsoA.hom_inv_seq]

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Map
