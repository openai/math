module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.ConjugationOps
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Reversal.ReversalTiltSup
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Reversal.ReversalBundle
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.IsoCut

/-!
# Consequences of conjugation: bundle compatibility and strength
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Conjugation

open scoped Ac

variable {R : Arith} {S R' S' T T' : Arith}

open Bundle

variable {r : Reversal R R'} {s : Reversal S S'}

section

variable {m : TMap R S} {n : TMap R' S'}
  (c : Conjugation r s m n)
  (A B : R.Bundle)

theorem map_bundle_hom :
    (s.bundle (m.bundle A)).map (n.bundle (r.bundle A)) (c.bundle A).hom =
      (c.app A.gen).hom :=
  Fits.map_lift_hom (c.fits A)

theorem map_bundle_inv :
    (n.bundle (r.bundle A)).map (s.bundle (m.bundle A)) (c.bundle A).inv =
      (c.app A.gen).inv :=
  Fits.map_lift_inv (c.fits A)

theorem bundle_natural (f : Mor A.obj B.obj) :
    s.map (m.bundle A) (m.bundle B) (m.c.map f) ≫ₐ (c.bundle A).hom =
      (c.bundle B).hom ≫ₐ n.c.map (r.map A B f) := by
  apply (s.bundle (m.bundle B)).map_injective (n.bundle (r.bundle A))
  rw [map_seq _ (s.bundle (m.bundle A)), map_seq _ (n.bundle (r.bundle B)),
    s.map_map, m.bundle_map, map_bundle_hom, map_bundle_hom, n.bundle_map, r.map_map]
  exact c.natural _

theorem bundle_unit :
    s.unitBundle.hom ≫ₐ s.map (m.bundle R.unit) S.unit m.tc.unit.inv ≫ₐ
      (c.bundle R.unit).hom =
    n.tc.unit.hom ≫ₐ n.c.map r.unitBundle.hom := by
  apply S'.unit.map_injective (n.bundle (r.bundle R.unit))
  rw [map_seq _ (s.bundle S.unit), map_seq _ (s.bundle (m.bundle R.unit)),
    map_seq _ (n.bundle R'.unit), s.map_unitBundle_hom, s.map_map,
    m.unit_inv, map_bundle_hom, n.unit_hom, n.bundle_map, r.map_unitBundle_hom]
  exact c.unit

theorem bundle_mul :
    (s.mulBundle (m.bundle A) (m.bundle B)).hom ≫ₐ
      s.map (m.bundle (A.tensor B)) ((m.bundle A).tensor (m.bundle B))
        (m.tc.mul A.obj B.obj).inv ≫ₐ
      (c.bundle (A.tensor B)).hom =
    (c.bundle A).hom ⊗ₐ (c.bundle B).hom ≫ₐ
      (n.tc.mul _ _).hom ≫ₐ n.c.map (r.mulBundle A B).hom := by
  apply ((s.bundle (m.bundle A)).tensor (s.bundle (m.bundle B))).map_injective
    (n.bundle (r.bundle (A.tensor B)))
  rw [map_seq _ (s.bundle ((m.bundle A).tensor (m.bundle B))),
    map_seq _ (s.bundle (m.bundle (A.tensor B))),
    map_seq _ ((n.bundle (r.bundle A)).tensor (n.bundle (r.bundle B))),
    map_seq _ (n.bundle ((r.bundle A).tensor (r.bundle B))),
    s.map_mulBundle_hom, s.map_map, m.mul_inv, map_bundle_hom,
    map_tensor, map_bundle_hom, map_bundle_hom, n.mul_hom, n.bundle_map, r.map_mulBundle_hom]
  exact c.mul A.gen B.gen

theorem push_cut {X : R.G} (U : Sb X) :
    (c.app X).hom.push (s.cut (m.g.sub U)) = n.g.sub (r.cut U) := by
  rw [← U.ker_proj, m.exactG.sub_ker, s.cut_ker, r.cut_ker,
    n.exactG.sub_range, ← Mor.range_seq, c.natural, (c.app _).hom_epic.range_seq]

open scoped NNReal

private theorem tiltSup (J : List (ℝ≥0 × (m.bundle A).Cut)) (x : ℝ) :
    (n.bundle (r.bundle A)).tiltSup
      (J.map fun p => (p.1, (c.app A.gen).hom.push (s.cut p.2))) x =
    (s.bundle (m.bundle A)).tiltSup (J.map fun p => (p.1, s.cut p.2)) x := by
  rw [← (s.bundle (m.bundle A)).tiltSup_iso (n.bundle (r.bundle A)) (c.bundle A)]
  simp only [List.map_map, Function.comp_def, mapIso_hom, map_bundle_hom]

end

variable {m : Map R S} {n : Map R' S'}
  (c : Conjugation r s m.toTMap n.toTMap)
include c

private theorem strong_left (hn : n.Strong) : m.Strong := by
  intro A J y
  let x := (J.map (fun p => (p.1 : ℝ))).sum - y
  have h := hn (r.bundle A) (J.map fun p => (p.1, r.cut p.2)) x
  have k := c.tiltSup A (J.map fun p => (p.1, m.g.sub p.2)) x
  rw [r.tiltSup] at h
  rw [s.tiltSup] at k
  have hr (U : A.Cut) : S.rank (m.g.sub U).obj = R.rank U.obj :=
    (S.rank_iso (m.exactG.leftExact.objComp_isIso U).iso.symm).trans (m.rank_eq _)
  have hrA : (m.bundle A).rank = A.rank := m.rank_eq _
  have hd : (m.bundle A).deg = A.deg := m.deg_eq _
  simp only [List.map_map, Function.comp_def, x, sub_sub_cancel] at h k
  simp only [c.push_cut, hr, hrA, hd] at k
  have e := k.symm.trans h
  have aux {a b : EReal} {t : ℝ} (h : a - ↑t = b - ↑t) : a = b := by
    simpa only [EReal.sub_add_cancel] using congrArg (· + (t : EReal)) h
  exact aux e

theorem strong_iff : m.Strong ↔ n.Strong :=
  ⟨c.symm.strong_left, c.strong_left⟩

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Conjugation
