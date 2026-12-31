module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Conjugation.ConjugationStrong
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.BundleComparison
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Reversal.ReversalTorCut
public import OAI.NumberTheory.Langlands.AF.SubVia
import OAI.NumberTheory.Langlands.ExactA.CokIsoSquare
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.TorPres.TorPresTensor

/-!
# Conjugation: compatibility on torsion
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith

open scoped Ac

variable {R : Arith} {S R' S' : Arith}

variable {X Y : R.C}

instance AddMap.instTorsion (m : AddMap R S) [IsTorsion X] : IsTorsion (m.c X) :=
  ⟨(m.g.map_isZero (IsTorsion.zero (X := X))).of_iso (m.fiber.app X)⟩

@[implicit_reducible]
def AddMap.pres (m : AddMap R S) (P : TorPres X) : TorPres (m.c X) :=
  ⟨m.bundle P.A, m.bundle P.B, _, _, m.exactC P.short, have := P.isTorsion; inferInstance⟩

theorem AddMap.comm_pres (m : AddMap R S)
    {P : TorPres X} {Q : TorPres Y} {a b f} (h : P.Comm Q a b f) :
    (m.pres P).Comm (m.pres Q) (m.c.map a) (m.c.map b) (m.c.map f) :=
  ⟨show m.c.map _ ≫ₐ _ = _ ≫ₐ m.c.map _ by rw [← AF.map_seq, ← AF.map_seq, h.left],
   show m.c.map _ ≫ₐ _ = _ ≫ₐ m.c.map _ by rw [← AF.map_seq, ← AF.map_seq, h.right]⟩

namespace Conjugation

variable {r : Reversal R R'} {s : Reversal S S'}
  {m : TMap R S} {n : TMap R' S'}
  (c : Conjugation r s m n)
  [IsTorsion X] [IsTorsion Y]

/-- Compatibility isomorphism from one presentation. -/
def torOf (P : TorPres X) : IsoA (s.tor (m.c X)) (n.c (r.tor X)) :=
  let h := s.markOf_short (m.pres P)
  let k := n.exactC (r.markOf_short P)
  h.exact.cokIso k.exact h.epic k.epic (c.bundle P.B) (c.bundle P.A)
    (c.bundle_natural P.A P.B P.i)

theorem torOf_hom (P : TorPres X) :
    s.markOf (m.pres P) ≫ₐ (c.torOf P).hom =
      (c.bundle P.A).hom ≫ₐ n.c.map (r.markOf P) :=
  by dsimp [torOf]; rw [ExactA.cokIso_hom]

theorem torOf_natural {P : TorPres X} {Q : TorPres Y} {a b f} (h : P.Comm Q a b f) :
    s.tmap (m.c.map f) ≫ₐ (c.torOf P).hom = (c.torOf Q).hom ≫ₐ n.c.map (r.tmap f) := by
  apply (s.markOf_epic (m.pres Q)).cancel.mp
  rw [raₐ% s.markOf_tmap (m.comm_pres h), torOf_hom, raₐ% c.torOf_hom Q]
  erw [raₐ% c.bundle_natural P.A Q.A a,
    ← AF.map_seq, ← AF.map_seq, r.markOf_tmap h]

def tor (X : R.C) [IsTorsion X] : IsoA (s.tor (m.c X)) (n.c (r.tor X)) :=
  c.torOf (.chosen _)

theorem torOf_eq (P : TorPres X) : c.torOf P = c.tor X :=
  TorPres.constant c.torOf (fun _ _ _ _ h =>
    IsoA.ext (by simpa using c.torOf_natural h)) _ _

theorem markOf_tor (P : TorPres X) :
    s.markOf (m.pres P) ≫ₐ (c.tor X).hom =
      (c.bundle P.A).hom ≫ₐ n.c.map (r.markOf P) := by
  rw [← c.torOf_eq P, torOf_hom]

theorem mark_tor (A B : R.Bundle) {i : Mor A.obj B.obj} {p : Mor B.obj X}
    (h : ShortExactA i p) :
    s.mark (m.bundle A) (m.bundle B) (m.exactC h) ≫ₐ (c.tor X).hom =
      (c.bundle A).hom ≫ₐ n.c.map (r.mark A B h) :=
  c.markOf_tor ⟨A, B, i, p, h, inferInstance⟩

theorem tor_natural (f : Mor X Y) :
    s.tmap (m.c.map f) ≫ₐ (c.tor X).hom = (c.tor Y).hom ≫ₐ n.c.map (r.tmap f) :=
  TorPres.lift_induction (step := fun P Q _ _ _ h => by
    rw [← c.torOf_eq P, ← c.torOf_eq Q]; exact c.torOf_natural h) f

theorem push_torCut (U : Sb X) :
    (c.tor X).hom.push (s.torCut (m.c.sub U)) = n.c.sub (r.torCut U) := by
  rw [← U.ker_proj, m.exactC.sub_ker, s.torCut_ker, r.torCut_ker,
    n.exactC.sub_range, ← Mor.range_seq, c.tor_natural, (c.tor _).hom_epic.range_seq]

theorem comm_tor (P : TorPres X) :
    (s.pres (m.pres P)).Comm (n.pres (r.pres P))
      (c.bundle P.B).hom (c.bundle P.A).hom (c.tor X).hom :=
  ⟨c.bundle_natural P.A P.B P.i, c.markOf_tor P⟩

variable (A : R.Bundle) (B : S.Bundle)

/-- Corresponding bundle comparison on reversals. -/
def compare (i : IsoA (m.c A.obj) B.obj) :
    IsoA (n.c (r.bundle A).obj) (s.bundle B).obj :=
  (c.bundle A).symm.trans
    ⟨s.map B (m.bundle A) i.inv, s.map (m.bundle A) B i.hom,
     by rw [← s.map_seq, i.hom_inv]; exact s.map_aid _,
     by rw [← s.map_seq, i.inv_hom, s.map_aid]⟩

theorem cmp_compare (i : IsoA (m.c A.obj) B.obj) :
    n.cmp (r.bundle A) (s.bundle B) (c.compare A B i) =
      (c.app A.gen).symm.trans (s.g.iso (m.cmp A B i)).symm := by
  apply IsoA.ext
  change (n.bundle (r.bundle A)).map (s.bundle B) ((c.bundle A).inv ≫ₐ s.map _ _ _) = _
  rw [Bundle.map_seq _ (s.bundle (m.bundle A)), s.map_map, c.map_bundle_inv]
  rfl

theorem compare_cancel (i : IsoA (m.c A.obj) B.obj) :
    s.map (m.bundle A) B i.hom ≫ₐ (c.bundle A).hom = (c.compare A B i).inv :=
  rfl

theorem carries_compare (C : R.Bundle) (D : S.Bundle)
    {i : IsoA (m.c A.obj) B.obj} {j : IsoA (m.c C.obj) D.obj}
    {f : Mor A.obj C.obj} {g : Mor B.obj D.obj} (h : m.c.Carries i j f g) :
    n.c.Carries (c.compare C D j) (c.compare A B i) (r.map A C f) (s.map B D g) := by
  unfold AF.Carries
  rw [← (c.compare A B i).inv_isIso.cancel_right, ← (c.compare C D j).inv_isIso.cancel_left]
  simp only [Mor.seq_assoc, IsoA.hom_inv, IsoA.inv_hom_seq, Mor.seq_aid]
  rw [← compare_cancel, ← compare_cancel, Mor.seq_assoc, ← bundle_natural,
    ← Mor.seq_assoc, ← Mor.seq_assoc (s.map B D g), ← s.map_seq, ← s.map_seq, h.comm]

theorem compare_refl :
    c.compare A (m.bundle A) (.refl _) = (c.bundle A).symm := by
  apply IsoA.ext
  change _ ≫ₐ s.map _ _ (aid _) = _
  erw [s.map_aid (m.bundle A), Mor.seq_aid]

theorem subVia_cut (i : IsoA (m.c A.obj) B.obj) (U : A.Cut) :
    n.g.subVia (n.cmp (r.bundle A) (s.bundle B) (c.compare A B i)) (r.cut U) =
      s.cut (m.g.subVia (m.cmp A B i) U) := by
  rw [AF.subVia_eq_pull, cmp_compare]
  change (_ ≫ₐ (c.app A.gen).hom).pull _ = s.cut ((m.cmp A B i).hom.push _)
  rw [Mor.seq_pull, ← push_cut, (c.app _).hom_monic.pull_push, s.cut_push]
  rfl

variable {X' Y' : S.C} [IsTorsion X'] [IsTorsion Y']

def torCompare (i : IsoA (m.c X) X') : IsoA (n.c (r.tor X)) (s.tor X') :=
  (c.tor X).symm.trans (s.torIso i).symm

theorem subVia_torCut (i : IsoA (m.c X) X') (U : Sb X) :
    n.c.subVia (c.torCompare i) (r.torCut U) = s.torCut (m.c.subVia i U) := by
  rw [AF.subVia_eq_pull]
  change (s.tmap _ ≫ₐ (c.tor X).hom).pull _ = s.torCut (i.hom.push _)
  rw [Mor.seq_pull, ← c.push_torCut, (c.tor _).hom_monic.pull_push, s.torCut_push]

theorem carries_tmap {i : IsoA (m.c X) X'} {j : IsoA (m.c Y) Y'}
    {f : Mor X Y} {g : Mor X' Y'} (h : m.c.Carries i j f g) :
    n.c.Carries (c.torCompare j) (c.torCompare i) (r.tmap f) (s.tmap g) := by
  unfold AF.Carries
  rw [← (c.torCompare i).inv_isIso.cancel_right, ← (c.torCompare j).inv_isIso.cancel_left]
  simp only [Mor.seq_assoc, IsoA.hom_inv, IsoA.inv_hom_seq, Mor.seq_aid]
  change (s.tmap _ ≫ₐ (c.tor Y).hom) ≫ₐ _ = _ ≫ₐ s.tmap _ ≫ₐ (c.tor X).hom
  rw [Mor.seq_assoc, ← tor_natural, ← Mor.seq_assoc,
    ← Mor.seq_assoc (s.tmap g), ← s.tmap_seq, ← s.tmap_seq, h.comm]

theorem carries_markOf {P : TorPres X} {Q : TorPres X'}
    {a : IsoA (m.c P.A.obj) Q.A.obj} {b : IsoA (m.c P.B.obj) Q.B.obj}
    {i : IsoA (m.c X) X'} (h : (m.pres P).Comm Q a.hom b.hom i.hom) :
    n.c.Carries (c.compare P.A Q.A a) (c.torCompare i) (r.markOf P) (s.markOf Q) :=
  (((c.comm_tor P).inv).seq (s.comm_pres h.inv)).right

end Conjugation
end OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith
