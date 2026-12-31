module

public import OAI.NumberTheory.Langlands.TensorDense
public import OAI.CategoryTheory.Langlands.TensorBifunctor
public import OAI.NumberTheory.Langlands.BiAF.BiExact
import OAI.CategoryTheory.Langlands.TensorTransfer.TransferSeed
import OAI.NumberTheory.Langlands.AF.DenseMulti
import OAI.NumberTheory.Langlands.DenseTransport
import OAI.NumberTheory.Langlands.TensorPP.PPBasic
import OAI.CategoryTheory.Langlands.TensorUnitCoherence

/-!
# Building tensor coherence from the product

We have a biexact extension `m` with cylinder formulas. We extend
the seeds for the structural isomorphisms, checking subobject compatibility
by the cylinder laws. The coherence diagrams then hold automatically by
transfer.
-/

namespace OAI.CategoryTheory.Langlands.DenseBuild

open NumberTheory.Langlands

open scoped Ac
open TensorTransfer

noncomputable section
universe u
variable {C D : Ac.{u}} [Tensor C] [Abel D]

section Cylinder

variable {P : PP C} (T : TensorPP P.toRawPP)

private lemma assoc₂ (X Y Z : C) (p : P.pred Y) :
    P.map (tAssoc X Y Z).hom (T.cyl Z (T.lcyl X p)) = T.lcyl X (T.cyl Z p) := by
  apply P.map_hom_injective (tBraid X _)
  apply P.map_hom_injective (tAssoc Y Z X)
  rw [T.braid_lcyl, T.cyl_assoc, ← P.map_seq, ← P.map_seq, tHexagon]
  rw [P.map_seq, ← T.cyl_map, T.braid_lcyl, P.map_seq, T.cyl_assoc, T.cyl_iso]

private lemma assoc₃ (X Y Z : C) (p : P.pred Z) :
    P.map (tAssoc X Y Z).hom (T.lcyl (X ⊗ₒ Y) p) = T.lcyl X (T.lcyl Y p) := by
  rw [TensorPP.lcyl, ← T.cyl_assoc p X Y, ← P.map_seq, ← P.map_seq, tHexagon,
    P.map_seq, ← T.cyl_map, P.map_seq]
  change P.map _ (P.map _ (T.cyl Y (T.lcyl X p))) = _
  rw [assoc₂, ← T.lcyl_map]
  rfl

private lemma lunit (X : C) (p : P.pred X) :
    P.map (tLUnit X).hom (T.lcyl (tUnit C) p) = p := by
  rw [TensorPP.lcyl, ← P.map_seq, tBraid_tLUnit, T.cyl_unit]

end Cylinder

variable {F : AF C D} {T : TensorPP F.pp.toRawPP} {m : BiAF D D D}
  {a : BiAI (m.pre F F) ((tensorBi C).post F)}

public structure Fit (T : TensorPP F.pp.toRawPP) {m : BiAF D D D}
    (a : BiAI (m.pre F F) ((tensorBi C).post F)) : Prop where
  exact : m.Exact
  right (Y : C) {X : C} (p : Sb (F X)) :
    (a.app X Y).hom.push ((m.right (F Y)).sub p) = T.cyl Y p
  left (X : C) {Y : C} (p : Sb (F Y)) :
    (a.app X Y).hom.push ((m.left (F X)).sub p) = T.lcyl X p

namespace Fit

variable (h : Fit T a)

include h

section Graft

variable {n : BiAF D D D} {t : BiAF C C C}
  (en : n.Exact) (b : BiAI (n.pre F F) (t.post F)) (X Y Z : C)

include en

private lemma graft₁ (p : Sb (F X)) :
    (graftIso a b X Y Z).hom.push (((graft m n).focus (F Y) (F Z)).sub p) =
      (b.app (X ⊗ₒ Y) Z).hom.push ((n.right (F Z)).sub (T.cyl Y p)) := by
  change ((n.right (F Z)).map (a.app X Y).hom ≫ₐ _).push
    (((m.right _).seq (n.right _)).sub p) = _
  erw [Mor.seq_push, (h.exact.right _).seq_sub, ← (en.right _).sub_push, h.right]
  rfl

private lemma graft₂ (p : Sb (F Y)) :
    (graftIso a b X Y Z).hom.push (((graft m n).rotate.focus (F Z) (F X)).sub p) =
      (b.app (X ⊗ₒ Y) Z).hom.push ((n.right (F Z)).sub (T.lcyl X p)) := by
  change ((n.right (F Z)).map (a.app X Y).hom ≫ₐ _).push
    (((m.left _).seq (n.right _)).sub p) = _
  erw [Mor.seq_push, (h.exact.left _).seq_sub, ← (en.right _).sub_push, h.left]
  rfl

omit h in
private lemma graft₃ (p : Sb (F Z)) :
    (graftIso a b X Y Z).hom.push
      (((graft m n).rotate.rotate.focus (F X) (F Y)).sub p) =
      (b.app (X ⊗ₒ Y) Z).hom.push ((n.left (F (X ⊗ₒ Y))).sub p) := by
  have e : ((graft m n).rotate.rotate.focus (F X) (F Y)).sub p =
      (n.left (m (F X) (F Y))).sub p := by
    change (n.map (m.map (aid _) (aid _)) p.incl).range = _
    rw [m.map_aid]
    rfl
  rw [e]
  change (n.map (a.app X Y).hom (aid _) ≫ₐ _).push _ = _
  erw [Mor.seq_push, en.push_sub_left _ _ (a.app X Y).hom_epic, Mor.aid_push]
  rfl

end Graft

omit h in
private def turn (a : BiAI (m.pre F F) ((tensorBi C).post F)) :
    BiAI (m.flip.pre F F) ((tensorBi C).flip.post F) := a.flip

omit h in
private lemma assoc_test (X Y Z)
    {p : Sb (m (m (F X) (F Y)) (F Z))} {q : Sb (m (F X) (m (F Y) (F Z)))}
    (e : (F.map (tAssoc X Y Z).hom).push ((graftIso a a X Y Z).hom.push p) =
      (graftIso a (turn a) Y Z X).hom.push q) :
    ((assocSeed a).app X Y Z).hom.push p = q := by
  let i := graftIso a (turn a) Y Z X
  change ((graftIso a a X Y Z).hom ≫ₐ F.map (tAssoc X Y Z).hom ≫ₐ i.inv).push p = q
  rw [Mor.seq_push, Mor.seq_push, e, ← Mor.seq_push, i.hom_inv, Mor.aid_push]

private lemma assoc_extends (d : F.SubquotDense) : Ext₃ (assocSeed a) := by
  refine (assocSeed a).lift_dense d d d ?_ ?_ ?_ ?_ ?_
  · exact graft_sections (fun e f => e.seq f) h.exact.left h.exact.right h.exact.left h.exact.right
  · have k := graft_sections (P := AF.Exact) (fun e f => e.seq f) h.exact.left h.exact.right
      h.exact.flip.left h.exact.flip.right
    exact ⟨k.2.2, k.1, k.2.1⟩
  · intro X Y Z p
    apply assoc_test X Y Z
    erw [h.graft₁ h.exact, graft₃ h.exact.flip, h.right]
    exact (T.cyl_assoc p Y Z).trans (h.right (Y ⊗ₒ Z) p).symm
  · intro Y Z X p
    apply assoc_test X Y Z
    erw [h.graft₂ h.exact, h.graft₁ h.exact.flip, h.right]
    exact (assoc₂ T X Y Z p).trans (h.left X (T.cyl Z p)).symm
  · intro Z X Y p
    apply assoc_test X Y Z
    erw [graft₃ h.exact, h.graft₂ h.exact.flip, h.left]
    exact (assoc₃ T X Y Z p).trans (h.left X (T.lcyl Y p)).symm

omit h in
private lemma braid_test (X Y) {p : Sb (m (F X) (F Y))} {q : Sb (m (F Y) (F X))}
    (e : (F.map (tBraid X Y).hom).push ((a.app X Y).hom.push p) = (a.app Y X).hom.push q) :
    ((braidSeed a).app X Y).hom.push p = q := by
  change ((a.app X Y).hom ≫ₐ F.map (tBraid X Y).hom ≫ₐ (a.app Y X).inv).push p = q
  rw [Mor.seq_push, Mor.seq_push, e, ← Mor.seq_push]
  simp

private lemma braid_extends (d : F.SubquotDense) : Ext₂ (braidSeed a) := by
  refine d.lift_bi d h.exact h.exact.flip _ ?_ ?_
  · intro X Y p
    apply braid_test
    erw [h.right, h.left]
    rfl
  · intro X Y p
    apply braid_test
    erw [h.left, h.right]
    exact T.braid_lcyl X p

private lemma draft (d : F.SubquotDense) : Nonempty (Draft a) := by
  refine exists_draft a (h.assoc_extends d) (h.braid_extends d) ?_ ?_
  · refine d.exists_ai (h.exact.left _) (AF.Exact.id D) _ ?_
    intro X p
    change ((a.app _ X).hom ≫ₐ F.map (tLUnit X).hom).push _ = _
    erw [Mor.seq_push, h.left, AF.id_sub]
    exact lunit T X p
  · refine d.exists_ai (h.exact.right _) (AF.Exact.id D) _ ?_
    intro X p
    change ((a.app X _).hom ≫ₐ F.map (tRUnit X).hom).push _ = _
    erw [Mor.seq_push, h.right, AF.id_sub]
    exact T.cyl_unit p

public theorem realization (d : F.SubquotDense) :
    ∃ (_ : Tensor D) (_ : TensorExact D) (n : F.Monoidal),
    ∀ (Y : C) {X : C} (p : Sb (F X)),
      T.cyl Y p = (n.mul X Y).hom.push ((tRight (F Y)).sub p) := by
  obtain ⟨w⟩ := h.draft d
  have s : BiStrong True m :=
    ⟨fun _ => strong (h.exact.left _), fun _ => strong (h.exact.right _)⟩
  let := w.tensor s (dense d)
  exact ⟨inferInstance, ⟨h.exact.left, h.exact.right⟩, w.monoidal s (dense d),
    fun Y {_} p => (h.right Y p).symm⟩

end Fit

end
end OAI.CategoryTheory.Langlands.DenseBuild
