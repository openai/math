module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Stars.Ouro.Quilt.Terms
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Stars.Ouro.Row

/-!
# If both kinds of target insertion disappear
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Stars.Ouro

open CategoryTheory Category Limits Preadditive HomologicalComplex
open SharedCat Mix

variable {I : Type} [LinearOrder I] {J : Finset I}
variable {C : Type*} [Category* C] [Preadditive C]
variable {M : Mix J J ⥤ C} {d : ℤ}

attribute [local instance] Abelian.hasFiniteBiproducts

variable {D : Type*} [Category* D] [Abelian D]

/-- Row exactness, vanishing target insertions. -/
structure Plain (N : Mix J J ⥤ D) : Prop where
  row : ∀ (a : Faces J) (i : ℤ), i < (J \ a.1).card →
    ((cubeFr (J \ a.1)).cochain (rowDiag N a)).ExactAt i
  jump : ∀ (x y : Mix J J), x.tgt ≠ y.tgt →
    ∀ f : x ⟶ y, N.map f = 0

namespace Quilt

variable (Q : Quilt M d) (F : C ⥤ D) [F.Additive]

lemma map_zero_of_entries {i j} (f : Q.X i ⟶ Q.X j)
    (h : ∀ a s, (rc a d).deg s = i → ∀ b t, (rc b d).deg t = j →
      F.map (Q.ι i a s ≫ f ≫ Q.π j b t) = 0) : F.map f = 0 := by
  refine ((Q.p i).map F).ι_ext fun a => ((Q.frame a).map F).ι_ext fun s hs =>
    ((Q.p j).map F).π_ext fun b => ((Q.frame b).map F).π_ext fun t ht => ?_
  erw [comp_zero, comp_zero, zero_comp, zero_comp, assoc, assoc, assoc]
  have k := h a s hs b t ht
  erw [ι, π, F.map_comp, F.map_comp, F.map_comp, F.map_comp, assoc] at k
  exact k

variable (h : Plain (M ⋙ F))
include h

lemma map_edge {x y} (hne : x.tgt ≠ y.tgt) :
    F.map ((mc J d).edge M x y) = 0 := by
  unfold Cell.edge
  split
  next hle =>
    have z : F.map (M.map (homOfLE hle)) = 0 := h.jump x y hne _
    rw [F.map_zsmul, z, smul_zero]
  next => rw [F.map_zero]

variable [HasFiniteBiproducts C]

lemma map_leap {i} {x y} (hx : (mc J d).deg x = i) (hy : y.tgt ≠ ∅) :
    F.map (Q.leap i x y) = 0 := by
  by_cases g : x ∈ Set.range (target J J)
  · obtain ⟨a, rfl⟩ := g
    erw [leap_target _ (show (sc J d).deg a = i from hx),
      F.map_comp, map_edge F h hy.symm, comp_zero]
  · rw [leap_zero _ _ g, F.map_zero]

lemma map_d1 (i) : F.map (Q.d1 i (i+1)) = 0 := by
  apply map_zero_of_entries
  intro a s hs b t ht
  rw [d1_entry _ hs ht]
  split
  · exact F.map_zero _ _
  · exact map_edge F h (mt Subtype.ext ‹_›)

lemma map_d2 (i) : F.map (Q.d2 i (i+1)) = 0 := by
  apply map_zero_of_entries
  intro a s hs b t ht
  rw [d2_entry _ hs ht]
  exact map_leap Q F h hs b.2.2.ne_empty

lemma map_delta (i) : F.map (Q.δ i (i+1)) = F.map (Q.d0 i (i+1)) := by
  rw [decomp, F.map_add, F.map_add, map_d1 Q F h, map_d2 Q F h, add_zero, add_zero]

end Quilt

lemma exact_diag {A : Type} [Finite A] (R : A → CochainComplex D ℤ) (K : CochainComplex D ℤ)
    (p : ∀ i, Parts (fun a => (R a).X i) (K.X i))
    (diag : ∀ i, K.d i (i+1) = (p i).diag (p (i+1)) (fun a => (R a).d i (i+1)))
    {i} (h : ∀ a, (R a).ExactAt i) : K.ExactAt i := by
  let ι (a) : R a ⟶ K :=
    ⟨fun n => (p n).ι a, by rintro n _ rfl; rw [diag, Parts.ι_diag]⟩
  let π (a) : K ⟶ R a :=
    ⟨fun n => (p n).π a, by rintro n _ rfl; rw [diag, Parts.diag_π]⟩
  let q : Parts R K := Parts.ofEpi ι π
    (fun _ => hom_ext _ _ fun _ => Parts.ι_π _ _)
    (fun e => hom_ext _ _ fun _ => Parts.ι_π_ne _ e)
    Parts.Sparse.finite (fun f g h =>
      hom_ext _ _ fun n => (p n).ι_ext fun a =>
        congrArg (fun m : R a ⟶ K => m.f n) (h a))
  rw [exactAt_iff_isZero_homology]
  exact (q.map (homologyFunctor D _ i)).isZero_iff.mpr fun a => (h a).isZero_homology

variable [HasFiniteBiproducts C]

lemma Quilt.plain (Q : Quilt M d) (F : C ⥤ D) [F.Additive] (h : Plain (M ⋙ F))
    {i : ℤ} (hi : i - d < J.card) :
    ((F.mapHomologicalComplex _).obj Q.loop).ExactAt i := by
  refine exact_diag (fun a => (F.mapHomologicalComplex _).obj (Q.R a))
    ((F.mapHomologicalComplex _).obj Q.loop) (fun n => (Q.p n).map F) ?_
    (fun a => row_exact (Q.frame a) F hi (h.row a))
  intro n
  apply ((Q.p n).map F).ι_ext
  intro a
  erw [Parts.ι_diag]
  change F.map ((Q.p n).ι a) ≫ F.map (Q.δ _ _) = _
  erw [Q.map_delta F h, ← F.map_comp, Quilt.d0, Parts.ι_diag, F.map_comp]
  rfl

/-- Basic quilt with standard cochain rows. -/
def classic (e : targetDiag M ⟶ sourceDiag M) (d) : Quilt M d where
  e := e
  R a := (rc a d).cochain (rowDiag M a)
  frame _ := .canonical _ _
  X n := ∐ (fun a => ((rc a d).cochain (rowDiag M a)).X n)
  p _ := .coproduct .finite

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Stars.Ouro
