module

public import OAI.CategoryTheory.Langlands.SeqA.Seq
public import OAI.NumberTheory.Langlands.Serre.Desc
import OAI.NumberTheory.Langlands.EquivExact
import OAI.NumberTheory.Langlands.AF.DensityFull

/-!
# Sequential Serre quotients
-/

@[expose] public noncomputable section

namespace OAI.CategoryTheory.Langlands.SeqA

open NumberTheory.Langlands

open scoped Ac

universe u

variable {C : Ac.{u}} [Abel C] {S : Serre C} (Q : S.Quo)



private theorem dc {α : ℕ → Type*} (a : α 0) (p : ∀ i, α i → α (i+1) → Prop)
    (h : ∀ i x, ∃ y, p i x y) :
    ∃ x : ∀ i, α i, ∀ i, p i (x i) (x (i+1)) := by
  choose f hf using h
  exact ⟨Nat.rec a f,fun i => hf i _⟩

theorem map_essSurj : (map Q.F).EssSurj := by
  intro X
  let A i := Σ Y, IsoA (Q.F Y) (ev i X)
  obtain ⟨x,hx⟩ : ∃ x : ∀ i, A i, ∀ i,
      ∃ f : Mor (x i).1 (x (i+1)).1, (x i).2.hom ≫ₐ step X i =
        Q.F.map f ≫ₐ (x (i+1)).2.hom := by
    refine dc (α := A) ⟨Q.repr _,IsoA.refl _⟩
      (fun i x y => ∃ f, x.2.hom ≫ₐ step X i = Q.F.map f ≫ₐ y.2.hom) ?_
    intro i a
    obtain ⟨B,s,f,hs,h⟩ := Q.left_roof (Y := Q.repr _) (a.2.hom ≫ₐ step X i)
    let e := (Q.map_isIso hs).iso
    refine ⟨⟨B,e.symm⟩,f,?_⟩
    rw [← h, Mor.seq_assoc]
    exact (by rw [show Q.F.map s ≫ₐ e.symm.hom = _ from e.hom_inv,Mor.seq_aid])
  choose f hf using hx
  let Y := mk _ f
  let g : Mor (map Q.F Y) X := shape.hom (fun i => (x i).2.hom) hf
  have : g.IsIso := shape.iso_iff.mpr fun i => (x i).2.hom_isIso
  exact ⟨Y, ⟨this.iso⟩⟩


theorem sub_le {X : SeqA C} {U V : Sb X}
    (h : ∀ i, (ev i).sub U ≤ (ev i).sub V) : U ≤ V := by
  rw [← U.range_incl, ← V.ker_proj, Mor.range_le_ker_iff]
  refine shape.ext fun i => Mor.range_le_ker_iff.mp ?_
  exact (h i).trans_eq ((shape.eval_exact i) V.short).exact.range

theorem map_sub_surj {X : SeqA C} :
    Function.Surjective ((map Q.F).sub (X := X)) := by
  intro T
  let U i : Sb (Q.F (ev i X)) := (ev i).sub T
  have hu i : (Q.F.map (step X i)).push (U i) ≤ U (i+1) := by
    change (shape.arrow i (map Q.F X)).push (((shape.eval (shape.src i)).map T.incl).range) ≤ _
    rw [← Mor.range_seq, shape.natural]
    exact Mor.range_seq_le _ _
  let A i := {V // Q.F.sub (X := ev i X) V = U i}
  obtain ⟨s,hs⟩ := Q.sub_surj (U 0)
  obtain ⟨x,hx⟩ := dc (α := A) ⟨s,hs⟩
    (fun i x y => (step X i).push x.val ≤ y.val) (by
      intro i x
      obtain ⟨V,hV⟩ := Q.sub_surj (U (i+1))
      exact ⟨⟨_ ⊔ V, by rw [Q.exact.sub_sup,hV,Q.exact.sub_push,x.2,
        sup_eq_right.mpr (hu i)]⟩, le_sup_left⟩)

  let S i := (x i).val
  let f i := (S (i+1)).lift ((S i).incl ≫ₐ step X i) (by
    rw [Mor.range_seq, Sb.range_incl]
    exact hx i)
  let g : Mor (mk _ f) X := shape.hom (fun i => (S i).incl)
    (fun i => ((S (i+1)).lift_incl ..).symm)
  refine ⟨g.range,?_⟩
  rw [(shape.map_exact Q.exact).sub_range]
  have h i : (ev i).sub ((map Q.F).map g).range = U i := by
    rw [(shape.eval_exact i).sub_range]
    exact (x i).2
  exact le_antisymm (sub_le fun i => (h i).le) (sub_le fun i => (h i).ge)


/-- Descent across the termwise quotient. -/
theorem map_desc [Serre.Available.{u}] {D : Ac} [Abel D]
    {G : AF (SeqA C) D} (hg : G.Exact)
    (hn : ∀ X, (∀ i, IsZeroA (Q.F (ev i X))) → IsZeroA (G X)) :
    ∃ L : AF (SeqA Q.cat) D, L.Exact ∧ Nonempty (AI ((map Q.F).seq L) G) := by
  let S' : Serre (SeqA C) :=
    { null := fun X => ∀ i, S.null (ev i X)
      zero := fun _ => S.zero
      exact := fun _ _ _ _ _ h =>
         (forall_congr' (fun i => S.exact (shape.short_iff.mp h i))).trans forall_and }
  let q := Serre.quo S'
  let F := map Q.F
  have hf := shape.map_exact Q.exact
  have hn' X : S'.null X ↔ IsZeroA (F X) := by
    constructor
    · exact fun h => shape.ext fun i => (Q.null_iff _).mp (h i)
    · exact fun h i => (Q.null_iff _).mpr (congrArg (ev i).map h)
  have hf' := Serre.inverts hf fun X => (hn' X).mp
  let H := q.desc F hf'
  have he := q.desc_exact F hf' hf
  have hfi : H.Faithful := he.faithful_iff.mpr fun X h =>
    (q.null_iff _).mp ((hn' (q.repr X)).mpr h)
  have hfu : H.Full := he.full_of_sub_bijective fun X => ⟨hfi.sub_injective, fun T => by
    obtain ⟨U,hU⟩ := map_sub_surj Q (X := q.repr X) T
    refine ⟨(q.F.map U.incl).range,?_⟩
    rw [he.sub_range,q.desc_map]
    exact hU⟩

  have hess : H.EssSurj := by
    intro X
    obtain ⟨Y,h⟩ := map_essSurj Q X
    exact ⟨q.F Y,h⟩
  let e := (show H.IsEquiv from ⟨hfu,hfi,hess⟩).equiv
  have hg' := Serre.inverts (S := S') hg fun X h => hn X fun i => (Q.null_iff _).mp (h i)
  let K := q.desc G hg'
  refine ⟨e.inverse.seq K,e.symm.exact.seq (q.desc_exact G hg' hg),⟨?_⟩⟩
  change AI (F.seq _) _
  exact ((AI.ofEq (q.seq_desc F hf').symm).post _).trans
    (((e.unit.symm.post K).pre q.F).trans (AI.ofEq (q.seq_desc G hg')))

end OAI.CategoryTheory.Langlands.SeqA
