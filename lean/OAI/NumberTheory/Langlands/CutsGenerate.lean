module

public import OAI.NumberTheory.Langlands.RawPP.Closed.Normal
public import OAI.NumberTheory.Langlands.PPLengthBasic
import OAI.NumberTheory.Langlands.CutsPi
import OAI.NumberTheory.Langlands.RawPP.Hom.PPFactor

/-!
# Length and embeddings on generated systems

Finite joint lengths determine all lengths and hence the complete predicate
diagram if lengths are strict. This gives a useful embedding criterion for
generated systems, applied in particular to the product systems of P2.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands

open scoped Ac

variable {C : Ac} {G : Type} [AddCommGroup G] {ι : Type*} [Nonempty ι]

namespace RawPP.Length

/-- If lengths agree on intersections of finitely many generators from
subsystems (testing one per subsystem suffices), they agree on the join. -/
theorem eq_of_mem_iSup {S : PP C} (U : ι → S.Closed) (L M : S.Length G)
    (h : ∀ (s : Finset ι), s.Nonempty → ∀ {X} (p : ι → S.pred X),
      (∀ i, (U i).mem (p i)) → L (s.inf p) = M (s.inf p))
    {X} {x : S.pred X} (hx : (⨆ i, U i).mem x) :
    L x = M x := by
  obtain ⟨s, Y, f, p, ne, hp, rfl⟩ := Closed.exists_map_inf U hx
  have h₂ : L (s.inf p ⊓ S.pre f ⊥) = M (s.inf p ⊓ S.pre f ⊥) := by
    rw [← Finset.inf_const ne (S.pre f ⊥), ← Finset.inf_inf]
    exact h s ne _ fun i => (U i).inf (hp i) ((U i).pre f (U i).bot)
  exact add_left_cancel (by rw [← L.add f (s.inf p), h s ne p hp, h₂, ← M.add])

end RawPP.Length

namespace PP

variable [PartialOrder G]

/-- Map extension criterion. The length on the source needn't be strict. -/
theorem exists_extension_joint {R : ι → RawPP C} {S : PP C} {T : RankPP C G}
    (L : S.Length G) (f : ∀ i, (R i).Hom S) (g : ∀ i, (R i).Hom T)
    (hf : (⨆ i, (f i).range) = ⊤)
    (h : ∀ (s : Finset ι), s.Nonempty → ∀ {X} (p : ∀ i, (R i).pred X),
      L (s.inf fun i => f i (p i)) = T.len (s.inf fun i => g i (p i))) :
    ∃ F : S.Hom T, (∀ {X} (x : S.pred X), T.len (F x) = L x) ∧
      ∀ i {X} (x : (R i).pred X), F (f i x) = g i x := by
  let P : Bool → PP C
    | false => S
    | true => T.toPP
  let Z := PP.pi P
  let α : Z.Hom S := RawPP.proj _ false
  let β : Z.Hom T := RawPP.proj _ true
  let pair (i : ι) : (R i).Hom Z := RawPP.Hom.pi fun
    | false => f i
    | true => g i
  let W := ⨆ i, (pair i).range
  have mw (i : ι) {X} (x : (R i).pred X) : W.mem (pair i x) :=
    le_iSup (fun i => (pair i).range) i ((pair i).app_mem_range x)
  let a := α.comp W.incl
  let b := β.comp W.incl
  have sur : a.Surjective := by
    have k : (⨆ i, (f i).range) ≤ a.range := by
      refine iSup_le fun i => ?_
      rintro X _ ⟨x, rfl⟩
      exact ⟨⟨_, mw i x⟩, rfl⟩
    rw [hf] at k
    exact fun _ _ => k trivial
  have len {X} (z : W.pp.pred X) : L (a z) = T.len (b z) := by
    refine RawPP.Length.eq_of_mem_iSup (S := Z) _ (L.comp α) (T.len.comp β) ?_ z.property
    intro s ne X p hp
    choose q eq using hp
    rw [RawPP.Length.comp_val, RawPP.Length.comp_val, α.app_finset_inf, β.app_finset_inf,
      ← show (fun i => pair i (q i)) = p from funext eq]
    exact h s ne q
  have ord {X} (x y : W.pp.pred X) (le : a x ≤ a y) : b x ≤ b y := by
    apply inf_eq_left.mp
    by_contra ne
    have lt := T.strict (lt_of_le_of_ne inf_le_left ne)
    erw [← b.app_inf, ← len, ← len, a.app_inf, inf_eq_left.mpr le] at lt
    exact lt_irrefl _ lt
  obtain ⟨F, hF⟩ := b.exists_descend a sur
    (fun _ x y e => le_antisymm (ord x y e.le) (ord y x e.ge))
  refine ⟨F, ?_, fun i _ x => hF ⟨_, mw i x⟩⟩
  intro X x
  obtain ⟨z, rfl⟩ := sur x
  erw [hF, len]

end PP
end OAI.NumberTheory.Langlands
