module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Depth.Biproduct
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Depth.Mat.Map

/-!
# Row-coordinate depth matrices

A level identity matrix need not be bounded as an operator on the Banach fold.
For the coordinate legs needed in the arithmetic graph argument, each row
has at most one nonzero entry. This file introduces the corresponding predicate.
-/

set_option autoImplicit false

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open CategoryTheory Limits

namespace BSD.Depth.Mat

variable {C D : Type*} [Category C] [Category D] [Preadditive C] [Preadditive D]
  {X Y Z : DSeq C}

/-- Level identities, at most one nonzero per output. -/
structure RowCoord (f : Mat X Y) : Prop where
  levelId : LevelId f
  unique : ∀ {y x x'}, f y x ≠ 0 → f y x' ≠ 0 → x = x'

namespace RowCoord

lemma zero : RowCoord (0 : Mat X Y) :=
  ⟨fun _ _ => .inl rfl, fun h => False.elim (h rfl)⟩

lemma id (X : DSeq C) : RowCoord (Mat.id X) where
  levelId := levelId_id X
  unique := by
    intro y x z hx hz
    have hyx : y = x := by_contra fun h => hx (id_ne h)
    have hyz : y = z := by_contra fun h => hz (id_ne h)
    exact hyx.symm.trans hyz

variable {f : Mat X Y}

lemma cases (h : f.RowCoord) (y : Y.ι) :
    (∀ x, f y x = 0) ∨
    ∃ x, X.d x = Y.d y ∧ (∃ e, f y x = eqToHom e) ∧ ∀ x', x' ≠ x → f y x' = 0 := by
  by_cases hz : ∀ x, f y x = 0
  · exact .inl hz
  obtain ⟨x, hx⟩ := not_forall.mp hz
  obtain ⟨d, e⟩ := (h.levelId y x).resolve_left hx
  exact .inr ⟨x, d, e, fun x' ne => by_contra fun hx' => ne (h.unique hx' hx)⟩

lemma map (h : f.RowCoord) (F : C ⥤ D) [F.Additive] : (f.map F).RowCoord where
  levelId y x := by
    rw [map_apply]
    rcases h.levelId y x with hz | ⟨d, e, he⟩
    · exact .inl (by rw [hz, F.map_zero])
    · exact .inr ⟨d, congrArg F.obj e, by rw [he, eqToHom_map]⟩
  unique a b := h.unique (fun hx => a (by rw [map_apply, hx, F.map_zero]))
    (fun hx => b (by rw [map_apply, hx, F.map_zero]))

lemma comp [∀ A B : C, TopologicalSpace (A ⟶ B)]
    (hf : f.RowCoord) {g : Mat Y Z} (hg : g.RowCoord) :
    (f.comp g).RowCoord := by
  have mid {z x} (h : f.comp g z x ≠ 0) :
      ∃ y, f y x ≠ 0 ∧ g z y ≠ 0 ∧ f.comp g z x = f y x ≫ g z y := by
    obtain ⟨y, hy⟩ : ∃ y, f y x ≫ g z y ≠ 0 := by
      by_contra! hz
      exact h (by simp_rw [comp_apply, hz, tsum_zero])
    have ny : g z y ≠ 0 := fun e => hy (by rw [e, Limits.comp_zero])
    refine ⟨y, fun e => hy (by rw [e, Limits.zero_comp]), ny, tsum_eq_single y ?_⟩
    intro y' hne
    have : g z y' = 0 := by_contra fun ny' => hne (hg.unique ny' ny)
    rw [this, Limits.comp_zero]
  constructor
  · intro z x
    by_cases h : f.comp g z x = 0
    · exact .inl h
    obtain ⟨y, hf', hg', e⟩ := mid h
    obtain ⟨df, ef, he⟩ := (hf.levelId y x).resolve_left hf'
    obtain ⟨dg, eg, he'⟩ := (hg.levelId z y).resolve_left hg'
    exact .inr ⟨df.trans dg, ef.trans eg, by rw [e, he, he', eqToHom_trans]⟩
  · intro z x x' hx hx'
    obtain ⟨y, hy, ny, _⟩ := mid hx
    obtain ⟨y', hy', ny', _⟩ := mid hx'
    obtain rfl : y = y' := hg.unique ny ny'
    exact hf.unique hy hy'

variable {I : Type} [Finite I] (X : I → DSeq C)

lemma inj (i : I) : RowCoord (Mat.inj X i) where
  levelId := levelId_inj X i
  unique := by
    intro y x x' a b
    have : (⟨i, x⟩ : (DSeq.sigma X).ι) = ⟨i, x'⟩ :=
      (id (DSeq.sigma X)).unique a b
    simpa using this

lemma proj (i : I) : RowCoord (Mat.proj X i) :=
  ⟨levelId_proj X i, (id (DSeq.sigma X)).unique⟩

lemma inj' (h : Z = DSeq.sigma X) (i : I) : RowCoord (Mat.inj' X h i) := by
  subst Z
  exact inj X i

lemma proj' (h : Z = DSeq.sigma X) (i : I) : RowCoord (Mat.proj' X h i) := by
  subst Z
  exact proj X i

end RowCoord

end BSD.Depth.Mat

end OAI.NumberTheory.BirchSwinnertonDyer
