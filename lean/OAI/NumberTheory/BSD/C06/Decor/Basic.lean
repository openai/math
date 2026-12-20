module

import Mathlib.SetTheory.Cardinal.Finite
public import OAI.NumberTheory.BSD.C06.Decor.Core
public import OAI.NumberTheory.BSD.Cat.Mat.Defs

/-!
# Additive decoration calculus

`Decor.Mark` transport, biproducts. Identity and composite pushes.
-/

public section
noncomputable section

open OAI.NumberTheory.ShaFiniteness Stage Obj

namespace OAI.NumberTheory.BSD.AC.Decor

variable {A : AC} {D : A.Decor} {X Y Z W : A.G.Obj}

namespace Mark

variable [D.Lawful]

namespace Allows

/-- Compatible with source and target partial orders. -/
theorem mono {x x' : D.Mark X} {y y' : D.Mark Y} {f}
    (h : x.Allows y f) (hx : x' ≤ x) (hy : y ≤ y') : x'.Allows y' f :=
  (Allows.comp hy h).comp hx

theorem sum {ι : Type*} {s : Finset ι} {x : D.Mark X} {y : D.Mark Y}
    {f : ι → X ⟶ₒ Y} (h : ∀ i ∈ s, x.Allows y (f i)) :
    x.Allows y (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa only [Finset.sum_empty] using zero x y
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi]
    exact (h i (Finset.mem_insert_self ..)).add (ih fun j hj => h j (Finset.mem_insert_of_mem hj))

end Allows

theorem exists_transport (x : D.Mark X) (e : X ≅ₒ Y) :
    ∃ y : D.Mark Y, x.Allows y e.hom ∧ y.Allows x e.symm.hom := by
  obtain ⟨y,h,k⟩ := Lawful.transport x.raw e
  exact ⟨D.mark y, by simpa using h.allows, by simpa using k.allows⟩

/-- Transport along an isomorphism. -/
def transport (x : D.Mark X) (e : X ≅ₒ Y) : D.Mark Y :=
  (x.exists_transport e).choose

theorem allows_transport (x : D.Mark X) (e : X ≅ₒ Y) :
    x.Allows (x.transport e) e.hom :=
  (x.exists_transport e).choose_spec.1

theorem transport_allows (x : D.Mark X) (e : X ≅ₒ Y) :
    (x.transport e).Allows x e.symm.hom :=
  (x.exists_transport e).choose_spec.2

theorem allows_transport_iff (w : D.Mark W) (x : D.Mark X) (e : X ≅ₒ Y) (f : W ⟶ₒ Y) :
    w.Allows (x.transport e) f ↔ w.Allows x (e.symm.hom.comp f) := by
  refine ⟨(x.transport_allows e).comp, fun h => ?_⟩
  have hf : e.hom.comp (e.symm.hom.comp f) = f := by
    ext; simp [Iso.hom_apply]
  exact hf ▸ (x.allows_transport e).comp h

theorem transport_allows_iff (x : D.Mark X) (e : X ≅ₒ Y) (z : D.Mark Z) (f : Y ⟶ₒ Z) :
    (x.transport e).Allows z f ↔ x.Allows z (f.comp e.hom) := by
  refine ⟨fun h => h.comp (x.allows_transport e), fun h => ?_⟩
  have hf : (f.comp e.hom).comp e.symm.hom = f := by
    ext; simp [Iso.hom_apply]
  exact hf ▸ h.comp (x.transport_allows e)

theorem transport_le_iff (x : D.Mark X) (e : X ≅ₒ Y) (y : D.Mark Y) :
    x.transport e ≤ y ↔ x.Allows y e.hom :=
  transport_allows_iff _ _ _ _

theorem le_transport_iff (x : D.Mark X) (e : X ≅ₒ Y) (y : D.Mark Y) :
    y ≤ x.transport e ↔ y.Allows x e.symm.hom :=
  allows_transport_iff _ _ _ _

theorem transport_eq_iff (x : D.Mark X) (e : X ≅ₒ Y) (y : D.Mark Y) :
    x.transport e = y ↔ x.Allows y e.hom ∧ y.Allows x e.symm.hom := by
  rw [le_antisymm_iff, transport_le_iff, le_transport_iff]

theorem transport_trans (x : D.Mark X) (e : X ≅ₒ Y) (f : Y ≅ₒ Z) :
    x.transport (e.trans f) = (x.transport e).transport f := by
  rw [transport_eq_iff]
  refine ⟨((x.transport e).allows_transport f).comp (x.allows_transport e), ?_⟩
  have h : (e.trans f).symm.hom = e.symm.hom.comp f.symm.hom := by
    ext x
    apply (e.trans f).injective
    rw [Iso.hom_apply, Iso.apply_symm_apply]
    simp [Iso.hom_apply]
  rw [h]
  exact (x.transport_allows e).comp ((x.transport e).transport_allows f)

@[simp] theorem transport_symm (x : D.Mark X) (e : X ≅ₒ Y) :
    (x.transport e).transport e.symm = x := by
  rw [transport_eq_iff]
  have h : e.symm.symm = e := by
    ext z
    apply e.symm.injective
    rw [Iso.apply_symm_apply, Iso.symm_apply_apply]
  rw [h]
  exact ⟨x.transport_allows e, x.allows_transport e⟩

@[simp] theorem transport_refl (x : D.Mark X) :
    x.transport (.refl X) = x := by
  rw [transport_eq_iff]
  have h : (Iso.refl X).symm.hom = X.id :=
    Hom.ext fun _ => (Iso.refl X).apply_symm_apply _
  rw [h]
  exact ⟨Allows.id _, Allows.id _⟩

/-- Any zero object admits a unique mark. -/
def zero (D : A.Decor) [D.Lawful] (X : A.G.Obj) [Subsingleton X] : D.Mark X :=
  D.mark (Lawful.zero X inferInstance).some

theorem allows_to_zero (x : D.Mark X) [Subsingleton Y] (y : D.Mark Y) (f : X ⟶ₒ Y) :
    x.Allows y f := by
  have hf : f = 0 := Hom.ext fun _ => Subsingleton.elim ..
  rw [hf]; exact Allows.zero _ _

theorem allows_of_zero [Subsingleton X] (x : D.Mark X) (y : D.Mark Y) (f : X ⟶ₒ Y) :
    x.Allows y f := by
  have hf : f = 0 := by
    ext a; rw [Subsingleton.elim a 0, map_zero, map_zero]
  rw [hf]; exact Allows.zero _ _

instance [Subsingleton X] : Subsingleton (D.Mark X) where
  allEq _ _ := eq_of_allows (allows_to_zero ..) (allows_to_zero ..)

theorem exists_prod (x : D.Mark X) (y : D.Mark Y) :
    ∃ z : D.Mark (X ×ₒ Y),
      z.Allows x (X.fst Y) ∧ z.Allows y (X.snd Y) ∧
      x.Allows z (X.inl Y) ∧ y.Allows z (X.inr Y) := by
  obtain ⟨z,h,k,h',k'⟩ := Lawful.prod x.raw y.raw
  exact ⟨D.mark z,
    by simpa using h.allows, by simpa using k.allows,
    by simpa using h'.allows, by simpa using k'.allows⟩

/-- Binary biproduct. -/
def prod (x : D.Mark X) (y : D.Mark Y) : D.Mark (X ×ₒ Y) :=
  (x.exists_prod y).choose

section
variable (x : D.Mark X) (y : D.Mark Y)

theorem allows_fst : (x.prod y).Allows x (X.fst Y) :=
  (x.exists_prod y).choose_spec.1

theorem allows_snd : (x.prod y).Allows y (X.snd Y) :=
  (x.exists_prod y).choose_spec.2.1

theorem allows_inl : x.Allows (x.prod y) (X.inl Y) :=
  (x.exists_prod y).choose_spec.2.2.1

theorem allows_inr : y.Allows (x.prod y) (X.inr Y) :=
  (x.exists_prod y).choose_spec.2.2.2

theorem allows_prod_iff (z : D.Mark Z) (f : Z ⟶ₒ (X ×ₒ Y)) :
    z.Allows (x.prod y) f ↔
      z.Allows x ((X.fst Y).comp f) ∧ z.Allows y ((X.snd Y).comp f) := by
  refine ⟨fun h => ⟨(x.allows_fst y).comp h, (x.allows_snd y).comp h⟩,
    fun ⟨h, h'⟩ => ?_⟩
  have e : (X.inl Y).comp ((X.fst Y).comp f) + (X.inr Y).comp ((X.snd Y).comp f) = f := by
    ext i
    exact Prod.ext (add_zero (f i).1) (zero_add (f i).2)
  exact e ▸ ((x.allows_inl y).comp h).add ((x.allows_inr y).comp h')

theorem prod_allows_iff (z : D.Mark Z) (f : (X ×ₒ Y) ⟶ₒ Z) :
    (x.prod y).Allows z f ↔
      x.Allows z (f.comp (X.inl Y)) ∧ y.Allows z (f.comp (X.inr Y)) := by
  refine ⟨fun h => ⟨h.comp (x.allows_inl y), h.comp (x.allows_inr y)⟩,
    fun ⟨h,h'⟩ => ?_⟩
  have e : (f.comp (X.inl Y)).comp (X.fst Y) + (f.comp (X.inr Y)).comp (X.snd Y) = f := by
    ext i
    simp only [Hom.add_apply, Hom.comp_apply, ← map_add]
    congr 1
    exact Prod.ext (add_zero i.1) (zero_add i.2)
  exact e ▸ (h.comp (x.allows_fst y)).add (h'.comp (x.allows_snd y))

theorem prod_eq_iff (z : D.Mark (X ×ₒ Y)) :
    x.prod y = z ↔
      (x.Allows z (X.inl Y) ∧ y.Allows z (X.inr Y)) ∧
      (z.Allows x (X.fst Y) ∧ z.Allows y (X.snd Y)) := by
  rw [le_antisymm_iff, le_def, le_def, prod_allows_iff, allows_prod_iff]
  rfl

end

namespace Allows
variable {x : D.Mark X} {y : D.Mark Y} {z : D.Mark Z}

theorem prod {f : Z ⟶ₒ X} {g : Z ⟶ₒ Y} (hf : z.Allows x f) (hg : z.Allows y g) :
    z.Allows (x.prod y) (f.prod g) :=
  (allows_prod_iff ..).mpr ⟨hf, hg⟩

theorem desc {f : X ⟶ₒ Z} {g : Y ⟶ₒ Z} (hf : x.Allows z f) (hg : y.Allows z g) :
    (x.prod y).Allows z (f.desc g) :=
  (hf.comp (x.allows_fst y)).add (hg.comp (x.allows_snd y))

theorem prodMap {f : X ⟶ₒ Z} {g : Y ⟶ₒ W} {w : D.Mark W}
    (hf : x.Allows z f) (hg : y.Allows w g) :
    (x.prod y).Allows (z.prod w) (f.prodMap g) :=
  (hf.comp (x.allows_fst y)).prod (hg.comp (x.allows_snd y))

end Allows

section
variable {ι : Type} [Finite ι] {B : ι → A.G.Obj}

theorem exists_pi (m : ∀ i, D.Mark (B i)) :
    ∃ z : D.Mark (A.G.pi B),
      ∀ (X : A.G.Obj) (x : D.Mark X) (f : X ⟶ₒ A.G.pi B),
        x.Allows z f ↔ ∀ i, x.Allows (m i) ((eval B i).comp f) := by
  classical
  induction hn : Nat.card ι using Nat.strong_induction_on generalizing ι with
  | h n ih =>
    cases isEmpty_or_nonempty ι with
    | inl h =>
      have : Subsingleton (A.G.pi B) :=
        ⟨fun _ _ => funext fun i => isEmptyElim i⟩
      exact ⟨zero D _, fun X x f => ⟨fun _ i => isEmptyElim i, fun _ => allows_to_zero ..⟩⟩
    | inr h =>
      obtain ⟨i⟩ := h
      let J := {j : ι // j ≠ i}
      have lt : Nat.card J < n := by
        let := Fintype.ofFinite ι
        rw [← hn, Nat.card_eq_fintype_card, Nat.card_eq_fintype_card]
        exact Fintype.card_subtype_lt (x := i) (not_not_intro rfl)
      obtain ⟨z,hz⟩ := ih _ lt (ι := J) (B := fun j => B j.1) (fun j => m j.1) rfl
      let e : A.G.pi B ≅ₒ (B i ×ₒ A.G.pi (fun j : J => B j.1)) :=
        ⟨(eval B i).prod (Hom.pi fun j => eval B j.1),
          (Equiv.piSplitAt i (fun j => B j)).bijective⟩
      refine ⟨((m i).prod z).transport e.symm, fun X x f => ?_⟩
      have he : e.symm.symm = e := by
        ext a
        apply e.symm.injective
        rw [Iso.apply_symm_apply, Iso.symm_apply_apply]
      rw [allows_transport_iff, he, allows_prod_iff, hz]
      refine ⟨fun ⟨a,b⟩ j => ?_, fun h => ⟨h i, fun j => h j.1⟩⟩
      by_cases h : j = i
      · subst j; exact a
      · exact b ⟨j,h⟩

/-- Finite biproduct. -/
def pi (m : ∀ i, D.Mark (B i)) : D.Mark (A.G.pi B) :=
  (exists_pi m).choose

theorem allows_pi_iff (x : D.Mark X) (m : ∀ i, D.Mark (B i)) (f : X ⟶ₒ A.G.pi B) :
    x.Allows (pi m) f ↔ ∀ i, x.Allows (m i) ((eval B i).comp f) :=
  (exists_pi m).choose_spec _ _ _

theorem allows_eval (m : ∀ i, D.Mark (B i)) (i) :
    (pi m).Allows (m i) (eval B i) :=
  (allows_pi_iff ..).mp (Allows.id (pi m)) i

theorem allows_single [DecidableEq ι] (m : ∀ i, D.Mark (B i)) (i) :
    (m i).Allows (pi m) (single B i) := by
  rw [allows_pi_iff]
  intro j
  by_cases h : j = i
  · subst j
    rw [show (eval B i).comp (single B i) = (B i).id by ext; simp]
    exact Allows.id _
  · rw [show (eval B j).comp (single B i) = 0 by ext; simp [h]]
    exact Allows.zero ..

theorem Allows.pi {x : D.Mark X} {m : ∀ i, D.Mark (B i)} {f : ∀ i, X ⟶ₒ B i}
    (h : ∀ i, x.Allows (m i) (f i)) :
    x.Allows (pi m) (Hom.pi f) :=
  (allows_pi_iff ..).mpr h

theorem pi_allows_iff [DecidableEq ι] (m : ∀ i, D.Mark (B i)) (x : D.Mark X)
    (f : A.G.pi B ⟶ₒ X) :
    (pi m).Allows x f ↔ ∀ i, (m i).Allows x (f.comp (single B i)) := by
  refine ⟨fun h i => h.comp (allows_single ..), fun h => ?_⟩
  cases nonempty_fintype ι
  have e : ∑ i, (f.comp (single B i)).comp (eval B i) = f := by
    ext a
    rw [Hom.sum_apply]
    exact (map_sum f _ _).symm.trans (congrArg f (sum_single a))
  rw [← e]
  exact Allows.sum (fun i _ => (h i).comp (allows_eval ..))

theorem Allows.descPi {x : D.Mark X} {m : ∀ i, D.Mark (B i)} {f : ∀ i, B i ⟶ₒ X}
    (h : ∀ i, (m i).Allows x (f i)) :
    (Mark.pi m).Allows x (Hom.descPi f) := by
  cases nonempty_fintype ι
  rw [Hom.descPi_eq]
  exact sum (fun i _ => (h i).comp (allows_eval ..))

theorem pi_eq_iff [DecidableEq ι] (m : ∀ i, D.Mark (B i)) (z : D.Mark (A.G.pi B)) :
    pi m = z ↔
      (∀ i, (m i).Allows z (single B i)) ∧
      (∀ i, z.Allows (m i) (eval B i)) := by
  rw [le_antisymm_iff, le_def, le_def, pi_allows_iff, allows_pi_iff]
  rfl

end

end Mark

namespace Push

variable {E F : A.Decor}

@[expose] def id (D : A.Decor) : D.Push D :=
  ⟨fun x => x⟩

instance (D : A.Decor) : (id D).Lawful where
  map_allows h := h
  map_strict _ h := h

@[simp] theorem id_map (x : D.Mark X) : (id D).map x = x := rfl

@[expose] def comp (p : E.Push F) (q : D.Push E) : D.Push F :=
  ⟨fun x => p.map (q.map x)⟩

@[simp] theorem comp_map (p : E.Push F) (q : D.Push E) (x : D.Mark X) :
    (p.comp q).map x = p.map (q.map x) := rfl

instance (p : E.Push F) (q : D.Push E) [p.Lawful] [q.Lawful] :
    (p.comp q).Lawful where
  map_allows h := p.allows (q.allows h)
  map_strict h k := p.strict (q.allows h) (q.strict h k)

variable (p : D.Push E) [p.Lawful]

theorem embeds {x : D.Mark X} {y : D.Mark Y} {f}
    (h : x.Allows y f) (k : x.form.Embeds y.form f) :
    (p.map x).form.Embeds (p.map y).form f :=
  ⟨p.strict h k.strict, k.injective⟩

theorem projects {x : D.Mark X} {y : D.Mark Y} {f}
    (h : x.Allows y f) (k : x.form.Projects y.form f) :
    (p.map x).form.Projects (p.map y).form f :=
  ⟨p.strict h k.strict, k.surjective⟩

variable [D.Lawful] [E.Lawful]

theorem mono : Monotone (p.map (X := X)) :=
  fun _ _ h => p.allows h

theorem map_transport (x : D.Mark X) (e : X ≅ₒ Y) :
    p.map (x.transport e) = (p.map x).transport e := by
  symm
  rw [Mark.transport_eq_iff]
  exact ⟨p.allows (x.allows_transport e), p.allows (x.transport_allows e)⟩

theorem map_prod (x : D.Mark X) (y : D.Mark Y) :
    p.map (x.prod y) = (p.map x).prod (p.map y) := by
  symm
  rw [Mark.prod_eq_iff]
  exact ⟨⟨p.allows (x.allows_inl y), p.allows (x.allows_inr y)⟩,
    p.allows (x.allows_fst y), p.allows (x.allows_snd y)⟩

theorem map_pi {ι : Type} [Finite ι] {B : ι → A.G.Obj} (m : ∀ i, D.Mark (B i)) :
    p.map (Mark.pi m) = Mark.pi (fun i => p.map (m i)) := by
  classical
  symm
  rw [Mark.pi_eq_iff]
  exact ⟨fun i => p.allows (Mark.allows_single ..), fun i => p.allows (Mark.allows_eval ..)⟩

end Push

end OAI.NumberTheory.BSD.AC.Decor
