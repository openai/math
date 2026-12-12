import OAI.CategoryTheory.DG.SubstitutionSystem

/-!
Concatenation of contexts induces tensor maps compatible with composition and the empty context.
-/

/-! ## Strict context concatenation -/

namespace OAI.CategoryTheory.BigradedDG.OperadicCorrespondence

noncomputable section

open _root_.CategoryTheory
open DG

structure Concatenates {C : Type*} (x y z : TermContext C) : Prop where
  len : z.len = x.len + y.len
  fst (i : x.Pos) (j : z.Pos) : j.val = i.val → z.color j = x.color i
  snd (i : y.Pos) (j : z.Pos) : j.val = x.len + i.val → z.color j = y.color i

section
variable {C : Type*}

lemma width_change {a b c d e f : TermContext C} (h : Concatenates a b d)
    (k : Concatenates b c e) (l : Concatenates a e f) : Concatenates d c f := by
  have hd := h.len; have he := k.len; have hf := l.len
  constructor
  · omega
  · rintro ⟨i, hi⟩ j hji
    by_cases H : i < a.len
    · exact (l.fst ⟨i, H⟩ j hji).trans (h.fst ⟨i, H⟩ ⟨i, hi⟩ rfl).symm
    · change j.val = i at hji
      let i' : b.Pos := ⟨i-a.len, by omega⟩
      let i'' : e.Pos := ⟨i-a.len, by omega⟩
      rw [l.snd i'' j (by dsimp [i'']; omega), k.fst i' i'' rfl,
        h.snd i' ⟨i,hi⟩ (by dsimp [i']; omega)]
  · rintro ⟨i, hi⟩ j hji
    change j.val = d.len + i at hji
    let i' : e.Pos := ⟨b.len+i, by omega⟩
    rw [l.snd i' j (by dsimp [i']; omega), k.snd ⟨i, hi⟩ i' rfl]

end

@[ext]
structure Contexts (C : Type*) where
  prepend : TermContext C → TermContext C
  prepends (x) : Concatenates (prepend ctx⟦⟧) x (prepend x)

variable {C : Type*}

abbrev atom (c : C) : Contexts C where
  prepend := TermContext.cons c
  prepends x := by
    constructor
    · change x.len+1 = 1+x.len
      omega
    · intro i j e
      obtain rfl : i = ⟨0, Nat.zero_lt_succ _⟩ := Fin.eq_zero i
      obtain rfl : j = ⟨0, Nat.zero_lt_succ _⟩ := Fin.ext e
      rfl
    · intro i j e
      change j.val = 1 + i.val at e
      obtain rfl : j = i.succ :=
        Fin.ext (e.trans (Nat.add_comm _ _))
      simp [TermContext.cons]

namespace Contexts

abbrev ctx (x : Contexts C) : TermContext C := x.prepend ctx⟦⟧

abbrev nil : Contexts C where
  prepend := id
  prepends x := by
    constructor
    · exact (Nat.zero_add x.len).symm
    · intro i
      exact Fin.elim0 i
    · intro i j e
      obtain rfl : j = i := Fin.ext (e.trans (Nat.zero_add _))
      rfl

instance : Append (Contexts C) := ⟨fun x y => {
  prepend := fun z => x.prepend (y.prepend z)
  prepends := fun z => width_change (x.prepends _) (y.prepends z) (x.prepends _)
}⟩

lemma concatenates (x y : Contexts C) : Concatenates x.ctx y.ctx (x ++ y).ctx := x.prepends y.ctx

abbrev l (x y : Contexts C) (i : x.ctx.Pos) : (x++y).ctx.Pos :=
  ⟨i.val, by rw [(concatenates x y).len]; exact Nat.lt_add_right _ i.isLt⟩

abbrev r (x y : Contexts C) (i : y.ctx.Pos) : (x++y).ctx.Pos :=
  ⟨x.ctx.len+i.val, by rw [(concatenates x y).len]; exact Nat.add_lt_add_left i.isLt _⟩

lemma l_strict (x y : Contexts C) : StrictMono (l x y) := fun _ _ h => h

lemma r_strict (x y : Contexts C) : StrictMono (r x y) :=
  fun _ _ h => Fin.mk_lt_mk.mpr (Nat.add_lt_add_left h _)

lemma range_l (x y : Contexts C) :
    Set.range (l x y) = {j | j.val < x.ctx.len} := by
  ext j
  constructor
  · rintro ⟨i, rfl⟩
    exact i.isLt
  · exact fun h => ⟨⟨_, h⟩, rfl⟩

lemma range_r (x y : Contexts C) :
    Set.range (r x y) = {j | x.ctx.len ≤ j.val} := by
  ext j
  constructor
  · rintro ⟨i, rfl⟩
    exact Nat.le_add_right _ i.val
  · intro (h : x.ctx.len ≤ j.val)
    exact ⟨⟨j.val - x.ctx.len, by have := (concatenates x y).len; omega⟩,
      Fin.ext (Nat.add_sub_of_le h)⟩

variable [SubstitutionSystem C]

abbrev env (x : Contexts C) : ActiveCat (TermContext C) := ⟨x.ctx⟩

abbrev fst (x y : Contexts C) : (x++y).ctx ⟶ x.ctx :=
  TermContext.select _ _ (l x y) (l_strict ..).injective fun i => (concatenates x y).fst i _ rfl

abbrev snd (x y : Contexts C) : (x++y).ctx ⟶ y.ctx :=
  TermContext.select _ _ (r x y) (r_strict ..).injective fun i => (concatenates x y).snd i _ rfl

lemma live_fst (x y : Contexts C) : live (fst x y) = {j | j.val < x.ctx.len} :=
  (TermContext.select_live ..).trans (range_l x y)

lemma live_snd (x y : Contexts C) : live (snd x y) = {j | x.ctx.len ≤ j.val} :=
  (TermContext.select_live ..).trans (range_r x y)

lemma cuts (x y : Contexts C) : Cuts (fst x y) (snd x y) :=
  ⟨TermContext.projects_select _ (l_strict x y) _,
    TermContext.projects_select _ (r_strict x y) _, by
      rw [live_snd, live_fst]
      ext i
      exact (@not_lt ℕ _ i.val _).symm⟩

section sel
variable {x y z : TermContext C} {i : y.Pos → x.Pos}
open DG.SubstitutionSystem

lemma sub_asVar (j : y.Pos) (c : C) (h : y.color j = c)
    (f : x ⟶ y) :
    HEq (sub (y.asVar j c h) f.term f.apart) (f.term j) := by
  subst c
  exact heq_of_eq (var_sub ..)

lemma comp_select_term (f : z ⟶ x) (j : y.Pos) (hi : Function.Injective i)
    (h : ∀ j, x.color (i j) = y.color j) :
    HEq ((f ≫ x.select y i hi h).term j) (f.term (i j)) :=
  sub_asVar ..

lemma select_term (j : y.Pos) (hi : Function.Injective i)
    (h : ∀ j, x.color (i j) = y.color j) :
    HEq ((x.select y i hi h).term j) (var x (i j)) := by
  suffices ∀ a b (h : x.color a = b),
      HEq (x.asVar a b h) (var x a) from this _ _ _
  rintro _ _ rfl
  rfl

private lemma var_heq {a b : x.Pos} (e : a = b) : HEq (var x a) (var x b) := by subst e; rfl

end sel

lemma fst_fst (x y z : Contexts C) : fst (x++y) z ≫ fst x y = fst x (y++z) := by
  apply TermContext.hom_ext; intro i
  refine eq_of_heq ((comp_select_term (fst (x++y) z) i _ _).trans ?_)
  refine (select_term ..).trans ((var_heq ?_).trans (select_term ..).symm)
  rfl

lemma fst_snd (x y z : Contexts C) :
    fst (x++y) z ≫ snd x y = snd x (y++z) ≫ fst y z := by
  apply TermContext.hom_ext; intro i
  refine eq_of_heq ((comp_select_term _ i _ _).trans (HEq.trans ?_ (comp_select_term ..).symm))
  refine (select_term ..).trans ((var_heq ?_).trans (select_term ..).symm)
  rfl

lemma snd_snd (x y z : Contexts C) :
    snd x (y++z) ≫ snd y z = snd (x++y) z := by
  apply TermContext.hom_ext; intro i
  refine eq_of_heq ((comp_select_term _ i _ _).trans ?_)
  refine (select_term ..).trans ((var_heq ?_).trans (select_term ..).symm)
  apply Fin.ext
  change x.ctx.len+(y.ctx.len+_) = (x++y).ctx.len+_
  rw [(concatenates ..).len, Nat.add_assoc]

lemma fst_nil (x : Contexts C) : fst x nil = 𝟙 x.ctx := by
  apply TermContext.hom_ext; intro i; exact eq_of_heq (select_term ..)

lemma snd_nil (x : Contexts C) : snd nil x = 𝟙 x.ctx := by
  apply TermContext.hom_ext; intro i; exact eq_of_heq ((select_term ..).trans (var_heq <| Fin.ext (Nat.zero_add _)))

open DG.SubstitutionSystem
variable {x y : Contexts C}

omit [SubstitutionSystem C] in
lemma mem_left_or_right (i : (x++y).ctx.Pos) :
    i ∈ Set.range (l x y) ∨ i ∈ Set.range (r x y) := by
  rw [range_l, range_r]
  exact lt_or_ge i.val _

lemma unique {z : TermContext C} {f g : z ⟶ (x++y).ctx}
    (h : f ≫ fst x y = g ≫ fst x y) (k : f ≫ snd x y = g ≫ snd x y) :
    f = g := by
  apply TermContext.hom_ext; intro j
  rcases mem_left_or_right j with ⟨i, rfl⟩|⟨i,rfl⟩
  · exact eq_of_heq ((comp_select_term ..).symm.trans <| (heq_of_eq (congrArg (fun f => f.term i) h)).trans (comp_select_term ..))
  · exact eq_of_heq ((comp_select_term ..).symm.trans <| (heq_of_eq (congrArg (fun f => f.term i) k)).trans (comp_select_term ..))

private lemma heq_used {z : TermContext C} {a b : C} (e : a = b)
    {s : Term z a} {t : Term z b} (e' : HEq s t) :
    used s = used t := by subst e; cases e'; rfl

lemma exists_merge {z : TermContext C} (f : z ⟶ x.ctx) (g : z ⟶ y.ctx)
    (h : live g = (live f)ᶜ) :
    ∃ k : z ⟶ (x++y).ctx, Active k ∧ k ≫ fst x y = f ∧ k ≫ snd x y = g := by
  have each (i : (x++y).ctx.Pos) :
      ∃ t : Term z ((x++y).ctx.color i),
        (∀ j, i = l x y j → HEq t (f.term j)) ∧
        (∀ j, i = r x y j → HEq t (g.term j)) := by
    have lift {a b : C} (t : Term z a) (h : b = a) :
        ∃ t' : Term z b, HEq t' t := by subst h; exact ⟨t,.refl _⟩
    have ne (i j) : l x y i ≠ r x y j := by
      intro h
      exact (Nat.lt_add_right j.val i.isLt).ne (congrArg Fin.val h)
    rcases mem_left_or_right i with ⟨j,rfl⟩|⟨j,rfl⟩
    · obtain ⟨t, ht⟩ := lift (f.term j) ((concatenates x y).fst j (l x y j) rfl)
      refine ⟨t, ?_, fun _ e => False.elim (ne _ _ e)⟩
      rintro i e
      rwa [← (l_strict ..).injective e]
    · obtain ⟨t, ht⟩ := lift (g.term j) ((concatenates x y).snd j (r x y j) rfl)
      refine ⟨t, fun _ e => False.elim (ne _ _ e.symm), ?_⟩
      rintro i e
      rwa [← (r_strict ..).injective e]
  choose t ht using each
  have L (j) := heq_used ((concatenates x y).fst j (l x y j) rfl) ((ht _).1 j rfl)
  have R (j) := heq_used ((concatenates x y).snd j (r x y j) rfl) ((ht _).2 j rfl)
  have mixed (s i j) (p : s ∈ used (t (l x y i))) (q : s ∈ used (t (r x y j))) : False := by
    rw [L] at p; rw [R] at q
    have ep : s ∈ live f := ⟨_, (TermContext.slotMap_some_iff ..).mpr p⟩
    have eq : s ∈ live g := ⟨_, (TermContext.slotMap_some_iff ..).mpr q⟩
    rw [h] at eq
    exact eq ep
  let k : z ⟶ (x++y).ctx := ⟨t, by
    intro i j s
    rcases mem_left_or_right i with ⟨i,rfl⟩|⟨i,rfl⟩ <;> rcases mem_left_or_right j with ⟨j,rfl⟩|⟨j,rfl⟩
    · dsimp only
      rw [L, L]
      exact fun p q => congrArg _ (f.apart p q)
    · exact fun p q => False.elim (mixed _ _ _ p q)
    · exact fun p q => False.elim (mixed _ _ _ q p)
    · dsimp only
      rw [R, R]
      exact fun p q => congrArg _ (g.apart p q)⟩
  refine ⟨k, (TermContext.active_iff _).mpr ?_, ?_, ?_⟩
  · intro s
    by_cases e : s ∈ live f
    · obtain ⟨i, hi⟩ := e
      exact ⟨l x y i, (L i).symm ▸ (TermContext.slotMap_some_iff ..).mp hi⟩
    · obtain ⟨j,hj⟩ : s ∈ live g := by rw [h]; exact e
      exact ⟨r x y j, (R j).symm ▸ (TermContext.slotMap_some_iff ..).mp hj⟩
  · exact TermContext.hom_ext fun i => eq_of_heq ((comp_select_term ..).trans ((ht _).1 _ rfl))
  · exact TermContext.hom_ext fun j => eq_of_heq ((comp_select_term ..).trans ((ht _).2 _ rfl))

structure TensorSquare {x y x' y' : Contexts C} (f : x.env ⟶ x'.env) (g : y.env ⟶ y'.env)
    (h : (x++y).env ⟶ (x'++y').env) : Prop where
  l : h.underlying ≫ fst x' y' = fst x y ≫ f.underlying
  r : h.underlying ≫ snd x' y' = snd x y ≫ g.underlying

lemma TensorSquare.unique {x y x' y' : Contexts C} {f : x.env ⟶ x'.env} {g : y.env ⟶ y'.env}
    {h h' : (x++y).env ⟶ (x'++y').env} (z : TensorSquare f g h) (z' : TensorSquare f g h') :
    h = h' :=
  ActiveCat.Hom.ext (Contexts.unique (z.l.trans z'.l.symm) (z.r.trans z'.r.symm))

variable {x y x' y' : Contexts C} (f : x.env ⟶ x'.env) (g : y.env ⟶ y'.env)

lemma exists_tensorSquare : ∃ h, TensorSquare f g h := by
  have live_comp {a b c : TermContext C} (f : a ⟶ b) (g : b ⟶ c) (hg : Active g) :
      live (f ≫ g) = live f := by
    ext i
    constructor
    · rintro ⟨j, hj⟩
      obtain ⟨k, hk, _⟩ := Option.bind_eq_some_iff.mp ((slotMap_comp ..).symm.trans hj)
      exact ⟨k, hk⟩
    · rintro ⟨j, hj⟩
      obtain ⟨k, hk⟩ := hg j
      exact ⟨k, (slotMap_comp ..).trans (Option.bind_eq_some_iff.mpr ⟨j, hj, hk⟩)⟩
  obtain ⟨h, act, l, r⟩ := exists_merge (fst x y ≫ f.underlying) (snd x y ≫ g.underlying)
    (by rw [live_comp _ _ g.active, live_comp _ _ f.active]; exact (cuts x y).compl)
  exact ⟨⟨h, act⟩, l, r⟩

def tensorMap : (x++y).env ⟶ (x'++y').env := Classical.choose (exists_tensorSquare f g)

lemma tensorSquare : TensorSquare f g (tensorMap f g) :=
  Classical.choose_spec (exists_tensorSquare f g)

lemma tensorMap_fst : (tensorMap f g).underlying ≫ fst x' y' = fst x y ≫ f.underlying :=
  (tensorSquare f g).l

lemma tensorMap_snd : (tensorMap f g).underlying ≫ snd x' y' = snd x y ≫ g.underlying :=
  (tensorSquare f g).r

lemma tensorMap_comp {x'' y'' : Contexts C} (f' : x'.env ⟶ x''.env) (g' : y'.env ⟶ y''.env) :
    tensorMap (f ≫ f') (g ≫ g') = tensorMap f g ≫ tensorMap f' g' := by
  apply ActiveCat.Hom.ext
  apply unique
  · rw [tensorMap_fst, ActiveCat.underlying_comp, ActiveCat.underlying_comp, Category.assoc,
        tensorMap_fst, ← Category.assoc (tensorMap ..).underlying, tensorMap_fst]
    exact (Category.assoc ..).symm
  · rw [tensorMap_snd, ActiveCat.underlying_comp, ActiveCat.underlying_comp, Category.assoc,
        tensorMap_snd, ← Category.assoc (tensorMap ..).underlying, tensorMap_snd]
    exact (Category.assoc ..).symm

lemma tensorMap_nil : tensorMap f (𝟙 nil.env) = f := by
  apply ActiveCat.Hom.ext
  have e := tensorMap_fst f (𝟙 nil.env)
  erw [fst_nil, fst_nil, Category.comp_id, Category.id_comp] at e
  exact e

lemma nil_tensorMap : tensorMap (𝟙 nil.env) f = f := by
  apply ActiveCat.Hom.ext
  have e := tensorMap_snd (𝟙 nil.env) f
  erw [snd_nil, snd_nil, Category.comp_id, Category.id_comp] at e
  exact e

lemma tensorMap_assoc {z z' : Contexts C} (h : z.env ⟶ z'.env) :
    tensorMap (tensorMap f g) h = tensorMap f (tensorMap g h) := by
  apply ActiveCat.Hom.ext
  refine unique (x := x'++y') (y := z') ?_ ?_
  · apply unique
    · erw [tensorMap_fst, Category.assoc, tensorMap_fst, ← Category.assoc, fst_fst]
      erw [Category.assoc (tensorMap ..).underlying, fst_fst, tensorMap_fst]
    · erw [tensorMap_fst, Category.assoc, tensorMap_snd, ← Category.assoc, fst_snd]
      erw [Category.assoc (tensorMap ..).underlying, fst_snd, ← Category.assoc
          (tensorMap ..).underlying, tensorMap_snd,
        Category.assoc _ (tensorMap ..).underlying, tensorMap_fst, ← Category.assoc]
  · erw [tensorMap_snd, ← snd_snd, ← snd_snd, ← Category.assoc (tensorMap ..).underlying,
        tensorMap_snd,
      Category.assoc _ (tensorMap ..).underlying, tensorMap_snd, ← Category.assoc]

end Contexts

end

end OAI.CategoryTheory.BigradedDG.OperadicCorrespondence
