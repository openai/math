module

public import OAI.NumberTheory.Langlands.Charts.Volume.Ops
public import OAI.NumberTheory.Langlands.Row.Proj

@[expose] public section
noncomputable section

/-!
## Lattice operations on expressions

Join and meet are obtained together by grading an image of the block sum.
We also record induction on expressions by grading.
-/

namespace OAI.NumberTheory.Langlands.Charts.Volume
open scoped Ac

universe u
variable {C : Ac.{u}} [Tensor C] [Rows C] {H : Charts C} {V : H.Volume}
  {A B D E : Row C}

instance : Max (V.Term A) := ⟨fun x y => proj (.fold A) (block .rfl x y)⟩

theorem sup_eq (x y : V.Term A) : x ⊔ y = proj (.fold A) (block .rfl x y) := rfl

theorem has_sup (x y : V.Term A) (M : V.Model) (a) :
    (x ⊔ y).has M a ↔ ∃ b c, x.has M b ∧ y.has M c ∧ b + c = a := by
  simp only [sup_eq, rc_chase, pp_chase, and_assoc]

def foldIso (A : Row C) : (Row.Same.refl A).sum.Iso (Row.Same.refl A).sum :=
  (Row.Iso.shear .rfl (aid _)).trans (.sumComm _)

instance : Min (V.Term A) :=
  ⟨fun x y => res .rfl (act (foldIso A) (block .rfl x y))⟩

theorem inf_eq (x y : V.Term A) :
    x ⊓ y = res .rfl (act (foldIso A) (block .rfl x y)) := rfl

theorem sup_grade (x y : V.Term A) :
    x ⊔ y = proj (.fst .rfl) (act (foldIso A) (block .rfl x y)) := by
  rw [sup_eq, act, ← proj_seq]
  congr 1
  apply Row.Proj.ext
  apply Mor.model_ext
  simp only [foldIso, rc_chase, pp_chase, add_comm]

theorem has_inf (x y : V.Term A) (M : V.Model) (a) :
    (x ⊓ y).has M a ↔ x.has M a ∧ y.has M a := by
  simp only [inf_eq, foldIso, rc_chase, pp_chase]

instance : Lattice (V.Term A) where
  sup := (· ⊔ ·)
  inf := (· ⊓ ·)
  le_sup_left x y := fun M a h => (has_sup ..).mpr ⟨a, 0, h, y.zero_has M, add_zero _⟩
  le_sup_right x y := fun M a h => (has_sup ..).mpr ⟨0, a, x.zero_has M, h, zero_add _⟩
  sup_le x y z h k := by
    intro M a m
    obtain ⟨_, _, b, c, rfl⟩ := (has_sup ..).mp m
    exact z.add_has (h b) (k c)
  inf_le_left x y := fun _ _ m => ((has_inf ..).mp m).1
  inf_le_right x y := fun _ _ m => ((has_inf ..).mp m).2
  le_inf x y z h k := fun _ _ m => (has_inf ..).mpr ⟨h m, k m⟩

attribute [rc_chase] has_sup has_inf

theorem block_sup (h : A.Same B) (x x' : V.Term A) (y y' : V.Term B) :
    block h (x ⊔ x') (y ⊔ y') = block h x y ⊔ block h x' y' := by
  simp only [rc_chase, pp_chase]
  intro M a b
  constructor
  · rintro ⟨⟨_, _, u, u', rfl⟩, _, _, v, v', rfl⟩
    exact ⟨_, _, _, _, ⟨u, v⟩, ⟨u', v'⟩, rfl, rfl⟩
  · rintro ⟨_, _, _, _, ⟨u, v⟩, ⟨u', v'⟩, rfl, rfl⟩
    exact ⟨⟨_, _, u, u', rfl⟩, _, _, v, v', rfl⟩

theorem block_interval (h : A.Same B) {x x' : V.Term A} {y : V.Term B} {z}
    (l : block h x y ≤ z) (u : z ≤ block h x' y) :
    ∃ t, z = block h t y := by
  refine ⟨proj (.fst h) z, ?_⟩
  simp only [rc_chase, pp_chase] at l u ⊢
  intro M a b
  constructor
  · exact fun m => ⟨⟨_, _, m, rfl⟩, (u M a b m).2⟩
  · rintro ⟨⟨a, b', m, rfl⟩, n⟩
    have n' := (u _ _ _ m).2
    simpa only [M.pair_add_pair, zero_add, sub_add_cancel] using z.add_has
      (l M 0 (b - b') ⟨x.zero_has M, y.sub_has n n'⟩) m

theorem inf_shear (x y : V.Term A) :
    act (.shear .rfl (aid _)) (block .rfl x y) ⊓ block .rfl x y = block .rfl (x ⊓ y) y := by
  simp only [rc_chase, pp_chase]
  intro M a b
  constructor
  · rintro ⟨⟨m, n⟩, _, n'⟩
    exact ⟨⟨m, by simpa using y.sub_has n' n⟩, n'⟩
  · rintro ⟨⟨m, n⟩, n'⟩
    exact ⟨⟨m, y.add_has n' (y.neg_has n)⟩, m, n'⟩

theorem act_shear_eq (h : A.Same B) {x : V.Term A} {y : V.Term B} {f}
    (w : Maps x f y) :
    act (.shear h f) (block h x y) = block h x y := by
  simp only [rc_chase, pp_chase]
  intro M a b
  constructor
  · rintro ⟨m, n⟩
    exact ⟨m, by simpa using y.add_has n (w m)⟩
  · exact fun ⟨m, n⟩ => ⟨m, y.add_has n (y.neg_has (w m))⟩

def actOrderIso (e : A.Iso B) : V.Term A ≃o V.Term B where
  toFun := act e
  invFun := act e.symm
  left_inv := act_symm_act e
  right_inv := act_act_symm e
  map_rel_iff' := ⟨fun h => by simpa using act_mono e.symm h, fun h => act_mono e h⟩

theorem act_sup (e : A.Iso B) (x y : V.Term A) :
    act e (x ⊔ y) = act e x ⊔ act e y := map_sup (actOrderIso e) x y

theorem act_inf (e : A.Iso B) (x y : V.Term A) :
    act e (x ⊓ y) = act e x ⊓ act e y := map_inf (actOrderIso e) x y

/-- Padding makes every projection a first projection. -/
theorem projected_chart (x : H A) (p : A.Proj B) :
    ∃ y : H p.same.symm.sum, proj p (V.chart x) = proj (.fst _) (V.chart y) := by
  obtain ⟨e, he⟩ := p.exists_pad
  let e' := e.trans (.sumComm p.same)
  refine ⟨H.act e' (H.sum p.same x (H.origin B)), ?_⟩
  have he' : e'.proj.seq (.fst _) = (Row.Proj.fst p.same).seq p := by
    apply Row.Proj.ext
    simp [e', rc_chase, he]
  rw [chart_act, chart_sum, act, ← proj_seq, he', proj_seq, proj_fst_block]

/-- Every PP expression comes from a chart by two gradings. -/
theorem Term.exists_chart (x : V.Term A) :
    ∃ (D E : Row C) (h : D.Same A) (k : h.sum.Same E) (y : H k.sum),
      x = res h (proj (.fst k) (V.chart y)) := by
  obtain ⟨p, rfl⟩ := x.exists_rep
  obtain ⟨y, e⟩ := projected_chart (V := V) p.x p.π
  exact ⟨_, _, p.same, _, y, by rw [p.factor, e]⟩

@[elab_as_elim] theorem grade_induction {P : ∀ {A : Row C}, V.Term A → Prop}
    (base : ∀ {A : Row C} (x : H A), P (V.chart x))
    (grade : ∀ {A B : Row C} (h : A.Same B) (x : V.Term h.sum), P x →
      P (proj (.fst h) x) ∧ P (res h x))
    (x : V.Term A) : P x := by
  obtain ⟨_, _, h, k, y, rfl⟩ := x.exists_chart
  exact (grade h _ (grade k _ (base y)).1).2

end OAI.NumberTheory.Langlands.Charts.Volume

/-!
## Substitution on terms

An action transforms terms to terms, along an additive endofunctor respecting
rows. Semantically, evaluation of all substituted terms in a model amounts to
evaluation in a new model (underlying representation obtained by precomposition).
Thus the action respects grading and the lattice. To define an action, it suffices
to transform charts to terms, respecting witnesses.
-/

namespace OAI.NumberTheory.Langlands.Charts.Volume
open scoped Ac

universe u
variable {C : Ac.{u}} [Tensor C] [Rows C] {H : Charts C} {V : H.Volume}
  {A B D E : Row C}

/-- A base change for a substitution of terms. -/
structure Base (C : Ac) [Tensor C] [Rows C] extends AF C C where
  grade : Rows.Grade C → Rows.Grade C
  active (A : Row C) : Rows.Active (grade A.grade) (obj A.obj)

namespace Base

variable (F G : Base C)

@[instance_reducible] def row (A : Row C) : Row C := ⟨_, _, F.active A⟩

theorem same (h : A.Same B) : (F.row A).Same (F.row B) :=
  congrArg F.grade h.grade_eq

@[instance_reducible] def id : Base C where
  toAF := .id _
  grade g := g
  active A := A.active

@[instance_reducible] def seq : Base C where
  toAF := F.toAF.seq G.toAF
  grade g := G.grade (F.grade g)
  active A := G.active (F.row A)

def proj (p : A.Proj B) : (F.row A).Proj (F.row B) :=
  ⟨F.map p.hom, F.same p.same, by
    obtain ⟨g, hg⟩ := p.split
    exact ⟨F.map g, by rw [← F.map_seq, hg, F.map_aid]; rfl⟩⟩

def distribute (h : A.Same B) : (F.row h.sum).Iso (F.same h).sum :=
  ⟨F.bipIso A.obj B.obj, .rfl⟩

theorem distribute_id (h : A.Same B) :
    Base.id.distribute h = .refl h.sum := by
  apply Row.Iso.ext
  change bip.lift bip.fst bip.snd = aid _
  simp

end Base

/-- An environment on a restricted model. -/
structure Env (F : Base C) (M : V.Model) where
  interp {A : Row C} : H A → AddSubgroup (M.El (F.row A).obj)
  respects {A B : Row C} (h : A.Same B) {x : H A} {y : H B} {f} :
    V.W x f y → ∀ {v}, v ∈ interp x → M.act (F.map f) v ∈ interp y

variable {F G : Base C}

@[instance_reducible] def Env.model {M : V.Model} (N : Env F M) : V.Model where
  El A := M.El (F.obj A)
  act f := M.act (F.map f)
  act_aid := by intros; rw [F.map_aid, M.act_aid]
  act_seq := by intros; rw [F.map_seq, M.act_seq]
  act_add := by intros; rw [F.map_add, M.act_add]
  interp := N.interp
  respects := N.respects

/-- Substitution on PP terms. -/
structure Action (V : H.Volume) (F : Base C) where
  run {A : Row C} : V.Term A → V.Term (F.row A)
  env (M : V.Model) : Env F M
  eval {A : Row C} (x : V.Term A) (M : V.Model) (v) :
    (run x).has M v ↔ x.has (env M).model v

namespace Action

variable (S : V.Action F) (T : V.Action G)

def id : V.Action .id where
  run x := x
  env M := ⟨M.interp, M.respects⟩
  eval _ _ _ := Iff.rfl

def seq : V.Action (F.seq G) where
  run x := T.run (S.run x)
  env M := ⟨(S.env (T.env M).model).interp, (S.env (T.env M).model).respects⟩
  eval x M v := (T.eval (S.run x) M v).trans (S.eval ..)

theorem maps {x : V.Term A} {y : V.Term B} {f} (w : Maps x f y) :
    Maps (S.run x) (F.map f) (S.run y) := by
  intro M a
  rw [S.eval, S.eval]
  exact fun m => w m

theorem mono : Monotone (S.run (A := A)) :=
  fun _ _ h _ _ m => (S.eval ..).mpr (h ((S.eval ..).mp m))

theorem run_sup (x y : V.Term A) : S.run (x ⊔ y) = S.run x ⊔ S.run y :=
  Term.ext fun _ _ => by simp only [has_sup, S.eval]; rfl

theorem run_inf (x y : V.Term A) : S.run (x ⊓ y) = S.run x ⊓ S.run y :=
  Term.ext fun _ _ => by simp only [has_inf, S.eval]

theorem run_proj (p : A.Proj B) (x : V.Term A) :
    S.run (proj p x) = proj (F.proj p) (S.run x) :=
  Term.ext fun _ _ => by simp only [has_proj, S.eval]; rfl

theorem run_fst (h : A.Same B) (x : V.Term h.sum) :
    S.run (proj (.fst h) x) =
      proj (.fst (F.same h)) (act (F.distribute h) (S.run x)) := by
  rw [S.run_proj, act, ← proj_seq]
  congr 1
  exact Row.Proj.ext (F.bipIso_hom_fst ..).symm

-- Used again when constructing an action.
private theorem eval_res {M : V.Model} (N : Env F M) (h : A.Same B)
    (x : V.Term h.sum) (y : V.Term (F.row h.sum))
    (k : ∀ a, y.has M a ↔ x.has N.model a) (b) :
    (res (F.same h) (act (F.distribute h) y)).has M b ↔ (res h x).has N.model b := by
  rw [has_res, has_res, has_act, ← M.act_inr, ← N.model.act_inr, ← M.act_seq, k]
  have e : bip.inr ≫ₐ (F.distribute h).inv = F.map bip.inr :=
    F.bipIso_inr_inv ..
  rw [e]
  rfl

theorem run_res (h : A.Same B) (x : V.Term h.sum) :
    S.run (res h x) = res (F.same h) (act (F.distribute h) (S.run x)) :=
  Term.ext fun M b => (S.eval ..).trans
    (eval_res (S.env M) h x (S.run x) (S.eval x M) b).symm

end Action

theorem Maps.inl (h : A.Same B) (x : V.Term A) (y : V.Term B) :
    Maps x bip.inl (block h x y) := by
  simp only [Maps, rc_chase, pp_chase, imp_self]

theorem Maps.inr (h : A.Same B) (x : V.Term A) (y : V.Term B) :
    Maps y bip.inr (block h x y) := by
  simp only [Maps, rc_chase, pp_chase, imp_self]

theorem Maps.fst (h : A.Same B) (x : V.Term A) (y : V.Term B) :
    Maps (block h x y) bip.fst x := by
  simp only [Maps, rc_chase, pp_chase]
  exact fun _ _ _ => And.left

theorem Maps.snd (h : A.Same B) (x : V.Term A) (y : V.Term B) :
    Maps (block h x y) bip.snd y := by
  simp only [Maps, rc_chase, pp_chase]
  exact fun _ _ _ => And.right

/-- Recognition principle: even preservation of semantic witnesses alone implies
compatibility with block sums. -/
theorem Base.block_of_maps (F : Base C)
    (g : ∀ {A : Row C}, V.Term A → V.Term (F.row A))
    (hg : ∀ {A B : Row C} {x : V.Term A} {y : V.Term B} {f}, Maps x f y →
      Maps (g x) (F.map f) (g y))
    (h : A.Same B) (x : V.Term A) (y : V.Term B) :
    act (F.distribute h) (g (block h x y)) = block (F.same h) (g x) (g y) := by
  apply act_eq
  · intro M a m
    rw [has_block]
    simp only [distribute, AF.bipIso, row, rc_chase, pp_chase]
    exact ⟨hg (Maps.fst h x y) m, hg (Maps.snd h x y) m⟩
  · simp only [Maps, distribute, AF.bipIso, row, rc_chase, pp_chase]
    rintro M a b ⟨m, n⟩
    exact Term.add_has _ (hg (Maps.inl h x y) m) (hg (Maps.inr h x y) n)

namespace Action

variable (S : V.Action F) (T : V.Action G)

theorem run_block (h : A.Same B) (x : V.Term A) (y : V.Term B) :
    act (F.distribute h) (S.run (block h x y)) = block (F.same h) (S.run x) (S.run y) :=
  F.block_of_maps S.run S.maps h x y

theorem run_pres (p : V.Pres A) (M : V.Model) (a) :
    (S.run p.term).has M a ↔
    ∃ v, (S.run (V.chart p.x)).has M v ∧
      M.act (F.map p.equation.hom) v = 0 ∧ M.act (F.map p.out.hom) v = a := by
  simp only [S.eval, Term.has_term, Pres.has_iff, has_chart]
  rfl

/-- A natural comparison of two substitutions extends from charts to all terms. -/
theorem compare
    (η : ∀ A, Mor (F.row A).obj (G.row A).obj)
    (nat : ∀ {A B : Row C} (f : Mor A.obj B.obj),
      F.map f ≫ₐ η B = η A ≫ₐ G.map f)
    (base : ∀ {A : Row C} (x : H A), Maps (S.run (V.chart x)) (η A) (T.run (V.chart x)))
    (x : V.Term A) : Maps (S.run x) (η A) (T.run x) := by
  obtain ⟨p, rfl⟩ := x.exists_rep
  intro M a
  rw [S.run_pres, T.run_pres]
  rintro ⟨v, m, k, rfl⟩
  refine ⟨_, base p.x m, ?_, ?_⟩
  · rw [← M.act_seq, ← nat, M.act_seq, k, map_zero]
  · rw [← M.act_seq, ← nat, M.act_seq]

theorem compare_iso
    (e : ∀ A, (F.row A).Iso (G.row A))
    (nat : ∀ {A B : Row C} (f : Mor A.obj B.obj),
      F.map f ≫ₐ (e B).hom = (e A).hom ≫ₐ G.map f)
    (base : ∀ {A : Row C} (x : H A), act (e A) (S.run (V.chart x)) = T.run (V.chart x))
    (x : V.Term A) : act (e A) (S.run x) = T.run x := by
  apply act_eq
  · exact S.compare T (fun A => (e A).hom) nat
      (fun b => act_le_iff.mp (base b).le) x
  refine T.compare S (fun A => (e A).inv) ?_
    (fun b => le_act_iff.mp (base b).ge) x
  intro B D f
  calc
    _ = (e B).inv ≫ₐ ((e B).hom ≫ₐ G.map f) ≫ₐ (e D).inv := by simp
    _ = _ := by rw [← nat]; simp

theorem compare_le (U : V.Action F)
    (base : ∀ {A : Row C} (x : H A), S.run (V.chart x) ≤ U.run (V.chart x))
    (x : V.Term A) : S.run x ≤ U.run x :=
  maps_aid.mp <| S.compare U (fun _ => aid _) (by intros; simp [Base.row])
    (fun b => maps_aid.mpr (base b)) x

theorem compare_eq (U : V.Action F)
    (base : ∀ {A : Row C} (x : H A), S.run (V.chart x) = U.run (V.chart x))
    (x : V.Term A) : S.run x = U.run x :=
  le_antisymm (S.compare_le U (fun b => (base b).le) x)
    (U.compare_le S (fun b => (base b).ge) x)

end Action

/-- To define an action, it suffices to substitute for charts. -/
structure Subst (V : H.Volume) (F : Base C) where
  image {A : Row C} : H A → V.Term (F.row A)
  respects {A B : Row C} (h : A.Same B) {x : H A} {y : H B} {f} :
    V.W x f y → Maps (image x) (F.map f) (image y)

namespace Subst

variable (S : V.Subst F)

def env (M : V.Model) : Env F M where
  interp x := (S.image x).interp M
  respects h := fun w _ m => S.respects h w m

theorem exists_run (x : V.Term A) :
    ∃ y : V.Term (F.row A), ∀ M v, y.has M v ↔ x.has (S.env M).model v := by
  induction x using grade_induction with
  | base x =>
    refine ⟨S.image x, fun M v => ?_⟩
    rw [has_chart]
    rfl
  | grade h x ih =>
    obtain ⟨y, hy⟩ := ih
    constructor
    · refine ⟨proj (F.proj (.fst h)) y, fun M v => ?_⟩
      simp only [has_proj, hy]
      rfl
    · exact ⟨_, fun M => Action.eval_res _ h x y (hy M)⟩

def extend : V.Action F where
  run x := (S.exists_run x).choose
  env := S.env
  eval x := (S.exists_run x).choose_spec

theorem run_chart (x : H A) : S.extend.run (V.chart x) = S.image x :=
  Term.ext fun M v => by
    rw [S.extend.eval, has_chart]
    rfl

end Subst

end OAI.NumberTheory.Langlands.Charts.Volume
