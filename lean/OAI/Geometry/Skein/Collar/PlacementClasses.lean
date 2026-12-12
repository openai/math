import OAI.Geometry.Skein.Collar.Expressions

/-!
Forgetting geometric data sends placements to classes and respects substitution, reflection and
phase changes.
-/

namespace OAI.Geometry.Skein.Collar

noncomputable section

set_option backward.isDefEq.respectTransparency false

open Manifold.Gluing Manifold.Cutting Set Filter Function _root_.Topology
open EnhancedSewing PhasedTangle FramedFamily

variable {m n : ℕ} {h : PhaseMode}

open OAI.CategoryTheory.DG

variable {ι κ μ : Type}
variable {a : ι → BoundaryColor h} {b : BoundaryColor h} {L : InputLabels h ι}
  {c : κ → BoundaryColor h}

open Expression

structure PlacementClass (a : ι → BoundaryColor h) (b : BoundaryColor h) where
  used : Set ι
  classOf : Set (Expression a b)
  ok : ∃ t : Expression a b, used = t.used ∧ classOf = {u | t.Equivalent u}

def Expression.erase (t : Expression a b) : PlacementClass a b :=
  ⟨t.used, _, t, rfl, rfl⟩

lemma Expression.erase_eq {t u : Expression a b} : t.erase = u.erase ↔ t.Equivalent u := by
  constructor
  · intro e
    have : u ∈ u.erase.classOf := Expression.Equivalent.refl u
    rwa [← e] at this
  · intro s
    unfold Expression.erase
    congr 1
    · exact s.used
    · exact Set.ext fun _ => ⟨s.symm.trans, s.trans⟩

namespace PlacementClass

lemma lift (t : PlacementClass a b) : ∃ u : Expression a b, u.erase = t := by
  obtain ⟨_, _, u, rfl, rfl⟩ := t
  exact ⟨u, rfl⟩

def chosenPlacement (t : PlacementClass a b) : Expression a b := t.lift.choose

lemma erase_raw (t : PlacementClass a b) : t.chosenPlacement.erase = t := t.lift.choose_spec

lemma used_raw (t : PlacementClass a b) : t.chosenPlacement.used = t.used :=
  congrArg PlacementClass.used t.erase_raw

abbrev disjointUses (f : ∀ i, PlacementClass c (a i)) := DisjointSupports fun i => (f i).used

def var (a : ι → BoundaryColor h) (i) := (Expression.var a i).erase

def sub (t : PlacementClass a b) (f : ∀ i, PlacementClass c (a i))
    (hf : PlacementClass.disjointUses f) :
    PlacementClass c b :=
  (t.chosenPlacement.sub (fun i => (f i).chosenPlacement) (by unfold Expression.disjointUses; simpa only [used_raw])).erase

lemma lift_many (f : ∀ i, PlacementClass c (a i)) :
    ∃ g : ∀ i, Expression c (a i), f = fun i => (g i).erase :=
  ⟨_, funext fun _ => (erase_raw _).symm⟩

lemma sub_erase (t : Expression a b) (f : ∀ i, Expression c (a i)) (hf) :
    t.erase.sub (fun i => (f i).erase) hf = (t.sub f hf).erase :=
  Expression.erase_eq.mpr <| (Expression.erase_eq.mp (erase_raw _)).sub _ _
    (fun _ => Expression.erase_eq.mp (erase_raw _))

lemma used_sub (t : PlacementClass a b) (f : ∀ i, PlacementClass c (a i)) (hf) :
    (t.sub f hf).used = {j | ∃ i ∈ t.used, j ∈ (f i).used} := by
  obtain ⟨t, rfl⟩ := t.lift
  obtain ⟨f, rfl⟩ := lift_many f
  rw [sub_erase]
  exact Expression.used_sub ..

lemma var_sub (i) (f : ∀ i, PlacementClass c (a i)) (hf) :
    (PlacementClass.var a i).sub f hf = f i := by
  obtain ⟨f, rfl⟩ := lift_many f
  rw [PlacementClass.var, sub_erase]
  exact congrArg Expression.erase (one_sub f hf (.v i))

lemma sub_var (t : PlacementClass a b) (hf) :
    t.sub (PlacementClass.var a) hf = t := by
  obtain ⟨t, rfl⟩ := t.lift
  unfold PlacementClass.var
  rw [sub_erase, Expression.sub_var]

lemma sub_sub {d : μ → BoundaryColor h}
    (t : PlacementClass a b) (f : ∀ i, PlacementClass c (a i)) (hf)
    (g : ∀ j, PlacementClass d (c j)) (hg) (hk) :
    (t.sub f hf).sub g hg = t.sub (fun i => (f i).sub g hg) hk := by
  obtain ⟨t, rfl⟩ := t.lift
  obtain ⟨f, rfl⟩ := lift_many f
  obtain ⟨g, rfl⟩ := lift_many g
  revert hk
  simp only [sub_erase]
  exact fun hk => congrArg Expression.erase (t.sub_sub f hf g hg hk)

lemma representative (e : κ → ι) (he : Injective e)
    (t : PlacementClass a b) (h : t.used ⊆ range e) (hk) :
    ∃! u : PlacementClass (a ∘ e) b, u.sub (fun k => PlacementClass.var a (e k)) hk = t := by
  obtain ⟨t, rfl⟩ := t.lift
  obtain ⟨u, rfl⟩ := representative_exists he t h
  refine ⟨u.erase, sub_erase u (upVar a e) hk, ?_⟩
  intro v hv
  obtain ⟨v, rfl⟩ := v.lift
  exact Expression.erase_eq.mpr (Expression.Equivalent.of_raise he <|
    Expression.erase_eq.mp ((sub_erase v (upVar a e) hk).symm.trans hv))

end PlacementClass

instance : SubstitutionSystem (BoundaryColor h) where
  Term x c := PlacementClass x.color c
  used t := t.used
  var x i := PlacementClass.var x.color i
  sub t f h := t.sub f h
  used_var _ _ := Expression.used_var ..
  used_sub := PlacementClass.used_sub
  var_sub := PlacementClass.var_sub
  sub_vars := PlacementClass.sub_var
  sub_sub := PlacementClass.sub_sub
  restrictSupport _ _ r hr _ := PlacementClass.representative r hr

structure GeometricColor (h : PhaseMode) where
  boundaryColor : BoundaryColor h

instance : SubstitutionSystem (GeometricColor h) where
  Term x c := Expression (fun i => (x.color i).boundaryColor) c.boundaryColor
  used t := t.used
  var x i := Expression.var _ i
  sub t f h := t.sub f h
  used_var _ _ := Expression.used_var ..
  used_sub := Expression.used_sub
  var_sub i f h := one_sub f h (.v i)
  sub_vars := Expression.sub_var
  sub_sub := Expression.sub_sub
  restrictSupport x _ e he c t h k := by
    obtain ⟨u, rfl⟩ := representative_exists he t h
    exact ⟨u, rfl, fun _ h => raise_inj _ e he h⟩

def erase (h : PhaseMode) : SubstitutionMap (GeometricColor.boundaryColor (h := h)) where
  term t := Expression.erase t
  support _ := rfl
  variable_eq _ _ := rfl
  substitution t f hf _ := (PlacementClass.sub_erase t f hf).symm

end

end OAI.Geometry.Skein.Collar

namespace OAI.Geometry.Skein.Collar

noncomputable section

set_option backward.isDefEq.respectTransparency false

open Manifold.Gluing Manifold.Cutting Set Filter Function _root_.Topology
open EnhancedSewing PhasedTangle FramedFamily

variable {m n : ℕ} {h : PhaseMode}

open OAI.CategoryTheory.DG

variable {ι κ μ : Type}
variable {a : ι → BoundaryColor h} {b : BoundaryColor h} {L : InputLabels h ι}
  {c : κ → BoundaryColor h}

open Expression
namespace Placement

abbrev leg (t : Placement a b) {i} (hi : i ∈ t.used) := t.active.embeddings ⟨i, hi⟩

lemma ext {t u : Placement a b} (e : t.used = u.used)
    (k : ∀ i hi hi', t.leg (i := i) hi = u.leg hi') : t = u := by
  obtain ⟨_, p⟩ := t
  obtain ⟨_, q⟩ := u
  cases e
  exact congrArg (Placement.mk _) (CompatibleEmbeddings.ext fun i => k _ _ _)

structure Equivalent (t u : Placement a b) : Prop where
  used : t.used = u.used
  leg : ∀ i hi hi', (t.leg (i := i) hi).Equivalent (u.leg hi')
  align : ∀ i hi hi' j hj hj',
    Align (t.leg (i := i) hi) (u.leg hi') (t.leg (i := j) hj) (u.leg hj')

abbrev disjointUses (f : ∀ i, Placement c (a i)) := DisjointSupports fun i => (f i).used

def var (a : ι → BoundaryColor h) (i) : Placement a (a i) :=
  ⟨{i}, CompatibleEmbeddings.unit (fun j : ↥({i} : Set ι) => (a j).boundaryData) ⟨i, rfl⟩⟩

lemma leg_var (i) : (Placement.var a i).leg (i := i) rfl = Embedding.refl _ := rfl

variable [Finite ι]

abbrev subUsed (t : Placement a b) (f : ∀ i, Placement c (a i)) : Set κ :=
  {j | ∃ i : t.used, j ∈ (f i).used}

abbrev hit (t : Placement a b) (f : ∀ i, Placement c (a i)) (i : t.used) (j : (f i).used) :
    t.subUsed f :=
  ⟨_, i, j.prop⟩

omit [Finite ι] in
lemma split (t : Placement a b) (f : ∀ i, Placement c (a i)) (hf : Placement.disjointUses f) :
    InputPartition (t.hit f) := by
  constructor
  · rintro ⟨i, j⟩ ⟨i', j'⟩ h
    have e : j.val = j'.val := congrArg Subtype.val h
    have : i = i' := Subtype.ext (hf j.prop (e.symm ▸ j'.prop))
    cases this
    cases Subtype.ext e; rfl
  · rintro ⟨j, i, h⟩; exact ⟨⟨i, j, h⟩, rfl⟩

def sub (t : Placement a b) (f : ∀ i, Placement c (a i)) (hf : Placement.disjointUses f) :
    Placement c b :=
  ⟨t.subUsed f, t.active.subst _ (t.split f hf) (fun i => (f i).active)⟩

lemma used_sub (t : Placement a b) (f : ∀ i, Placement c (a i)) (hf) :
    (t.sub f hf).used = {j | ∃ i ∈ t.used, j ∈ (f i).used} := by
  ext; simp [Placement.sub, subUsed]

lemma leg_sub (t : Placement a b) (f : ∀ i, Placement c (a i)) (hf)
    {i} (hi : i ∈ t.used) {j} (hj : j ∈ (f i).used) :
    (t.sub f hf).leg (i := j) ⟨⟨i, hi⟩, hj⟩ = ((f i).leg hj).seq (t.leg hi) :=
  t.active.subst_g (fun j : t.subUsed f => (c j).boundaryData) (t.split f hf)
    (fun i => (f i).active) ⟨i, hi⟩ ⟨j, hj⟩

def frame (h : PhaseMode) (s : Set ι) : InputLabels h ι :=
  ⟨s, fun i => .v i, fun e e' => Subtype.ext (Input.v.inj (e.trans e'.symm))⟩

def expression (t : Placement a b) : Expression a b := ofPresentation (L := frame _ t.used) t.active

def erase (t : Placement a b) : PlacementClass a b := t.expression.erase

lemma has (t : Placement a b) {i} (hi : i ∈ t.used) : t.expression.HasLeg (.v i) (t.leg hi) :=
  ⟨⟨i, hi⟩, rfl⟩

lemma has_induction (t : Placement a b) {P : ∀ l, Embedding (inputColor a l).region b.region → Prop}
    (h : ∀ i hi, P (.v i) (t.leg hi)) : ∀ l g, t.expression.HasLeg l g → P l g :=
  Expression.HasLeg.induction (fun _ => h _ _)

lemma used_expression (t : Placement a b) : t.expression.used = t.used := by
  ext i
  rw [expression, used_expose]
  change (∃ k : t.used, Input.v _ = _) ↔ _
  simp

lemma used_erase (t : Placement a b) : t.erase.used = t.used := t.used_expression

lemma Equivalent.erase_eq {t u : Placement a b} (s : t.Equivalent u) : t.erase = u.erase := by
  obtain ⟨_, p⟩ := t
  obtain ⟨_, q⟩ := u
  cases s.used
  exact Expression.erase_eq.mpr ⟨_, _, _, rfl, rfl,
    ⟨fun i => s.leg _ _ _, fun i j => s.align _ _ _ _ _ _⟩⟩

lemma expression_var (a : ι → BoundaryColor h) (i) :
    (Placement.var a i).expression = Expression.var a i := by
  apply Expression.ext
  rw [Expression.var, legs_one]
  apply le_antisymm
  · rintro ⟨l, g⟩
    suffices w :
        ∀ l g, (Placement.var a i).expression.HasLeg l g → (⟨l, g⟩ : Leg a (a i)) =
          ⟨.v i, .refl _⟩ from w l g
    refine has_induction _ ?_
    intro j hj
    cases (show j = i from hj)
    rfl
  · exact singleton_subset_iff.mpr ((Placement.var a i).has (i := i) rfl)

lemma erase_var (a : ι → BoundaryColor h) (i) :
    (Placement.var a i).erase = PlacementClass.var a i :=
  congrArg Expression.erase (expression_var ..)

variable [Finite κ]

omit [Finite ι] in
lemma disjointUses_expression_iff (f : ∀ i, Placement c (a i)) :
    Expression.disjointUses (fun i => (f i).expression) ↔ Placement.disjointUses f := by simp [Placement.disjointUses, Expression.disjointUses, used_expression]

omit [Finite ι] in
lemma disjointUses_erase_iff (f : ∀ i, Placement c (a i)) :
    PlacementClass.disjointUses (fun i => (f i).erase) ↔ Placement.disjointUses f :=
      disjointUses_expression_iff f

lemma expression_sub (t : Placement a b) (f : ∀ i, Placement c (a i)) (hf) (k) :
    (t.sub f hf).expression = t.expression.sub (fun i => (f i).expression) k := by
  refine Expression.ext (le_antisymm ?_ ?_)
  · rintro _ ⟨⟨j, ⟨i, hi⟩, hj⟩, rfl⟩
    exact ⟨_, _, t.has hi, _, (f i).has hj, (leg_sub ..).symm⟩
  · rintro ⟨l, g⟩ ⟨x, r, ⟨⟨i, hi⟩, e⟩, s, hs, h⟩
    cases e
    obtain ⟨⟨j, hj⟩, eq⟩ := hs
    cases eq
    exact ⟨⟨j, ⟨i, hi⟩, hj⟩, Sigma.ext rfl (heq_of_eq ((t.leg_sub f hf hi hj).trans h))⟩

lemma erase_sub (t : Placement a b) (f : ∀ i, Placement c (a i)) (hf) (k) :
    (t.sub f hf).erase = t.erase.sub (fun i => (f i).erase) k := by
  unfold Placement.erase
  rw [PlacementClass.sub_erase]
  exact congrArg _ (t.expression_sub ..)

end Placement

end

end OAI.Geometry.Skein.Collar

namespace OAI.Geometry.Skein.Collar.Placement

noncomputable section

set_option backward.isDefEq.respectTransparency false

open EnhancedSewing PhasedTangle OAI.CategoryTheory.DG _root_.CategoryTheory

variable {h : PhaseMode} {b : BoundaryColor h} {n : ℕ}

section
variable {ι : Type} {a a' : ι → BoundaryColor h}

def retag (t : Placement a b) (e : ∀ i, a i = a' i) : Placement a' b where
  used := t.used
  active := {
    embeddings := fun i => Eq.ndrec (motive := fun c => Embedding c.region b.region) (t.active.embeddings i) (e i)
    disjoint_ranges := by cases funext e; exact t.active.disjoint_ranges
    flow := by cases funext e; exact t.active.flow
  }

theorem Equivalent.retag {t u : Placement a b} (h : t.Equivalent u) (e : ∀ i, a i = a' i) :
    (t.retag e).Equivalent (u.retag e) := by cases funext e; exact h

end

variable {a : Fin n → BoundaryColor h}

def format (t : Placement a b) : Placement (TermContext.etaFin n a) b :=
  t.retag (fun i => congrFun (TermContext.etaFin_eq n a).symm i)

theorem Equivalent.format {t u : Placement a b} (h : t.Equivalent u) :
    t.format.Equivalent u.format :=
  h.retag _

theorem erase_retag {a' : Fin n → BoundaryColor h}
    (t : Placement a b) (e : ∀ i, a i = a' i) :
    let r := TermContext.select ⟨n, a'⟩ ⟨n, a⟩ id Function.injective_id (fun i => (e i).symm)
    (t.retag e).erase = t.erase.sub r.term r.apart := by
  cases funext e
  intro r
  exact (PlacementClass.sub_var t.erase r.apart).symm

theorem erase_format (x : TermContext (BoundaryColor h)) (t : Placement x.color b) :
    t.format.erase = t.erase.sub x.fromNormalized.term x.fromNormalized.apart :=
  erase_retag t _

universe u
variable {C : Type u} [SubstitutionSystem C] {p : C → BoundaryColor h}

theorem format_maps (R : SubstitutionMap p) {x : TermContext C} {c : C}
    (f : x ⟶ ctx⟦c⟧)
    (t : Placement (x.post p).color (p c))
    (e : t.erase = R.term (f.term (0 : Fin 1))) :
    t.format.erase = (R.functor.map f).term (0 : Fin 1) := by
  rw [erase_format]
  have h : t.erase = (R.arrow f ≫ TermContext.toNormalized _).term (0 : Fin 1) :=
    e.trans (SubstitutionSystem.var_sub (x := ctx⟦c⟧.post p) (0 : Fin 1)
      (R.arrow f).term (R.arrow f).apart).symm
  rw [h]
  rfl

end

end OAI.Geometry.Skein.Collar.Placement

namespace OAI.Geometry.Skein.Collar

noncomputable section

set_option backward.isDefEq.respectTransparency false

open Manifold.Gluing Manifold.Cutting Set Filter Function _root_.Topology
open EnhancedSewing PhasedTangle FramedFamily

variable {m n : ℕ} {h : PhaseMode}

open OAI.CategoryTheory.DG

variable {ι κ μ : Type}
variable {a : ι → BoundaryColor h} {b : BoundaryColor h} {L : InputLabels h ι}
  {c : κ → BoundaryColor h}

open Expression

inductive PhaseChange (h : PhaseMode) : PhaseMode → Type
| minus : PhaseChange h h
| forget : PhaseChange h .bare

namespace PhaseChange
variable {h' : PhaseMode} (s : PhaseChange h h')

abbrev color : BoundaryColor h → BoundaryColor h' := match s with
  | minus => BoundaryColor.minus
  | forget => BoundaryColor.forget

abbrev labeledConstant : LabeledConstant h → LabeledConstant h' := match s with
  | minus => LabeledConstant.minus
  | forget => LabeledConstant.forget

def input : Input h ι → Input h' ι
  | .v i => .v i
  | .mark g => .mark (s.labeledConstant g)

lemma eq_inputColor (a : ι → BoundaryColor h) (l) :
    s.color (inputColor a l) = inputColor (s.color ∘ a) (s.input l) := by
  cases s <;> cases l <;> rfl

def activePlacement (p : ActivePlacement a b) : ActivePlacement (s.color ∘ a) (s.color b) := match s with
  | minus => p.minus
  | forget => p.forget

lemma equivalent_activePlacement {p q : ActivePlacement a b} (h : p.Equivalent q) :
    (s.activePlacement p).Equivalent (s.activePlacement q) := by
  cases s
  · exact h.minus
  · exact h.forget

def legMap : Leg a b → Leg (s.color ∘ a) (s.color b) := match s with
  | minus =>
    fun
    | ⟨.v i,g⟩ => ⟨.v i,g.minus⟩
    | ⟨.mark m,g⟩ => ⟨.mark m.minus,g.minus⟩
  | forget =>
    fun
    | ⟨.v i,g⟩ => ⟨.v i,g⟩
    | ⟨.mark m,g⟩ => ⟨.mark m.forget,g⟩

lemma input_v (i : ι) (l) : s.input l = Input.v i ↔ l = Input.v i := by
  cases l <;> simp [input]

def frame (L : InputLabels h ι) : InputLabels h' ι where
  Index := L.Index
  label := s.input ∘ L.label
  sep := fun e e' => L.sep ((s.input_v _ _).mp e) ((s.input_v _ _).mp e')

def labeledPlacement (p : LabeledPlacement a b L) :
    LabeledPlacement (s.color ∘ a) (s.color b) (s.frame L) :=
  ActivePlacement.cast (s.activePlacement p) (fun _ => s.eq_inputColor ..)

lemma equivalent_labeledPlacement {p q : LabeledPlacement a b L} (h : p.Equivalent q) :
    (s.labeledPlacement p).Equivalent (s.labeledPlacement q) :=
  ActivePlacement.cast_equivalent _ (s.equivalent_activePlacement h)

lemma legMap_input (w : Leg a b) : (s.legMap w).1 = s.input w.1 := by
  obtain ⟨l, g⟩ := w
  cases l <;> cases s <;> rfl

lemma legMap_minus (l : Input h ι) (g : Embedding (inputColor a l).region b.region) :
    HEq ((PhaseChange.minus.legMap (a := a) (b := b) ⟨l, g⟩).2) g.minus := by
  cases l <;> rfl

lemma legMap_forget (l : Input h ι) (g : Embedding (inputColor a l).region b.region) :
    HEq ((PhaseChange.forget.legMap (a := a) (b := b) ⟨l, g⟩).2) g := by
  cases l <;> rfl

lemma labeledPlacement_leg (p : LabeledPlacement a b L) (k) :
    s.legMap (leg p k) = leg (s.labeledPlacement p) k := by
  refine Sigma.ext (s.legMap_input _) ?_
  have e : HEq ((s.labeledPlacement p).embeddings k) ((s.activePlacement p).embeddings k) :=
    ActivePlacement.cast_heq ..
  refine HEq.trans ?_ e.symm
  cases s
  · exact legMap_minus ..
  · exact legMap_forget ..

lemma labeledPlacement_range (p : LabeledPlacement a b L) :
    s.legMap '' range (leg p) = range (leg (s.labeledPlacement p)) := by
  rw [← range_comp, show s.legMap ∘ leg p = leg (s.labeledPlacement p) from funext
      (s.labeledPlacement_leg p)]

def expression (t : Expression a b) : Expression (s.color ∘ a) (s.color b) where
  legs := s.legMap '' t.legs
  ok := by obtain ⟨_,p,rfl⟩ := t.exists_labeledPlacement; exact ⟨_,_,s.labeledPlacement_range p⟩

lemma expression_expose (p : LabeledPlacement a b L) :
    s.expression (ofPresentation p) = ofPresentation (s.labeledPlacement p) :=
  Expression.ext (s.labeledPlacement_range p)

lemma expression_used (t : Expression a b) : (s.expression t).used = t.used := by
  obtain ⟨_, p, rfl⟩ := t.exists_labeledPlacement
  ext i
  rw [expression_expose, used_expose, used_expose]
  exact exists_congr fun _ => s.input_v ..

lemma expression_var (a : ι → BoundaryColor h) (i) :
    s.expression (var a i) = var (s.color ∘ a) i := by
  apply Expression.ext
  change s.legMap '' (one a (.v i)).legs = (one (s.color ∘ a) (.v i)).legs
  rw [legs_one, legs_one, image_singleton]
  cases s <;> rfl

lemma equivalent_expression {t u : Expression a b} (h : t.Equivalent u) :
    (s.expression t).Equivalent (s.expression u) := by
  obtain ⟨_, p, q, rfl, rfl, h⟩ := h
  rw [expression_expose, expression_expose]
  exact ⟨_, _, _, rfl, rfl, s.equivalent_labeledPlacement h⟩

/-- Contributions via a chosen root leg. -/
def via (f : ∀ i, Expression c (a i)) : Leg a b → Set (Leg c b)
  | ⟨.v i,g⟩ => (fun l => ⟨l.1,l.2.seq g⟩) '' (f i).legs
  | ⟨.mark m,g⟩ => {⟨.mark m,g⟩}

lemma via_bind (f : ∀ i, Expression c (a i)) (w : Leg a b) :
    via f w = (fun l => ⟨l.1, l.2.seq w.2⟩) '' (bind f w.1).legs := by
  match w with
  | ⟨.v _,_⟩ => rfl
  | ⟨.mark m,g⟩ =>
    simp only [via, Expression.bind, mark, legs_one, image_singleton, Embedding.refl_seq]

lemma via_links (t : Expression a b) (f : ∀ i, Expression c (a i)) :
    placements t f = ⋃ w ∈ t.legs, via f w := by
  ext ⟨l, g⟩
  simp only [mem_iUnion, via_bind]
  constructor
  · rintro ⟨x, r, hr, v, hv, e⟩
    exact ⟨⟨x, r⟩, hr, _, hv, Sigma.ext rfl (heq_of_eq e)⟩
  · rintro ⟨⟨x, r⟩, hr, ⟨_, v⟩, hv, e⟩
    cases e
    exact ⟨_, _, hr, _, hv, rfl⟩

lemma via_map (f : ∀ i, Expression c (a i)) (w : Leg a b) :
    via (a := s.color ∘ a) (fun i => s.expression (f i)) (s.legMap w) =
      s.legMap '' via f w := by
  match w with
  | ⟨.mark m,g⟩ =>
    cases s <;> rw [via, image_singleton] <;> rfl
  | ⟨.v i,g⟩ =>
    cases s <;>
      simp only [legMap, via, expression, image_image] <;>
      refine congrArg (fun k => k '' (f i).legs) (funext ?_) <;>
      rintro ⟨(_|_),_⟩ <;> rfl

lemma expression_sub (t : Expression a b) (f : ∀ i, Expression c (a i)) (hf) (k) :
    s.expression (t.sub f hf) = (s.expression t).sub (fun i => s.expression (f i)) k := by
  apply Expression.ext
  change s.legMap '' placements t f = placements (s.expression t) _
  rw [via_links, via_links]
  simp only [image_iUnion]
  rw [show (s.expression t).legs = s.legMap '' t.legs from rfl]
  ext
  simp only [mem_iUnion, exists_prop, exists_mem_image, via_map]

def geometricColor :
    SubstitutionMap (fun l : GeometricColor h => GeometricColor.mk (s.color l.boundaryColor)) where
  term t := s.expression t
  support t := s.expression_used t
  variable_eq _ _ := s.expression_var ..
  substitution t f hf k := s.expression_sub t f hf k

def placementClass (t : PlacementClass a b) := (s.expression t.chosenPlacement).erase

lemma placementClass_erase (t : Expression a b) :
    s.placementClass t.erase = (s.expression t).erase :=
  Expression.erase_eq.mpr (s.equivalent_expression (Expression.erase_eq.mp
        (PlacementClass.erase_raw _)))

lemma placementClass_used (t : PlacementClass a b) : (s.placementClass t).used = t.used :=
  (s.expression_used t.chosenPlacement).trans t.used_raw

lemma placementClass_var (a : ι → BoundaryColor h) (i) :
    s.placementClass (PlacementClass.var a i) = PlacementClass.var (s.color ∘ a) i := by
  unfold PlacementClass.var
  rw [placementClass_erase, expression_var]

lemma placementClass_sub (t : PlacementClass a b) (f : ∀ i, PlacementClass c (a i)) (hf) (k) :
    s.placementClass (t.sub f hf) = (s.placementClass t).sub (fun i => s.placementClass (f i))
      k := by
  obtain ⟨t, rfl⟩ := t.lift
  obtain ⟨f, rfl⟩ := PlacementClass.lift_many f
  revert k
  simp only [placementClass_erase, PlacementClass.sub_erase]
  intro k
  rw [s.expression_sub t f hf k]

def erased : SubstitutionMap s.color where
  term t := s.placementClass t
  support t := s.placementClass_used t
  variable_eq _ _ := s.placementClass_var ..
  substitution t f hf k := s.placementClass_sub t f hf k

def placement (t : Placement a b) : Placement (s.color ∘ a) (s.color b) :=
  ⟨t.used, s.activePlacement t.active⟩

variable [Finite ι]

lemma expression_placement (t : Placement a b) :
    s.expression t.expression = (s.placement t).expression := by
  apply Expression.ext
  change s.legMap '' range _ = range _
  rw [← range_comp]
  congr 1
  funext i
  cases s <;> rfl

lemma placementClass_placement (t : Placement a b) :
    s.placementClass t.erase = (s.placement t).erase := by
  unfold Placement.erase
  rw [placementClass_erase, expression_placement]

end PhaseChange

abbrev minus (h : PhaseMode) : SubstitutionMap (BoundaryColor.minus (h := h)) :=
  PhaseChange.minus.erased

abbrev forget (h : PhaseMode) : SubstitutionMap (BoundaryColor.forget (h := h)) :=
  PhaseChange.forget.erased

open PhaseChange in
lemma expression_forget_minus (t : Expression a b) :
    PhaseChange.forget.expression (PhaseChange.minus.expression t) = PhaseChange.minus.expression
      (PhaseChange.forget.expression t) := by
  apply Expression.ext
  simp only [expression, image_image]
  exact congrArg (fun f => f '' t.legs) (funext (by rintro ⟨(_|_),_⟩ <;> rfl))

lemma placementClass_forget_minus (t : PlacementClass a b) :
    PhaseChange.forget.placementClass (PhaseChange.minus.placementClass t) =
      PhaseChange.minus.placementClass (PhaseChange.forget.placementClass t) := by
  obtain ⟨t, rfl⟩ := t.lift
  simp only [PhaseChange.placementClass_erase, expression_forget_minus]

end

end OAI.Geometry.Skein.Collar
