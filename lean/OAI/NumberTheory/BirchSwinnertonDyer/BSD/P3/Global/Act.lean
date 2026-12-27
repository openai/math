module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Global.Fresh

/-!
# Tail actions

A tail action is recorded as a total (possibly junk) function from scalars
to endomorphisms. We use `A.Valid s` for the property it's an action over a
tail covering s. Similarly for equivariance. Thus we can construct induced
actions easily without dependent types, and restrict to common tails
transparently.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open CategoryTheory CategoryTheory.Limits

namespace BSD.P3.Global

open SharedCat Filter
attribute [local instance] Abelian.hasFiniteBiproducts

variable {I : Type} {R : Type*} [Ring R] {σ : Supports I R}
variable {C : Type*} [Category* C] [Preadditive C]

/-- Data for a tail action on X; see `Act.Valid`. -/
structure Act (σ : Supports I R) (X : C) where
  val : R → (X ⟶ X)

namespace Act

variable {X Y Z : C} (A : Act σ X)

instance : CoeFun (Act σ X) (fun _ => R → (X ⟶ X)) := ⟨val⟩

/-- Acts on the given support. -/
structure Law (s : Set I) : Prop where
  one : A 1 = 𝟙 _
  add {r t : R} : r ∈ σ.R s → t ∈ σ.R s → A (r+t) = A r + A t
  mul {r t : R} : r ∈ σ.R s → t ∈ σ.R s → A (r*t) = A t ≫ A r

/-- Valid on a tail covering s. Thus `A.Valid ∅` is "valid on some tail". -/
structure Valid (s : Set I) : Prop where
  law : ∀ᶠ u in through s, A.Law u

/-- Equivariant on a tail covering s. -/
structure Eqv (B : Act σ Y) (s : Set I) (f : X ⟶ Y) : Prop where
  eqn : ∀ᶠ r in σ.scalars s, A r ≫ f = f ≫ B r

omit [Preadditive C] in
theorem eqv_id (s : Set I) : A.Eqv A s (𝟙 _) :=
  ⟨Eventually.of_forall (by simp)⟩

/-- Full action. -/
def full (σ : Supports I R) (W : RObj R C) : Act σ W.X := ⟨W.act⟩

theorem valid_full (σ : Supports I R) (W : RObj R C) (s) : (full σ W).Valid s :=
  ⟨Eventually.of_forall fun _ =>
    ⟨W.act_one, fun _ _ => W.act_add .., fun _ _ => W.act_mul ..⟩⟩

variable {A} {B : Act σ Y} {D : Act σ Z} {s t : Set I} {f : X ⟶ Y} {g : Y ⟶ Z}

namespace Valid

theorem mono (h : A.Valid t) (e : s ⊆ t) : A.Valid s :=
  ⟨h.law.filter_mono (through_mono e)⟩

theorem empty (h : A.Valid s) : A.Valid ∅ := h.mono (Set.empty_subset _)

theorem here (h : A.Valid s) : A.Law s := through_here h.law

theorem more (h : A.Valid s) : ∀ᶠ b in fresh I, A.Valid (s ∪ b.s) :=
  (fresh_through h.law).mono fun _ h => ⟨h⟩

theorem often (h : A.Valid s) : ∀ᶠ b in fresh I, A.Valid b.s :=
  h.more.mono fun _ e => e.mono Set.subset_union_right

/-- The action on these axes. -/
@[instance_reducible]
def obj (h : A.Valid s) : RObj (σ.R s) C :=
  .of _ (fun x => A x)
    (fun x y => h.here.add x.property y.property)
    h.here.one
    (fun x y => h.here.mul x.property y.property)

theorem obj_X (h : A.Valid s) : h.obj.X = X := rfl

theorem obj_act (h : A.Valid s) (x : σ.R s) : h.obj.act x = A x := rfl

theorem obj_mono (h : A.Valid t) (e : s ⊆ t) :
    (h.mono e).obj = σ.res h.obj e := rfl

theorem full_obj (W : RObj R C) :
    (valid_full σ W s).obj = σ.on s W := rfl

/-- Disjoint scalar action is equivariant. -/
theorem scalar (h : A.Valid (s ∪ t)) (hs : s.Countable) (hst : Disjoint s t)
    {r : R} (hr : r ∈ σ.R s) : A.Eqv A t (A r) := by
  refine ⟨Supports.scalars_iff.mpr ?_⟩
  filter_upwards [through_more h.law, through_avoid hs hst] with v hv hd q hq
  have hh := through_here hv
  have hr' : r ∈ σ.R (s ∪ v) := σ.mono Set.subset_union_left hr
  have hq' : q ∈ σ.R (s ∪ v) := σ.mono Set.subset_union_right hq
  rw [← hh.mul hr' hq', ← hh.mul hq' hr', σ.commute hd hr hq]

end Valid

namespace Eqv

section
omit [Preadditive C]

theorem mono (h : A.Eqv B t f) (e : s ⊆ t) : A.Eqv B s f :=
  ⟨h.eqn.filter_mono (Supports.scalars_mono e)⟩

theorem empty (h : A.Eqv B s f) : A.Eqv B ∅ f := h.mono (Set.empty_subset _)

@[reassoc] theorem here (h : A.Eqv B s f) {r : R} (hr : r ∈ σ.R s) :
    A r ≫ f = f ≫ B r :=
  Supports.scalars_here h.eqn hr

theorem more (h : A.Eqv B s f) : ∀ᶠ b in fresh I, A.Eqv B (s ∪ b.s) f :=
  (Supports.fresh_scalars h.eqn).mono fun _ h => ⟨h⟩

theorem often (h : A.Eqv B s f) : ∀ᶠ b in fresh I, A.Eqv B b.s f :=
  h.more.mono fun _ e => e.mono Set.subset_union_right

theorem comp (h : A.Eqv B s f) (k : B.Eqv D s g) : A.Eqv D s (f ≫ g) := by
  constructor
  filter_upwards [h.eqn, k.eqn] with r e e'
  rw [← Category.assoc, e, Category.assoc, e', Category.assoc]

theorem cancel_right (h : B.Eqv D s g) [Mono g] (k : A.Eqv D s (f ≫ g)) :
    A.Eqv B s f := by
  constructor
  filter_upwards [h.eqn, k.eqn] with r e e'
  rw [← cancel_mono g, Category.assoc, e', Category.assoc, Category.assoc, e]

theorem cancel_left (h : A.Eqv B s f) [Epi f] (k : A.Eqv D s (f ≫ g)) :
    B.Eqv D s g := by
  constructor
  filter_upwards [h.eqn, k.eqn] with r e e'
  rw [← cancel_epi f, ← Category.assoc, ← e, Category.assoc, e', Category.assoc]

theorem inv {e : X ≅ Y} (h : A.Eqv B s e.hom) : B.Eqv A s e.inv := by
  apply h.cancel_left
  rw [e.hom_inv_id]
  exact A.eqv_id _

end

theorem zero : A.Eqv B s 0 := ⟨Eventually.of_forall (by simp)⟩

theorem add {f' : X ⟶ Y} (h : A.Eqv B s f) (k : A.Eqv B s f') :
    A.Eqv B s (f+f') := by
  constructor
  filter_upwards [h.eqn, k.eqn] with r e e' using by simp [e, e']

theorem neg (h : A.Eqv B s f) : A.Eqv B s (-f) :=
  ⟨h.eqn.mono fun _ e => by simp [e]⟩

/-- Morphism restricting to these axes. -/
def hom (h : A.Eqv B s f) (a : A.Valid s) (b : B.Valid s) : a.obj ⟶ b.obj :=
  ⟨f, fun x => h.here x.property⟩

theorem valid_src (h : A.Eqv B s f) [Mono f] (b : B.Valid s) : A.Valid s := by
  constructor
  filter_upwards [Supports.scalars_iff.mp h.eqn, b.law] with t e l
  constructor
  · rw [← cancel_mono f, e _ (σ.R t).one_mem, l.one, Category.id_comp, Category.comp_id]
  · intro r q hr hq
    rw [← cancel_mono f, e _ ((σ.R t).add_mem hr hq), l.add hr hq]
    simp [e _ hr, e _ hq]
  · intro r q hr hq
    rw [← cancel_mono f, e _ ((σ.R t).mul_mem hr hq), l.mul hr hq, Category.assoc,
      e _ hr, ← Category.assoc, ← e _ hq, Category.assoc]

theorem valid_tgt (h : A.Eqv B s f) [Epi f] (a : A.Valid s) : B.Valid s := by
  constructor
  filter_upwards [Supports.scalars_iff.mp h.eqn, a.law] with t e l
  constructor
  · rw [← cancel_epi f, ← e _ (σ.R t).one_mem, l.one, Category.id_comp, Category.comp_id]
  · intro r q hr hq
    rw [← cancel_epi f, ← e _ ((σ.R t).add_mem hr hq), l.add hr hq]
    simp [e _ hr, e _ hq]
  · intro r q hr hq
    rw [← cancel_epi f, ← e _ ((σ.R t).mul_mem hr hq), l.mul hr hq, Category.assoc,
      e _ hr, ← Category.assoc, e _ hq, Category.assoc]

end Eqv

/-! ## Additive functors act -/

section

variable {C' : Type*} [Category* C'] [Preadditive C'] (F : C ⥤ C')

def map (A : Act σ X) (F : C ⥤ C') : Act σ (F.obj X) := ⟨fun r => F.map (A r)⟩

omit [Preadditive C] [Preadditive C'] in
theorem Eqv.map (h : A.Eqv B s f) : (A.map F).Eqv (B.map F) s (F.map f) := by
  constructor
  filter_upwards [h.eqn] with r e
  change F.map _ ≫ F.map _ = F.map _ ≫ F.map _
  rw [← F.map_comp, ← F.map_comp, e]

omit [Preadditive C] [Preadditive C'] in
theorem map_apply (r : R) : (A.map F) r = F.map (A r) := rfl

variable [F.Additive]

theorem Valid.map (h : A.Valid s) : (A.map F).Valid s := by
  constructor
  filter_upwards [h.law] with t l
  constructor
  · rw [map_apply, l.one, F.map_id]
  · intro r q hr hq
    simp [map_apply, l.add hr hq]
  · intro r q hr hq
    simp [map_apply, l.mul hr hq]

end

end Act

end BSD.P3.Global

end OAI.NumberTheory.BirchSwinnertonDyer
