import Mathlib.Data.Finset.Sort
import Mathlib.Logic.Equiv.Fin.Basic
import OAI.CategoryTheory.DG.SlotProjections

/-!
Colored terms admit substitution on disjoint supports. The resulting category of finite contexts has
projections onto subsets of variables.
-/

namespace OAI.CategoryTheory.DG

noncomputable section

open _root_.CategoryTheory Category Functor

universe v v' v'' u u' u''

open Function

@[ext] structure TermContext (C : Type u) where
  len : ℕ
  color : Fin len → C

namespace TermContext
variable {C : Type u}

abbrev Pos (x : TermContext C) := Fin x.len

def nil : TermContext C := ⟨0,Fin.elim0⟩

def cons (c : C) (x : TermContext C) : TermContext C :=
  ⟨x.len+1,Fin.cases c x.color⟩

end TermContext

scoped macro "ctx⟦" cs:term,* "⟧" : term => do
  cs.getElems.foldrM (fun a b => `(TermContext.cons $a $b)) (← `(TermContext.nil))

namespace TermContext
variable {C : Type u} {D : Type u'}

@[simps]
abbrev post (x : TermContext C) (f : C → D) : TermContext D := ⟨x.len, fun i => f (x.color i)⟩

@[simps]
abbrev pre (x : TermContext C) {m} (r : Fin m → x.Pos) : TermContext C :=
  ⟨m, fun i => x.color (r i)⟩

def etaFin {α : Sort v} : (n : ℕ) → (Fin n → α) → Fin n → α
  | 0, _ => Fin.elim0
  | n+1, f => Fin.cases (f 0) (etaFin n fun i => f i.succ)

theorem etaFin_eq {α : Sort v} (n : ℕ) (f : Fin n → α) : etaFin n f = f := by
  induction n with
  | zero => funext i; exact Fin.elim0 i
  | succ n ih => rw [etaFin, ih]; funext i; cases i using Fin.cases <;> simp

def pack (n : ℕ) (f : Fin n → C) : TermContext C :=
  ⟨n, etaFin n f⟩

def normalize (x : TermContext C) : TermContext C := pack x.len x.color

theorem pack_eq (n : ℕ) (f : Fin n → C) : pack n f = ⟨n,f⟩ := by
  rw [pack, etaFin_eq]

theorem normalize_eq (x : TermContext C) : x.normalize = x :=
  pack_eq _ _

theorem normalize_color (x : TermContext C) (i : x.Pos) : x.normalize.color i = x.color i :=
  congrFun (etaFin_eq _ _) i

end TermContext

def DisjointSupports {I : Type u} {J : Type v} (w : I → Set J) : Prop :=
  ∀ ⦃i i' j⦄, j ∈ w i → j ∈ w i' → i = i'

class SubstitutionSystem (C : Type u) where
  Term (x : TermContext C) (c : C) : Type v
  used {x : TermContext C} {c : C} (t : Term x c) : Set x.Pos
  var (x : TermContext C) (i : x.Pos) : Term x (x.color i)
  sub {x y : TermContext C} {c : C} (t : Term x c)
    (f : ∀ i, Term y (x.color i)) (hf : DisjointSupports fun i => used (f i)) : Term y c
  used_var (x : TermContext C) (i : x.Pos) : used (var x i) = {i}
  used_sub {x y : TermContext C} {c : C} (t : Term x c)
      (f : ∀ i, Term y (x.color i)) (hf) :
    used (sub t f hf) = {j | ∃ i ∈ used t, j ∈ used (f i)}
  var_sub {x y : TermContext C} (i : x.Pos) (f : ∀ i, Term y (x.color i)) (hf) :
    sub (var x i) f hf = f i
  sub_vars {x : TermContext C} {c : C} (t : Term x c) (h) :
    sub t (var x) h = t
  sub_sub {x y z : TermContext C} {c : C} (t : Term x c)
      (f : ∀ i, Term y (x.color i)) (hf)
      (g : ∀ i, Term z (y.color i)) (hg) (h) :
    sub (sub t f hf) g hg = sub t (fun i => sub (f i) g hg) h
  restrictSupport (x : TermContext C) {m} (r : Fin m → x.Pos) (hr : Injective r)
      (c : C) (t : Term x c) (ht : used t ⊆ Set.range r) (h) :
    ∃! t' : Term (x.pre r) c, sub t' (fun i => var x (r i)) h = t

attribute [simp] SubstitutionSystem.used_var SubstitutionSystem.used_sub SubstitutionSystem.var_sub SubstitutionSystem.sub_vars

variable {C : Type u} [SubstitutionSystem.{v} C]
open SubstitutionSystem

namespace TermContext

/-- Substitution tuples are arrows x → y. -/
@[ext] structure Hom (x y : TermContext C) where
  term (i : y.Pos) : Term x (y.color i)
  apart : DisjointSupports fun i => used (term i)

namespace Hom

def id (x : TermContext C) : Hom x x where
  term := var x
  apart := by simp [DisjointSupports]

variable {x y z : TermContext C}

def comp (f : Hom x y) (g : Hom y z) : Hom x z where
  term i := sub (g.term i) f.term f.apart
  apart := by
    intro i i' a hi hi'
    simp only [used_sub, Set.mem_ofPred] at hi hi'
    obtain ⟨b,hg,hf⟩ := hi
    obtain ⟨b',hg',hf'⟩ := hi'
    obtain rfl := f.apart hf hf'
    exact g.apart hg hg'

end Hom

instance : Category.{v} (TermContext C) where
  Hom := Hom
  id := Hom.id
  comp := Hom.comp
  id_comp _ := Hom.ext <| funext fun _ => sub_vars _ _
  comp_id _ := Hom.ext <| funext fun _ => var_sub _ _ _
  assoc _ _ _ := Hom.ext <| funext fun _ =>
    Eq.symm <| sub_sub _ _ _ _ _ _

variable {x y z : TermContext C}

@[simp]
theorem term_id (i : x.Pos) : (𝟙 x : x ⟶ x).term i = var x i := rfl

theorem term_comp (f : x ⟶ y) (g : y ⟶ z) (i : z.Pos) :
    (f ≫ g).term i = sub (g.term i) f.term f.apart := rfl

@[ext] theorem hom_ext {f g : x ⟶ y} (h : ∀ i, f.term i = g.term i) : f = g :=
  Hom.ext <| funext h

namespace Hom

open Classical in
def route (f : x ⟶ y) (a : x.Pos) : Option y.Pos :=
  if h : ∃ i, a ∈ used (f.term i) then some h.choose else none

theorem route_eq (f : x ⟶ y) (a : x.Pos) (i : y.Pos) :
    f.route a = some i ↔ a ∈ used (f.term i) := by
  unfold route
  split
  · next h =>
    cases Decidable.em (h.choose = i) with
    | inl e => subst i; exact iff_of_true rfl h.choose_spec
    | inr e =>
      simp only [Option.some.injEq]
      exact iff_of_false e (fun k => e (f.apart h.choose_spec k))
  · next h => exact iff_of_false (by simp) (fun k => h ⟨_,k⟩)

end Hom

@[implicit_reducible] private def hasSlots : HasSlots (TermContext C) where
  Slot := Pos
  slotMap := Hom.route
  slotMap_id _ := by simp [Hom.route_eq]
  slotMap_comp f g a := by
    ext i
    simp only [Option.bind_eq_some_iff, Hom.route_eq, term_comp, used_sub, Set.mem_ofPred]
    exact exists_congr fun _ => and_comm

def pick (x : TermContext C) {m} (r : Fin m → x.Pos) (hr : Injective r) :
    x ⟶ x.pre r where
  term i := var x (r i)
  apart := by
    intro i i' a
    simp only [used_var, Set.mem_singleton_iff]
    exact fun h k => hr (h.symm.trans k)

@[simp]
theorem pick_term {m} (r : Fin m → x.Pos) (hr : Injective r) (i) :
    (x.pick r hr).term i = var x (r i) := rfl

inductive Proj (x : TermContext C) : {y : TermContext C} → (x ⟶ y) → Prop
  | mk {m} (r : Fin m → x.Pos) (hr : StrictMono r) : Proj x (x.pick r hr.injective)

section
attribute [local instance] hasSlots

private theorem slotMap_pick {m} (r : Fin m → x.Pos) (hr : Injective r)
    (a : x.Pos) (i : Fin m) : slotMap (x.pick r hr) a = some i ↔ a = r i :=
  (Hom.route_eq _ _ _).trans (by simp)

set_option backward.isDefEq.respectTransparency false in
private theorem live_pick {m} (r : Fin m → x.Pos) (hr : Injective r) :
    live (x.pick r hr) = Set.range r := by
  ext a
  change (∃ i : Fin m, slotMap (x.pick r hr) a = some i) ↔ ∃ i : Fin m, r i = a
  simp_rw [slotMap_pick, eq_comm]

private theorem factor_pick (f : x ⟶ y) {m} (r : Fin m → x.Pos)
    (hr : Injective r) (hs : live f ⊆ Set.range r) :
    ∃! g : x.pre r ⟶ y, x.pick r hr ≫ g = f := by
  have each (i : y.Pos) : ∃! t : Term (x.pre r) (y.color i),
      sub t (x.pick r hr).term (x.pick r hr).apart = f.term i :=
    restrictSupport x r hr _ _ (fun a h => hs ⟨i,(Hom.route_eq f a i).mpr h⟩) _
  choose t ht using fun i => (each i).exists
  have apart : DisjointSupports (fun i => used (t i)) := by
    intro i i' j hi hi'
    apply f.apart (j := r j)
    · beta_reduce
      rw [← ht i]
      simp only [used_sub, pick_term, used_var, Set.mem_singleton_iff, Set.mem_ofPred]
      exact ⟨j, hi, rfl⟩
    · beta_reduce
      rw [← ht i']
      simp only [used_sub, pick_term, used_var, Set.mem_singleton_iff, Set.mem_ofPred]
      exact ⟨j, hi', rfl⟩
  refine ⟨⟨t,apart⟩, hom_ext ht, fun g hg => hom_ext fun i => ?_⟩
  exact (each i).unique (congrArg (fun m => m.term i) hg) (ht i)

private theorem pick_epi {m} (r : Fin m → x.Pos) (hr : Injective r) :
    Epi (x.pick r hr) := by
  constructor
  intro w f g h
  refine (factor_pick _ r hr ?_).unique h rfl
  rintro a ⟨i,hi⟩
  rw [slotMap_comp, Option.bind_eq_some_iff] at hi
  obtain ⟨j,hj,-⟩ := hi
  exact ⟨j, ((slotMap_pick ..).mp hj).symm⟩

omit [SubstitutionSystem C] in
private theorem enumerate_slots (x : TermContext C) (s : Set x.Pos) :
    ∃ (m : ℕ) (r : Fin m → x.Pos), StrictMono r ∧ Set.range r = s := by
  classical
  exact ⟨_,_,(s.toFinset.orderEmbOfFin rfl).strictMono, by simp⟩

private theorem factor_active (f : x ⟶ y) :
    ∃ (z : TermContext C) (p : x ⟶ z) (g : z ⟶ y), Proj x p ∧ Active g ∧ p ≫ g = f := by
  obtain ⟨m,r,hr,hs⟩ := enumerate_slots x (live f)
  obtain ⟨g,hg⟩ := (factor_pick f r hr.injective (by erw [hs])).exists
  refine ⟨_,_,g,.mk r hr, ?_,hg⟩
  intro i
  have : r i ∈ live f := hs ▸ ⟨i,rfl⟩
  obtain ⟨j,hj⟩ := this
  erw [← hg, slotMap_comp, (slotMap_pick _ _ _ i).mpr rfl] at hj
  exact ⟨j,hj⟩

theorem pick_comp_pick {m n} (r : Fin m → x.Pos) (s : Fin n → Fin m)
    (hr : Injective r) (hs : Injective s) :
    x.pick r hr ≫ (x.pre r).pick s hs = x.pick (r ∘ s) (hr.comp hs) :=
  hom_ext fun i => @var_sub _ _ (x.pre r) x (s i) _ (x.pick r hr).apart

instance : HasProjections (TermContext C) where
  toHasSlots := hasSlots
  Projects x _ := Proj x
  proj_mult := {
    id_mem := fun _ => Proj.mk id strictMono_id
    comp_mem := by
      rintro _ _ _ _ _ ⟨r,hr⟩ ⟨s,hs⟩
      rw [pick_comp_pick]
      exact Proj.mk _ (hr.comp hs)
  }
  proj_inert := by
    rintro _ _ _ ⟨r,hr⟩ i
    exact ⟨r i, (slotMap_pick ..).mpr rfl, fun _ h => (slotMap_pick ..).mp h⟩
  proj_exists := by
    intro x s
    obtain ⟨_,r,hr,e⟩ := enumerate_slots x s
    exact ⟨_,_, Proj.mk r hr, (live_pick ..).trans e⟩
  proj_unique := by
    rintro x _ _ _ _ @⟨m,r,hr⟩ @⟨n,s,hs⟩ h
    rw [live_pick, live_pick] at h
    have e : m = n := by
      simpa using Fintype.card_congr
        ((Equiv.ofInjective r hr.injective).trans <|
          (Equiv.subtypeEquivRight (Set.ext_iff.mp h)).trans (Equiv.ofInjective s hs.injective).symm)
    subst n
    cases (hr.range_inj_of_wellFoundedLT hs).mp h
    exact ⟨rfl,comp_id _⟩
  proj_epi := by
    rintro _ _ _ ⟨_,_⟩
    exact pick_epi _ _
  factor := factor_active

end

theorem projects_pick {m} (r : Fin m → x.Pos) (hr : StrictMono r) :
    Projects (x.pick r hr.injective) := Proj.mk _ hr

theorem pick_live {m} (r : Fin m → x.Pos) (hr : Injective r) :
    live (x.pick r hr) = Set.range r := live_pick _ _

theorem slotMap_some_iff (f : x ⟶ y) (a : x.Pos) (i : y.Pos) :
    slotMap f a = some i ↔ a ∈ used (f.term i) :=
  Hom.route_eq _ _ _

theorem active_iff (f : x ⟶ y) :
    Active f ↔ ∀ a, ∃ i, a ∈ used (f.term i) :=
  forall_congr' fun _ => exists_congr fun _ => slotMap_some_iff _ _ _

def asVar (x : TermContext C) (i : x.Pos) (c : C) (h : x.color i = c) : Term x c :=
  h ▸ var x i

@[simp] theorem used_asVar (i : x.Pos) (c : C) (h : x.color i = c) :
    used (x.asVar i c h) = {i} := by
  subst c
  exact used_var _ _

def select (x y : TermContext C) (r : y.Pos → x.Pos) (hr : Injective r)
    (hc : ∀ i, x.color (r i) = y.color i) : x ⟶ y where
  term i := x.asVar (r i) _ (hc i)
  apart := by
    intro i i' a
    simp only [used_asVar, Set.mem_singleton_iff]
    exact fun h k => hr (h.symm.trans k)

theorem projects_select (r : y.Pos → x.Pos) (hr : StrictMono r)
    (hc : ∀ i, x.color (r i) = y.color i) :
    Projects (x.select y r hr.injective hc) := by
  rcases y with ⟨m,g⟩
  change Fin m → x.Pos at r
  change StrictMono r at hr
  change ∀ i, x.color (r i) = g i at hc
  have e : (fun i => x.color (r i)) = g := funext hc
  subst g
  exact projects_pick r hr

set_option backward.isDefEq.respectTransparency false in
theorem select_live (r : y.Pos → x.Pos) (hr : Injective r)
    (hc : ∀ i, x.color (r i) = y.color i) :
    live (x.select y r hr hc) = Set.range r := by
  ext a
  apply exists_congr
  intro i
  erw [slotMap_some_iff]
  change a ∈ used (x.asVar (r i) _ (hc i)) ↔ _
  simp [eq_comm]

variable {n : ℕ}

private theorem select_id_aux (f g : Fin n → C) (hc : ∀ i, f i = g i)
    (e : (⟨n,f⟩ : TermContext C) = ⟨n,g⟩) :
    select ⟨n,f⟩ ⟨n,g⟩ id injective_id hc = eqToHom e := by
  cases e
  rfl

def toNormalized (x : TermContext C) : x ⟶ x.normalize :=
  x.select x.normalize id injective_id fun i => (x.normalize_color i).symm

def fromNormalized (x : TermContext C) : x.normalize ⟶ x :=
  x.normalize.select x id injective_id x.normalize_color

theorem toNormalized_eq (x : TermContext C) : x.toNormalized = eqToHom x.normalize_eq.symm :=
  select_id_aux x.color _ _ _

theorem fromNormalized_eq (x : TermContext C) : x.fromNormalized = eqToHom x.normalize_eq :=
  select_id_aux _ x.color _ _

/-- Context normalization functor. -/
@[simps]
def normalization : TermContext C ⥤ TermContext C where
  obj := normalize
  map f := fromNormalized _ ≫ f ≫ toNormalized _
  map_id := by simp [fromNormalized_eq, toNormalized_eq]
  map_comp := by simp [fromNormalized_eq, toNormalized_eq]

theorem normalization_eq_id : (normalization : TermContext C ⥤ _) = 𝟭 _ := by
  refine CategoryTheory.Functor.ext normalize_eq ?_
  intros; simp [fromNormalized_eq, toNormalized_eq]; rfl

theorem normalization_preservesSlots : PreservesSlots (normalization : TermContext C ⥤ _) := by rw [normalization_eq_id]; exact PreservesSlots.id _

end TermContext

variable {D : Type u'} [SubstitutionSystem.{v'} D]

structure SubstitutionMap (p : C → D) where
  term {x : TermContext C} {c : C} : Term x c → Term (x.post p) (p c)
  support {x : TermContext C} {c : C} (t : Term x c) :
    used (term t) = used t
  variable_eq (x : TermContext C) (i : x.Pos) : term (var x i) = var (x.post p) i
  substitution {x y : TermContext C} {c : C} (t : Term x c)
      (f : ∀ i, Term y (x.color i)) (hf) (h) :
    term (sub t f hf) = sub (term t) (fun i => term (f i)) h

namespace SubstitutionMap
variable {p : C → D} (r : SubstitutionMap p)

def arrow {x y : TermContext C} (f : x ⟶ y) : x.post p ⟶ y.post p where
  term i := r.term (f.term i)
  apart := by simpa only [r.support] using f.apart

def raw : TermContext C ⥤ TermContext D where
  obj x := x.post p
  map := r.arrow
  map_id x := TermContext.hom_ext fun i => r.variable_eq x i
  map_comp f g := TermContext.hom_ext fun i =>
    r.substitution (g.term i) f.term f.apart (r.arrow f).apart

theorem slotMap_raw {x y : TermContext C} (f : x ⟶ y) (a : x.Pos) :
    slotMap (r.raw.map f) a = slotMap f a := by
  ext i
  erw [TermContext.slotMap_some_iff, TermContext.slotMap_some_iff]
  exact Set.ext_iff.mp (r.support (f.term i)) a

theorem live_raw {x y : TermContext C} (f : x ⟶ y) :
    live (r.raw.map f) = live f :=
  Set.ext fun _ => exists_congr fun _ => by erw [r.slotMap_raw];rfl

theorem projects_raw {x y : TermContext C} (f : x ⟶ y) (hf : Projects f) :
    Projects (r.raw.map f) := by
  rcases hf with ⟨s,hs⟩
  have h : r.raw.map (x.pick s hs.injective) =
      (x.post p).pick s hs.injective :=
    TermContext.hom_ext fun i => r.variable_eq x (s i)
  rw [h]
  exact TermContext.projects_pick (x := x.post p) s hs

theorem preservesSlots_raw : PreservesSlots r.raw where
  blank _ e := e
  projects h := r.projects_raw _ h
  active h := by
    intro a
    obtain ⟨i,hi⟩ := h a
    exact ⟨i,(r.slotMap_raw _ _).trans hi⟩
  cuts c := by
    exact ⟨r.projects_raw _ c.fst, r.projects_raw _ c.snd, by rw [r.live_raw, r.live_raw]; exact c.compl⟩
  slots := ⟨fun x => Equiv.refl _, by
    intro x y f s
    change slotMap (r.raw.map f) s = (slotMap f s).map id
    rw [Option.map_id_fun]
    exact r.slotMap_raw _ _⟩

/-- Induced functor computing on literal contexts. -/
def functor : TermContext C ⥤ TermContext D := r.raw ⋙ TermContext.normalization

theorem preservesSlots : PreservesSlots r.functor :=
  r.preservesSlots_raw.comp TermContext.normalization_preservesSlots

end SubstitutionMap

end

end OAI.CategoryTheory.DG

namespace OAI.CategoryTheory.DG.TermContext

noncomputable section

open Function
universe u v

namespace Blocks

def total : {m : ℕ} → (Fin m → ℕ) → ℕ
 | 0, _ => 0
 | _+1, n => n 0 + total (fun i => n i.succ)

def split {m : ℕ} (n : Fin (m+1) → ℕ) :
    ((i : Fin (m+1)) × Fin (n i)) ≃ (Fin (n 0) ⊕ ((i : Fin m) × Fin (n i.succ))) where
  toFun x := Fin.cases (motive := fun i => Fin (n i) → _)
    Sum.inl (fun i j => Sum.inr ⟨i,j⟩) x.1 x.2
  invFun := Sum.elim (fun j => ⟨0,j⟩) (fun x => ⟨x.1.succ,x.2⟩)
  left_inv := by rintro ⟨i,j⟩; cases i using Fin.cases <;> rfl
  right_inv := by rintro (_|_) <;> rfl

def equiv : {m : ℕ} → (n : Fin m → ℕ) →
    ((i : Fin m) × Fin (n i)) ≃ Fin (total n)
  | 0, _ => ⟨fun x => x.1.elim0, Fin.elim0, fun x => x.1.elim0, fun i => Fin.elim0 i⟩
  | _+1,n => (split n).trans (((Equiv.refl _).sumCongr (equiv _)).trans finSumFinEquiv)

variable {m : ℕ} (n : Fin m → ℕ)

theorem lt (i i' : Fin m) (h : i < i') (j j') :
    equiv n ⟨i,j⟩ < equiv n ⟨i',j'⟩ := by
  induction m with
  | zero => exact i.elim0
  | succ m ih =>
    cases i' using Fin.cases
    · exact absurd h (Nat.not_lt_zero _)
    · rename_i i'
      cases i using Fin.cases
      · change j.val < n 0 + (equiv (fun i => n i.succ) ⟨i',j'⟩).val
        omega
      · exact Nat.add_lt_add_left (ih (fun i => n i.succ) _ _ (by simpa using h) j j') (n 0)

theorem mono (i : Fin m) :
    StrictMono (fun j => equiv n ⟨i,j⟩) := by
  intro j j' h
  induction m with
  | zero => exact i.elim0
  | succ m ih =>
    cases i using Fin.cases
    · exact h
    · exact Nat.add_lt_add_left (ih (fun i => n i.succ) _ h) (n 0)

end Blocks

variable {C : Type u} {D : Type v}

def blocks (x : TermContext C) (p : C → TermContext D) : TermContext D :=
  pack _ fun k =>
    let ij := (Blocks.equiv (fun i => (p (x.color i)).len)).symm k
    (p (x.color ij.1)).color ij.2

variable (x : TermContext C) (p : C → TermContext D)

def blocksEquiv :
    ((i : x.Pos) × (p (x.color i)).Pos) ≃ (x.blocks p).Pos :=
  Blocks.equiv _

theorem color_blocks (k : (x.blocks p).Pos) :
    (x.blocks p).color k =
      (p (x.color (((x.blocksEquiv p).symm k).fst))).color (((x.blocksEquiv p).symm k).snd) :=
  congrFun (etaFin_eq _ _) _

theorem color_block (i : x.Pos) (j : (p (x.color i)).Pos) :
    (x.blocks p).color (x.blocksEquiv p ⟨i,j⟩) = (p (x.color i)).color j := by
  rw [x.color_blocks, Equiv.symm_apply_apply]

variable {m : ℕ} (r : Fin m → x.Pos)

/-- Reindexing slots of blocks. -/
def blocksPre (k : ((x.pre r).blocks p).Pos) : (x.blocks p).Pos :=
  let ij := ((x.pre r).blocksEquiv p).symm k
  x.blocksEquiv p ⟨r ij.1, ij.2⟩

theorem blocksPre_equiv (i j) :
    x.blocksPre p r ((x.pre r).blocksEquiv p ⟨i,j⟩) =
      x.blocksEquiv p ⟨r i,j⟩ := by rw [blocksPre, Equiv.symm_apply_apply]

theorem blocksPre_color (k) :
    (x.blocks p).color (x.blocksPre p r k) = ((x.pre r).blocks p).color k := by
  rw [(x.pre r).color_blocks]
  exact x.color_block p _ _

theorem blocksPre_strict (h : StrictMono r) :
    StrictMono (x.blocksPre p r) := by
  intro k k' lt
  obtain ⟨⟨i,j⟩, rfl⟩ := ((x.pre r).blocksEquiv p).surjective k
  obtain ⟨⟨i',j'⟩, rfl⟩ := ((x.pre r).blocksEquiv p).surjective k'
  rw [blocksPre_equiv, blocksPre_equiv]
  unfold blocksEquiv at lt ⊢
  rcases lt_trichotomy i i' with l|rfl|g
  · exact Blocks.lt _ _ _ (h l) _ _
  · apply Blocks.mono
    exact (Blocks.mono _ _).lt_iff_lt.mp lt
  · exact absurd lt (not_lt_of_ge (Blocks.lt _ _ _ g _ _).le)

end

end OAI.CategoryTheory.DG.TermContext

namespace OAI.CategoryTheory.DG.SubstitutionMap

noncomputable section

open _root_.CategoryTheory

variable {A B C : Type*} [SubstitutionSystem A] [SubstitutionSystem B] [SubstitutionSystem C]
variable {p : A → B} {q : B → C}

def follow (r : SubstitutionMap p) (s : SubstitutionMap q) : SubstitutionMap (q ∘ p) where
  term t := s.term (r.term t)
  support t := (s.support (r.term t)).trans (r.support t)
  variable_eq x i := (congrArg s.term (r.variable_eq x i)).trans
    (s.variable_eq (x.post p) i)
  substitution {x y _} t f hf h :=
    let u : y ⟶ x := ⟨f,hf⟩
    (congrArg s.term (r.substitution t f hf (r.arrow u).apart)).trans
      (s.substitution (r.term t) (r.arrow u).term (r.arrow u).apart h)

lemma follow_raw (r : SubstitutionMap p) (s : SubstitutionMap q) :
    (r.follow s).raw = r.raw ⋙ s.raw := rfl

lemma follow_functor (r : SubstitutionMap p) (s : SubstitutionMap q) :
    (r.follow s).functor = r.functor ⋙ s.functor := by
  unfold functor
  rw [follow_raw,TermContext.normalization_eq_id,TermContext.normalization_eq_id]
  rfl

end

end OAI.CategoryTheory.DG.SubstitutionMap
