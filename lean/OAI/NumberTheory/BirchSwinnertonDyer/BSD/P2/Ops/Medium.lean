module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.Roof
public import OAI.NumberTheory.BirchSwinnertonDyer.FMSubobject
public import Mathlib.Algebra.Module.Rat
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Ops.Board
public import Mathlib.CategoryTheory.Linear.Basic
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.InfBasic


@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Ops

open _root_.CategoryTheory CategoryTheory BSD.SharedCat FM
open scoped ENNReal

variable {C : Type} [SmallCategory C] [Abelian C]

/-- Monic chart for a subspace in an FM module. -/
structure CellChart {C : Type} [SmallCategory C] [Abelian C]
    (M : Type) [AddCommGroup M] [Module (R C) M] where
  obj : C
  inc : El obj →ₗ[R C] M
  inj : Function.Injective inc

namespace CellChart

variable {M : Type} [AddCommGroup M] [Module (R C) M]
  (q : CellChart (C:=C) M)

abbrev space (q : CellChart (C:=C) M) : Submodule (R C) M := q.inc.range

lemma lifts {X : C} (f : El X →ₗ[R C] M) (h : ∀ x, f x ∈ q.space) :
    ∃ g : X ⟶ q.obj, ∀ x, q.inc (ap g x) = f x := by
  let e := LinearEquiv.ofInjective q.inc q.inj
  refine ⟨ofEl (e.symm.toLinearMap.comp (f.codRestrict q.space h)), fun x => ?_⟩
  rw [ap_ofEl]
  exact congrArg Subtype.val (e.apply_symm_apply _)

def cut (S : Subobject q.obj) : CellChart (C:=C) M where
  obj := S
  inc := q.inc.comp (ap S.arrow)
  inj := q.inj.comp (injective_ap _)

lemma mem_cut (S : Subobject q.obj) (x) :
    x ∈ (q.cut S).space ↔ ∃ y, y ∈ S ∧ q.inc y = x :=
  ⟨fun ⟨y,h⟩ => ⟨_,⟨y,rfl⟩,h⟩, by rintro ⟨_,⟨z,rfl⟩,h⟩; exact ⟨z,h⟩⟩


lemma cut_space (S) :
    (q.cut S).space = (submodule S).map q.inc :=
  Submodule.ext (fun x => q.mem_cut S x)

lemma cut_le (S) : (q.cut S).space ≤ q.space :=
  fun _ h => let ⟨_,_,e⟩ := (q.mem_cut ..).mp h; ⟨_,e⟩

lemma cut_bot : (q.cut ⊥).space = ⊥ := by rw [cut_space,submodule_bot,Submodule.map_bot]

lemma cut_sup (S T) :
    (q.cut (S ⊔ T)).space = (q.cut S).space ⊔ (q.cut T).space := by
  rw [cut_space,cut_space,cut_space,submodule_sup,Submodule.map_sup]

lemma cut_inf (S T) :
    (q.cut (S ⊓ T)).space = (q.cut S).space ⊓ (q.cut T).space := by
  rw [cut_space,cut_space,cut_space,submodule_inf,Submodule.map_inf _ q.inj]

open Limits

lemma cut_of_range {X : C} (f : El X →ₗ[R C] M) (h : f.range ≤ q.space) :
    ∃ S, (q.cut S).space = f.range := by
  obtain ⟨g,e⟩ := q.lifts f (fun x => h ⟨x,rfl⟩)
  refine ⟨imageSubobject g, Submodule.ext fun x => ?_⟩
  rw [mem_cut]
  simp only [mem_imageSubobject]
  exact ⟨by rintro ⟨_,⟨y,rfl⟩,rfl⟩; exact ⟨y,(e y).symm⟩, by rintro ⟨y,rfl⟩; exact ⟨_,⟨y,rfl⟩,e y⟩⟩

variable [LengthInf C]


lemma range_bounds {X : C} (f : El X →ₗ[R C] M) (h : f.range ≤ q.space) :
    (Function.Injective f → elen X ≤ elen q.obj) ∧
    (q.space ≤ f.range → elen q.obj ≤ elen X) := by
  obtain ⟨g,e⟩ := q.lifts f (fun x => h ⟨x,rfl⟩)
  constructor
  · intro hj
    have : Mono g := (FM.mono_iff_injective _).mpr fun x y he => hj (by rw [← e, ← e, he])
    exact elen_le_of_mono g
  · intro he
    have : Epi g := (FM.epi_iff_surjective _).mpr fun y =>
      let ⟨x,hx⟩ := he ⟨y,rfl⟩
      ⟨x,q.inj ((e x).trans hx)⟩
    exact elen_le_of_epi g

end CellChart

variable [LengthInf C]

/-- An FM-module exhausted by charts from finite-length objects. -/
structure Medium (C : Type) [SmallCategory C] [Abelian C] [LengthInf C] where
  M : Type
  [add : AddCommGroup M]
  [mod : Module (R C) M]
  [rat : Module ℚ M]
  stages : Set (CellChart (C:=C) M)
  fin : ∀ p ∈ stages, elen p.obj ≠ ∞
  cover : ∀ x : M, ∃ p ∈ stages, x ∈ p.space
  upper : ∀ p ∈ stages, ∀ q ∈ stages, ∃ r ∈ stages, p.space ≤ r.space ∧ q.space ≤ r.space

attribute [instance] Medium.add Medium.mod Medium.rat
namespace Medium

variable (m : Medium C)

abbrev Chart := CellChart (C:=C) m.M

structure Patch where
  space : Submodule (R C) m.M
  represented : ∃ p : m.Chart, p.space = space
  bounded : ∃ p ∈ m.stages, space ≤ p.space


namespace Patch
variable {m} (P Q : m.Patch)

lemma ext_space {P Q : m.Patch} (h : P.space = Q.space) : P = Q := by
  cases P; cases Q; congr

def chart : m.Chart := P.represented.choose

@[simp] lemma chart_space : P.chart.space = P.space := P.represented.choose_spec

instance : Membership m.M m.Patch := ⟨fun P x => x ∈ P.space⟩

instance : PartialOrder m.Patch := PartialOrder.lift space (fun _ _ => ext_space)

lemma space_le_space {P Q : m.Patch} : P.space ≤ Q.space ↔ P ≤ Q := Iff.rfl
lemma le_iff_mem {P Q : m.Patch} : P ≤ Q ↔ ∀ ⦃x : m.M⦄, x ∈ P → x ∈ Q := Iff.rfl
@[ext]
lemma ext {P Q : m.Patch} (h : ∀ x : m.M, x ∈ P ↔ x ∈ Q) : P = Q :=
  ext_space (Submodule.ext h)

lemma mem_space (x) : x ∈ P.space ↔ x ∈ P := Iff.rfl

@[simp] lemma zero_mem : (0:m.M) ∈ P := P.space.zero_mem
lemma add_mem {x y : m.M} (hx : x ∈ P) (hy : y ∈ P) : x+y ∈ P := P.space.add_mem hx hy
lemma neg_mem {x : m.M} (hx : x ∈ P) : -x ∈ P := P.space.neg_mem hx
lemma sum_mem {ι : Type*} {s : Finset ι} {x : ι → m.M} (hx : ∀ i ∈ s, x i ∈ P) :
    ∑ i ∈ s, x i ∈ P := P.space.sum_mem hx


lemma chart_mem (x) : P.chart.inc x ∈ P :=
  (P.mem_space _).mp (by rw [← P.chart_space]; exact ⟨x,rfl⟩)

lemma cut_present (q : m.Chart) (h : P.space ≤ q.space) :
    ∃ S, (q.cut S).space = P.space := by
  obtain ⟨p,hp⟩ := P.represented
  rw [← hp]
  exact q.cut_of_range p.inc (le_trans hp.le h)

lemma joint : ∃ q ∈ m.stages, ∃ S T,
    (q.cut S).space = P.space ∧ (q.cut T).space = Q.space := by
  obtain ⟨a,ha,ha'⟩ := P.bounded
  obtain ⟨b,hb,hb'⟩ := Q.bounded
  obtain ⟨q,hq,h1,h2⟩ := m.upper _ ha _ hb
  obtain ⟨S,hS⟩ := P.cut_present q (ha'.trans h1)
  obtain ⟨T,hT⟩ := Q.cut_present q (hb'.trans h2)
  exact ⟨q,hq,S,T,hS,hT⟩

instance : OrderBot m.Patch where
  bot := ⟨⊥, by
    obtain ⟨q,_,_⟩ := m.cover 0
    exact ⟨q.cut ⊥, q.cut_bot⟩, by
    obtain ⟨q,hq,_⟩ := m.cover 0
    exact ⟨q,hq,bot_le⟩⟩
  bot_le _ := show ⊥ ≤ space _ from bot_le


instance : Max m.Patch :=
  ⟨fun P Q => ⟨P.space ⊔ Q.space, by
    obtain ⟨q,_,S,T,hs,ht⟩ := P.joint Q
    rw [← hs, ← ht, ← q.cut_sup]
    exact ⟨_,rfl⟩, by
    obtain ⟨q,hq,S,T,hs,ht⟩ := P.joint Q
    rw [← hs, ← ht, ← q.cut_sup]
    exact ⟨q,hq,q.cut_le _⟩⟩⟩

instance : Min m.Patch :=
  ⟨fun P Q => ⟨P.space ⊓ Q.space, by
    obtain ⟨q,_,S,T,hs,ht⟩ := P.joint Q
    rw [← hs, ← ht, ← q.cut_inf]
    exact ⟨_,rfl⟩, by
    obtain ⟨q,hq,S,T,hs,ht⟩ := P.joint Q
    rw [← hs, ← ht, ← q.cut_inf]
    exact ⟨q,hq,q.cut_le _⟩⟩⟩

instance : Lattice m.Patch :=
  Function.Injective.lattice space (fun _ _ => ext_space) Iff.rfl Iff.rfl (fun _ _ => rfl) (fun _ _ => rfl)

@[simp] lemma space_bot : (⊥ : m.Patch).space = ⊥ := rfl
@[simp] lemma space_inf : (P ⊓ Q).space = P.space ⊓ Q.space := rfl
@[simp] lemma space_sup : (P ⊔ Q).space = P.space ⊔ Q.space := rfl

@[simp] lemma mem_bot (x : m.M) : x ∈ (⊥ : m.Patch) ↔ x = 0 := Iff.rfl
@[simp] lemma mem_inf (x : m.M) : x ∈ P ⊓ Q ↔ x ∈ P ∧ x ∈ Q := Iff.rfl
@[simp] lemma mem_sup (x : m.M) : x ∈ P ⊔ Q ↔ ∃ y ∈ P, ∃ z ∈ Q, y+z=x :=
  Submodule.mem_sup


lemma mem_finset_sup {ι : Type*} (s : Finset ι) (p : ι → m.Patch) (x : m.M) :
    x ∈ s.sup p ↔ ∃ y : ι → m.M, (∀ i ∈ s, y i ∈ p i) ∧ ∑ i ∈ s, y i = x := by
  constructor
  · classical
    induction s using Finset.induction_on generalizing x with
    | empty =>
      simp only [Finset.sup_empty, mem_bot, Finset.sum_empty]
      rintro rfl; exact ⟨0,by simp,rfl⟩
    | @insert i s hi ih =>
      rw [Finset.sup_insert,mem_sup]
      rintro ⟨a,ha,b,hb,rfl⟩
      obtain ⟨y,hy,rfl⟩ := ih _ hb
      refine ⟨Function.update y i a, fun j hj => ?_, ?_⟩
      · rcases Finset.mem_insert.mp hj with rfl|h
        · simpa using ha
        · simpa [ne_of_mem_of_not_mem h hi] using hy _ h
      · rw [Finset.sum_insert hi, Function.update_self]
        exact congrArg _ (Finset.sum_congr rfl fun j hj => by rw [Function.update_of_ne (ne_of_mem_of_not_mem hj hi)])
  · rintro ⟨y,h,rfl⟩
    exact sum_mem _ fun i hi => le_iff_mem.mp (Finset.le_sup hi) (h i hi)

def size : ℝ := (elen P.chart.obj).toReal

lemma fin : elen P.chart.obj ≠ ∞ := by
  obtain ⟨q,hq,hle⟩ := P.bounded
  rw [← P.chart_space] at hle
  exact ne_top_of_le_ne_top (m.fin _ hq) ((q.range_bounds _ hle).1 P.chart.inj)



lemma size_of_chart {q : m.Chart} (h : q.space = P.space) : P.size = (elen q.obj).toReal := by
  have he := h.trans P.chart_space.symm
  have b := P.chart.range_bounds _ he.le
  rw [size, le_antisymm (b.1 q.inj) (b.2 he.ge)]

lemma size_of_cut {q : m.Chart} {S} (h : (q.cut S).space = P.space) : P.size = rsize S :=
  P.size_of_chart h

@[simp] lemma size_bot : (⊥ : m.Patch).size = 0 := by
  obtain ⟨q,_,_⟩ := m.cover 0
  rw [size_of_cut _ q.cut_bot, rsize_bot]

lemma valuation : (P ⊓ Q).size + (P ⊔ Q).size = P.size + Q.size := by
  obtain ⟨q,hq,S,T,hs,ht⟩ := P.joint Q
  have hin : (q.cut (S ⊓ T)).space = (P ⊓ Q).space := by rw [q.cut_inf,hs,ht,space_inf]
  have hun : (q.cut (S ⊔ T)).space = (P ⊔ Q).space := by rw [q.cut_sup,hs,ht,space_sup]
  rw [size_of_cut _ hs, size_of_cut _ ht, size_of_cut _ hin, size_of_cut _ hun]
  exact rsize_modular (esize_ne_top _ (m.fin _ hq)) (esize_ne_top _ (m.fin _ hq))

lemma size_strictMono : StrictMono (fun P : m.Patch => P.size) := by
  intro P Q h
  obtain ⟨q,hq,S,T,hs,ht⟩ := P.joint Q
  dsimp only
  rw [size_of_cut _ hs, size_of_cut _ ht]
  refine rsize_lt ?_ (esize_ne_top _ (m.fin _ hq))

  change P.space < Q.space at h
  rw [← hs, ← ht, q.cut_space, q.cut_space, Submodule.map_lt_map_iff_of_injective q.inj,
    lt_iff_le_not_ge] at h
  rw [lt_iff_le_not_ge,FM.le_iff,FM.le_iff]
  exact h

end Patch

/-- FM-linear operators. -/
abbrev Op := Module.End (R C) m.M

/-- Operators that send patches into patches. -/
def Controlled (f : m.Op) : Prop :=
  ∀ P : m.Patch, ∃ Q : m.Patch, ∀ ⦃x : m.M⦄, x ∈ P → f x ∈ Q

lemma ctrl_chart {f : m.Op} (hf : m.Controlled f) (P : m.Patch) :
    ∃ Q : m.Patch, Q.space = P.space.map f := by
  obtain ⟨Q,hQ⟩ := hf P
  have hl : (f.comp P.chart.inc).range ≤ Q.chart.space := by
    rw [Q.chart_space]
    rintro _ ⟨x,rfl⟩
    exact hQ (P.chart_mem x)
  obtain ⟨S,hs⟩ := Q.chart.cut_of_range _ hl
  refine ⟨⟨_,⟨_,hs⟩,?_⟩, ?_⟩
  · rw [Q.chart_space] at hl
    obtain ⟨r,hr,hqr⟩ := Q.bounded
    exact ⟨r,hr,hl.trans hqr⟩
  · rw [← P.chart_space]
    exact LinearMap.range_comp _ _

namespace Controlled
variable {m} {f : m.Op} (hf : m.Controlled f) (P : m.Patch)

def image (hf : m.Controlled f) (P : m.Patch) := (m.ctrl_chart hf P).choose


@[simp] lemma space_image : (hf.image P).space = P.space.map f := (m.ctrl_chart hf P).choose_spec

lemma mem_image (x) : x ∈ hf.image P ↔ ∃ y ∈ P, f y = x := by
  rw [← Patch.mem_space, space_image]
  exact Iff.rfl

lemma image_size :
    (hf.image P).size ≤ P.size ∧
      (Function.Injective f → P.size ≤ (hf.image P).size) := by
  have he : (f.comp P.chart.inc).range = (hf.image P).chart.space := by
    rw [Patch.chart_space,space_image, ← P.chart_space]
    exact LinearMap.range_comp _ _
  have hr := (hf.image P).chart.range_bounds _ he.le
  exact ⟨ENNReal.toReal_mono P.fin (hr.2 he.ge),
    fun hj => ENNReal.toReal_mono (hf.image P).fin (hr.1 (hj.comp P.chart.inj))⟩

end Controlled

instance : Algebra ℚ m.Op :=
  Algebra.ofModule (fun _ _ _ => LinearMap.ext fun _ => rfl)
    fun r f g => LinearMap.ext fun x => (map_rat_smul f r (g x))

lemma algebraMap_apply (a : ℚ) (x) : algebraMap ℚ m.Op a x = a • x := rfl


section Gauge

variable {A : Type} [Ring A] (e : A →+* m.Op) (h : ∀ a, m.Controlled (e a))

/-- The board gauge on the lattice of patches. -/
def gauge (h : ∀ a, m.Controlled (e a)) : Gauge A m.Patch where
  fin _ := True
  size := Patch.size
  fin_bot := trivial
  fin_down _ _ := trivial
  fin_sup _ _ := trivial
  size_bot := Patch.size_bot
  size_lt he _ := Patch.size_strictMono he
  valuation _ _ := Patch.valuation _ _
  push a := (h a).image
  push_zero P := Patch.ext_space (by simp)
  push_one P := Patch.ext_space (by simp; exact Submodule.map_id _)
  push_sup a P Q := Patch.ext_space (by simp)
  push_add a b P := Patch.le_iff_mem.mpr <| by
    intro x hx
    obtain ⟨y,hy,rfl⟩ := ((h _).mem_image ..).mp hx
    rw [Patch.mem_sup]
    exact ⟨_, ((h _).mem_image ..).mpr ⟨_,hy,rfl⟩, _, ((h _).mem_image ..).mpr ⟨_,hy,rfl⟩, by rw [map_add]; rfl⟩
  push_neg a P := Patch.ext_space (by simp)
  push_mul a b P := Patch.ext_space (by simp; exact Submodule.map_comp _ _ _)
  fin_push _ _ _ := trivial
  size_push_le a _ _ := ((h a).image_size _).1

lemma mem_push (a) (P) (x) :
    x ∈ (m.gauge e h).push a P ↔ ∃ y ∈ P, e a y = x :=
  (h a).mem_image _ _

end Gauge


variable [Linear ℚ C]

section
/-- Rational scalars on FM elements; not needed as an instance outside this section. -/
@[instance_reducible] def elRat (X : C) : Module ℚ (El X) :=
  let e : End X →+* Module.End (R C) (El X) :=
    { toFun := fun f => ap f
      map_zero' := LinearMap.ext fun _ => ap_zero _
      map_one' := LinearMap.ext ap_id
      map_add' _ _ := LinearMap.ext fun _ => ap_add ..
      map_mul' _ _ := LinearMap.ext fun _ => ap_comp .. }
  Module.compHom _ (e.comp (algebraMap ℚ _))

attribute [local instance] elRat

variable {m}

lemma Patch.qsmul_mem (P : m.Patch) (a : ℚ) {x} (hx : x ∈ P) : a • x ∈ P := by
  rw [← mem_space, ← P.chart_space] at *
  obtain ⟨x,rfl⟩ := hx
  exact ⟨_, map_rat_smul P.chart.inc a x⟩

end


end Medium
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Ops
