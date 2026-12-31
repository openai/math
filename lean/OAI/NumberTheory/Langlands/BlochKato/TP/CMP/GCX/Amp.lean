module

public import OAI.NumberTheory.Langlands.BlochKato.TP.CMP.GCX.Bound
public import Mathlib.Algebra.Exact.Basic

/-! # Amplification of abelian groups, with a finite presentation lemma -/

set_option autoImplicit false

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.CMP.GCX

open Function

/-- Amplification functor. Only used on bounded torsion groups. -/
structure Amp (R : Type) [Ring R] where
  obj (A : Type) [AddCommGroup A] : Type
  [addObj (A) [AddCommGroup A] : AddCommGroup (obj A)]
  [modObj (A) [AddCommGroup A] : Module R (obj A)]
  map {A B} [AddCommGroup A] [AddCommGroup B] : (A →+ B) → obj A →ₗ[R] obj B
  id {A} [AddCommGroup A] (x : obj A) : map (AddMonoidHom.id A) x = x
  comp {A B C} [AddCommGroup A] [AddCommGroup B] [AddCommGroup C]
    (f : B →+ C) (g : A →+ B) (x : obj A) : map (f.comp g) x = map f (map g x)
  add {A B} [AddCommGroup A] [AddCommGroup B] (f g : A →+ B) : map (f+g) = map f + map g
  inj {A B} [AddCommGroup A] [AddCommGroup B] (f : A →+ B) : Injective f → Injective (map f)
  exact_fin {A B C} [AddCommGroup A] [AddCommGroup B] [AddCommGroup C]
    [Finite A] [Finite B] [Finite C] (f : A →+ B) (g : B →+ C) :
    Exact f g → Exact (map f) (map g)
  gen {A} [AddCommGroup A] (x : obj A) :
    ∃ (T : Type) (_ : AddCommGroup T) (_ : Finite T) (i : T →+ A), x ∈ Set.range (map i)

attribute [instance] Amp.addObj Amp.modObj
attribute [simp] Amp.id

namespace Amp

variable {R : Type} [Ring R] (F : Amp R)
  {A B C : Type} [AddCommGroup A] [AddCommGroup B] [AddCommGroup C]

@[simp] lemma zero : F.map (0 : A →+ B) = 0 := by simpa using F.add (0 : A →+ B) 0

/-- Additive variant. -/
def act : (A →+ B) →+ F.obj A →ₗ[R] F.obj B :=
  ⟨⟨F.map,F.zero⟩,F.add⟩

lemma sub (f g : A →+ B) : F.map (f-g) = F.map f - F.map g := map_sub F.act f g

lemma neg (f : A →+ B) : F.map (-f) = -F.map f := map_neg F.act f

lemma cross {D : Type} [AddCommGroup D]
    (f : A →+ B) (g : B →+ D) (h : A →+ C) (k : C →+ D)
    (e : ∀ x, g (f x) = k (h x)) (x : F.obj A) :
    F.map g (F.map f x) = F.map k (F.map h x) := by
  rw [← F.comp, ← F.comp, show g.comp f = k.comp h from AddMonoidHom.ext e]

/-- A universal witness to equations. -/
def Universal (x : F.obj A) : Prop :=
  ∀ {B : Type} [AddCommGroup B] (f : A →+ B), F.map f x = 0 → f = 0

lemma Universal.detect {F : Amp R} {x : F.obj A} (hx : F.Universal x) {f g : A →+ B}
    (e : F.map f x = F.map g x) : f = g :=
  sub_eq_zero.mp (hx _ (by rw [F.sub, LinearMap.sub_apply, e, sub_self]))

lemma lift_ker_fin [Finite A] (f : A →+ B) (x : F.obj A) (hx : F.map f x = 0) :
    x ∈ Set.range (F.map f.ker.subtype) := by
  have : Finite f.range := Finite.of_surjective f.rangeRestrict f.rangeRestrict_surjective
  apply (F.exact_fin _ f.rangeRestrict _ x).mp
  · apply F.inj f.range.subtype Subtype.val_injective
    rw [map_zero, ← F.comp]
    exact hx
  · intro a
    constructor
    · exact fun h => ⟨⟨a,congrArg Subtype.val h⟩, rfl⟩
    · rintro ⟨b,rfl⟩
      exact Subtype.ext b.property

/-- One universal finite tag suffices. -/
theorem tag (x : F.obj A) :
    ∃ (T : Type) (_ : AddCommGroup T) (_ : Finite T) (i : T →+ A) (t : F.obj T),
      F.map i t = x ∧ F.Universal t := by
  classical
  have h : ∃ n, ∃ (T : Type) (_ : AddCommGroup T) (_ : Finite T) (i : T →+ A),
      x ∈ Set.range (F.map i) ∧ Nat.card T = n := by
    obtain ⟨T,_,_,i,e⟩ := F.gen x
    exact ⟨_,T,_,inferInstance,i,e,rfl⟩
  obtain ⟨T,_,_,i,⟨t,e⟩,hn⟩ := Nat.find_spec h
  refine ⟨T,_,inferInstance,i,t,e,?_⟩
  intro Z _ f hf
  obtain ⟨y,hy⟩ := F.lift_ker_fin f t hf
  have le : Nat.card T ≤ Nat.card f.ker := by
    rw [hn]
    exact Nat.find_min' h ⟨_,_,inferInstance,i.comp f.ker.subtype, ⟨y,by rw [F.comp,hy,e]⟩, rfl⟩
  have hs := (Subtype.val_injective (p := fun x => x ∈ f.ker)).bijective_of_nat_card_le le
  apply AddMonoidHom.ext
  intro x
  obtain ⟨z,rfl⟩ := hs.surjective x
  exact z.property

/-- Separation by any family of maps is preserved. -/
lemma separate {ι : Type*} {X : ι → Type} [∀ i, AddCommGroup (X i)] (p : ∀ i, A →+ X i)
    (sep : ∀ a, (∀ i, p i a = 0) → a = 0)
    (x : F.obj A) (h : ∀ i, F.map (p i) x = 0) : x = 0 := by
  obtain ⟨T,_,_,j,t,rfl,ht⟩ := F.tag x
  have e (i) : (p i).comp j = 0 := ht _ (by rw [F.comp, h])
  have : j = 0 := AddMonoidHom.ext fun a => sep _ fun i => DFunLike.congr_fun (e i) a
  simp [this]

lemma surj_fin [Finite A] [Finite B] (f : A →+ B) (hs : Surjective f) :
    Surjective (F.map f) := by
  intro y
  exact (F.exact_fin f (0 : B →+ B)
    (fun b => ⟨fun _ => hs b, fun _ => rfl⟩) y).mp (by simp)

lemma surj_small [Finite B] (ha : Bound A) (f : A →+ B) (hs : Surjective f) :
    Surjective (F.map f) := by
  obtain ⟨S,_,hs⟩ := ha.cover _ hs
  intro y
  obtain ⟨x,hx⟩ := F.surj_fin _ hs y
  exact ⟨_, (F.comp f S.subtype x).symm.trans hx⟩

lemma finite_lift [Finite C] (ha : Bound A) (f : A →+ B) (g : C →+ B)
    (h : ∀ c, g c ∈ Set.range f) (x : F.obj C) : F.map g x ∈ Set.range (F.map f) := by
  let P : AddSubgroup (A × C) :=
    { carrier := {p | f p.1 = g p.2}
      zero_mem' := by simp
      add_mem' := fun {p q} hp hq => by
        simp only [Set.mem_ofPred_eq] at *
        simp [hp,hq]
      neg_mem' := fun {p} hp => by
        simp only [Set.mem_ofPred_eq] at *
        simp [hp] }
  let j := (AddMonoidHom.snd A C).comp P.subtype
  have hs : Surjective j := by
    intro c
    obtain ⟨a,e⟩ := h c
    exact ⟨⟨(a,c),e⟩,rfl⟩
  obtain ⟨y,rfl⟩ := F.surj_small ((ha.prod .finite).subgroup P) _ hs x

  exact ⟨_, F.cross ((AddMonoidHom.fst A C).comp P.subtype) f j g (fun p => p.property) y⟩

theorem exact_map (ha : Bound A) (f : A →+ B) (g : B →+ C)
    (h : Exact f g) : Exact (F.map f) (F.map g) := by
  intro x
  constructor
  · intro e
    obtain ⟨T,_,_,i,t,rfl,ht⟩ := F.tag x
    have eq : g.comp i = 0 := ht _ (by rw [F.comp, e])
    exact F.finite_lift ha f i (fun a => (h _).mp (DFunLike.congr_fun eq a)) t
  · rintro ⟨y,rfl⟩
    have : g.comp f = 0 := AddMonoidHom.ext fun a => (h _).mpr ⟨a,rfl⟩
    rw [← F.comp, this, F.zero, LinearMap.zero_apply]

theorem surj (ha : Bound A) (f : A →+ B) (hs : Surjective f) : Surjective (F.map f) :=
  fun y => (F.exact_map ha f (0 : B →+ B) (fun b => ⟨fun _ => hs b, fun _ => rfl⟩) y).mp (by simp)

end Amp

end OAI.NumberTheory.Langlands.BlochKato.TP.CMP.GCX
