module
public import Mathlib.Data.Finset.NoncommProd
public import Mathlib.Algebra.Module.LinearMap.End
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Sheet.Union
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.LengthDefs

/-!
## Products of tests in independent coordinates

We deal with families of operators commuting between coordinates. To
write products without passing commutation proofs repeatedly, use
`cross`. The main lemma is a way to propagate vanishing from a product
of grids of tests to the tests of interest, one coordinate at a time.
-/

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.OAI.NumberTheory.BirchSwinnertonDyer

@[expose] public section
noncomputable section

namespace BSD.P2.Diagonal

variable {ι M : Type*} [Monoid M]

/-- Product in arbitrary order, equal to `noncommProd` for commuting families. -/
def cross (s : Finset ι) (f : ι → M) : M := (s.toList.map f).prod

namespace cross

variable {s : Finset ι} {f : ι → M}

lemma congr {g : ι → M} (e : ∀ i ∈ s, f i = g i) : cross s f = cross s g :=
  congrArg List.prod (List.map_congr_left fun i h => e i (by simpa using h))

lemma eq_noncommProd (h) : cross s f = s.noncommProd f h := by
  unfold cross Finset.noncommProd
  suffices aux : ∀ k, (s.toList.map f).prod = (s.val.map f).noncommProd k from aux _
  rw [← Finset.coe_toList, Multiset.map_coe]
  exact fun k => (Multiset.noncommProd_coe _ k).symm

lemma ind (P : M → Prop) (one : P 1) (mul : ∀ a b, P a → P b → P (a*b))
    (base : ∀ i ∈ s, P (f i)) : P (cross s f) := by
  apply List.prod_induction P mul one
  simpa using base

@[simp] lemma empty (f : ι → M) : cross ∅ f = 1 := by simp [cross]

lemma commute {a : M} (h : ∀ i ∈ s, Commute a (f i)) : Commute a (cross s f) :=
  ind _ (Commute.one_right _) (fun _ _ => Commute.mul_right) h

section
variable [DecidableEq ι] {i : ι}

lemma insert_left (hi : i ∉ s) (h : Pairwise fun i j => Commute (f i) (f j)) :
    cross (insert i s) f = f i * cross s f := by
  rw [eq_noncommProd (h.set_pairwise _), eq_noncommProd (h.set_pairwise _)]
  exact Finset.noncommProd_insert_of_notMem _ _ _ _ hi

lemma insert_right (hi : i ∉ s) (h : Pairwise fun i j => Commute (f i) (f j)) :
    cross (insert i s) f = cross s f * f i :=
  (insert_left hi h).trans (commute fun _ hj => h (ne_of_mem_of_not_mem hj hi).symm)

lemma erase_left (hi : i ∈ s) (h : Pairwise fun i j => Commute (f i) (f j)) :
    cross s f = f i * cross (s.erase i) f := by
  simpa [hi] using insert_left (Finset.notMem_erase i s) h

lemma erase_right (hi : i ∈ s) (h : Pairwise fun i j => Commute (f i) (f j)) :
    cross s f = cross (s.erase i) f * f i := by
  simpa [hi] using insert_right (Finset.notMem_erase i s) h

end

lemma one (s : Finset ι) : cross s (fun _ => (1:M)) = 1 :=
  ind (· = 1) rfl (by simp) fun _ _ => rfl

lemma mul {g : ι → M} (hf : Pairwise fun i j => Commute (f i) (f j))
    (hg : Pairwise fun i j => Commute (g i) (g j))
    (h : Pairwise fun i j => Commute (g i) (f j)) :
    cross s (fun i => f i * g i) = cross s f * cross s g := by
  rw [eq_noncommProd (hf.set_pairwise _), eq_noncommProd (hg.set_pairwise _),
    ← Finset.noncommProd_mul_distrib _ _ _ _ (h.set_pairwise _)]
  exact eq_noncommProd _

/-- Two-monoid version of `ind`. For instance to transfer
intertwining, or add up costs represented in a commutative monoid. -/
lemma rel {N : Type*} [Monoid N] {g : ι → N} (P : M → N → Prop) (one : P 1 1)
    (mul : ∀ a b c d, P a b → P c d → P (a*c) (b*d))
    (base : ∀ i ∈ s, P (f i) (g i)) : P (cross s f) (cross s g) := by
  suffices aux : ∀ l : List ι, (∀ i ∈ l, P (f i) (g i)) →
      P (l.map f).prod (l.map g).prod from aux s.toList (by simpa using base)
  intro l
  induction l with
  | nil => simpa
  | cons i l ih =>
    simp only [List.forall_mem_cons, List.map_cons, List.prod_cons]
    exact fun h => mul _ _ _ _ h.1 (ih h.2)

lemma idem (hf : Pairwise fun i j => Commute (f i) (f j))
    (h : ∀ i ∈ s, f i * f i = f i) : cross s f * cross s f = cross s f :=
  (mul hf hf hf).symm.trans (congr h)

lemma fix {i} (hi : i ∈ s) (hf : Pairwise fun i j => Commute (f i) (f j))
    (h : f i * f i = f i) : f i * cross s f = cross s f := by
  classical
  rw [erase_left hi hf, ← mul_assoc, h]

variable {V R : Type*} [Semiring R] [AddCommMonoid V] [Module R V]
variable {g : ι → Module.End R V} {x : V}

lemma preserve (P : V → Prop) (h : ∀ i ∈ s, ∀ y, P y → P (g i y)) (h' : P x) :
    P (cross s g x) :=
  ind (fun a : Module.End R V => ∀ y, P y → P (a y))
    (fun _ hy => hy) (fun _ _ ha hb _ hy => ha _ (hb _ hy)) h x h'

variable {K : ι → Type*} {F : ∀ i, K i → Module.End R V}

/-- Vanishes under all products in the grid, in coordinates `s`. -/
def Killed (F : ∀ i, K i → Module.End R V) (s : Finset ι) (x : V) :=
  ∀ a : ∀ i, K i, cross s (fun i => F i (a i)) x = 0

lemma Killed.insert [DecidableEq ι]
    (hf : Pairwise fun i j => ∀ a b, Commute (F i a) (F j b))
    {i : ι} (hi : i ∉ s) (hv : Killed F (insert i s) x)
    (a : K i) : Killed F s (F i a x) := by
  intro b
  let c := Function.update b i a
  have hc : cross s (fun j => F j (c j)) = cross s (fun j => F j (b j)) :=
    congr fun j hj => by dsimp only [c]; rw [Function.update_of_ne (ne_of_mem_of_not_mem hj hi)]
  have hv' := hv c
  rw [insert_right hi (fun _ _ ne => hf ne _ _), hc,
    Module.End.mul_apply, show c i = a from Function.update_self ..] at hv'
  exact hv'

lemma Killed.erase [DecidableEq ι] (hv : Killed F s x)
    (hf : Pairwise fun i j => ∀ a b, Commute (F i a) (F j b))
    {i : ι} (hi : i ∈ s) (b : ∀ i, K i) (a : K i) :
    F i a (cross (s.erase i) (fun j => F j (b j)) x) = 0 := by
  have h : Commute (F i a) (cross (s.erase i) fun j => F j (b j)) :=
    commute fun _ hj => hf (Finset.mem_erase.mp hj).1.symm ..
  rw [← Module.End.mul_apply, h.eq, Module.End.mul_apply]
  exact Killed.insert hf (Finset.notMem_erase i s) (by simpa [hi] using hv) a b

variable [∀ i, Nonempty (K i)]

/-- Propagation through independent coordinates.

If in coordinate `i`, on elements satisfying `P i`, vanishing under all
`F i` implies vanishing under `g i`, then any such element vanishing under
the Cartesian grid of product tests vanishes under the target product
test. We need only pairwise commutation and stability of `P i` under
the operations in other coordinates. -/
lemma Killed.replace
    (hv : Killed F s x) (P : ι → V → Prop)
    (hf : Pairwise fun i j => ∀ a b, Commute (F i a) (F j b))
    (hg : Pairwise fun i j => Commute (g i) (g j))
    (hfg : Pairwise fun i j => ∀ a, Commute (F i a) (g j))
    (pf : Pairwise fun i j => ∀ a y, P i y → P i (F j a y))
    (pg : Pairwise fun i j => ∀ y, P i y → P i (g j y))
    (h : ∀ i ∈ s, ∀ y, P i y → (∀ a, F i a y = 0) → g i y = 0)
    (hx : ∀ i ∈ s, P i x) :
    cross s g x = 0 := by
  classical
  induction s using Finset.induction_on generalizing x with
  | empty =>
    simpa using hv (fun _ => Classical.ofNonempty)
  | @insert i s hi ih =>
    rw [insert_left hi hg, Module.End.mul_apply]
    apply h i (Finset.mem_insert_self ..)
    · exact preserve _ (fun _ hj => pg (ne_of_mem_of_not_mem hj hi).symm)
        (hx i (Finset.mem_insert_self ..))
    · intro a
      have hc : Commute (F i a) (cross s g) :=
        commute fun _ hj => hfg (ne_of_mem_of_not_mem hj hi).symm a
      rw [← Module.End.mul_apply, hc.eq, Module.End.mul_apply]
      exact ih (hv.insert hf hi a) (fun j hj => h j (Finset.mem_insert_of_mem hj))
        (fun j hj => pf (ne_of_mem_of_not_mem hj hi) a x (hx j (Finset.mem_insert_of_mem hj)))

lemma Killed.zero
    (hv : Killed F s x) (P : ι → V → Prop)
    (hf : Pairwise fun i j => ∀ a b, Commute (F i a) (F j b))
    (pf : Pairwise fun i j => ∀ a y, P i y → P i (F j a y))
    (h : ∀ i ∈ s, ∀ y, P i y → (∀ a, F i a y = 0) → y = 0)
    (hx : ∀ i ∈ s, P i x) : x = 0 := by
  simpa only [one, Module.End.one_apply] using
    hv.replace (g := fun _ => 1) P hf
      (fun _ _ _ => Commute.one_right _) (fun _ _ _ _ => Commute.one_right _)
      pf (fun _ _ _ _ hy => hy) h hx

end cross

end BSD.P2.Diagonal

end

end


public noncomputable section

namespace BSD.P2.Sheet
open _root_.CategoryTheory CategoryTheory Limits SharedCat SharedCat.FM

universe w v u
variable {I : Type w} [SemilatticeInf I] [IsDirectedOrder I] [Nonempty I]
variable {C : Type u} [Category.{v} C] [Abelian C]
variable (S : Sheet I C) {i j : I}

/-- Build a genuine map to a stage from its composite with the embedding. -/
def toSpan {T : C} (f : El T →ₗ[R C] S.Union) (h : ∀ x, f x ∈ S.span i) : T ⟶ S.obj i :=
  ofEl <| (LinearEquiv.ofInjective _ (S.emb_injective i)).symm.toLinearMap ∘ₗ
    f.codRestrict _ (fun x => (S.mem_span ..).mp (h x))

@[simp] lemma emb_ap_toSpan {T : C} (f : El T →ₗ[R C] S.Union) (h : ∀ x, f x ∈ S.span i) (x) :
    S.emb i (ap (S.toSpan f h) x) = f x := by
  simp [toSpan, LinearEquiv.ofInjective_symm_apply]

/-- Endomorphisms of the element union. -/
abbrev Operator := Module.End (R C) S.Union

variable {S} {f g : S.Operator}

/-- Operator with the indicated cost at one stage. -/
@[expose] def Sends (f : S.Operator) (i j : I) : Prop :=
  ∀ ⦃x⦄, x ∈ S.span i → f x ∈ S.span j

lemma Sends.mono (h : Sends f i j) {i' j'} (hi : i' ≤ i) (hj : j ≤ j') : Sends f i' j' :=
  fun _ hx => S.span_mono hj (h (S.span_mono hi hx))

lemma Sends.mul {k} (hf : Sends f j k) (hg : Sends g i j) : Sends (f * g) i k :=
  fun _ hx => hf (hg hx)

lemma Sends.add (hf : Sends f i j) (hg : Sends g i j) : Sends (f + g) i j :=
  fun _ hx => add_mem (hf hx) (hg hx)

lemma Sends.neg (hf : Sends f i j) : Sends (-f) i j :=
  fun _ hx => neg_mem (hf hx)

lemma Sends.zero : Sends (0 : S.Operator) i j := fun _ _ => zero_mem _
lemma Sends.one (h : i ≤ j) : Sends (1 : S.Operator) i j := fun _ hx => S.span_mono h hx

/-- The categorical map realizing the action on that stage. -/
def Sends.restrict (h : Sends f i j) : S.obj i ⟶ S.obj j :=
  S.toSpan (f ∘ₗ S.emb i) (fun x => h (S.emb_mem_span x))

@[simp] lemma emb_ap_restrict (h : Sends f i j) (x) :
    S.emb j (ap h.restrict x) = f (S.emb i x) := by simp [Sends.restrict]

lemma Sends.restrict_mul {k} (hf : Sends f j k) (hg : Sends g i j) :
    (hf.mul hg).restrict = hg.restrict ≫ hf.restrict := by
  apply ap_ext; intro x; apply S.emb_injective; simp

lemma Sends.restrict_incl (h : Sends f i j) {k} (hj : j ≤ k) :
    h.restrict ≫ S.incl hj = (h.mono le_rfl hj).restrict := by
  apply ap_ext; intro x; apply S.emb_injective; simp

lemma Sends.incl_restrict (h : Sends f i j) {k} (hi : k ≤ i) :
    S.incl hi ≫ h.restrict = (h.mono hi le_rfl).restrict := by
  apply ap_ext; intro x; apply S.emb_injective; simp

/-- Operators which are bounded on each span. -/
@[expose] def Stable (f : S.Operator) : Prop :=
  ∀ i, ∃ j, Sends f i j

namespace Stable
lemma zero : Stable (0 : S.Operator) := fun i => ⟨i, .zero⟩
lemma one : Stable (1 : S.Operator) := fun i => ⟨i, .one le_rfl⟩
lemma neg (hf : Stable f) : Stable (-f) := by intro i; obtain ⟨j,h⟩ := hf i; exact ⟨j,h.neg⟩

lemma add (hf : Stable f) (hg : Stable g) : Stable (f + g) := by
  intro i
  obtain ⟨_, a⟩ := hf i
  obtain ⟨_, b⟩ := hg i
  exact (exists_ge_ge ..).imp (fun _ h => (a.mono le_rfl h.1).add (b.mono le_rfl h.2))

lemma mul (hf : Stable f) (hg : Stable g) : Stable (f * g) := by
  intro i
  obtain ⟨j, a⟩ := hg i
  exact (hf j).imp fun _ b => b.mul a

lemma sub (hf : Stable f) (hg : Stable g) : Stable (f - g) := by
  rw [sub_eq_add_neg]; exact hf.add hg.neg

private lemma sub_map (h : Sends f i j) (A : Subobject (S.obj i)) :
    (S.put A).sub.map f = (S.put (A.push h.restrict)).sub := by
  ext y
  simp [mem_put, mem_push]

variable (hf : Stable f)

/-- Direct image patch. -/
def map (hf : Stable f) (P : S.Patch) : S.Patch :=
  ⟨P.sub.map f, by
    obtain ⟨i,A,rfl⟩ := S.exists_put P
    obtain ⟨j,h⟩ := hf i
    rw [sub_map h]
    exact Patch.representable _⟩

lemma mem_map (x) (P) : x ∈ hf.map P ↔ ∃ y ∈ P, f y = x := Iff.rfl
lemma map_mono : Monotone hf.map := fun _ _ => Submodule.map_mono
@[simp] lemma map_bot : hf.map ⊥ = ⊥ := by ext; simp [mem_map, eq_comm]
lemma map_put (h : Sends f i j) (A) : hf.map (S.put A) = S.put (A.push h.restrict) :=
  Patch.sub_injective (sub_map ..)

@[simp] lemma map_sup (P Q) : hf.map (P ⊔ Q) = hf.map P ⊔ hf.map Q :=
  Patch.sub_injective (Submodule.map_sup P.sub Q.sub f)

lemma map_le (P Q) : hf.map P ≤ Q ↔ ∀ x ∈ P, f x ∈ Q :=
  ⟨fun h x hx => h ⟨x,hx,rfl⟩, by rintro h _ ⟨x,hx,rfl⟩; exact h x hx⟩

@[simp] lemma map_mul (hg : Stable g) (P) : (hf.mul hg).map P = hf.map (hg.map P) := by
  ext; simp [mem_map]

private lemma sub_trace (h : Sends f i j) (A : Subobject (S.obj i)) (Q : S.Patch) :
    (S.put A).sub ⊓ Q.sub.comap f =
      (S.put (A ⊓ (S.unput j Q).pull h.restrict)).sub := by
  ext y
  simp only [Submodule.mem_inf, Patch.mem_sub, mem_put, Submodule.mem_comap,
    FM.mem_inf, mem_pull, mem_unput, emb_ap_restrict]
  constructor
  · rintro ⟨⟨x,hx,rfl⟩,h⟩; exact ⟨x,⟨hx,h⟩,rfl⟩
  · rintro ⟨x,⟨hx,h⟩,rfl⟩; exact ⟨⟨x,hx,rfl⟩,h⟩

/-- Trace on P of the inverse image of Q. -/
def trace (hf : Stable f) (P Q : S.Patch) : S.Patch :=
  ⟨P.sub ⊓ Q.sub.comap f, by
    obtain ⟨i,A,rfl⟩ := S.exists_put P
    obtain ⟨j,h⟩ := hf i
    rw [sub_trace h]
    exact Patch.representable _⟩

@[simp] lemma mem_trace (x) (P Q) : x ∈ hf.trace P Q ↔ x ∈ P ∧ f x ∈ Q := Iff.rfl

lemma trace_put (h : Sends f i j) (A) (Q) :
    hf.trace (S.put A) Q = S.put (A ⊓ (S.unput j Q).pull h.restrict) :=
  Patch.sub_injective (sub_trace ..)

lemma le_trace (D P Q) : D ≤ hf.trace P Q ↔ D ≤ P ∧ hf.map D ≤ Q := by
  rw [map_le]; exact ⟨fun h => ⟨fun _ hx => (h hx).1, fun _ hx => (h hx).2⟩,
    fun h _ hx => ⟨h.1 hx,h.2 _ hx⟩⟩

lemma trace_le (P Q) : hf.trace P Q ≤ P := fun _ hx => hx.1

@[simp] lemma map_trace (P Q) : hf.map (hf.trace P Q) = hf.map P ⊓ Q := by
  ext
  constructor
  · rintro ⟨x,⟨hx,h⟩,rfl⟩; exact ⟨⟨x,hx,rfl⟩,h⟩
  · rintro ⟨⟨x,hx,rfl⟩,h⟩; exact ⟨x,⟨hx,h⟩,rfl⟩

/-- Fixed space in a patch. -/
def fixed (hf : Stable f) (P : S.Patch) : S.Patch :=
  (hf.sub one).trace P ⊥

@[simp] lemma mem_fixed (x) (P) : x ∈ hf.fixed P ↔ x ∈ P ∧ f x = x := by
  simp [fixed,sub_eq_zero]

lemma fixed_le (P) : hf.fixed P ≤ P := trace_le ..

end Stable

variable [AddCommMonoid I] {p q : I}

/-- Uniform additive cost. -/
@[expose] def Cost (f : S.Operator) (p : I) : Prop :=
  ∀ i, Sends f i (i + p)

namespace Cost

lemma stable (hf : Cost f p) : Stable f := fun i => ⟨_, hf i⟩
lemma zero : Cost (0 : S.Operator) p := fun _ => .zero
lemma one : Cost (1 : S.Operator) 0 := fun i => .one (by simp)
lemma neg (hf : Cost f p) : Cost (-f) p := fun i => (hf i).neg
lemma add (hf : Cost f p) (hg : Cost g p) : Cost (f + g) p := fun i => (hf i).add (hg i)

lemma mul (hf : Cost f p) (hg : Cost g q) : Cost (f * g) (p+q) := by
  intro i
  rw [add_comm p, ← add_assoc]
  exact (hf _).mul (hg i)

lemma mono [IsOrderedAddMonoid I] (hf : Cost f p) (h : p ≤ q) : Cost f q :=
  fun i => (hf i).mono le_rfl (by gcongr)

open Diagonal Multiplicative
lemma cross {ι : Type*} {s : Finset ι} {f : ι → S.Operator} {p : ι → I}
    (h : ∀ i ∈ s, Cost (f i) (p i)) :
    Cost (cross s f) (∑ i ∈ s, p i) := by
  rw [← toAdd_ofAdd (∑ i ∈ s, p i), ofAdd_sum, ← Finset.noncommProd_eq_prod,
    ← cross.eq_noncommProd]
  exact cross.rel (fun a b => Cost a (toAdd b)) one (fun _ _ _ _ => mul) h

end Cost

end BSD.P2.Sheet

end
end OAI.NumberTheory.BirchSwinnertonDyer
