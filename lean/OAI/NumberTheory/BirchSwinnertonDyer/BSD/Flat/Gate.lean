module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Flat.TensorDefs

/-! Gate-valued kernel factorization. A "gate" is a set of allowed
coefficients, closed under product and totally ordered under divisibility
inside the set. Examples:

* the Boolean or digital (signed-unit) coefficients;
* the valuation ring for any valuation, including trivial.

This gives a convenient level of generality for block extension: any
separated kernel with entries in the gate factors locally with entries
still in the gate. -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Flat
open BSD.H

variable {P Q K L M : Type}

namespace Box

variable {b c : Box P}

abbrev alphabet (b : Box P) (p : P) : Type := b.fmt.Class p
abbrev coord (b : Box P) (p : P) (i : b.I) : b.alphabet p := b.fmt.coord p i

@[simp] theorem coord_eq {p i j} :
    b.coord p i = b.coord p j ↔ b.fmt.agrees p i j := b.fmt.coord_eq

/-- Full index decomposition at finite nonempty party set -/
def idxEquiv [Finite P] [Nonempty P] (b : Box P) : b.I ≃ (∀ p, b.alphabet p) :=
  Equiv.ofBijective (fun i p => b.coord p i) (by
    constructor
    · intro i j h
      exact b.fmt.sep (fun p => coord_eq.mp (congrFun h p))
    · intro x
      have p := Classical.ofNonempty (α := P)
      have : Nonempty b.I := ⟨(b.fmt.coord_surjective p (x p)).choose⟩
      obtain ⟨i,hi⟩ := b.fmt.surject Set.finite_univ (fun p => x p)
      exact ⟨i,funext fun q => congrFun hi ⟨q,trivial⟩⟩)

@[simp] theorem idxEquiv_apply [Finite P] [Nonempty P] (b : Box P) (i p) :
    b.idxEquiv i p = b.coord p i := rfl

end Box

structure Gate (K : Type) [CommGroupWithZero K] where
  has : K → Prop
  zero_mem : has 0
  one_mem : has 1
  mul_mem {x y} : has x → has y → has (x*y)
  ratio_mem {x y} : has x → has y → has (x⁻¹*y) ∨ has (y⁻¹*x)

variable [CommGroupWithZero K]

instance : Membership K (Gate K) := ⟨Gate.has⟩

namespace Gate

variable (S : Gate K)

@[simp] theorem zero : (0:K) ∈ S := S.zero_mem
@[simp] theorem one : (1:K) ∈ S := S.one_mem
theorem mul {x y} : x ∈ S → y ∈ S → x*y ∈ S := S.mul_mem

theorem prod {s : Finset L} {f : L → K} (h : ∀ l ∈ s, f l ∈ S) :
    ∏ l ∈ s, f l ∈ S :=
  Finset.prod_induction _ _ (fun _ _ => S.mul) S.one h

def bool (K : Type) [CommGroupWithZero K] : Gate K where
  has x := x = 0 ∨ x = 1
  zero_mem := Or.inl rfl
  one_mem := Or.inr rfl
  mul_mem := by rintro _ _ (rfl|rfl) (rfl|rfl) <;> simp
  ratio_mem := by rintro _ _ (rfl|rfl) (rfl|rfl) <;> simp

instance : Top (Gate K) :=
  ⟨⟨fun _ => True,trivial,trivial,fun _ _ => trivial,fun _ _ => Or.inl trivial⟩⟩

@[simp] theorem mem_top (x : K) : x ∈ (⊤ : Gate K) := trivial

def digital (K : Type) [Field K] : Gate K where
  has x := x = 0 ∨ x = 1 ∨ x = -1
  zero_mem := Or.inl rfl
  one_mem := Or.inr (Or.inl rfl)
  mul_mem := by rintro _ _ (rfl|rfl|rfl) (rfl|rfl|rfl) <;> simp
  ratio_mem := by rintro _ _ (rfl|rfl|rfl) (rfl|rfl|rfl) <;> simp

theorem exists_anchor [Finite L] {f : L → K} (hf : ∀ i, f i ∈ S)
    (hn : ∃ i, f i ≠ 0) : ∃ i, f i ≠ 0 ∧ ∀ j, (f i)⁻¹ * f j ∈ S := by
  suffices ∀ s : Finset L, ∃ i, f i ≠ 0 ∧ ∀ j ∈ s, (f i)⁻¹ * f j ∈ S by
    simpa using this (full L)
  classical
  intro s
  induction s using Finset.induction with
  | empty => simpa
  | @insert j s _ ih =>
    obtain ⟨i,hi,h⟩ := ih
    simp only [Finset.forall_mem_insert]
    by_cases e : (f i)⁻¹ * f j ∈ S
    · exact ⟨i,hi,e,h⟩
    have hj : f j ≠ 0 := by rintro hz; exact e (by simp [hz])
    refine ⟨j,hj,by simp [hj],fun k hk => ?_⟩
    have hm := S.mul ((S.ratio_mem (hf i) (hf j)).resolve_left e) (h k hk)
    rwa [mul_assoc,mul_inv_cancel_left₀ hi] at hm

end Gate

namespace Ker

variable {b c : Box P}

abbrev Factor (b c : Box P) (K : Type) :=
  ∀ p, b.alphabet p → c.alphabet p → K

def ofFactorsOn (s : Finset P) (f : Factor b c K) : Ker b c K where
  val i j := ∏ p ∈ s, f p (b.coord p i) (c.coord p j)
  sep := Format.Sep.prod fun p _ =>
    Format.Local.sep (p := p) fun _ _ h =>
      congrArg₂ _ (Box.coord_eq.mpr h.1) (Box.coord_eq.mpr h.2)

def ofFactors [Finite P] (f : Factor b c K) : Ker b c K :=
  ofFactorsOn (full P) f

@[simp] theorem ofFactorsOn_val (s : Finset P) (f : Factor b c K) (i j) :
    (ofFactorsOn s f).val i j = ∏ p ∈ s, f p (b.coord p i) (c.coord p j) := rfl

@[simp] theorem ofFactors_val [Fintype P] (f : Factor b c K) (i j) :
    (ofFactors f).val i j = ∏ p, f p (b.coord p i) (c.coord p j) := by
  rw [ofFactors,ofFactorsOn_val,full_eq_univ]

/-- Kernel has all entries in a given gate. -/
def In (k : Ker b c K) (S : Gate K) : Prop := ∀ i j, k.val i j ∈ S

theorem ofFactorsOn_in (s : Finset P) {f : Factor b c K} {S : Gate K}
    (hf : ∀ p x y, f p x y ∈ S) : (ofFactorsOn s f).In S :=
  fun _ _ => S.prod (fun _ _ => hf ..)

theorem In.factorOn {k : Ker b c K} {S : Gate K} (hk : k.In S)
    {s : Finset P} (hs : s.Nonempty) (hb : b.On s) (hc : c.On s) :
    ∃ f : Factor b c K, (∀ p x y, f p x y ∈ S) ∧ ofFactorsOn s f = k := by
  classical
  obtain ⟨p₀,hp₀⟩ := hs
  let v : b.I × c.I → K := fun z => k.val z.1 z.2
  by_cases hn : ∃ z, v z ≠ 0
  · obtain ⟨z,hz,h⟩ := S.exists_anchor (fun _ => hk ..) hn
    let d := b.fmt.prod c.fmt
    refine ⟨fun p x y => (if p = p₀ then v z else 1) *
      ((v z)⁻¹ * v (d.mix {p}
        ((b.fmt.coord_surjective p x).choose,(c.fmt.coord_surjective p y).choose) z)),
      fun p x y => S.mul (by split; exact hk ..; exact S.one) (h _), ?_⟩
    ext i j
    rw [ofFactorsOn_val, Finset.prod_mul_distrib]
    simp only [Finset.prod_ite_eq',hp₀,_root_.ite_true]
    have hd : d.Sep v := k.sep
    refine Eq.trans ?_ (hd.factor z hz s (i,j) (fun p hp => ⟨hb _ hp ..,hc _ hp ..⟩)).symm
    refine congrArg _ (Finset.prod_congr rfl fun p _ => ?_)
    exact congrArg _ (congrArg v (d.local_shot p z ⟨
      b.fmt.coord_eq.mp (b.fmt.coord_surjective p _).choose_spec,
      c.fmt.coord_eq.mp (c.fmt.coord_surjective p _).choose_spec⟩))
  · push Not at hn
    refine ⟨fun _ _ _ => 0,fun _ _ _ => S.zero,?_⟩
    ext i j
    exact (Finset.prod_eq_zero hp₀ rfl).trans (hn (i,j)).symm

theorem In.factor [Finite P] [Nonempty P] {k : Ker b c K} {S : Gate K}
    (hk : k.In S) :
    ∃ f : Factor b c K, (∀ p x y, f p x y ∈ S) ∧ ofFactors f = k :=
  hk.factorOn (full_nonempty P) b.on_full c.on_full

end Ker
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Flat
