module

public import OAI.NumberTheory.Langlands.ED.Section.PencilTransfer
public import OAI.NumberTheory.Langlands.ED.Section.Completion
import OAI.NumberTheory.Langlands.ED.PencilBasic

/-!
# Consequences of section functor equivalence

Twists, substitutions and squares, and the line-based interfaces used
in the sequel.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ED.Section

open scoped Ac
open Division Division.Laws

variable {d : Type} [Fintype d] [Division] [Laws] {C : Ac} [Abel C] {R : Ac}
  {D : Set (Width d)}
  {X Y Z : C}

open Mor bip

section Tensor

variable {U V U' V' : Width d}

omit [Laws] in
lemma cast_add (h : U = U') (k : V = V') (f g : Arrow U V) :
    castArrow h k (f+g) = castArrow h k f + castArrow h k g := by subst_vars; rfl

omit [Laws] in
lemma cast_smul (h : U = U') (k : V = V') (a : K0) (f : Arrow U V) :
    castArrow h k (a • f) = a • castArrow h k f := by subst_vars; rfl

lemma tensor_pull_box [DecidableEq d] (f : Arrow U V) (g : Arrow U' V') :
    tensor f g = castArrow (by simp [Width.sum_pull_fromRows]) (by simp [Width.sum_pull_fromRows])
      (pull (Matrix.fromRows 1 1) (box f g)) := by
  apply symbol_injective
  simp [symbol_tensor, symbol_pull, symbol_box, changeVars_mul, changeVars_changeVars,
    Matrix.fromCols_mul_fromRows, changeVars_id]

lemma tensor_add_left (f g : Arrow U V) (h : Arrow U' V') :
    tensor (f+g) h = tensor f h + tensor g h := by
  classical
  simp [tensor_pull_box, add_box, pull_add, cast_add]

lemma tensor_smul_left (a : K0) (f : Arrow U V) (g : Arrow U' V') :
    tensor (a • f) g = a • tensor f g := by
  classical
  simp [tensor_pull_box, smul_box, pull_smul, cast_smul]

end Tensor

variable (J : Deck d C) {T : Target R} {A : Diagram d R}

include J in
lemma twist (ht : T.Effective) (ha : IsPencil T D A) {E} (he : IsDomain E) {V}
    (h : ∀ W ∈ E, W + V ∈ D) : IsPencil T E (A.twist V) := by
  have eye W : tensor (Division.id W) (Division.id V) = Division.id _ :=
    symbol_injective (by simp [symbol_tensor, symbol_id])
  refine ⟨he, ?_, ?_, ?_, ?_, ?_⟩
  · intro W hw
    simp only [Diagram.twist]
    rw [eye, ha.id _ (h _ hw)]
  · intro U X W hu hx hw f g
    simp only [Diagram.twist]
    rw [← ha.comp (h _ hu) (h _ hx) (h _ hw)]
    congr 1
    exact symbol_injective (by simp [symbol_tensor, symbol_comp, symbol_id])
  · intro U W hu hw f g
    simp only [Diagram.twist]
    rw [tensor_add_left, ha.add (h _ hu) (h _ hw)]
  · intro W hw a
    simp only [Diagram.twist]
    rw [tensor_smul_left, eye, ha.scalar _ (h _ hw)]
  · intro W hw i
    have hx := he.axis hw i
    apply exact_pair J ht ha (h _ hw) (h _ hx) (h _ (he.axis hx i))
    apply J.axis_power i 1 <;> rw [symbol_tensor, symbol_id, mul_one]
    · rw [pow_one]; apply Deck.symbol_s_eq
    · rw [pow_one]; apply Deck.symbol_t_eq
    · rw [symbol_tensor, symbol_id, mul_one]; apply Deck.symbol_s_eq
    · rw [symbol_tensor, symbol_id, mul_one]; apply Deck.symbol_t_eq

include J in
lemma substitution (ht : T.Effective) (ha : IsPencil T D A)
    {e : Type} [Fintype e] {E : Set (Width e)} (he : IsDomain E)
    {L : Matrix e d GaussRat} (h : ∀ W ∈ E, W.pull L ∈ D) :
    IsPencil T E (A.subst L) where
  domain := he
  id W hw := by simp [Diagram.subst, ha.id _ (h _ hw)]
  comp _ _ _ hu hv hw f g := by simp [Diagram.subst, pull_comp, ha.comp (h _ hu) (h _ hv) (h _ hw)]
  add _ _ hu hw f g := by simp [Diagram.subst, pull_add, ha.add (h _ hu) (h _ hw)]
  scalar W hw a := by simp [Diagram.subst, pull_smul, ha.scalar _ (h _ hw)]
  pencil W hw i := by
    classical
    have hx := he.axis hw i
    apply exact_pair J ht ha (h _ hw) (h _ hx) (h _ (he.axis hx i))
    apply J.power_square (Matrix.vecMul (Pi.single i 1) L) 1
    · rw [pow_one, symbol_pull, symbol_s, changeVars_changeVars, symbol_sqS]; rfl
    · rw [pow_one, symbol_pull, symbol_t, changeVars_changeVars, symbol_sqT]; rfl
    · rw [symbol_pull, symbol_pull, symbol_s, symbol_s W]
    · rw [symbol_pull, symbol_pull, symbol_t, symbol_t W]

omit [Division] [Laws] [Fintype d] in
lemma rational_step (x : d → GaussRat) (q : ℚ) (hq : 0 ≤ q) :
    ∃ (n : ℕ) (y : d → GaussRat), n • twice y = q • Width.sq x := by
  have hd : 0 < (q.den:ℚ) := by exact_mod_cast q.den_pos
  refine ⟨2*q.den*q.num.toNat, (2*(q.den:ℚ))⁻¹ • x, ?_⟩
  rw [twice, Width.sq_smul, ← Nat.cast_smul_eq_nsmul ℚ, ← mul_smul, ← mul_smul]
  have he : (q.num.toNat:ℚ) = (q.num:ℚ) := by
    exact_mod_cast Int.toNat_of_nonneg (Rat.num_nonneg.mpr hq)
  congr 1
  rw [Nat.cast_mul, he, Nat.cast_mul, Nat.cast_ofNat]
  refine Eq.trans ?_ q.num_div_den
  field_simp

universe u

include J in
lemma square (W : Width d) (x : d → GaussRat) (q : ℚ) (hq : 0 ≤ q) :
    let V := W + q • Width.sq x
    let U := V + q • Width.sq x
    ∃ (a b : Arrow W V) (c e : Arrow V U),
      ∀ {R : Ac.{u}} {T : Target R} {D} {A : Diagram d R},
        T.Effective → IsPencil T D A → W ∈ D → V ∈ D → U ∈ D →
          PencilShort T A a b c e := by
  intro V U
  obtain ⟨n,y,h⟩ := rational_step x q hq
  let s := symbol (sqS 0 y) ^ n
  let t := symbol (sqT 0 y) ^ n
  have sw : s.width = q • Width.sq x := by simp [s, width_pow, width_symbol, h]
  have tw : t.width = q • Width.sq x := by simp [t, width_pow, width_symbol, h]
  refine ⟨arr s (by rw [sw]), arr t (by rw [tw]), -arr t (by rw [tw]), arr s (by rw [sw]), ?_⟩
  intro R T D A ht ha hw hv hu
  rw [PencilShort, ha.neg hv hu]
  apply exact_pair J ht ha hw hv hu
  apply J.power_square y n
  · exact symbol_at ..
  · exact symbol_at ..
  · rw [symbol_at, symbol_at]
  · rw [symbol_at, symbol_at]

universe v

/-- Inputs required from geometry (and width linear algebra). -/
structure Ready : Prop where
  deck (d : Type) [Fintype d] : ∃ (C : Ac.{v}) (_ : Abel C), Nonempty (Deck d C)
  split (d : Type) [Fintype d] : SplitSquares d

theorem Ready.completed (h : Ready) (ht : T.Effective) (hd : IsDomain D) :
    CoreExtension T D (completed D) := by
  obtain ⟨_,_,⟨J⟩⟩ := h.deck d
  exact transfer J ht (front hd) hd.completed subset_completed
    (fun _ => completed_pos J (h.split d) hd)

theorem Ready.coreAPI (h : Ready) : CoreAPI.{u} where
  extend {d} _ _ _ ht := by
    obtain ⟨_,_,⟨J⟩⟩ := h.deck d
    exact transfer J ht integer_front .univ (Set.subset_univ _)
      (fun W _ => Deck.integer_all (J.vb_line W))

theorem Ready.pencilExtension (h : Ready) : PencilExtension.{u} where
  lift ht ha := (h.completed ht ha.domain).lift (isPencil_iff_isCore.mp ha).2
  full ht hd := (h.completed ht hd).full
  faithful ht hd := (h.completed ht hd).faithful
  short ht hd := (h.completed ht hd).short
  arrow ht hd := (h.completed ht hd).arrow
  square {d} _ W x q hq := by
    obtain ⟨_,_,⟨J⟩⟩ := h.deck d
    exact square (J := J) W x q hq
  square_twice {d} _ _ _ _ _ _ _ ht ha hw hv hu := by
    obtain ⟨_,_,⟨J⟩⟩ := h.deck d
    exact exact_pair J ht ha hw hv hu (square_pair J _ _)
  twist {d} _ _ _ _ _ _ _ ht ha he := by
    obtain ⟨_,_,⟨J⟩⟩ := h.deck d
    exact twist (J := J) ht ha he
  subst {d} _ _ _ _ _ _ _ _ _ ht ha he := by
    obtain ⟨_,_,⟨J⟩⟩ := h.deck d
    exact substitution (J := J) ht ha he

end OAI.NumberTheory.Langlands.ED.Section
