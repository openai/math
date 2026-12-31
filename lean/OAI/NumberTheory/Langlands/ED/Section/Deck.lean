module

public import OAI.NumberTheory.Langlands.ED.PencilExtension
public import OAI.NumberTheory.Langlands.ED.RowLaws
import OAI.NumberTheory.Langlands.ConcreteBasic

/-!
# Setup for the section functor theorem

See Paper 2. We work axiomatically in an ambient abelian
category with a class of "bundles" (`Deck`, to be instantiated via the
geometry of the division tower). We use two geometric inputs (both from
ampleness):

* Copresentation: embeddings of bundles into sums of lines.
* Effacement by powers: a power of any section of the 2I-line, acting
  on the left of a bundle SES, extends across the middle.

From this we will deduce the section functor theorem, including the
generation statements, without cohomology in this step.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ED.Section

open scoped Ac
open Division Division.Laws

variable {d : Type} [Fintype d] [Division] [Laws] {C : Ac}

/-- A (possibly very thin) domain for a pencil module. -/
structure Front (D : Set (Width d)) : Prop where
  ne : D.Nonempty
  step {W} (h : W ∈ D) (i : d) : W + axis i ∈ D

/-- Basic ample width 2I. -/
def ample (d : Type) [Fintype d] : Width d := ∑ i, axis i

section Symbols

variable {W V : Width d}

omit [Laws] in
lemma width_symbol (f : Arrow W V) : (symbol f).width = V - W := by rw [sub_eq_add_neg]; rfl

lemma symbol_arr (z : Sec d) : symbol z.arr = z := by
  rcases z with ⟨V, f⟩
  have H {U} (g : Arrow 0 U) (h : U = V) (h' : symbol g = symbol f) :
      (⟨U, g⟩ : Sec d) = ⟨V, f⟩ := by subst U; rw [symbol_injective h']
  unfold symbol
  apply H
  · simp
  · rw [symbol_castArrow, symbol_tensor, symbol_id, mul_one]

/-- Place a symbol between two widths. -/
def arr (z : Sec d) (h : W + z.width = V) : Arrow W V :=
  castArrow (add_zero W) h (tensor (Division.id W) z.arr)

lemma symbol_at (z : Sec d) (h : W + z.width = V) : symbol (arr z h) = z := by
  rw [arr, symbol_castArrow, symbol_tensor, symbol_arr, symbol_id, one_mul]

omit [Laws] in
lemma width_one : (1 : Sec d).width = 0 := rfl

omit [Laws] in
lemma width_mul (x y : Sec d) : (x*y).width = x.width + y.width := rfl

lemma width_pow (x : Sec d) (n : ℕ) : (x^n).width = n • x.width := by
  induction n with
  | zero => rw [pow_zero, width_one, zero_smul]
  | succ n ih => rw [pow_succ, width_mul, ih, succ_nsmul]

end Symbols

variable [Abel C]

/-- Closed under extensions and retracts. -/
structure Closed (P : C → Prop) : Prop where
  retract {X Y} (h : P Y) (i : Mor X Y) (p : Mor Y X) (e : i ≫ₐ p = aid X) : P X
  extension {X Y Z} (h : P X) (k : P Z) {i : Mor X Y} {p : Mor Y Z}
    (s : ShortExactA i p) : P Y

/-- Exact on bundles. -/
structure Preserves (P : C → Prop) (F : AF C C) : Prop where
  obj {X} (hx : P X) : P (F X)
  short {X Y Z} (hx : P X) (hz : P Z) {i : Mor X Y} {p : Mor Y Z}
    (s : ShortExactA i p) : ShortExactA (F.map i) (F.map p)

/-- Iterated biproduct. -/
def copies (X : C) : ℕ → C
  | 0 => 0
  | n + 1 => bip X (copies X n)

/-- Package of geometric inputs. -/
structure Deck (d : Type) [Fintype d] (C : Ac) [Abel C] where
  vb : C → Prop
  closed : Closed vb
  line : Diagram d C
  vb_line (W) : vb (line W)
  bijective (W V) : Function.Bijective (fun f : Arrow W V => line.map f)
  line_id (W) : line.map (Division.id W) = aid _
  line_comp {U V W} (f : Arrow U V) (g : Arrow V W) :
    line.map (comp f g) = line.map f ≫ₐ line.map g
  line_add {U V} (f g : Arrow U V) : line.map (f+g) = line.map f + line.map g
  /-- Scalar actions as central natural transformations. -/
  scalar : K0 → AT (AF.id C) (AF.id C)
  scalar_line (a) (W) : line.map (a • Division.id W) = (scalar a).app (line W)
  power_square (x : d → GaussRat) (n : ℕ)
    {U V W} (f g : Arrow U V) (h k : Arrow V W)
    (hf : symbol f = symbol (sqS 0 x) ^ n)
    (hg : symbol g = symbol (sqT 0 x) ^ n)
    (hh : symbol h = symbol f)
    (hk : symbol k = symbol g) :
    ShortExactA (bip.lift (line.map f) (line.map g))
      (bip.desc (-line.map k) (line.map h))
  tensor (M : C) : AF C C
  preserves {M} (h : vb M) : Preserves vb (tensor M)
  exchange (M N) : AI ((tensor M).seq (tensor N)) ((tensor N).seq (tensor M))
  unit (M) : IsoA (tensor M (line 0)) M
  mul (W V) : IsoA (tensor (line W) (line V)) (line (W+V))
  mul_nat (W) {U V} (f : Arrow U V) :
    (tensor (line W)).map (line.map f) ≫ₐ (mul W V).hom =
      (mul W U).hom ≫ₐ line.map (Division.tensor (Division.id W) f)
  /-- Pullback along multiplication by a rational. -/
  rescale (q : ℚ) : ∃ F : AF C C, Preserves vb F ∧
    ∀ W, Nonempty (IsoA (F (line W)) (line ((q^2) • W)))
  /-- Copresentation by lines. -/
  embed {M} (h : vb M) (W) :
    ∃ (n k : ℕ) (i : Mor M (copies (line (W + n • ample d)) k))
      (N : C) (p : Mor _ N), vb N ∧ ShortExactA i p
  /-- Effacement by powers. -/
  efface {M N P} (hm : vb M) (hp : vb P)
    {i : Mor (tensor M (line 0)) N} {p : Mor N P} (s : ShortExactA i p)
    (z : Sec d) (hz : z.width = ample d) :
    ∃ (n : ℕ) (f : Arrow 0 (n • ample d)), symbol f = z^n ∧
      ∃ g, i ≫ₐ g = (tensor M).map (line.map f)

namespace Deck

/-- The extension- and retract-closure of the lines in D. -/
inductive Pos (J : Deck d C) (D : Set (Width d)) : C → Prop
  | line {W} (h : W ∈ D) : Pos J D (J.line W)
  | retract {X Y} (h : Pos J D Y) (i : Mor X Y) (p : Mor Y X) (e : i ≫ₐ p = aid X) :
      Pos J D X
  | extension {X Y Z} (h : Pos J D X) (k : Pos J D Z) {i : Mor X Y} {p : Mor Y Z}
      (s : ShortExactA i p) : Pos J D Y

variable {J : Deck d C} {D : Set (Width d)}

lemma Pos.vb {X} (h : J.Pos D X) : J.vb X := by
  induction h with
  | line _ => exact J.vb_line _
  | retract _ _ _ r h => exact J.closed.retract h _ _ r
  | extension _ _ s h k => exact J.closed.extension h k s

lemma closed_pos (J : Deck d C) (D) : Closed (J.Pos D) := ⟨.retract, .extension⟩

end Deck

namespace Deck

lemma axis_power (J : Deck d C) (j : d) (n : ℕ)
    {U V W} (f g : Arrow U V) (h k : Arrow V W)
    (hf : symbol f = symbol (s 0 j) ^ n)
    (hg : symbol g = symbol (t 0 j) ^ n)
    (hh : symbol h = symbol f)
    (hk : symbol k = symbol g) :
    ShortExactA (bip.lift (J.line.map f) (J.line.map g))
      (bip.desc (-J.line.map k) (J.line.map h)) := by
  classical
  apply J.power_square (Pi.single j 1) n f g h k _ _ hh hk
  · rw [sqS_single, symbol_castArrow, hf]
  · rw [sqT_single, symbol_castArrow, hg]

lemma symbol_s_eq (W V : Width d) (j : d) : symbol (s W j) = symbol (s V j) := by
  classical
  exact (symbol_s W j).trans (symbol_s V j).symm

lemma symbol_t_eq (W V : Width d) (j : d) : symbol (t W j) = symbol (t V j) := by
  classical
  exact (symbol_t W j).trans (symbol_t V j).symm

lemma axis_short (J : Deck d C) (W) (j : d) :
    ShortExactA (bip.lift (J.line.map (s W j)) (J.line.map (t W j)))
      (bip.desc (-J.line.map (t (W+axis j) j)) (J.line.map (s (W+axis j) j))) := by
  classical
  apply J.axis_power j 1
  · rw [pow_one]; apply symbol_s_eq
  · rw [pow_one]; apply symbol_t_eq
  · apply symbol_s_eq
  · apply symbol_t_eq

end Deck

variable {P : C → Prop} {X Y : C}

omit [Division] [Laws] in
lemma Closed.iso (h : Closed P) (hx : P X) (e : IsoA X Y) : P Y :=
  h.retract hx _ _ e.inv_hom

omit [Division] [Laws] in
lemma Closed.zero (h : Closed P) (hx : P X) : P 0 :=
  h.retract hx 0 0 (by rw [Mor.aid_zero, Mor.zero_seq])

omit [Division] [Laws] in
lemma Closed.bip (h : Closed P) (hx : P X) (hy : P Y) : P (bip X Y) :=
  h.extension hx hy (bip.short_inl X Y)

omit [Division] [Laws] in
lemma Closed.copies (h : Closed P) (hx : P X) (n : ℕ) : P (copies X n) := by
  induction n with
  | zero => exact h.zero hx
  | succ n ih => exact h.bip hx ih

namespace Deck

variable {J : Deck d C} {D : Set (Width d)}

lemma Pos.iso (hx : J.Pos D X) (e : IsoA X Y) : J.Pos D Y :=
  (J.closed_pos D).iso hx e

lemma Pos.bip (hx : J.Pos D X) (hy : J.Pos D Y) : J.Pos D (bip X Y) :=
  (J.closed_pos D).bip hx hy

lemma Pos.zero_left (hx : J.Pos D X) : J.Pos D 0 :=
  (J.closed_pos D).zero hx

lemma Pos.zero (h : D.Nonempty) : J.Pos D 0 :=
  let ⟨_,hw⟩ := h; Pos.zero_left (Pos.line hw)

lemma Pos.map (hx : J.Pos D X) {F : AF C C} (hF : Preserves J.vb F)
    (h : Closed P) (hl : ∀ W ∈ D, P (F (J.line W))) : P (F X) := by
  induction hx with
  | line hw => exact hl _ hw
  | retract _ i p e hx =>
    exact h.retract hx (F.map i) (F.map p)
      (by rw [← F.map_seq, e, F.map_aid])
  | extension hx hy s h₁ h₂ => exact h.extension h₁ h₂ (hF.short hx.vb hy.vb s)

lemma Pos.subset (hx : J.Pos D X) (h : Closed P) (hl : ∀ W ∈ D, P (J.line W)) : P X :=
  hx.map (F := AF.id C) ⟨fun h => h, fun {_ _ _} _ _ {_ _} s => s⟩ h hl

end Deck

end OAI.NumberTheory.Langlands.ED.Section
