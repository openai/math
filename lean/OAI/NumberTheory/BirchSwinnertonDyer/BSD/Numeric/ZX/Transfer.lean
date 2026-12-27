module

public import Mathlib.Basic.Sign.Defs
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Trace.Cycles.Cycles
public import Mathlib.FieldTheory.AlgebraicClosure
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Numeric.ZX.Project

/-!
# Quantifiers and algebraic specialization

* Semialgebraic predicates (`SA`) remain `SA` under quantification over
  ℝ, ℂ and finite tuples thereof. Straightforward reduction to `projects`.
* A satisfiable `SA` predicate on any tuple of reals (no need to manage
  arities) has an algebraic witness (`SA.point`).
-/

set_option autoImplicit false

@[expose] public noncomputable section

/-!
## Coordinate-polynomial maps over the real algebraic numbers

Here `Reg f` means each output coordinate of `f` is polynomial
(in the given input coordinates). We want a very lightweight calculus
of semialgebraic sets and regular substitutions; e.g., `Reg.snd`
for second projection on any product space.
-/

namespace OAI.NumberTheory.BirchSwinnertonDyer

namespace BSD.Numeric.ZX

open BSDSpec.Trace.Cycles

class Coords (X : Type) where
  indices : Type
  read : indices → X → ℝ

open Coords

instance : Coords ℝ where
  indices := Unit
  read _ x := x

instance : Coords ℂ where
  indices := Bool
  read i z := if i then z.re else z.im

variable {X Y Z : Type} [Coords X] [Coords Y] [Coords Z] {I : Type}

instance : Coords (X × Y) where
  indices := indices X ⊕ indices Y
  read := Sum.elim (fun i x ↦ read i x.1) (fun i x ↦ read i x.2)

instance : Coords (I → X) where
  indices := I × indices X
  read i x := read i.2 (x i.1)

/-- Coordinate-polynomial with algebraic coefficients. -/
def Reg (f : X → Y) : Prop :=
  ∀ i, Poly read algR (fun x ↦ read i (f x))

namespace Reg

lemma self : Reg (fun x : X ↦ x) := fun i ↦ .var i

lemma comp {g : Y → Z} (hg : Reg g) {f : X → Y} (hf : Reg f) :
    Reg (fun x ↦ g (f x)) := by
  have aux {p : Y → ℝ} (hp : Poly read algR p) : Poly read algR (fun x ↦ p (f x)) := by
    induction hp with
    | var i => exact hf i
    | const hc => exact .const hc
    | add _ _ a b => exact a.add b
    | mul _ _ a b => exact a.mul b
  exact fun i ↦ aux (hg i)

lemma fst : Reg (fun x : X × Y ↦ x.1) := fun i ↦ .var (Sum.inl i)
lemma snd : Reg (fun x : X × Y ↦ x.2) := fun i ↦ .var (Sum.inr i)

lemma prev {f : X → Y} (hf : Reg f) : Reg (fun x : X × Z ↦ f x.1) := hf.comp fst

lemma pair {f : X → Y} {g : X → Z} (hf : Reg f) (hg : Reg g) :
    Reg (fun x ↦ (f x, g x)) := by
  rintro (i | i)
  · exact hf i
  · exact hg i

lemma app {f : X → I → Y} (hf : Reg f) (i : I) : Reg (fun x ↦ f x i) :=
  fun j ↦ hf (i, j)

lemma pi {f : X → I → Y} (hf : ∀ i, Reg (fun x ↦ f x i)) : Reg f :=
  fun i ↦ hf i.1 i.2

lemma coord {f : X → Y} (hf : Reg f) (i : indices Y) : Reg (fun x ↦ read i (f x)) :=
  fun _ ↦ hf i

/-! ### Real -/

section

variable {f g : X → ℝ}

lemma poly (hf : Reg f) : Poly read algR f := hf ()

lemma const {c : ℝ} (hc : algR c) : Reg (fun _ : X ↦ c) :=
  fun _ ↦ .const hc

lemma zero : Reg (fun _ : X ↦ (0 : ℝ)) := const isAlgebraic_zero

lemma one : Reg (fun _ : X ↦ (1 : ℝ)) := const isAlgebraic_one

lemma add (hf : Reg f) (hg : Reg g) : Reg (fun x ↦ f x + g x) :=
  fun _ ↦ hf.poly.add hg.poly

lemma mul (hf : Reg f) (hg : Reg g) : Reg (fun x ↦ f x * g x) :=
  fun _ ↦ hf.poly.mul hg.poly

lemma neg (hf : Reg f) : Reg (fun x ↦ -f x) := by
  simpa using (const isAlgebraic_one.neg).mul hf

lemma sub (hf : Reg f) (hg : Reg g) : Reg (fun x ↦ f x - g x) := by
  simpa [sub_eq_add_neg] using hf.add hg.neg

lemma sum {f : X → I → ℝ} (s : Finset I) (hf : ∀ i, Reg (fun x ↦ f x i)) :
    Reg (fun x ↦ ∑ i ∈ s, f x i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa only [Finset.sum_empty] using (zero (X := X))
  | @insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact (hf i).add ih

end

/-! ### Complex -/

variable {f g : X → ℂ}

lemma re (hf : Reg f) : Reg (fun x ↦ (f x).re) := hf.coord true
lemma im (hf : Reg f) : Reg (fun x ↦ (f x).im) := hf.coord false

lemma complex (hre : Reg (fun x ↦ (f x).re)) (him : Reg (fun x ↦ (f x).im)) : Reg f := by
  rintro (_ | _)
  · exact him.poly
  · exact hre.poly

lemma constC {c : ℂ} (hc : algC c) : Reg (fun _ : X ↦ c) :=
  complex (const hc.1) (const hc.2)

lemma zeroC : Reg (fun _ : X ↦ (0 : ℂ)) :=
  constC ⟨isAlgebraic_zero, isAlgebraic_zero⟩

lemma addC (hf : Reg f) (hg : Reg g) : Reg (fun x ↦ f x + g x) :=
  complex (hf.re.add hg.re) (hf.im.add hg.im)

lemma mulC (hf : Reg f) (hg : Reg g) : Reg (fun x ↦ f x * g x) := by
  apply complex
  · simp only [Complex.mul_re]
    exact (hf.re.mul hg.re).sub (hf.im.mul hg.im)
  · simp only [Complex.mul_im]
    exact (hf.re.mul hg.im).add (hf.im.mul hg.re)

lemma sumC {f : X → I → ℂ} (s : Finset I) (hf : ∀ i, Reg (fun x ↦ f x i)) :
    Reg (fun x ↦ ∑ i ∈ s, f x i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa only [Finset.sum_empty] using (zeroC (X := X))
  | @insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact (hf i).addC ih

end Reg

/-! ### Semialgebraic predicates -/

open SignType

def fns (X : Type) [Coords X] : Subring (X → ℝ) where
  carrier := {f | Reg f}
  zero_mem' := Reg.zero
  one_mem' := Reg.one
  add_mem' := Reg.add
  neg_mem' := Reg.neg
  mul_mem' := Reg.mul

lemma isReg (f : fns X) : Reg f.val := f.property

/-- Determined by finitely many sign tests (over the real algebraic numbers). -/
def SA (p : X → Prop) : Prop :=
  ∃ s : Finset (fns X), ∀ x y,
    (∀ f ∈ s, sign (f.val x) = sign (f.val y)) → (p x ↔ p y)

namespace SA

variable {p q : X → Prop}

lemma comp {q : Y → Prop} (h : SA q) {f : X → Y} (hf : Reg f) :
    SA (fun x ↦ q (f x)) := by
  classical
  obtain ⟨s, hs⟩ := h
  let pull (g : fns Y) : fns X := ⟨_, (isReg g).comp hf⟩
  refine ⟨s.image pull, fun x y h ↦ hs _ _ (fun g hg ↦ ?_)⟩
  exact h (pull g) (Finset.mem_image_of_mem pull hg)

lemma congr (hp : SA p) (h : ∀ x, p x ↔ q x) : SA q :=
  (funext fun x ↦ propext (h x) : p = q) ▸ hp

lemma neg (hp : SA p) : SA (fun x ↦ ¬ p x) := by
  obtain ⟨s, hs⟩ := hp
  exact ⟨s, fun x y h ↦ (hs x y h).not⟩

lemma and (hp : SA p) (hq : SA q) : SA (fun x ↦ p x ∧ q x) := by
  classical
  obtain ⟨s, hs⟩ := hp
  obtain ⟨t, ht⟩ := hq
  exact ⟨s ∪ t, fun x y h ↦ and_congr
    (hs x y (fun _ hf ↦ h _ (Finset.mem_union_left _ hf)))
    (ht x y (fun _ hf ↦ h _ (Finset.mem_union_right _ hf)))⟩

lemma imp (hp : SA p) (hq : SA q) : SA (fun x ↦ p x → q x) :=
  (hp.and hq.neg).neg.congr fun _ ↦ by simp

lemma allFin [Fintype I] {P : X → I → Prop}
    (h : ∀ i, SA (fun x ↦ P x i)) : SA (fun x ↦ ∀ i, P x i) := by
  classical
  choose s hs using h
  refine ⟨Finset.univ.biUnion s, fun x y h ↦ forall_congr' fun i ↦ hs i x y ?_⟩
  intro f hf
  exact h f (Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _, hf⟩)

lemma exFin [Fintype I] {P : X → I → Prop}
    (h : ∀ i, SA (fun x ↦ P x i)) : SA (fun x ↦ ∃ i, P x i) :=
  (allFin (P := fun x i ↦ ¬ P x i) (fun i ↦ (h i).neg)).neg.congr fun _ ↦ by simp

end SA

namespace Reg

variable {f g : X → ℝ}

lemma lt (hf : Reg f) (hg : Reg g) : SA (fun x ↦ f x < g x) := by
  let t : fns X := ⟨_, hg.sub hf⟩
  refine ⟨{t}, fun x y h ↦ ?_⟩
  have e : sign (g x - f x) = sign (g y - f y) := h t (Finset.mem_singleton_self _)
  dsimp only
  rw [← sub_pos, ← sign_eq_one_iff, e, sign_eq_one_iff, sub_pos]

lemma le (hf : Reg f) (hg : Reg g) : SA (fun x ↦ f x ≤ g x) :=
  (hg.lt hf).neg.congr fun _ ↦ not_lt

lemma eq (hf : Reg f) (hg : Reg g) : SA (fun x ↦ f x = g x) :=
  ((hf.le hg).and (hg.le hf)).congr fun _ ↦ le_antisymm_iff.symm

lemma eqC {f g : X → ℂ} (hf : Reg f) (hg : Reg g) : SA (fun x ↦ f x = g x) :=
  ((hf.re.eq hg.re).and (hf.im.eq hg.im)).congr fun _ ↦ Complex.ext_iff.symm

end Reg

end BSD.Numeric.ZX

/-! ## Second half -/

namespace BSD.Numeric.ZX

open BSDSpec.Trace.Cycles
open Polynomial SignType Coords

/-- Closed under projection along this factor. -/
class Quant (B : Type) [Coords B] : Prop where
  project {A : Type} [Coords A] {p : A → B → Prop} :
    SA (fun x : A × B ↦ p x.1 x.2) → SA (fun a ↦ ∃ b, p a b)

variable {A B D : Type} [Coords A] [Coords B] [Coords D]

lemma SA.ex [Quant B] {p : A → B → Prop} :
    SA (fun x : A × B ↦ p x.1 x.2) → SA (fun a ↦ ∃ b, p a b) :=
  Quant.project

lemma SA.all [Quant B] {p : A → B → Prop} (h : SA (fun x : A × B ↦ p x.1 x.2)) :
    SA (fun a ↦ ∀ b, p a b) :=
  (SA.ex (p := fun a b ↦ ¬ p a b) h.neg).neg.congr fun _ ↦ by simp

private def atPt (a : A) : fns A →+* ℝ :=
  (Pi.evalRingHom _ a).comp (fns A).subtype

private lemma toPoly {f : A × ℝ → ℝ} (hf : Poly read algR f) :
    ∃ p : Polynomial (fns A), ∀ a b, (p.map (atPt a)).eval b = f (a, b) := by
  induction hf with
  | var i =>
    rcases i with i | i
    · refine ⟨C ⟨read i, Reg.self.coord i⟩, fun a b ↦ ?_⟩
      rw [map_C, eval_C]
      rfl
    · refine ⟨X, fun a b ↦ ?_⟩
      rw [map_X, eval_X]
      rfl
  | const hc =>
    refine ⟨C ⟨_, Reg.const hc⟩, fun a b ↦ ?_⟩
    rw [map_C, eval_C]
    rfl
  | add _ _ h k =>
    obtain ⟨p, h⟩ := h
    obtain ⟨q, k⟩ := k
    exact ⟨p + q, fun a b ↦ by simp [h, k]⟩
  | mul _ _ h k =>
    obtain ⟨p, h⟩ := h
    obtain ⟨q, k⟩ := k
    exact ⟨p * q, fun a b ↦ by simp [h, k]⟩

instance : Quant ℝ where
  project {A} _ {p} h := by
    classical
    obtain ⟨s, hs⟩ := h
    choose P eq using (fun f : fns (A × ℝ) ↦ toPoly (isReg f).poly)
    obtain ⟨t, ht⟩ := projects (s.image P)
    have transfer (x y : A) (h : ∀ f ∈ t, sign (f.val x) = sign (f.val y)) :
        (∃ a, p x a) → ∃ b, p y b := by
      rintro ⟨a, ha⟩
      obtain ⟨b, hb⟩ := ht (atPt x) (atPt y) h a
      refine ⟨b, (hs (x, a) (y, b) ?_).mp ha⟩
      intro f hf
      rw [← eq, ← eq]
      exact hb _ (Finset.mem_image_of_mem _ hf)
    exact ⟨t, fun x y h ↦ ⟨transfer x y h, transfer y x fun f hf ↦ (h f hf).symm⟩⟩

instance [Quant B] [Quant D] : Quant (B × D) where
  project {A} _ {p} h := by
    have k : SA (fun a ↦ ∃ b d, p a (b, d)) :=
      SA.ex (SA.ex (h.comp (Reg.fst.prev.pair (Reg.snd.prev.pair Reg.snd))))
    simpa using k

private lemma of_surjective [Quant B] {f : B → D} (hf : Reg f) (surj : Function.Surjective f) :
    Quant D where
  project {A} _ {p} h := by
    have k : SA (fun a ↦ ∃ b, p a (f b)) :=
      SA.ex (h.comp (Reg.fst.pair (hf.comp Reg.snd)))
    exact k.congr fun _ ↦ surj.exists.symm

instance : Quant ℂ := by
  let f : ℝ × ℝ → ℂ := fun x ↦ ⟨x.1, x.2⟩
  exact of_surjective (f := f) (Reg.complex Reg.fst Reg.snd) fun z ↦ ⟨⟨z.re, z.im⟩, rfl⟩

instance [Quant B] (n : ℕ) : Quant (Fin n → B) := by
  induction n with
  | zero =>
    let f : ℝ → Fin 0 → B := fun _ ↦ Fin.elim0
    exact of_surjective (f := f) (Reg.pi (fun i ↦ Fin.elim0 i))
      (fun _ ↦ ⟨0, funext fun i ↦ Fin.elim0 i⟩)
  | succ n ih =>
    let f : B × (Fin n → B) → Fin (n + 1) → B := fun x ↦ Fin.cons x.1 x.2
    refine of_surjective (f := f) (Reg.pi ?_) fun y ↦ ⟨⟨_, _⟩, Fin.cons_self_tail y⟩
    intro i
    cases i using Fin.cases
    · exact Reg.fst
    · exact Reg.snd.app _

/-! ### Algebraic points -/

open Filter Topology

private lemma down (K : Type) [Field K] [Algebra K ℝ] {x : ℝ}
    (h : IsAlgebraic (algebraicClosure K ℝ) x) : IsAlgebraic K x :=
  h.restrictScalars K

private lemma atTrans {x : ℝ} (hx : ¬ algR x) (f : fns ℝ) :
    ∀ᶠ y in 𝓝 x, sign (f.val y) = sign (f.val x) := by
  let K := algebraicClosure ℚ ℝ
  have repr {g : ℝ → ℝ} (h : Poly read algR g) :
      Continuous g ∧ ∃ p : Polynomial K, ∀ t, g t = aeval t p := by
    induction h with
    | var i => exact ⟨continuous_id, X, fun t ↦ (aeval_X t).symm⟩
    | const hc =>
      refine ⟨continuous_const, C ⟨_, mem_algebraicClosure_iff.mpr hc⟩, fun t ↦ ?_⟩
      rw [aeval_C]
      rfl
    | add _ _ h k =>
      obtain ⟨c, p, h⟩ := h
      obtain ⟨d, q, k⟩ := k
      exact ⟨c.add d, p + q, fun t ↦ by simp [h, k]⟩
    | mul _ _ h k =>
      obtain ⟨c, p, h⟩ := h
      obtain ⟨d, q, k⟩ := k
      exact ⟨c.mul d, p * q, fun t ↦ by simp [h, k]⟩
  obtain ⟨cv, p, h⟩ := repr (isReg f).poly
  by_cases e : p = 0
  · simp [h, e]
  apply cv.continuousAt.tendsto.eventually (sign_eventually ?_)
  rw [h]
  exact fun h' ↦ hx (down ℚ ⟨p, e, h'⟩)

private lemma onePoint {p : ℝ → Prop} (hp : SA p) (hex : ∃ x, p x) :
    ∃ y, p y ∧ algR y := by
  obtain ⟨x, hx⟩ := hex
  by_cases ha : algR x
  · exact ⟨x, hx, ha⟩
  obtain ⟨s, hs⟩ := hp
  have ev : ∀ᶠ y in 𝓝 x, p y := by
    have e : ∀ᶠ y in 𝓝 x, ∀ f ∈ s, sign (f.val y) = sign (f.val x) :=
      (eventually_all_finset _).mpr fun f _ ↦ atTrans ha f
    exact e.mono fun y hy ↦ (hs y x hy).mpr hx
  obtain ⟨_, ⟨r, rfl⟩, h⟩ :=
    ((mem_closure_iff_frequently.mp (Rat.denseRange_cast x)).and_eventually ev).exists
  exact ⟨_, h, isAlgebraic_algebraMap r⟩

variable {I : Type}

private lemma finitePoint (s : Finset I) {p : (I → ℝ) → Prop} (hp : SA p)
    (x : I → ℝ) (hx : p x) (ha : ∀ i ∉ s, algR (x i)) :
    ∃ y, p y ∧ ∀ i, algR (y i) := by
  classical
  induction s using Finset.induction_on generalizing p x with
  | empty => exact ⟨x, hx, fun i ↦ ha i (by simp)⟩
  | @insert i s _ ih =>
    let u (x : I → ℝ) (b : ℝ) (j : I) := if j = i then b else x j
    have hu : Reg (fun z : (I → ℝ) × ℝ ↦ u z.1 z.2) := by
      apply Reg.pi
      intro j
      by_cases h : j = i
      · simp only [u, _root_.ite_eq_left h]; exact Reg.snd
      · simp only [u, _root_.ite_eq_right h]; exact Reg.fst.app j
    let q x := ∃ b, p (u x b)
    have hq : SA q := SA.ex (hp.comp hu)
    have hx' : q (u x 0) := by
      have e : u (u x 0) (x i) = x := by
        funext j
        by_cases h : j = i <;> simp [u, h]
      exact ⟨x i, e.symm ▸ hx⟩
    have ha' : ∀ j ∉ s, algR (u x 0 j) := by
      intro j hj
      unfold u
      split
      · exact isAlgebraic_zero
      · rename_i hn
        exact ha j (by simp [hn, hj])
    obtain ⟨y, hy, ay⟩ := ih hq _ hx' ha'
    have h : SA (fun b ↦ p (u y b)) :=
      (hp.comp hu).comp ((Reg.pi (f := fun _ ↦ y) (fun j ↦ Reg.const (ay j))).pair Reg.self)
    obtain ⟨b, hb, ab⟩ := onePoint h hy
    refine ⟨u y b, hb, fun j ↦ ?_⟩
    unfold u
    split
    · exact ab
    · exact ay _

theorem SA.point {p : (I → ℝ) → Prop} (hp : SA p) (hex : ∃ x, p x) :
    ∃ y, p y ∧ ∀ i, algR (y i) := by
  classical
  obtain ⟨x, hx⟩ := hex
  let u (s : Finset I) (i : I) := if i ∈ s then x i else 0
  have stable {f : (I → ℝ) → ℝ} (h : Poly read algR f) :
      ∀ᶠ s in atTop, f (u s) = f x := by
    induction h with
    | var j =>
      filter_upwards [eventually_ge_atTop {j.1}] with s hs
      exact _root_.ite_eq_left (show j.1 ∈ s from hs (Finset.mem_singleton_self _))
    | const _ => exact Eventually.of_forall fun _ ↦ rfl
    | add _ _ h k => exact (h.and k).mono fun _ e ↦ congrArg₂ _ e.1 e.2
    | mul _ _ h k => exact (h.and k).mono fun _ e ↦ congrArg₂ _ e.1 e.2
  obtain ⟨t, ht⟩ := hp
  have ev : ∀ᶠ s in atTop, ∀ f ∈ t, f.val (u s) = f.val x :=
    (eventually_all_finset _).mpr fun f _ ↦ stable (isReg f).poly
  obtain ⟨s, hs⟩ := ev.exists
  have h := (ht (u s) x fun f hf ↦ congrArg _ (hs f hf)).mpr hx
  apply finitePoint s ⟨t, ht⟩ _ h
  intro i hi
  rw [show u s i = 0 from _root_.ite_eq_right hi]
  exact isAlgebraic_zero

end BSD.Numeric.ZX

end OAI.NumberTheory.BirchSwinnertonDyer
