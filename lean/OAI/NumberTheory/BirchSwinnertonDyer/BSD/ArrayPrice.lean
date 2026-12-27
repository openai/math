module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Flat.TF.TFKind
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.Factor
public import Mathlib.Data.EReal.Inv

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD

open Flat H

/-! Prices in nats.

There are three levels.

* `TF.eval`: extend the finite functional to finite scored arrays, using
  powers and lower bounds on the total score on a rectangular sector.
* `TF.price`: extend to infinite arrays by taking sup over finite
  subrectangles.
* `Factor.price`: sum over labels, then use the infinite price.

In all levels zero gets minus infinity. For infinite arrays the price
may be plus infinity. Many comparison lemmas can be stated directly in
extended reals without finiteness assumptions, but in applications one
usually aims for a real cost. -/

variable {P Q K I J Λ : Type} [Field K]

namespace H

/-- Include finite-array values in extended reals. -/
def wbIncl : WithBot ℝ ↪o EReal :=
  let f : WithBot ℝ → EReal := WithBot.map (WithTop.some : ℝ → WithTop ℝ)
  OrderEmbedding.ofStrictMono f (StrictMono.withBot_map WithTop.coe_strictMono)

@[simp] lemma wbIncl_bot : wbIncl ⊥ = ⊥ := rfl
@[simp] lemma wbIncl_coe (x : ℝ) : wbIncl x = x := rfl
@[simp] lemma wbIncl_zero : wbIncl 0 = 0 := rfl

@[simp] lemma wbIncl_add (x y : WithBot ℝ) :
    wbIncl (x + y) = wbIncl x + wbIncl y := by
  induction x <;> induction y <;> simp [←WithBot.coe_add]

@[simp] lemma wbIncl_ne_top (x : WithBot ℝ) :
    wbIncl x ≠ ⊤ := by induction x <;> simp

@[simp] lemma wbIncl_le_coe {x : WithBot ℝ} {y : ℝ} : wbIncl x ≤ y ↔ x ≤ y :=
  wbIncl.le_iff_le (b := ↑y)

@[simp] lemma coe_le_wbIncl {x : WithBot ℝ} {y : ℝ} : (y:EReal) ≤ wbIncl x ↔ (y:WithBot ℝ) ≤ x :=
  wbIncl.le_iff_le (a := ↑y)

end H

namespace Flat.TF

/-- Raw price lower bound exhibited by some power and rectangle. -/
def Test (p : TF P K) {I : Type} [Finite I] (L : Layout P I)
    (a : I → K) (z : WithBot ℝ) : Prop :=
  ∃ (N : Type) (_ : Fintype N) (_ : Nonempty N)
    (s : Set (N → I)) (c : ℝ),
    (Format.pi fun _ => L.fmt).Rect s ∧
    (∀ i ∈ s, c ≤ ∑ n, L.score (i n)) ∧
    Fintype.card N • z ≤
      p.on (Format.pi fun _ => L.fmt) (s.indicator fun i => ∏ n, a (i n)) + c

/-- Value of finite scored array -/
def eval (p : TF P K) {I : Type} [Finite I] (L : Layout P I) (a : I → K) : WithBot ℝ :=
  sSup {z | p.Test L a z}

/-- Price of an arbitrary array -/
def price (p : TF P K) (L : Layout P I) (a : I → K) : EReal :=
  ⨆ (s : Set I) (_ : Finite s) (hs : L.fmt.Rect s),
    wbIncl (p.eval (L.sub hs) (fun i => a i))

lemma eval_sub_le_price (p : TF P K) (L : Layout P I) (a : I → K)
    {s : Set I} [Finite s] (hs : L.fmt.Rect s) :
    wbIncl (p.eval (L.sub hs) (fun i => a i)) ≤ p.price L a :=
  le_iSup_of_le s (le_iSup_of_le inferInstance (le_iSup_of_le hs le_rfl))

lemma price_le {p : TF P K} {L : Layout P I} {a : I → K} {z : EReal}
    (h : ∀ (s : Set I) [Finite s] (hs : L.fmt.Rect s),
      wbIncl (p.eval (L.sub hs) (fun i => a i)) ≤ z) :
    p.price L a ≤ z :=
  iSup_le fun _ => iSup_le fun _ => iSup_le (h _)

end Flat.TF

namespace H

namespace Factor

/-- Sum out the labels in a representative, and take price.
Use `price_of` for the corresponding statement on any representative. -/
def price [Finite Λ] (A : Factor P K Λ) (p : TF P K) : EReal :=
  p.price A.repr.layout (fun i => ∑ᶠ l, A.repr.entry l i)

variable [Finite Λ]

/-- Real cost (junk unless Bdd). -/
def cost (A : Factor P K Λ) (p : TF P K) : ℝ := (A.price p).toReal

/-- Has a real cost -/
structure Bdd (A : Factor P K Λ) (p : TF P K) : Prop where
  ne_bot : A.price p ≠ ⊥
  ne_top : A.price p ≠ ⊤

variable {A B : Factor P K Λ} {p : TF P K}

theorem Bdd.price_eq (h : A.Bdd p) : A.price p = (A.cost p : EReal) :=
  (EReal.coe_toReal h.ne_top h.ne_bot).symm

theorem bdd_of_eq {c : ℝ} (h : A.price p = c) : A.Bdd p :=
  ⟨by simp [h], by simp [h]⟩

theorem cost_of_eq {c : ℝ} (h : A.price p = c) : A.cost p = c := by simp [cost,h]

theorem Bdd.le_iff (h : A.Bdd p) {c : ℝ} : A.price p ≤ c ↔ A.cost p ≤ c := by
  rw [h.price_eq,EReal.coe_le_coe_iff]

theorem Bdd.ge_iff (h : A.Bdd p) {c : ℝ} : (c:EReal) ≤ A.price p ↔ c ≤ A.cost p := by
  rw [h.price_eq,EReal.coe_le_coe_iff]

theorem Bdd.transfer (h : A.Bdd p) {a b : ℝ}
    (lo : A.price p + a ≤ B.price p) (hi : B.price p ≤ A.price p + b) :
    B.Bdd p ∧ B.cost p - A.cost p ∈ Set.Icc a b := by
  rw [h.price_eq,←EReal.coe_add] at lo hi
  have hb : B.Bdd p :=
    ⟨(lt_of_lt_of_le (by simp) lo).ne', (lt_of_le_of_lt hi (by simp [-EReal.coe_add])).ne⟩
  exact ⟨hb, le_sub_iff_add_le'.mpr (hb.ge_iff.mp lo),
    sub_le_iff_le_add'.mpr (hb.le_iff.mp hi)⟩

end Factor
end H
end OAI.NumberTheory.BirchSwinnertonDyer.BSD
