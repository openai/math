module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical.Narrow.Family.World.Lift
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical.Engine
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical.World.WorldSignal
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical.Assembly.Basic

/-!
Base Summary
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical

namespace Narrow

open Oscillator Literal OC Filter
open scoped NNRat

variable {p : ℕ} [Fact p.Prime] {N M L Ω : Type} {Ls : Ω → Type} {κ : Casting Ls L}
variable [Finite L] [∀ n, Finite (Ls n)]

namespace Family

variable {A : Family p N κ} {u v w : A.World}
variable {X Y Z : Raw p Ls} {x : Book N} {S : A.Basket} {t a b : ℝ}

namespace World

lemma Live.at_site (h : w.Live t X) : w.LiveAt t X := h.1

lemma Val.at_site (h : w.Val t X b) : w.LiveAt t X := h.1.1

lemma Live.isOpen (h : w.Live t X) : w.Open X := h.1.isOpen

lemma LiveAt.add (h : w.LiveAt t X) (k : w.LiveAt t Y) : w.LiveAt t (X+Y) :=
  let ⟨r⟩ := (inferInstance : Nonempty A.Route)
  (h.via r).add (k.via r)

lemma LiveAt.neg (h : w.LiveAt t X) : w.LiveAt t (-X) :=
  let ⟨r⟩ := (inferInstance : Nonempty A.Route)
  (h.via r).neg

lemma LiveAt.mul (h : w.LiveAt t X) (k : w.LiveAt t Y) : w.LiveAt t (X*Y) :=
  let ⟨r⟩ := (inferInstance : Nonempty A.Route)
  (h.via r).mul (k.via r)

lemma Read.mono (h : w.Read x X b) (k : a ≤ b) : w.Read x X a :=
  fun _ g => h _ (g.trans_le k)

open Assembly Assembly.BaseLaw

variable [Engine] [Nontrivial N]

lemma val_sum (h : w.Val t X b) (k : w.Val t Y b) :
    w.Val t (X+Y) b := by
  apply val_back (h.at_site.add k.at_site)
  filter_upwards [h.future, k.future] with _ h k r
  exact (h r).add (k r)

lemma val_neg (h : w.Val t X b) : w.Val t (-X) b := by
  apply val_back h.at_site.neg
  filter_upwards [h.future] with _ h r
  exact (h r).neg

lemma val_mul (h : w.Val t X a) (k : w.Val t Y b) :
    w.Val t (X*Y) (a+b) := by
  apply val_back (h.at_site.mul k.at_site)
  filter_upwards [h.future, k.future] with _ h k r
  exact (h r).mul (k r)

lemma Live.plus (h : w.Live t X) (k : w.Live t Y) :
    w.Live t (X+Y) :=
  let ⟨b, h⟩ := h.lower
  let ⟨_, g, k⟩ := k.lower_le b
  (val_sum (Y := Y) (X := X) ⟨h.1, Read.mono h.2 g⟩ k).1

lemma sc_live {c} : w.Live t (Raw.sc A.rank c) :=
  let ⟨_, g⟩ := exists_grade c
  (Val.of_via (w := w) (t := t) (fun _ => Data.Val.sc g)).1

lemma sec_closed (h : w.Live t X) (α) : IsClosed {f | w.Secured α X f} := by
  refine IsSeqClosed.isClosed fun y _ k hy => read_back h.isOpen ?_
  filter_upwards [h.future, eventually_countable_forall.mpr fun i =>
    Read.future (k i)] with v hv k r
  exact (isClosed_secured (d := (A.stage r).rawData) (hv r) α).isSeqClosed (fun i => k i r) hy

lemma sec_convex (h : w.Live t X) (α) : Convex ℝ {f | w.Secured α X f} := by
  intro x hx y hy c d hc hd e
  apply read_back h.isOpen
  filter_upwards [h.future, Read.future hx, Read.future hy] with _ h k l r
  have z := convex_secured (d := (A.stage r).rawData) (h r) α
  exact z (x := x) (y := y) (k r) (l r) hc hd e

lemma baseLaw : BaseLaw A.data where
  cost_le := Cost.le
  cost_mono := Cost.mono
  cost_refl := Cost.refl
  cost_trans := Cost.trans
  live_ext k h := Live.extend h k
  read_ext _ k h := Read.extend h k
  read_reflect h k _ g q := affording (Live.isOpen h).step k fun _ _ l => l _ g q
  live_has h := (Live.lower h).imp fun _ h => h.2
  live_neg h :=
    let ⟨_, h⟩ := Live.lower h
    (val_neg h).1
  live_add := Live.plus
  live_mul h k :=
    let ⟨_, h⟩ := Live.lower h
    let ⟨_, k⟩ := Live.lower k
    (val_mul h k).1
  read_neg h k := by
    apply read_back (Live.at_site h).neg.isOpen
    filter_upwards [Live.future h, Read.future k] with _ h k r
    exact BaseLaw.read_neg (d := (A.stage r).rawData) (h r) (k r)

  read_mul h k x y := by
    apply read_back ((Live.at_site h).mul (Live.at_site k)).isOpen
    filter_upwards [Live.future h, Live.future k, Read.future x, Read.future y] with _ h k x y r
    exact BaseLaw.read_mul (d := (A.stage r).rawData) (h r) (k r) (x r) (y r)
  read_mono _ := Read.mono
  val_add := val_sum
  val_pow h k g := by
    apply val_back (Live.at_site h)
    filter_upwards [Live.future h, Val.future g] with _ h g r
    exact BaseLaw.val_pow (d := (A.stage r).rawData) (h r) k (g r)
  live_sc := sc_live
  read_sc g := Read.of_via (sc_live (t := 0)).isOpen fun r =>
    BaseLaw.read_sc (d := (A.stage r).rawData) g
  sc_zero := Raw.sc_zero A.rank
  sc_one := Raw.sc_one A.rank
  sc_add w t c d b := Val.of_via fun r => BaseLaw.sc_add (d := (A.stage r).rawData)
    (World.via w r) t c d b
  sc_mul w t c d b := Val.of_via fun r => BaseLaw.sc_mul (d := (A.stage r).rawData)
    (World.via w r) t c d b
  isClosed_secured := sec_closed
  convex_secured := sec_convex

end World

end Family

end Narrow

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical
