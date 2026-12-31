module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Wedge.Picture
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Wedge.Stripe
public import OAI.NumberTheory.Langlands.DG.DMap.DMap
public import OAI.NumberTheory.Langlands.PaymentCollect
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Wedge.Stripe.StripeLaw

/-!
# Priced pictures

One chosen price and charge, and a seed representation. Horizontal
moves of ticket values under billing (collection). Vertical production
of prices at boards is separate (see Pane).
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Wedge

open _root_.CategoryTheory DG

structure Badge (G : Graph) extends Picture G where
  price : Price C.triCat
  pay : C.Obj → ℂ

namespace Badge

open CategoryTheory.Langlands

variable {G H : Graph}

abbrev Capped (X : Badge G) (k : ℝ) : Prop :=
  X.price.Capped X.pay k

/-- Stripe test value on a ticket. -/
def value (X : Badge G) (a : Form.Ticket G) (s : Stripe) : Weight :=
  s.mark X.price X.pay (X.see a)

/-- Move across many pictures at a fixed scale. -/
def PaysAcross {I : Type*} (X : I → Badge G) (Y : I → Badge H) (r : ℝ) : Prop :=
  ∀ a, ∃ b, ∀ i s, (Y i).value b s = r • (X i).value a s

/-- Assert the mesh deficit inequality for reading X vs finer reading Y. -/
def Below (k : ℝ) (X Y : Badge G) : Prop :=
  ∀ a s, Coarser k (X.value a s) (Y.value a s)


set_option backward.isDefEq.lazyProjDelta false

lemma value_sends {X : Badge G} {Y : Badge H} {k} (cap : Y.Capped k)
    {a b} {f : X.C ⟶ Y.C} {r}
    (t : X.Sends Y.toPicture f a b)
    (h : f.Shows X.price Y.price r)
    (bill : f.collect r Y.pay = X.pay) (s) :
    Y.value b s = r • X.value a s :=
  (s.iso cap.charge t.some.symm).trans (s.shows cap.charge h
    ((f.collect_eq_iff_forall _ _ h.pos.ne').mp bill) _)

variable {I : Type*} {X : I → Badge G} {Y : I → Badge H}

lemma across {k} (cap : ∀ i, (Y i).Capped k)
    {f : ∀ i, (X i).C ⟶ (Y i).C} {r}
    (p : Picture.Pass (fun i => (X i).toPicture) (fun i => (Y i).toPicture) f)
    (h : ∀ i, (f i).Shows (X i).price (Y i).price r)
    (bill : ∀ i, (f i).collect r (Y i).pay = (X i).pay) :
    PaysAcross X Y r := by
  intro a
  obtain ⟨b,t⟩ := p a
  exact ⟨b, fun i => value_sends (cap i) (t i) (h i) (bill i)⟩

lemma PaysAcross.below {i j : I} {r k : ℝ} (e : PaysAcross X Y r) (pos : 0 < r)
    (g : Below k (Y i) (Y j)) :
    Below k (X i) (X j) := by
  intro a s
  obtain ⟨b,h⟩ := e a
  simpa only [h, smul_smul, inv_mul_cancel₀ pos.ne', one_smul] using
    (g b s).scale (inv_nonneg.mpr pos.le)

end Badge
end OAI.NumberTheory.Langlands.ArithmeticShtukas.Wedge
