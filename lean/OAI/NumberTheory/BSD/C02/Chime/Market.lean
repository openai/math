module

public import OAI.NumberTheory.BSD.C02.Chime.Core
public import OAI.NumberTheory.BSD.C02.Rot.NA
public import OAI.NumberTheory.RankCircuits.Mean

/-!
## Putting costs on bells

Bells over `α → Cp p` with finite nonempty label type `α` are here priced by
the scored-sector rule after summing over the label. This is done for each
temperature, with finite-part price means provided, then the divisibility
ultralimit is taken. Except for the ultralimit (real-valued due to the
hypotheses in each use), this is just finite-tensor or sector pricing; in
particular the estimates on any chosen representative of a bell come with
*uniform* error over hot prices.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BSD.C02

open Transcendence.Tensor RankCircuits RankCircuits.Bose ExtendedRiemannHypothesis Filter
open scoped Classical

variable {p : Nat.Primes} {α β : Type}

abbrev Rot.NA.rate {t} (P : Rot.Hot p t) : Bell.Rate p t where
  W := P.W
  v := _
  P := P.price
  val _ := rfl
  metric x y := by rw [Price.d, ← P.pair]; congr 1; ext; simp

namespace Bell

def Rate.ask {t} (P : Rate p t) (x : Dev (α → Cp p)) : EReal :=
  P.P.sector x.loc x.w fun i => ∑ᶠ a, x.val i a

structure Market (p : Nat.Primes) where
  mean (t : ℕ+) : Mean (Rot.Hot p t)

def Market.cost (M : Market p) (b : Bell p (α → Cp p)) : ℝ :=
  limUnder divF fun t => (M.mean t).avg fun P => (P.rate.ask (b.repr t)).toReal

/-- Comparison up to a finite constant. -/
def Pays {A : Type} [CommRing A] [Algebra (Cp p) A]
    (x y : Bell p A) : Prop := ∃ C : ℝ, y ≤ x * cash C


def Upper (x : Bell p (α → Cp p)) : Prop := Pays (record p id 0) x

def Lower (x : Bell p (α → Cp p)) : Prop := Pays x (record p id 0)

structure Safe (x : Bell p (α → Cp p)) : Prop where
  lower : x.Lower
  upper : x.Upper

namespace Pays
variable {A B : Type} [CommRing A] [Algebra (Cp p) A] [CommRing B] [Algebra (Cp p) B]
variable {x y z w : Bell p A}

lemma of_le (h : y ≤ x) : Pays x y := ⟨0, by simpa⟩

lemma refl (x : Bell p A) : Pays x x := .of_le le_rfl

lemma trans (h : Pays x y) (i : Pays y z) : Pays x z := by
  obtain ⟨a,h⟩ := h
  obtain ⟨b,i⟩ := i
  exact ⟨a+b, by rw [cash_add,← mul_assoc]; exact i.trans (mul_le_mul_left h _)⟩

lemma mul (h : Pays x y) (i : Pays z w) : Pays (x*z) (y*w) := by
  obtain ⟨a,h⟩ := h
  obtain ⟨b,i⟩ := i
  exact ⟨a+b, by rw [cash_add,mul_mul_mul_comm]; exact mul_le_mul' h i⟩

lemma send (h : Pays x y) (φ : A →ₐ[Cp p] B) : Pays (send φ x) (send φ y) := by
  obtain ⟨a,h⟩ := h
  exact ⟨a, by simpa using (Bell.send φ).monotone' h⟩


lemma move (h : Pays x y) (f : Site ≃ Site) (hf) : Pays (move f hf x) (move f hf y) := by
  obtain ⟨a,h⟩ := h
  exact ⟨a, by simpa using (Bell.move f hf).monotone' h⟩

lemma prod {ι : Type*} {s : Finset ι} {f g : ι → Bell p A}
    (h : ∀ i ∈ s, Pays (f i) (g i)) :
    Pays (∏ i ∈ s, f i) (∏ i ∈ s, g i) := by
  induction s using Finset.induction_on with
  | empty => simp [Pays.refl]
  | insert i s hi ih =>
    rw [Finset.forall_mem_insert] at h
    rw [Finset.prod_insert hi,Finset.prod_insert hi]
    exact h.1.mul (ih h.2)

end Pays

variable {x y z : Bell p (α → Cp p)}

lemma Upper.of_pays (h : x.Upper) (i : Pays x y) : y.Upper := Pays.trans h i

lemma Lower.of_pays (h : x.Lower) (i : Pays y x) : y.Lower := i.trans h

lemma Upper.mono (h : x.Upper) (i : y ≤ x) : y.Upper := h.of_pays (.of_le i)

lemma Lower.mono (h : x.Lower) (i : x ≤ y) : y.Lower := h.of_pays (.of_le i)

lemma Safe.sandwich (hx : x.Safe) (hz : z.Safe) (h : x ≤ y) (i : y ≤ z) :
    y.Safe := ⟨hx.lower.mono h,hz.upper.mono i⟩

lemma Safe.of_pays (h : x.Safe) (i : Pays y x) (j : Pays x y) :
    y.Safe := ⟨h.lower.of_pays i,h.upper.of_pays j⟩


lemma Safe.cash_mul (hx : x.Safe) (C) : (x * cash C).Safe :=
  hx.of_pays ⟨-C, by simp [mul_assoc,← cash_add]⟩ ⟨C,le_rfl⟩

variable [Finite α]

lemma upper_one : (1 : Bell p (α → Cp p)).Upper :=
  Pays.of_le (one_le_record p id 0)

lemma Upper.mul (h : x.Upper) (i : y.Upper) : (x*y).Upper := by
  simpa [Upper,(stock_record ..).idem] using Pays.mul h i

lemma Lower.mul (h : x.Lower) (i : y.Lower) : (x*y).Lower := by
  simpa [Lower,(stock_record ..).idem] using Pays.mul h i

lemma Safe.mul (hx : x.Safe) (hy : y.Safe) : (x*y).Safe :=
  ⟨hx.lower.mul hy.lower,hx.upper.mul hy.upper⟩

lemma Safe.grow (hx : x.Safe) (hy : y.Upper) (h : 1 ≤ y) : (x*y).Safe :=
  ⟨hx.lower.mono (le_mul_of_one_le_right' h),hx.upper.mul hy⟩

lemma Upper.prod {ι : Type*} {s : Finset ι} {f : ι → Bell p (α → Cp p)}
    (h : ∀ i ∈ s, (f i).Upper) : (∏ i ∈ s, f i).Upper := by
  induction s using Finset.induction_on with
  | empty => rw [Finset.prod_empty]; exact upper_one
  | insert i s hi ih =>
    rw [Finset.forall_mem_insert] at h
    rw [Finset.prod_insert hi]
    exact h.1.mul (ih h.2)


omit [Finite α] in
lemma Upper.pull [Finite β] (h : x.Upper) (f : β → α) : (pull p f x).Upper :=
  Pays.trans (.of_le (record_le p 0 (f:=f) (by simp))) (Pays.send h (pullAlg _ f))

omit [Finite α] in
lemma Lower.pull [Finite β] (h : x.Lower) {f : β → α} (hf : Function.Injective f) :
    (pull p f x).Lower :=
  (Pays.send h (pullAlg _ f)).trans
    (.of_le (record_le p 0 (g:=f) (fun _ _ e => hf e)))

omit [Finite α] in
lemma Safe.pull [Finite β] (h : x.Safe) {f : β → α} (hf : Function.Injective f) :
    (pull p f x).Safe := ⟨h.lower.pull hf,h.upper.pull _⟩

omit [Finite α] in
lemma Lower.pay_pull (h : x.Lower) (f : β → α) :
    Pays (Bell.pull p f x) (record p f 0) := by
  rw [show record p f 0 = Bell.pull p f (record p id 0) from (pull_record p f id 0).symm]
  exact Pays.send h _

lemma Safe.times [Finite β] {y : Bell p (β → Cp p)} (hx : x.Safe) (hy : y.Safe) :
    (Bell.pull p (@Prod.fst α β) x * Bell.pull p Prod.snd y).Safe := by
  refine ⟨?_, (hx.upper.pull _).mul (hy.upper.pull _)⟩
  unfold Lower
  rw [show record p (@id (α × β)) 0 = record p Prod.fst 0 * record p Prod.snd 0 from
    record_pair p Prod.fst Prod.snd 0]
  exact (hx.lower.pay_pull _).mul (hy.lower.pay_pull _)


omit [Finite α] in
lemma Safe.pi {ι : Type} [Fintype ι] {β : ι → Type} [∀ i, Finite (β i)]
    {f : (i : ι) → Bell p (β i → Cp p)} (h : ∀ i, (f i).Safe) :
    (∏ i, Bell.pull p (fun a : ∀ i, β i => a i) (f i)).Safe := by
  refine ⟨?_, Upper.prod (fun i _ => (h i).upper.pull _)⟩
  unfold Lower
  rw [show record p (@id (∀ i, β i)) 0 =
      ∏ i, record p (fun a : ∀ i, β i => a i) 0 from record_pi p ..]
  exact Pays.prod (fun i _ => (h i).lower.pay_pull _)

end Bell
end OAI.NumberTheory.BSD.C02
