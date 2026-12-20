module

public import OAI.NumberTheory.BSD.C02.Chime.Signals

/-!
## Basic facts on records and taps

Labels (`α`) are typically finite, while record observations may range in any
type. A record at a site can supply any function of the observation to the
same site. Taps supply algebraic functions.

The lemmas about combining observations are contextual throughout.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BSD.C02.Bell

open Transcendence.Tensor RankCircuits RankCircuits.Bose ExtendedRiemannHypothesis Filter
open scoped Classical

variable {α β γ : Type}

abbrev pullAlg (K : Type) [Field K] (f : α → β) : (β → K) →ₐ[K] (α → K) where
  toFun g := g ∘ f
  map_one' := rfl
  map_mul' _ _ := rfl
  map_zero' := rfl
  map_add' _ _ := rfl
  commutes' _ := rfl

variable (p : Nat.Primes)
abbrev pull (f : α → β) : Bell p (β → Cp p) →*o Bell p (α → Cp p) :=
  send (pullAlg _ f)

@[simp] lemma pull_record (f : α → β) (g : β → γ) (x) :
    pull p f (record p g x) = record p (g ∘ f) x := rfl

@[simp] lemma pull_tap (f : α → β) (g x b) :
    pull p f (tap p g x b) = tap p (g ∘ f) x b := send_tap ..

@[simp] lemma pull_mask (f : α → β) (g u d) :
    pull p f (mask p g u d) = mask p (g ∘ f) u d := send_mask ..

@[simp] lemma pull_id (b : Bell p (α → Cp p)) :
    pull p id b = b := send_id ..


lemma pull_pull (f : α → β) (g : β → γ) (b) :
    pull p f (pull p g b) = pull p (g ∘ f) b := send_send ..

@[simp] lemma pull_cash (f : α → β) (r) : pull p f (cash r) = cash r := send_cash ..

lemma slide_pull (d : Base) (f : α → β) (b) :
    slide d (pull p f b) = pull p f (slide d b) := move_send ..

open BSD.C02 in
lemma slide_record (d : Base) (f : α → β) (x) :
    slide d (record p f x) = record p f (shift d x) := move_record ..

namespace Token

variable {K : Type} [Field K] {W : Finset Site → ℝ}
  {v : AbsoluteValue K ℝ} (P : Price W v)

abbrev dev (K : Type) [Field K] (f : α → β) (x : Site) : Device Site (α → K) :=
  Device.atom x (fun _ => 0) (fun i a => if f a = i then 1 else 0)

lemma here_le [Finite α] {x} {D : Device Site (α → K)}
    (hd : Device.Here x D) (f : α → β)
    (h : ∀ i a b, f a = f b → D.val i a = D.val i b)
    (hw : ∀ i a, D.val i a ≠ 0 → D.w i + Real.log (v (D.val i a)) ≤ 0) :
    Device.Le P D (dev K f x) := by
  let s := Set.range f
  let := (Set.finite_range f).fintype
  choose k hk using fun z : s => z.property
  refine Device.here_le_sum hd (Device.here_atom ..)
    (fun _ z => (z : s).val) (fun i z => D.val i (k z)) (fun _ => Finset.univ)
    ?_ (fun i z _ => hw i (k z))

  intro i
  ext a
  let z : s := ⟨f a,a,rfl⟩
  rw [Finset.sum_apply,Finset.sum_eq_single_of_mem z (Finset.mem_univ _)]
  · simpa [dev,z] using (h i a (k z) (hk z).symm)
  · intro b _ hb
    have ne : f a ≠ b.val := fun e => hb (Subtype.ext e.symm)
    simp [ne]

lemma le [Finite α] (x) {f : α → β} {g : α → γ}
    (h : ∀ a b, g a = g b → f a = f b) :
    Device.Le P (dev K f x) (dev K g x) :=
  here_le P (Device.here_atom ..) g
   (fun _ a b e => by simp [h a b e])
   (fun i a => by by_cases e : f a = i <;> simp [e])

lemma pos [Finite α] (f : α → β) (x) :
    Device.Le P (Device.pure 1) (dev K f x) :=
  here_le P (Device.here_pure ..) f
    (fun _ _ _ _ => rfl) (fun _ _ => by simp)

lemma pair (f : α → β) (g : α → γ) (x) :
    Device.Same P ((dev K f x).prod (dev K g x))
      (dev K (fun a => (f a, g a)) x) := by
  refine Device.same_equiv (.refl (β × γ))
    (((Device.here_atom ..).prod (Device.here_atom ..)).loc (Device.here_atom ..) _)
    ?_ (fun _ => zero_add _)
  rintro ⟨i,j⟩
  ext a
  by_cases e : f a = i <;> simp [dev,e]

end Token


section Records

lemma record_pair (f : α → β) (g : α → γ) (x) :
    record p (fun a => (f a, g a)) x = record p f x * record p g x :=
  eq_of_device (Eventually.of_forall fun _ _ => (Token.pair ..).symm)

variable [Finite α] {f : α → β} {g : α → γ}

lemma one_le_record (f : α → β) (x) : 1 ≤ record p f x :=
  le_of_device (Eventually.of_forall fun _ _ => Token.pos ..)

lemma record_le (x) (h : ∀ a b, g a = g b → f a = f b) :
    record p f x ≤ record p g x :=
  le_of_device (Eventually.of_forall fun _ _ => Token.le _ _ h)

lemma record_congr (x) (h : ∀ a b, f a = f b ↔ g a = g b) :
    record p f x = record p g x :=
  le_antisymm (record_le p x fun a b => (h a b).mpr)
    (record_le p x fun a b => (h a b).mp)

lemma stock_record (f : α → β) (x) :
    (record p f x).Stock :=
  ⟨one_le_record p f x, by rw [← record_pair]; exact record_congr p x (by simp)⟩

lemma record_eq_one (x) (h : ∀ a b, f a = f b) :
    record p f x = 1 := by
  rw [record_congr p x (g := fun _ => ()) (fun a b => iff_of_true (h ..) rfl)]
  exact eq_of_device (Eventually.of_forall fun t _ =>
    Device.same_equiv (.refl Unit) (fun _ _ _ _ => trivial)
      (fun _ => funext fun _ => ite_eq_left rfl) (fun _ => rfl))


lemma record_prod {ι : Type*} {B : ι → Type} (x : Site)
    (s : Finset ι) (g : (i : ι) → α → B i) (f : α → β)
    (h : ∀ a b, f a = f b ↔ ∀ i ∈ s, g i a = g i b) :
    record p f x = ∏ i ∈ s, record p (g i) x := by
  -- intermediate records can use the quotient of α
  induction s using Finset.induction_on generalizing β with
  | empty =>
    rw [Finset.prod_empty]
    exact record_eq_one p x (fun a b => (h a b).mpr (by simp))
  | insert i s hi ih =>
    let r : Setoid α := Setoid.ker fun a (j : s) => g j a
    have H (a b) : Quotient.mk r a = Quotient.mk r b ↔ ∀ j ∈ s, g j a = g j b :=
      Quotient.eq.trans ⟨fun e j hj => congrFun e ⟨j,hj⟩, fun e => funext fun j => e j j.prop⟩
    rw [Finset.prod_insert hi, ← ih _ H, ← record_pair]
    exact record_congr p x (fun a b => by simp [h,H])

lemma record_pi {ι : Type} [Fintype ι] {B : ι → Type} (x : Site) (g : (i : ι) → α → B i) :
    record p (fun a i => g i a) x = ∏ i, record p (g i) x :=
  record_prod p x _ g _ (by simp [funext_iff])

end Records

lemma Rate.log_v {p} {t} (P : Rate p t) (x) :
    Real.log (P.v x) = Real.log ‖x‖ / t := by
  by_cases h : x = 0
  · simp [h]
  rw [P.val,Real.log_rpow (norm_pos_iff.mpr h)]
  ring


lemma tap_le_record [Finite α] (f : α → β) (y : α → Cp p) (x b)
    (h : ∀ i j, f i = f j → y i = y j)
    (hw : ∀ i, ‖y i‖ ≤ Real.exp (-b)) :
    tap p y x b ≤ record p f x := by
  apply le_of_device
  refine Eventually.of_forall fun t P => Token.here_le _ (Device.here_atom ..) f ?_ ?_
  · intro n i j e
    exact congrArg (· ^ n) (h i j e)
  · intro n i ne
    change b / t * n + Real.log (P.v (y i ^ n)) ≤ 0
    rw [P.log_v,norm_pow]
    have L : Real.log (‖y i‖ ^ n) ≤ -(b * n) := by
      rw [mul_comm, ← mul_neg]
      refine (Real.log_le_iff_le_exp (norm_pow (y i) n ▸ (norm_pos_iff.mpr ne))).mpr ?_
      rw [Real.exp_nat_mul]
      exact pow_le_pow_left₀ (norm_nonneg _) (hw i) n
    apply (add_le_add le_rfl (div_le_div_of_nonneg_right L (by positivity))).trans
    exact le_of_eq (by ring)


end OAI.NumberTheory.BSD.C02.Bell
