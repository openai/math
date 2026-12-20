module

public import OAI.NumberTheory.BSD.C02.Rot.Site
public import OAI.NumberTheory.BSD.C02.Base
public import OAI.NumberTheory.RankCircuits.Bose.Device
public import Mathlib.Algebra.Order.Hom.Monoid
public import OAI.NumberTheory.RankCircuits.PriceGeometry.Basic

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BSD.C02

open Transcendence.Tensor RankCircuits RankCircuits.Bose ExtendedRiemannHypothesis Filter

variable {p : Nat.Primes} {A B C : Type}
namespace Bell

structure Rate (p : Nat.Primes) (t : ℕ+) where
  W : Finset Site → ℝ
  v : AbsoluteValue (Cp p) ℝ
  P : Price W v
  val (x) : v x = ‖x‖ ^ (t : ℝ)⁻¹
  metric (x y) : P.d x y = rho x y

structure Dev (A : Type) extends Device Site A where
  few : loc.supp.Finite

abbrev Dev.atom {X : Type} (s : Site) (w : X → ℝ) (f : X → A) : Dev A :=
  ⟨Device.atom s w f, (Set.finite_singleton s).subset (Layout.supp_atom ..)⟩

abbrev Dev.pure (a : A) : Dev A := ⟨Device.pure a, Layout.finite_supp _⟩

abbrev Dev.maps (x : Dev A) (f : A → B) : Dev B := ⟨x.map f, x.few⟩

abbrev Dev.plus (x : Dev A) (a : ℝ) : Dev A := ⟨x.bonus a, x.few⟩

abbrev Dev.joins (x : Dev A) (y : Dev B) (f : A → B → C) : Dev C :=
  ⟨x.join y.toDevice f, (x.few.union y.few).subset (Layout.supp_prod ..)⟩

abbrev Dev.times [Mul A] (x y : Dev A) : Dev A := x.joins y (· * ·)

abbrev Listen (p : Nat.Primes) (A : Type) [AddCommGroup A] [Module (Cp p) A] :=
  Dev (A →ₗ[Cp p] Cp p)

section
variable [AddCommGroup A] [Module (Cp p) A]

abbrev Rate.bill {t} (P : Rate p t) (r : Listen p A) (x : Dev A) : EReal :=
  Device.bill P.P r.toDevice x.toDevice

def Cmp (p : Nat.Primes) [Module (Cp p) A] (x y : ℕ+ → Dev A) : Prop :=
  ∀ ε : ℝ, 0 < ε →
    ∀ᶠ t in divF, ∀ (P : Rate p t) r, P.bill r (x t) ≤ P.bill r (y t) + ε

variable {x y z : ℕ+ → Dev A}

lemma Cmp.of (h : ∀ᶠ t in divF, ∀ (P : Rate p t) r, P.bill r (x t) ≤ P.bill r (y t)) :
    Cmp p x y := by
  intro ε hε
  exact h.mono fun _ k P r => (k P r).trans
    (le_add_of_nonneg_right (EReal.coe_nonneg.mpr hε.le))

lemma Cmp.refl (x : ℕ+ → Dev A) : Cmp p x x := .of (Eventually.of_forall fun _ _ _ => le_rfl)

lemma Cmp.trans (h : Cmp p x y) (i : Cmp p y z) : Cmp p x z := by
  intro ε hε
  filter_upwards [h _ (half_pos hε), i _ (half_pos hε)] with t h i P r
  refine (h P r).trans ((add_le_add (i P r) le_rfl).trans ?_)
  rw [add_assoc, ← EReal.coe_add, add_halves]
end

def rel (p : Nat.Primes) (A : Type) [AddCommGroup A] [Module (Cp p) A] :
    Setoid (ℕ+ → Dev A) :=
  ⟨fun x y => Cmp p x y ∧ Cmp p y x,
   ⟨fun _ => ⟨.refl _, .refl _⟩, fun h => h.symm,
    fun h i => ⟨h.1.trans i.1, i.2.trans h.2⟩⟩⟩

end Bell

def Bell (p : Nat.Primes) (A : Type) [AddCommGroup A] [Module (Cp p) A] :=
  Quotient (Bell.rel p A)

namespace Bell
section Group

def mk (p : Nat.Primes) [AddCommGroup A] [Module (Cp p) A] (x : ℕ+ → Dev A) : Bell p A :=
  Quotient.mk _ x

variable [AddCommGroup A] [Module (Cp p) A]
variable [AddCommGroup B] [Module (Cp p) B]

instance : PartialOrder (Bell p A) where
  le := Quotient.lift₂ (Cmp p) fun _ _ _ _ h i => propext
    ⟨fun l => h.2.trans (l.trans i.1), fun l => h.1.trans (l.trans i.2)⟩
  le_refl := Quotient.ind fun _ => Cmp.refl _

  le_trans := Quotient.ind₂ fun _ _ => Quotient.ind fun _ => Cmp.trans
  le_antisymm := Quotient.ind₂ fun _ _ h i => Quotient.sound ⟨h, i⟩

def repr (x : Bell p A) : ℕ+ → Dev A := Quotient.out x

@[simp] lemma mk_repr (x : Bell p A) : mk p x.repr = x := Quotient.out_eq x

@[elab_as_elim]
lemma induction {motive : Bell p A → Prop} (h : ∀ x, motive (mk p x)) :
    ∀ x, motive x := Quotient.ind h

lemma mk_le {x y : ℕ+ → Dev A} :
    mk p x ≤ mk p y ↔ Cmp p x y := Iff.rfl

lemma le_of_device {x y : ℕ+ → Dev A}
    (h : ∀ᶠ t in divF, ∀ P : Rate p t, Device.Le P.P (x t).toDevice (y t).toDevice) :
    mk p x ≤ mk p y :=
  Cmp.of (h.mono fun _ k P _ => (k P).test _)

lemma eq_of_device {x y : ℕ+ → Dev A}
    (h : ∀ᶠ t in divF, ∀ P : Rate p t, Device.Same P.P (x t).toDevice (y t).toDevice) :
    mk p x = mk p y :=
  (le_of_device (h.mono fun _ k P => (k P).le)).antisymm
    (le_of_device (h.mono fun _ k P => (k P).ge))

lemma Cmp.maps {x y : ℕ+ → Dev A} (h : Cmp p x y) (f : ℕ+ → A →ₗ[Cp p] B) :
    Cmp p (fun t => (x t).maps (f t)) (fun t => (y t).maps (f t)) :=
  fun ε he => (h ε he).mono fun t k P r => k P (r.maps fun φ => φ.comp (f t))

def map (f : ℕ+ → A →ₗ[Cp p] B) : Bell p A →o Bell p B where
  toFun := Quotient.map (fun x t => (x t).maps (f t))
    (fun _ _ h => ⟨h.1.maps f,h.2.maps f⟩)
  monotone' := by intro x y; induction x using induction; induction y using induction
                  exact fun h => Cmp.maps h f

lemma map_mk (f : ℕ+ → A →ₗ[Cp p] B) (x) :
    map f (mk p x) = mk p fun t => (x t).maps (f t) := rfl

end Group

variable [CommRing A] [Algebra (Cp p) A]
variable [CommRing B] [Algebra (Cp p) B]

lemma bill_times {t} (P : Rate p t) (r : Listen p A) (x y : Dev A) :
    P.bill r (x.times y) = P.bill
      (r.joins x fun l a => l.comp (LinearMap.mulLeft (Cp p) a)) y :=
  Device.bill_prod ..

section
variable {x y z w : ℕ+ → Dev A}

lemma Cmp.timesL (h : Cmp p x y) (z : ℕ+ → Dev A) :
    Cmp p (fun t => (z t).times (x t)) (fun t => (z t).times (y t)) :=
  fun ε hε => (h ε hε).mono fun _ k P r => by
    rw [bill_times,bill_times]
    exact k _ _

lemma Cmp.comm : Cmp p (fun t => (x t).times (y t)) (fun t => (y t).times (x t)) :=
  .of (Eventually.of_forall fun _ _ _ => (Device.prod_comm ..).le.test _)

lemma Cmp.times (h : Cmp p x y) (k : Cmp p z w) :
    Cmp p (fun t => (x t).times (z t)) (fun t => (y t).times (w t)) :=
  (k.timesL x).trans (Cmp.comm.trans ((h.timesL w).trans Cmp.comm))

end

instance : CommMonoid (Bell p A) where
  mul := Quotient.map₂ (fun x y t => (x t).times (y t))
    (fun _ _ h _ _ k => ⟨h.1.times k.1,h.2.times k.2⟩)
  one := mk p (fun _ => Dev.pure 1)
  mul_assoc := induction fun _ => induction fun _ => induction fun _ =>
    eq_of_device (Eventually.of_forall fun _ _ => Device.prod_assoc ..)
  one_mul := induction fun _ => eq_of_device (Eventually.of_forall fun _ _ => Device.one_prod ..)
  mul_one := induction fun _ => eq_of_device (Eventually.of_forall fun _ _ => Device.prod_one ..)
  mul_comm := induction fun _ => induction fun _ => Quotient.sound ⟨Cmp.comm, Cmp.comm⟩

instance : IsOrderedMonoid (Bell p A) where
  mul_le_mul_left := by
    intro a b h c
    induction a using induction
    induction b using induction
    induction c using induction
    exact Cmp.times h (Cmp.refl _)

lemma mul_mk (p : Nat.Primes) [Algebra (Cp p) A] (x y : ℕ+ → Dev A) :
    mk p x * mk p y = mk p fun t => (x t).times (y t) := rfl

lemma one_eq_mk : (1 : Bell p A) = mk p fun _ => Dev.pure 1 := rfl

def sends (f : ℕ+ → A →ₐ[Cp p] B) : Bell p A →*o Bell p B where
  toFun := map (fun t => (f t).toLinearMap)
  monotone' := OrderHom.monotone _
  map_one' := eq_of_device (Eventually.of_forall fun t _ =>
    Device.same_equiv (.refl Unit) (fun _ _ _ h => h) (fun _ => map_one (f t)) (fun _ => rfl))
  map_mul' := induction fun _ => induction fun _ =>
    eq_of_device (Eventually.of_forall fun t _ =>
      Device.same_equiv (.refl _) (fun _ _ _ h => h) (fun _ => map_mul (f t) ..) (fun _ => rfl))

def send (f : A →ₐ[Cp p] B) : Bell p A →*o Bell p B := sends fun _ => f

lemma sends_mk (f : ℕ+ → A →ₐ[Cp p] B) (x) :
    sends f (mk p x) = mk p fun t => (x t).maps (f t) := rfl

lemma send_mk (f : A →ₐ[Cp p] B) (x) :
    send f (mk p x) = mk p fun t => (x t).maps f := rfl

@[simp] lemma send_id (x : Bell p A) :
    send (AlgHom.id (Cp p) A) x = x := by induction x using induction; rfl

lemma send_send [CommRing C] [Algebra (Cp p) C]
    (g : B →ₐ[Cp p] C) (f : A →ₐ[Cp p] B) (x : Bell p A) :
    send g (send f x) = send (g.comp f) x := by induction x using induction; rfl

/-! ### Cost shifts -/

def cashes (a : ℕ+ → ℝ) : Bell p A := mk p fun t => (Dev.pure 1).plus (a t)
def cash (a : ℝ) : Bell p A := cashes fun _ => a

lemma mk_mul_cashes (x : ℕ+ → Dev A) (a) :
    mk p x * cashes a = mk p fun t => (x t).plus (a t) :=
  eq_of_device (Eventually.of_forall fun _ _ =>
    Device.same_equiv (.prodPUnit _) (fun _ _ _ h => h.1) (fun _ => mul_one _)
      (fun _ => congrArg _ (zero_add _)))

lemma cashes_add (a b : ℕ+ → ℝ) :
    cashes (fun t => a t + b t) = cashes a * cashes b (p:=p) (A:=A) := by
  rw [show (cashes a : Bell p A) = mk p fun t => (Dev.pure 1).plus (a t) from rfl,
      mk_mul_cashes]
  exact eq_of_device (Eventually.of_forall fun _ _ =>
    Device.same_equiv (.refl _) (fun _ _ _ h => h) (fun _ => rfl) (fun _ => (add_assoc ..).symm))

lemma cash_add (a b : ℝ) :
    (cash (a+b) : Bell p A) = cash a * cash b := cashes_add ..

@[simp] lemma cash_zero : cash 0 = (1 : Bell p A) :=
  eq_of_device (Eventually.of_forall fun _ _ =>
    Device.same_equiv (.refl _) (fun _ _ _ h => h) (fun _ => rfl) (fun _ => add_zero _))

lemma cashes_le {a b : ℕ+ → ℝ} (h : ∀ᶠ t in divF, a t ≤ b t) :
    (cashes a : Bell p A) ≤ cashes b :=
  le_of_device (h.mono fun _ k _ =>
    Device.le_of id (fun _ _ _ v => v) (fun _ => rfl) (fun _ => add_le_add le_rfl k))

lemma cash_le {a b} (h : a ≤ b) : (cash a : Bell p A) ≤ cash b :=
  cashes_le (Eventually.of_forall fun _ => h)

lemma le_of_cash {x y : Bell p A} (h : ∀ ε : ℝ, 0 < ε → x ≤ y * cash ε) :
    x ≤ y := by
  induction x using induction with | _ x =>
  induction y using induction with | _ y =>
  rw [mk_le]
  intro ε hε
  have H := h _ (half_pos hε)
  rw [cash,mk_mul_cashes,mk_le] at H
  filter_upwards [H _ (half_pos hε)] with t ht P r
  refine (ht P r).trans ?_
  change Device.bill _ _ ((y t).toDevice.bonus _) + _ ≤ _
  rw [Device.bill_bonus, add_assoc, ← EReal.coe_add, add_halves]

@[simp] lemma sends_cashes (f : ℕ+ → A →ₐ[Cp p] B) (a) :
    sends f (cashes a) = cashes a :=
  eq_of_device (Eventually.of_forall fun t _ =>
    Device.same_equiv (.refl _) (fun _ _ _ h => h) (fun _ => map_one (f t)) (fun _ => rfl))

@[simp] lemma send_cash (f : A →ₐ[Cp p] B) (a) :
    send f (cash a) = cash a := sends_cashes ..

lemma cashes_le_of {a b : ℕ+ → ℝ}
    (h : ∀ ε : ℝ, 0 < ε → ∀ᶠ t in divF, a t ≤ b t + ε) :
    (cashes a : Bell p A) ≤ cashes b :=
  le_of_cash (fun ε he => (cashes_le (h ε he)).trans (cashes_add ..).le)

lemma cashes_eq_cash {a : ℕ+ → ℝ} {b : ℝ} (h : Tendsto a divF (nhds b)) :
    (cashes a : Bell p A) = cash b := by
  apply le_antisymm
  · apply cashes_le_of
    exact fun ε he => h.eventually (ge_mem_nhds (by linarith : b < b + ε))
  · apply cashes_le_of
    intro ε he
    filter_upwards [h.eventually (le_mem_nhds (by linarith : b - ε < b))] with t ht
    exact sub_le_iff_le_add.mp ht

@[simp] lemma one_le_cash {a} (ha : 0 ≤ a) : (1 : Bell p A) ≤ cash a :=
  cash_zero.ge.trans (cash_le ha)

variable {x y z w : Bell p A}

@[simp] lemma mul_cash_cancel {a} :
    x * cash a ≤ y * cash a ↔ x ≤ y :=
  ⟨fun h => by
    simpa [mul_assoc, ← cash_add] using mul_le_mul_left h (cash (-a)), (mul_le_mul_left · _)⟩

lemma mul_cash_le_iff {a} :
    x * cash a ≤ y ↔ x ≤ y * cash (-a) := by
  rw [← mul_cash_cancel (x:=x) (a:=a), mul_assoc, ← cash_add]; simp

lemma le_mul_cash_iff {a} :
    x ≤ y * cash a ↔ x * cash (-a) ≤ y := by rw [mul_cash_le_iff, neg_neg]

lemma cash_sum {ι : Type*} (s : Finset ι) (a : ι → ℝ) :
    (cash (∑ i ∈ s, a i) : Bell p A) = ∏ i ∈ s, cash (a i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert _ _ h ih => rw [Finset.sum_insert h, cash_add, ih, Finset.prod_insert h]

/-! ### Absorption and idempotents -/

def Absorbs (x y : Bell p A) : Prop := x * y ≤ x

structure Stock (x : Bell p A) : Prop where
  pos : 1 ≤ x
  idem : x * x = x

@[simp] lemma absorbs_one (x : Bell p A) : x.Absorbs 1 := (mul_one x).le

lemma Absorbs.le (h : x.Absorbs y) : x * y ≤ x := h

lemma Absorbs.eq (h : x.Absorbs y) (hy : 1 ≤ y) : x * y = x :=
  h.le.antisymm (le_mul_of_one_le_right' hy)

lemma Absorbs.mono (h : x.Absorbs y) (i : z ≤ y) : x.Absorbs z :=
  (mul_le_mul_right i x).trans h

lemma Stock.absorbs (h : x.Stock) : x.Absorbs x := h.idem.le

lemma Absorbs.mul (h : x.Absorbs y) (i : x.Absorbs z) : x.Absorbs (y*z) := by
  rw [Absorbs, ← mul_assoc]; exact (mul_le_mul_left h.le z).trans i

lemma Absorbs.mul_left (h : x.Absorbs y) (z) : (z*x).Absorbs y := by
  rw [Absorbs,mul_assoc]; exact mul_le_mul_right h.le z

lemma Absorbs.mul_right (h : x.Absorbs y) (z) : (x*z).Absorbs y :=
  mul_comm z x ▸ h.mul_left z

lemma Absorbs.trans (h : x.Absorbs y) (hy : 1 ≤ y) (i : y.Absorbs z) : x.Absorbs z := by
  rw [← h.eq hy]; exact i.mul_left _

lemma Absorbs.send (h : x.Absorbs y) (f : A →ₐ[Cp p] B) :
    (send f x).Absorbs (send f y) := by
  rw [Absorbs, ← map_mul]; exact (Bell.send f).monotone' h

lemma Stock.send (h : x.Stock) (f : A →ₐ[Cp p] B) : (send f x).Stock :=
  ⟨(map_one (Bell.send f)).ge.trans ((Bell.send f).monotone' h.pos), by rw [← map_mul,h.idem]⟩

lemma Stock.mul (h : x.Stock) (i : y.Stock) : (x*y).Stock :=
  ⟨one_le_mul h.pos i.pos, by rw [mul_mul_mul_comm,h.idem,i.idem]⟩

lemma Stock.combine (h : x.Stock) (i : y ≤ x) (j : z ≤ x) : y*z ≤ x :=
  (mul_le_mul' i j).trans h.idem.le

lemma stock_one : (1 : Bell p A).Stock := ⟨le_rfl, one_mul _⟩

lemma Stock.prod {ι : Type*} {s : Finset ι} {f : ι → Bell p A} (h : ∀ i ∈ s, (f i).Stock) :
    (∏ i ∈ s, f i).Stock := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [Finset.prod_empty]; exact stock_one
  | insert _ _ hs ih =>
    rw [Finset.prod_insert hs]
    exact (h _ (Finset.mem_insert_self ..)).mul (ih fun i hi =>
      h i (Finset.mem_insert_of_mem hi))

lemma Absorbs.prod {ι : Type*} {s : Finset ι} {f : ι → Bell p A}
    (h : ∀ i ∈ s, x.Absorbs (f i)) : x.Absorbs (∏ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [Finset.prod_empty]; exact absorbs_one x
  | insert _ _ hs ih =>
    rw [Finset.prod_insert hs]
    exact (h _ (Finset.mem_insert_self ..)).mul (ih fun i hi =>
      h i (Finset.mem_insert_of_mem hi))

/-! ### Completeness by diagonalization -/

lemma le_mul_cash_eventually {x y : ℕ+ → Dev A} {a b : ℝ}
    (h : mk p x ≤ mk p y * cash a) (hab : a < b) :
    ∀ᶠ t in divF, ∀ (P : Rate p t) r, P.bill r (x t) ≤ P.bill r (y t) + b := by
  rw [cash,mk_mul_cashes,mk_le] at h
  filter_upwards [h _ (sub_pos.mpr hab)] with t k P r
  refine (k P r).trans ?_
  change Device.bill _ _ ((y t).toDevice.bonus a) + _ ≤ _
  rw [Device.bill_bonus, add_assoc, ← EReal.coe_add, add_sub_cancel]

lemma le_mul_cash_of_eventually {x y : ℕ+ → Dev A} {a : ℝ}
    (h : ∀ᶠ t in divF, ∀ (P : Rate p t) r, P.bill r (x t) ≤ P.bill r (y t) + a) :
    mk p x ≤ mk p y * cash a := by
  rw [cash,mk_mul_cashes,mk_le]
  exact .of (h.mono fun _ k P r => (k P r).trans (Device.bill_bonus ..).ge)

private lemma diagonal {R : ℕ → ℕ+ → Prop} (h : ∀ i, ∀ᶠ t in divF, R i t) :
    ∃ j : ℕ+ → ℕ, ∀ i, ∀ᶠ t in divF, i ≤ j t ∧ R (j t) t := by
  classical
  refine ⟨fun t => Nat.findGreatest (R · t) t, fun i => ?_⟩

  have S : ∀ᶠ t : ℕ+ in divF, i ≤ (t : ℕ) :=
    divF_le_atTop <| (eventually_ge_atTop (⟨i+1,Nat.succ_pos _⟩ : ℕ+)).mono
      (fun _ h => Nat.le_of_lt h)
  filter_upwards [h i, S] with t ht hi
  exact ⟨Nat.le_findGreatest hi ht, Nat.findGreatest_spec (P := (R · t)) hi ht⟩

lemma exists_limit (x : ℕ → Bell p A)
    (hc : ∀ ε : ℝ, 0 < ε → ∃ N, ∀ i ≥ N, ∀ j ≥ N, x i ≤ x j * cash ε) :
    ∃ y, ∀ ε : ℝ, 0 < ε → ∀ᶠ i in atTop, x i ≤ y * cash ε ∧ y ≤ x i * cash ε := by
  let e (k : ℕ) : ℝ := 1 / (k + 1)
  let R (n : ℕ) (t : ℕ+) :=
    ∀ i ≤ n, ∀ j ≤ n, ∀ k ≤ n, x i ≤ x j * cash (e k / 2) →
      ∀ (P : Rate p t) r, P.bill r ((x i).repr t) ≤ P.bill r ((x j).repr t) + e k
  have h (n) : ∀ᶠ t in divF, R n t := by

    apply (eventually_all_finite (Set.finite_Iic n)).mpr
    intro i _
    apply (eventually_all_finite (Set.finite_Iic n)).mpr
    intro j _
    apply (eventually_all_finite (Set.finite_Iic n)).mpr
    intro k _
    apply eventually_all.mpr
    intro hij
    exact le_mul_cash_eventually (by simpa using hij) (half_lt_self (by unfold e; positivity))
  obtain ⟨N,H⟩ := diagonal h
  refine ⟨mk p fun t => (x (N t)).repr t, fun ε he => ?_⟩
  obtain ⟨k,hk⟩ : ∃ k, e k < ε := exists_nat_one_div_lt he
  obtain ⟨i,hi⟩ := hc (e k / 2) (by unfold e; positivity)
  filter_upwards [eventually_ge_atTop i] with j hj
  rw [← mk_repr (x j)]
  constructor <;> refine le_trans (le_mul_cash_of_eventually ?_) (mul_le_mul_right (cash_le hk.le) _)
  · filter_upwards [H j, H k] with t ht kt
    exact ht.2 j ht.1 _ le_rfl k kt.1 (hi _ hj _ (hj.trans ht.1))
  · filter_upwards [H j, H k] with t ht kt
    exact ht.2 _ le_rfl j ht.1 k kt.1 (hi _ (hj.trans ht.1) _ hj)

end Bell
end OAI.NumberTheory.BSD.C02
