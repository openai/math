module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.LensPrice
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.Tables
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.FactorPrice

/-!
# A contextual order for pressure comparisons

In a fixed lens, we compare factors by the pressures they give in *all*
contexts admissible in the following sense: an insertion of a reference
record (holding the label at zero) would have good pressure.
The order is monoidal for exterior products (tensor).

A label is summed out after plugging a factor into a context. It suffices to
take contexts on the same label set: we can always sum other labels out
first. We call this marginalization `push`.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.H

section
variable {K P L M L' M' I : Type}

namespace Factor
variable [Field K]

open Classical in
def push [Finite L] (f : L → M) (x : Factor P K L) : Factor P K M :=
  letI := Fintype.ofFinite L
  x.matmul (Matrix.of fun m i => if f i = m then 1 else 0)

theorem push_eq [Fintype L] [DecidableEq M] (f : L → M) (x : Factor P K L) :
    push f x = x.matmul (Matrix.of fun m i => if f i = m then 1 else 0) := by
  unfold push
  congr!

theorem push_of [Fintype L] [DecidableEq M] (f : L → M)
    (b : Layout P I) (a : L → I → K) :
    push f (of b a) = of b (fun m j => ∑ i, if f i = m then a i j else 0) := by
  rw [push_eq,matmul_of]
  exact of_congr rfl fun _ _ => by simp [Matrix.mul_apply]

variable [Finite L]

theorem price_push [Finite M] (p : Flat.TF P K) (f : L → M) (x : Factor P K L) :
    (push f x).price p = x.price p := by
  classical
  let := Fintype.ofFinite L
  let := Fintype.ofFinite M
  cases x
  rw [push_of, price_of,price_of]
  refine congrArg _ (funext fun j => ?_)
  rw [finsum_eq_sum_of_fintype,finsum_eq_sum_of_fintype,Finset.sum_comm]
  simp

theorem push_emerge (e : M ≃ M') (f : L → M') (x : Factor P K L) :
    push (fun i => e.symm (f i)) x = pull e (push f x) := by
  classical
  let := Fintype.ofFinite L
  cases x
  simp [push_of, Equiv.symm_apply_eq]

theorem push_mul (f : L → M) (x : Factor P K L) (y : Factor P K M) :
    push f (x * pull f y) = push f x * y := by
  classical
  let := Fintype.ofFinite L
  cases x; cases y
  simp only [pull_of,of_mul,push_of]
  refine of_congr rfl fun m i => ?_
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun l _ => ?_
  split <;> simp_all

theorem push_pair [Finite L'] (f : L → M) (g : L' → M')
    (x : Factor P K L) (y : Factor P K L') :
    push (fun p => (f p.1, g p.2)) (pull Prod.fst x * pull Prod.snd y) =
    pull Prod.fst (push f x) * pull Prod.snd (push g y) := by
  classical
  let := Fintype.ofFinite L
  let := Fintype.ofFinite L'
  rw [push_eq,push_eq,push_eq]
  exact matmul_kron _ _ _ _ fun (_,_) _ => by simp; split_ifs <;> grind

@[simp] theorem push_id (x : Factor P K L) : push id x = x := by
  classical
  let := Fintype.ofFinite L
  cases x
  rw [push_of]
  refine of_congr rfl fun m j => ?_
  rw [Finset.sum_eq_single m] <;> simp_all

end Factor
end

variable {K L M L' M' N I : Type} [NormedField K]

namespace Reel

def pair (X : Reel I K L) (Y : Reel I K M) : Reel I K (L × M) :=
  pull Prod.fst X * pull Prod.snd Y

lemma pair_mul (X Y : Reel I K L) (Z W : Reel I K M) :
    pair X Z * pair Y W = pair (X*Y) (Z*W) := by
  simp only [pair,map_mul]; ac_rfl

lemma pair_record (x : I → Point) :
    pair (record x id) (record x id) =
      (record x id : Reel I K (L × M)) := by
  simp only [pair,pull_record,id_eq]
  funext i
  rw [Pi.mul_apply,record_apply,record_apply,record_apply]
  let a : Factor Point K (L × M) := .record (x i) Prod.fst
  let b : Factor Point K (L × M) := .record (x i) Prod.snd
  let c : Factor Point K (L × M) := .record (x i) id
  have h : (a*b).Holds (x i) id := by
    have f := (Factor.holds_record (x i) Prod.fst).mul b
    have g := (Factor.holds_record ..).dvd (dvd_mul_left b a)
    exact fun _ _ e => Prod.ext (f e) (g e)
  have k : c.Holds (x i) id := Factor.holds_record ..
  have p : c*a = c := (Factor.Holds.mul_record fun _ _ e => congrArg Prod.fst (k e))
  have q : c*b = c := (Factor.Holds.mul_record fun _ _ e => congrArg Prod.snd (k e))
  exact h.mul_record.symm.trans (by change a*b*c = c; rw [mul_comm, ← mul_assoc,p,q])

lemma shift_pair (X : Reel I K L) (Y : Reel I K M) (d) :
    shift d (pair X Y) = pair (shift d X) (shift d Y) := by
  simp only [pair,map_mul,pull_shift]

@[simp] lemma pull_record_equiv (e : M ≃ L) (x : I → Point) :
    pull e (record x id : Reel I K L) = record x id := by
  rw [pull_record]
  exact record_congr x fun _ _ => e.injective.eq_iff

variable [Finite L]

def push (f : L → M) (X : Reel I K L) : Reel I K M := fun i => Factor.push f (X i)

@[simp] lemma push_id (X : Reel I K L) : push id X = X :=
  funext fun _ => Factor.push_id _

lemma push_emerge (e : M ≃ M') (f : L → M') (X : Reel I K L) :
    push (fun i => e.symm (f i)) X = pull e (push f X) :=
  funext fun _ => Factor.push_emerge ..

lemma push_mul (f : L → M) (X : Reel I K L) (Y : Reel I K M) :
    push f (X * pull f Y) = push f X * Y :=
  funext fun _ => Factor.push_mul ..

lemma push_pair [Finite L'] (f : L → M) (g : L' → M')
    (X : Reel I K L) (Y : Reel I K L') :
    push (fun p => (f p.1, g p.2)) (pair X Y) = pair (push f X) (push g Y) :=
  funext fun _ => Factor.push_pair ..

end Reel

namespace Lens

open Reel

variable {l : Lens I K} [Finite L] [Finite M]

theorem Good.pair {X : Reel I K L} {Y : Reel I K M} (h : l.Good X) (k : l.Good Y) :
    l.Good (Reel.pair X Y) ∧ l.press (Reel.pair X Y) = l.press X + l.press Y :=
  h.prod k

@[simp] theorem good_push (f : L → M) {X : Reel I K L} :
    l.Good (push f X) ↔ l.Good X :=
  ⟨fun h => (h.of_eq (.of_forall fun _ _ => (Factor.price_push ..).symm)).1,
    fun h => (h.of_eq (.of_forall fun _ _ => Factor.price_push ..)).1⟩

@[simp] theorem press_push (l : Lens I K) (f : L → M) (X : Reel I K L) :
    l.press (push f X) = l.press X :=
  press_eq (.of_forall fun _ _ => Factor.price_push ..)

/-- Validity after substitution into contexts. -/
def Stable (l : Lens I K) (X : Reel I K L) : Prop :=
  ∀ ⦃C⦄, l.Good (C * record 0 id) → l.Good (C * X)

/-- Read `X` plus cost `p` is at most `Y`. -/
def Depth (l : Lens I K) (X Y : Reel I K L) (p : ℝ) : Prop :=
  ∀ ⦃C⦄, l.Good (C * record 0 id) →
    l.Good (C * X) ∧ l.Good (C * Y) ∧ l.press (C * X) + p ≤ l.press (C * Y)

variable {X Y : Reel I K L} {p q : ℝ}

lemma stable_record (l : Lens I K) (x : Point) : l.Stable (record (fun _ => x) (id : L → L)) :=
  fun _ h => (h.move (.of_forall fun _ => show dist 0 x ≤ dist 0 x from le_rfl)).1

lemma Stable.self [Nonempty L] (h : l.Stable X) : l.Good X := by
  simpa using (h (C:=1) (by rw [one_mul]; exact (l.record_id ..).1))

lemma Stable.wire [Nonempty L] (h : l.Stable X) :
    l.Good (X * record 0 id) := by
  rw [mul_comm]
  apply h
  exact (l.record_pair (d:=0) (x:=0) (y:=0) (by simp)).1

lemma Stable.cross [Nonempty L] (h : l.Stable X) (k : l.Stable Y) :
    l.Good (X * Y) := k h.wire

lemma Stable.refl (h : l.Stable X) : l.Depth X X 0 :=
  fun _ g => ⟨h g,h g,by rw [add_zero]⟩

namespace Depth

lemma left (h : l.Depth X Y p) : l.Stable X := fun _ g => (h g).1
lemma right (h : l.Depth X Y p) : l.Stable Y := fun _ g => (h g).2.1

lemma le [Nonempty L] (h : l.Depth X Y p) {C} (g : l.Stable C) :
    l.press (X * C) + p ≤ l.press (Y * C) := by
  rw [mul_comm X,mul_comm Y]
  exact (h g.wire).2.2

lemma pull_use (h : l.Depth X Y p) (f : M → L) {C : Reel I K M}
    (g : l.Good (C * pull f (record 0 id))) :
    l.Good (C * pull f X) ∧ l.Good (C * pull f Y) ∧
      l.press (C * pull f X) + p ≤ l.press (C * pull f Y) := by
  rw [← good_push f, push_mul] at g
  obtain ⟨a,b,e⟩ := h g
  rw [← push_mul,good_push] at a b
  rw [← push_mul, ← push_mul, press_push,press_push] at e
  exact ⟨a,b,e⟩

lemma equiv (h : l.Depth X Y p) (e : M ≃ L) : l.Depth (pull e X) (pull e Y) p :=
  fun _ g => h.pull_use _ (by rw [pull_record_equiv]; exact g)

lemma pair {X' Y' : Reel I K M} (h : l.Depth X Y p) (k : l.Depth X' Y' q) :
    l.Depth (Reel.pair X X') (Reel.pair Y Y') (p+q) := by
  intro C g
  rw [← pair_record, Reel.pair, ← mul_assoc] at g
  have a := k.pull_use _ g
  rw [mul_right_comm] at g
  have b := h.pull_use _ g
  rw [mul_right_comm] at a
  have d := h.pull_use _ a.1
  have b' := b.2.1
  rw [mul_right_comm] at b'
  have e := k.pull_use _ b'
  rw [mul_right_comm _ _ (pull Prod.fst X), mul_right_comm _ _ (pull Prod.fst Y)] at d
  simp only [Reel.pair, ← mul_assoc, ← add_assoc]
  exact ⟨d.1,e.2.1,(add_le_add d.2.2 le_rfl).trans e.2.2⟩

end Depth

lemma Stable.pair {X' : Reel I K M} (h : l.Stable X) (k : l.Stable X') :
    l.Stable (Reel.pair X X') := (h.refl.pair k.refl).left

lemma Stable.equiv (h : l.Stable X) (e : M ≃ L) : l.Stable (pull e X) := (h.refl.equiv e).left

lemma stable_unit [Subsingleton L] (l : Lens I K) : l.Stable (1 : Reel I K L) := by
  have : (record 0 id : Reel I K L) = 1 := by
    rw [record_congr (t:= fun _ => ()) (h:=fun _ _ => iff_of_true (Subsingleton.elim ..) rfl),record_const]
  rw [← this]; exact stable_record l 0

end Lens

namespace Reel

/-- Independent replicas. -/
def reps (J : Type) [Fintype J] : Reel I K L →* Reel I K (J → L) where
  toFun X := ∏ j, pull (fun f => f j) X
  map_one' := by simp
  map_mul' _ _ := by simp [Finset.prod_mul_distrib]

lemma reps_def (J : Type) [Fintype J] (X : Reel I K L) :
    reps J X = ∏ j, pull (fun f => f j) X := rfl

variable (J : Type) [Fintype J]

lemma reps_equiv (X : Reel I K L) (e : M ≃ L) :
    reps J (pull e X) = pull ((Equiv.refl J).arrowCongr e) (reps J X) := by
  simp only [reps_def,pull_pull,map_prod]
  rfl

lemma reps_pair (X : Reel I K L) (Y : Reel I K M) :
    reps J (pair X Y) =
      pull (Equiv.arrowProdEquivProdArrow ..) (pair (reps J X) (reps J Y)) := by
  simp only [reps_def,pair,map_mul,pull_pull,map_prod]
  rfl

lemma reps_empty [IsEmpty J] (X : Reel I K L) : reps J X = 1 := by simp [reps_def]

lemma reps_split [DecidableEq J] (X : Reel I K L) (j : J) :
    reps J X =
      pull (Equiv.piSplitAt j _) (pair X (reps {i // i ≠ j} X)) := by
  rw [reps_def,Fintype.prod_eq_mul_prod_subtype_ne _ j]
  simp only [reps_def,pair,map_mul,map_prod,pull_pull]
  rfl

lemma reps_record (x) :
    reps J (record x (id : L → L)) = (record x id : Reel I K (J → L)) := by
  classical
  induction h : Fintype.card J using Nat.strong_induction_on generalizing J with
  | h _ ih =>
  cases isEmpty_or_nonempty J with
  | inl _ =>
    rw [reps_empty]
    symm
    rw [record_congr x (t:=fun _ => ()) (fun _ _ => iff_of_true (Subsingleton.elim ..) rfl),record_const]
  | inr e =>
    let j := e.some
    have lt := Fintype.card_subtype_lt (p:=(· ≠ j)) (x:=j) (by simp)
    rw [reps_split _ _ j,ih _ (h ▸ lt) _ rfl, pair_record,pull_record_equiv]
end Reel

namespace Lens

open Reel
variable {l : Lens I K} [Finite L] [Finite M] {X Y : Reel I K L} (J : Type) [Fintype J]

lemma Good.reps (h : l.Good X) :
    l.Good (Reel.reps J X) ∧ l.press (Reel.reps J X) = Fintype.card J * l.press X := by
  simpa [reps_def] using good_pi (fun _ : J => X) (fun _ => h)

lemma Depth.reps (h : l.Depth X Y 0) :
    l.Depth (Reel.reps J X) (Reel.reps J Y) 0 := by
  classical
  induction e : Fintype.card J using Nat.strong_induction_on generalizing J with
  | h _ ih =>
  cases isEmpty_or_nonempty J with
  | inl _ =>
    rw [reps_empty, reps_empty]
    exact (l.stable_unit).refl
  | inr k =>
    let j := k.some
    have lt := Fintype.card_subtype_lt (p:=(· ≠ j)) (x:=j) (by simp)
    rw [reps_split _ _ j, reps_split J _ j]
    have g := h.pair (ih _ (e ▸ lt) _ rfl)
    rw [add_zero] at g
    exact g.equiv _

lemma Stable.reps (h : l.Stable X) : l.Stable (Reel.reps J X) := (h.refl.reps J).left

/-- Reference pressure. -/
def pin (l : Lens I K) (X : Reel I K L) := l.press (X * record 0 id)

lemma pin_equiv (l : Lens I K) (X : Reel I K L) (e : M ≃ L) :
    l.pin (pull e X) = l.pin X := by
  rw [pin,← pull_record_equiv e, ← map_mul,press_equiv,pin]

lemma Stable.pin_pair [Nonempty L] [Nonempty M] {X' : Reel I K M}
    (h : l.Stable X) (k : l.Stable X') :
    l.pin (Reel.pair X X') = l.pin X + l.pin X' := by
  rw [pin, ← pair_record,pair_mul]
  exact (h.wire.pair k.wire).2

lemma Stable.pin_reps [Nonempty L] (h : l.Stable X) :
    l.pin (Reel.reps J X) = Fintype.card J * l.pin X := by
  rw [pin, ← reps_record, ← map_mul]
  exact (h.wire.reps J).2

end Lens
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.H
