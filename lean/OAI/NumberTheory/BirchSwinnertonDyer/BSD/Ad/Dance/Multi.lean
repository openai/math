module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.Dance.Basic
public import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
public import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
public import Mathlib.Logic.Equiv.Basic
public import Mathlib.Data.Fintype.Pi

/-! # Many factors

From binary tensor coherence to many factors via orbit monoids. Pair a point with a
labeling of its alphabet, then identify pairs that differ by simultaneous
relabeling. These classes form a commutative monoid under tensor product.
Tagging by the identity distinguishes points, so coherence reduces to
equality in this monoid.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.Dance

/-! ## A commutative monoid of tokens

For systems S and T on the same board, take orbits of pairs (x in S, p in T)
under relabeling. This has a commutative monoid structure via tensor.
T can do bookkeeping: e.g. on the axes board take p naming each axis of x.
-/

namespace System

variable {B : Board} (S : System B) (T : System B)

structure Pair where
  obj : B.Obj
  x : S.Pt obj
  p : T.Pt obj

def pairSetoid : Setoid (Pair S T) where
  r u v := ∃ e, S.put e u.x = v.x ∧ T.put e u.p = v.p
  iseqv := {
    refl _ := ⟨_, S.put_id _, T.put_id _⟩
    symm := fun ⟨e,h,g⟩ => ⟨B.symm e,
      by rw [← h, put_put, B.cancel, put_id],
      by rw [← g, put_put, B.cancel, put_id]⟩
    trans := fun ⟨e,h,g⟩ ⟨f,r,s⟩ => ⟨B.trans e f,
      by rw [← put_put, h, r],
      by rw [← put_put, g, s]⟩
  }

/-- Pairs under relabeling. -/
def Token := Quotient (pairSetoid S T)

variable {a b : B.Obj}

/-- Make a token. Think of p as a naming of x. -/
def pay (x : S.Pt a) (p : T.Pt a) : S.Token T :=
  Quotient.mk _ ⟨a,x,p⟩

theorem put_cancel (e : B.Hom a b) (x : S.Pt a) : S.put (B.symm e) (S.put e x) = x := by
  rw [put_put,B.cancel,put_id]

theorem put_eq_iff (e : B.Hom a b) (x : S.Pt a) (y : S.Pt b) :
    S.put e x = y ↔ x = S.put (B.symm e) y := by
  rw [← (Function.LeftInverse.injective (S.put_cancel (B.symm e))).eq_iff, put_cancel]

variable {S T}

theorem pay_eq {x : S.Pt a} {p : T.Pt a} {y : S.Pt b} {q : T.Pt b} :
    S.pay T x p = S.pay T y q ↔ ∃ e, S.put e x = y ∧ T.put e p = q :=
  ⟨Quotient.exact,fun h => Quotient.sound h⟩

theorem pay_put (e : B.Hom a b) (x : S.Pt a) (p : T.Pt a) :
    S.pay T (S.put e x) (T.put e p) = S.pay T x p :=
  (pay_eq.mpr ⟨e,rfl,rfl⟩).symm

instance : One (S.Token T) := ⟨S.pay T S.unit T.unit⟩

instance : Mul (S.Token T) :=
  ⟨Quotient.lift₂
    (fun u v => S.pay T (S.ten u.x v.x) (T.ten u.p v.p))
    (fun _ _ _ _ ⟨e,h,g⟩ ⟨f,r,s⟩ => pay_eq.mpr ⟨B.both e f,
      by rw [natural,h,r], by rw [natural,g,s]⟩)⟩

theorem pay_unit : S.pay T S.unit T.unit = 1 := rfl

theorem pay_ten (x : S.Pt a) (p : T.Pt a) (y : S.Pt b) (q : T.Pt b) :
    S.pay T (S.ten x y) (T.ten p q) = S.pay T x p * S.pay T y q := rfl

theorem Token.swap (u v : S.Token T) : u * v = v * u :=
  Quotient.inductionOn₂ u v fun _ _ => pay_eq.mpr ⟨_,S.swap ..,T.swap ..⟩

theorem Token.left (u : S.Token T) : 1 * u = u :=
  Quotient.inductionOn u fun _ => pay_eq.mpr ⟨_,S.left ..,T.left ..⟩

instance : CommMonoid (S.Token T) where
  mul_assoc u v w := Quotient.inductionOn₃ u v w fun _ _ _ =>
    pay_eq.mpr ⟨_,S.assoc ..,T.assoc ..⟩
  mul_comm := Token.swap
  one_mul := Token.left
  mul_one u := (u.swap 1).trans u.left

end System

/-! ## Names -/

abbrev input (C : Type) : System letters where
  Pt a := C → a.X
  unit _ := ()
  ten p q c := (p c,q c)
  put e p c := e (p c)
  put_id _ := rfl
  put_put _ _ _ := rfl
  natural _ _ _ _ := rfl
  assoc _ _ _ := rfl
  swap _ _ := rfl
  left _ := rfl

abbrev output (C : Type) : System axes where
  Pt a := a.X → C
  unit := Empty.elim
  ten p q := Sum.elim p q
  put e p c := p (e.symm c)
  put_id _ := rfl
  put_put _ _ _ := rfl
  natural _ _ _ _ := funext (by rintro (_|_) <;> rfl)
  assoc _ _ _ := funext (by rintro (_|_|_) <;> rfl)
  swap _ _ := funext (by rintro (_|_) <;> rfl)
  left _ := rfl

namespace System
section L

variable (S : System letters)

abbrev L (X : Type) [Finite X] [Nonempty X] := S.Pt ⟨X⟩

variable {C X Y : Type} [Finite X] [Finite Y] [Nonempty X] [Nonempty Y]

abbrev lput (e : X ≃ Y) (x : S.L X) : S.L Y := S.put e x

/-- Name an input for each c. -/
def tagIn (x : S.L X) (p : C → X) : S.Token (input C) :=
  S.pay _ x p

theorem tagIn_unit (p : C → Unit) : S.tagIn S.unit p = 1 := rfl

theorem tagIn_ten (x : S.L X) (y : S.L Y) (p : C → X × Y) :
    S.tagIn (S.ten x y) p = S.tagIn x (fun c => (p c).1) * S.tagIn y (fun c => (p c).2) :=
  S.pay_ten ..

theorem tagIn_put (e : X ≃ Y) (x : S.L X) (p : C → Y) :
    S.tagIn (S.lput e x) p = S.tagIn x (fun c => e.symm (p c)) :=
  Eq.symm (pay_eq.mpr ⟨e,rfl, funext (fun c => e.apply_symm_apply (p c))⟩)

theorem tagIn_ext {x y : S.L X}
    (h : S.tagIn x (fun c => c) = S.tagIn y (fun c => c)) : x = y := by
  obtain ⟨e,g,m⟩ := pay_eq.mp h
  have he : e = letters.id _ := Equiv.ext (fun c => congrFun m c)
  rwa [he, put_id] at g

end L
section A

variable (S : System axes)

abbrev A (X : Type) [Finite X] := S.Pt ⟨X⟩

variable {C X Y : Type} [Finite X] [Finite Y]

abbrev aput (e : X ≃ Y) (x : S.A X) : S.A Y := S.put e x

/-- Name each axis in C. -/
def tagOut (x : S.A X) (p : X → C) : S.Token (output C) :=
  S.pay _ x p

theorem tagOut_unit (p : Empty → C) : S.tagOut S.unit p = 1 := by
  rw [Subsingleton.elim p Empty.elim]
  exact pay_unit

theorem tagOut_ten (x : S.A X) (y : S.A Y) (p : X ⊕ Y → C) :
    S.tagOut (S.ten x y) p = S.tagOut x (fun a => p (.inl a)) * S.tagOut y (fun b => p (.inr b)) := by
  unfold tagOut
  rw [← pay_ten]
  congr 1
  exact funext (by rintro (_|_) <;> rfl)

theorem tagOut_put (e : X ≃ Y) (x : S.A X) (p : Y → C) :
    S.tagOut (S.aput e x) p = S.tagOut x (fun a => p (e a)) :=
  Eq.symm (pay_eq.mpr ⟨e,rfl, funext (fun b => congrArg p (e.apply_symm_apply b))⟩)

theorem tagOut_ext {x y : S.A X}
    (h : S.tagOut x (fun a => a) = S.tagOut y (fun a => a)) : x = y := by
  obtain ⟨e,g,m⟩ := pay_eq.mp h
  have he : e = axes.id _ :=
    Equiv.symm_bijective.injective (Equiv.ext (fun a => congrFun m a))
  rwa [he, put_id] at g

end A
end System

/-! Induction by splitting finite index sets. -/

universe u

theorem fintype_split {P : ∀ (I : Type u) [Fintype I], Prop}
    (empty : ∀ I [Fintype I] [IsEmpty I], P I)
    (single : ∀ I [Fintype I] [Unique I], P I)
    (split : ∀ I J K [Fintype I] [Fintype J] [Fintype K]
      [Nonempty I] [Nonempty J] [Nonempty K], J ⊕ K ≃ I → P J → P K → P I)
    (I : Type u) (f : Fintype I) : @P I f := by
  classical
  induction n : Fintype.card I using Nat.strong_induction_on generalizing I with
  | _ _ ih =>
  cases isEmpty_or_nonempty I
  · exact empty I
  cases subsingleton_or_nontrivial I
  · let := uniqueOfSubsingleton (Classical.arbitrary I)
    exact single I
  obtain ⟨a,b,h⟩ := exists_pair_ne I
  have : Nonempty {i // i ≠ b} := ⟨⟨a,h⟩⟩
  let q := Equiv.optionSubtypeNe b
  exact split I _ PUnit ((Equiv.optionEquivSumPUnit _).symm.trans q)
    (ih _ (by rw [← n, ← Fintype.card_congr q, Fintype.card_option]; omega) _ _ rfl)
    (single _)

theorem finite_split {P : ∀ (I : Type u) [Finite I], Prop}
    (empty : ∀ I [Finite I] [IsEmpty I], P I)
    (single : ∀ I [Finite I] [Unique I], P I)
    (split : ∀ I J K [Finite I] [Finite J] [Finite K]
      [Nonempty I] [Nonempty J] [Nonempty K], J ⊕ K ≃ I → P J → P K → P I)
    (I : Type u) (f : Finite I) : @P I f :=
  fintype_split (P := fun I _ => P I)
    (fun I _ _ => empty I) (fun I _ _ => single I)
    (fun I J K _ _ _ _ _ _ => split I J K) I (Fintype.ofFinite I)

/-! ## Dependent products for letters -/

variable {I J K C : Type}

/-- Partition the Π-slots into two groups. -/
def piSplit (X : I → Type) (e : J ⊕ K ≃ I) :
    (∀ i, X i) ≃ (∀ j, X (e (.inl j))) × (∀ k, X (e (.inr k))) :=
  (Equiv.piCongrLeft X e).symm.trans (Equiv.sumPiEquivProdPi _)

@[simp] theorem piSplit_apply (X : I → Type) (e : J ⊕ K ≃ I) (p) :
    piSplit X e p = (fun j => p (e (.inl j)), fun k => p (e (.inr k))) := rfl

namespace System
section Pi

variable (S : System letters)
variable {X Y : I → Type} [∀ i, Finite (X i)] [∀ i, Nonempty (X i)]
  [∀ i, Finite (Y i)] [∀ i, Nonempty (Y i)]

private theorem multiPi_exists [f : Fintype I] (x : ∀ i, S.L (X i)) :
    ∃ z : S.L (∀ i, X i), ∀ (C : Type) (p : C → ∀ i, X i),
      S.tagIn z p = ∏ i, S.tagIn (x i) (fun c => p c i) := by
  induction I, f using fintype_split with
  | empty I =>
    refine ⟨S.lput (Equiv.equivPUnit _).symm S.unit, fun C p => ?_⟩
    rw [tagIn_put, tagIn_unit, Finset.univ_eq_empty, Finset.prod_empty]
  | single I =>
    refine ⟨S.lput (Equiv.piUnique X).symm (x default), fun C p => ?_⟩
    rw [tagIn_put, Fintype.prod_unique]
    rfl
  | split I J K e hj hk =>
    obtain ⟨y,hy⟩ := hj (fun j => x (e (.inl j)))
    obtain ⟨z,hz⟩ := hk (fun k => x (e (.inr k)))
    refine ⟨S.lput (piSplit X e).symm (S.ten y z), fun C p => ?_⟩
    rw [← e.prod_comp, Fintype.prod_sum_type, tagIn_put, tagIn_ten, hy, hz]
    rfl

opaque multiPiKit [Finite I] (x : ∀ i, S.L (X i)) :
    {z : S.L (∀ i, X i) // ∀ [Fintype I] (C : Type) (p : C → ∀ i, X i),
      S.tagIn z p = ∏ i, S.tagIn (x i) (fun c => p c i)} := by
  apply Classical.indefiniteDescription
  let f := Fintype.ofFinite I
  obtain ⟨z,h⟩ := S.multiPi_exists x
  refine ⟨z, ?_⟩
  intro g
  rw [Subsingleton.elim g f]
  exact h

/-- Tensor a family over finite I. -/
def multiPi [Finite I] (x : ∀ i, S.L (X i)) : S.L (∀ i, X i) :=
  (S.multiPiKit x).val

theorem tagIn_multiPi [Fintype I] (x : ∀ i, S.L (X i)) (p : C → ∀ i, X i) :
    S.tagIn (S.multiPi x) p = ∏ i, S.tagIn (x i) (fun c => p c i) :=
  (S.multiPiKit x).property C p

variable [Finite I] [Finite J] [Finite K] (x : ∀ i, S.L (X i))

theorem multiPi_empty [IsEmpty I] :
    S.lput (Equiv.equivPUnit _) (S.multiPi x) = S.unit := by
  let := Fintype.ofFinite I
  apply S.tagIn_ext
  rw [tagIn_put, tagIn_multiPi, tagIn_unit, Finset.univ_eq_empty, Finset.prod_empty]

theorem multiPi_unique [Unique I] :
    S.lput (Equiv.piUnique X) (S.multiPi x) = x default := by
  let := Fintype.ofFinite I
  apply S.tagIn_ext
  rw [tagIn_put, tagIn_multiPi, Fintype.prod_unique]
  simp

theorem lput_eq_iff {U V : Type} [Finite U] [Finite V] [Nonempty U] [Nonempty V]
    (e : U ≃ V) (y : S.L U) (z : S.L V) :
    S.lput e y = z ↔ y = S.lput e.symm z :=
  S.put_eq_iff _ y z

theorem multiPi_split (e : J ⊕ K ≃ I) :
    S.lput (piSplit X e) (S.multiPi x) =
      S.ten (S.multiPi (fun j => x (e (.inl j)))) (S.multiPi (fun k => x (e (.inr k)))) := by
  let := Fintype.ofFinite I
  let := Fintype.ofFinite J
  let := Fintype.ofFinite K
  rw [lput_eq_iff]
  apply S.tagIn_ext
  rw [tagIn_multiPi, ← e.prod_comp, Fintype.prod_sum_type,
    tagIn_put, tagIn_ten, tagIn_multiPi, tagIn_multiPi]
  rfl

theorem multiPi_reindex (e : J ≃ I) :
    S.lput (Equiv.piCongrLeft X e).symm (S.multiPi x) = S.multiPi (fun j => x (e j)) := by
  let := Fintype.ofFinite I
  let := Fintype.ofFinite J
  rw [lput_eq_iff]
  apply S.tagIn_ext
  rw [tagIn_multiPi, ← e.prod_comp, tagIn_put, tagIn_multiPi]
  rfl

theorem multiPi_put (e : ∀ i, X i ≃ Y i) :
    S.lput (Equiv.piCongrRight e) (S.multiPi x) = S.multiPi (fun i => S.lput (e i) (x i)) := by
  let := Fintype.ofFinite I
  apply S.tagIn_ext
  simp only [tagIn_put, tagIn_multiPi]
  rfl

theorem multiPi_ten (y : ∀ i, S.L (Y i)) :
    S.lput (Equiv.arrowProdEquivProdArrow I X Y) (S.multiPi (fun i => S.ten (x i) (y i))) =
      S.ten (S.multiPi x) (S.multiPi y) := by
  let := Fintype.ofFinite I
  apply S.tagIn_ext
  rw [tagIn_put, tagIn_multiPi, tagIn_ten, tagIn_multiPi, tagIn_multiPi, ← Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl
  intro i _
  rw [tagIn_ten]
  rfl

theorem multiPi_curry {U : Type} [Finite U] [Nonempty U] (x : I × J → S.L U) :
    S.lput (Equiv.curry ..) (S.multiPi x) =
      S.multiPi (fun i => S.multiPi (fun j => x (i,j))) := by
  let := Fintype.ofFinite I
  let := Fintype.ofFinite J
  apply S.tagIn_ext
  simp only [tagIn_put, tagIn_multiPi, Fintype.prod_prod_type]
  rfl

end Pi
end System

/-! ## Powers for axes -/

/-- Partition copies into two groups. -/
abbrev unweave (e : J ⊕ K ≃ I) (X : Type) : I × X ≃ (J × X) ⊕ (K × X) :=
  ((Equiv.sumProdDistrib ..).symm.trans (e.prodCongr (.refl X))).symm

@[simp] theorem unweave_symm_inl (e : J ⊕ K ≃ I) (X : Type) (p) :
    (unweave e X).symm (.inl p) = (e (.inl p.1),p.2) := rfl

@[simp] theorem unweave_symm_inr (e : J ⊕ K ≃ I) (X : Type) (p) :
    (unweave e X).symm (.inr p) = (e (.inr p.1),p.2) := rfl

namespace System

variable (S : System axes) {X Y : Type} [Finite X] [Finite Y]

private theorem power_exists [f : Fintype I] (x : I → S.A X) :
    ∃ z : S.A (I × X), ∀ (C : Type) (p : I × X → C),
      S.tagOut z p = ∏ i, S.tagOut (x i) (fun a => p (i,a)) := by
  induction I, f using fintype_split with
  | empty I =>
    refine ⟨S.aput (Equiv.equivOfIsEmpty ..) S.unit, fun C p => ?_⟩
    rw [tagOut_put, tagOut_unit, Finset.univ_eq_empty, Finset.prod_empty]
  | single I =>
    refine ⟨S.aput (Equiv.uniqueProd ..).symm (x default), fun C p => ?_⟩
    rw [tagOut_put, Fintype.prod_unique]
    rfl
  | split I J K e hj hk =>
    obtain ⟨y,hy⟩ := hj (fun j => x (e (.inl j)))
    obtain ⟨z,hz⟩ := hk (fun k => x (e (.inr k)))
    refine ⟨S.aput (unweave e X).symm (S.ten y z), fun C p => ?_⟩
    rw [← e.prod_comp, Fintype.prod_sum_type, tagOut_put, tagOut_ten, hy, hz]
    rfl

opaque powerKit [Finite I] (x : I → S.A X) :
    {z : S.A (I × X) // ∀ [Fintype I] (C : Type) (p : I × X → C),
      S.tagOut z p = ∏ i, S.tagOut (x i) (fun a => p (i,a))} := by
  apply Classical.indefiniteDescription
  let f := Fintype.ofFinite I
  obtain ⟨z,h⟩ := S.power_exists x
  refine ⟨z, ?_⟩
  intro g
  rw [Subsingleton.elim g f]
  exact h

/-- Tensor a family over finite I. -/
def power [Finite I] (x : I → S.A X) : S.A (I × X) :=
  (S.powerKit x).val

theorem tagOut_power [Fintype I] (x : I → S.A X) (p : I × X → C) :
    S.tagOut (S.power x) p = ∏ i, S.tagOut (x i) (fun a => p (i,a)) :=
  (S.powerKit x).property C p

variable [Finite I] [Finite J] [Finite K] (x : I → S.A X)

theorem power_empty [IsEmpty I] :
    S.aput (Equiv.equivOfIsEmpty ..) (S.power x) = S.unit := by
  let := Fintype.ofFinite I
  apply S.tagOut_ext
  rw [tagOut_put, tagOut_power, tagOut_unit, Finset.univ_eq_empty, Finset.prod_empty]

theorem power_unique [Unique I] :
    S.aput (Equiv.uniqueProd ..) (S.power x) = x default := by
  let := Fintype.ofFinite I
  apply S.tagOut_ext
  rw [tagOut_put, tagOut_power, Fintype.prod_unique]
  simp

theorem aput_eq_iff {U V : Type} [Finite U] [Finite V]
    (e : U ≃ V) (y : S.A U) (z : S.A V) :
    S.aput e y = z ↔ y = S.aput e.symm z :=
  S.put_eq_iff _ y z

theorem power_split (e : J ⊕ K ≃ I) :
    S.aput (unweave e X) (S.power x) =
      S.ten (S.power (fun j => x (e (.inl j)))) (S.power (fun k => x (e (.inr k)))) := by
  let := Fintype.ofFinite I
  let := Fintype.ofFinite J
  let := Fintype.ofFinite K
  rw [aput_eq_iff]
  apply S.tagOut_ext
  rw [tagOut_power, ← e.prod_comp, Fintype.prod_sum_type,
    tagOut_put, tagOut_ten, tagOut_power, tagOut_power]
  rfl

theorem power_reindex (e : J ≃ I) :
    S.aput (e.symm.prodCongr (.refl X)) (S.power x) = S.power (fun j => x (e j)) := by
  let := Fintype.ofFinite I
  let := Fintype.ofFinite J
  rw [aput_eq_iff]
  apply S.tagOut_ext
  rw [tagOut_power, ← e.prod_comp, tagOut_put, tagOut_power]
  rfl

theorem power_put (e : I → X ≃ Y) :
    S.aput (Equiv.prodCongrRight e) (S.power x) = S.power (fun i => S.aput (e i) (x i)) := by
  let := Fintype.ofFinite I
  apply S.tagOut_ext
  simp only [tagOut_put, tagOut_power]
  rfl

theorem power_ten (y : I → S.A Y) :
    S.aput (Equiv.prodSumDistrib I X Y) (S.power (fun i => S.ten (x i) (y i))) =
      S.ten (S.power x) (S.power y) := by
  let := Fintype.ofFinite I
  apply S.tagOut_ext
  rw [tagOut_put, tagOut_power, tagOut_ten, tagOut_power, tagOut_power, ← Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl
  intro i _
  rw [tagOut_ten]
  rfl

theorem power_curry {U : Type} [Finite U] (x : I × J → S.A U) :
    S.aput (Equiv.prodAssoc ..) (S.power x) =
      S.power (fun i => S.power (fun j => x (i,j))) := by
  let := Fintype.ofFinite I
  let := Fintype.ofFinite J
  apply S.tagOut_ext
  simp only [tagOut_put, tagOut_power, Fintype.prod_prod_type]
  rfl

end System

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.Dance
