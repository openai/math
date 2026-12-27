module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.Layout
public import Mathlib.Algebra.Group.Hom.End

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.H

variable {P Q K R Λ Γ I J : Type}

/-!
# Label factors

An observation specifies one scored format and a tensor of this format for
each value of the label. To evaluate several observations on the same label,
we first combine them using tensor product, as functions of the label.
Only when taking cost do we sum over the labels.

Labels may be arbitrary for building factors, and finite for cost.

We quotient by isomorphism on support (not necessarily ambient alphabets).
Here tuples in support are those where at least one label has a nonzero
coefficient; isomorphisms preserve the entry for every label and preserve
total scores. Thus unused padding is exactly ignored.
-/

/-- A partial matching to exhibit isomorphism. -/
structure Match [Zero K] (L : Layout P I) (a : Λ → I → K)
    (M : Layout P J) (b : Λ → J → K) (r : I → J → Prop) : Prop where
  left {l i} (h : a l i ≠ 0) : ∃ j, r i j
  right {l j} (h : b l j ≠ 0) : ∃ i, r i j
  agrees {i j i' j'} (h : r i j) (h' : r i' j') (p : P) :
    L.fmt.agrees p i i' ↔ M.fmt.agrees p j j'
  score {i j} (h : r i j) : L.score i = M.score j
  entry {i j} (h : r i j) (l : Λ) : a l i = b l j

namespace Match
section
variable [Zero K]
  {L : Layout P I} {a : Λ → I → K}
  {M : Layout P J} {b : Λ → J → K}
  {r : I → J → Prop}

theorem refl (L : Layout P I) (a : Λ → I → K) : Match L a L a Eq where
  left _ := ⟨_,rfl⟩
  right _ := ⟨_,rfl⟩
  agrees h g _ := by rw [h,g]
  score h := congrArg _ h
  entry h _ := congrArg _ h

theorem symm (h : Match L a M b r) : Match M b L a (fun j i => r i j) where
  left := h.right
  right := h.left
  agrees g g' p := (h.agrees g g' p).symm
  score g := (h.score g).symm
  entry g l := (h.entry g l).symm

theorem trans {I' : Type} {N : Layout P I'} {c : Λ → I' → K} {s}
    (h : Match L a M b r) (g : Match M b N c s) :
    Match L a N c (fun i k => ∃ j, r i j ∧ s j k) where
  left ha := by
    obtain ⟨_,hr⟩ := h.left ha
    obtain ⟨_,hs⟩ := g.left ((h.entry hr _).symm.trans_ne ha)
    exact ⟨_,_,hr,hs⟩
  right hc := by
    obtain ⟨_,hs⟩ := g.right hc
    obtain ⟨_,hr⟩ := h.right ((g.entry hs _).trans_ne hc)
    exact ⟨_,_,hr,hs⟩
  agrees := by
    rintro _ _ _ _ ⟨_,a,b⟩ ⟨_,a',b'⟩ p
    exact (h.agrees a a' p).trans (g.agrees b b' p)
  score := by
    rintro _ _ ⟨_,a,b⟩
    exact (h.score a).trans (g.score b)
  entry := by
    rintro _ _ ⟨_,a,b⟩ l
    exact (h.entry a l).trans (g.entry b l)

theorem pull (h : Match L a M b r) (f : Γ → Λ) :
    Match L (fun l => a (f l)) M (fun l => b (f l)) r where
  left ha := h.left ha
  right hb := h.right hb
  agrees := h.agrees
  score := h.score
  entry hr l := h.entry hr (f l)

theorem mapCoeff [Zero R] (h : Match L a M b r) (f : K → R) (hf : f 0 = 0) :
    Match L (fun l i => f (a l i)) M (fun l j => f (b l j)) r where
  left {l} _ ha := h.left (l := l) fun e => ha ((congrArg f e).trans hf)
  right {l} _ hb := h.right (l := l) fun e => hb ((congrArg f e).trans hf)
  agrees := h.agrees
  score := h.score
  entry hr l := congrArg f (h.entry hr l)

theorem map (h : Match L a M b r) (f : P → Q) :
    Match (L.map f) a (M.map f) b r where
  left := h.left
  right := h.right
  agrees hr hr' _ := forall_congr' fun p => imp_congr_right fun _ => h.agrees hr hr' p
  score := h.score
  entry := h.entry

theorem scale (h : Match L a M b r) (t : ℝ) :
    Match (L.scale t) a (M.scale t) b r where
  left := h.left
  right := h.right
  agrees := h.agrees
  score hr := congrArg (t * ·) (h.score hr)
  entry := h.entry

end

theorem prod [CommMonoidWithZero K] {L : Layout P I} {a : Λ → I → K}
    {M : Layout P J} {b : Λ → J → K} {r}
    {I' J' : Type} {L' : Layout P I'} {a' : Λ → I' → K}
    {M' : Layout P J'} {b' : Λ → J' → K} {r'}
    (h : Match L a M b r) (g : Match L' a' M' b' r') :
    Match (L.prod L') (fun l i => a l i.1 * a' l i.2)
      (M.prod M') (fun l i => b l i.1 * b' l i.2)
      (fun i j => r i.1 j.1 ∧ r' i.2 j.2) where
  left hh := by
    obtain ⟨j,hj⟩ := h.left (left_ne_zero_of_mul hh)
    obtain ⟨k,hk⟩ := g.left (right_ne_zero_of_mul hh)
    exact ⟨(j,k),hj,hk⟩
  right hh := by
    obtain ⟨j,hj⟩ := h.right (left_ne_zero_of_mul hh)
    obtain ⟨k,hk⟩ := g.right (right_ne_zero_of_mul hh)
    exact ⟨(j,k),hj,hk⟩
  agrees x y p := and_congr (h.agrees x.1 y.1 p) (g.agrees x.2 y.2 p)
  score x := congrArg₂ (· + ·) (h.score x.1) (g.score x.2)
  entry x l := congrArg₂ (· * ·) (h.entry x.1 l) (g.entry x.2 l)

end Match

/-- Presentation of a factor before quotient. -/
structure RawFactor (P K Λ : Type) where
  I : Type
  layout : Layout P I
  entry : Λ → I → K

instance [Zero K] : Setoid (RawFactor P K Λ) where
  r a b := ∃ r, Match a.layout a.entry b.layout b.entry r
  iseqv := by
    constructor
    · exact fun _ => ⟨_,Match.refl ..⟩
    · rintro _ _ ⟨_,h⟩; exact ⟨_,h.symm⟩
    · rintro _ _ _ ⟨_,h⟩ ⟨_,g⟩; exact ⟨_,h.trans g⟩

/-- Label factor. -/
def Factor (P K Λ : Type) [Zero K] :=
  Quotient (inferInstance : Setoid (RawFactor P K Λ))

def RawFactor.cls [Zero K] (a : RawFactor P K Λ) : Factor P K Λ :=
  Quotient.mk _ a

namespace Factor

section
variable [Zero K]

def of (L : Layout P I) (a : Λ → I → K) : Factor P K Λ :=
  RawFactor.cls ⟨_,L,a⟩

theorem of_eq {L : Layout P I} {a : Λ → I → K} {M : Layout P J} {b : Λ → J → K} :
    of L a = of M b ↔ ∃ r, Match L a M b r :=
  ⟨Quotient.exact,fun h => Quotient.sound h⟩

theorem of_congr {L M : Layout P I} {a b : Λ → I → K}
    (h : L = M) (e : ∀ l i, a l i = b l i) :
    of L a = of M b :=
  congrArg₂ of h (funext fun l => funext <| e l)

theorem of_equiv {L : Layout P I} {a : Λ → I → K} {M : Layout P J} {b : Λ → J → K}
    (e : I ≃ J)
    (hf : ∀ p i j, L.fmt.agrees p i j ↔ M.fmt.agrees p (e i) (e j))
    (hs : ∀ i, L.score i = M.score (e i))
    (ha : ∀ l i, a l i = b l (e i)) :
    of L a = of M b := by
  apply of_eq.mpr
  exact ⟨fun i j => e i = j,{
    left _ := ⟨_,rfl⟩
    right _ := e.surjective _
    agrees h h' _ := by subst_vars; exact hf ..
    score h := by subst_vars; exact hs ..
    entry h _ := by subst_vars; exact ha ..
  }⟩

@[elab_as_elim, induction_eliminator, cases_eliminator]
theorem induction {motive : Factor P K Λ → Prop} (a : Factor P K Λ)
    (of : ∀ I (L : Layout P I) (b : Λ → I → K), motive (of L b)) :
    motive a :=
  Quotient.inductionOn a (fun _ => of ..)

/-- Define a function of factors -/
def lift {α : Sort*} (f : ∀ {I}, Layout P I → (Λ → I → K) → α)
    (h : ∀ {I J} {L : Layout P I} {a} {M : Layout P J} {b} {r},
      Match L a M b r → f L a = f M b) :
    Factor P K Λ → α :=
  Quotient.lift (fun x : RawFactor P K Λ => f x.layout x.entry)
    (by rintro _ _ ⟨_,g⟩; exact h g)

def repr (A : Factor P K Λ) : RawFactor P K Λ := Quotient.out A

@[simp] lemma repr_cls (A : Factor P K Λ) : A.repr.cls = A := Quotient.out_eq _

@[simp] lemma of_repr (A : Factor P K Λ) : of A.repr.layout A.repr.entry = A := repr_cls A

end

variable [CommMonoidWithZero K]

instance : One (Factor P K Λ) :=
  ⟨of (Layout.tiny P Unit) (fun _ _ => 1)⟩

theorem one_def : (1 : Factor P K Λ) =
    of (Layout.tiny P Unit) (fun _ _ => 1) := rfl

instance : Mul (Factor P K Λ) where
  mul := Quotient.lift₂
    (fun a b : RawFactor P K Λ => of (a.layout.prod b.layout)
      (fun l i => a.entry l i.1 * b.entry l i.2))
    (by
      rintro _ _ _ _ ⟨_,h⟩ ⟨_,g⟩
      exact of_eq.mpr ⟨_,h.prod g⟩)

@[simp] theorem of_mul (L : Layout P I) (a : Λ → I → K)
    (M : Layout P J) (b : Λ → J → K) :
    of L a * of M b = of (L.prod M) (fun l i => a l i.1 * b l i.2) := rfl

instance : CommMonoid (Factor P K Λ) where
  mul_comm x y := by
    cases x; cases y
    rw [of_mul,of_mul]
    apply of_equiv (Equiv.prodComm _ _)
    · intros; exact and_comm
    · intros; exact add_comm ..
    · intros; exact mul_comm ..
  one_mul x := by
    cases x
    rw [one_def,of_mul]
    apply of_equiv (Equiv.punitProd _)
    · intros; exact iff_of_eq (true_and _)
    · intros; exact zero_add _
    · intros; exact one_mul _
  mul_one x := by
    cases x
    rw [one_def,of_mul]
    apply of_equiv (Equiv.prodPUnit _)
    · intros; exact iff_of_eq (and_true _)
    · intros; exact add_zero _
    · intros; exact mul_one _
  mul_assoc x y z := by
    cases x; cases y; cases z
    simp only [of_mul]
    apply of_equiv (Equiv.prodAssoc ..)
    · intros; exact and_assoc
    · intros; exact add_assoc ..
    · intros; exact mul_assoc ..

theorem prod_of {A : Type} [Fintype A] {ι : A → Type}
    (L : ∀ u, Layout P (ι u)) (a : ∀ u, Λ → ι u → K) :
    ∏ u, of (L u) (a u) =
      of (Layout.pi L) (fun l i => ∏ u, a u l (i u)) := by
  classical
  induction h : Fintype.card A using Nat.strong_induction_on generalizing A with
  | h _ ih =>
  cases isEmpty_or_nonempty A
  · rw [Fintype.prod_empty, one_def]
    exact of_equiv (Equiv.ofUnique _ _) (by simp) (by simp) (by simp)
  · let x : A := Classical.ofNonempty
    have lt := Fintype.card_subtype_lt (p := (· ≠ x)) (x := x) (not_not.mpr rfl)
    rw [Fintype.prod_eq_mul_prod_subtype_ne _ x, ih _ (h ▸ lt)
        (fun i : {i // i ≠ x} => L i) (fun i => a i) rfl, of_mul]
    symm
    apply of_equiv (Equiv.piSplitAt x ι)
    · intro p i j
      constructor
      · exact fun h => ⟨h x,fun y => h y⟩
      · rintro ⟨hx,hr⟩ y
        by_cases hy : y = x
        · subst y; exact hx
        · exact hr ⟨y,hy⟩
    · intro i; exact Fintype.sum_eq_add_sum_subtype_ne _ x
    · intro l i; exact Fintype.prod_eq_mul_prod_subtype_ne _ x

/-- Pullback in labels -/
def pull (f : Γ → Λ) : Factor P K Λ →* Factor P K Γ where
  toFun := lift (fun L a => of L (fun l => a (f l)))
    (fun h => of_eq.mpr ⟨_,h.pull _⟩)
  map_one' := rfl
  map_mul' x y := by cases x; cases y; rfl

/-- Relocate points -/
def map (f : P → Q) : Factor P K Λ →* Factor Q K Λ where
  toFun := lift (fun L a => of (L.map f) a)
    (fun h => of_eq.mpr ⟨_,h.map _⟩)
  map_one' := of_equiv (Equiv.refl Unit) (by simp) (by simp) (by simp)
  map_mul' x y := by
    cases x; cases y
    exact of_congr (Layout.map_prod ..) (fun _ _ => rfl)

/-- Multiply scores -/
def scale (t : ℝ) : Factor P K Λ →* Factor P K Λ where
  toFun := lift (fun L a => of (L.scale t) a)
    (fun h => of_eq.mpr ⟨_,h.scale _⟩)
  map_one' := of_equiv (Equiv.refl Unit) (by simp) (by simp) (by simp)
  map_mul' x y := by
    cases x; cases y
    exact of_congr (Layout.ext rfl (funext fun _ => mul_add ..)) (fun _ _ => rfl)

variable [CommMonoidWithZero R] {H : Type*} [FunLike H K R] [MonoidWithZeroHomClass H K R]

/-- Map coefficients -/
def mapCoeff (h : H) : Factor P K Λ →* Factor P R Λ where
  toFun := lift (fun L a => of L (fun l i => h (a l i)))
    (fun g => of_eq.mpr ⟨_,g.mapCoeff _ (map_zero h)⟩)
  map_one' := of_congr rfl (fun _ _ => map_one _)
  map_mul' x y := by
    cases x; cases y
    exact of_congr rfl (fun _ _ => map_mul ..)

section
variable (L : Layout P I) (a : Λ → I → K)
@[simp] lemma pull_of (f : Γ → Λ) :
    pull f (of L a) = of L (fun l => a (f l)) := rfl

@[simp] lemma map_of (f : P → Q) : map f (of L a) = of (L.map f) a := rfl

@[simp] lemma scale_of (t) : scale t (of L a) = of (L.scale t) a := rfl

@[simp] lemma mapCoeff_of (h : H) :
    mapCoeff h (of L a) = of L (fun l i => h (a l i)) := rfl
end

variable (A : Factor P K Λ)
@[simp] lemma pull_id : pull id A = A := by cases A; rfl

@[simp] lemma map_id : map id A = A := by cases A; simp

@[simp] lemma scale_one : scale 1 A = A := by
  cases A
  exact of_congr (Layout.ext rfl (funext fun _ => one_mul _)) (fun _ _ => rfl)

@[simp] lemma pull_pull {Δ : Type} (f : Γ → Λ) (g : Δ → Γ) :
    pull g (pull f A) = pull (fun l => f (g l)) A := by cases A; rfl

@[simp] lemma map_map {S : Type} (f : P → Q) (g : Q → S) :
    map g (map f A) = map (fun p => g (f p)) A := by cases A; simp

@[simp] lemma scale_scale (x y : ℝ) :
    scale x (scale y A) = scale (x*y) A := by
  cases A
  exact of_congr (Layout.ext rfl (funext fun _ => (mul_assoc ..).symm)) (fun _ _ => rfl)

lemma pull_map (f : Γ → Λ) (g : P → Q) : pull f (map g A) = map g (pull f A) := by
  cases A; rfl

lemma pull_scale (f : Γ → Λ) (t) : pull f (scale t A) = scale t (pull f A) := by
  cases A; rfl

lemma scale_map (g : P → Q) (t) : scale t (map g A) = map g (scale t A) := by
  cases A; rfl

lemma mapCoeff_pull (h : H) (f : Γ → Λ) :
    mapCoeff h (pull f A) = pull f (mapCoeff h A) := by cases A; rfl

lemma mapCoeff_map (h : H) (g : P → Q) :
    mapCoeff h (map g A) = map g (mapCoeff h A) := by cases A; rfl

lemma mapCoeff_scale (h : H) (t) :
    mapCoeff h (scale t A) = scale t (mapCoeff h A) := by cases A; rfl

/-- Scalar price -/
def cash (c : ℝ) : Factor P K Λ :=
  of (Layout.tiny P Unit c) (fun _ _ => 1)

@[simp] lemma cash_zero : cash 0 = (1 : Factor P K Λ) := rfl

lemma cash_add (a b : ℝ) :
    cash (a+b) = (cash a * cash b : Factor P K Λ) := by
  rw [cash,cash,cash,of_mul]
  exact of_equiv (Equiv.prodPUnit _).symm (by simp) (by simp) (by simp)

@[simp] lemma pull_cash (c) (f : Γ → Λ) :
    pull f (cash c : Factor P K Λ) = cash c := rfl

@[simp] lemma map_cash (c) (g : P → Q) :
    map g (cash c : Factor P K Λ) = cash c :=
  of_congr (Layout.ext (Subsingleton.elim ..) rfl) (fun _ _ => rfl)

@[simp] lemma scale_cash (t c) :
    scale t (cash c : Factor P K Λ) = cash (t*c) := rfl

@[simp] lemma mapCoeff_cash (c) (h : H) :
    mapCoeff h (cash c : Factor P K Λ) = cash c :=
  of_congr rfl (fun _ _ => map_one _)

lemma of_mul_cash (L : Layout P I) (a : Λ → I → K) (c) :
    of L a * cash c = of (L.shift c) a := by
  rw [cash,of_mul]
  exact of_equiv (Equiv.prodPUnit _) (fun _ _ _ => iff_of_eq (and_true _))
    (fun _ => rfl) (fun _ _ => mul_one _)

open Classical in
/-- Single record of a symbol at a point -/
def record (p : P) (f : Λ → I) : Factor P K Λ :=
  of (Layout.leg p 0) (fun l i => if f l = i then 1 else 0)

lemma record_def [DecidableEq I] (p : P) (f : Λ → I) :
    (record p f : Factor P K Λ) =
      of (Layout.leg p 0) (fun l i => if f l = i then 1 else 0) := by
  unfold record
  exact of_congr rfl (fun _ _ => by split <;> simp_all)

@[simp] lemma pull_record (p : P) (f : Λ → I) (g : Γ → Λ) :
    pull g (record p f : Factor P K Λ) = record p (fun l => f (g l)) := rfl

@[simp] lemma map_record (p : P) (f : Λ → I) (g : P → Q) :
    map g (record p f : Factor P K Λ) = record (g p) f :=
  of_congr (Layout.map_leg ..) (fun _ _ => rfl)

@[simp] lemma scale_record (p : P) (f : Λ → I) (t) :
    scale t (record p f : Factor P K Λ) = record p f :=
  of_congr (Layout.ext rfl (funext fun _ => mul_zero _)) (fun _ _ => rfl)

@[simp] lemma mapCoeff_record (p : P) (f : Λ → I) (h : H) :
    mapCoeff h (record p f : Factor P K Λ) = record p f := by
  unfold record
  rw [mapCoeff_of]
  exact of_congr rfl (fun _ _ => by split <;> simp_all)

/-- Labels have entries which cannot be distinguished at this point -/
def Blur (A : Factor P K Λ) (p : P) (l m : Λ) : Prop :=
  lift (fun L a => ∃ i j, a l i ≠ 0 ∧ a m j ≠ 0 ∧ L.fmt.agrees p i j)
    (by
      intro _ _ _ _ _ _ _ h
      apply propext
      constructor
      · rintro ⟨i,j,hi,hj,hij⟩
        obtain ⟨_,x⟩ := h.left hi
        obtain ⟨_,y⟩ := h.left hj
        exact ⟨_,_,(h.entry x _).symm.trans_ne hi,(h.entry y _).symm.trans_ne hj,
          (h.agrees x y p).mp hij⟩
      · rintro ⟨i,j,hi,hj,hij⟩
        obtain ⟨_,x⟩ := h.right hi
        obtain ⟨_,y⟩ := h.right hj
        exact ⟨_,_,(h.entry x _).trans_ne hi,(h.entry y _).trans_ne hj,
          (h.agrees x y p).mpr hij⟩)
    A

/-- The symbol is held at this point. -/
def Holds (A : Factor P K Λ) (p : P) {D : Sort*} (f : Λ → D) : Prop :=
  ∀ ⦃l m⦄, A.Blur p l m → f l = f m

theorem blur_of (L : Layout P I) (a : Λ → I → K) (p l m) :
    (of L a).Blur p l m ↔ ∃ i j, a l i ≠ 0 ∧ a m j ≠ 0 ∧ L.fmt.agrees p i j := Iff.rfl

variable {D : Sort*} {f : Λ → D} {p : P}

theorem holds_of (L : Layout P I) (a : Λ → I → K) :
    (of L a).Holds p f ↔
      ∀ ⦃l m i j⦄, a l i ≠ 0 → a m j ≠ 0 → L.fmt.agrees p i j → f l = f m :=
  ⟨fun h _ _ _ _ hi hj e => h ⟨_,_,hi,hj,e⟩,
   fun h _ _ g => by obtain ⟨_,_,hi,hj,e⟩ := g; exact h hi hj e⟩

theorem holds_record (p : P) (f : Λ → I) :
    (record p f : Factor P K Λ).Holds p f := by
  classical
  rw [record_def, holds_of]
  intro l m i j hi hj h
  split at hi <;> [subst i; contradiction]
  split at hj <;> [subst j; contradiction]
  exact h rfl

variable {A} {B : Factor P K Λ}

theorem Holds.mul (h : A.Holds p f) (B) :
    (A*B).Holds p f := by
  cases A; cases B
  rw [holds_of] at h
  rw [of_mul,holds_of]
  exact fun _ _ _ _ hi hj e => h (left_ne_zero_of_mul hi) (left_ne_zero_of_mul hj) e.1

theorem Holds.dvd (h : A.Holds p f) (e : A ∣ B) : B.Holds p f := by
  obtain ⟨_,rfl⟩ := e
  exact h.mul _

theorem Holds.pull (h : A.Holds p f) (g : Γ → Λ) :
    (pull g A).Holds p (fun l => f (g l)) := by
  cases A
  rw [holds_of] at h
  rw [pull_of, holds_of]
  exact fun _ _ _ _ hi => h hi

theorem Holds.map (h : A.Holds p f) (g : P → Q) :
    (map g A).Holds (g p) f := by
  cases A
  rw [holds_of] at h
  rw [map_of, holds_of]
  exact fun _ _ _ _ hi hj e => h hi hj (e _ rfl)

theorem Holds.scale (h : A.Holds p f) (t) :
    (scale t A).Holds p f := by
  cases A
  rw [holds_of] at h
  rw [scale_of, holds_of]
  exact h

theorem Holds.mapCoeff (h : A.Holds p f) (g : H) :
    (mapCoeff g A).Holds p f := by
  cases A
  rw [holds_of] at h
  rw [mapCoeff_of, holds_of]
  exact fun _ _ _ _ hi hj e =>
    h (fun hh => hi (by rw [hh, map_zero])) (fun hh => hj (by rw [hh, map_zero])) e

/-- Adding the record of a held symbol changes nothing, even on
the nose as a quotient factor. -/
theorem Holds.mul_record {g : Λ → I} (h : A.Holds p g) :
    A * record p g = A := by
  classical
  cases A with | of J L a =>
  rw [holds_of] at h
  rw [record_def,of_mul,of_eq]
  refine ⟨fun x j => ∃ l, a l j ≠ 0 ∧ x = (j,g l), ?_⟩
  constructor
  · intro l x hh
    obtain ⟨j,i⟩ := x
    change a l j * (if g l = i then 1 else 0) ≠ 0 at hh
    rw [mul_ite,mul_one,mul_zero] at hh
    split at hh
    · subst i; exact ⟨_,l,hh,rfl⟩
    · contradiction
  · exact fun hj => ⟨_,_,hj,rfl⟩
  · rintro _ j _ k ⟨_,hj,rfl⟩ ⟨_,hk,rfl⟩ q
    exact ⟨And.left, fun e => ⟨e,by rintro rfl; exact h hj hk e⟩⟩
  · rintro _ _ ⟨_,_,rfl⟩; exact add_zero _
  · rintro _ j ⟨_,hj,rfl⟩ l
    rw [mul_ite,mul_one,mul_zero]
    split
    · rfl
    · exact Eq.symm (not_not.mp fun hn => by
        have := h hn hj (L.fmt.refl ..)
        contradiction)

theorem record_dvd_iff {f : Λ → I} :
    record p f ∣ A ↔ A.Holds p f :=
  ⟨(holds_record ..).dvd, fun h => ⟨_,(mul_comm .. |>.trans h.mul_record).symm⟩⟩

@[simp] theorem record_const (p : P) (x : I) :
    (record p (fun _ => x) : Factor P K Λ) = 1 := by
  rw [←one_mul (record p _)]
  exact Holds.mul_record (fun _ _ _ => rfl)

theorem record_congr (p : P) {f : Λ → I} {g : Λ → J}
    (h : ∀ l m, f l = f m ↔ g l = g m) :
    (record p f : Factor P K Λ) = record p g := by
  let x : Factor P K Λ := record p f
  let y : Factor P K Λ := record p g
  have hx : x.Holds p g := fun _ _ b => (h ..).mp (holds_record p f b)
  have hy : y.Holds p f := fun _ _ b => (h ..).mpr (holds_record p g b)
  exact hx.mul_record.symm.trans ((mul_comm x y).trans hy.mul_record)

section
variable [PseudoMetricSpace P]

def Interp (t : ℝ) (A B C : Factor P K Λ) : Prop :=
  ∃ (I : Type) (L M N : Layout P I) (a : Λ → I → K),
    L.Interp t M N ∧ A = of L a ∧ B = of M a ∧ C = of N a

variable {t : ℝ} {C A' B' C' : Factor P K Λ}

theorem Interp.of {L M N : Layout P I} (h : Layout.Interp t L M N) (a : Λ → I → K) :
    Interp t (of L a) (of M a) (of N a) :=
  ⟨_,_,_,_,_,h,rfl,rfl,rfl⟩

theorem Interp.refl (t : ℝ) (A : Factor P K Λ) : Interp t A A A := by
  cases A
  exact .of (.refl ..) _

theorem Interp.mul (h : Interp t A B C) (g : Interp t A' B' C') :
    Interp t (A*A') (B*B') (C*C') := by
  obtain ⟨_,_,_,_,_,h,rfl,rfl,rfl⟩ := h
  obtain ⟨_,_,_,_,_,g,rfl,rfl,rfl⟩ := g
  exact .of (h.prod g) _

theorem Interp.product {X : Type*} (s : Finset X) {a b c : X → Factor P K Λ}
    (h : ∀ x ∈ s, Interp t (a x) (b x) (c x)) :
    Interp t (∏ x ∈ s, a x) (∏ x ∈ s, b x) (∏ x ∈ s, c x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [Finset.prod_empty]; exact .refl ..
  | @insert x s hx ih =>
    simpa only [Finset.prod_insert hx] using (h x (by simp)).mul (ih (fun y g => h _ (by simp [g])))

theorem Interp.pull (h : Interp t A B C) (f : Γ → Λ) :
    Interp t (pull f A) (pull f B) (pull f C) := by
  obtain ⟨_,_,_,_,_,h,rfl,rfl,rfl⟩ := h
  exact .of h _

theorem Interp.mapCoeff (h : Interp t A B C) (f : H) :
    Interp t (mapCoeff f A) (mapCoeff f B) (mapCoeff f C) := by
  obtain ⟨_,_,_,_,_,h,rfl,rfl,rfl⟩ := h
  exact .of h _

theorem Interp.cash {x y z : ℝ} (h : z = (1-t)*x + t*y) :
    Interp t (cash x : Factor P K Λ) (cash y) (cash z) :=
  .of ⟨⟨Format.tiny (Ride P t) Unit, Subsingleton.elim ..,Subsingleton.elim ..,
    Subsingleton.elim ..,.const _,.const _,.const _⟩,fun _ => h⟩ _

theorem Interp.map_scale (S : Factor Q K Λ) {f g v : Q → P}
    (h : ∀ q, Step t (f q) (g q) (v q))
    {x y z : ℝ} (hz : z = (1-t)*x + t*y) :
    Interp t (scale x (map f S)) (scale y (map g S)) (scale z (map v S)) := by
  cases S with | of I L a =>
  exact .of (Layout.interp_map (L := L.scale x) (M := L.scale y) (N := L.scale z)
    rfl rfl h (by simp [hz,add_mul,mul_assoc])) _

theorem Interp.map (S : Factor Q K Λ) {f g v : Q → P}
    (h : ∀ q, Step t (f q) (g q) (v q)) :
    Interp t (map f S) (map g S) (map v S) := by
  simpa only [scale_one] using Interp.map_scale S h (x := 1) (y := 1) (z := 1) (by simp)

theorem Interp.record {x y z : P} (h : Step t x y z) (f : Λ → I) :
    Interp t (record x f : Factor P K Λ) (record y f) (record z f) :=
  .of (.leg h (by simp)) _

end

/-- Support on placement space: points using more than one letter. -/
def support (A : Factor P K Λ) : Set P :=
  lift (fun L a => {p | ∃ l m i j, a l i ≠ 0 ∧ a m j ≠ 0 ∧ ¬L.fmt.agrees p i j})
    (by
      intro _ _ _ _ _ _ _ h
      ext p
      constructor
      · rintro ⟨_,_,_,_,hi,hj,e⟩
        obtain ⟨_,x⟩ := h.left hi
        obtain ⟨_,y⟩ := h.left hj
        exact ⟨_,_,_,_,(h.entry x _).symm.trans_ne hi,(h.entry y _).symm.trans_ne hj,
          mt (h.agrees x y p).mpr e⟩
      · rintro ⟨_,_,_,_,hi,hj,e⟩
        obtain ⟨_,x⟩ := h.right hi
        obtain ⟨_,y⟩ := h.right hj
        exact ⟨_,_,_,_,(h.entry x _).trans_ne hi,(h.entry y _).trans_ne hj,
          mt (h.agrees x y p).mp e⟩)
    A

def On (A : Factor P K Λ) (s : Set P) : Prop := A.support ⊆ s

theorem on_support (A : Factor P K Λ) : A.On A.support := Set.Subset.rfl

variable {s : Set P}

theorem On.mono {s'} (h : A.On s) (g : s ⊆ s') : A.On s' :=
  Set.Subset.trans h g

theorem on_of {L : Layout P I} {a : Λ → I → K} :
    (of L a).On s ↔
      ∀ p ∉ s, ∀ ⦃l m i j⦄, a l i ≠ 0 → a m j ≠ 0 → L.fmt.agrees p i j :=
  ⟨fun h _ hp _ _ _ _ hi hj => of_not_not fun e => hp (h ⟨_,_,_,_,hi,hj,e⟩),
   by
     rintro h _ ⟨_,_,_,_,hi,hj,e⟩
     exact of_not_not fun hp => e (h _ hp hi hj)⟩

theorem On.of {L : Layout P I} (h : L.fmt.On s) (a : Λ → I → K) :
    (of L a).On s :=
  on_of.mpr fun _ hp _ _ _ _ _ _ => h _ hp ..

/-- Crop padding by any rectangle containing all support. -/
theorem of_sub {L : Layout P I} {a : Λ → I → K} {t} (ht : L.fmt.Rect t)
    (ha : ∀ l i, a l i ≠ 0 → i ∈ t) :
    of (L.sub ht) (fun l i => a l i) = of L a :=
  of_eq.mpr ⟨fun i j => i.1 = j,{
    left _ := ⟨_,rfl⟩
    right h := ⟨⟨_,ha _ _ h⟩,rfl⟩
    agrees h g _ := by subst_vars; exact Iff.rfl
    score h := by subst_vars; rfl
    entry h _ := by subst_vars; rfl
  }⟩

theorem On.exists_of (h : A.On s) :
    ∃ (I : Type) (L : Layout P I) (a : Λ → I → K),
      L.fmt.On s ∧ A = Factor.of L a := by
  cases A with | of I L a =>
  rw [on_of] at h
  let t := {i | ∃ l, a l i ≠ 0}
  refine ⟨_,_,_,?_,(of_sub (L.fmt.rect_hull t)
    (fun _ _ hi => L.fmt.subset_hull t ⟨_,hi⟩)).symm⟩
  intro p hp i j
  obtain ⟨_,⟨_,hi⟩,ei⟩ := i.2.2 p
  obtain ⟨_,⟨_,hj⟩,ej⟩ := j.2.2 p
  exact L.fmt.trans ei (L.fmt.trans (h _ hp hi hj) (L.fmt.symm ej))

theorem on_cash (x : ℝ) : (cash x : Factor P K Λ).On s :=
  .of (fun _ _ _ _ => trivial) _

theorem on_one : (1 : Factor P K Λ).On s := on_cash 0

theorem on_record (hp : p ∈ s) (f : Λ → I) :
    (record p f : Factor P K Λ).On s :=
  .of (Format.leg_on hp _) _

theorem On.mul (h : A.On s) (g : B.On s) : (A*B).On s := by
  obtain ⟨_,_,_,hh,rfl⟩ := h.exists_of
  obtain ⟨_,_,_,gg,rfl⟩ := g.exists_of
  exact .of (hh.prod gg) _

theorem On.pull (h : A.On s) (f : Γ → Λ) : (pull f A).On s := by
  obtain ⟨_,_,_,hh,rfl⟩ := h.exists_of; exact .of hh _

theorem On.mapCoeff (h : A.On s) (f : H) : (mapCoeff f A).On s := by
  obtain ⟨_,_,_,hh,rfl⟩ := h.exists_of; exact .of hh _

theorem On.scale (h : A.On s) (t) : (scale t A).On s := by
  obtain ⟨_,_,_,hh,rfl⟩ := h.exists_of; exact .of hh _

theorem On.map (h : A.On s) {f : P → Q} {u} (g : Set.MapsTo f s u) :
    (map f A).On u := by
  obtain ⟨_,_,_,hh,rfl⟩ := h.exists_of; exact .of (hh.map g) _

theorem On.map_eq (h : A.On s) {f g : P → Q} (e : s.EqOn f g) :
    Factor.map f A = Factor.map g A := by
  obtain ⟨_,_,_,hh,rfl⟩ := h.exists_of
  rw [map_of,map_of]
  apply of_congr _ (fun _ _ => rfl)
  refine Layout.ext ?_ rfl
  ext q i j
  apply forall_congr' fun p => ?_
  by_cases hp : p ∈ s
  · rw [e hp]
  · exact iff_of_true (fun _ => hh _ hp ..) (fun _ => hh _ hp ..)

end Factor
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.H
