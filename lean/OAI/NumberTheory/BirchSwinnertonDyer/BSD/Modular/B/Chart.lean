module
public import Mathlib.Basic.Finite.Sum
public import Mathlib.RingTheory.Ideal.Operations
public import Mathlib.Data.Nat.Prime.Defs
public import Mathlib.Algebra.Order.Ring.Abs
public import Mathlib.SetTheory.Cardinal.Finite

/-!
# Charts for a filtered commutative ring

An abstract system of standard monomials (called words) generating the associated
graded in flavors indexed by bounded lattice coordinates. Suffices that two words
of the same weight and coordinates have the same symbol; priority gives a
secondary filtration within each weight.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Modular.B

open Nat (Primes)

structure Weight (R : Type*) [CommRing R] where
  atn : ℕ → Ideal R
  zero : atn 0 = ⊤
  anti : Antitone atn
  mul : ∀ {n m : ℕ} {x y : R}, x ∈ atn n → y ∈ atn m → x * y ∈ atn (n + m)

variable {R : Type*} [CommRing R]

instance : CoeFun (Weight R) (fun _ => ℕ → Ideal R) where coe := Weight.atn

namespace Weight

variable (W : Weight R)

@[simp] lemma mem_zero (x : R) : x ∈ W 0 := by simp [W.zero]

lemma mul_le (n m : ℕ) : W n * W m ≤ W (n + m) :=
  Ideal.mul_le.mpr fun _ hx _ hy => W.mul hx hy

def closure (s : ℕ → Set R) : Weight R where
  atn n := ⨅ V : Weight R, ⨅ (_ : ∀ i, s i ⊆ V i), V n
  zero := top_unique <| le_iInf₂ fun V _ => V.zero.ge
  anti _ _ h := iInf₂_mono fun V _ => V.anti h
  mul := by
    intro n m x y hx hy
    simp only [Ideal.mem_iInf] at *
    exact fun V h => V.mul (hx V h) (hy V h)

variable {s : ℕ → Set R}

lemma subset_closure (n : ℕ) : s n ⊆ closure s n := fun _ hx =>
  Ideal.mem_iInf.mpr fun _ => Ideal.mem_iInf.mpr fun h => h _ hx

lemma closure_le (h : ∀ n, s n ⊆ W n) (n : ℕ) : closure s n ≤ W n :=
  iInf₂_le W h

end Weight

structure Chart (W : Weight R) where
  Dir : Type
  [finite : Finite Dir]
  Word : Type
  wt : Word → ℕ
  loc : Word → Dir → ℤ
  pri : Word → ℤ
  val : Word → R
  bound : ∀ a i, |loc a i| ≤ 10 * wt a
  mem : ∀ a, val a ∈ W (wt a)
  one : Word
  wt_one : wt one = 0
  val_one : val one = 1
  mul : Word → Word → Word
  wt_mul : ∀ a b, wt (mul a b) = wt a + wt b
  loc_mul : ∀ a b, loc (mul a b) = loc a + loc b
  pri_mul : ∀ a b, pri (mul a b) = pri a + pri b
  val_mul : ∀ a b, val (mul a b) = val a * val b

attribute [instance] Chart.finite

namespace Chart

variable {W : Weight R} (C : Chart W)

def dim : ℕ := Nat.card C.Dir

/-- span of words, modulo later weights -/
def span (n : ℕ) (P : C.Word → Prop) : Ideal R :=
  W (n + 1) ⊔ Ideal.span {x | ∃ a, C.wt a = n ∧ P a ∧ C.val a = x}

variable {n : ℕ} {P : C.Word → Prop}

lemma le_span : W (n+1) ≤ C.span n P := le_sup_left

lemma mem_span {a : C.Word} (h : C.wt a = n) (hp : P a) : C.val a ∈ C.span n P :=
  (le_sup_right : _ ≤ C.span n P) (Ideal.subset_span ⟨a, h, hp, rfl⟩)

lemma span_le {I : Ideal R} (h : W (n + 1) ≤ I)
    (hp : ∀ a, C.wt a = n → P a → C.val a ∈ I) : C.span n P ≤ I := by
  refine sup_le h (Ideal.span_le.mpr ?_)
  rintro _ ⟨a, e, h, rfl⟩
  exact hp _ e h

lemma span_le_at : C.span n P ≤ W n :=
  C.span_le (W.anti (Nat.le_succ n)) (fun a h _ => h ▸ C.mem a)

lemma span_mono {Q : C.Word → Prop} (h : ∀ a, C.wt a = n → P a → Q a) :
    C.span n P ≤ C.span n Q :=
  C.span_le C.le_span fun a e hp => C.mem_span e (h a e hp)

lemma mul_span {m : ℕ} {I : Ideal R} (h : W (m + n + 1) ≤ I)
    {x y : R} (hx : x ∈ W m) (hy : y ∈ C.span n P)
    (hp : ∀ a, C.wt a = n → P a → x * C.val a ∈ I) :
    x*y ∈ I := by
  have l : C.span n P ≤ Submodule.comap (LinearMap.mulLeft R x) I := by
    refine C.span_le ?_ hp
    intro z hz
    have := W.mul hx hz
    exact h this
  exact l hy

def later (n : ℕ) (b : ℤ) : Ideal R := C.span n (fun a => b < C.pri a)

/-- weight and location determine priority and symbol -/
def Sound : Prop := ∀ a b, C.wt a = C.wt b → C.loc a = C.loc b →
  C.pri a = C.pri b ∧ C.val a - C.val b ∈ C.later (C.wt a) (C.pri a)

def Pure : Prop := ∀ a b, C.loc a = C.loc b → C.wt a = C.wt b

def fill : Weight R where
  atn n := C.span n fun _ => True
  zero := (Ideal.eq_top_iff_one _).mpr (by
    rw [← C.val_one]
    exact C.mem_span C.wt_one trivial)
  anti := antitone_nat_of_succ_le (fun _ => C.span_le_at.trans C.le_span)
  mul := by
    intro m n x y hx hy
    refine C.mul_span C.le_span (C.span_le_at hx) hy ?_
    rintro b rfl -
    rw [mul_comm, add_comm]
    refine C.mul_span C.le_span (C.mem b) hx ?_
    rintro a rfl -
    rw [← C.val_mul]
    exact C.mem_span (C.wt_mul ..) trivial

lemma mem_fill (a : C.Word) : C.val a ∈ C.fill (C.wt a) :=
  C.mem_span rfl trivial

lemma le_fill (n : ℕ) : W (n+1) ≤ C.fill n := C.le_span

lemma fill_le (n : ℕ) : C.fill n ≤ W n := C.span_le_at

def Full : Prop := ∀ n, W n ≤ C.fill n

lemma full_of_closure {s : ℕ → Set R} (h : ∀ n, W n ≤ Weight.closure s n)
    (hs : ∀ n, s n ⊆ C.fill n) : C.Full :=
  fun n => (h n).trans (C.fill.closure_le hs n)

variable (D : Chart W)

def join : Chart W where
  Dir := C.Dir ⊕ D.Dir
  Word := C.Word × D.Word
  wt a := C.wt a.1 + D.wt a.2
  loc a := Sum.elim (C.loc a.1) (D.loc a.2)
  pri a := C.pri a.1 + D.pri a.2
  val a := C.val a.1 * D.val a.2
  bound a i := by
    cases i with
    | inl i => exact (C.bound _ i).trans (by omega)
    | inr i => exact (D.bound _ i).trans (by omega)
  mem _ := W.mul (C.mem _) (D.mem _)
  one := (C.one, D.one)
  wt_one := by simp [wt_one]
  val_one := by simp [val_one]
  mul a b := (C.mul a.1 b.1, D.mul a.2 b.2)
  wt_mul _ _ := by simp only [wt_mul]; exact add_add_add_comm ..
  loc_mul _ _ := by simp only [loc_mul]; funext i; cases i <;> rfl
  pri_mul _ _ := by simp only [pri_mul]; exact add_add_add_comm ..
  val_mul _ _ := by simp only [val_mul]; exact mul_mul_mul_comm ..

lemma dim_join : (C.join D).dim = C.dim + D.dim := Nat.card_sum

lemma left_join (n : ℕ) : C.fill n ≤ (C.join D).fill n := by
  apply C.span_le ((C.join D).le_fill _)
  rintro a rfl -
  simpa only [join, wt_one, add_zero, val_one, mul_one] using (C.join D).mem_fill (a,D.one)

lemma right_join (n : ℕ) : D.fill n ≤ (C.join D).fill n := by
  apply D.span_le ((C.join D).le_fill _)
  rintro a rfl -
  simpa only [join, wt_one, zero_add, val_one, one_mul] using (C.join D).mem_fill (C.one,a)

variable {C D}

lemma Pure.join (hc : C.Pure) (hd : D.Pure) : (C.join D).Pure :=
  fun _ _ h => congrArg₂ (·+·)
    (hc _ _ (funext fun i => congrFun h (.inl i)))
    (hd _ _ (funext fun i => congrFun h (.inr i)))

lemma Sound.join (hc : C.Sound) (hd : D.Sound) (hpure : D.Pure) :
    (C.join D).Sound := by
  rintro ⟨a,b⟩ ⟨a',b'⟩ e h
  have ha : C.loc a = C.loc a' := funext fun i => congrFun h (.inl i)
  have hb : D.loc b = D.loc b' := funext fun i => congrFun h (.inr i)
  change C.wt a + D.wt b = C.wt a' + D.wt b' at e
  have eb := hpure b b' hb
  have ea : C.wt a = C.wt a' := by omega
  obtain ⟨pa, la⟩ := hc _ _ ea ha
  obtain ⟨pb, lb⟩ := hd _ _ eb hb
  refine ⟨congrArg₂ (·+·) pa pb, ?_⟩
  change C.val a * D.val b - C.val a' * D.val b' ∈ (C.join D).later
    (C.wt a + D.wt b) (C.pri a + D.pri b)
  rw [← sub_add_sub_cancel _ (C.val a' * D.val b), ← sub_mul, ← mul_sub]
  apply add_mem
  · rw [mul_comm, add_comm]
    refine C.mul_span (C.join D).le_span (D.mem b) la ?_
    intro x ex hx
    rw [mul_comm, add_comm]
    apply (C.join D).mem_span (a := (x,b)) (congrArg₂ (·+·) ex rfl)
    exact add_lt_add_left hx _
  · rw [ea, pa]
    refine D.mul_span (C.join D).le_span (C.mem a') lb ?_
    intro x ex hx
    apply (C.join D).mem_span (a := (a',x)) (congrArg₂ (·+·) rfl ex)
    exact add_lt_add_right hx _

end Chart

/-- sound chart within a dimension budget -/
structure Cover (W : Weight R) (d : ℕ) extends Chart W where
  sound : toChart.Sound
  dim_le : toChart.dim ≤ d

namespace Cover

variable {W : Weight R} {d e : ℕ} (C : Cover W d) (D : Cover W e)

/-- Add a group of words seen by a pure chart. -/
lemma attach (hp : D.Pure) {f : ℕ} (le : d + e ≤ f) : ∃ A : Cover W f,
    (∀ n, C.fill n ≤ A.fill n) ∧ (∀ n, D.fill n ≤ A.fill n) ∧ (C.Pure → A.Pure) :=
  ⟨⟨C.join D.toChart, C.sound.join D.sound hp, (C.dim_join D.toChart).le.trans
    ((Nat.add_le_add C.dim_le D.dim_le).trans le)⟩,
    C.left_join D.toChart, C.right_join D.toChart, fun h => h.join hp⟩

lemma empty (W : Weight R) (d : ℕ) : ∃ C : Cover W d, C.Pure := by
  let A : Chart W :=
    { Dir := Empty
      Word := Unit
      wt := fun _ => 0
      loc := fun _ => 0
      pri := fun _ => 0
      val := fun _ => 1
      bound := fun _ i => i.elim
      mem := fun _ => W.mem_zero _
      one := ()
      wt_one := rfl
      val_one := rfl
      mul := fun _ _ => ()
      wt_mul := fun _ _ => rfl
      loc_mul := fun _ _ => rfl
      pri_mul := fun _ _ => rfl
      val_mul := fun _ _ => (one_mul _).symm }
  exact ⟨⟨A, fun _ _ _ _ => ⟨rfl, by simp [A]⟩, by simp [A, Chart.dim]⟩, fun _ _ _ => rfl⟩

lemma single_aux (k : ℕ) {n : ℕ} (hn : 0 < n) {x : R} (hx : x ∈ W n) :
    ∃ C : Cover W k, x ∈ C.fill n ∧ (0 < k → C.Pure) := by
  let A : Chart W :=
    { Dir := Fin k
      Word := ℕ
      wt := (·*n)
      loc := fun a _ => (a*n : ℕ)
      pri := fun _ => 0
      val := (x ^ ·)
      bound := fun a _ => by rw [abs_of_nonneg]; all_goals omega
      mem := by
        intro a
        induction a with
        | zero => rw [zero_mul]; exact W.mem_zero _
        | succ a ih => rw [pow_succ, Nat.succ_mul]; exact W.mul ih hx
      one := 0
      wt_one := zero_mul _
      val_one := pow_zero _
      mul := (·+·)
      wt_mul := fun _ _ => add_mul ..
      loc_mul := fun _ _ => funext fun _ => by simp [add_mul]
      pri_mul := fun _ _ => rfl
      val_mul := fun _ _ => pow_add .. }
  have h : A.Sound := by
    intro a b e _
    have : a = b := Nat.eq_of_mul_eq_mul_right hn e
    subst b
    simp
  have h' (hk : 0 < k) : A.Pure := fun a b e =>
    Int.ofNat_inj.mp (congrFun e ⟨0,hk⟩)
  refine ⟨⟨A, h, by simp [A, Chart.dim]⟩, ?_, h'⟩
  simpa [A] using A.mem_fill (1 : ℕ)

lemma base {n : ℕ} (hn : 0 < n) {x : R} (hx : x ∈ W n) :
    ∃ C : Cover W 0, x ∈ C.fill n :=
  (single_aux 0 hn hx).imp fun _ h => h.1

lemma combine {ι : Type*} {d k : ℕ} (C : ι → Cover W k) (hc : ∀ i, (C i).Pure)
    (s : Finset ι) (h : s.card * k ≤ d) :
    ∃ A : Cover W d, A.Pure ∧ ∀ i ∈ s, ∀ n, (C i).fill n ≤ A.fill n := by
  classical
  induction s using Finset.induction_on generalizing d with
  | empty => exact (empty W d).imp fun _ hp => ⟨hp, by simp⟩
  | @insert i s hi ih =>
    rw [Finset.card_insert_of_notMem hi, Nat.add_mul, one_mul] at h
    obtain ⟨A,hp,ha⟩ := ih le_rfl
    obtain ⟨B,l,r,p⟩ := A.attach (C i) (hc i) h
    refine ⟨B,p hp,fun j hj => ?_⟩
    rcases Finset.mem_insert.mp hj with rfl|hj
    · exact r
    · exact fun n => (ha j hj n).trans (l n)

lemma combine_all {ι : Type*} [Finite ι] {d k : ℕ} (C : ι → Cover W k)
    (hc : ∀ i, (C i).Pure) (h : Nat.card ι * k ≤ d) :
    ∃ A : Cover W d, A.Pure ∧ ∀ i n, (C i).fill n ≤ A.fill n := by
  let := Fintype.ofFinite ι
  rw [Nat.card_eq_fintype_card] at h
  simpa using combine C hc Finset.univ h

lemma free {ι : Type*} [Finite ι] (n : ι → ℕ) (x : ι → R) (hn : ∀ i, 0 < n i)
    (hx : ∀ i, x i ∈ W (n i)) (h : Nat.card ι ≤ d) :
    ∃ A : Cover W d, A.Pure ∧ ∀ i, x i ∈ A.fill (n i) := by
  choose C hx' hp using fun i => single_aux 1 (hn i) (hx i)
  obtain ⟨A,pa,ha⟩ := combine_all C (fun i => hp i (by decide)) (d := d) (by simpa)
  exact ⟨A,pa, fun i => ha i _ (hx' i)⟩

end Cover

section Module

variable (L : Type*) [AddCommGroup L] [Module R L]

/-- socle with respect to an ideal -/
def kernelOf (I : Ideal R) : AddSubgroup L where
  carrier := {x | ∀ r ∈ I, r • x = 0}
  zero_mem' := fun _ _ => smul_zero _
  add_mem' := fun hx hy r hr => by rw [smul_add, hx _ hr, hy _ hr, add_zero]
  neg_mem' := fun hx r hr => by rw [smul_neg, hx _ hr, neg_zero]

lemma mem_kernelOf {I : Ideal R} {x : L} :
    x ∈ kernelOf L I ↔ ∀ r ∈ I, r • x = 0 := Iff.rfl

end Module
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Modular.B
