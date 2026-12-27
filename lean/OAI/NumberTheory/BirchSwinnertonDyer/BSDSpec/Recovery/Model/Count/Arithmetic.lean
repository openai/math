module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.FP.Arithmetic
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.RingTheory.IntegralDomain
public import Mathlib.Data.ZMod.Basic
public import Mathlib.FieldTheory.Finite.GaloisField

/-!
# Finite multiplication tables: arithmetic

The finite-field counts in model search will be by exhaustive tallies.
This file prepares the underlying arithmetic (tables and elements as
unary codes). We can afford it because we work with a unary budget in
the tally, polynomial in the value of the prime for fixed model address.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Recovery.Model.Count
open FP

variable {α : Type} [Code α]

def digit (p x i : ℕ) := x / p^i % p

@[fun_prop] theorem digit_f {p x i : α → ℕ} (hp : F p) (hx : F x) (hi : F i) :
    F (fun a => digit (p a) (x a) (i a)) :=
  F.of_cast (by
    simp only [digit, Int.natCast_emod, Int.natCast_ediv, Int.natCast_pow]
    fun_prop) hx (fun _ => (Nat.mod_le ..).trans (Nat.div_le_self ..))

lemma digit_code {p k : ℕ} (x : Fin k → Fin p) (i : Fin k) :
    digit p (finFunctionFinEquiv x) i = x i :=
  congrArg (fun y => (y i).val) (finFunctionFinEquiv.symm_apply_apply x)

/-- A table specifies a candidate field structure of cardinality q=p^k.
`s` encodes structure constants; `u` encodes the one-vector. -/
structure Table where
  p : ℕ
  k : ℕ
  q : ℕ
  s : ℕ
  u : ℕ

namespace Table

def coordinates : Table ≃ (ℕ × ℕ × ℕ × ℕ × ℕ) where
  toFun t := (t.p, t.k, t.q, t.s, t.u)
  invFun x := ⟨x.1, x.2.1, x.2.2.1, x.2.2.2.1, x.2.2.2.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

instance : Code Table := .copy coordinates

@[fun_prop] theorem mk_f {p k q s u : α → ℕ}
    (hp : F p) (hk : F k) (hq : F q) (hs : F s) (hu : F u) :
    F (fun a => mk (p a) (k a) (q a) (s a) (u a)) :=
  out_copy coordinates (hp.pair (hk.pair (hq.pair (hs.pair hu))))

variable {f : α → Table}

@[fun_prop] theorem p_f (hf : F f) : F (fun a => (f a).p) :=
  ((F.copy coordinates).comp hf).fst

@[fun_prop] theorem k_f (hf : F f) : F (fun a => (f a).k) :=
  ((F.copy coordinates).comp hf).snd.fst

@[fun_prop] theorem q_f (hf : F f) : F (fun a => (f a).q) :=
  ((F.copy coordinates).comp hf).snd.snd.fst

@[fun_prop] theorem s_f (hf : F f) : F (fun a => (f a).s) :=
  ((F.copy coordinates).comp hf).snd.snd.snd.fst

@[fun_prop] theorem u_f (hf : F f) : F (fun a => (f a).u) :=
  ((F.copy coordinates).comp hf).snd.snd.snd.snd

variable (t : Table)

/-- Reduce a vector of integers mod p and pack. Cap at q.
The vector takes ℕ input; only the first k values matter. -/
def pack (z : ℕ → ℤ) : ℕ :=
  cap t.q (∑ i ∈ Finset.range t.k, (z i % (t.p : ℤ)) * (t.p : ℤ)^i)

lemma pack_le (z) : t.pack z ≤ t.q := min_le_left ..

@[fun_prop] theorem pack_f {z : α → ℕ → ℤ}
    (hf : F f) (hz : F (fun a : α × ℕ => z a.1 a.2)) :
    F (fun a => (f a).pack (z a)) := by unfold pack; fun_prop

/-- Structure constant digits: i,j input indices, l output index. -/
def structureDigit (i j l : ℕ) : ℕ :=
  digit t.p t.s ((i*t.k+j)*t.k+l)

@[fun_prop] theorem structureDigit_f {i j l : α → ℕ} (hf : F f)
    (hi : F i) (hj : F j) (hl : F l) :
    F (fun a => (f a).structureDigit (i a) (j a) (l a)) := by
  unfold structureDigit
  fun_prop

def add (x y : ℕ) :=
  t.pack fun i => (digit t.p x i : ℤ) + digit t.p y i

def castInt (z : ℤ) :=
  t.pack fun i => z * (digit t.p t.u i : ℤ)

def mul (x y : ℕ) :=
  t.pack fun l =>
    ∑ i ∈ Finset.range t.k, ∑ j ∈ Finset.range t.k,
      (digit t.p x i : ℤ) * digit t.p y j * t.structureDigit i j l

@[fun_prop] theorem add_f {x y : α → ℕ} (hf : F f) (hx : F x) (hy : F y) :
    F (fun a => (f a).add (x a) (y a)) := by unfold add; fun_prop

@[fun_prop] theorem castInt_f {z : α → ℤ} (hf : F f) (hz : F z) :
    F (fun a => (f a).castInt (z a)) := by unfold castInt; fun_prop

@[fun_prop] theorem mul_f {x y : α → ℕ} (hf : F f) (hx : F x) (hy : F y) :
    F (fun a => (f a).mul (x a) (y a)) := by unfold mul; fun_prop

lemma add_le (x y) : t.add x y ≤ t.q := pack_le ..
lemma mul_le (x y) : t.mul x y ≤ t.q := pack_le ..

end Table

/-! ### Correctness on vector coordinates -/

abbrev Vec (p k : ℕ) := Fin k → ZMod p

def residue (p : ℕ) [NeZero p] : ZMod p ≃ Fin p where
  toFun x := ⟨x.val, ZMod.val_lt _⟩
  invFun i := (i : ℕ)
  left_inv _ := by simp
  right_inv i := by apply Fin.ext; simp [ZMod.val_natCast, Nat.mod_eq_of_lt i.isLt]

section Screening
variable {p k : ℕ} [NeZero p]

def codeVec : Vec p k ≃ Fin (p^k) :=
  (Equiv.piCongrRight (fun _ => residue p)).trans finFunctionFinEquiv

@[simp] lemma digit_codeVec (x : Vec p k) (i : Fin k) :
    (digit p (codeVec x) i : ZMod p) = x i := by
  change (digit p (finFunctionFinEquiv (fun j => residue p (x j))) i : ZMod p) = _
  rw [digit_code]
  exact (residue p).symm_apply_apply _

lemma codeVec_val (x : Vec p k) :
    (codeVec x).val = ∑ i, (x i).val * p^(i : ℕ) := rfl

@[simp] lemma codeVec_zero : (codeVec (0 : Vec p k)).val = 0 := by simp [codeVec_val]

/-- Card size and unit index in range (no condition on structure constants). -/
def exactTable (s : ℕ) (e : Vec p k) : Table :=
  ⟨p, k, p^k, s, (codeVec e).val⟩

variable (s : ℕ) (e : Vec p k)

@[simp] lemma exactTable_q : (exactTable s e).q = p ^ k := rfl
lemma exactTable_u : (exactTable s e).u = (codeVec e).val := rfl

lemma exact_pack (x : Vec p k) (z : ℕ → ℤ) (hz : ∀ i : Fin k, (z i : ZMod p) = x i) :
    (exactTable s e).pack z = (codeVec x).val := by
  have w : (∑ i ∈ Finset.range k, (z i % (p : ℤ)) * (p : ℤ)^i) = ((codeVec x).val : ℤ) := by
    rw [codeVec_val, ← Fin.sum_univ_eq_sum_range]
    push_cast
    refine Finset.sum_congr rfl (fun i _ => ?_)
    rw [← hz, ZMod.val_intCast]
  dsimp only [Table.pack, exactTable]
  rw [w, cap, Int.toNat_natCast, min_eq_right (codeVec x).isLt.le]

lemma exact_add (x y : Vec p k) :
    (exactTable s e).add (codeVec x) (codeVec y) = (codeVec (x + y)).val := by
  unfold Table.add
  refine exact_pack _ _ _ _ ?_
  simp [exactTable]

lemma exact_castInt (z : ℤ) :
    (exactTable s e).castInt z = (codeVec (z • e)).val := by
  unfold Table.castInt
  refine exact_pack _ _ _ _ ?_
  simp [exactTable]

def coeffVector (p k s : ℕ) (i j : Fin k) : Vec p k :=
  fun l => digit p s (((i : ℕ)*k+j)*k+l)

def product (x y : Vec p k) : Vec p k :=
  ∑ i, ∑ j, (x i * y j) • coeffVector p k s i j

lemma exact_mul (x y : Vec p k) :
    (exactTable s e).mul (codeVec x) (codeVec y) = (codeVec (product s x y)).val := by
  unfold Table.mul
  refine exact_pack _ _ _ _ ?_
  intro i
  dsimp only [exactTable, Table.structureDigit]
  push_cast
  simp only [← Fin.sum_univ_eq_sum_range]
  simp [product, coeffVector, Finset.sum_apply]

lemma coeffVector_exists (v : Fin k → Fin k → Vec p k) :
    ∃ s < p^(k*k*k), coeffVector p k s = v := by
  let e : ((Fin k × Fin k) × Fin k) ≃ Fin (k*k*k) :=
    (finProdFinEquiv.prodCongr (Equiv.refl _)).trans finProdFinEquiv
  let x : Vec p (k*k*k) :=
    (fun a => v a.1.1 a.1.2 a.2) ∘ e.symm
  refine ⟨_, (codeVec x).isLt, ?_⟩
  ext i j l
  have hi : (e ((i, j), l)).val = ((i : ℕ)*k+j)*k+l := by
    simp [e, add_comm, mul_comm]
  unfold coeffVector
  rw [← hi, digit_codeVec]
  simp [x]

/-! ### Screening for field structure

We check identities on all triples at once (including the test
for zero divisors). For tables of the form `exactTable`, the format
guarantees distributivity and multiplication by zero.
-/

namespace Table

def test (t : Table) : Prop :=
  AllLt t.q fun x => AllLt t.q fun y => AllLt t.q fun z =>
    t.mul x (t.mul y z) = t.mul (t.mul x y) z ∧
    t.mul x y = t.mul y x ∧ t.mul t.u x = x ∧
    (t.mul x y ≠ 0 ∨ x = 0 ∨ y = 0)

@[fun_prop] theorem test_f {f : α → Table} (hf : F f) : F (fun a => (f a).test) := by
  unfold test
  fun_prop

end Table

def Law {K : Type} [Zero K] (m : K → K → K) (u : K) : Prop :=
  ∀ x y z, m x (m y z) = m (m x y) z ∧
    m x y = m y x ∧ m u x = x ∧
    (m x y ≠ 0 ∨ x = 0 ∨ y = 0)

lemma vec_all (P : ℕ → Prop) :
    AllLt (p^k) P ↔ ∀ x : Vec p k, P (codeVec x) := by
  constructor
  · intro h x; exact h _ (codeVec x).isLt
  · intro h i hi
    simpa using h (codeVec.symm ⟨i, hi⟩)

lemma exact_test :
    (exactTable s e).test ↔ Law (product s) e := by
  have ha (x y : Vec p k) : (codeVec x).val = (codeVec y).val ↔ x = y := by
    rw [← Fin.ext_iff, Equiv.apply_eq_iff_eq]
  have hz (x : Vec p k) : (codeVec x).val = 0 ↔ x = 0 := by
    simpa only [codeVec_zero] using ha x 0
  simp only [Table.test, exactTable_q, vec_all, exactTable_u, exact_mul, ha, ne_eq, hz, Law]

lemma Law.field {V : Type} [A : AddCommGroup V] [Nontrivial V] [Finite V]
    {m : V → V → V} {u : V} (h : Law m u)
    (distrib : ∀ x y z, m x (y + z) = m x y + m x z) :
    ∃ (K : Type) (_ : Field K) (f : K ≃+ V),
      f 1 = u ∧ ∀ x y, m (f x) (f y) = f (x*y) := by
  have hc (x y) : m x y = m y x := (h x y y).2.1
  have h1 (x) : m u x = x := (h x x x).2.2.1
  have h0 (x) : m x 0 = 0 := by simpa using distrib x 0 0
  let : CommRing V := {
    A with
    one := u
    mul := m
    mul_assoc := fun x y z => (h x y z).1.symm
    mul_comm := hc
    one_mul := h1
    mul_one := fun x => (hc x u).trans (h1 x)
    mul_zero := h0
    zero_mul := fun x => (hc 0 x).trans (h0 x)
    left_distrib := distrib
    right_distrib := fun x y z =>
      (hc _ z).trans ((distrib z x y).trans
        (congrArg₂ (· + ·) (hc _ x) (hc _ y)))
  }
  have : NoZeroDivisors V :=
    ⟨fun {x y} e => (h x y y).2.2.2.resolve_left (not_not.mpr e)⟩
  have : IsDomain V := NoZeroDivisors.to_isDomain V
  exact ⟨V, (Finite.isField_of_domain V).toField, AddEquiv.refl V, rfl, fun _ _ => rfl⟩

/-- Interface for interpretation of codes as a field. -/
structure Atlas (t : Table) (K : Type) [Field K] where
  code : K ≃ Fin t.q
  zero : (code 0).val = 0
  one : t.u = (code 1).val
  add (x y) : t.add (code x) (code y) = (code (x+y)).val
  castInt (z) : t.castInt z = (code z).val
  mul (x y) : t.mul (code x) (code y) = (code (x*y)).val

lemma atlas_exists [Nontrivial (Vec p k)] (h : (exactTable s e).test) :
    ∃ (K : Type) (_ : Field K), Nonempty (Atlas (exactTable s e) K) := by
  have hd (x y z : Vec p k) : product s x (y + z) = product s x y + product s x z := by
    simp [product, mul_add, add_smul, Finset.sum_add_distrib]
  obtain ⟨K, _, f, h1, hm⟩ := ((exact_test s e).mp h).field hd
  let enc (x : Vec p k) := (codeVec x).val
  refine ⟨K, inferInstance, ⟨⟨f.toEquiv.trans codeVec, ?_, ?_, ?_, ?_, ?_⟩⟩⟩
  · exact (congrArg enc (map_zero f)).trans codeVec_zero
  · exact (congrArg enc h1).symm
  · intro x y
    exact (exact_add s e (f x) (f y)).trans (congrArg enc (map_add f x y).symm)
  · intro z
    have h : f z = z • e := by rw [← zsmul_one, map_zsmul f, h1]
    exact (exact_castInt s e z).trans (congrArg enc h.symm)
  · intro x y
    exact (exact_mul s e (f x) (f y)).trans (congrArg enc (hm x y))

end Screening

/-! ### Search -/

section Search

lemma test_exists (p k : ℕ) [Fact p.Prime] (hk : k ≠ 0) :
    ∃ s < p^(k*k*k), ∃ e : Vec p k, (exactTable s e).test := by
  suffices ∀ (K : Type) [Field K] [Algebra (ZMod p) K],
      Module.Basis (Fin k) (ZMod p) K → _ from
    this (GaloisField p k) (Module.finBasisOfFinrankEq _ _ (GaloisField.finrank p hk))
  intro K _ _ b
  let f : K ≃ₗ[ZMod p] Vec p k := b.equivFun
  obtain ⟨s, hs, hc⟩ := coeffVector_exists (fun i j => f (b i * b j))
  refine ⟨s, hs, f 1, (exact_test _ _).2 ?_⟩
  have h (x y : Vec p k) : product s x y = f (f.symm x * f.symm y) := by
    unfold product
    rw [hc]
    simp only [f, Module.Basis.equivFun_symm_apply, Finset.sum_mul_sum, map_sum,
      ← mul_smul_mul_comm, map_smul]
  have hf (x y : K) : product s (f x) (f y) = f (x*y) := by rw [h]; simp
  intro x y z
  obtain ⟨x,rfl⟩ := f.surjective x
  obtain ⟨y,rfl⟩ := f.surjective y
  obtain ⟨z,rfl⟩ := f.surjective z
  simp only [hf, f.injective.eq_iff, ne_eq, f.map_eq_zero_iff]
  exact ⟨(mul_assoc ..).symm, mul_comm .., one_mul _, or_iff_not_imp_left.2 (fun h =>
    mul_eq_zero.mp (not_not.mp h))⟩

/-- Candidate tables as s runs through [0,b), u through [0,q). -/
def candidates (p k q b : ℕ) : List Table :=
  (List.range b).flatMap fun s => (List.range q).map fun u => ⟨p,k,q,s,u⟩

lemma mem_candidates {p k : ℕ} [NeZero p] {b : ℕ} {t : Table} :
    t ∈ candidates p k (p^k) b ↔
      ∃ s < b, ∃ e : Vec p k, exactTable s e = t := by
  simp only [candidates, List.mem_flatMap, List.mem_range, List.mem_map]
  constructor
  · rintro ⟨s, hs, u, hu, rfl⟩
    exact ⟨s, hs, codeVec.symm ⟨u, hu⟩, by simp [exactTable]⟩
  · rintro ⟨s, hs, e, rfl⟩
    exact ⟨s, hs, codeVec e, (codeVec e).isLt, rfl⟩

/-- First table passing the screen, or a fallback. -/
def search (p k q b : ℕ) : Table :=
  seek ⟨p,k,q,0,0⟩ (candidates p k q b) Table.test

@[fun_prop] theorem search_f {p k q b : α → ℕ} (hp : F p) (hk : F k)
    (hq : F q) (hb : F b) :
    F (fun x => search (p x) (k x) (q x) (b x)) := by
  unfold search candidates
  fun_prop

lemma search_spec {p k b : ℕ} (hp : p.Prime) (hk : 0 < k) (hb : p^(k*k*k) ≤ b) :
    (search p k (p^k) b).q = p^k ∧
      ∃ (K : Type) (_ : Field K), Nonempty (Atlas (search p k (p^k) b) K) := by
  have : Fact p.Prime := ⟨hp⟩
  have : NeZero k := ⟨hk.ne'⟩
  have h : ∃ t ∈ candidates p k (p^k) b, Table.test t := by
    obtain ⟨s, hs, e, he⟩ := test_exists p k hk.ne'
    exact ⟨_, mem_candidates.mpr ⟨s, hs.trans_le hb, e, rfl⟩, he⟩
  unfold search
  obtain ⟨h1,h2⟩ := seek_spec ⟨p,k,p^k,0,0⟩ h
  obtain ⟨s,_,e,he⟩ := mem_candidates.mp h1
  rw [← he] at h2 ⊢
  exact ⟨rfl, atlas_exists _ _ h2⟩

end Search

/-! ### Sums and products by bounded recursion -/

lemma foldr_f {b init : α → ℕ} {l : α → List ℕ} {g : α → ℕ → ℕ → ℕ}
    (hb : F b) (hi : F init) (hl : F l)
    (hg : F (fun t : α × ℕ × ℕ => g t.1 t.2.1 t.2.2))
    (wi : ∀ a, init a ≤ b a)
    (wg : ∀ a x y, g a x y ≤ b a) :
    F (fun a => (l a).foldr (g a) (init a)) := by
  have w (a) (r : List ℕ) : r.foldr (g a) (init a) ≤ b a := by
    cases r
    · exact wi a
    · exact wg _ _ _
  refine F.of_cast ?_ hb (fun a => w a _)
  let k (a) (i) := (l a).length - i
  let val (a) (i) : ℤ := (((l a).drop (k a i)).foldr (g a) (init a) : ℕ)
  let step (a) (i) (z) : ℤ := g a ((l a).getD (k a (i+1)) 0) (cap (b a) z)
  suffices F (fun a => val a (l a).length) by simpa [val,k]
  refine F.rec_of_step val (fun a => b a) step (by fun_prop) ?_ ?_ (by fun_prop) ?_ ?_
  · unfold step k
    fun_prop
  · simp only [val, k, Nat.sub_zero, List.drop_length, List.foldr_nil]
    fun_prop
  · intro a i hi
    have e : k a (i+1) < (l a).length := by unfold k; omega
    have h : k a (i+1)+1 = k a i := by unfold k; omega
    simp [val, step, List.drop_eq_getElem_cons e, e, h, cap, w]
  · simp [val, w]

namespace Table

def sum (t : Table) (l : List ℕ) := l.foldr t.add 0

def prod (t : Table) (l : List ℕ) := l.foldr t.mul t.u

@[fun_prop] theorem sum_f {f : α → Table} {l : α → List ℕ} (hf : F f) (hl : F l) :
    F (fun a => (f a).sum (l a)) := by
  unfold sum
  exact foldr_f (q_f hf) (.const _) hl (by fun_prop)
    (fun _ => Nat.zero_le _) (fun _ => add_le _)

@[fun_prop] theorem prod_f {f : α → Table} {l : α → List ℕ} (hf : F f) (hl : F l) :
    F (fun a => (f a).prod (l a)) := by
  unfold prod
  exact foldr_f (b := fun a => max (f a).q (f a).u) (by fun_prop) (u_f hf) hl (by fun_prop)
    (fun _ => le_max_right _ _) (fun _ _ _ => le_max_of_le_left (mul_le ..))

end Table

namespace Atlas

variable {t : Table} {K : Type} [Field K] (v : Atlas t K)

lemma sum (l : List K) :
    t.sum (l.map fun x => (v.code x).val) = (v.code l.sum).val := by
  unfold Table.sum
  induction l with
  | nil => exact v.zero.symm
  | cons x l ih => rw [List.map_cons, List.foldr_cons, ih, v.add, List.sum_cons]

lemma prod (l : List K) :
    t.prod (l.map fun x => (v.code x).val) = (v.code l.prod).val := by
  unfold Table.prod
  induction l with
  | nil => exact v.one
  | cons x l ih => rw [List.map_cons, List.foldr_cons, ih, v.mul, List.prod_cons]

end Atlas

end OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Recovery.Model.Count
