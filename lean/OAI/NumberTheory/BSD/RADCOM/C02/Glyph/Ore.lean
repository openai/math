module
public import OAI.NumberTheory.BSD.RADCOM.C02.Glyph.Tablet
public import OAI.NumberTheory.BSD.RADCOM.C03.Lit.BudgetMatrix
public import OAI.NumberTheory.BSD.RADCOM.C03.Lit.BudgetLocal

/-! # Eligible blocks lift to codes -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BSD.RADCOM.Graph
open OAI.NumberTheory.HeckeWeil AR G
open Sheet Filter
open scoped Topology

open scoped Classical Kronecker
namespace Glyph
open Budget

/-- Literal endomorphism family. -/
abbrev Bar (n) := ∀ D, Square n D KB

variable {n m k : ℕ} {I : Slots}

def kron (h : n + m = k) (A : Bar n) (B : Bar m) : Bar k := fun D =>
  (A D ⊗ₖ B D).submatrix (zip n m k h D).symm (zip n m k h D).symm

lemma kron_entry (h : n + m = k) (A : Bar n) (B : Bar m) (D x y x' y') :
    kron h A B D (zip n m k h D (x,y)) (zip n m k h D (x',y')) =
      A D x x' * B D y y' := by
  simp [kron]

def braid (h : n + m = k) : Bar k := fun D =>
  Matrix.of fun i j => if i = twist n m k h D j then 1 else 0

/-- Integral finite-fee on an eventual set. -/
structure Ore (F : NF) (A : Bar n) : Prop where
  based : Based F (entries A)
  whole : Whole (entries A)
  paid : Paid (entries A)

variable {F : NF} {A B : Bar n}

namespace Ore

lemma zero : Ore F (0 : Bar n) := ⟨ent_zero, ent_zero, ent_zero⟩
lemma one : Ore F (1 : Bar n) := ⟨ent_one, ent_one, ent_one⟩

lemma add (a : Ore F A) (b : Ore F B) : Ore F (A+B) :=
  ⟨ent_add a.based b.based, ent_add a.whole b.whole, ent_add a.paid b.paid⟩

lemma mul (a : Ore F A) (b : Ore F B) : Ore F (A*B) := by
  have h : Subexp (fun D => Fintype.card (Word n D)) := by
    simp_rw [card_word]
    exact (subexp_id.pow 2).pow n
  exact ⟨ent_mul a.based b.based h, ent_mul a.whole b.whole h, ent_mul a.paid b.paid h⟩

lemma kron (h : n + m = k) {C : Bar m} (a : Ore F A) (c : Ore F C) :
    Ore F (kron h A C) :=
  ⟨ent_submatrix (ent_kron a.based c.based) ..,
   ent_submatrix (ent_kron a.whole c.whole) ..,
   ent_submatrix (ent_kron a.paid c.paid) ..⟩

lemma braid (h : n + m = k) : Ore F (braid h) := by
  constructor <;>
    (refine ent_of (binsert bone) (Eventually.of_forall ?_)
     intro D i j
     simp [Glyph.braid]
     exact Classical.or_iff_not_imp_left.mpr not_not.mp)

lemma sum {α : Type*} (s : Finset α) (f : α → Bar n) (ok : ∀ i, Ore F (f i)) :
    Ore F (∑ i ∈ s, f i) := by
  induction s using Finset.induction with
  | empty => rw [Finset.sum_empty]; exact zero
  | @insert _ _ hi ih => rw [Finset.sum_insert hi]; exact (ok _).add ih

end Ore

def PaysFee (A : Bar n) (h : ℝ) := Pays (h • Bill.atRP none) (entries A)

lemma PaysFee.zero (h : ℝ) : PaysFee (0 : Bar n) h := ent_zero

lemma PaysFee.mono {h k} (p : PaysFee A h) (l : h ≤ k) : PaysFee A k :=
  Pays.mono p (smul_le_smul_of_nonneg_right l (Bill.atRP_nonneg _))

lemma Ore.exists_fee (a : Ore F A) : ∃ h, PaysFee A h :=
  a.whole.exists_pays_arch a.based a.paid

abbrev ι (F : NF) : F →+* KB := algebraMap F KB

def Represents (c : Code F I n) (i j : I) (A : Bar n) : Prop :=
  ∀ᶠ D in divFilter, (brick c D i j).map (ι F) = A D

private structure FitsEntry (h : ℝ) (D : ℕ) (x : F) : Prop where
  integral : IsIntegral ℤ x
  bound : ∀ σ : F →+* ℂ, ‖σ x‖ ≤ Real.exp (dsq D * h)

private lemma FitsEntry.zero {h D} : FitsEntry h D (0 : F) :=
  ⟨isIntegral_zero, by simp [Real.exp_nonneg]⟩

private lemma descending {h g : ℝ} (a : Ore F A) (p : PaysFee A h) (l : h < g) :
    ∀ᶠ D in divFilter, ∀ i j, ∃ x, FitsEntry g D x ∧ ι F x = A D i j := by
  filter_upwards [a.based.eventually_mem, whole_entries.mp a.whole,
    Pays.uniform p a.based (sub_pos.mpr l)] with D b w u i j
  let x : F := ⟨A D i j, b (entry_mem A i j)⟩
  refine ⟨x, ⟨isIntegral_algebraMap_iff.mp (w i j), ?_⟩, rfl⟩
  intro σ
  obtain ⟨τ, e⟩ := Emb.restr_surjective (r := none) F σ
  rw [← e]
  change τ.av.abs (A D i j) ≤ _
  simpa using u _ (entry_mem A i j) τ.av

/-- Lift an array of blocks to a code on an eventual set. Only the blocks
from source to target are used. Fee can be made arbitrarily close. -/
lemma lift_fee (s : I → Bool) (A : I → I → Bar n)
    (a : ∀ i j, Ore F (A i j)) {h g} (hp : ∀ i j, PaysFee (A i j) h)
    (l : h < g) (ng : 0 ≤ g) :
    ∃ c : Code F I n, c.src = s ∧ c.fee = g ∧
      ∀ i j, s i = false → s j → Represents c i j (A i j) := by
  let P (D : ℕ) (x : KB) := ∃ y, FitsEntry g D y ∧ ι F y = x
  let f D x : F := if h : P D x then h.choose else 0
  let m D : Matrix (Ix I n D) (Ix I n D) F := Matrix.of fun x y =>
    if s x.1 = false ∧ s y.1 then f D (A x.1 y.1 D x.2 y.2) else 0
  have supp D x y (n : m D x y ≠ 0) : s x.1 = false ∧ s y.1 := by
    by_contra t
    exact n (ite_eq_right t)
  have ok D x y : FitsEntry g D (m D x y) := by
    unfold m; rw [Matrix.of_apply]; split
    · unfold f
      split
      · rename_i w; exact w.choose_spec.1
      · exact FitsEntry.zero
    · exact FitsEntry.zero
  let c : Code F I n := ⟨s,m,supp,fun D x y => (ok D x y).integral,
    g,ng, fun D x y => (ok D x y).bound⟩
  refine ⟨c,rfl,rfl,fun i j hi hj =>
    (descending (a i j) (hp i j) l).mono fun D t => ?_⟩
  ext x y
  change ι F (if s i = false ∧ s j then f D (A i j D x y) else 0) = _
  unfold f
  rw [ite_eq_left ⟨hi,hj⟩, dite_eq_left (show P D _ from t x y)]
  exact (t x y).choose_spec.2

lemma lift_bar (s : I → Bool) (A : I → I → Bar n) (a : ∀ i j, Ore F (A i j)) :
    ∃ c : Code F I n, c.src = s ∧ ∀ i j, s i = false → s j → Represents c i j (A i j) := by
  choose f hf using fun p : I × I => (a p.1 p.2).exists_fee
  obtain ⟨h,hh⟩ := (Set.finite_range f).bddAbove
  obtain ⟨g, hg⟩ := exists_gt (max h 0)
  obtain ⟨c,hc,-,p⟩ := lift_fee s A a
    (fun i j => (hf (i,j)).mono (hh (Set.mem_range_self (i,j))))
    ((le_max_left ..).trans_lt hg)
    ((le_max_right ..).trans hg.le)
  exact ⟨c,hc,p⟩

lemma Ore.two (a : Ore F A) :
    ∃ c : Code F .two n, c.src = Bool.not ∧ Represents c true false A := by
  obtain ⟨c,hc,p⟩ := lift_bar (I := .two) Bool.not (fun _ _ => A) (fun _ _ => a)
  exact ⟨c,hc,p true false rfl rfl⟩

lemma represents_axes (s : I → Bool) (i j : I) :
    Represents (axes F I n s) i j 0 := by
  refine Eventually.of_forall fun D => ?_
  ext
  exact map_zero (ι F)

lemma braid_code (F : NF) (h : n + m = k) :
    ∃ c : Code F .two k, Code.Swap n m k h c ∧ Represents c true false (braid h) := by
  let c : Code F .two k :=
    { src := Bool.not
      mat := fun D => Matrix.of fun x y =>
        if x.1 ∧ y.1 = false ∧ x.2 = twist n m k h D y.2 then 1 else 0
      support := by
        rintro D x y
        simp
        tauto
      integral := by
        intro D x y; rw [Matrix.of_apply]; split
        · exact isIntegral_one
        · exact isIntegral_zero
      fee := 0
      nonneg := le_rfl
      bound := by
        intro D x y σ; rw [Matrix.of_apply]; split <;> simp }
  refine ⟨c, ⟨rfl, by simp [c]⟩, ?_⟩
  refine Eventually.of_forall fun D => ?_
  ext x y
  simp [braid, brick, c, apply_ite]

lemma Represents.cyl {c : Code F I n} {i j : I} (a : Represents c i j A) (h : n + m = k) :
    ∃ u, Code.Cyl n m k h c u ∧ Represents u i j (kron h A 1) := by
  let e D := (zip n m k h D).symm
  let u : Code F I k :=
    { src := c.src
      mat := fun D => Matrix.of fun x y =>
        if (e D x.2).2 = (e D y.2).2
          then c.mat D (x.1,(e D x.2).1) (y.1,(e D y.2).1) else 0
      support := by
        intro D x y; rw [Matrix.of_apply]; split
        · exact c.support _ _ _
        · simp
      integral := by
        intro D x y; rw [Matrix.of_apply]; split
        · exact c.integral ..
        · exact isIntegral_zero
      fee := c.fee
      nonneg := c.nonneg
      bound := by
        intro D x y σ; rw [Matrix.of_apply]; split
        · exact c.bound ..
        · simp [Real.exp_nonneg] }
  have b : Code.Cyl n m k h c u := ⟨rfl, by simp [u,e]⟩
  refine ⟨u,b, Eventually.mono a fun D t => ?_⟩
  ext r s
  obtain ⟨⟨x,y⟩,rfl⟩ := (zip n m k h D).surjective r
  obtain ⟨⟨x',y'⟩,rfl⟩ := (zip n m k h D).surjective s
  rw [kron_entry, ← t]
  by_cases hy : y = y' <;> simp [brick, b.mat, Matrix.one_apply, hy]


/-! ## Zip and braid algebra -/

lemma zip_left (n D) (u) (x : Word n D) : zip 0 n n (by omega) D (u,x) = x := by
  rw [zip]
  rfl

lemma zip_succ (h : n + m = k) (D b x y) :
    zip (n+1) m (k+1) (by omega) D ((b,x),y) = (b,zip n m k h D (x,y)) := by
  rw [zip]
  rfl

lemma zip_right (n D) (x : Word n D) (u) : zip n 0 n rfl D (x,u) = x := by
  induction n with
  | zero => rw [zip_left]; cases u; cases x; rfl
  | succ n ih =>
    rcases x with ⟨b,x⟩
    rw [zip_succ (show n + 0 = n from rfl), ih]

lemma zip_assoc {p q l} (h : n + m = p) (j : m + k = q) (e : p + k = l)
    (D x y z) :
    zip p k l e D (zip n m p h D (x,y), z) =
      zip n q l (by omega) D (x, zip m k q j D (y,z)) := by
  induction n generalizing p l with
  | zero =>
    obtain rfl : p = m := by omega
    obtain rfl : l = q := by omega
    rw [zip_left, zip_left]
  | succ n ih =>
    cases p with
    | zero => omega
    | succ p =>
    cases l with
    | zero => omega
    | succ l =>
    rcases x with ⟨b,x⟩
    have h' : n + m = p := by omega
    have e' : p + k = l := by omega
    have f' : n + q = l := by omega
    rw [zip_succ h', zip_succ e', zip_succ f', ih]

lemma twist_zip (h : n + m = k) (D x y) :
    twist n m k h D (zip n m k h D (x,y)) = zip m n k (by omega) D (y,x) := by
  simp [twist]

lemma braid_right (n) : braid (show n + 0 = n from rfl) = 1 := by
  ext D i j
  have e := twist_zip (show n + 0 = n from rfl) D j ()
  rw [zip_right, zip_left] at e
  simp [braid, e, Matrix.one_apply]

lemma kron_mul (h : n + m = k) (A B : Bar n) (C D : Bar m) :
    kron h A C * kron h B D = kron h (A * B) (C * D) := by
  funext d
  simp only [Pi.mul_apply, kron]
  rw [Matrix.submatrix_mul_equiv, Matrix.mul_kronecker_mul]

lemma braid_kron (h : n + m = k) (h' : m + n = k) (A : Bar n) (C : Bar m) :
    braid h * kron h A C = kron h' C A * braid h := by
  ext D i j
  obtain ⟨⟨y,x⟩,rfl⟩ := (zip m n k h' D).surjective i
  obtain ⟨⟨x',y'⟩,rfl⟩ := (zip n m k h D).surjective j
  rw [Pi.mul_apply, Pi.mul_apply, Matrix.mul_apply, Matrix.mul_apply,
    Fintype.sum_eq_single (zip n m k h D (x,y)),
    Fintype.sum_eq_single (zip m n k h' D (y',x'))]
  · simp [braid, twist_zip, kron_entry, mul_comm]
  · intro i hi; simp [braid, twist_zip, hi]
  · intro i hi
    have ne : zip m n k h' D (y,x) ≠ twist n m k h D i :=
      fun e => hi ((twist n m k h D).injective (by rw [twist_zip, e]))
    simp [braid, ne]

end Glyph
end OAI.NumberTheory.BSD.RADCOM.Graph
