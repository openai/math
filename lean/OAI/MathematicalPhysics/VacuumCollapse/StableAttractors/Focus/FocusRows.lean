module
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcBasic
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcX
public import Mathlib.Analysis.Complex.Basic

/-!
# Focused-wave formal series ([V] K2.3)

The outer and inner expansions respectively are called rows and columns.
`Rows R` serves on *either* face. It is a double power series ring with
coefficients dual numbers over `R` (for the linearized problem). The two
generators represent `a exp(iΘ)`, `a exp(-iΘ)`, so exactly the harmonic
count and parity rules are built in. It is convenient to use this particular
presentation for termwise operations (e.g. differentiating coefficient
fields, swapping faces in corner expansions).

Compare the intentionally parallel but distinct algebra on
`Quartic.Key`: there with more markers and all generators nilpotent,
here unbounded `n` and only one variation generator. Here the ring
operations are transparent.
-/

@[expose] public section
noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Focus

set_option autoImplicit false

/-- Monomial: powers `p`, `m` of the positive and negative harmonic
generators, and a bit `δ` to indicate variation. -/
@[ext] structure Tone where
  p : ℕ
  m : ℕ
  δ : Bool
  deriving DecidableEq

namespace Tone

/-- Row (or column) index. -/
def n (i : Tone) := i.p + i.m

/-- Harmonic index. -/
def k (i : Tone) := (i.p : ℤ) - i.m

/-- Opposite harmonic. -/
def opp (i : Tone) : Tone := ⟨i.m, i.p, i.δ⟩

instance : Zero Tone := ⟨⟨0, 0, false⟩⟩

@[simp] theorem n_zero : n 0 = 0 := rfl
@[simp] theorem k_zero : k 0 = 0 := rfl
@[simp] theorem δ_zero : δ 0 = false := rfl
@[simp] theorem n_opp (i : Tone) : i.opp.n = i.n := Nat.add_comm _ _
@[simp] theorem k_opp (i : Tone) : i.opp.k = -i.k := (neg_sub ..).symm
@[simp] theorem δ_opp (i : Tone) : i.opp.δ = i.δ := rfl

@[simp] theorem opp_zero : opp 0 = 0 := rfl
@[simp] theorem opp_opp (i : Tone) : i.opp.opp = i := rfl

theorem ext' {i j : Tone} (hn : i.n = j.n) (hk : i.k = j.k) (hd : i.δ = j.δ) :
    i = j := by
  unfold n k at *
  exact Tone.ext (by omega) (by omega) hd

/-- Indices admitted at a given order. -/
abbrev Admits (n : ℕ) (k : ℤ) : Prop :=
  -(n : ℤ) ≤ k ∧ k ≤ n ∧ (n + k) % 2 = 0

def ofNK (n : ℕ) (k : ℤ) (δ : Bool) : Tone :=
  ⟨(n + k).toNat / 2, (n - k).toNat / 2, δ⟩

theorem n_ofNK {n : ℕ} {k : ℤ} (h : Admits n k) (δ : Bool) :
    (ofNK n k δ).n = n := by
  unfold Admits at h
  simp only [Tone.n, ofNK]; omega

theorem k_ofNK {n : ℕ} {k : ℤ} (h : Admits n k) (δ : Bool) :
    (ofNK n k δ).k = k := by
  unfold Admits at h
  simp only [Tone.k, ofNK]; omega

@[simp] theorem δ_ofNK (n : ℕ) (k : ℤ) (δ : Bool) : (ofNK n k δ).δ = δ := rfl

theorem admits (i : Tone) : Admits i.n i.k := by
  unfold Admits n k
  omega

@[simp] theorem ofNK_self (i : Tone) : ofNK i.n i.k i.δ = i :=
  ext' (n_ofNK i.admits _) (k_ofNK i.admits _) rfl

/-- Monomial multiplication relation. -/
structure Mix (i j t : Tone) : Prop where
  n : i.n + j.n = t.n
  k : i.k + j.k = t.k
  d : i.δ.toNat + j.δ.toNat = t.δ.toNat

/-- Index of the product (if both terms are pure variations the
product is zero and the result is immaterial). -/
def joint (i j : Tone) : Tone := ⟨i.p + j.p, i.m + j.m, i.δ || j.δ⟩

variable {i j z t : Tone}

theorem mix_joint (h : i.δ.toNat + j.δ.toNat ≤ 1) :
    Mix i j (joint i j) := by
  constructor
  · simp only [n, joint]; omega
  · simp only [k, joint]; omega
  · simp only [joint]
    revert h
    cases i.δ <;> cases j.δ <;> decide

theorem ext'' (hn : i.n = j.n) (hk : i.k = j.k)
    (hd : i.δ.toNat = j.δ.toNat) : i = j := by
  refine ext' hn hk ?_
  revert hd
  cases i.δ <;> cases j.δ <;> decide

theorem Mix.joint_eq (h : Mix i j t) : joint i j = t := by
  have hx : i.δ.toNat + j.δ.toNat ≤ 1 := h.d.trans_le t.δ.toNat_le
  have h' := mix_joint hx
  exact ext'' (h'.n.symm.trans h.n) (h'.k.symm.trans h.k) (h'.d.symm.trans h.d)

theorem Mix.swap (h : Mix i j t) : Mix j i t :=
  ⟨(add_comm ..).trans h.n, (add_comm ..).trans h.k, (add_comm ..).trans h.d⟩

@[simp] theorem mix_zero_left : Mix 0 j t ↔ j = t := by
  constructor
  · rintro ⟨hn, hk, hd⟩
    exact ext'' (by simpa using hn) (by simpa using hk) (by simpa using hd)
  · rintro rfl; constructor <;> simp

@[simp] theorem mix_zero_right : Mix i 0 t ↔ i = t :=
  Iff.trans ⟨Mix.swap, Mix.swap⟩ mix_zero_left

private theorem assocR {u : Tone} (h : Mix i j t) (g : Mix t z u) :
    Mix i (joint j z) u ∧ Mix j z (joint j z) := by
  have hd : j.δ.toNat + z.δ.toNat ≤ 1 := by
    apply (Nat.le_add_left _ i.δ.toNat).trans
    rw [← add_assoc, h.d, g.d]
    exact u.δ.toNat_le
  have m := mix_joint hd
  refine ⟨?_, m⟩
  exact ⟨by rw [← m.n, ← add_assoc, h.n, g.n], by rw [← m.k, ← add_assoc, h.k, g.k],
    by rw [← m.d, ← add_assoc, h.d, g.d]⟩

private theorem assocL {u : Tone} (h : Mix j z t) (g : Mix i t u) :
    Mix (joint i j) z u ∧ Mix i j (joint i j) := by
  obtain ⟨a, b⟩ := assocR h.swap g.swap
  rw [b.swap.joint_eq]
  exact ⟨a.swap, b.swap⟩

open Finset

/-- Finite set of tones through order `N`. -/
def through (N : ℕ) : Finset Tone :=
  (range (N+1)).biUnion fun p => (range (N-p+1)).biUnion fun m =>
    univ.image fun δ => (⟨p, m, δ⟩ : Tone)

@[simp] theorem mem_through {N : ℕ} : i ∈ through N ↔ i.n ≤ N := by
  simp only [through, mem_biUnion, mem_range, mem_image, mem_univ, true_and]
  constructor
  · rintro ⟨p, hp, m, hm, δ, rfl⟩
    change p + m ≤ _
    omega
  · intro h
    unfold n at h
    exact ⟨i.p, by omega, i.m, by omega, i.δ, rfl⟩

open Classical in
/-- All factorizations contributing to the coefficient at this tone. -/
def splits (t : Tone) : Finset (Tone × Tone) :=
  ((through t.n) ×ˢ (through t.n)).filter fun p => Mix p.1 p.2 t

@[simp] theorem mem_splits {p : Tone × Tone} :
    p ∈ splits t ↔ Mix p.1 p.2 t := by
  classical
  rw [splits, mem_filter, mem_product, mem_through, mem_through]
  exact and_iff_right_of_imp fun h => by
    have := h.n
    omega

theorem splits_assoc {M : Type*} [AddCommMonoid M] (f : Tone → Tone → Tone → M) (t : Tone) :
    (∑ a ∈ splits t, ∑ b ∈ splits a.1, f b.1 b.2 a.2) =
    ∑ a ∈ splits t, ∑ b ∈ splits a.2, f a.1 b.1 b.2 := by
  rw [sum_sigma', sum_sigma']
  refine sum_bij'
    (fun ⟨(_, z), (i, j)⟩ _ => ⟨(i, joint j z), (j, z)⟩)
    (fun ⟨(i, _), (j, z)⟩ _ => ⟨(joint i j, z), (i, j)⟩)
    ?_ ?_ ?_ ?_ (fun _ _ => rfl)
  all_goals simp only [mem_sigma, mem_splits]
  · exact fun _ h => assocR h.2 h.1
  · exact fun _ h => assocL h.2 h.1
  all_goals rintro _ ⟨_, h⟩; rw [h.joint_eq]

theorem splits_swap {M : Type*} [AddCommMonoid M] (f : Tone → Tone → M) (t : Tone) :
    (∑ a ∈ splits t, f a.1 a.2) = ∑ a ∈ splits t, f a.2 a.1 :=
  sum_bij' (fun a _ => a.swap) (fun a _ => a.swap)
    (fun _ h => mem_splits.mpr (mem_splits.mp h).swap)
    (fun _ h => mem_splits.mpr (mem_splits.mp h).swap)
    (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl)

end Tone

/-- Formal series ring indexed by tones. -/
structure Rows (R : Type*) where
  data : Tone → R

namespace Rows
variable {R : Type*}

/-- Coefficient access. -/
def coef (i : Tone) (f : Rows R) : R := f.data i

@[simp] theorem coef_mk (i : Tone) (f : Tone → R) : coef i ⟨f⟩ = f i := rfl
@[simp] theorem mk_coef (f : Rows R) : mk (coef · f) = f := rfl

@[ext] theorem ext {f g : Rows R} : (∀ i, coef i f = coef i g) → f = g :=
  fun h => congrArg mk (funext h)

variable (R) in
def equiv : Rows R ≃ (Tone → R) := ⟨data, mk, fun _ => rfl, fun _ => rfl⟩

instance [AddCommGroup R] : AddCommGroup (Rows R) := (equiv R).addCommGroup

section
variable [AddCommGroup R]

@[simp] theorem coef_zero (i : Tone) : coef i (0 : Rows R) = 0 := rfl
@[simp] theorem coef_add (i : Tone) (f g : Rows R) : coef i (f+g) = coef i f + coef i g := rfl
@[simp] theorem coef_sub (i : Tone) (f g : Rows R) : coef i (f-g) = coef i f - coef i g := rfl
@[simp] theorem coef_neg (i : Tone) (f : Rows R) : coef i (-f) = -coef i f := rfl

@[simp] theorem coef_sum {ι : Type*} (i : Tone) (s : Finset ι) (f : ι → Rows R) :
    coef i (∑ j ∈ s, f j) = ∑ j ∈ s, coef i (f j) :=
  map_sum (⟨⟨coef i, rfl⟩, fun _ _ => rfl⟩ : Rows R →+ R) f s

end

/-- Single-term series. -/
def oneAt [Zero R] (j : Tone) (r : R) : Rows R :=
  ⟨fun i => if i = j then r else 0⟩

@[simp] theorem coef_oneAt [Zero R] (i j : Tone) (r : R) :
    coef i (oneAt j r) = if i = j then r else 0 := rfl

section CommRing
variable [CommRing R]

instance : One (Rows R) := ⟨oneAt 0 1⟩

instance : Mul (Rows R) :=
  ⟨fun f g => ⟨fun i => ∑ p ∈ i.splits, coef p.1 f * coef p.2 g⟩⟩

theorem coef_one (i : Tone) :
    coef i (1 : Rows R) = if i = 0 then 1 else 0 := rfl

theorem coef_mul (i : Tone) (f g : Rows R) :
    coef i (f*g) = ∑ p ∈ i.splits, coef p.1 f * coef p.2 g := rfl

theorem comm' (f g : Rows R) : f*g = g*f := by
  ext i
  rw [coef_mul, coef_mul, Tone.splits_swap (fun p q => coef p f * coef q g)]
  exact Finset.sum_congr rfl fun _ _ => mul_comm ..

theorem coef_const_mul (i : Tone) (r : R) (f : Rows R) :
    coef i (oneAt 0 r * f) = r * coef i f := by
  rw [coef_mul, Finset.sum_eq_single_of_mem (0, i) (by simp)]
  · simp
  · rintro ⟨j, k⟩ h ne
    have hj : j ≠ 0 := by
      rintro rfl
      simp only [Tone.mem_splits, Tone.mix_zero_left] at h
      exact ne (by rw [h])
    simp [hj]

theorem one_mul' (f : Rows R) : 1*f = f := by
  ext i
  exact (coef_const_mul ..).trans (one_mul _)

instance : CommRing (Rows R) where
  one_mul := one_mul'
  mul_one _ := (comm' ..).trans (one_mul' _)
  mul_comm := comm'
  mul_assoc f g h := by
    ext i
    simp only [coef_mul, Finset.sum_mul, Finset.mul_sum, _root_.mul_assoc]
    exact Tone.splits_assoc (fun a b c => coef a f * (coef b g * coef c h)) i
  zero_mul _ := by ext; simp [coef_mul]
  mul_zero _ := by ext; simp [coef_mul]
  left_distrib _ _ _ := by ext; simp only [coef_mul, coef_add, mul_add, Finset.sum_add_distrib]
  right_distrib _ _ _ := by ext; simp only [coef_mul, coef_add, add_mul, Finset.sum_add_distrib]

/-- Constant series homomorphism. -/
def C : R →+* Rows R where
  toFun := oneAt 0
  map_zero' := by ext; simp
  map_add' _ _ := by ext; simp only [coef_add, coef_oneAt]; split <;> simp
  map_one' := rfl
  map_mul' _ _ := by ext; rw [coef_const_mul]; simp

@[simp] theorem coef_C (i : Tone) (r : R) :
    coef i (C r) = if i = 0 then r else 0 := rfl

theorem coef_C_mul (i : Tone) (r : R) (f : Rows R) :
    coef i (C r * f) = r * coef i f := coef_const_mul ..

variable (S : Type*) [Field S] [Algebra S R]

instance : Algebra S (Rows R) where
  smul s f := ⟨fun i => s • coef i f⟩
  algebraMap := C.comp (algebraMap S R)
  commutes' _ _ := mul_comm ..
  smul_def' s f := by
    ext i
    exact (Algebra.smul_def ..).trans (coef_C_mul i _ f).symm

variable {S}

@[simp] theorem coef_smul (i : Tone) (s : S) (f : Rows R) :
    coef i (s • f) = s • coef i f := rfl

theorem coef_algebraMap (i : Tone) (s : S) :
    coef i (algebraMap S (Rows R) s) = if i = 0 then algebraMap S R s else 0 := rfl

end CommRing

/-- Read a (possibly excluded) mode. -/
def cell [Zero R] (n : ℕ) (k : ℤ) (δ : Bool) (f : Rows R) : R :=
  if Tone.Admits n k then coef (Tone.ofNK n k δ) f else 0

@[simp] theorem cell_self [Zero R] (i : Tone) (f : Rows R) :
    cell i.n i.k i.δ f = coef i f := by simp [cell, i.admits]

/-- Termwise operator. -/
def map {S : Type*} (F : R → S) (f : Rows R) : Rows S := ⟨fun i => F (coef i f)⟩

@[simp] theorem coef_map {S : Type*} (i : Tone) (F : R → S) (f : Rows R) :
    coef i (map F f) = F (coef i f) := rfl

/-- Derivative in the fast-phase variable. -/
def angDer [SMul ℂ R] (f : Rows R) : Rows R :=
  ⟨fun i => (Complex.I * i.k) • coef i f⟩

@[simp] theorem coef_angDer [SMul ℂ R] (i : Tone) (f : Rows R) :
    coef i (angDer f) = (Complex.I * i.k) • coef i f := rfl

end Rows

/-- A scalar field used in the expansion. -/
abbrev Sheet := Rows (X 4 → ℂ)

open Rows

/-- Termwise spacetime derivative. -/
def sdiff (s : Fin 4) : Sheet → Sheet := Rows.map (pd s)

@[simp] theorem coef_sdiff (i : Tone) (s : Fin 4) (f : Sheet) :
    coef i (sdiff s f) = pd s (coef i f) := rfl

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Focus
