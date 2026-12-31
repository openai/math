module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Micro.SignRayDefs
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Micro.PDODefs
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Micro.LinearDefs
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Micro.FourierUltraDefs
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Micro.FourierArray
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.RealArith
public import Mathlib.Tactic.IrreducibleDef

/-!
# Quantized operators with raw symbols

`Quant` keeps a symbol (e.g. principal and subprincipal).
The symbol needn't be smooth. We require an approximating smooth
symbol with a small loss per derivative (< .005 in x and ξ), and
agreement of the operator with its Weyl quantization modulo lower order.
This is formulated with nonstandard analysis.

`requant` is a standard way to quantize, by first polishing the symbol.

`QuantAPI`: the main estimates. Several classes collected in this
one (so the subclasses can be used to stage the proofs). For convenience,
many lemmas are exported into namespaces, e.g. `QuantCompAPI.comp` into
`Quant` for dot notation. Typical style:

    variable [QuantAPI]
    ...
    have h := h₁.comp h₂

The side condition on orders/gains (here `g ≤ 99/100`) is here and in
other lemmas an auto-param to be proved by rational arithmetic, for
common cases with concrete gains. Supply explicitly if necessary.
Also:

* `h.order`, `h.gain`, `h.weaken` to convert.
* `h.lite` to forget fullness. For a full estimate `h`, can write
  `h.asFull full` for a variable fullness level.
* `h.ps` for a full `Quant` estimate.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Micro

set_option autoImplicit false

@[expose] public section

noncomputable section

open scoped Extensions.Matrix RealArith

open Ultra Set
open scoped Matrix Matrix.Norms.Elementwise ComplexConjugate ContDiff
open scoped FastInstances FastInstances.Elementwise
sb_fix_matrix

/-! ## Blocks -/

section

variable {P Q I J K : Type}

/-- Block entry (outer index first). -/
def mbent (A : Matrix (Q × J) (P × I) ℂ) (q : Q) (p : P) : Matrix J I ℂ :=
  A.submatrix (Prod.mk q) (Prod.mk p)

def mbuild (A : Q → P → Matrix J I ℂ) : Matrix (Q × J) (P × I) ℂ :=
  Matrix.of fun j i => A j.1 i.1 j.2 i.2

open Classical in
def mdiag (A : P → Matrix J I ℂ) : Matrix (P × J) (P × I) ℂ :=
  mbuild fun q p => if q = p then A p else 0

@[simp] lemma mbent_mbuild (A : Q → P → Matrix J I ℂ) : mbent (mbuild A) = A := rfl

@[simp] lemma mbuild_mbent (A : Matrix (Q × J) (P × I) ℂ) : mbuild (mbent A) = A := rfl

@[simp] lemma mbent_mdiag (A : P → Matrix J I ℂ) (p : P) :
    mbent (mdiag A) p p = A p := by simp [mdiag]

@[simp] lemma mbent_mdiag_ne (A : P → Matrix J I ℂ) {q p : P} (h : q ≠ p) :
    mbent (mdiag A) q p = 0 := by simp [mdiag, h]

lemma mbent_ext {A B : Matrix (Q × J) (P × I) ℂ}
    (h : ∀ q p, mbent A q p = mbent B q p) : A = B :=
  congrArg mbuild (show mbent A = mbent B from funext fun q => funext (h q))

section

variable (A B : Matrix (Q × J) (P × I) ℂ)

lemma mbent_add (q p) :
    mbent (A + B) q p = mbent A q p + mbent B q p := rfl

lemma mbent_sub (q p) :
    mbent (A - B) q p = mbent A q p - mbent B q p := rfl

lemma mbent_neg (q p) : mbent (-A) q p = -mbent A q p := rfl

lemma mbent_smul (c : ℂ) (q p) : mbent (c • A) q p = c • mbent A q p := rfl

lemma mbent_star (p q) : mbent Aᴴ p q = (mbent A q p)ᴴ := rfl

variable [Fintype Q] [Fintype J]

lemma mbent_mul {R : Type} (C : Matrix (R × K) (Q × J) ℂ)
    (D : Matrix (Q × J) (P × I) ℂ) (r p) :
    mbent (C * D) r p = ∑ q, mbent C r q * mbent D q p := by
  ext k i
  rw [Matrix.sum_apply]
  change (C * D) (r,k) (p,i) = _
  rw [Matrix.mul_apply, Fintype.sum_prod_type]
  rfl

lemma mbent_mdiag_mul (C : Q → Matrix K J ℂ) (D : Matrix (Q × J) (P × I) ℂ) (q p) :
    mbent (mdiag C * D) q p = C q * mbent D q p := by
  rw [mbent_mul, Finset.sum_eq_single q]
  · rw [mbent_mdiag]
  · intro r _ hr
    rw [mbent_mdiag_ne _ hr.symm, Matrix.zero_mul]
  · simp

lemma mbent_mul_mdiag (C : Matrix (P × K) (Q × J) ℂ) (D : Q → Matrix J I ℂ) (p q) :
    mbent (C * mdiag D) p q = mbent C p q * D q := by
  rw [mbent_mul, Finset.sum_eq_single q]
  · rw [mbent_mdiag]
  · intro r _ hr
    rw [mbent_mdiag_ne _ hr, Matrix.mul_zero]
  · simp

lemma mdiag_mul (C : Q → Matrix K J ℂ) (D : Q → Matrix J I ℂ) :
    mdiag C * mdiag D = mdiag (fun q => C q * D q) := by
  refine mbent_ext (fun q r => ?_)
  rw [mbent_mdiag_mul]
  by_cases h : q = r
  · subst r
    simp
  · simp [h]

end

section

variable (A B : P → Matrix J I ℂ)

lemma mdiag_star : (mdiag A)ᴴ = mdiag (fun p => (A p)ᴴ) :=
  mbent_ext fun q p => by
    rw [mbent_star]
    by_cases h : q = p
    · subst q; simp
    · simp [h, Ne.symm h]

lemma mdiag_add : mdiag (A + B) = mdiag A + mdiag B :=
  mbent_ext fun q p => by
    rw [mbent_add]
    by_cases h : q = p
    · subst q; simp
    · simp [h]

lemma mdiag_smul (c : ℂ) (D : P → Matrix J I ℂ) :
    mdiag (c • D) = c • mdiag D :=
  mbent_ext fun q p => by
    rw [mbent_smul]
    by_cases h : q = p
    · subst q; simp
    · simp [h]

lemma mdiag_one [DecidableEq P] [DecidableEq I] :
    mdiag (fun _ : P => (1 : Matrix I I ℂ)) = 1 := by
  ext ⟨q,j⟩ ⟨p,i⟩
  change mbent (mdiag fun _ : P => (1 : Matrix I I ℂ)) q p j i = _
  by_cases h : q = p
  · subst q; simp [Matrix.one_apply]
  · simp [h]

end

variable {n : ℕ}

/-- For symbols, block entry. -/
def sentry (a : MSym n (P × I) (Q × J)) (q : Q) (p : P) : MSym n I J :=
  fun z => mbent (a z) q p

def sblock (a : Q → P → MSym n I J) : MSym n (P × I) (Q × J) :=
  fun z => mbuild (fun q p => a q p z)

def sdiag (a : P → MSym n I J) : MSym n (P × I) (P × J) :=
  fun z => mdiag (fun p => a p z)

@[simp] lemma sentry_sblock (a : Q → P → MSym n I J) : sentry (sblock a) = a := rfl

@[simp] lemma sentry_sdiag (a : P → MSym n I J) (p : P) :
    sentry (sdiag a) p p = a p :=
  funext fun z => mbent_mdiag (fun i => a i z) _

@[simp] lemma sentry_sdiag_ne (a : P → MSym n I J) {q p : P} (h : q ≠ p) :
    sentry (sdiag a) q p = 0 :=
  funext fun z => mbent_mdiag_ne (fun i => a i z) h

variable {L : Type}

/-- Diagonal operator for the `bentry` indexing. -/
def bdiag (T : P → Op (K × I) (L × J)) : Op (K × P × I) (L × P × J) :=
  LinearMap.pi fun (l, p, j) => LinearMap.proj (l, j) ∘ₗ T p ∘ₗ bpr p

@[simp] lemma bpr_bdiag (T : P → Op (K × I) (L × J)) (x) (p) :
    bpr p (bdiag T x) = T p (bpr p x) := rfl

@[simp] lemma bentry_bdiag (T : P → Op (K × I) (L × J)) (p) :
    bentry (bdiag T) p p = T p :=
  LinearMap.ext fun x => by
    change T p (bpr p (binj p x)) = _
    rw [bpr_binj_self]

@[simp] lemma bentry_bdiag_ne (T : P → Op (K × I) (L × J)) {q p} (h : q ≠ p) :
    bentry (bdiag T) q p = 0 :=
  LinearMap.ext fun x => by
    change T q (bpr q (binj p x)) = 0
    rw [bpr_binj_ne h, map_zero]

section

variable (T U : P → Op (K × I) (L × J))

lemma bdiag_add : bdiag (T + U) = bdiag T + bdiag U := rfl

lemma bdiag_sub : bdiag (T - U) = bdiag T - bdiag U := rfl

lemma bdiag_smul (c : ℂ) : bdiag (c • T) = c • bdiag T := rfl

lemma bdiag_id :
    bdiag (fun _ : P => (LinearMap.id : Op (K × I) (K × I))) = LinearMap.id := rfl

lemma bdiag_binj (p : P) (x) : bdiag T (binj p x) = binj p (T p x) :=
  bpr_ext fun q => by
    rw [bpr_bdiag]
    by_cases h : q = p
    · subst q; simp
    · simp [h]

variable {L' J' : Type}

lemma bdiag_comp (C : P → Op (L × J) (L' × J')) (D : P → Op (K × I) (L × J)) :
    bdiag C ∘ₗ bdiag D = bdiag (fun p => C p ∘ₗ D p) := rfl

lemma bentry_bdiag_comp (C : Q → Op (L × J) (L' × J'))
    (D : Op (K × P × I) (L × Q × J)) (q p) :
    bentry (bdiag C ∘ₗ D) q p = C q ∘ₗ bentry D q p := rfl

lemma bentry_comp_bdiag (C : Op (L × P × J) (L' × Q × J'))
    (D : P → Op (K × I) (L × J)) (q p) :
    bentry (C ∘ₗ bdiag D) q p = bentry C q p ∘ₗ D p :=
  LinearMap.ext fun _ => by simp only [bentry, LinearMap.comp_apply, bdiag_binj]

end

end

/-! ## Quantizations -/

section

variable {n : ℕ} {I J K : Type}

/-- Exterior of the unit frequency ball. -/
def freqExterior (n : ℕ) : Set (PS n) := {z | 1 < rad z.2}

structure ExteriorSym {E : Type} [NormedAddCommGroup E]
    (b : Budget) (m : ℝ) (a : Hy (PS n → E)) : Prop where
  cont : Ev (ContinuousOn a (freqExterior n))
  per : Ev (∀ ξ, 1 < rad ξ → TPer fun x => a (x, ξ))
  bd (z : Hy (PS n)) (hz : Ev (z ∈ freqExterior n)) :
    ‖a z‖ ≲[b] brk z.2 ^ m

/-- Preliminary cutoff to use a symbol defined on the exterior. -/
def skinPhase : MSym n I J →ₗ[ℂ] MSym n I J :=
  LinearMap.pi fun z =>
    ((min 1 (max 0 (rad z.2 - 2)) : ℝ) : ℂ) • LinearMap.proj z

def polishAt (δ : ℝ) (N : ℕ) : MSym n I J →ₗ[ℂ] MSym n I J :=
  moll (1-δ) δ N ∘ₗ skinPhase

variable [Fintype I]

-- Keep opaque to avoid expensive accidental unfolding even in the kernel.

irreducible_def requantAt (δ : ℝ) (N : ℕ) : MSym n I J →ₗ[ℂ] FOp n I J :=
  weyl ∘ₗ polishAt δ N

/-- Standard regularized quantization. -/
def requant : MSym n I J →ₗ[ℂ] FOp n I J :=
  requantAt (4/1000) 10000

variable [Fintype J]

/-- Smooth proxy. -/
def ProxySym (b : Budget) (m : ℝ) (a : Hy (MSym n I J)) : Prop :=
  ∃ δ : ℝ, 0 ≤ δ ∧ δ < 1/200 ∧ Symb b (1-δ) δ m a

/-- Operator A has raw symbol a, order m gain g.
`full` variant means we can approximate A by smooth PDOs
arbitrarily well, still matching a. -/
structure Quant (b : Budget) (m g : ℝ) (a : Hy (MSym n I J)) (A : Hy (FOp n I J))
    (full : Bool := false) : Prop where
  nonneg : 0 ≤ g
  approx (e : ℝ) (he : full = true ∨ m - g ≤ e) :
    ∃ c : Hy (MSym n I J), ProxySym b m c ∧ HighBd b (m-g) (c - a) ∧ OrdOp b e (A - weyl c)

/-- A PDO (of arbitrary standard precision), without keeping its symbol. -/
def Ps (b : Budget) (m : ℝ) (A : Hy (FOp n I J)) : Prop :=
  Quant b m 0 0 A true

variable [Fintype K]

def weylProd (a : MSym n J K) (c : MSym n I J) : MSym n I K :=
  fun z => a z * c z + (2*Complex.I)⁻¹ • pbracket a c z

end

/-- Bounded, weakly null in Sobolev level s. -/
structure WeakSeq {n : ℕ} {I : Type} (b : Budget) (s : ℝ) (x : Hy (FSeq n I)) : Prop where
  bound : OBall b (vsob s) x 1
  tiny {r : ℝ} (hr : r < s) : RBall b.Little (vsob r) x 1

/-! ## Elementary rules -/

class QuantBaseAPI : Prop where

  ord {n : ℕ} {I J : Type} [Fintype I] [Fintype J]
      {b : Budget} {m g : ℝ} {a : Hy (MSym n I J)} {A : Hy (FOp n I J)} {full : Bool}
      (ha : Quant b m g a A full) :
    OrdOp b m A

  high {n : ℕ} {I J : Type} [Fintype I] [Fintype J]
      {b : Budget} {m g : ℝ} {a : Hy (MSym n I J)} {A : Hy (FOp n I J)} {full : Bool}
      (ha : Quant b m g a A full) :
    HighBd b m a

  mono {n : ℕ} {I J : Type} [Fintype I] [Fintype J]
      {b : Budget} {m g : ℝ} {a : Hy (MSym n I J)} {A : Hy (FOp n I J)} {full : Bool}
      (ha : Quant b m g a A full) {b' : Budget} (h : b ≤ b') :
    Quant b' m g a A full

  weaken {n : ℕ} {I J : Type} [Fintype I] [Fintype J]
      {b : Budget} {m g : ℝ} {a : Hy (MSym n I J)} {A : Hy (FOp n I J)} {full : Bool}
      (ha : Quant b m g a A full) {m' g' : ℝ}
      (hm : m ≤ m' := by rarith) (he : m - g ≤ m' - g' := by rarith)
      (hg : 0 ≤ g' := by rarith) :
    Quant b m' g' a A full

  improve {n : ℕ} {I J : Type} [Fintype I] [Fintype J]
      {b : Budget} {m g : ℝ} {a : Hy (MSym n I J)} {A : Hy (FOp n I J)} {full : Bool}
      (ha : Quant b m g a A full) {m' g' : ℝ} (hm : HighBd b m' a)
      (he : m - g ≤ m' - g' := by rarith) (hg : 0 ≤ g' := by rarith) :
    Quant b m' g' a A full

  congrRaw {n : ℕ} {I J : Type} [Fintype I] [Fintype J]
      {b : Budget} {m g : ℝ} {a : Hy (MSym n I J)} {A : Hy (FOp n I J)} {full : Bool}
      (ha : Quant b m g a A full) {a' : Hy (MSym n I J)}
      (h : HighBd b (m-g) (a - a')) :
    Quant b m g a' A full

  congrHigh {n : ℕ} {I J : Type} [Fintype I] [Fintype J]
      {b : Budget} {m g : ℝ} {a : Hy (MSym n I J)} {A : Hy (FOp n I J)} {full : Bool}
      (ha : Quant b m g a A full) {a' : Hy (MSym n I J)}
      (h : ∀ z : Hy (PS n), 1 ≺[b] brk z.2 → Ev (a z = a' z)) :
    Quant b m g a' A full

  congrOp {n : ℕ} {I J : Type} [Fintype I] [Fintype J]
      {b : Budget} {m g : ℝ} {a : Hy (MSym n I J)} {A : Hy (FOp n I J)} {full : Bool}
      (ha : Quant b m g a A full) {A' : Hy (FOp n I J)}
      (h : Ev (A = A')) :
    Quant b m g a A' full

  perturbAll {n : ℕ} {I J : Type} [Fintype I] [Fintype J]
      {b : Budget} {m g : ℝ} {a : Hy (MSym n I J)} {A : Hy (FOp n I J)} {full : Bool}
      (ha : Quant b m g a A full) {A' : Hy (FOp n I J)}
      (h : ∀ r, OrdOp b r (A' - A)) :
    Quant b m g a A' full

  congrMat {n : ℕ} {I J : Type} [Fintype I] [Fintype J]
      {b : Budget} {m g : ℝ} {a : Hy (MSym n I J)} {A : Hy (FOp n I J)} {full : Bool}
      (ha : Quant b m g a A full) {l : ℝ} {A' : Hy (FOp n I J)}
      (h : Ev (mat A = mat A')) (ho : OrdOp b l A') :
    Quant b m g a A' full

  perturb {n : ℕ} {I J : Type} [Fintype I] [Fintype J]
      {b : Budget} {m g : ℝ} {a : Hy (MSym n I J)} {A : Hy (FOp n I J)} {full : Bool}
      (ha : Quant b m g a A full) {l : ℝ} {A' : Hy (FOp n I J)}
      (h : OrdOp b l (A' - A)) (hl : l ≤ m - g := by rarith) :
    Quant b m g a A'

  zero {n : ℕ} {I J : Type} [Fintype I] [Fintype J]
      {b : Budget} {m g : ℝ} {full : Bool} (hg : 0 ≤ g := by rarith) :
    Quant b m g 0 (n := n) (I := I) (J := J) 0 full

  smul {n : ℕ} {I J : Type} [Fintype I] [Fintype J]
      {b : Budget} {m g : ℝ} {a : Hy (MSym n I J)} {A : Hy (FOp n I J)} {full : Bool}
      (ha : Quant b m g a A full) {z : Hy ℂ} (hz : ‖z‖ ≲[b] 1) :
    Quant b m g (z • a) (z • A) full

  add {n : ℕ} {I J : Type} [Fintype I] [Fintype J]
      {b : Budget} {m g : ℝ} {a : Hy (MSym n I J)} {A : Hy (FOp n I J)} {full : Bool}
      {c : Hy (MSym n I J)} {C : Hy (FOp n I J)}
      (ha : Quant b m g a A full) (hc : Quant b m g c C full) :
    Quant b m g (a + c) (A + C) full

  /-- Promote an estimate with small symbol to no-symbol PDO. -/
  psOfHigh {n : ℕ} {I J : Type} [Fintype I] [Fintype J]
      {b : Budget} {m g : ℝ} {a : Hy (MSym n I J)} {A : Hy (FOp n I J)}
      (ha : Quant b m g a A true) {m' : ℝ} (hm : HighBd b m' a)
      (he : m - g ≤ m' := by rarith) :
    Ps b m' A

  psZero {n : ℕ} {I J : Type} [Fintype I] [Fintype J]
      {b : Budget} {m g : ℝ} {A : Hy (FOp n I J)}
      (ha : Quant b m g 0 A true) :
    Ps b (m-g) A

  ofWeyl {n : ℕ} {I J : Type} [Fintype I] [Fintype J]
      {b : Budget} {m g : ℝ} {a : Hy (MSym n I J)}
      (ha : ProxySym b m a) (hg : 0 ≤ g := by rarith) :
    Quant b m g a (weyl a) true

namespace Quant
export QuantBaseAPI (ord high mono weaken improve congrRaw congrHigh congrOp
  perturbAll congrMat perturb zero smul add psOfHigh psZero ofWeyl)
end Quant

/-! ## Composition -/

class QuantCompAPI : Prop where

  comp {n : ℕ} {I J K : Type} [Fintype I] [Fintype J] [Fintype K]
      {b : Budget} {m l g : ℝ} {full : Bool}
      {a : Hy (MSym n J K)} {c : Hy (MSym n I J)}
      {A : Hy (FOp n J K)} {C : Hy (FOp n I J)}
      (ha : Quant b m g a A full) (hc : Quant b l g c C full)
      (hg : g ≤ 99/100 := by rarith) :
    Quant b (m+l) g (fun z => a z * c z) (A ∘ₗ C) full

  comp₂ {n : ℕ} {I J K : Type} [Fintype I] [Fintype J] [Fintype K]
      {b : Budget} {m l g : ℝ} {full : Bool}
      {a : Hy (MSym n J K)} {c : Hy (MSym n I J)}
      {A : Hy (FOp n J K)} {C : Hy (FOp n I J)}
      (ha : Quant b m g a A full) (hc : Quant b l g c C full)
      (ja : HighJet b (199/200) (1/200) m 2 a)
      (jc : HighJet b (199/200) (1/200) l 2 c)
      (hg : g ≤ 198/100 := by rarith) :
    Quant b (m+l) g (weylProd a c) (A ∘ₗ C) full

  comp₁ {n : ℕ} {I J K : Type} [Fintype I] [Fintype J] [Fintype K]
      {b : Budget} {m l g : ℝ} {full : Bool}
      {a : Hy (MSym n J K)} {c : Hy (MSym n I J)}
      {A : Hy (FOp n J K)} {C : Hy (FOp n I J)}
      (ha : Quant b m g a A full) (hc : Quant b l g c C full)
      (ja : HighJet b 1 0 m 2 a)
      (jc : HighJet b 1 0 l 2 c)
      (hg : g ≤ 1 := by rarith) :
    Quant b (m+l) g (fun z => a z * c z) (A ∘ₗ C) full

  adj {n : ℕ} {I J : Type} [Fintype I] [Fintype J]
      {b : Budget} {m g : ℝ} {a : Hy (MSym n I J)} {A : Hy (FOp n I J)} {full : Bool}
      (ha : Quant b m g a A full) :
    Quant b m g (fun z => (a z)ᴴ) (adj A) full

namespace Quant
export QuantCompAPI (comp comp₂ comp₁ adj)
end Quant

/-! ## Basic inputs -/

class QuantInputAPI : Prop where

  ofQt {n : ℕ} {I J : Type} [Fintype I] [Fintype J]
      {b : Budget} {δ m : ℝ} {a : Hy (MSym n I J)}
      (ha : Symb b (1-δ) δ m a)
      (hδ : 0 ≤ δ) (hδ' : δ < 1/200) (t : ℝ) :
    Quant b m (1-2*δ) a (qt t a) true

  freqMul {n : ℕ} {I J : Type} [Fintype I] [Fintype J]
      {b : Budget} {m g : ℝ} {f : Hy (V n → Matrix J I ℂ)}
      (hf : ProxySym b m (fun z => f z.2)) (hg : 0 ≤ g := by rarith) :
    Quant b m g (fun z => f z.2) (mmulOp (fun k => f (freq k))) true

  spaceMul {n : ℕ} {I J : Type} [Fintype I] [Fintype J]
      {b : Budget} {m g : ℝ} {f : Hy (V n → Matrix J I ℂ)}
      (hf : ProxySym b m (fun z => f z.1)) (hg : 0 ≤ g := by rarith) :
    Quant b m g (fun z => f z.1) (vmulOp f) true

  id {n : ℕ} {I : Type} [Fintype I] [DecidableEq I]
      {b : Budget} {g : ℝ} (hg : 0 ≤ g := by rarith) :
    Quant b 0 g (fun _ => 1) (LinearMap.id (M := FSeq n I)) true

  vdiff {n : ℕ} {I : Type} [Fintype I] [DecidableEq I]
      {b : Budget} {g : ℝ} (i : Fin n) (hg : 0 ≤ g := by rarith) :
    Quant b 1 g (fun z => (Complex.I * z.2 i) • 1)
      (vdiffOp (I := I) i) true

  weight {n : ℕ} {I : Type} [Fintype I] [DecidableEq I]
      {b : Budget} {g : ℝ} (m : ℝ) (hg : 0 ≤ g := by rarith) :
    Quant b m g (fun z => (brk z.2 ^ m) • 1)
      (weightOp (vsob (n := n) (I := I) m)) true

  weightRad {n : ℕ} {I : Type} [Fintype I] [DecidableEq I]
      {b : Budget} (m : ℝ) :
    Quant b m 2 (fun z => freqRad m z • 1)
      (weightOp (vsob (n := n) (I := I) m)) true

namespace Quant
export QuantInputAPI (ofQt freqMul spaceMul id vdiff weight weightRad)
end Quant

class RequantAPI : Prop where

  ps_requantAt {n : ℕ} {I J : Type} [Fintype I] [Fintype J]
      {b : Budget} {δ m : ℝ} {a : Hy (MSym n I J)}
      (ha : ExteriorSym b m a)
      (hδ : 0 ≤ δ) (hδ' : δ < 1/200) (N : ℕ) :
    Ps b m (requantAt δ N a)

  quant_requantAt {n : ℕ} {I J : Type} [Fintype I] [Fintype J]
      {b : Budget} {δ δ' m : ℝ} {N k : ℕ} {a : Hy (MSym n I J)}
      (ha : ExteriorSym b m a)
      (ja : HighJet b (1-δ') δ' m k a)
      (hδ' : 0 ≤ δ') (hle : δ' ≤ δ) (hδ : δ < 1/200) (hk : k ≤ N) :
    Quant b m (k * (δ-δ')) a (requantAt δ N a) true

  entryContinuousOn_requantAt {n : ℕ} {I J : Type} [Fintype I] [Fintype J]
      {T : Set ℝ} {a : ℝ → MSym n I J}
      (hc : ContinuousOn (Function.uncurry a) (T ×ˢ freqExterior n))
      (δ : ℝ) (N : ℕ) :
    EntryContinuousOn T (fun t => requantAt δ N (a t))

  entryDerivOn_requantAt {n : ℕ} {I J : Type} [Fintype I] [Fintype J]
      {T : Set ℝ} {a a' : ℝ → MSym n I J} (hT : IsPreconnected T)
      (hc : ContinuousOn (Function.uncurry a) (T ×ˢ freqExterior n))
      (hc' : ContinuousOn (Function.uncurry a') (T ×ˢ freqExterior n))
      (hd : ∀ t ∈ T, ∀ z ∈ freqExterior n, HasDerivWithinAt (fun s => a s z) (a' t z) T t)
      (δ : ℝ) (N : ℕ) :
    EntryDerivOn T (fun t => requantAt δ N (a t)) (fun t => requantAt δ N (a' t))

  mat_requantAt_star {n : ℕ} {I J : Type} [Fintype I] [Fintype J]
      (a : MSym n I J) (δ : ℝ) (N : ℕ) (j i) :
    mat (requantAt δ N (fun z => (a z)ᴴ)) i j = conj (mat (requantAt δ N a) j i)

export RequantAPI (ps_requantAt quant_requantAt entryContinuousOn_requantAt
  entryDerivOn_requantAt mat_requantAt_star)

/-! ## Further rules -/

class QuantMoreAPI : Prop where

  bentry {n : ℕ} {I J P Q : Type} [Fintype I] [Fintype J] [Fintype P] [Fintype Q]
      {b : Budget} {m g : ℝ} {full : Bool}
      {a : Hy (MSym n (P × I) (Q × J))} {A : Hy (FOp n (P × I) (Q × J))}
      (ha : Quant b m g a A full) (q : Q) (p : P) :
    Quant b m g (sentry a q p) (bentry A q p) full

  ofBlocks {n : ℕ} {I J P Q : Type} [Fintype I] [Fintype J] [Fintype P] [Fintype Q]
      {b : Budget} {m g : ℝ} {full : Bool}
      {a : Hy (MSym n (P × I) (Q × J))} {A : Hy (FOp n (P × I) (Q × J))}
      (h : ∀ q p, Quant b m g (sentry a q p) (Micro.bentry A q p) full)
      (hg : 0 ≤ g := by rarith) :
    Quant b m g a A full

  /-- Gain in a commutator with one scalar-principal factor, no principal
  symbol hypothesis on the other factor. -/
  comm {n : ℕ} {I J : Type} [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]
      {b : Budget} {m l g : ℝ}
      {B : Hy (FOp n I J)} {A : Hy (FOp n J J)} {A' : Hy (FOp n I I)}
      {a : Hy (PS n → ℂ)}
      (hb : Ps b l B)
      (ha : Quant b m g (fun z => a z • 1) A true)
      (ha' : Quant b m g (fun z => a z • 1) A' true)
      (hg : g ≤ 99/100 := by rarith) :
    Ps b (m+l-g) (A ∘ₗ B - B ∘ₗ A')

namespace Quant
export QuantMoreAPI (bentry ofBlocks)
end Quant

namespace Ps
export QuantMoreAPI (comm)
end Ps

/-! ## A priori estimates -/

class QuantTestAPI : Prop where

  weakSeq_of_lower {n : ℕ} {I : Type} {b : Budget} {s r : ℝ} {x : Hy (FSeq n I)}
      (hb : OBall b (vsob s) x 1) (ht : RBall b.Little (vsob r) x 1) :
    WeakSeq b s x

  weakSeq {n : ℕ} {I J : Type} {b : Budget} {m s t : ℝ}
      {A : Hy (FOp n I J)} (ha : OrdOp b m A)
      {x : Hy (FSeq n I)} (hx : WeakSeq b s x) (hst : t + m ≤ s := by rarith) :
    WeakSeq b t (A x)

  garding {n : ℕ} {I : Type} [Fintype I] {b : Budget} {m g r : ℝ} {full : Bool}
      {a : Hy (MSym n I I)} {A : Hy (FOp n I I)}
      (ha : Quant b m g a A full)
      (upper : ∀ z : Hy (PS n), 1 ≺[b] brk z.2 → ∀ v : Hy (I → ℂ),
        max 0 (star v ⬝ᵥ (a z *ᵥ v)).re ≲[b] brk z.2 ^ r * ‖v‖ ^ 2)
      (hg : m - g ≤ r := by rarith) (hr : m - 99/100 ≤ r := by rarith) :
    ∃ C : Hy ℝ, C ≲[b] 1 ∧ Ev (∀ u, Fits (vsob (m/2)) u →
      ∀ R, Ball (vsob (r/2)) u R → (pair u (A u)).re ≤ C * R ^ 2)

  weak_upper {n : ℕ} {I : Type} [Fintype I]
      {b b₀ : Budget} {m g s : ℝ} {full : Bool}
      {a : Hy (MSym n I I)} {A : Hy (FOp n I I)}
      (ha : Quant b m g a A full) (hb : b₀ ≤ b)
      {x : Hy (FSeq n I)} (hw : WeakSeq b s x) (hx : OBall b₀ (vsob s) x 1)
      (hf : Ev (Fits (vsob (m/2)) x))
      (upper : ∀ z : Hy (PS n), 1 ≺[b] brk z.2 → ∀ v : Hy (I → ℂ),
        max 0 (star v ⬝ᵥ (a z *ᵥ v)).re ≺₀[b₀] brk z.2 ^ (2*s) * ‖v‖ ^ 2)
      (hg : m - g < 2*s := by rarith) (hm : m - 99/100 < 2*s := by rarith) :
    max 0 (pair x (A x)).re ≺[b₀] 1

  weak_tiny {n : ℕ} {I J : Type} [Fintype I] [Fintype J]
      {b b₀ : Budget} {m g s t : ℝ} {full : Bool}
      {a : Hy (MSym n I J)} {A : Hy (FOp n I J)}
      (ha : Quant b m g a A full) (hb : b₀ ≤ b)
      {x : Hy (FSeq n I)} (hw : WeakSeq b s x) (hx : OBall b₀ (vsob s) x 1)
      (size : ∀ z : Hy (PS n), 1 ≺[b] brk z.2 →
        ‖a z‖ ≺[b₀] brk z.2 ^ (s-t))
      (hg : m - g < s - t := by rarith) :
    RBall b₀.Little (vsob t) (A x) 1

  weak_bound {n : ℕ} {I J : Type} [Fintype I] [Fintype J]
      {b b₀ : Budget} {m g s t : ℝ} {full : Bool}
      {a : Hy (MSym n I J)} {A : Hy (FOp n I J)}
      (ha : Quant b m g a A full) (hb : b₀ ≤ b)
      {x : Hy (FSeq n I)} (hw : WeakSeq b s x) (hx : OBall b₀ (vsob s) x 1)
      (size : ∀ z : Hy (PS n), 1 ≺[b] brk z.2 →
        ‖a z‖ ≲[b₀] brk z.2 ^ (s-t))
      (hg : m - g < s - t := by rarith) :
    OBall b₀ (vsob t) (A x) 1

namespace Quant
export QuantTestAPI (garding weak_upper weak_tiny weak_bound)
end Quant

namespace OrdOp
export QuantTestAPI (weakSeq)
end OrdOp

export QuantTestAPI (weakSeq_of_lower)

class QuantAPI : Prop extends QuantBaseAPI, QuantCompAPI, QuantInputAPI,
  RequantAPI, QuantMoreAPI, QuantTestAPI

/-! ## Convenience -/

variable {n : ℕ} {I J K : Type} [Fintype I] [Fintype J] [Fintype K]
variable {b : Budget} {m l g : ℝ} {full : Bool}

section

variable {a : Hy (MSym n I J)} {A : Hy (FOp n I J)}
variable {c : Hy (MSym n I J)} {C : Hy (FOp n I J)}

lemma Quant.asFull (ha : Quant b m g a A true) (full : Bool) :
    Quant b m g a A full :=
  ⟨ha.nonneg, fun e _ => ha.approx e (.inl rfl)⟩

lemma Quant.lite (ha : Quant b m g a A full) : Quant b m g a A :=
  ⟨ha.nonneg, fun e h => ha.approx e (.inr (h.resolve_left (by decide)))⟩

variable [QuantBaseAPI]

lemma Quant.smul_const (ha : Quant b m g a A full) (z : ℂ) :
    Quant b m g (z • a) (z • A) full :=
  ha.smul (b.bound_one.mpr (b.const _))

lemma Quant.congr (ha : Quant b m g a A full) (h : Ev (a = c)) (h' : Ev (A = C)) :
    Quant b m g c C full :=
  (ha.congrOp h').congrHigh (fun _ _ => h.mono fun hi => congrFun hi _)

lemma Quant.neg (ha : Quant b m g a A full) :
    Quant b m g (-a) (-A) full :=
  (ha.smul_const (-1)).congr (.of_forall (neg_one_smul ℂ a)) (.of_forall (neg_one_smul ℂ A))

lemma Quant.sub (ha : Quant b m g a A full) (hc : Quant b m g c C full) :
    Quant b m g (a - c) (A - C) full := by
  simpa only [sub_eq_add_neg] using ha.add hc.neg

lemma Quant.sum {D : Type*} {s : Finset D}
    {a : Hy (D → MSym n I J)} {A : Hy (D → FOp n I J)}
    (ha : ∀ i ∈ s, Quant b m g (a i) (A i) full) (hg : 0 ≤ g := by rarith) :
    Quant b m g (∑ i ∈ s, a i) (∑ i ∈ s, A i) full := by
  classical
  induction s using Finset.induction with
  | empty =>
    simp only [Finset.sum_empty]
    exact Quant.zero hg
  | @insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact (ha i (Finset.mem_insert_self ..)).add
      (ih fun j hj => ha j (Finset.mem_insert_of_mem hj))

lemma Quant.weakenTo (ha : Quant b m g a A full) (m' g' : ℝ)
    (hm : m ≤ m' := by rarith) (he : m - g ≤ m' - g' := by rarith)
    (hg : 0 ≤ g' := by rarith) :
    Quant b m' g' a A full :=
  ha.weaken hm he hg

lemma Quant.order (ha : Quant b m g a A full) {m' : ℝ} (hm : m ≤ m' := by rarith) :
    Quant b m' g a A full :=
  ha.weaken hm (by rarith [hm]) ha.nonneg

lemma Quant.gain (ha : Quant b m g a A full) (g' : ℝ)
    (hg : g' ≤ g := by rarith) (hg' : 0 ≤ g' := by rarith) :
    Quant b m g' a A full :=
  ha.weaken le_rfl (by rarith [hg]) hg'

lemma Quant.addLow (ha : Quant b m g a A full) {g' : ℝ} (hc : Quant b l g' c C full)
    (hm : l ≤ m := by rarith) (he : l - g' ≤ m - g := by rarith) :
    Quant b m g (a + c) (A + C) full :=
  ha.add (hc.weaken hm he ha.nonneg)

lemma Quant.ps (ha : Quant b m g a A true) : Ps b m A :=
  ha.psOfHigh ha.high (by rarith [ha.nonneg])

end

section

variable {A C : Hy (FOp n I J)}

lemma Ps.q (ha : Ps b m A) : Quant b m 0 0 A true := ha

variable [QuantBaseAPI]

lemma Ps.quant (ha : Ps b l A)
    (hl : l ≤ m - g := by rarith) (hg : 0 ≤ g := by rarith) :
    Quant b m g 0 A full :=
  (ha.q.weaken (by rarith [hl, hg]) (by rarith [hl]) hg).asFull _

lemma Ps.ord (ha : Ps b m A) : OrdOp b m A :=
  ha.q.ord

lemma Ps.mono (ha : Ps b m A) {b' : Budget} (h : b ≤ b') : Ps b' m A :=
  ha.q.mono h

lemma Ps.order (ha : Ps b m A) {m' : ℝ} (hm : m ≤ m' := by rarith) : Ps b m' A :=
  ha.q.order hm

lemma Ps.congr (ha : Ps b m A) (h : Ev (A = C)) : Ps b m C :=
  ha.q.congrOp h

lemma Ps.perturbAll (ha : Ps b m A) (h : ∀ r, OrdOp b r (C - A)) : Ps b m C :=
  ha.q.perturbAll h

lemma Ps.congrMat (ha : Ps b m A) (h : Ev (mat A = mat C)) (ho : OrdOp b l C) : Ps b m C :=
  ha.q.congrMat h ho

lemma Ps.zero : Ps b m 0 (n := n) (I := I) (J := J) :=
  Quant.zero

lemma Ps.smul (ha : Ps b m A) {z : Hy ℂ} (hz : ‖z‖ ≲[b] 1) : Ps b m (z • A) :=
  (ha.q.smul hz).ps

lemma Ps.smul_const (ha : Ps b m A) (z : ℂ) : Ps b m (z • A) :=
  (ha.q.smul_const z).ps

lemma Ps.add (ha : Ps b m A) (hc : Ps b m C) : Ps b m (A + C) :=
  (ha.q.add hc.q).ps

lemma Ps.neg (ha : Ps b m A) : Ps b m (-A) :=
  ha.q.neg.ps

lemma Ps.sub (ha : Ps b m A) (hc : Ps b m C) : Ps b m (A - C) :=
  (ha.q.sub hc.q).ps

lemma Ps.sum {D : Type*} {s : Finset D} {A : Hy (D → FOp n I J)}
    (ha : ∀ i ∈ s, Ps b m (A i)) : Ps b m (∑ i ∈ s, A i) :=
  (Quant.sum (a := fun _ => 0) fun i hi => (ha i hi).q).ps

lemma Ps.id [QuantInputAPI] : Ps b 0 (LinearMap.id (M := FSeq n I)) := by
  classical
  exact (Quant.id (g := 1)).ps

lemma Quant.addPs {a : Hy (MSym n I J)}
    (ha : Quant b m g a A full) (hc : Ps b l C) (hl : l ≤ m - g := by rarith) :
    Quant b m g a (A + C) full := by
  simpa only [add_zero] using ha.add (hc.quant hl ha.nonneg)

lemma Quant.addErr {a : Hy (MSym n I J)}
    (ha : Quant b m g a A full) (hc : OrdOp b l C) (hl : l ≤ m - g := by rarith) :
    Quant b m g a (A + C) :=
  ha.perturb (by simpa only [add_sub_cancel_left] using hc) hl

lemma OrdOp.quant (ha : OrdOp b l A)
    (hl : l ≤ m - g := by rarith) (hg : 0 ≤ g := by rarith) :
    Quant b m g 0 A := by
  simpa only [zero_add] using (Quant.zero (full := false) hg).addErr ha hl

lemma Quant.ordZero (ha : Quant b m g 0 A full) : OrdOp b (m - g) A :=
  (ha.improve ((Ps.zero (b := b) (m := m-g)).q.high) (g' := 0)).ord

variable [QuantCompAPI]

lemma Ps.adj (ha : Ps b m A) : Ps b m (adj A) :=
  ha.q.adj.ps

lemma Ps.comp {B : Hy (FOp n J K)} (hb : Ps b m B) (ha : Ps b l A) :
    Ps b (m+l) (B ∘ₗ A) :=
  (hb.q.comp ha.q).ps

end

section

variable {P Q : Type} [Fintype P] [Fintype Q]
variable [QuantMoreAPI]

lemma Ps.bentry {A : Hy (FOp n (P × I) (Q × J))}
    (ha : Ps b m A) (q : Q) (p : P) : Ps b m (Micro.bentry A q p) :=
  ha.q.bentry q p

lemma Ps.ofBlocks {A : Hy (FOp n (P × I) (Q × J))}
    (ha : ∀ q p, Ps b m (Micro.bentry A q p)) : Ps b m A :=
  Quant.ofBlocks ha

lemma Quant.bblock {a : Hy (Q → P → MSym n I J)} {A : Hy (Q → P → FOp n I J)}
    (ha : ∀ q p, Quant b m g (a q p) (A q p) full) (hg : 0 ≤ g := by rarith) :
    Quant b m g (sblock a) (bblock A) full :=
  Quant.ofBlocks (fun q p => by simpa only [bentry_bblock, sentry_sblock] using ha q p) hg

lemma Ps.bblock {A : Hy (Q → P → FOp n I J)}
    (ha : ∀ q p, Ps b m (A q p)) : Ps b m (bblock A) :=
  Ps.ofBlocks fun q p => by simpa only [bentry_bblock] using ha q p

variable [QuantBaseAPI]

lemma Quant.bdiag {a : Hy (P → MSym n I J)} {A : Hy (P → FOp n I J)}
    (ha : ∀ p, Quant b m g (a p) (A p) full) (hg : 0 ≤ g := by rarith) :
    Quant b m g (sdiag a) (bdiag A) full := by
  refine Quant.ofBlocks (fun q p => ?_) hg
  by_cases h : q = p
  · subst q
    simpa only [sentry_sdiag, bentry_bdiag] using ha p
  · simp only [sentry_sdiag_ne _ h, bentry_bdiag_ne _ h]
    exact Quant.zero hg

lemma Ps.bdiag {A : Hy (P → FOp n I J)}
    (ha : ∀ p, Ps b m (A p)) : Ps b m (bdiag A) :=
  (Quant.bdiag (a := fun _ => 0) fun p => (ha p).q).ps

end

section

variable {a c : Hy (MSym n I J)}

/-- Smooth proxy criterion with no loss. -/
lemma proxySym_classic (ha : Symb b 1 0 m a) : ProxySym b m a :=
  ⟨0, le_rfl, by rarith, by simpa only [sub_zero] using ha⟩

lemma quant_qt [QuantInputAPI] (ha : Symb b 1 0 m a) (t : ℝ) :
    Quant b m 1 a (qt t a) true := by
  simpa only [mul_zero, sub_zero] using
    Quant.ofQt (δ := 0) (by simpa only [sub_zero] using ha) le_rfl (by rarith) t

variable [RequantAPI]

lemma ps_requant (ha : ExteriorSym b m a) : Ps b m (requant a) :=
  ps_requantAt ha (by rarith) (by rarith) _

lemma quant_requant_of_le [QuantBaseAPI]
    (ha : ExteriorSym b m a) {δ : ℝ} {k : ℕ}
    (ja : HighJet b (1-δ) δ m k a)
    (hk : k ≤ 10000) (hδ : 0 ≤ δ) (hδ' : δ ≤ 4/1000)
    (h : g ≤ k * (4/1000 - δ)) (hg : 0 ≤ g := by rarith) :
    Quant b m g a (requant a) true :=
  (quant_requantAt ha ja hδ hδ' (by rarith) hk).gain _ h hg

lemma quant_requant [QuantBaseAPI] (ha : ExteriorSym b m a)
    (ja : HighJet b 1 0 m 1000 a) :
    Quant b m 2 a (requant a) true := by
  apply quant_requant_of_le (k := 1000) ha _ (by decide) le_rfl (by rarith)
  · norm_num
  · simpa only [sub_zero, Nat.cast_ofNat] using ja

lemma quant_requant_loss [QuantBaseAPI] (ha : ExteriorSym b m a)
    (ja : HighJet b (999/1000) (1/1000) m 1000 a) :
    Quant b m 2 a (requant a) true := by
  apply quant_requant_of_le (k := 1000) (δ := 1/1000) ha _ (by decide) (by rarith) (by rarith)
  · norm_num
  · simpa only [show (1:ℝ)-1/1000 = 999/1000 by rarith, Nat.cast_ofNat] using ja

variable {T : Set ℝ} {a a' : ℝ → MSym n I J}

lemma entryContinuousOn_requant
    (hc : ContinuousOn (Function.uncurry a) (T ×ˢ freqExterior n)) :
    EntryContinuousOn T (fun t => requant (a t)) :=
  entryContinuousOn_requantAt hc _ _

lemma entryDerivOn_requant (hT : IsPreconnected T)
    (hc : ContinuousOn (Function.uncurry a) (T ×ˢ freqExterior n))
    (hc' : ContinuousOn (Function.uncurry a') (T ×ˢ freqExterior n))
    (hd : ∀ t ∈ T, ∀ z ∈ freqExterior n, HasDerivWithinAt (fun s => a s z) (a' t z) T t) :
    EntryDerivOn T (fun t => requant (a t)) (fun t => requant (a' t)) :=
  entryDerivOn_requantAt hT hc hc' hd _ _

lemma mat_requant_star (a : MSym n I J) (j i) :
    mat (requant (fun z => (a z)ᴴ)) i j = conj (mat (requant a) j i) :=
  mat_requantAt_star a _ _ j i

end

section

variable {a c : MSym n I J}

omit [Fintype I] [Fintype J] in
lemma skinPhase_congr (h : EqOn a c (freqExterior n)) : skinPhase a = skinPhase c := by
  funext z
  change ((min 1 (max 0 (rad z.2 - 2)) : ℝ) : ℂ) • a z =
    ((min 1 (max 0 (rad z.2 - 2)) : ℝ) : ℂ) • c z
  by_cases hz : 1 < rad z.2
  · rw [h hz]
  · rw [max_eq_left (by rarith [not_lt.mp hz]), min_eq_right zero_le_one]
    simp

omit [Fintype J] in
lemma requantAt_congr (h : EqOn a c (freqExterior n)) (δ : ℝ) (N : ℕ) :
    requantAt δ N a = requantAt δ N c := by
  simp only [requantAt_def, polishAt, LinearMap.comp_apply, skinPhase_congr h]

omit [Fintype J] in
lemma requant_congr (h : EqOn a c (freqExterior n)) :
    requant a = requant c :=
  requantAt_congr h _ _

end

/-! ## Separation -/

section

variable [QuantAPI] [DecidableEq I] [DecidableEq J] {L : Type} [Fintype L]

omit [DecidableEq I] [DecidableEq J] in
lemma ps_all_of_ordOp_all {A : Hy (FOp n I J)}
    (h : ∀ r, OrdOp b r A) (m : ℝ) : Ps b m A :=
  Ps.zero.perturbAll (by simpa only [sub_zero] using h)

/-- Smoothing between separated regions. Two outer factors Y and Z are separated
by a scalar-principal symbol c, with two quantizations C, C' appropriate to their
fibers. Y is microsupported where C=1 and Z where C'=0. -/
lemma Ps.separate {l' : ℝ}
    {A : Hy (FOp n I J)} {Y : Hy (FOp n J K)} {Z : Hy (FOp n L I)}
    {C : Hy (FOp n J J)} {C' : Hy (FOp n I I)} {c : Hy (PS n → ℂ)}
    (ha : Ps b m A)
    (hy : Ps b l Y) (hz : Ps b l' Z)
    (hc : Quant b 0 (99/100) (fun z => c z • 1) C true)
    (hc' : Quant b 0 (99/100) (fun z => c z • 1) C' true)
    (hyc : ∀ r, OrdOp b r (Y ∘ₗ C - Y))
    (hcz : ∀ r, OrdOp b r (C' ∘ₗ Z)) (r : ℝ) :
    Ps b r (Y ∘ₗ A ∘ₗ Z) := by
  obtain ⟨j, hj⟩ := exists_nat_gt ((l + m + l' - r) * 100/99)
  have hr : l + m + l' ≤ r + j * (99/100) := by rarith [hj]
  clear hj
  induction j generalizing m A with
  | zero =>
    rw [Nat.cast_zero] at hr
    exact (hy.comp (ha.comp hz)).order (by rarith [hr])
  | succ j ih =>
    rw [Nat.cast_succ] at hr
    have cut := ih (ha.comm (a := c) hc hc') (by rarith [hr])
    have er : Ps b r ((Y ∘ₗ C - Y) ∘ₗ A ∘ₗ Z) :=
      ((ps_all_of_ordOp_all hyc (r - m - l')).comp (ha.comp hz)).order
    have er' : Ps b r (Y ∘ₗ A ∘ₗ C' ∘ₗ Z) :=
      (hy.comp (ha.comp (ps_all_of_ordOp_all hcz (r - m - l)))).order
    refine ((cut.add er').sub er).congr (.of_forall ?_)
    intro i
    simp only [LinearMap.comp_sub, LinearMap.sub_comp, LinearMap.comp_assoc,
      sub_add_cancel, sub_sub_cancel]

end

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Micro
