module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Shapes
public import Mathlib.Algebra.MonoidAlgebra.Support
public import Mathlib.Data.Finsupp.Weight
public import Mathlib.SetTheory.Cardinal.Finite

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Spectrum


open Ops

/-- Mesh denominator. -/
def N (n : ℕ) : ℕ := n ^ 200

/-- Commuting Laurent variables over an arbitrary coefficient ring. -/
abbrev Laurent (d : Type*) (R : Type*) [Semiring R] := AddMonoidAlgebra R (d → ℤ)

/-- Laurent variables and additional formal polynomial variables G. -/
abbrev Poly (d : Type*) (G : Type*) := AddMonoidAlgebra ℚ ((d → ℤ) × (G →₀ ℕ))

section

variable {d G R : Type*}

def Laurent.z [Semiring R] (a : d → ℤ) : Laurent d R := .single a 1

/-- Absolute exponent bound on Laurent polynomial. -/
def Laurent.SupportLE [Semiring R] (p : Laurent d R) (m : ℕ) : Prop :=
  ∀ a ∈ p.coeff.support, ∀ i, (a i).natAbs ≤ m

namespace Poly

def z (a : d → ℤ) : Poly d G := .single (a, 0) 1

def X (g : G) : Poly d G := .single (0, Finsupp.single g 1) 1

def DegreeLE (p : Poly d G) (m : ℕ) : Prop :=
  ∀ a ∈ p.coeff.support, Finsupp.degree a.2 ≤ m

def SupportLE (p : Poly d G) (m : ℕ) : Prop :=
  ∀ a ∈ p.coeff.support, ∀ i, (a.1 i).natAbs ≤ m

/-- Shift bound on Laurent exponents, dilate of box enlarged by δ. -/
def ShiftLE (p : Poly d G) (k : ℕ) (H : Box d) (δ : ℝ) : Prop :=
  ∀ a ∈ p.coeff.support, ∀ i,
    k * (H.lo i - δ) ≤ (a.1 i : ℝ) ∧ (a.1 i : ℝ) ≤ k * (H.hi i + δ)

/-- Shift bound for an arbitrary region. -/
def Motion (p : Poly d G) (k : ℕ) (H : Foot (d → ℝ)) (δ : ℝ) : Prop :=
  ∀ a ∈ p.coeff.support, ∃ y ∈ H.pts, ∀ i, |(a.1 i : ℝ) - k * y i| ≤ k * δ

theorem ShiftLE.motion {p : Poly d G} {k} {H} {δ} (h : p.ShiftLE k H δ)
    (hd : 0 ≤ δ) : p.Motion k (.ofBox H) δ := by
  intro a ha
  have step {l u t x : ℝ} (hlu : l ≤ u) (ht : 0 ≤ t)
      (hx : t * (l - δ) ≤ x ∧ x ≤ t * (u + δ)) :
      ∃ y, l ≤ y ∧ y ≤ u ∧ |x-t*y| ≤ t*δ := by
    have := mul_nonneg ht hd
    rcases le_or_gt x (t*l) with h|h
    · exact ⟨l,le_rfl,hlu,abs_le.mpr ⟨by linarith,by linarith⟩⟩
    rcases le_or_gt (t*u) x with g|g
    · exact ⟨u,hlu,le_rfl,abs_le.mpr ⟨by linarith,by linarith⟩⟩
    have hp : 0 < t := ht.lt_of_ne (by rintro rfl; simp at *; linarith)
    exact ⟨x/t, (le_div_iff₀' hp).mpr h.le, (div_le_iff₀' hp).mpr g.le,
      by rwa [mul_comm, div_mul_cancel₀ _ hp.ne', sub_self, abs_zero]⟩
  choose y l u g using fun i => step (H.lo_le_hi i) (Nat.cast_nonneg _) (h a ha i)
  exact ⟨y,⟨l,u⟩,g⟩


open Classical in
/-- Total degree in linear auxiliaries, i.e. the generators outside the basic set. -/
def linDegree (basic : Set G) : (G →₀ ℕ) →+ ℕ :=
  Finsupp.weight (fun g => if g ∈ basic then 0 else 1)

def LinearLE (p : Poly d G) (basic : Set G) (m : ℕ) : Prop :=
  ∀ a ∈ p.coeff.support, linDegree basic a.2 ≤ m

variable [Ring R] [Algebra ℚ R]

/-- Local relation. -/
structure LocalRel
    (eval : Poly d G →ₐ[ℚ] R) (basic : Set G) (n : ℕ)
    (L : Poly d G) : Prop where
  vanishes : eval L = 0
  deg : L.DegreeLE n
  supp : L.SupportLE n
  linear : L.LinearLE basic 1

/-- Certifiable expressions: unrestricted finite linear combinations of multiples
of local relations, with bounds on individual multipliers. -/
def cert (eval : Poly d G →ₐ[ℚ] R) (basic : Set G)
    (n m : ℕ) : Submodule ℚ (Poly d G) :=
  Submodule.span ℚ {f | ∃ M L : Poly d G, f = M * L ∧
    M.DegreeLE n ∧ M.SupportLE m ∧ LocalRel eval basic n L}

lemma DegreeLE.mono {p : Poly d G} {m m'} (h : p.DegreeLE m) (le : m ≤ m') :
    p.DegreeLE m' := fun a ha => (h a ha).trans le

lemma cert_mono {eval : Poly d G →ₐ[ℚ] R} {basic} {n m n' m'} (hn : n ≤ n') (hm : m ≤ m') :
    cert eval basic n m ≤ cert eval basic n' m' := by
  apply Submodule.span_mono
  rintro f ⟨M,L,h,d,s,e,d',s',l⟩
  exact ⟨M,L,h,d.mono hn,fun a ha i => (s a ha i).trans hm,
    e,d'.mono hn,fun a ha i => (s' a ha i).trans hn,l⟩

end Poly

end

open MvPolynomial (X aeval)

structure Mesh {d : Type} (P : Shifts d)
    (S : Finset P.Letter) (E : Finset P.EqIdx) (B K : ℕ) (δ : ℝ)
    (n cap : ℕ) (powers : Set ℕ)
    (R : Type*) [Ring R] [Algebra ℚ R] where
  G : Type
  [finite : Finite G]
  basic : Set G
  card : Nat.card G ≤ cap * N n ^ 2
  card_basic : Nat.card basic ≤ cap * N n
  eval : Poly d G →ₐ[ℚ] Laurent d R
  eval_z (a) : eval (.z a) = .z a
  eval_supp (g) : (eval (.X g)).SupportLE cap
  val : P.Poly →ₐ[ℚ] Laurent d R
  val_supp (l) : l ∈ S → (val (X l)).SupportLE (B * N n)
  commute (g l) : l ∈ S → Commute (eval (.X g)) (val (X l))
  direct : Set P.Letter
  power : Set P.Letter
  cover (l) : l ∈ S → l ∈ direct ∨ l ∈ power
  formula : P.Letter → Poly d G
  direct_ok (l) : l ∈ S → l ∈ direct →
    eval (formula l) = val (X l) ∧ (formula l).DegreeLE cap ∧
    (formula l).Motion (N n) (P.shape l) δ ∧
    (l ∈ power → (formula l).LinearLE basic 0)
  power_ok (l) : l ∈ S → l ∈ power →
    ∃ (k : ℕ) (p : Poly d G), 1 ≤ k ∧ k ≤ n ^ K ∧ k ∈ powers ∧
      eval p = val (X l) ^ k ∧ p.DegreeLE (cap * k) ∧
      p.Motion (N n * k) (P.shape l) δ ∧ p.LinearLE basic 0
  rel (e) : e ∈ E →
    ((∀ l ∈ P.uses e, l ∈ power) ∧ val (P.rel e) = 0) ∨
    ((∀ l ∈ P.uses e, l ∈ direct) ∧
      aeval formula (P.rel e) ∈ Poly.cert eval basic cap (B * N n))

attribute [instance] Mesh.finite

def Mesh.relax {d : Type} {P : Shifts d} {S E B K δ n c c' ks ks'}
    {R : Type*} [Ring R] [Algebra ℚ R] (m : Mesh P S E B K δ n c ks R)
    (hc : c ≤ c') (hk : ks ⊆ ks') :
    Mesh P S E B K δ n c' ks' R :=
  { m with
    card := m.card.trans (Nat.mul_le_mul_right _ hc)
    card_basic := m.card_basic.trans (Nat.mul_le_mul_right _ hc)
    eval_supp := fun g a ha i => (m.eval_supp g a ha i).trans hc
    direct_ok := fun l hl hd => by
      obtain ⟨e,d,h⟩ := m.direct_ok l hl hd; exact ⟨e,d.mono hc,h⟩
    power_ok := fun l hl hp => by
      obtain ⟨k,p,lo,hi,hks,e,d,h⟩ := m.power_ok l hl hp
      exact ⟨k,p,lo,hi,hk hks,e,d.mono (Nat.mul_le_mul_right _ hc),h⟩
    rel := fun e he => by
      rcases m.rel e he with h|⟨h,cert⟩
      · exact .inl h
      exact .inr ⟨h, Poly.cert_mono hc le_rfl cert⟩
  }

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Spectrum
