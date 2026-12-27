module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Modular.Auto.Group

/-!
# Fixed vectors, operators and residual packets
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open Filter

namespace BSD.Modular.Auto

/-! ## Vectors -/

variable {V : Type*} {q : Nat.Primes} {K : Level} {x : V}

section
variable [SMul G V]

def Fixed (K : Level) (x : V) : Prop :=
  ∀ g ∈ K.sub, g • x = x

def FixedAt (q : Nat.Primes) (L : LocalLevel q) (x : V) : Prop :=
  ∀ g ∈ L.sub, hereK q g • x = x

def Smooth (x : V) : Prop :=
  ∃ K, Fixed K x

def Central (x : V) : Prop :=
  ∀ g ∈ Subgroup.center G, g • x = x

lemma Fixed.smooth (h : Fixed K x) : Smooth x := ⟨_, h⟩

lemma Fixed.mono (h : Fixed K x) {L} (hL : L ≤ K) : Fixed L x :=
  fun g hg => h g (Level.sub_mono hL hg)

lemma Fixed.here (h : Fixed K x) (q) : FixedAt q (K q) x :=
  fun g hg => h _ ((K.hereK_mem g).mpr hg)

lemma FixedAt.mono {L : LocalLevel q} (h : FixedAt q L x) {L'} (hL : L' ≤ L) :
    FixedAt q L' x :=
  fun g hg => h g ((LocalLevel.le_def.mp hL) hg)

lemma Smooth.eventually (h : Smooth x) :
    ∀ᶠ q in cofinite, FixedAt q ⊤ x := by
  obtain ⟨K, h⟩ := h
  exact K.full.mono fun q hq => hq ▸ h.here q

end


variable [AddCommGroup V] [DistribMulAction G V]
variable {R : Type*}


namespace Fixed

@[simp] lemma zero : Fixed K (0 : V) := fun _ _ => smul_zero _

lemma add (hx : Fixed K x) {y} (hy : Fixed K y) : Fixed K (x + y) := by
  intro g hg
  rw [smul_add, hx g hg, hy g hg]

lemma neg (hx : Fixed K x) : Fixed K (-x) := by
  intro g hg
  rw [smul_neg, hx g hg]

lemma smul [SMul R V] [SMulCommClass G R V] (hx : Fixed K x) (c : R) :
    Fixed K (c • x) := by
  intro g hg
  rw [smul_comm _ c, hx g hg]

end Fixed

namespace FixedAt

variable {L : LocalLevel q}

@[simp] lemma zero : FixedAt q L (0 : V) := fun _ _ => smul_zero _

lemma add (hx : FixedAt q L x) {y} (hy : FixedAt q L y) : FixedAt q L (x + y) := by
  intro g hg
  rw [smul_add, hx g hg, hy g hg]

lemma neg (hx : FixedAt q L x) : FixedAt q L (-x) := by
  intro g hg
  rw [smul_neg, hx g hg]

lemma smul [SMul R V] [SMulCommClass G R V] (hx : FixedAt q L x) (c : R) :
    FixedAt q L (c • x) := by
  intro g hg
  rw [smul_comm _ c, hx g hg]

end FixedAt

namespace Central

@[simp] lemma zero : Central (0 : V) := fun _ _ => smul_zero _

lemma add (hx : Central x) {y} (hy : Central y) : Central (x + y) := by
  intro g hg
  rw [smul_add, hx g hg, hy g hg]

lemma neg (hx : Central x) : Central (-x) := by
  intro g hg
  rw [smul_neg, hx g hg]

lemma smul [SMul R V] [SMulCommClass G R V] (hx : Central x) (c : R) :
    Central (c • x) := by
  intro g hg
  rw [smul_comm _ c, hx g hg]

end Central

lemma Smooth.add (hx : Smooth x) {y} (hy : Smooth y) : Smooth (x+y) := by
  obtain ⟨K, hx⟩ := hx
  obtain ⟨L, hy⟩ := hy
  exact ⟨K ⊓ L, (hx.mono inf_le_left).add (hy.mono inf_le_right)⟩

lemma Central.translate (hx : Central x) (g : G) : Central (g • x) := by
  intro z hz
  rw [← mul_smul, ← Subgroup.mem_center_iff.mp hz g, mul_smul, hx z hz]

/-! ## Operators -/

/-- Uniformizer viewed as unit in the field. -/
def uniformizer (q : Nat.Primes) : ℚ_[q]ˣ :=
  Units.mk0 (q : ℕ) (by exact_mod_cast q.property.ne_zero)

@[simp] lemma coe_uniformizer (q : Nat.Primes) : (uniformizer q : ℚ_[q]) = (q : ℕ) := rfl

/-- diag(q,1). -/
def diagL (q : Nat.Primes) : G :=
  here q (GL2.diag (uniformizer q) 1)

/-- diag(1,q). -/
def diagR (q : Nat.Primes) : G :=
  here q (GL2.diag 1 (uniformizer q))

/-- [[0,1],[q,0]]. -/
def weyl (q : Nat.Primes) : G :=
  hereK q GL2.swap * diagL q

/-- Upper unitriangular translation by the standard representative. -/
def unip (q : Nat.Primes) (i : ZMod q) : G :=
  hereK q (GL2.upper i.val)

/-- The sum of the q terms [[q,i],[0,1]] for i=0...q-1. -/
def up (q : Nat.Primes) : AddMonoid.End V where
  toFun x := ∑ i, (unip q i * diagL q) • x
  map_zero' := by simp
  map_add' _ _ := by simp [smul_add, Finset.sum_add_distrib]

lemma up_apply (q : Nat.Primes) (x : V) :
    up q x = ∑ i, (unip q i * diagL q) • x := rfl


/-- Spherical Hecke operator T_q, given on all vectors by the standard
q+1 terms. -/
def hecke (q : Nat.Primes) : AddMonoid.End V :=
  up q + DistribMulAction.toAddMonoidEnd _ V (diagR q)

lemma hecke_apply (q : Nat.Primes) (x : V) :
    hecke q x = up q x + diagR q • x := rfl

/-- Trace from Iwahori to spherical. -/
def trK (q : Nat.Primes) : AddMonoid.End V where
  toFun x := x + ∑ i, (unip q i * hereK q GL2.swap) • x
  map_zero' := by simp
  map_add' x y := by simp only [smul_add, Finset.sum_add_distrib]; exact add_add_add_comm ..

lemma trK_apply (q : Nat.Primes) (x : V) :
    trK q x = x + ∑ i, (unip q i * hereK q GL2.swap) • x := rfl

lemma trK_weyl (q : Nat.Primes) (x : V) :
    trK q (weyl q • x) = weyl q • x + up q x := by
  have e : hereK q GL2.swap * weyl q = diagL q := by
    rw [weyl, ← mul_assoc, ← map_mul, GL2.swap_mul_swap, map_one, one_mul]
  simp [trK_apply, up_apply, ← mul_smul, mul_assoc, e]


section
variable [DistribSMul R V] [SMulCommClass G R V]

lemma up_smul (q : Nat.Primes) (a : R) (x : V) :
    up q (a • x) = a • up q x := by
  simp [up_apply, smul_comm _ a, Finset.smul_sum]

lemma hecke_smul (q : Nat.Primes) (a : R) (x : V) :
    hecke q (a • x) = a • hecke q x := by
  rw [hecke_apply, up_smul, smul_comm _ a, hecke_apply, smul_add]

lemma trK_smul (q : Nat.Primes) (a : R) (x : V) :
    trK q (a • x) = a • trK q x := by
  simp [trK_apply, smul_comm _ a, smul_add, Finset.smul_sum]

end

/-- Iwahori-fixed in kernel of both traces. -/
structure NewAt (q : Nat.Primes) (x : V) : Prop where
  fixed : FixedAt q (iw q) x
  tr : trK q x = 0
  trW : trK q (weyl q • x) = 0

namespace NewAt

@[simp] lemma zero : NewAt q (0 : V) := by constructor <;> simp

lemma add (hx : NewAt q x) {y} (hy : NewAt q y) : NewAt q (x+y) :=
  ⟨hx.fixed.add hy.fixed, by rw [map_add, hx.tr, hy.tr, add_zero],
    by rw [smul_add, map_add, hx.trW, hy.trW, add_zero]⟩

lemma neg (hx : NewAt q x) : NewAt q (-x) :=
  ⟨hx.fixed.neg, by rw [map_neg, hx.tr, neg_zero],
    by rw [smul_neg, map_neg, hx.trW, neg_zero]⟩

lemma smul [DistribSMul R V] [SMulCommClass G R V] (hx : NewAt q x) (a : R) :
    NewAt q (a • x) :=
  ⟨hx.fixed.smul a, by rw [trK_smul, hx.tr, smul_zero],
    by rw [smul_comm _ a, trK_smul, hx.trW, smul_zero]⟩

end NewAt

/-! ## Localization -/

/-- Target eigenvalues modulo `p`, at all but finitely many primes.
The non-Eisenstein hypothesis is phrased using arbitrarily large split primes. -/
structure Packet (p : Nat.Primes) where
  val : Nat.Primes → ℤ
  odd : Odd (p : ℕ)
  nonEis : ∀ N : ℕ, N ≠ 0 → ∃ᶠ q : Nat.Primes in cofinite,
    (q : ℕ) ≡ 1 [MOD N] ∧ (val q : ZMod p) ≠ ((q : ℕ) : ZMod p)+1

variable {p : Nat.Primes}

instance : CoeFun (Packet p) (fun _ => Nat.Primes → ℤ) := ⟨Packet.val⟩

def Packet.diff (t : Packet p) (q : Nat.Primes) : AddMonoid.End V :=
  hecke q - (t q) • (1 : AddMonoid.End V)

lemma Packet.diff_apply (t : Packet p) (q : Nat.Primes) (x : V) :
    t.diff q x = hecke q x - (t q) • x := rfl

def Localized (t : Packet p) (x : V) : Prop :=
  ∀ᶠ q in cofinite, ∃ n : ℕ, (t.diff q ^ n) x = 0


lemma end_mul_apply {A : Type*} [AddZero A] (f g : AddMonoid.End A) (x : A) :
    (f*g) x = f (g x) := rfl

lemma Packet.diff_pow_smul [DistribSMul R V] [SMulCommClass G R V]
    (t : Packet p) (q : Nat.Primes) (n : ℕ) (a : R) (x : V) :
    (t.diff q ^ n) (a • x) = a • (t.diff q ^ n) x := by
  induction n with
  | zero => rw [pow_zero]; rfl
  | succ n ih =>
    rw [pow_succ', end_mul_apply, end_mul_apply,
      ih, diff_apply, diff_apply, hecke_smul, smul_sub, smul_comm _ a]

namespace Localized

variable {t : Packet p}

@[simp] lemma zero : Localized t (0 : V) :=
  Eventually.of_forall fun _ => ⟨0, map_zero _⟩

lemma add (hx : Localized t x) {y} (hy : Localized t y) : Localized t (x+y) := by
  filter_upwards [hx, hy] with q h h'
  obtain ⟨m, hm⟩ := h
  obtain ⟨n, hn⟩ := h'
  refine ⟨n+m, ?_⟩
  rw [map_add]
  exact add_eq_zero_iff_neg_eq.mpr (by
    conv_lhs => rw [pow_add, end_mul_apply, hm, map_zero, neg_zero]
    rw [add_comm, pow_add, end_mul_apply, hn, map_zero])

lemma neg (hx : Localized t x) : Localized t (-x) :=
  Eventually.mono hx fun _ h => h.imp fun _ h => by rw [map_neg, h, neg_zero]

lemma smul [DistribSMul R V] [SMulCommClass G R V] (hx : Localized t x) (a : R) :
    Localized t (a • x) :=
  Eventually.mono hx fun _ h => h.imp fun _ h => by rw [Packet.diff_pow_smul, h, smul_zero]

end Localized

end BSD.Modular.Auto

end OAI.NumberTheory.BirchSwinnertonDyer
