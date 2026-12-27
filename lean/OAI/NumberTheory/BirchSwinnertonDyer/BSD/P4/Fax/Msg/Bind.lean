module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Fax.Message
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Fax.Crossing

/-!
# Binders and lanes

Integral linear-algebra data for the high seed argument.

Away from `p`, work at all powers of one coefficient prime using test
rows over ℤℓ. Choose a level `F`, a binder `w` (a positive Weil group
element at that level) and a primitive column. Over the level we can transport
*lanes*: (classes of) rows affording an unramified grade on an invariant
subspace (presented by a projector).

The flat and folded criteria give enough lanes for the two cases of
the projection argument. There is always a unit lane.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.OAI.NumberTheory.BirchSwinnertonDyer

open _root_.Matrix Matrix

namespace BSD.P4.Fax.Msg
open Common P2 P3

variable (m : Msg) (ℓ : Nat.Primes)

abbrev Ch := Matrix Unit m.shape ℤ_[ℓ]
abbrev Sq := Matrix m.shape m.shape ℤ_[ℓ]
abbrev act := m.A.obj.act ℓ

structure Bind where
  toUnit : m.ToUnit
  high : HighSeed toUnit.proj m.p
  ne : ℓ ≠ m.p
  F : Level
  w : WeilGroup m.p
  degree : 4 ≤ w.deg
  mem : WeilGroup.gal w ∈ (locals F m.p).ker
  v : Matrix m.shape Unit ℤ_[ℓ]
  coe_v : ∀ i, (v i () : ℚ_[ℓ]) = m.v ℓ i

namespace Bind

variable {m ℓ} (b : m.Bind ℓ)

abbrev K := (locals b.F m.p).ker

abbrev run : b.K →* m.Sq ℓ :=
  (m.A.obj.atPrime m.p ℓ).act.comp b.K.subtype

abbrev forward : b.K := ⟨WeilGroup.gal b.w,b.mem⟩

abbrev turn : m.Sq ℓ := b.run b.forward⁻¹


abbrev π : m.Ch ℓ := b.toUnit.πMatrix.castInt _
abbrev U : m.Sq ℓ := b.v * b.π

lemma π_act (g) : b.π * m.act ℓ g = b.π :=
  (b.toUnit.projection.act ℓ g).symm.trans (Matrix.one_mul _)

lemma π_run (k) : b.π * b.run k = b.π :=
  b.π_act _

lemma π_v : b.π * b.v = 1 := by
  ext ⟨⟩ ⟨⟩
  apply PadicInt.ext
  simpa [π, Matrix.mul_apply, b.coe_v, mulVec, dotProduct] using
    b.toUnit.unit.proj ℓ b.ne

lemma act_v {g} (hg : g ∈ (Place.finite m.p).decomp) : m.act ℓ g * b.v = b.v := by
  obtain ⟨k,rfl⟩ := hg
  ext i ⟨⟩
  apply PadicInt.ext
  let j := algebraMap ℤ_[ℓ] ℚ_[ℓ]
  have h : ((m.act ℓ ((ratPlace m.p).loc k)).map j) *ᵥ m.v ℓ = m.v ℓ :=
    m.input.fixed ℓ b.ne k
  simpa [Matrix.mul_apply,b.coe_v,mulVec,dotProduct,j] using congrFun h i

lemma run_v (k) : b.run k * b.v = b.v := b.act_v ⟨k.val,rfl⟩

lemma UU : b.U * b.U = b.U := by
  rw [U, ← Matrix.mul_assoc, Matrix.mul_assoc b.v, b.π_v, Matrix.mul_one]

lemma U_run (k) : b.U * b.run k = b.U := by
  rw [U, Matrix.mul_assoc,b.π_run]


lemma column {d} (h : m.Paid d) (g) :
    m.column ℓ d g = d • (m.act ℓ g * b.v) := by
  have e : m.vi ℓ d = d • (fun i => b.v i ()) := by
    funext i
    apply PadicInt.ext
    simp [h.coe_vi b.ne,b.coe_v]
  ext i ⟨⟩
  simp only [Msg.column,e,mulVec_smul]
  rfl

/-- Allowed rows on a stable domain. After restriction to the domain,
these rows are unramified. -/
structure Lane where
  P : m.Sq ℓ
  idem : P * P = P
  stable k : P * (b.run k * P) = b.run k * P
  ok : m.Ch ℓ → Prop
  ann {r : m.Ch ℓ} : r * P = 0 → ok r
  shift {r} : ok r → ∀ k, ok (r * b.run k)
  inertia {r} : ok r → ∀ k : b.K, k.val ∈ localInertia ℚ_[m.p] →
    (r * b.run k) * P = r * P

def mono : b.Lane where
  P := 1
  idem := Matrix.one_mul _
  stable _ := Matrix.one_mul _
  ok r := r * b.U = r
  ann {r} h := by
    rw [Matrix.mul_one] at h
    rw [h,Matrix.zero_mul]
  shift {r} h k := by
    rw [← h, Matrix.mul_assoc r b.U,b.U_run, Matrix.mul_assoc,b.UU]
  inertia {r} h k _ := by
    rw [← h, Matrix.mul_assoc r b.U,b.U_run]

lemma mono_ok (r : m.Ch ℓ) : b.mono.ok (r * b.U) := by
  change r * b.U * b.U = _
  rw [Matrix.mul_assoc,b.UU]


variable {b} in
lemma Lane.shift_ann (L : b.Lane) {r : m.Ch ℓ} (h : r * L.P = 0) (k) :
    (r * b.run k) * L.P = 0 := by
  rw [Matrix.mul_assoc, ← L.stable k, ← Matrix.mul_assoc,h,Matrix.zero_mul]

/-- Full lane available; polynomial projecting onto the unit. -/
structure Flat : Prop where
  unram (k : b.K) : k.val ∈ localInertia ℚ_[m.p] → b.run k = 1
  projector : ∃ N : ℕ, ∃ c : ℕ → ℤ, ∃ z : ℤ, z ≠ 0 ∧
    ∑ i ∈ Finset.range N, c i • b.turn ^ i = z • b.U

/-- Two lanes available (top rows, all rows on the low domain);
linear polynomials. -/
structure Fold where
  P : m.Sq ℓ
  idem : P * P = P
  stable k : P * (b.run k * P) = b.run k * P
  low_unram (k : b.K) : k.val ∈ localInertia ℚ_[m.p] → b.run k * P = P
  top_unram (k : b.K) : k.val ∈ localInertia ℚ_[m.p] →
    P * (b.run k - 1) = b.run k - 1
  n : ℤ
  d : ℤ
  n₀ : n ≠ 0
  n₁ : d - n ≠ 0
  low_eq : (d • b.turn - n • (1 : m.Sq ℓ)) * P = (d-n) • (b.U * P)
  top_eq : ∃ n d : ℤ, d - n ≠ 0 ∧
    P * (d • b.turn - n • (1 : m.Sq ℓ)) = d • b.turn - n • (1 : m.Sq ℓ)


variable {b}

def Flat.full (a : b.Flat) : b.Lane where
  P := 1
  idem := Matrix.one_mul _
  stable _ := Matrix.one_mul _
  ok _ := True
  ann _ := trivial
  shift _ _ := trivial
  inertia _ k h := by rw [a.unram k h, Matrix.mul_one]

def Fold.low (a : b.Fold) : b.Lane where
  P := a.P
  idem := a.idem
  stable := a.stable
  ok _ := True
  ann _ := trivial
  shift _ _ := trivial
  inertia _ k h := by rw [Matrix.mul_assoc, a.low_unram k h]

def Fold.top (a : b.Fold) : b.Lane where
  P := 1
  idem := Matrix.one_mul _
  stable _ := Matrix.one_mul _
  ok r := r * a.P = 0
  ann h := by
    rw [Matrix.mul_one] at h
    rw [h,Matrix.zero_mul]
  shift h k := a.low.shift_ann h k
  inertia {r} h k hk := by
    have : r * (b.run k - 1) = 0 := by
      rw [← a.top_unram k hk, ← Matrix.mul_assoc,h,Matrix.zero_mul]
    rw [Matrix.mul_sub, Matrix.mul_one,sub_eq_zero] at this
    rw [this]

lemma Fold.top_eigen (a : b.Fold) :
    ∃ n d : ℤ, d - n ≠ 0 ∧ ∀ r, a.top.ok r → d • (r * b.turn) = n • r := by
  obtain ⟨n,d,ne,h⟩ := a.top_eq
  refine ⟨n,d,ne,fun r hr => ?_⟩
  have e := congrArg (r * ·) h.symm
  change r * a.P = 0 at hr
  rw [← Matrix.mul_assoc,hr,Matrix.zero_mul,Matrix.mul_sub,Matrix.mul_smul,
    Matrix.mul_smul, Matrix.mul_one,sub_eq_zero] at e
  exact e

end Bind
end BSD.P4.Fax.Msg

end OAI.NumberTheory.BirchSwinnertonDyer
