module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Jump.Stencil
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Hodge.Residue
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Hodge.Sharp
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Hodge.ValpInt

/-! # Tilt centers on auxiliary tracks

The bud of b is the sequence of sharps of Nth roots. Mod p the bud readings
are ring homomorphisms. Thus calculations between centers (at the shallow
scale of auxiliary order conditions) can use the tilt.

-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open Filter Set _root_.CategoryTheory CategoryTheory

namespace BSD.P3.Jump
open SharedCat Common.Hodge Marker

variable {p : Nat.Primes}

/-- Mod p on Cp integers. -/
abbrev Floor (p : Nat.Primes) := CpInt p ⧸ Ideal.span {(p : CpInt p)}
def floor (p : Nat.Primes) : CpInt p →+* Floor p := Ideal.Quotient.mk _


lemma floor_eq (x y : CpInt p) :
    floor p x = floor p y ↔ Bound 1 (x.val - y.val) := by
  rw [floor,Ideal.Quotient.eq,Ideal.mem_span_singleton, ← valp_le_iff_dvd p]
  simp [Bound]

def shadow (p : Nat.Primes) : TiltInt p →+* Floor p where
  toFun x := floor p (TiltInt.sharp x)
  map_zero' := by simp
  map_one' := by simp
  map_mul' := by simp
  map_add' x y := by
    rw [← map_add, floor, Ideal.Quotient.eq, Ideal.mem_span_singleton]
    exact TiltInt.sharp_add_mod x y

lemma floor_char (p : Nat.Primes) : CharP (Floor p) p := by
  have : Nontrivial (Floor p) := by
    refine ⟨floor p 1,floor p 0, ?_⟩
    rw [Ne,floor_eq]
    simp [Bound]
  rw [CharP.charP_iff_prime_eq_zero p.prop, ← map_natCast (shadow p),
    CharP.cast_eq_zero (TiltInt p), map_zero]


def sprouts (p : Nat.Primes) (n : ℕ) : TiltInt p ≃+* TiltInt p :=
  (TiltInt.phi ^ (2*n)).symm

lemma phi_pow (x : TiltInt p) (n : ℕ) :
    (TiltInt.phi ^ n) x = x ^ ((p : ℕ) ^ n) := by
  induction n with
  | zero => rw [pow_zero,pow_zero,pow_one]; rfl
  | succ n ih =>
    rw [pow_succ',pow_succ,pow_mul]
    change TiltInt.phi ((TiltInt.phi ^ n) x) = _
    rw [ih,TiltInt.phi_apply]

lemma sprouts_pow (x : TiltInt p) (n) : sprouts p n x ^ N p n = x := by
  rw [N,← phi_pow]
  exact RingEquiv.apply_symm_apply ..

def Center.int (x : Center p) (n : ℕ) : CpInt p := ⟨x.val n,x.norm n⟩

def bud : TiltInt p →*₀ Center p where
  toFun x := ⟨fun n => (TiltInt.sharp (sprouts p n x)).val,
    fun n => Bound.norm.mpr (TiltInt.sharp (sprouts p n x)).prop⟩
  map_zero' := by ext; simp
  map_one' := by ext; simp
  map_mul' := by intros; ext; simp


def sprout (p : Nat.Primes) (n : ℕ) : TiltInt p →+* Floor p :=
  (shadow p).comp (sprouts p n).toRingHom

lemma floor_bud (x : TiltInt p) (n) : floor p ((bud x).int n) = sprout p n x := rfl

lemma cool_le_one (p : Nat.Primes) (n : ℕ) : cool p n ≤ 1 :=
  inv_le_one_of_one_le₀ (one_le_pow₀ (by exact_mod_cast p.prop.one_lt.le))

lemma bud_apart {a b : TiltInt p} (h : TiltInt.res a ≠ TiltInt.res b) :
    Apart (bud a) (bud b) := by
  intro n
  refine le_antisymm (Bound.norm.mp (((bud a).bound n).sub ((bud b).bound n))) ?_
  by_contra! hlt
  have e : TiltInt.res (sprouts p n a) = TiltInt.res (sprouts p n b) :=
    CpInt.res_eq.mpr hlt
  apply h
  rw [← sprouts_pow a n, ← sprouts_pow b n,map_pow,map_pow,e]

lemma bud_sub (x y : TiltInt p) (n) :
    Bound 1 ((bud x).val n - (bud y).val n - (bud (x-y)).val n) :=
  (floor_eq ((bud x).int n - (bud y).int n) ((bud (x-y)).int n)).mp
    (by rw [map_sub,floor_bud,floor_bud,floor_bud,map_sub])


abbrev Fp (p : Nat.Primes) := ZMod p

def digit : Fp p →+* TiltInt p := ZMod.castHom dvd_rfl _

lemma digit_inj : Function.Injective (TiltInt.res.comp (digit (p := p))) :=
  RingHom.injective _

lemma digit_pow (i : Fp p) (k : ℕ) : digit i ^ ((p : ℕ) ^ k) = digit i := by
  rw [← map_pow]
  induction k with
  | zero => simp
  | succ k ih => rw [pow_succ',pow_mul,ZMod.pow_card]; exact ih

/-- A finite grid over Fp of dimension k with distinct residues in the tilt. -/
abbrev Net (p : Nat.Primes) (k : ℕ) := Fin k → Fp p


lemma net_card (p : Nat.Primes) (k) : Fintype.card (Net p k) = p ^ k := by
  simp [Net,Fp,ZMod.card]

lemma independent_net (p : Nat.Primes) (k : ℕ) :
    ∃ f : Net p k →+ k0 p, Function.Injective f := by
  let := ZMod.algebra (k0 p) p
  let b := Module.Free.chooseBasis (Fp p) (k0 p)
  let I := Module.Free.ChooseBasisIndex (Fp p) (k0 p)
  have : Infinite I := by
    refine ⟨fun h => ?_⟩
    have := Fintype.ofFinite I
    have := Finite.of_injective _ b.equivFun.injective
    exact _root_.not_finite (k0 p)
  let e : Fin k ↪ I := Fin.valEmbedding.trans (Infinite.natEmbedding I)
  exact ⟨(Fintype.linearCombination _ (b ∘ e)).toAddMonoidHom,
    linearIndependent_iff_injective_fintypeLinearCombination.mp
      (b.linearIndependent.comp e e.injective)⟩

def plant (p : Nat.Primes) (k : ℕ) : Net p k →+ TiltInt p :=
  (algebraMap (k0 p) (TiltInt p)).toAddMonoidHom.comp (independent_net p k).choose

variable {k : ℕ}

lemma plant_res {u v : Net p k} (h : u ≠ v) :
    TiltInt.res (plant p k u) ≠ TiltInt.res (plant p k v) := by
  simp only [plant, AddMonoidHom.coe_comp, RingHom.toAddMonoidHom_eq_coe,
    Function.comp_apply]
  simpa [TiltInt.res_algebraMap] using (independent_net p k).choose_spec.ne h


lemma plant_smul (i : Fp p) (u : Net p k) :
    plant p k (i • u) = digit i * plant p k u := by
  let := ZMod.algebra (TiltInt p) p
  rw [ZMod.map_smul,Algebra.smul_def]
  rfl

/-- Grid centers indexed by net vectors. -/
def node (u : Net p k) := bud (plant p k u)

lemma node_zero : node (0 : Net p k) = 0 := by simp [node]

lemma node_apart {u v : Net p k} (h : u ≠ v) :
    Apart (node u) (node v) :=
  bud_apart (plant_res h)

lemma node_line (u v : Net p k) (i : Fp p) (n) :
    Bound (cool p n)
      ((node u).val n - (bud (digit i)).val n * (node v).val n - (node (u - i • v)).val n) := by
  unfold node
  rw [map_sub,plant_smul]
  simpa only [map_mul] using! (bud_sub (plant p k u) (digit i * plant p k v) n).mono
    (cool_le_one p n)


/-- Labels in ℤ, used even at higher coefficients. -/
def ink (i : Fp p) : ℤ := i.val

@[simp] lemma ink_zero : ink (0 : Fp p) = 0 := by simp [ink]
@[simp] lemma ink_one : ink (1 : Fp p) = 1 := by rw [ink,ZMod.val_one]; simp
@[simp] lemma cast_ink (i : Fp p) : (ink i : Fp p) = i := by simp [ink]

lemma ink_eq {R : Type*} [Ring R] (hp : (p : R) = 0)
    {i j : ℤ} (h : (i : Fp p) = j) : (i : R) = j := by
  have d := (ZMod.intCast_zmod_eq_zero_iff_dvd (i-j) p).mp (by rw [Int.cast_sub,h,sub_self])
  obtain ⟨k,hk⟩ := d
  rw [← sub_eq_zero, ← Int.cast_sub,hk,Int.cast_mul, Int.cast_natCast, hp,zero_mul]

def inkHom {R : Type*} [Ring R] (hp : (p : R) = 0) : Fp p →+* R where
  toFun i := ink i
  map_zero' := by simp
  map_one' := by simp
  map_add' i j := by rw [← Int.cast_add]; exact ink_eq hp (by simp)
  map_mul' i j := by rw [← Int.cast_mul]; exact ink_eq hp (by simp)

lemma ink_smul {C : Type*} [Category* C] [Abelian C] {X : C}
    (hp : (p : End X) = 0)
    (i : Fp p) (x : FM.El X) :
    inkHom hp i ❯ x = ink i • x :=
  intCast_act (ink i) x

end BSD.P3.Jump

end OAI.NumberTheory.BirchSwinnertonDyer
