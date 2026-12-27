module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Modular.Start
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Modular.Auto.Symbol
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Modular.Mini

/-!
# A characteristic zero spectral space

This model emphasizes pointwise transfer back to torsion. Vectors
are families of torsion symbols indexed by additive tests on Cp. A
finite presentation property keeps them aligned. The Cp-action
precomposes on the tests.

This file contains the basic API for `Spectral` (the underlying type
of `X.V`), without Galois.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Modular

open Auto

variable (p : Nat.Primes)

abbrev Tests := Cp p →ₗ[ℤ_[p]] PMod p

variable {p}

namespace Tests

/-- Precompose with multiplication by a Cp-scalar. -/
def pre (s : Cp p) (u : Tests p) : Tests p where
  toFun c := u (s*c)
  map_add' _ _ := by rw [mul_add, map_add]
  map_smul' _ _ := by rw [mul_smul_comm, map_smul]; rfl

@[simp] theorem pre_apply (s : Cp p) (u : Tests p) (c : Cp p) :
    pre s u c = u (s*c) := rfl

end Tests

/-- Families given by finite sums of the form `u ↦ φ (u c)`. -/
inductive Presented {A : Type*} [AddCommGroup A] : (Tests p → A) → Prop
| single (φ : PMod p →+ A) (c : Cp p) : Presented (fun u => φ (u c))
| add {x y} : Presented x → Presented y → Presented (x+y)

namespace Presented

variable {A B : Type*} [AddCommGroup A] [AddCommGroup B]
    {x : Tests p → A}

theorem zero : Presented (fun _ : Tests p => (0 : A)) :=
  single (0 : PMod p →+ A) 0


theorem map (h : Presented x) (f : A →+ B) :
    Presented (fun u => f (x u)) := by
  induction h with
  | single φ c => exact single (f.comp φ) c
  | add _ _ ih jh =>
      simp only [Pi.add_apply, map_add]
      exact add ih jh

theorem pre (h : Presented x) (s : Cp p) :
    Presented (fun u => x (Tests.pre s u)) := by
  induction h with
  | single φ c => exact single φ (s*c)
  | add _ _ ih jh => exact add ih jh

theorem apply_zero (h : Presented x) : x 0 = 0 := by
  induction h <;> simp_all

theorem apply_add (h : Presented x) (u v : Tests p) :
    x (u+v) = x u + x v := by
  induction h with
  | single => simp
  | add _ _ ih jh => simp only [Pi.add_apply, ih, jh]; exact add_add_add_comm ..

theorem pre_integer [Module ℤ_[p] A] (h : Presented x) (z : ℤ_[p]) (u : Tests p) :
    x (Tests.pre (algebraMap ℤ_[p] (Cp p) z) u) = z • x u := by
  induction h with
  | single φ c =>
      obtain ⟨n,hn⟩ := PMod.exists_killed (u c)
      simp only [Tests.pre_apply, ← Algebra.smul_def, map_smul]
      exact Mini.Act.map_smul hn φ z
  | add _ _ ih jh => rw [Pi.add_apply, Pi.add_apply, ih, jh, smul_add]

end Presented

/-- Characteristic-zero vectors. -/
structure Spectral (t : Packet p) where
  val : Tests p → H t
  pres : Presented val
  smooth' : ∃ K : Level, ∀ u, Fixed K (val u)


namespace Spectral

variable {t : Packet p}

instance : CoeFun (Spectral t) (fun _ => Tests p → H t) := ⟨val⟩

theorem val_injective : Function.Injective (val (t := t)) := by
  intro x y h; cases x; cases y; cases h; rfl

@[ext] theorem ext {x y : Spectral t} (h : ∀ u, x u = y u) : x = y :=
  val_injective (funext h)

/-- Lift any additive map sending bounded level to bounded level. -/
def map (f : H t →+ H t)
    (hf : ∀ K, ∃ L, ∀ x, Fixed K x → Fixed L (f x))
    (x : Spectral t) : Spectral t where
  val u := f (x u)
  pres := x.pres.map f
  smooth' := by
    obtain ⟨K,hK⟩ := x.smooth'
    obtain ⟨L,hL⟩ := hf K
    exact ⟨L, fun u => hL _ (hK u)⟩

instance : Zero (Spectral t) :=
  ⟨⟨0, Presented.zero, ⊤, fun _ => Fixed.zero⟩⟩

instance : Add (Spectral t) :=
  ⟨fun x y => ⟨_, x.pres.add y.pres, by
    obtain ⟨K,hK⟩ := x.smooth'
    obtain ⟨L,hL⟩ := y.smooth'
    exact ⟨K ⊓ L, fun u =>
      ((hK u).mono inf_le_left).add ((hL u).mono inf_le_right)⟩⟩⟩

instance : Neg (Spectral t) :=
  ⟨map (-AddMonoidHom.id _) (fun K => ⟨K, fun _ h => h.neg⟩)⟩

instance : Sub (Spectral t) := ⟨fun x y => x + -y⟩


def point {S : Type*} [DistribSMul S (H t)] [SMulCommClass G S (H t)]
    (s : S) : Spectral t → Spectral t :=
  map (DistribSMul.toAddMonoidHom _ s) (fun K => ⟨K, fun _ h => h.smul s⟩)


instance : SMul ℕ (Spectral t) := ⟨point⟩
instance : SMul ℤ (Spectral t) := ⟨point⟩
instance : SMul ℤ_[p] (Spectral t) := ⟨point⟩

instance : AddCommGroup (Spectral t) :=
  Function.Injective.addCommGroup val val_injective
    rfl (fun _ _ => rfl) (fun _ => rfl) (fun _ _ => by rw [sub_eq_add_neg]; rfl)
    (fun _ _ => rfl) (fun _ _ => rfl)

instance : Module ℤ_[p] (Spectral t) :=
  Function.Injective.module ℤ_[p]
    { toFun := val, map_zero' := rfl, map_add' := fun _ _ => rfl }
    val_injective (fun _ _ => rfl)

/-- Pointwise evaluation. -/
def apply (u : Tests p) : Spectral t →ₗ[ℤ_[p]] H t where
  toFun x := x u
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

instance : SMul (Cp p) (Spectral t) :=
  ⟨fun c x => ⟨_, x.pres.pre c, by
    obtain ⟨K,hK⟩ := x.smooth'
    exact ⟨K, fun _ => hK _⟩⟩⟩

variable (x y : Spectral t) (u : Tests p)

@[simp] theorem zero_apply : (0 : Spectral t) u = 0 := rfl

@[simp] theorem add_apply : (x+y) u = x u + y u := rfl

@[simp] theorem neg_apply : (-x) u = -(x u) := rfl

@[simp] theorem sub_apply : (x-y) u = x u - y u := by simp [sub_eq_add_neg]

@[simp] theorem int_smul_apply (n : ℤ) : (n • x) u = n • x u := rfl


@[simp] theorem nat_smul_apply (n : ℕ) : (n • x) u = n • x u := rfl

@[simp] theorem z_smul_apply (z : ℤ_[p]) : (z • x) u = z • x u := rfl

@[simp] theorem sum_apply {ι : Type*} (s : Finset ι) (f : ι → Spectral t) :
    (∑ i ∈ s, f i) u = ∑ i ∈ s, f i u := map_sum (apply u) _ _

@[simp] theorem cp_smul_apply (c : Cp p) : (c • x) u = x (Tests.pre c u) := rfl

instance : Module (Cp p) (Spectral t) where
  smul_zero _ := ext fun _ => rfl
  smul_add _ _ _ := ext fun _ => rfl
  add_smul c d x := ext fun u => by
    rw [cp_smul_apply, add_apply, cp_smul_apply, cp_smul_apply, ← x.pres.apply_add]
    exact congrArg x.val (LinearMap.ext fun s => by simp [add_mul])
  zero_smul x := ext fun u => by
    rw [cp_smul_apply, show Tests.pre 0 u = 0 from LinearMap.ext fun _ => by simp]
    exact x.pres.apply_zero
  one_smul x := ext fun u => congrArg x.val (LinearMap.ext fun _ => by simp)
  mul_smul c d x := ext fun u => by
    simp only [cp_smul_apply]
    exact congrArg x.val (LinearMap.ext fun _ => by simp [mul_assoc])

instance : IsScalarTower ℤ_[p] (Cp p) (Spectral t) :=
  IsScalarTower.of_algebraMap_smul fun z x => ext fun u => x.pres.pre_integer z u


instance : SMul G (Spectral t) :=
  ⟨fun g => map (DistribSMul.toAddMonoidHom _ g) (by
    intro K
    obtain ⟨L,hL⟩ := K.shrink g
    refine ⟨L, fun x hx h hh => ?_⟩
    have e := hx _ (hL h hh)
    rw [mul_assoc, mul_smul, mul_smul] at e
    exact inv_smul_eq_iff.mp e)⟩

@[simp] theorem translate_apply (g : G) : (g • x) u = g • x u := rfl

instance : DistribMulAction G (Spectral t) where
  smul_zero _ := ext fun _ => smul_zero _
  smul_add _ _ _ := ext fun _ => smul_add ..
  one_smul _ := ext fun _ => one_smul ..
  mul_smul _ _ _ := ext fun _ => mul_smul ..

instance : SMulCommClass G ℤ_[p] (Spectral t) :=
  ⟨fun g z x => ext fun u => smul_comm g z (x u)⟩

instance : SMulCommClass G (Cp p) (Spectral t) :=
  ⟨fun _ _ _ => ext fun _ => rfl⟩

theorem fixed_iff {K : Level} : Fixed K x ↔ ∀ u, Fixed K (x u) :=
  ⟨fun h u g hg => congrArg (fun z : Spectral t => z u) (h g hg),
    fun h g hg => ext fun u => h u g hg⟩

theorem fixedAt_iff {q : Nat.Primes} {L : LocalLevel q} :
    FixedAt q L x ↔ ∀ u, FixedAt q L (x u) :=
  ⟨fun h u g hg => congrArg (fun z : Spectral t => z u) (h g hg),
    fun h g hg => ext fun u => h u g hg⟩

theorem smooth : Smooth x := by simpa [Smooth, fixed_iff] using x.smooth'

theorem central : Central x := fun g hg => ext fun u => (x u).central g hg

variable (q : Nat.Primes)

@[simp] theorem up_apply : (up q x) u = up q (x u) := by simp [Auto.up_apply]

@[simp] theorem hecke_apply : (hecke q x) u = hecke q (x u) := by simp [Auto.hecke_apply]

@[simp] theorem trK_apply : (trK q x) u = trK q (x u) := by simp [Auto.trK_apply]

theorem newAt_iff : NewAt q x ↔ ∀ u, NewAt q (x u) := by
  constructor
  · intro h u
    exact ⟨x.fixedAt_iff.mp h.fixed u, by rw [← trK_apply, h.tr, zero_apply],
      by rw [← translate_apply, ← trK_apply, h.trW, zero_apply]⟩
  · intro h
    exact ⟨x.fixedAt_iff.mpr (fun u => (h u).fixed),
      ext fun u => by rw [trK_apply, (h u).tr, zero_apply],
      ext fun u => by rw [trK_apply, translate_apply, (h u).trW, zero_apply]⟩

variable {x}

/-- Vector subspace associated to any additive subgroup. -/
def onGroup (S : AddSubgroup (H t)) : Submodule (Cp p) (Spectral t) where
  carrier := {x | ∀ u, x u ∈ S}
  zero_mem' _ := S.zero_mem
  add_mem' hx hy u := S.add_mem (hx u) (hy u)
  smul_mem' _ _ hx _ := hx _

theorem mem_onGroup {S : AddSubgroup (H t)} :
    x ∈ onGroup S ↔ ∀ u, x u ∈ S := Iff.rfl

/-- Level invariant subspace. -/
def invariants (t : Packet p) (K : Level) : Submodule (Cp p) (Spectral t) where
  carrier := {x | Fixed K x}
  zero_mem' := Fixed.zero
  add_mem' hx hy := Fixed.add hx hy
  smul_mem' c _ h := Fixed.smul h c

theorem mem_invariants {K} :
    x ∈ invariants t K ↔ Fixed K x := Iff.rfl

end Spectral
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Modular
