module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Rep
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.TateBasic

/-!
# Tate and torsion as continuous representations
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open CategoryTheory

namespace BSD.Common

namespace CRep

variable {G : Type} [Group G] [TopologicalSpace G]
variable {X Y : CRep ℤ G}

/-- Subrepresentation of `n`-torsion points. Uses the canonical
ℤ-action (so morphisms into `X` may require `Hom.ofAdd`). -/
abbrev ctors (X : CRep ℤ G) (n : ℕ) : CRep ℤ G :=
  of (W := ntors X n) {
    toFun := fun g => (ntors.map n (X.ρ g).toAddMonoidHom).toIntLinearMap
    map_one' := by rw [map_one]; rfl
    map_mul' := fun g h => by rw [map_mul]; rfl
  } ((X.cont.comp (continuous_fst.prodMk
    (continuous_subtype_val.comp continuous_snd))).subtype_mk _)

@[simp] theorem ctors_ρ_val (X : CRep ℤ G) (n : ℕ) (g : G) (x : X.ctors n) :
    ((X.ctors n).ρ g x : X) = X.ρ g (x : X) := rfl

/-- Inclusion of torsion. -/
def ctorsIncl (X : CRep ℤ G) (n : ℕ) : X.ctors n ⟶ X :=
  Hom.ofAdd (ntors X n).subtype (fun _ _ => rfl) continuous_subtype_val

/-- Functoriality. -/
def Hom.ctors (f : X ⟶ Y) (n : ℕ) : X.ctors n ⟶ Y.ctors n :=
  Hom.ofAdd (ntors.map n f.hom.toAddMonoidHom)
    (fun _ _ => Subtype.ext (f.comm _ _))
    ((f.cont.comp continuous_subtype_val).subtype_mk _)

@[simp] theorem ctorsIncl_apply (X : CRep ℤ G) (n : ℕ) (x : X.ctors n) :
    X.ctorsIncl n x = (x : X) := rfl

@[simp] theorem ctors_apply_val (f : X ⟶ Y) (n : ℕ) (x : X.ctors n) :
    (f.ctors n x : Y) = f (x : X) := rfl

/-- Tate module as continuous representation, for a discrete representation. -/
abbrev tate (X : CRep ℤ G) [DiscreteTopology X] (p : Nat.Primes) : CRep ℤ_[p] G :=
  of (W := Tate p X) (Tate.rep X.ab.ρ) (Tate.continuous_rep _ X.cont)

@[simp] theorem tate_ρ_apply (X : CRep ℤ G) [DiscreteTopology X] (p : Nat.Primes)
    (g : G) (x : X.tate p) (n : ℕ) :
    (X.tate p).ρ g x n = X.ρ g (x n) := rfl

/-- Functoriality. -/
def Hom.tate [DiscreteTopology X] [DiscreteTopology Y] (f : X ⟶ Y)
    (p : Nat.Primes) : X.tate p ⟶ Y.tate p :=
  ⟨Tate.map f.hom.toAddMonoidHom,
    fun _ _ => Tate.ext fun _ => f.comm _ _,
    Tate.continuous_iff.mpr fun n => f.cont.comp (Tate.continuous_iff.mp continuous_id n)⟩

@[simp] theorem tate_apply [DiscreteTopology X] [DiscreteTopology Y] (f : X ⟶ Y)
    (p : Nat.Primes) (x : X.tate p) (n : ℕ) :
    f.tate p x n = f (x n) := rfl

end CRep

namespace ntors

variable {p n : ℕ} {A : Type*} [AddCommGroup A]

theorem nsmul_congr (x : ntors A n) {i j : ℕ} (h : (i : ZMod n) = j) :
    i • x = j • x := by
  have f (k : ℕ) : k • x = (k % n) • x := by
    conv_lhs => rw [← Nat.mod_add_div k n]
    rw [add_smul, mul_comm n, mul_smul, ntors.smul, smul_zero, add_zero]
  rw [f i, f j, show i % n = j % n from (ZMod.natCast_eq_natCast_iff ..).mp h]

variable [Fact p.Prime]

instance : SMul ℤ_[p] (ntors A (p ^ n)) :=
  ⟨fun z x => (PadicInt.toZModPow n z).val • x⟩

theorem padic_smul (z : ℤ_[p]) (x : ntors A (p ^ n)) :
    z • x = (PadicInt.toZModPow n z).val • x := rfl

instance : Module ℤ_[p] (ntors A (p ^ n)) where
  smul_zero _ := by rw [padic_smul, smul_zero]
  zero_smul x := by simp [padic_smul]
  smul_add _ _ _ := by rw [padic_smul, smul_add]; rfl
  one_smul x := (nsmul_congr x (j := 1) (by simp)).trans (one_smul ℕ x)
  mul_smul _ _ _ := by
    rw [padic_smul, padic_smul, padic_smul, ← mul_smul]
    exact nsmul_congr _ (by simp)
  add_smul _ _ _ := by
    rw [padic_smul, padic_smul, padic_smul, ← add_smul]
    exact nsmul_congr _ (by simp)

instance [TopologicalSpace A] [IsTopologicalAddGroup A] :
    ContinuousSMul ℤ_[p] (ntors A (p ^ n)) where
  continuous_smul := by
    have : ContinuousSMul ℕ (ntors A (p ^ n)) :=
      ⟨continuous_prod_of_discrete_left.mpr fun _ => continuous_id.nsmul _⟩
    exact ((Tate.continuous_val_toZModPow (p := ⟨p, Fact.out⟩) n).comp continuous_fst).smul
      continuous_snd

end ntors

/-- Linear projection. -/
def Tate.projP {p : Nat.Primes} {A : Type*} [AddCommGroup A] (n : ℕ) :
    Tate p A →ₗ[ℤ_[p]] ntors A ((p : ℕ) ^ n) where
  __ := Tate.proj n
  map_smul' _ _ := rfl

namespace CRep

variable {G : Type} [Group G] [TopologicalSpace G]
variable {X Y : CRep ℤ G}

/-- Version with scalars ℤp. -/
abbrev ctorsP (X : CRep ℤ G) (p : Nat.Primes) (n : ℕ) : CRep ℤ_[p] G :=
  of (W := ntors X ((p : ℕ) ^ n)) {
    toFun := fun g => {
      __ := ((X.ctors _).ρ g).toAddMonoidHom
      map_smul' := fun _ x => map_nsmul ((X.ctors _).ρ g) _ x
    }
    map_one' := LinearMap.ext fun x => LinearMap.congr_fun (map_one (X.ctors _).ρ) x
    map_mul' := fun g h => LinearMap.ext fun x => LinearMap.congr_fun (map_mul (X.ctors _).ρ g h) x
  } (X.ctors _).cont

theorem ctorsP_ab (X : CRep ℤ G) (p : Nat.Primes) (n : ℕ) :
    (X.ctorsP p n).ab = X.ctors ((p : ℕ) ^ n) := rfl

@[simp] theorem ctorsP_ρ_val (X : CRep ℤ G) (p : Nat.Primes) (n : ℕ)
    (g : G) (x : X.ctorsP p n) :
    ((X.ctorsP p n).ρ g x : X) = X.ρ g (x : X) := rfl

def Hom.ctorsP (f : X ⟶ Y) (p : Nat.Primes) (n : ℕ) :
    X.ctorsP p n ⟶ Y.ctorsP p n where
  hom := {
    __ := (f.ctors _).hom.toAddMonoidHom
    map_smul' := fun _ x => map_nsmul (f.ctors _).hom _ x
  }
  comm := (f.ctors _).comm
  cont := (f.ctors _).cont

@[simp] theorem ctorsP_apply_val (f : X ⟶ Y) (p : Nat.Primes)
    (n : ℕ) (x : X.ctorsP p n) :
    (f.ctorsP p n x : Y) = f (x : X) := rfl

/-- Projection. -/
def tateProj (X : CRep ℤ G) [DiscreteTopology X] (p : Nat.Primes) (n : ℕ) :
    X.tate p ⟶ X.ctorsP p n where
  hom := Tate.projP n
  comm _ _ := rfl
  cont := (Tate.continuous_iff.mp continuous_id n).subtype_mk _

@[simp] theorem tateProj_val (X : CRep ℤ G) [DiscreteTopology X] (p : Nat.Primes)
    (n : ℕ) (x : X.tate p) :
    (X.tateProj p n x : X) = x n := rfl

end CRep

namespace ntors

variable {A B : Type*} [AddCommGroup A] [AddCommGroup B] {p m n : ℕ} [Fact p.Prime]

theorem padic_smul_eq_of_le (z : ℤ_[p]) (x : ntors A (p ^ m)) (h : m ≤ n) :
    z • x = (PadicInt.toZModPow n z).val • x := by
  rw [padic_smul]
  apply nsmul_congr
  rw [ZMod.natCast_zmod_val, ← PadicInt.zmod_cast_comp_toZModPow m n h,
    RingHom.comp_apply]
  exact (congrArg _ (ZMod.natCast_zmod_val _).symm).trans (map_natCast _ _)

/-- Any additive map is linear. -/
def toPadicLinear (f : ntors A (p ^ m) →+ ntors B (p ^ n)) :
    ntors A (p ^ m) →ₗ[ℤ_[p]] ntors B (p ^ n) where
  __ := f
  map_smul' z x := by
    rw [RingHom.id_apply, padic_smul_eq_of_le _ _ (le_max_left m n),
      padic_smul_eq_of_le _ _ (le_max_right m n)]
    exact map_nsmul f _ _

/-- Change levels by multiplication. -/
def lower (h : m ≤ n) :
    ntors A (p ^ n) →ₗ[ℤ_[p]] ntors A (p ^ m) :=
  toPadicLinear ((p ^ (n - m) • (ntors A (p ^ n)).subtype).codRestrict _
    fun x => mem_iff.mpr (by
      rw [AddMonoidHom.smul_apply, ← mul_smul, ← pow_add, Nat.add_sub_of_le h]
      exact smul_val x))

@[simp] theorem lower_val (h : m ≤ n) (x : ntors A (p ^ n)) :
    (lower h x : A) = p ^ (n - m) • (x : A) := rfl

/-- Inclusion. -/
def raise (h : m ≤ n) :
    ntors A (p ^ m) →ₗ[ℤ_[p]] ntors A (p ^ n) :=
  toPadicLinear ((ntors A (p ^ m)).subtype.codRestrict _
    fun x => mem_iff.mpr (by
      rw [← Nat.sub_add_cancel h, pow_add, mul_smul]
      exact (congrArg _ (smul_val x)).trans (smul_zero _)))

@[simp] theorem raise_val (h : m ≤ n) (x : ntors A (p ^ m)) :
    (raise h x : A) = x := rfl

end ntors

@[simp] theorem Tate.lower_proj {p : Nat.Primes} {A : Type*} [AddCommGroup A]
    (x : Tate p A) {m n : ℕ} (h : m ≤ n) :
    ntors.lower h (x.proj n) = x.proj m := by
  apply Subtype.ext
  rw [ntors.lower_val, Tate.proj_val, Tate.proj_val]
  induction n, h using Nat.le_induction with
  | base => simp
  | succ n h ih => rw [Nat.succ_sub h, pow_succ, mul_smul, Tate.step, ih]

namespace CRep

variable {G : Type} [Group G] [TopologicalSpace G]
variable (X : CRep ℤ G) (p : Nat.Primes) {m n : ℕ}

/-- Change levels by multiplication. -/
def ctorsLower (h : m ≤ n) : X.ctorsP p n ⟶ X.ctorsP p m where
  hom := ntors.lower h
  comm g _ := Subtype.ext (map_nsmul (X.ρ g) _ _).symm
  cont := (continuous_subtype_val.nsmul _).subtype_mk _

@[simp] theorem ctorsLower_val (h : m ≤ n) (x : X.ctorsP p n) :
    (X.ctorsLower p h x : X) = (p : ℕ) ^ (n - m) • (x : X) := rfl

/-- Inclusion. -/
def ctorsRaise (h : m ≤ n) : X.ctorsP p m ⟶ X.ctorsP p n where
  hom := ntors.raise h
  comm _ _ := rfl
  cont := continuous_subtype_val.subtype_mk _

@[simp] theorem ctorsRaise_val (h : m ≤ n) (x : X.ctorsP p m) :
    (X.ctorsRaise p h x : X) = x := rfl

@[simp] theorem tateProj_ctorsLower [DiscreteTopology X] (h : m ≤ n) :
    X.tateProj p n ≫ X.ctorsLower p h = X.tateProj p m :=
  hom_ext fun x => Tate.lower_proj x h

end CRep

end BSD.Common

end OAI.NumberTheory.BirchSwinnertonDyer
