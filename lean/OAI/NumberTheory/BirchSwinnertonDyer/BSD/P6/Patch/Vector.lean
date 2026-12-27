module

public import Mathlib.LinearAlgebra.Matrix.ToLin

/-!
Row and matrix actions on tuples with values in a module. Not overloading matrix action instances to avoid diamonds.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Patch

variable {R : Type*} [CommRing R] {M : Type*} [AddCommGroup M] [Module R M]
variable {i j k : Type*} [Fintype j]

/-- Dot product for a tuple with entries in a module. -/
def bill (r : j → R) (x : j → M) : M := ∑ a, r a • x a

/-- Matrix action on a tuple with entries in a module. -/
def act (D : Matrix i j R) (x : j → M) (a : i) : M :=
  bill (D a) x

theorem act_apply (D : Matrix i j R) (x : j → M) (a : i) : act D x a = bill (D a) x := rfl

theorem bill_eq (r y : j → R) : bill r y = dotProduct r y := rfl
theorem act_eq (D : Matrix i j R) (y : j → R) : act D y = D.mulVec y := rfl

section
variable (r r' : j → R) (D D' : Matrix i j R) (x y : j → M) (c : R)

theorem bill_add : bill r (x + y) = bill r x + bill r y := by
  simp [bill, smul_add, Finset.sum_add_distrib]

theorem add_bill : bill (r + r') x = bill r x + bill r' x := by
  simp [bill, add_smul, Finset.sum_add_distrib]

theorem bill_smul : bill r (c • x) = c • bill r x := by
  unfold bill
  rw [Finset.smul_sum]
  exact Finset.sum_congr rfl fun b _ => smul_comm _ _ _

theorem smul_bill : bill (c • r) x = c • bill r x := by
  simp [bill, mul_smul, Finset.smul_sum]

theorem act_add : act D (x + y) = act D x + act D y := funext fun _ => bill_add ..
theorem add_act : act (D + D') x = act D x + act D' x := funext fun _ => add_bill ..
theorem act_smul : act D (c • x) = c • act D x := funext fun _ => bill_smul ..
theorem smul_act : act (c • D) x = c • act D x := funext fun _ => smul_bill ..

variable (M) in
def billL : (j → R) →ₗ[R] (j → M) →ₗ[R] M where
  toFun t :=
    { toFun := bill t, map_add' := bill_add t, map_smul' := fun _ _ => bill_smul .. }
  map_add' _ _ := LinearMap.ext fun _ => add_bill ..
  map_smul' _ _ := LinearMap.ext fun _ => smul_bill ..

variable (M) in
def actL : Matrix i j R →ₗ[R] (j → M) →ₗ[R] (i → M) where
  toFun d :=
    { toFun := act d, map_add' := act_add d, map_smul' := fun _ _ => act_smul .. }
  map_add' _ _ := LinearMap.ext fun _ => add_act ..
  map_smul' _ _ := LinearMap.ext fun _ => smul_act ..

@[simp]
theorem billL_apply : billL M r x = bill r x := rfl

@[simp]
theorem bill_zero : bill r (0 : j → M) = 0 := map_zero (billL M r)

@[simp]
theorem zero_bill : bill (0 : j → R) x = 0 := map_zero ((billL (R := R) M).flip x)

theorem bill_neg : bill r (-x) = -bill r x := map_neg (billL M r) _

theorem neg_bill : bill (-r) x = -bill r x := map_neg ((billL M).flip x) r

theorem bill_sub : bill r (x - y) = bill r x - bill r y := map_sub (billL M r) _ _

theorem sub_bill : bill (r - r') x = bill r x - bill r' x := map_sub ((billL M).flip x) r r'

@[simp]
theorem actL_apply : actL M D x = act D x := rfl

@[simp]
theorem act_zero : act D (0 : j → M) = 0 := map_zero (actL M D)

@[simp]
theorem zero_act : act (0 : Matrix i j R) x = 0 := map_zero ((actL (R := R) (i := i) M).flip x)

theorem act_neg : act D (-x) = -act D x := map_neg (actL M D) _

theorem neg_act : act (-D) x = -act D x := map_neg ((actL M).flip x) D

theorem act_sub : act D (x - y) = act D x - act D y := map_sub (actL M D) _ _

theorem sub_act : act (D - D') x = act D x - act D' x := map_sub ((actL M).flip x) D D'

theorem single_bill [DecidableEq j] (b : j) :
    bill (Pi.single b c) x = c • x b := by
  unfold bill
  simp [Pi.single_apply]

theorem bill_single [DecidableEq j] (b : j) (m : M) :
    bill r (Pi.single b m) = r b • m := by
  unfold bill
  simp [Pi.single_apply]

theorem vecMul_bill [Fintype i] (s : i → R) :
    bill (Matrix.vecMul s D) x = bill s (act D x) := by
  simp_rw [bill, act, bill, Matrix.vecMul, dotProduct, Finset.sum_smul,
    Finset.smul_sum, mul_smul]
  exact Finset.sum_comm

theorem mul_act [Fintype i] (C : Matrix k i R) (D : Matrix i j R) (x : j → M) :
    act (C * D) x = act C (act D x) :=
  funext fun b => vecMul_bill D x (C b)

@[simp]
theorem one_act [DecidableEq j] :
    act (1 : Matrix j j R) x = x := by
  ext b
  simp [act, bill, Matrix.one_apply]

theorem diagonal_act [DecidableEq j] :
    act (Matrix.diagonal r) x = fun b => r b • x b := by
  ext b
  simp [act, bill, Matrix.diagonal_apply]

theorem scalar_act [DecidableEq j] :
    act (Matrix.scalar j c) x = c • x :=
  diagonal_act (fun _ => c) x

end

section
variable {N : Type*} [AddCommGroup N]

theorem map_bill [Module R N] (f : M →ₗ[R] N) (r : j → R) (x : j → M) :
    f (bill r x) = bill r (f ∘ x) := by
  simp [bill]

theorem map_act [Module R N] (f : M →ₗ[R] N) (D : Matrix i j R) (x : j → M) :
    f ∘ act D x = act D (f ∘ x) :=
  funext fun a => map_bill f (D a) x

variable {S : Type*} [CommRing S] [Module S N] {φ : R →+* S}

theorem map_billₛₗ (f : M →ₛₗ[φ] N) (r : j → R) (x : j → M) :
    f (bill r x) = bill (φ ∘ r) (f ∘ x) := by
  simp [bill]

theorem map_actₛₗ (f : M →ₛₗ[φ] N) (D : Matrix i j R) (x : j → M) :
    f ∘ act D x = act (D.map φ) (f ∘ x) :=
  funext fun a => map_billₛₗ f (D a) x

theorem bill_compHom (φ : R →+* S) (r : j → R) (x : j → N) :
    letI := Module.compHom N φ
    bill r x = bill (φ ∘ r) x := rfl

theorem act_compHom (φ : R →+* S) (D : Matrix i j R) (x : j → N) :
    letI := Module.compHom N φ
    act D x = act (D.map φ) x := rfl

end

/-! ## Matrix representations -/

abbrev RepMat (H : Type*) [Group H] (ι : Type*) [Fintype ι] [DecidableEq ι] (R : Type*) [CommRing R] :=
  H →* Matrix (ι) (ι) R

variable {H : Type*} [Group H] {ι : Type*} [Fintype ι] [DecidableEq ι] {S : Type*} [CommRing S]

def pushM (φ : R →+* S) (ρ : RepMat H ι R) : RepMat H ι S :=
  φ.mapMatrix.toMonoidHom.comp ρ

def pushC (φ : R →+* S) (χ : H →* R) : H →* S :=
  φ.toMonoidHom.comp χ

def twistM (χ : H →* R) (ρ : RepMat H ι R) : RepMat H ι R where
  toFun g := χ g • ρ g
  map_one' := by simp
  map_mul' g h := by rw [map_mul, map_mul, mul_smul, smul_mul_assoc, mul_smul_comm]

def dualM (ρ : RepMat H ι R) : RepMat H ι R where
  toFun g := (ρ (g⁻¹)).transpose
  map_one' := by simp
  map_mul' g h := by simp [Matrix.transpose_mul]

/-- Contragredient twisted. -/
def starM (χ : H →* R) (ρ : RepMat H ι R) : RepMat H ι R :=
  twistM χ (dualM ρ)

section
variable (φ : R →+* S) (χ : H →* R) (ρ : RepMat H ι R) (g : H)

theorem pushM_apply : pushM φ ρ g = (ρ g).map φ := rfl
theorem pushC_apply : pushC φ χ g = φ (χ g) := rfl
theorem twistM_apply : twistM χ ρ g = χ g • ρ g := rfl
theorem dualM_apply : dualM ρ g = (ρ (g⁻¹)).transpose := rfl
theorem starM_apply : starM χ ρ g = χ g • (ρ (g⁻¹)).transpose := rfl

theorem pushM_twistM : pushM φ (twistM χ ρ) = twistM (pushC φ χ) (pushM φ ρ) := by
  ext
  simp [pushM_apply, twistM_apply, pushC_apply]

theorem pushM_dualM : pushM φ (dualM ρ) = dualM (pushM φ ρ) := rfl

theorem pushM_starM : pushM φ (starM χ ρ) = starM (pushC φ χ) (pushM φ ρ) :=
  pushM_twistM φ χ (dualM ρ)

end

/-- Cocycle equation. -/
def Law (ρ : RepMat H ι R) (z : H → ι → M) : Prop :=
  ∀ g h, z (g * h) = z g + act (ρ g) (z h)

/-- Coboundary. -/
def post (ρ : RepMat H ι R) (x : ι → M) (g : H) : ι → M :=
  act (ρ g) x - x

theorem Law.post (ρ : RepMat H ι R) (x : ι → M) : Law ρ (post ρ x) := by
  intro g h
  unfold Patch.post
  rw [map_mul, mul_act, act_sub]
  abel

namespace Law

variable {ρ : RepMat H ι R} {y z : H → ι → M}

theorem zero : Law ρ (0 : H → ι → M) := by
  intro
  simp

theorem add (hy : Law ρ y) (hz : Law ρ z) : Law ρ (y + z) := by
  intro g h
  simp only [Pi.add_apply, hy g h, hz g h, act_add]
  abel

theorem smul (c : R) (hz : Law ρ z) : Law ρ (c • z) := by
  intro g h
  simp only [Pi.smul_apply, hz g h, act_smul, smul_add]

theorem one (hz : Law ρ z) : z 1 = 0 := by
  simpa using hz 1 1

theorem mul_inv (hz : Law ρ z) (g : H) :
    z g + act (ρ g) (z (g⁻¹)) = 0 := by
  rw [← hz, mul_inv_cancel, hz.one]

theorem map {N : Type*} [AddCommGroup N] [Module R N] (f : M →ₗ[R] N) (hz : Law ρ z) :
    Law ρ (fun g => f ∘ z g) := by
  intro g h
  dsimp only
  rw [← map_act, hz]
  exact funext fun _ => map_add f _ _

theorem mapₛₗ {N : Type*} [AddCommGroup N] [Module S N] {φ : R →+* S}
    (f : M →ₛₗ[φ] N) (hz : Law ρ z) :
    Law (pushM φ ρ) (fun g => f ∘ z g) := by
  intro g h
  dsimp only
  rw [pushM_apply, ← map_actₛₗ, hz]
  exact funext fun _ => map_add f _ _

theorem map_ring {z : H → ι → R} (φ : R →+* S) (hz : Law ρ z) :
    Law (pushM φ ρ) (fun g => φ ∘ z g) :=
  hz.mapₛₗ { φ.toAddMonoidHom with map_smul' := map_mul φ }

end Law

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Patch
