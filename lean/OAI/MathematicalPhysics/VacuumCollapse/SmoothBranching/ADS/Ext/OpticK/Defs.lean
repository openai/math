module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseIntegrationDefs
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseComplex

/-!
# Symplectic conventions for exterior optics

Zoom-field calculus. On a phase space of positions and covectors we use
`omega = dp ∧ dx`, hence `ι (X H) omega = -dH`. `br H G` is the rate
of change of `G` along `X H`; this sign convention is important in averaging.

These are canonical transformations on the **full** phase space in
coordinates, not projectivised. A homogeneous canonical map near identity
can be stored and restored via a mixed generator, a key device in ADS.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.OpticK

set_option autoImplicit false

@[expose] public section

noncomputable section

open ZoomCalc

/-! ## Coordinates and symplectic form -/

variable [Zoom]

/-- Positions × momenta. -/
abbrev Phase (n : ℕ) := (Fin n → K) × (Fin n → K)

variable {n : ℕ}

def omega (u v : Phase n) : K := u.2 ⬝ᵥ v.1 - u.1 ⬝ᵥ v.2
def liouville (z v : Phase n) : K := z.2 ⬝ᵥ v.1

/-- Momentum dilation. -/
def scale (a : K) (z : Phase n) : Phase n := (z.1, a • z.2)

/-- Infinitesimal momentum dilation. -/
def euler (z : Phase n) : Phase n := (0, z.2)

variable {u v : Phase n}

theorem omega_add_left (u v w : Phase n) : omega (u + v) w = omega u w + omega v w := by
  simp only [omega, Prod.snd_add, Prod.fst_add, add_dotProduct]
  exact add_sub_add_comm ..

theorem omega_add_right (u v w : Phase n) : omega u (v + w) = omega u v + omega u w := by
  simp only [omega, Prod.snd_add, Prod.fst_add, dotProduct_add]
  exact add_sub_add_comm ..

theorem omega_smul_left (a : K) (u v : Phase n) : omega (a • u) v = a * omega u v := by
  simp only [omega, Prod.smul_snd, Prod.smul_fst, smul_dotProduct, smul_eq_mul, mul_sub]

theorem omega_smul_right (a : K) (u v : Phase n) : omega u (a • v) = a * omega u v := by
  simp only [omega, Prod.smul_snd, Prod.smul_fst, dotProduct_smul, smul_eq_mul, mul_sub]

def omegaₗ : Phase n →ₗ[K] Phase n →ₗ[K] K :=
  .mk₂ K omega omega_add_left omega_smul_left omega_add_right (fun _ _ _ => omega_smul_right ..)

theorem omegaₗ_apply (u v : Phase n) : omegaₗ u v = omega u v := rfl

def eulerₗ : Phase n →ₗ[K] Phase n where
  toFun := euler
  map_add' _ _ := Prod.ext (zero_add _).symm rfl
  map_smul' _ _ := Prod.ext (smul_zero _).symm rfl

theorem eulerₗ_apply (u : Phase n) : eulerₗ u = euler u := rfl

def scaleₗ (a : K) : Phase n →ₗ[K] Phase n where
  toFun := scale a
  map_add' _ _ := Prod.ext rfl (smul_add ..)
  map_smul' _ _ := Prod.ext rfl (smul_comm ..)

theorem scaleₗ_apply (a : K) (u : Phase n) : scaleₗ a u = scale a u := rfl

theorem scale_one (z : Phase n) : scale 1 z = z := Prod.ext rfl (one_smul ..)

theorem scale_mul (a b : K) (z : Phase n) : scale (a * b) z = scale a (scale b z) :=
  Prod.ext rfl (mul_smul ..)

theorem scale_add (a b : K) (z : Phase n) :
    scale (a + b) z = scale a z + b • euler z :=
  Prod.ext (by simp [scale, euler]) (add_smul ..)

theorem euler_scale (a : K) (z : Phase n) : euler (scale a z) = a • euler z :=
  Prod.ext (smul_zero _).symm rfl

theorem omega_skew (u v : Phase n) : omega u v = -omega v u := by
  unfold omega
  rw [neg_sub, dotProduct_comm u.2, dotProduct_comm u.1]

theorem omega_self (u : Phase n) : omega u u = 0 := by
  unfold omega
  rw [dotProduct_comm, sub_self]

theorem omega_euler (z v : Phase n) : omega (euler z) v = liouville z v := by
  simp [omega, euler, liouville]

def liouvilleₗ : Phase n →ₗ[K] Phase n →ₗ[K] K :=
  .mk₂ K liouville (fun _ _ _ => add_dotProduct ..) (fun _ _ _ => smul_dotProduct ..)
    (fun _ _ _ => dotProduct_add ..) (fun _ _ _ => dotProduct_smul ..)

theorem liouvilleₗ_apply (u v : Phase n) : liouvilleₗ u v = liouville u v := rfl

theorem omega_eq_sub (u v : Phase n) : omega u v = liouville u v - liouville v u := by
  unfold omega liouville
  rw [dotProduct_comm u.1]

theorem omega_single_x (u : Phase n) (i : Fin n) :
    omega u (Pi.single i 1, 0) = u.2 i := by
  simp [omega]

theorem omega_single_p (u : Phase n) (i : Fin n) :
    omega u (0, Pi.single i 1) = -u.1 i := by
  simp [omega]

theorem ext_omega (h : ∀ w, omega u w = omega v w) : u = v :=
  Prod.ext
    (funext fun i => neg_injective ((omega_single_p u i).symm.trans ((h _).trans
      (omega_single_p v i))))
    (funext fun i => (omega_single_x u i).symm.trans ((h _).trans (omega_single_x v i)))

theorem injective_of_symp {f : Phase n → Phase n}
    (h : ∀ u v, omega (f u) (f v) = omega u v) : Function.Injective f := by
  intro u v e
  exact ext_omega fun w => by rw [← h, ← h v, e]

section
variable {A : Type} [AddCommGroup A] [Module K A]

theorem map_eq_xp (l : Phase n →ₗ[K] A) (u : Phase n) :
    l u = (∑ i, u.1 i • l (Pi.single i 1, 0)) + (∑ i, u.2 i • l (0, Pi.single i 1)) := by
  have e : u = ∑ i, (u.1 i • ((Pi.single i 1, 0) : Phase n) +
      u.2 i • ((0, Pi.single i 1) : Phase n)) := by
    ext j <;> simp [Prod.fst_sum, Prod.snd_sum, Finset.sum_apply, Pi.single_apply]
  calc
    l u = ∑ i, l _ := (congrArg l e).trans (map_sum ..)
    _ = _ := by simp only [map_add, map_smul, Finset.sum_add_distrib]

end

theorem map_eq_dot (l : Phase n →ₗ[K] K) (u : Phase n) :
    l u = (fun i => l (Pi.single i 1, 0)) ⬝ᵥ u.1 +
      (fun i => l (0, Pi.single i 1)) ⬝ᵥ u.2 := by
  rw [dotProduct_comm _ u.1, dotProduct_comm _ u.2]
  exact map_eq_xp l u

/-! ## Differential notions -/

section
variable {A : Type} [AddCommGroup A] [Module K A] [Prices A]

/-- Position partial derivatives. (Here and below, intended where regular.) -/
def dx (f : Phase n → A) (z : Phase n) (i : Fin n) : A :=
  difZ f z (Pi.single i 1, 0)

/-- Momentum partial derivatives. -/
def dp (f : Phase n → A) (z : Phase n) (i : Fin n) : A :=
  difZ f z (0, Pi.single i 1)

/-- Infinitesimally homogeneous throughout a neighbourhood.
Convenient for operations before extending from a unit-scale shell.
To conclude finite homogeneity along ray segments, also use liftability
(so we can apply the mean value theorem in K). -/
structure EulerGerm [Arcs A] (d : K) (f : Phase n → A) (z : Phase n) : Prop where
  hol : HolAt f z
  eq_near : ∀ᶠ u in nhdsZ z, difZ f u (euler u) = d • f u

end

/-- Hamilton field, convention yielding forward propagation for `τ + H`. -/
def X (H : Phase n → K) (z : Phase n) : Phase n :=
  (dp H z, -dx H z)

/-- Poisson bracket, with the **first** argument generating the motion. -/
def br (H G : Phase n → K) (z : Phase n) : K :=
  difZ G z (X H z)

/-- Hol near `z`, symplectic Jacobian **at** `z`. -/
structure CanonAt (φ : Phase n → Phase n) (z : Phase n) : Prop where
  hol : HolAt φ z
  symp (u v : Phase n) : omega (difZ φ z u) (difZ φ z v) = omega u v

/-- The map also respects the Euler field there, or equivalently
(for canonical maps) the Liouville one-form there. -/
structure HCanonAt (φ : Phase n → Phase n) (z : Phase n) : Prop
    extends CanonAt φ z where
  maps_euler : difZ φ z (euler z) = euler (φ z)

/-- The mixed generator `S` relates source `(x,p)=z` to target
`(y,P)=z'` when `p=P+∂x S(x,P), y=x+∂P S(x,P)`.
This is only an equation (use with smoothness of `S`). -/
structure Generated (S : Phase n → K) (z z' : Phase n) : Prop where
  mom : z.2 = z'.2 + dx S (z.1, z'.2)
  pos : z'.1 = z.1 + dp S (z.1, z'.2)

/-- Complex bracket (complex bilinear on Hol germs, differentiating
on K phase space). -/
def brC (H G : Phase n → KC) (z : Phase n) : KC :=
  ∑ i : Fin n, (dp H z i * dx G z i - dx H z i * dp G z i)

theorem brC_skew (H G : Phase n → KC) (z : Phase n) :
    brC H G z = -brC G H z := by
  unfold brC
  rw [← Finset.sum_neg_distrib]
  exact Finset.sum_congr rfl fun _ _ => by rw [neg_sub]; congr 1 <;> exact mul_comm ..

theorem brC_self (H : Phase n → KC) (z : Phase n) : brC H H z = 0 := by
  unfold brC
  exact Finset.sum_eq_zero fun _ _ => sub_eq_zero.mpr (mul_comm ..)

/-! ## Near-identity mixed maps -/

section
variable {A : Type} [AddCommGroup A] [Module K A] [Prices A] [Arcs A] [Cart A]

/-- Choice of inverse branch near identity. Use where there is a unique
nearest root. Does not depend on domain/price cutoffs used to justify
existence. -/
@[no_expose] def nearInv (f : A → A) (y : A) : A :=
  Classical.epsilon fun x => f x = y ∧
    ∀ z, f z = y → Cart.size (x - y) ≤ Cart.size (z - y)

theorem nearInv_eq {f : A → A} {y x : A} (e : f x = y)
    (h : ∀ z, Cart.size (z - y) ≤ Cart.size (x - y) → f z = y → z = x) :
    nearInv f y = x := by
  have h₁ : ∃ x, f x = y ∧ ∀ z, f z = y → Cart.size (x - y) ≤ Cart.size (z - y) :=
    ⟨x, e, fun z hz => le_of_not_gt fun h' => (ne_of_lt h') (by rw [h z h'.le hz])⟩
  exact h _ ((Classical.epsilon_spec h₁).2 x e) (Classical.epsilon_spec h₁).1

end

/-- Endpoints corresponding to mixed coordinates `m=(x,P)`. -/
def srcS (S : Phase n → K) (m : Phase n) : Phase n :=
  (m.1, m.2 + dx S m)
def dstS (S : Phase n → K) (m : Phase n) : Phase n :=
  (m.1 + dp S m, m.2)

theorem generated_srcS_dstS (S : Phase n → K) (m : Phase n) :
    Generated S (srcS S m) (dstS S m) := ⟨rfl, rfl⟩

/-- Restoring a near-identity canonical map. -/
def readS (S : Phase n → K) (z : Phase n) : Phase n :=
  dstS S (nearInv (srcS S) z)

/-- Reverse direction. -/
def unreadS (S : Phase n → K) (z : Phase n) : Phase n :=
  srcS S (nearInv (dstS S) z)

/-- The mixed projection of a map (`(x,p)` ↦ `(x,P)`). -/
def toMixed (φ : Phase n → Phase n) (z : Phase n) : Phase n :=
  (z.1, (φ z).2)

/-- Extracting the mixed generator of a near-identity homogeneous canonical
map. The succinct formula is thanks to Liouville preservation. -/
def writeS (φ : Phase n → Phase n) (m : Phase n) : K :=
  m.2 ⬝ᵥ ((φ (nearInv (toMixed φ) m)).1 - m.1)

/-! ## Energy graphs

Suspended phase space is `Phase (n+1)`, time at coordinate zero.
Slot `τ` is dual to time, not to be confused with elapsed time.
Shell graph of `H` means `τ = -H`, hence extended Hamiltonian `τ + H`.
-/

def suspend (x : K × Phase n) (τ : K) : Phase (n + 1) :=
  (Fin.cons x.1 x.2.1, Fin.cons τ x.2.2)

def unsuspend (z : Phase (n + 1)) : K × Phase n :=
  (z.1 0, fun i => z.1 i.succ, fun i => z.2 i.succ)

theorem unsuspend_suspend (x : K × Phase n) (τ : K) : unsuspend (suspend x τ) = x := by
  simp [unsuspend, suspend]

theorem suspend_unsuspend (z : Phase (n + 1)) : suspend (unsuspend z) (z.2 0) = z := by
  ext i <;> cases i using Fin.cases <;> simp [unsuspend, suspend]

variable (H : K × Phase n → K)

def onShell (x : K × Phase n) : Phase (n + 1) :=
  suspend x (-H x)

def extH (z : Phase (n + 1)) : K :=
  z.2 0 + H (unsuspend z)

def charVec (x : K × Phase n) : K × Phase n :=
  (1, X (fun v => H (x.1, v)) x.2)

def drift {A : Type} [AddCommGroup A] [Module K A] [Prices A]
    (f : K × Phase n → A) (x : K × Phase n) : A :=
  difZ f x (charVec H x)

theorem unsuspend_onShell (x : K × Phase n) : unsuspend (onShell H x) = x :=
  unsuspend_suspend ..

theorem extH_onShell (x : K × Phase n) : extH H (onShell H x) = 0 := by
  rw [extH, unsuspend_onShell]
  simp [onShell, suspend]

theorem extH_eq_zero_iff (z : Phase (n + 1)) :
    extH H z = 0 ↔ onShell H (unsuspend z) = z := by
  refine ⟨fun h => ?_, fun h => h ▸ extH_onShell ..⟩
  rw [extH, add_eq_zero_iff_eq_neg] at h
  rw [onShell, ← h, suspend_unsuspend]

theorem omega_suspend (x y : K × Phase n) (τ σ : K) :
    omega (suspend x τ) (suspend y σ) =
      omega x.2 y.2 + (τ * y.1 - x.1 * σ) := by
  simp only [omega, dotProduct, Fin.sum_univ_succ, suspend,
    Fin.cons_zero, Fin.cons_succ]
  rw [add_sub_add_comm, add_comm]

theorem liouville_suspend (x y : K × Phase n) (τ σ : K) :
    liouville (suspend x τ) (suspend y σ) = liouville x.2 y.2 + τ * y.1 := by
  simp only [liouville, dotProduct, Fin.sum_univ_succ, suspend,
    Fin.cons_zero, Fin.cons_succ]
  rw [add_comm]

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.OpticK
