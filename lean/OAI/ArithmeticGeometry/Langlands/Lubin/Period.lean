module

public import Mathlib.RingTheory.TensorProduct.Maps
public import OAI.ArithmeticGeometry.Langlands.Lang.Model
public import OAI.NumberTheory.Langlands.BdR.Filtration
public import OAI.NumberTheory.Langlands.RingFacts
import OAI.NumberTheory.Langlands.FiniteFrob

/-!
# Crystalline periods and perfection calculus
-/

/-!
## Crystalline periods with coefficients
-/

open OAI.NumberTheory.Langlands

@[expose] public section
set_option autoImplicit false

noncomputable section
namespace OAI.ArithmeticGeometry.Langlands.Lubin
open TensorProduct

variable [PeriodRings] (p : ℕ) [Fact p.Prime]

/-- Crystalline periods with coefficients. -/
abbrev Cris := QpBar p ⊗[ℚ_[p]] BCris p

local notation "k" => QpBar p
local notation "S" => Cris p

/-- Inclusion of crystalline periods. -/
def ofCris : BCris p →ₐ[ℚ_[p]] S := Algebra.TensorProduct.includeRight

/-- Frobenius, linear over coefficients. -/
def phi : S ≃ₐ[k] S :=
  Algebra.TensorProduct.congr (.refl ..) (BCris.phi p)

variable {p}

/-- Galois action. -/
def act (g : Gp p) : S →ₐ[k] S :=
  Algebra.TensorProduct.map (.id ..) (MulSemiringAction.toAlgHom _ _ g)

/-- Evaluate using `σ` on coefficients. -/
def eval (σ : Gp p) : S →ₐ[ℚ_[p]] BdR p :=
  Algebra.TensorProduct.lift
    ((IsScalarTower.toAlgHom _ k (BdR p)).comp σ.toAlgHom)
    (IsScalarTower.toAlgHom ..)
    (fun _ _ => Commute.all ..)

theorem act_tmul (g : Gp p) (a : k) (b : BCris p) :
    act g (a ⊗ₜ b) = a ⊗ₜ (g • b) := rfl

theorem phi_tmul (a : k) (b : BCris p) :
    phi p (a ⊗ₜ b) = a ⊗ₜ BCris.phi p b := rfl

theorem eval_tmul (σ : Gp p) (a : k) (b : BCris p) :
    eval σ (a ⊗ₜ b) = algebraMap _ _ (σ a) * algebraMap _ _ b := rfl

theorem act_mul (g h : Gp p) (x : S) :
    act (g*h) x = act g (act h x) := by
  induction x using TensorProduct.inductionOn with
  | add _ _ hx hy => simp [hx, hy]
  | tmul => simp [act_tmul, mul_smul]

theorem act_one (x : S) : act (p := p) 1 x = x := by
  induction x using TensorProduct.inductionOn with
  | add _ _ hx hy => simp [hx, hy]
  | tmul => simp [act_tmul]

theorem act_ofCris (g : Gp p) (x : BCris p) :
    act g (ofCris p x) = ofCris p (g • x) := rfl

theorem phi_ofCris (x : BCris p) :
    phi p (ofCris p x) = ofCris p (BCris.phi p x) := rfl

theorem eval_algebraMap (σ : Gp p) (a : k) :
    eval σ (algebraMap k S a) = algebraMap _ _ (σ a) := by
  change eval σ (a ⊗ₜ 1) = _
  rw [eval_tmul, map_one, mul_one]

theorem eval_ofCris (σ : Gp p) (x : BCris p) :
    eval σ (ofCris p x) = algebraMap _ _ x := by
  change eval σ (1 ⊗ₜ x) = _
  rw [eval_tmul, map_one, map_one, one_mul]

section
variable [PeriodRingModel]

theorem phi_act (g : Gp p) (x : S) :
    phi p (act g x) = act g (phi p x) := by
  induction x using TensorProduct.inductionOn with
  | add _ _ hx hy => simp [hx, hy]
  | tmul => simp [act_tmul, phi_tmul, PeriodRingModel.smul_phi]

theorem eval_act (g σ : Gp p) (x : S) :
    eval σ (act g x) = g • eval (g⁻¹ * σ) x := by
  induction x using TensorProduct.inductionOn with
  | add _ _ hx hy => simp [hx, hy]
  | tmul a b =>
    rw [act_tmul, eval_tmul, eval_tmul, smul_mul', BdR.smul_bar, BdR.smul_cris]
    change _ = algebraMap _ _ (g • ((g⁻¹ * σ) • a)) * _
    rw [← mul_smul, mul_inv_cancel_left]
    rfl

open Filter Topology

omit [PeriodRingModel] in
theorem eventually_eval (σ : Gp p) (x : S) : ∀ᶠ g in 𝓝 σ, eval g x = eval σ x := by
  induction x using TensorProduct.inductionOn with
  | add _ _ hx hy =>
    filter_upwards [hx, hy] with g h hy'
    rw [map_add, map_add, h, hy']
  | tmul a b =>
    filter_upwards [eventually_gal_apply_eq σ a] with g hg
    rw [eval_tmul, eval_tmul, hg]

theorem eventually_eval_act (σ : Gp p) (x : S) :
    ∀ᶠ g : Gp p in 𝓝 1, eval σ (act g x) = g • eval σ x := by
  have h : Tendsto (fun g => g⁻¹ * σ) (𝓝 1) (𝓝 σ) := by
    simpa only [Pi.mul_apply, inv_one, one_mul] using! (continuous_inv.mul (continuous_const (y := σ))).tendsto 1
  filter_upwards [h.eventually (eventually_eval σ x)] with g hg
  rw [eval_act, hg]

end

/-- Scalar retraction, continuous along Galois orbits with any multiplier. -/
theorem exists_projection [PeriodRingFacts] :
    ∃ L : S →ₗ[ℚ_[p]] k,
      (∀ a, L (algebraMap k S a) = a) ∧
      ∀ x y, Continuous fun g : Gp p => L (x * act g y) := by
  obtain ⟨π, hone, hπ⟩ := BdR.orbit p
  let i := IsScalarTower.toAlgHom ℚ_[p] (BCris p) (BdR p)
  let L := (TensorProduct.rid ℚ_[p] k).toLinearMap.comp
    (TensorProduct.map LinearMap.id (π.comp i.toLinearMap))
  have Ltmul (a : k) (b : BCris p) : L (a ⊗ₜ b) = π (i b) • a := rfl
  refine ⟨L, fun a => ?_, fun x y => ?_⟩
  · change L (a ⊗ₜ 1) = _
    rw [Ltmul, map_one, hone, one_smul]
  induction x using TensorProduct.inductionOn with
  | add _ _ hx hy => simp only [add_mul, map_add]; exact hx.add hy
  | tmul a b =>
    induction y using TensorProduct.inductionOn with
    | add _ _ hx hy => simp only [map_add, mul_add]; exact hx.add hy
    | tmul c d =>
      simp only [act_tmul, Algebra.TensorProduct.tmul_mul_tmul, Ltmul, map_mul]
      have he (g : Gp p) : i (g • d) = g • i d := (BdR.smul_cris g d).symm
      simp only [he]
      exact (hπ _ _).smul continuous_const

end OAI.ArithmeticGeometry.Langlands.Lubin
end
end

/-!
## Lines of periods with specified Frobenius and filtration
-/

@[expose] public section
set_option autoImplicit false

noncomputable section
namespace OAI.ArithmeticGeometry.Langlands.Lubin

variable [PeriodRings] {p : ℕ} [Fact p.Prime]

local notation "k" => QpBar p
local notation "S" => Cris p

/-- Frobenius eigenvalue and filtration bound (allowing zero).
No Galois action in the definition. The filtration weight is
given at each evaluation of the coefficient field. -/
structure OnLine (a : k) (w : Gp p → ℤ) (x : S) : Prop where
  frob : phi p x = algebraMap k S a * x
  fil (σ : Gp p) : eval σ x ∈ BdR.fil p (w σ)

/-- Perfect generator: a period with specified inverse filtration. -/
structure Perfect (a : k) (w : Gp p → ℤ) (x : S) : Prop extends OnLine a w x where
  dual : ∃ y, OnLine a⁻¹ (-w) y ∧ x * y = 1


variable {a b : QpBar p} {w z : Gp p → ℤ} {x y : Cris p}

theorem onLine_scalar (c : k) : OnLine 1 0 (algebraMap k S c) where
  frob := by rw [AlgEquiv.commutes, map_one, one_mul]
  fil σ := by rw [eval_algebraMap]; exact BdR.bar_mem_fil _

theorem onLine_one : OnLine 1 0 (1 : S) := map_one (algebraMap k S) ▸ onLine_scalar 1

namespace Perfect

theorem isUnit (h : Perfect a w x) : IsUnit x := by
  obtain ⟨y, _, he⟩ := h.dual
  exact isUnit_iff_exists_inv.mpr ⟨y, he⟩

theorem inverse (h : Perfect a w x) : ∃ y, Perfect a⁻¹ (-w) y ∧ x*y = 1 := by
  obtain ⟨y,hy,e⟩ := h.dual
  refine ⟨y, ⟨hy, x, ?_, (mul_comm ..).trans e⟩, e⟩
  rw [inv_inv, neg_neg]
  exact h.toOnLine

end Perfect

variable [PeriodRingModel]

theorem OnLine.mul (hx : OnLine a w x) (hy : OnLine b z y) :
    OnLine (a*b) (w+z) (x*y) where
  frob := by rw [map_mul, hx.frob, hy.frob, map_mul, mul_mul_mul_comm]
  fil σ := by rw [map_mul]; exact BdR.mul_mem_fil (hx.fil _) (hy.fil _)

theorem OnLine.act_of (hx : OnLine a w x) (g : Gp p) (hg : ∀ σ, w (g⁻¹ * σ) = w σ) :
    OnLine a w (act g x) where
  frob := by rw [phi_act, hx.frob, map_mul, AlgHom.commutes]
  fil σ := by rw [eval_act, ← hg]; exact BdR.smul_mem_fil g (hx.fil _)

theorem OnLine.prod {ι : Type*} {a : ι → k} {w : ι → Gp p → ℤ} {x : ι → S}
    {s : Finset ι} (h : ∀ i ∈ s, OnLine (a i) (w i) (x i)) :
    OnLine (∏ i ∈ s, a i) (∑ i ∈ s, w i) (∏ i ∈ s, x i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using (onLine_one (p := p))
  | @insert i s hi ih =>
    rw [Finset.prod_insert hi, Finset.sum_insert hi, Finset.prod_insert hi]
    exact (h _ (Finset.mem_insert_self ..)).mul
      (ih (fun j hj => h _ (Finset.mem_insert_of_mem hj)))

theorem Perfect.mul (hx : Perfect a w x) (hy : Perfect b z y) :
    Perfect (a*b) (w+z) (x*y) where
  toOnLine := hx.toOnLine.mul hy.toOnLine
  dual := by
    obtain ⟨u,hu,eu⟩ := hx.dual
    obtain ⟨v,hv,ev⟩ := hy.dual
    refine ⟨u*v, ?_, by rw [mul_mul_mul_comm, eu, ev, one_mul]⟩
    rw [mul_inv, neg_add]
    exact hu.mul hv

/-- Perfectness of a product upgrades each factor. -/
theorem OnLine.of_mul (hx : OnLine a w x) (hy : OnLine b z y) (hb : b ≠ 0)
    (h : Perfect (a*b) (w+z) (x*y)) : Perfect a w x where
  toOnLine := hx
  dual := by
    obtain ⟨u,hu,e⟩ := h.dual
    refine ⟨y*u, ?_, by rw [← mul_assoc, e]⟩
    simpa [mul_inv_rev, mul_inv_cancel_left₀ hb, neg_add_rev] using hy.mul hu

omit [PeriodRingModel] in
/-- Check perfectness via filtration of an inverse. -/
theorem OnLine.perfect (hx : OnLine a w x) (ha : a ≠ 0)
    (he : x*y = 1) (hy : ∀ σ, eval σ y ∈ BdR.fil p (-w σ)) :
    Perfect a w x where
  toOnLine := hx
  dual := by
    refine ⟨y, ⟨?_,hy⟩, he⟩
    have he' := congrArg (phi p) he
    rw [map_mul, map_one, hx.frob] at he'
    have : (algebraMap k S a * x) * (algebraMap k S a⁻¹ * y) = 1 := by
      rw [mul_mul_mul_comm, ← map_mul, mul_inv_cancel₀ ha, map_one, one_mul]
      exact he
    exact left_inv_eq_right_inv ((mul_comm ..).trans he') this

theorem perfect_t : Perfect (p : k) 1 (ofCris p (BCris.t p)) := by
  let x := ofCris p (BCris.t p)
  have he σ : eval σ x = BdR.t p := (eval_ofCris ..).trans (BCris.map_t _)
  have hx : OnLine (p : k) 1 x := {
    frob := by
      dsimp only [x]
      rw [phi_ofCris, BCris.phi_t, map_mul, map_natCast, map_natCast]
    fil σ := by rw [he]; simpa using BdR.t_zpow_mem_fil (p := p) 1 }
  obtain ⟨y, hy⟩ := isUnit_iff_exists_inv.mp ((BCris.isUnit_t p).map (ofCris p))
  refine hx.perfect (Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero) hy (fun σ => ?_)
  change x*y = 1 at hy
  apply_fun eval σ at hy
  rw [map_mul, map_one, he] at hy
  rw [← inv_eq_of_mul_eq_one_right hy]
  simpa using BdR.t_zpow_mem_fil (p := p) (-1)

end OAI.ArithmeticGeometry.Langlands.Lubin
end
end

/-!
## Unramified periods with coefficients
-/

@[expose] public section
set_option autoImplicit false

noncomputable section
namespace OAI.ArithmeticGeometry.Langlands.Lubin
open TensorProduct AbsGal

variable [PeriodRings] {p : ℕ} [Fact p.Prime] (U : Lang.Model p)

local notation "k" => QpBar p
local notation "S" => Cris p
local notation "T" => QpBar p ⊗[ℚ_[p]] U.K

/-- Incorporate Lang periods. -/
def ofLang : T →ₐ[k] S := Algebra.TensorProduct.map (.id ..) U.map

theorem act_ofLang (g : Gp p) (x : T) :
    act g (ofLang U x) = ofLang U (Lang.act ℚ_[p] k U.K g x) := by
  induction x with
  | add _ _ hx hy => simp [hx, hy]
  | tmul a b =>
    change a ⊗ₜ (g • U.map b) = a ⊗ₜ[ℚ_[p]] U.map (g • b)
    rw [U.equivariant]

theorem phi_ofLang (x : T) :
    phi p (ofLang U x) = ofLang U (Lang.act ℚ_[p] k U.K (aFrob ℚ_[p]) x) := by
  induction x with
  | add _ _ hx hy => simp [hx, hy]
  | tmul a b =>
    change a ⊗ₜ (BCris.phi p (U.map b)) = a ⊗ₜ[ℚ_[p]] U.map (aFrob ℚ_[p] • b)
    rw [U.phi]

theorem phi_pow_ofLang (n : ℕ) (x : T) :
    (phi p ^ n) (ofLang U x) =
      ofLang U (Lang.act ℚ_[p] k U.K (aFrob ℚ_[p] ^ n) x) := by
  induction n with
  | zero => rw [pow_zero, pow_zero, Lang.act_one_apply]; rfl
  | succ n ih => rw [pow_succ', AlgEquiv.mul_apply, ih, phi_ofLang, pow_succ', Lang.act_mul_apply]

theorem act_ofLang_eq {g h : Gp p} (e : degree ℚ_[p] g = degree ℚ_[p] h)
    (x : T) : act g (ofLang U x) = act h (ofLang U x) := by
  rw [act_ofLang, act_ofLang]
  congr 1
  induction x with
  | add _ _ hx hy => simp [hx, hy]
  | tmul => rw [Lang.act_tmul, Lang.act_tmul, U.smul_eq e]


theorem eval_ofLang (σ : Gp p) (x : T) :
    eval σ (ofLang U x) ∈ BdR.fil p 0 := by
  induction x with
  | add _ _ hx hy => rw [map_add, map_add]; exact add_mem hx hy
  | tmul a b =>
    change eval σ (a ⊗ₜ U.map b) ∈ _
    rw [eval_tmul]
    exact BdR.mem_fil_zero.mpr (mul_mem (BdR.mem_fil_zero.mp (BdR.bar_mem_fil (σ a))) (U.integral b))

theorem OnLine.phi_pow {a : k} {w} {x : S} (hx : OnLine a w x) (n : ℕ) :
    (phi p ^ n) x = algebraMap k S (a^n) * x := by
  induction n with
  | zero => rw [pow_zero, pow_zero, map_one, one_mul]; rfl
  | succ n ih =>
    rw [pow_succ', AlgEquiv.mul_apply, ih, map_mul, AlgEquiv.commutes, hx.frob, ← mul_assoc,
      pow_succ, map_mul]

/-- Scalar periods for units. -/
theorem exists_unram [Lang.HasModels] (a : k) (ha : ‖a‖ = 1) :
    ∃ x, Perfect a 0 x ∧
      ∀ (g : Gp p) (n : ℕ), degree ℚ_[p] g = degree ℚ_[p] (aFrob ℚ_[p] ^ n) →
        act g x = algebraMap k S (a ^ n) * x := by
  obtain ⟨U⟩ := Lang.HasModels.exists_model p
  obtain ⟨x,hx,hφ⟩ := U.scalar a ha
  have hl : OnLine a 0 (ofLang U x) := {
    frob := by
      rw [phi_ofLang, hφ, map_mul]
      exact congrArg (· * ofLang U x) ((ofLang U).commutes a)
    fil σ := eval_ofLang U σ x }
  obtain ⟨y,e⟩ := isUnit_iff_exists_inv.mp hx
  have e' : ofLang U x * ofLang U y = 1 := by rw [← map_mul, e, map_one]
  have ha' : a ≠ 0 := norm_ne_zero_iff.mp (by rw [ha]; exact one_ne_zero)
  refine ⟨_, hl.perfect ha' e' (fun σ => eval_ofLang U σ y), fun g n eg => ?_⟩
  rw [act_ofLang_eq U eg, act_ofLang, ← phi_pow_ofLang, hl.phi_pow]

end OAI.ArithmeticGeometry.Langlands.Lubin
end
end
