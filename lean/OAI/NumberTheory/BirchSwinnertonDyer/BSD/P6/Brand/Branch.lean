module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Brand.Tame

/-!
# Cyclotomic branches

Branch index = power on tame units. Character sends the chosen generator
to `1+X`. At 2 tame units = {±1}.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Brand
open Multiplicative PowerSeries
open scoped PowerSeries.WithPiTopology

variable (p : Nat.Primes)

abbrev Branch := ZMod (period p)

variable {p} (τ : Branch p)

def turn : Δ p →* ℤ_[p.val]ˣ where
  toFun x := teich p x ^ τ.val
  map_one' := by simp
  map_mul' x y := by rw [map_mul, mul_pow]

lemma turn_apply (x) : turn τ x = teich p x ^ τ.val := rfl

@[simp] lemma turn_int (k : ℤ) (x : Δ p) :
    turn (k : Branch p) x = teich p x ^ k := by
  rw [turn_apply,← zpow_natCast,zpow_eq_zpow_iff_modEq]
  apply Int.ModEq.of_dvd (Int.natCast_dvd_natCast.mpr
    (orderOf_dvd_iff_pow_eq_one.mpr (teich_period p x)))
  rw [← ZMod.intCast_eq_intCast_iff,Int.cast_natCast,ZMod.natCast_zmod_val]

@[simp] lemma turn_nat (k : ℕ) (x : Δ p) :
    turn (k : Branch p) x = teich p x ^ k := by
  simpa only [Int.cast_natCast,zpow_natCast] using turn_int (k:ℤ) x

lemma turn_add (σ : Branch p) (x : Δ p) :
    turn (τ+σ) x = turn τ x * turn σ x := by
  have h := turn_nat (τ.val + σ.val) x
  rw [Nat.cast_add,ZMod.natCast_zmod_val,ZMod.natCast_zmod_val,pow_add] at h
  exact h

def sign : ℤ := (-1) ^ τ.val

lemma sign_cases : sign τ = 1 ∨ sign τ = -1 := by
  rcases Nat.even_or_odd τ.val with h|h
  · exact .inl h.neg_one_pow
  · exact .inr h.neg_one_pow

lemma sign_sq : sign τ ^ 2 = 1 := by
  rcases sign_cases τ with h|h <;> rw [h] <;> decide

@[simp] lemma turn_neg_val :
    (turn τ (-1)).val = sign τ := by
  simp [turn_apply,sign]

lemma sign_nat (p : Nat.Primes) (k : ℕ) : sign (k : Branch p) = (-1)^k := by
  have h := turn_neg_val (k : Branch p)
  rw [turn_nat, teich_neg,Units.val_pow_eq_pow_val] at h
  exact Int.cast_injective (α:=ℤ_[p.val]) (by push_cast; exact h.symm)

def char : ℤ_[p.val]ˣ →* (Λ p)ˣ :=
  ((Units.map C.toMonoidHom).comp ((turn τ).comp (reduce p))) *
    ((groupLike p).comp (index p))

lemma val_char (x) :
    (char τ x).val = C (turn τ (reduce p x)).val * (groupLike p (index p x)).val :=
  rfl

@[simp] lemma char_teich (x) :
    (char τ (teich p x)).val = C (turn τ x).val := by simp [val_char]

@[simp] lemma char_principal (x) :
    char τ (principal p x) = groupLike p x :=
  Units.ext (by simp [val_char])

@[simp] lemma char_γ : (char τ (γ p)).val = 1+X := by simp [val_char]

@[simp] lemma char_neg : (char τ (-1)).val = sign τ := by
  rw [← teich_neg p,char_teich,turn_neg_val,map_intCast]

lemma continuous_char : Continuous (char τ) :=
  ((Units.continuous_map (f:=C.toMonoidHom) PowerSeries.WithPiTopology.continuous_C).comp
    ((continuous_of_discreteTopology (f:=turn τ)).comp (continuous_ρ p _))).mul
    ((continuous_groupLike p).comp (continuous_index p))

@[simp] lemma char_constant (x) :
    constantCoeff (char τ x).val = (turn τ (reduce p x)).val := by simp [val_char]

variable {R : Type*} [CommRing R]

lemma char_mod {j} (f : Λ p →+* R) (k : f (1+X) ^ (p.val ^ j) = 1)
    {x y} (h : ρ p (rad p+j) x = ρ p (rad p+j) y) :
    f (char τ x).val = f (char τ y).val := by
  obtain ⟨u,v⟩ := (ρ_iff ..).mp h
  rw [val_char,val_char,u,map_mul,map_mul]
  congr 1
  exact groupLike_mod p f v k

lemma principal_eval {j} (f : Λ p →+* R) (k : f (1+X) ^ (p.val ^ j) = 1) (x) :
    f (char τ (principal p x)).val = f (1+X) ^ (red p j x.toAdd).val := by
  rw [char_principal]
  exact groupLike_eval p f k x.toAdd

variable (p)

lemma principal_small (x) :
    red p 1 ((principal p x).val-1) = 0 := by
  have h : ρ p 1 (principal p x) = ρ p 1 1 :=
    ρ_mono p (rad_pos p) ((reduce_principal p x).trans (map_one _).symm)
  rw [map_sub,sub_eq_zero]
  exact congrArg Units.val h

def point (x : ℤ_[p.val]) : Λ p →+* ℤ_[p.val] :=
  near p (principal_small p (ofAdd x))

lemma point_continuous (x) : Continuous (point p x) := continuous_near p _

@[simp] lemma point_C (x a) : point p x (C a) = a := near_C ..
@[simp] lemma point_X (x) : point p x X = (principal p (ofAdd x)).val - 1 := near_X ..

lemma point_one_add_X (x) : point p x (1+X) = (principal p (ofAdd x)).val := by
  rw [map_add,map_one,point_X]
  abel

lemma point_groupLike (x y : ℤ_[p.val]) :
    point p x (groupLike p (ofAdd y)).val = (principal p (ofAdd (y*x))).val := by
  induction y using PadicInt.denseRange_natCast.induction_on with
  | hp =>
    have c : Continuous fun y : ℤ_[p.val] => ofAdd (y*x) :=
      (show Continuous (· * x) by fun_prop)
    exact isClosed_eq ((point_continuous p x).comp
      (Units.continuous_iff.mp (continuous_groupLike p)).1)
      ((Units.continuous_iff.mp (continuous_principal p)).1.comp c)
  | ih n =>
    rw [groupLike_nat,map_pow,point_one_add_X,← nsmul_eq_mul,
      ofAdd_nsmul,map_pow,Units.val_pow_eq_pow_val]

variable {p}
lemma lambda_ext [TopologicalSpace R] [T2Space R] {f g : Λ p →+* R}
    (hf : Continuous f) (hg : Continuous g) (e : f X = g X) :
    f = g := by
  have c (a) : f (C a) = g (C a) := by
    induction a using PadicInt.denseRange_natCast.induction_on with
    | hp =>
      exact isClosed_eq (hf.comp PowerSeries.WithPiTopology.continuous_C)
        (hg.comp PowerSeries.WithPiTopology.continuous_C)
    | ih n => simp
  refine RingHom.ext fun x => ?_
  refine (PowerSeries.WithPiTopology.denseRange_toPowerSeries _).induction_on x
    (isClosed_eq hf hg) (fun h => ?_)
  induction h using Polynomial.induction_on' with
  | add x y u v => rw [Polynomial.coe_add,map_add,map_add,u,v]
  | monomial n a =>
    simp only [← Polynomial.C_mul_X_pow_eq_monomial, Polynomial.coe_mul,
      Polynomial.coe_C,Polynomial.coe_pow,Polynomial.coe_X,map_mul,map_pow,c,e]

variable (p)

lemma point_red {i x y} (h : red p i x = red p i y) (f) :
    red p i (point p x f) = red p i (point p y f) := by
  suffices (red p i).comp (point p x) = (red p i).comp (point p y) from
    DFunLike.congr_fun this f
  refine lambda_ext ((continuous_red ..).comp (point_continuous ..))
    ((continuous_red ..).comp (point_continuous ..)) ?_
  rw [RingHom.comp_apply,RingHom.comp_apply,point_X,point_X,map_sub,map_sub]
  congr 1
  exact congrArg Units.val (ρ_mono p (Nat.le_add_left ..)
    ((ρ_principal_iff p ..).mpr h))

lemma continuous_point (f) : Continuous (fun x => point p x f) := by
  refine continuous_iff_continuousAt.mpr (fun x => ?_)
  refine (red_basis p _).tendsto_right_iff.mpr (fun i _ => ?_)
  filter_upwards [(red_basis p x).mem_of_mem (i:=i) trivial] with y h
  exact point_red p h _

def weight (k : ℤ) : Λ p →+* ℤ_[p.val] := point p k

lemma continuous_weight (k) : Continuous (weight p k) := point_continuous ..

@[simp] lemma weight_C (k a) : weight p k (C a) = a := point_C ..

lemma principal_int (k : ℤ) :
    principal p (ofAdd (k : ℤ_[p.val])) = γ p ^ k := by
  rw [← principal_one,← map_zpow]
  simp [← ofAdd_zsmul]

@[simp] lemma weight_X (k) : weight p k X = (γ p ^ k).val - 1 := by
  rw [weight,point_X,principal_int]

lemma weight_groupLike (k : ℤ) (x) :
    weight p k (groupLike p x).val = (principal p x ^ k).val := by
  refine (point_groupLike p k x.toAdd).trans ?_
  rw [mul_comm,← zsmul_eq_mul,ofAdd_zsmul,map_zpow]
  rfl

lemma weight_char (k : ℤ) (x) :
    weight p k (char (k : Branch p) x).val = (x ^ k).val := by
  rw [val_char,map_mul,weight_C,turn_int,weight_groupLike,← Units.val_mul,
    ← mul_zpow,multiply]

lemma weight_zero : weight p 0 = constantCoeff := by
  refine lambda_ext (continuous_weight ..)
    (PowerSeries.WithPiTopology.continuous_constantCoeff _) ?_
  simp

lemma turn_injective : Function.Injective (turn (p:=p)) := by
  obtain ⟨z,hz⟩ := (isCyclic_iff_exists_orderOf_eq_natCard (α:=Δ p)).mp inferInstance
  intro τ σ e
  have h := DFunLike.congr_fun e z
  rw [turn_apply,turn_apply,pow_eq_pow_iff_modEq,
    orderOf_injective _ (teich_inj p),hz,card_Δ] at h
  exact ZMod.val_injective _ (h.eq_of_lt_of_lt (ZMod.val_lt _) (ZMod.val_lt _))

lemma signed_unique_two (h : p.val = 2) {τ σ : Branch p}
    (e : sign τ = sign σ) : τ = σ := by
  refine turn_injective p (MonoidHom.ext fun x => ?_)
  rcases Δ_two p h x with rfl|rfl
  · simp
  exact Units.ext (by rw [turn_neg_val,turn_neg_val,e])

lemma signed_sep {τ σ : Branch p} (e : sign τ = sign σ) (ne : τ ≠ σ) :
    ∃ x, IsUnit ((turn τ x).val - (turn σ x).val) := by
  have hp : p.val ≠ 2 := fun h => ne (signed_unique_two p h e)
  by_contra! m
  apply ne
  refine turn_injective p (MonoidHom.ext fun x => ?_)
  have q : red p (rad p) ((turn τ x).val - (turn σ x).val) = 0 := by
    by_contra h
    have : Fact (p.val ^ rad p).Prime := ⟨by simpa [rad,hp] using p.prop⟩
    exact m x ((unit_red p (rad_pos p).ne' _).mp (isUnit_iff_ne_zero.mpr h))
  rw [map_sub,sub_eq_zero] at q
  exact tors_unique p (period_pos p).ne' (Units.ext q)
    (by rw [← map_pow,← map_pow,order_dvd,map_one,map_one])

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Brand
