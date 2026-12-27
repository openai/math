module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Gaussian
public import Mathlib.LinearAlgebra.Matrix.Kronecker
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Gal
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.PTEulerInertia

/-!
# Independent dihedral extensions by fresh inertia
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Recovery.Model.Sharp

/-! ## Signed permutation matrices in two dimensions -/

section

/-- Symmetries of a square. Action on two basis vectors (indexed by signs):
`eⱼ ↦ sⱼ e_{y*j}`. -/
@[ext] structure D where
  y : ℤˣ
  s : ℤˣ → ℤˣ

namespace D

instance : Mul D := ⟨fun d e ↦ ⟨d.y * e.y, fun j ↦ d.s (e.y * j) * e.s j⟩⟩
instance : One D := ⟨⟨1, 1⟩⟩
instance : Inv D := ⟨fun d ↦ ⟨d.y⁻¹, fun j ↦ (d.s (d.y⁻¹ * j))⁻¹⟩⟩

@[simp] lemma y_mul (d e : D) : (d * e).y = d.y * e.y := rfl
@[simp] lemma y_one : (1 : D).y = 1 := rfl
@[simp] lemma y_inv (d : D) : (d⁻¹).y = d.y⁻¹ := rfl
@[simp] lemma s_mul (d e : D) (j) : (d * e).s j = d.s (e.y*j) * e.s j := rfl
@[simp] lemma s_one (j) : (1 : D).s j = 1 := rfl
@[simp] lemma s_inv (d : D) (j) : (d⁻¹).s j = (d.s (d.y⁻¹*j))⁻¹ := rfl

instance : Group D where
  mul_assoc _ _ _ := by ext <;> simp [mul_assoc]
  one_mul _ := by ext <;> simp
  mul_one _ := by ext <;> simp
  inv_mul_cancel d := by
    exact D.ext (inv_mul_cancel _) (funext fun _ ↦ by
      rw [s_mul, s_inv, inv_mul_cancel_left, inv_mul_cancel, s_one])

instance : Finite D := Finite.of_injective (fun d ↦ (d.y,d.s)) fun _ _ h ↦
  D.ext (congrArg Prod.fst h) (congrArg Prod.snd h)

instance : TopologicalSpace D := ⊥
instance : DiscreteTopology D := ⟨rfl⟩

def x (d : D) : ℤˣ := d.s 1 * d.s (-1)

lemma s_neg (d : D) (j) : d.s (-j) = d.x * d.s j := by
  rcases Int.units_eq_one_or j with rfl|rfl
  · rw [x, mul_right_comm, Int.units_mul_self, one_mul]
  · rw [x, mul_assoc, Int.units_mul_self, mul_one, neg_neg]

def tag : D →ₜ* (ℤˣ × ℤˣ) where
  toFun d := (d.x,d.y)
  map_one' := Prod.ext (one_mul _) rfl
  map_mul' d e := by
    refine Prod.ext (show (d*e).x = d.x * e.x from ?_) rfl
    simp only [x, s_mul, mul_one, mul_neg]
    rcases Int.units_eq_one_or e.y with h|h
    · rw [h,mul_mul_mul_comm]
    · rw [h,neg_neg,mul_mul_mul_comm]
      ac_rfl
  continuous_toFun := continuous_of_discreteTopology

lemma tag_onto : Function.Surjective tag := fun ⟨a,b⟩ ↦ by
  refine ⟨⟨b, fun i ↦ if i = 1 then a else 1⟩, Prod.ext ?_ rfl⟩
  exact mul_one _

def flip : D := ⟨1,fun _ ↦ -1⟩

lemma scalar (d : D) (h : tag d = 1) (j : ℤˣ) : d.s j = d.s 1 := by
  rcases Int.units_eq_one_or j with rfl|rfl
  · rfl
  · have hx : d.x = 1 := congrArg Prod.fst h
    rw [s_neg, hx, one_mul]

lemma square_both (d : D) (h : tag d = (-1,-1)) : d * d = flip := by
  have hx : d.x = -1 := congrArg Prod.fst h
  have hy : d.y = -1 := congrArg Prod.snd h
  refine D.ext (Int.units_mul_self _) (funext fun j ↦ ?_)
  rw [s_mul,hy,neg_one_mul,s_neg,mul_assoc,Int.units_mul_self,mul_one,hx]
  rfl

/-- The two axis tags generate, even using arbitrary lifts. -/
lemma generate (S : Subgroup D)
    (hp : ∃ d ∈ S, tag d = (-1,1)) (hq : ∃ d ∈ S, tag d = (1,-1))
    (d : D) : d ∈ S := by
  obtain ⟨a,ha,ta⟩ := hp
  obtain ⟨b,hb,tb⟩ := hq
  have tab : tag (a*b) = (-1,-1) := by rw [map_mul,ta,tb]; rfl
  have fl : flip ∈ S := by rw [← square_both _ tab]; exact S.mul_mem (S.mul_mem ha hb) (S.mul_mem ha hb)
  have ker (c : D) (h : tag c = 1) : c ∈ S := by
    have hy : c.y = 1 := congrArg Prod.snd h
    rcases Int.units_eq_one_or (c.s 1) with hc|hc
    · have : c = 1 := D.ext hy (funext fun _ ↦ (scalar _ h _).trans hc)
      exact this ▸ S.one_mem
    · have : c = flip := D.ext hy (funext fun _ ↦ (scalar _ h _).trans hc)
      exact this ▸ fl
  obtain ⟨c,hc,tc⟩ : ∃ c ∈ S, tag c = tag d := by
    obtain ⟨x,y⟩ := tag d
    rcases Int.units_eq_one_or x with rfl|rfl <;> rcases Int.units_eq_one_or y with rfl|rfl
    · exact ⟨1,S.one_mem,map_one _⟩
    · exact ⟨_,hb,tb⟩
    · exact ⟨_,ha,ta⟩
    · exact ⟨_,S.mul_mem ha hb,tab⟩
  have k : d / c ∈ S := ker _ (by rw [map_div,tc,div_self'])
  exact (div_mul_cancel d c) ▸ S.mul_mem k hc

open Matrix

def std : D →ₜ* Matrix ℤˣ ℤˣ ℤ where
  toFun d := .of fun i j ↦ if i = d.y * j then (d.s j : ℤ) else 0
  map_one' := by ext; simp [one_apply]
  map_mul' d e := by
    ext
    simp only [mul_apply, of_apply, mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, _root_.ite_true]
    simp [mul_assoc]
  continuous_toFun := continuous_of_discreteTopology

lemma std_apply (d : D) (i j) :
    std d i j = if i = d.y * j then (d.s j : ℤ) else 0 := rfl

lemma std_scalar (d : D) (h : tag d = 1) :
    ∃ u : ℤˣ, std d = (u : ℤ) • (1 : Matrix ℤˣ ℤˣ ℤ) := by
  use d.s 1
  have hy : d.y = 1 := congrArg Prod.snd h
  ext i j
  rw [std_apply, scalar _ h j, hy]
  simp [one_apply]

lemma std_anti (d : D) (h : tag d ≠ 1) :
    ∃ c, std c * std d = -(std d * std c) := by
  suffices ∃ c : D, ∀ j, (c*d).s j = -(d*c).s j by
    obtain ⟨c,hc⟩ := this
    use c
    rw [← map_mul, ← map_mul]
    ext i j
    rw [neg_apply,std_apply,std_apply,hc,y_mul,y_mul,mul_comm c.y]
    split <;> simp
  rcases Int.units_eq_one_or d.y with hy|hy
  · have hx : d.x = -1 := (Int.units_eq_one_or d.x).resolve_left fun e ↦ h (Prod.ext e hy)
    exact ⟨⟨-1,1⟩, fun j ↦ by simp [s_neg,hx]⟩
  · exact ⟨⟨1,id⟩, fun j ↦ by simp [hy,mul_comm]⟩

end D

end

/-! ## Swap and sign of nested radicals -/

section

abbrev Ω := AlgebraicClosure ℚ
abbrev G := GalAbs ℚ

structure Roots (b : ℤ) where
  hb : b ≠ 0
  hn : 1 - b ≠ 0
  t : Ω
  sq : t ^ 2 = ↑(1 - b)
  a : ℤˣ → Ω
  sq_a (j) : a j ^ 2 = 1 + j • t

namespace Roots

theorem exists_roots (b : ℤ) (hb : b ≠ 0) (hn : 1 - b ≠ 0) : Nonempty (Roots b) := by
  obtain ⟨t,h⟩ := IsAlgClosed.exists_pow_nat_eq (↑(1 - b) : Ω) (by decide : 0 < 2)
  choose a ha using fun j : ℤˣ ↦ IsAlgClosed.exists_pow_nat_eq (1 + j • t) (by decide : 0 < 2)
  exact ⟨⟨hb,hn,t,h,a,ha⟩⟩

variable {b : ℤ} (R : Roots b)

lemma nz : R.t ≠ 0 := by
  exact pow_ne_zero_iff (by decide : 2 ≠ 0) |>.mp (R.sq.trans_ne (by exact_mod_cast R.hn))

lemma prod_sq : (R.a 1 * R.a (-1))^2 = ↑b := by
  rw [mul_pow,sq_a,sq_a]
  simp
  have := R.sq
  push_cast at this
  linear_combination -this

lemma nz_a (j) : R.a j ≠ 0 := by
  have h : R.a 1 * R.a (-1) ≠ 0 :=
    (pow_ne_zero_iff (by decide : 2 ≠ 0)).mp (R.prod_sq.trans_ne (by exact_mod_cast R.hb))
  rcases Int.units_eq_one_or j with rfl|rfl
  · exact left_ne_zero_of_mul h
  · exact right_ne_zero_of_mul h

def Moves (g : G) (d : D) : Prop :=
  g R.t = d.y • R.t ∧ ∀ j, g (R.a j) = d.s j • R.a (d.y * j)

lemma moves_mul (g h : G) (d e : D) (hg : R.Moves g d) (hh : R.Moves h e) :
    R.Moves (g*h) (d*e) := by
  constructor
  · simp only [AlgEquiv.mul_apply, hh.1, D.y_mul]
    rw [mul_comm, mul_smul]
    simp [hg.1]
  · intro j
    simp only [AlgEquiv.mul_apply,hh.2,D.s_mul,D.y_mul]
    rw [mul_comm _ (e.s j), mul_smul, mul_assoc]
    simp [hg.2]

lemma pm_of_sq {x y : Ω} (h : x^2 = y^2) : ∃ j : ℤˣ, x = j • y := by
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp h with rfl|rfl
  · exact ⟨1,by simp⟩
  · exact ⟨-1,by simp⟩

lemma exists_moves (g : G) : ∃ d, R.Moves g d := by
  have h : (g R.t)^2 = R.t^2 := by rw [← map_pow,sq,map_intCast]
  obtain ⟨y, hy⟩ := pm_of_sq h
  have h' (j : ℤˣ) : g (R.a j) ^ 2 = R.a (y*j)^2 := by
    rw [← map_pow, sq_a, sq_a, mul_comm, mul_smul]
    simp [hy]
  choose s hs using fun j ↦ pm_of_sq (h' j)
  exact ⟨⟨y,s⟩,hy,hs⟩

lemma sign_inj {x : Ω} (hx : x ≠ 0) {i j : ℤˣ} (e : i • x = j • x) : i = j := by
  rwa [Units.smul_def, Units.smul_def, zsmul_eq_mul, zsmul_eq_mul,
    mul_left_inj' hx, Int.cast_inj, Units.val_inj] at e

lemma unique {g : G} {d e : D} (hd : R.Moves g d) (he : R.Moves g e) : d = e := by
  have h := sign_inj R.nz (hd.1.symm.trans he.1)
  refine D.ext h (funext fun j ↦ sign_inj (R.nz_a (d.y*j)) ?_)
  rw [← hd.2, h, he.2]

open Filter Topology

lemma fix (x : Ω) : ∀ᶠ g : G in 𝓝 1, g x = x := by
  exact (stabilizer_isOpen_of_isIntegral x).mem_nhds rfl

def gal : G →* D where
  toFun g := (R.exists_moves g).choose
  map_one' := R.unique (R.exists_moves 1).choose_spec (by simp [Moves])
  map_mul' g h := R.unique (R.exists_moves _).choose_spec
    (R.moves_mul _ _ _ _ (R.exists_moves g).choose_spec (R.exists_moves h).choose_spec)

def action : G →ₜ* D := ⟨R.gal, continuous_of_continuousAt_one R.gal (by
  rw [ContinuousAt, map_one, nhds_discrete D, tendsto_pure]
  filter_upwards [fix R.t,eventually_all.2 (fun j ↦ fix (R.a j))] with g ht ha
  exact R.unique (R.exists_moves g).choose_spec (by simp [Moves,ht,ha]))⟩

lemma action_y (g : G) : g R.t = (R.action g).y • R.t :=
  (R.exists_moves g).choose_spec.1

lemma action_x (g : G) :
    g (R.a 1 * R.a (-1)) = (R.action g).x • (R.a 1 * R.a (-1)) := by
  have h : R.Moves g (R.action g) := (R.exists_moves g).choose_spec
  rw [map_mul,h.2,h.2,mul_one,mul_neg,mul_one,D.x,mul_smul]
  rw [smul_mul_assoc,mul_smul_comm]
  rcases Int.units_eq_one_or (R.action g).y with t|t
  · rw [t]
  · rw [t,neg_neg,mul_comm]

end Roots

end

/-! ## Two inertia tests and fresh square symmetries -/

section

open Common
open Nat (Primes)
open scoped LocalNorm

section Inertia

variable (p : Primes)

private lemma norm_sq {x : Ω} {a : ℤ} (h : x^2 = ↑a) :
    ‖(ratPlace p).prolong x‖^2 = ‖(a : ℚ_[p])‖ := by
  rw [← norm_pow, ← map_pow,h,map_intCast]
  rw [← map_intCast (algebraMap (ratPlace p).Completion (AlgebraicClosure (ratPlace p).Completion)),norm_algebraMap']

private lemma exists_inertia {x : Ω} {a : ℤ} (h : x^2 = ↑a)
    (ha : ‖(a : ℚ_[p])‖ = ‖(p.val : ℚ_[p])‖) :
    ∃ g ∈ (ratPlace p).inertia, g x ≠ x := by
  by_contra! bad
  obtain ⟨y,hy⟩ := exists_norm_inertia ((ratPlace p).prolong x)
    (fun σ hσ ↦ by rw [← FPlace.loc_apply, bad ((ratPlace p).loc σ) ⟨σ,hσ,rfl⟩])
  have eqn : ‖(y : ℚ_[p])^2‖ = ‖(p.val : ℚ_[p])‖ := by
    rw [norm_pow,← hy,norm_sq p h,ha]
  have hp : (p.val : ℚ_[p]) ≠ 0 := by exact_mod_cast p.prop.ne_zero
  have ne : (y : ℚ_[p])^2 ≠ 0 := norm_ne_zero_iff.mp (eqn.trans_ne (norm_ne_zero_iff.mpr hp))
  have big : (1 : ℝ) < p.val := by exact_mod_cast p.prop.one_lt
  rw [Padic.norm_eq_zpow_neg_valuation hp,Padic.valuation_p,
    Padic.norm_eq_zpow_neg_valuation ne,Padic.valuation_pow,
    zpow_right_inj₀ (by linarith) big.ne'] at eqn
  omega

private lemma fixes (odd : p.val ≠ 2) {x : Ω} {a : ℤ} (h : x^2 = ↑a)
    (ha : ‖(a : ℚ_[p])‖ = 1) (g) (hg : g ∈ (ratPlace p).inertia) : g x = x := by
  have e : g x ^ 2 = x ^ 2 := by rw [← map_pow,h,map_intCast]
  refine (sq_eq_sq_iff_eq_or_eq_neg.mp e).resolve_right fun bad ↦ ?_
  obtain ⟨σ,hσ,rfl⟩ := hg
  change (ratPlace p).loc σ x = -x at bad
  have u : ‖(ratPlace p).prolong x‖ = 1 :=
    (pow_eq_one_iff_of_nonneg (norm_nonneg _) (by decide : 2 ≠ 0)).mp ((norm_sq p h).trans ha)
  have t := hσ _ u.le
  have two : ‖(2 : AlgebraicClosure (ratPlace p).Completion)‖ = 1 := by
    rw [← map_ofNat (algebraMap (ratPlace p).Completion (AlgebraicClosure _)), norm_algebraMap']
    exact_mod_cast (Padic.norm_natCast_eq_one_iff.mpr
      ((Nat.coprime_primes p.prop Nat.prime_two).mpr odd))
  rw [← FPlace.loc_apply,bad,map_neg, ← neg_add', ← two_mul,norm_neg,norm_mul,two,u,one_mul] at t
  exact (lt_irrefl _ t).elim

end Inertia

private def Hits (p : Primes) (b : ℤ) : Prop := ‖(b : ℚ_[p])‖ = ‖(p.val : ℚ_[p])‖

private lemma Hits.unit {p : Primes} {b : ℤ} (h : Hits p b) :
    ‖(↑(1-b) : ℚ_[p])‖ = 1 := by
  conv_rhs => rw [← norm_one (α := ℚ_[p])]
  apply Padic.norm_eq_of_norm_sub_lt_right
  rw [Int.cast_sub, Int.cast_one, sub_sub_cancel_left, norm_neg, h, norm_one]
  exact Padic.norm_p_lt_one

private lemma Hits.nz {p : Primes} {b : ℤ} (h : Hits p b) : b ≠ 0 := by
  rintro rfl
  have e : (p.val : ℚ_[p]) = 0 := norm_eq_zero.mp (h.symm.trans (by simp))
  exact p.prop.ne_zero (by exact_mod_cast e)

private lemma hit (p : Primes) (z : ℤ) : Hits p (p.val + p.val ^ 2 * z) := by
  apply Padic.norm_eq_of_norm_sub_lt_right
  push_cast
  rw [add_sub_cancel_left,norm_mul,norm_pow]
  have hp : (p.val : ℚ_[p]) ≠ 0 := by exact_mod_cast p.prop.ne_zero
  refine lt_of_le_of_lt (mul_le_of_le_one_right (sq_nonneg _) (Padic.norm_int_le_one _)) ?_
  rw [sq]
  exact mul_lt_of_lt_one_right (norm_pos_iff.mpr hp) Padic.norm_p_lt_one

private lemma crt (p q : Primes) (h : p ≠ q) : ∃ b : ℤ, Hits p b ∧ Hits q (1 - b) := by
  have hpq := ((Nat.coprime_primes p.prop q.prop).mpr (Subtype.val_injective.ne h)).isCoprime
  obtain ⟨u,v,hb⟩ := hpq.pow (m := 2) (n := 2)
  let t : ℤ := 1 - p.val - q.val
  refine ⟨_,hit p (u*t),?_⟩
  convert hit q (v*t) using 1
  dsimp [t]
  linear_combination ((q.val : ℤ) - 1 + p.val) * hb

open Filter

variable {F : Type} [Group F] [TopologicalSpace F] [DiscreteTopology F]

omit [DiscreteTopology F] in
private lemma joint (u : G →ₜ* F) (hu : Function.Surjective u)
    (v : G →ₜ* D) (h : u.ker.map v.toMonoidHom = ⊤) :
    Function.Surjective (u.prod v) := by
  rintro ⟨f,d⟩
  obtain ⟨g,rfl⟩ := hu f
  obtain ⟨k,(hk : u k = 1),(e : v k = _)⟩ : d / v g ∈ u.ker.map v.toMonoidHom := h ▸ Subgroup.mem_top _
  exact ⟨k*g,Prod.ext (show u (k*g) = _ by rw [map_mul,hk,one_mul])
    (show v (k*g) = _ by rw [map_mul,e,div_mul_cancel])⟩

theorem step (u : G →ₜ* F) (hu : Function.Surjective u) :
    ∃ v : G →ₜ* D, Function.Surjective (u.prod v) := by
  have ev : ∀ᶠ p : Primes in cofinite, p.val ≠ 2 ∧ (ratPlace p).inertia ≤ u.ker :=
    .and ((eventually_cofinite_ne (⟨2,Nat.prime_two⟩ : Primes)).mono fun _ h ↦
      Subtype.val_injective.ne h)
      (FPlace.eventually_inertia_le (k := ℚ) (H := u.ker)
        (u.continuous.isOpen_preimage _ (isOpen_discrete {1})))
  obtain ⟨p,op,up⟩ := ev.exists
  obtain ⟨q,⟨oq,uq⟩,ne⟩ := (ev.and (eventually_cofinite_ne p)).exists
  obtain ⟨b,hp,hq⟩ := crt p q ne.symm
  obtain ⟨R⟩ := Roots.exists_roots _ hp.nz hq.nz
  refine ⟨R.action, joint u hu _ (top_unique fun d _ ↦ D.generate _ ?_ ?_ d)⟩
  · obtain ⟨g,hg,k⟩ := exists_inertia p R.prod_sq hp
    have x : (R.action g).x ≠ 1 := fun e ↦ k (by rw [R.action_x,e,one_smul])
    refine ⟨_, ⟨g, up hg, rfl⟩,Prod.ext ((Int.units_eq_one_or _).resolve_left x)
      (Roots.sign_inj R.nz ?_)⟩
    exact (R.action_y g).symm.trans ((fixes p op R.sq hp.unit g hg).trans (one_smul _ _).symm)
  · obtain ⟨g,hg,k⟩ := exists_inertia q R.sq hq
    have y : (R.action g).y ≠ 1 := fun e ↦ k (by rw [R.action_y,e,one_smul])
    have nz := mul_ne_zero (R.nz_a 1) (R.nz_a (-1))
    refine ⟨_, ⟨g, uq hg, rfl⟩,Prod.ext (Roots.sign_inj nz ?_)
      ((Int.units_eq_one_or _).resolve_left y)⟩
    have ub := hq.unit
    rw [sub_sub_cancel] at ub
    exact (R.action_x g).symm.trans ((fixes q oq R.prod_sq ub g hg).trans (one_smul _ _).symm)

end

/-! ## Towers of square extensions and tensor representations -/

section

open Common Function Matrix

def kappa : G →ₜ* ℤˣ := ⟨gaussChar,gaussChar_continuous⟩

/-- `m` square extensions, collected into one quotient `F`; `A` its
quotient of swaps/sign-products. Independent together with the two
quadratic characters. -/
structure Pack (m : ℕ) where
  F : Type
  [group : Group F]
  [top : TopologicalSpace F]
  [disc : DiscreteTopology F]
  A : Type
  [comm : CommGroup A]
  [topA : TopologicalSpace A]
  [discA : DiscreteTopology A]
  size : Nat.card A = 4 ^ m
  I : Type
  [fin : Fintype I]
  [dec : DecidableEq I]
  card : Fintype.card I = 2 ^ m
  psi : G →ₜ* ℤˣ
  f : G →ₜ* F
  onto : Surjective ((kappa.prod psi).prod f)
  tag : F →ₜ* A
  full : Surjective tag
  rep : F →ₜ* Matrix I I ℤ
  scalar (x) : tag x = 1 → ∃ u : ℤˣ, rep x = (u : ℤ) • (1 : Matrix I I ℤ)
  anti (x) : tag x ≠ 1 → ∃ y, rep y * rep x = -(rep x * rep y)

namespace Pack

attribute [instance] group top disc comm topA discA fin dec

theorem base : Nonempty (Pack 0) := by
  obtain ⟨v,hv⟩ := step kappa gaussChar_surjective
  let psi := (ContinuousMonoidHom.fst _ _).comp (D.tag.comp v)
  exact ⟨{
    F := Unit, A := Unit, I := Unit
    size := by simp, card := by simp
    psi := psi, f := 1
    onto := by
      rintro ⟨⟨a,b⟩,_⟩
      obtain ⟨d,hd⟩ := D.tag_onto (b,1)
      obtain ⟨g,hg⟩ := hv (a,d)
      have h : v g = d := congrArg Prod.snd hg
      have e : psi g = b := by
        change (D.tag (v g)).1 = b
        rw [h,hd]
      exact ⟨g,Prod.ext (Prod.ext (show kappa g = a from congrArg Prod.fst hg) e) (Subsingleton.elim ..)⟩
    tag := 1, full := fun _ ↦ ⟨(),rfl⟩
    rep := 1
    scalar := by intros; exact ⟨1,(one_smul ℤ _).symm⟩
    anti := fun _ h ↦ False.elim (h rfl)
  }⟩

open scoped Kronecker

variable {m : ℕ} (P : Pack m)

def tensor : P.F × D →ₜ* Matrix (P.I × ℤˣ) (P.I × ℤˣ) ℤ where
  toFun x := P.rep x.1 ⊗ₖ D.std x.2
  map_one' := by simp
  map_mul' x y := by simp [mul_kronecker_mul]
  continuous_toFun := continuous_of_discreteTopology

lemma tensor_pair (x) (d) : P.tensor (x,d) = P.rep x ⊗ₖ D.std d := rfl

include P in
lemma succ : Nonempty (Pack (m+1)) := by
  obtain ⟨v,hv⟩ := step _ P.onto
  have two : Fintype.card ℤˣ = 2 := by decide
  exact ⟨{
    F := P.F × D, A := P.A × (ℤˣ × ℤˣ), I := P.I × ℤˣ
    size := by rw [Nat.card_prod,P.size,Nat.card_prod,Nat.card_eq_fintype_card,two,pow_succ]
    card := by rw [Fintype.card_prod,P.card,two,pow_succ]
    psi := P.psi
    f := P.f.prod v
    onto := by
      rintro ⟨z,x,d⟩
      obtain ⟨g,hg⟩ := hv ((z,x),d)
      exact ⟨g,congrArg (Equiv.prodAssoc ..) hg⟩
    tag := P.tag.prodMap D.tag
    full := P.full.prodMap D.tag_onto
    rep := P.tensor
    scalar := by
      rintro ⟨x,d⟩ h
      obtain ⟨a,ha⟩ := P.scalar x (congrArg Prod.fst h)
      obtain ⟨b,hb⟩ := D.std_scalar d (congrArg Prod.snd h)
      exact ⟨a*b, by rw [tensor_pair,ha,hb,smul_kronecker,kronecker_smul,one_kronecker_one,
        Units.val_mul,mul_smul]⟩
    anti := by
      rintro ⟨x,d⟩ h
      by_cases hx : P.tag x = 1
      · obtain ⟨c,hc⟩ := D.std_anti d fun e ↦ h (Prod.ext hx e)
        use (1,c)
        rw [tensor_pair,tensor_pair,map_one, ← mul_kronecker_mul, ← mul_kronecker_mul,
          one_mul,mul_one,hc]
        ext; simp
      · obtain ⟨y,hy⟩ := P.anti x hx
        use (y,1)
        rw [tensor_pair,tensor_pair,map_one, ← mul_kronecker_mul, ← mul_kronecker_mul,
          one_mul,mul_one,hy]
        ext; simp
  }⟩

theorem nonempty (m : ℕ) : Nonempty (Pack m) := by
  induction m with
  | zero => exact base
  | succ m ih => exact ih.some.succ

end Pack

end

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Recovery.Model.Sharp
