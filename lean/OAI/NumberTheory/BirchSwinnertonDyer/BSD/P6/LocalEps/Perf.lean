module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.LocalEps.Band
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.LocalEps.Stock.Complete

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.LocalEps

open Common.Hodge

variable {p : Nat.Primes}


theorem model_exists (p : Nat.Primes) : Nonempty (BModel p) := by
  exact Stock.Fill.exists_model p

@[no_expose] def perfModel (p : Nat.Primes) : BModel p := Classical.choice (model_exists p)

/-- Perfect period ring on a closed band. -/
abbrev B (p : Nat.Primes) (J : Band) := (perfModel p).B J

namespace B

variable {I J K : Band}

def T (J : Band) : Tilt p →*₀ B p J := (perfModel p).T J

def W (J : Band) : AInf p →+* B p J := (perfModel p).W J

def res (h : J ≤ I) : B p I →ₐ[ℚ_[p]] B p J := (perfModel p).res h

def phi (h : J.shift p ≤ I) : B p I →ₐ[ℚ_[p]] B p J := (perfModel p).phi h

lemma W_bound (J : Band) (x : AInf p) : ‖W J x‖ ≤ 1 :=
  (perfModel p).W_bound ..

lemma W_teich (J : Band) (x : TiltInt p) : W J (AInf.teich x) = T J x.val :=
  (perfModel p).W_teich ..

lemma gal_T (J : Band) (g : Gp p) (x : Tilt p) : g • T J x = T J (g • x) :=
  (perfModel p).gal_T ..

lemma dense (p : Nat.Primes) (J : Band) :
    Dense (Submodule.span ℚ_[p] (Set.range (T (p:=p) J)) : Set (B p J)) :=
  (perfModel p).dense J

lemma res_T (h : J ≤ I) (x : Tilt p) : res h (T I x) = T J x :=
  (perfModel p).res_T ..

lemma phi_T (h : J.shift p ≤ I) (x) : phi h (T I x) = T J (x ^ p.val) :=
  (perfModel p).phi_T ..

lemma norm_res (h : J ≤ I) (x : B p I) : ‖res h x‖ ≤ ‖x‖ :=
  (perfModel p).norm_res ..

lemma norm_phi (h : J.shift p ≤ I) (x) : ‖phi h x‖ = ‖res h x‖ :=
  (perfModel p).norm_phi ..

lemma norm_boundary (x : B p J) :
    ‖x‖ = max ‖res J.pt_lo x‖ ‖res J.pt_hi x‖ :=
  (perfModel p).norm_boundary ..

lemma norm_point (s : Rad) (S : Finset ℤ) (x : ℤ → Tilt p) :
    ‖∑ n ∈ S, ((p.val:ℚ_[p]) ^ n) • T (Band.pt s) (x n)‖₊ =
      S.sup fun n => ‖(p.val:ℚ_[p]) ^ n‖₊ * ‖x n‖₊ ^ s.val :=
  (perfModel p).norm_point ..

@[fun_prop]
lemma continuous_res (h : J ≤ I) : Continuous (res (p:=p) h) :=
  (res h).toLinearMap.mkContinuous 1 (by simpa using norm_res (p:=p) h) |>.continuous

@[fun_prop]
lemma continuous_phi (h : J.shift p ≤ I) : Continuous (phi h) :=
  (phi h).toLinearMap.mkContinuous 1
    (fun x => by rw [one_mul]; change ‖phi h x‖ ≤ ‖x‖; rw [norm_phi]; apply norm_res) |>.continuous

lemma induction (x : B p J) {P : B p J → Prop}
    (T : ∀ a, P (T J a))
    (add : ∀ x y, P x → P y → P (x+y))
    (smul : ∀ (c : ℚ_[p]) x, P x → P (c • x))
    (closed : IsClosed {x | P x}) : P x := by
  refine closure_minimal ?_ closed (dense p J x)
  intro x hx
  exact Submodule.span_induction (p := fun x _ => P x)
    (by rintro _ ⟨x,rfl⟩; exact T x) (by simpa using T 0)
    (fun _ _ _ _ => add _ _) (fun _ _ _ => smul _ _) hx

@[simp]
lemma res_refl (x : B p I) : res le_rfl x = x := by
  induction x using induction with
  | T => simp only [res_T]
  | add => simp_all only [map_add]
  | smul => simp_all only [map_smul]
  | closed => exact isClosed_eq (by fun_prop) (by fun_prop)

lemma res_res (h : J ≤ I) (k : K ≤ J) (x : B p I) : res k (res h x) = res (k.trans h) x := by
  induction x using induction with
  | T => simp only [res_T]
  | add => simp_all only [map_add]
  | smul => simp_all only [map_smul]
  | closed => exact isClosed_eq (by fun_prop) (by fun_prop)

lemma res_phi (h : J.shift p ≤ I) (k : K ≤ J) (x : B p I) :
    res k (phi h x) = phi ((Band.shift_mono p k).trans h) x := by
  induction x using induction with
  | T => simp only [res_T, phi_T]
  | add => simp_all only [map_add]
  | smul => simp_all only [map_smul]
  | closed => exact isClosed_eq (by fun_prop) (by fun_prop)

lemma phi_res (h : J ≤ I) (k : K.shift p ≤ J) (x : B p I) :
    phi k (res h x) = phi (k.trans h) x := by
  induction x using induction with
  | T => simp only [res_T, phi_T]
  | add => simp_all only [map_add]
  | smul => simp_all only [map_smul]
  | closed => exact isClosed_eq (by fun_prop) (by fun_prop)

lemma res_gal (h : J ≤ I) (g : Gp p) (x : B p I) :
    res h (g • x) = g • res h x := by
  induction x using induction with
  | T => simp only [res_T, gal_T]
  | add => simp_all only [map_add, smul_add]
  | smul => simp_all only [map_smul, smul_comm g]
  | closed => exact isClosed_eq (by fun_prop) (by fun_prop)

lemma phi_gal (h : J.shift p ≤ I) (g : Gp p) (x : B p I) :
    phi h (g • x) = g • phi h x := by
  induction x using induction with
  | T => simp only [phi_T, gal_T, smul_pow']
  | add => simp_all only [map_add, smul_add]
  | smul => simp_all only [map_smul, smul_comm g]
  | closed => exact isClosed_eq (by fun_prop) (by fun_prop)

/-- Cyclotomic coordinates, indexing p^(-n). -/
def X (p : Nat.Primes) (J : Band) (n : ℕ) : B p J :=
  W J (AInf.d p (1-n))


/-- Period t. -/
def t (p : Nat.Primes) (J : Band) : B p J :=
  -∑' n : ℕ, (((n:ℚ_[p])+1)⁻¹) • (-X p J 0) ^ (n+1)

def depth (p : Nat.Primes) : ℝ := p.val / (p.val - (1:ℝ))
def valX (p : Nat.Primes) (s : Rad) (n : ℕ) : ℝ :=
  s.val * depth p / p.val^n

def radX (p : Nat.Primes) (s : Rad) (n : ℕ) : ℝ :=
  (p.val : ℝ)^(-valX p s n)

lemma one_add_X (J : Band) (n : ℕ) :
    1 + X p J n = T J (((TiltInt.phi ^ (-(n:ℤ))) (epsilon p)).val) := by
  rw [X, AInf.d, AInf.u, AInf.phi_zpow_teich, map_sub, map_one, W_teich]
  simp

lemma X_step (J : Band) (n : ℕ) :
    (1 + X p J (n+1)) ^ p.val = 1 + X p J n := by
  simp only [one_add_X, ← map_pow]
  rw [← SubmonoidClass.coe_pow, ← TiltInt.phi_apply, ← RingAut.mul_apply, ← zpow_one_add]
  simp

lemma res_X (h : J ≤ I) (n : ℕ) : res h (X p I n) = X p J n := by
  apply add_left_cancel (a := 1)
  rw [← map_one (res h (p:=p)), ← map_add, map_one, one_add_X, one_add_X, res_T]

lemma phi_X (h : J.shift p ≤ I) (n : ℕ) : phi h (X p I (n+1)) = X p J n := by
  apply add_left_cancel (a := 1)
  rw [← map_one (phi h), ← map_add, map_one, one_add_X, ← X_step, one_add_X,
    phi_T, map_pow]

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.LocalEps.B
