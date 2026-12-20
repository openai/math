module
public import OAI.NumberTheory.RankCircuits.WBase
public import OAI.NumberTheory.RankCircuits.WAction
import OAI.NumberTheory.RankCircuits.W.Depth

set_option autoImplicit false
@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BSD.C02.Tent.Ghost
open RankCircuits

variable {A B : Type*} [CommRing A] [CommRing B]
variable (p : Nat.Primes) [Algebra (Cp p) A] [Algebra (Cp p) B]

local notation "q" => p.val

def D (x : ℕ → A) : ℕ → A := fun i =>
  (q : Cp p)⁻¹ • (x (i+1) - x i ^ q)

theorem d_eq (x : ℕ → A) (i : ℕ) : (q : A) * D p x i = x (i+1) - x i ^ q := by
  rw [D, ← map_natCast (algebraMap (Cp p) A), ← Algebra.smul_def,
    smul_smul, mul_inv_cancel₀ (W.p_unit p).ne_zero, one_smul]

theorem step (x : ℕ → A) (i : ℕ) :
    x (i+1) = (q : A) * D p x i + x i ^ q := by rw [d_eq, sub_add_cancel]

@[simp] theorem d_zero : D p (0 : ℕ → A) = 0 := by ext; simp [D, p.prop.ne_zero]

@[simp] theorem d_one : D p (1 : ℕ → A) = 0 := by ext; simp [D]

def cross (x y : ℕ → A) : ℕ → A :=
  ∑ i ∈ Finset.Ioo 0 q, x ^ i * y ^ (q-i) * ↑(p.val.choose i / q : ℕ)

theorem d_add (x y : ℕ → A) :
    D p (x+y) = D p x + D p y - cross p x y := by
  funext i
  apply (W.p_unit_alg p _).mul_right_inj.mp
  simp only [Pi.add_apply, Pi.sub_apply, cross, Finset.sum_apply, Pi.mul_apply, Pi.pow_apply,
    Pi.natCast_apply]
  rw [mul_sub, mul_add, d_eq, d_eq, d_eq, Pi.add_apply, Pi.add_apply,
    add_pow_prime_eq' p.prop]
  ring

theorem d_mul (x y : ℕ → A) :
    D p (x*y) = D p x * y^q + x^q * D p y + ↑q * (D p x * D p y) := by
  funext i
  apply (W.p_unit_alg p _).mul_right_inj.mp
  rw [d_eq]
  simp only [Pi.add_apply, Pi.mul_apply, Pi.pow_apply, Pi.natCast_apply]
  rw [step p x i, step p y i, mul_pow]
  ring

def coord (x : ℕ → A) (i : ℕ) : A := (D p)^[i] x 0

theorem coord_head (x : ℕ → A) : coord p x 0 = x 0 := rfl

theorem coord_succ (x : ℕ → A) (i : ℕ) : coord p x (i+1) = coord p (D p x) i := rfl

@[simp] theorem coord_zero : coord p (0 : ℕ → A) = 0 := by
  funext i; induction i with
  | zero => rfl
  | succ i h => rw [coord_succ, d_zero, h]; rfl

private def liftAux : ℕ → (ℕ → A) → A
  | 0, z => z 0
  | i+1, z => (q : A) * liftAux i (fun j => z (j+1)) + liftAux i z ^ q

@[no_expose] def lift (z : ℕ → A) (i : ℕ) : A := liftAux p i z

theorem d_lift (z : ℕ → A) : D p (lift p z) = lift p (fun i => z (i+1)) := by
  funext i
  apply (W.p_unit_alg p _).mul_right_inj.mp
  rw [d_eq, lift, liftAux]
  exact add_sub_cancel_right ..

@[simp] theorem coord_lift (z : ℕ → A) : coord p (lift p z) = z := by
  funext i
  induction i generalizing z with
  | zero => rw [coord_head, lift, liftAux]
  | succ i h => rw [coord_succ, d_lift, h]

/-- A relation closed under algebra operations. -/
structure Rel (R : A → B → Prop) : Prop where
  scalar (c : Cp p) : R (algebraMap (Cp p) A c) (algebraMap (Cp p) B c)
  add {x y x' y'} : R x y → R x' y' → R (x+x') (y+y')
  mul {x y x' y'} : R x y → R x' y' → R (x*x') (y*y')

namespace Rel
variable {p} {R : A → B → Prop} (r : Rel p R)
include r

theorem natCast (n : ℕ) : R n n := by simpa using r.scalar n

theorem pow {x y} (h : R x y) (n : ℕ) : R (x^n) (y^n) := by
  induction n with
  | zero => simpa using r.natCast 1
  | succ n ih => simpa only [pow_succ] using r.mul ih h

theorem smul (c : Cp p) {x y} (h : R x y) : R (c • x) (c • y) := by
  simpa [Algebra.smul_def] using r.mul (r.scalar c) h

theorem sub {x y x' y'} (h : R x y) (h' : R x' y') : R (x-x') (y-y') := by
  simpa [sub_eq_add_neg] using r.add h (r.smul (-1) h')

theorem coord_iff {x : ℕ → A} {y : ℕ → B} {k : ℕ} :
    (∀ i < k, R (coord p x i) (coord p y i)) ↔ ∀ i < k, R (x i) (y i) := by
  induction k generalizing x y with
  | zero => simp
  | succ k ih =>
    rw [Nat.forall_lt_succ_left, coord_head, coord_head]
    simp only [coord_succ, ih]
    constructor
    · rintro ⟨h0, h⟩ i hi
      induction i with
      | zero => exact h0
      | succ i hi' =>
        rw [step p x, step p y]
        exact r.add (r.mul (r.natCast _) (h _ (by omega))) (r.pow (hi' (by omega)) _)
    · exact fun h => ⟨h _ (by omega), fun i hi => r.smul _
        (r.sub (h _ (by omega)) (r.pow (h _ (by omega)) _))⟩

end Rel

theorem relEq : Rel p (@Eq A) := ⟨fun _ => rfl, congrArg₂ _, congrArg₂ _⟩

theorem coord_eq_iff {x y : ℕ → A} {k : ℕ} :
    (∀ i < k, coord p x i = coord p y i) ↔ ∀ i < k, x i = y i :=
  (relEq p).coord_iff

theorem coord_injective : Function.Injective (coord p (A := A)) := by
  intro x y h
  exact funext fun i => (coord_eq_iff p).mp (fun _ _ => congrFun h _) _ (Nat.lt_succ_self i)

@[simp] theorem lift_coord (x : ℕ → A) : lift p (coord p x) = x :=
  coord_injective p (coord_lift ..)

@[simp] theorem lift_zero : lift p (0 : ℕ → A) = 0 :=
  coord_injective p (by simp)

theorem coord_map (f : A →ₐ[Cp p] B) (x : ℕ → A) (i : ℕ) :
    coord p (f ∘ x) i = f (coord p x i) := by
  have r : Rel p (fun y x => y = f x) :=
    ⟨fun _ => (f.commutes _).symm,
      by rintro _ _ _ _ rfl rfl; rw [map_add],
      by rintro _ _ _ _ rfl rfl; rw [map_mul]⟩
  exact r.coord_iff.mpr (fun _ _ => rfl) i (Nat.lt_succ_self i)

theorem lift_map (f : A →ₐ[Cp p] B) (x : ℕ → A) :
    lift p (f ∘ x) = f ∘ lift p x := by
  apply coord_injective p
  rw [coord_lift]
  funext i; rw [coord_map, coord_lift]; rfl

/-- Triangularity. -/
theorem coord_change {x y : ℕ → A} {i : ℕ}
    (h : ∀ j < i, coord p x j = coord p y j) :
    x i - y i = (q:A)^i * (coord p x i - coord p y i) := by
  induction i generalizing x y with
  | zero => simp [coord_head]
  | succ i ih =>
    have e := (coord_eq_iff p).mp h i (by omega)
    rw [step p x, step p y, e, add_sub_add_right_eq_sub, ← mul_sub,
      coord_succ, coord_succ, ih (fun j hj => h (j+1) (by omega)), pow_succ', mul_assoc]

theorem coord_zero_iff {x : ℕ → A} {k : ℕ} :
    (∀ i < k, coord p x i = 0) ↔ ∀ i < k, x i = 0 := by
  simpa using coord_eq_iff p (x := x) (y := 0) (k := k)

theorem at_coord {x : ℕ → A} {i : ℕ}
    (h : ∀ j < i, x j = 0) :
    x i = (q:A)^i * coord p x i := by
  simpa using coord_change p (x := x) (y := 0) ((coord_eq_iff p).mpr h)

theorem coord_sub {x y : ℕ → A} {i : ℕ}
    (h : ∀ j < i, coord p x j = coord p y j) :
    coord p (x-y) i = coord p x i - coord p y i := by
  apply ((W.p_unit_alg p A).pow i).mul_right_inj.mp
  rw [← coord_change p h, ← at_coord p]; rfl
  exact fun j hj => sub_eq_zero.mpr ((coord_eq_iff p).mp h j hj)

/-- Replacing the second summand in a difference. -/
theorem coord_sub_change (x : ℕ → A) {y z : ℕ → A} {i : ℕ}
    (h : ∀ j < i, coord p y j = coord p z j) :
    coord p (x-y) i - coord p (x-z) i = coord p z i - coord p y i := by
  rw [← coord_sub, sub_sub_sub_cancel_left, coord_sub p (fun j hj => (h j hj).symm)]
  exact (coord_eq_iff p).mpr fun j hj => congrArg _ ((coord_eq_iff p).mp h j hj)

/-! ## Filtered closure -/

structure Closed {R : Type*} [CommRing R] (P : ℝ → R → Prop) : Prop where
  zero (h) : P h 0
  one : P 0 1
  neg {h x} : P h x → P h (-x)
  add {h x y} : P h x → P h y → P h (x+y)
  mul {h g x y} : P h x → P g y → P (h+g) (x*y)

namespace Closed

variable {R : Type*} [CommRing R] {P : ℝ → R → Prop} (c : Closed P) {h : ℝ} {x y : R}
include c

theorem natCast (n : ℕ) : P 0 n := by
  induction n with
  | zero => rw [Nat.cast_zero]; exact c.zero _
  | succ n ih => rw [Nat.cast_succ]; exact c.add ih c.one

theorem sub (hx : P h x) (hy : P h y) : P h (x-y) := by
  rw [sub_eq_add_neg]; exact c.add hx (c.neg hy)

theorem sum {ι : Type*} {s : Finset ι} {f : ι → R} (hf : ∀ i ∈ s, P h (f i)) :
    P h (∑ i ∈ s, f i) := Finset.sum_induction _ _ (fun _ _ => c.add) (c.zero _) hf

theorem pow (hx : P h x) (n : ℕ) : P (n*h) (x^n) := by
  induction n with
  | zero => simpa using c.one
  | succ n ih =>
    simpa only [pow_succ, Nat.cast_succ, add_mul, one_mul] using c.mul ih hx

end Closed

def Cap (P : ℝ → A → Prop) (k : ℕ) (h : ℝ) (x : ℕ → A) : Prop :=
  ∀ i < k, P (q^i * h) (coord p x i)

variable {P : ℝ → A → Prop} {x y : ℕ → A} {h : ℝ} {k : ℕ}

theorem cap_succ :
    Cap p P (k+1) h x ↔ P h (x 0) ∧ Cap p P k (q*h) (D p x) := by
  rw [Cap, Nat.forall_lt_succ_left]
  simp only [coord_head, coord_succ, pow_zero, one_mul, pow_succ, mul_assoc, Cap]

theorem cap_zero : Cap p P 0 h x := by simp [Cap]

variable {p} in
theorem Cap.shorten (hx : Cap p P k h x) {i : ℕ} (hi : i ≤ k) : Cap p P i h x :=
  fun j hj => hx j (hj.trans_le hi)

theorem cross_cap (c : Closed (Cap p P k))
    (hx : Cap p P k h x) (hy : Cap p P k h y) :
    Cap p P k (q*h) (cross p x y) := by
  refine c.sum fun i hi => ?_
  have a := c.mul (c.pow hx i) (c.pow hy (q-i))
  rw [← add_mul, ← Nat.cast_add, Nat.add_sub_of_le (Finset.mem_Ioo.mp hi).2.le] at a
  exact add_zero ((q:ℝ)*h) ▸ c.mul a (c.natCast _)

theorem Closed.cap (c : Closed P) (k : ℕ) : Closed (Cap p P k) := by
  induction k with
  | zero => constructor <;> intros <;> exact cap_zero p
  | succ k ih =>
    have cut {h x} (hx : Cap p P (k+1) h x) : Cap p P k h x := hx.shorten k.le_succ
    constructor
    · intro h; rw [cap_succ, d_zero]
      exact ⟨c.zero _, ih.zero _⟩
    · rw [cap_succ, d_one]; exact ⟨c.one, ih.zero _⟩
    · intro h x hx
      have a := cross_cap p ih (cut hx) (ih.neg (cut hx))
      rw [cap_succ] at hx ⊢
      refine ⟨c.neg hx.1, ?_⟩
      have e := d_add p x (-x)
      rw [add_neg_cancel, d_zero, eq_comm, sub_eq_zero] at e
      simpa [← e] using ih.add (ih.neg hx.2) a
    · intro h x y hx hy
      have a := cross_cap p ih (cut hx) (cut hy)
      rw [cap_succ] at hx hy ⊢
      rw [d_add]
      exact ⟨c.add hx.1 hy.1, ih.sub (ih.add hx.2 hy.2) a⟩
    · intro h g x y hx hy
      have X := ih.pow (cut hx) q
      have Y := ih.pow (cut hy) q
      rw [cap_succ] at hx hy ⊢
      rw [d_mul, mul_add]
      exact ⟨c.mul hx.1 hy.1, ih.add (ih.add (ih.mul hx.2 Y) (ih.mul X hy.2))
        (zero_add (q*h + q*g) ▸ ih.mul (ih.natCast _) (ih.mul hx.2 hy.2))⟩

end OAI.NumberTheory.BSD.C02.Tent.Ghost
end
end

set_option autoImplicit false
@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BSD.C02.Tent.Ghost
open RankCircuits Spectrum Real Set
open scoped Pointwise

variable {p : Nat.Primes} {k : ℕ} {h : ℝ}
local notation "q" => p.val

section Norm

variable {A : Type*} [NormedCommRing A] [WBase A]

def Depth (h : ℝ) (x : A) : Prop := ‖x‖ ≤ exp (-h)

theorem depth_closed : Closed (Depth (A := A)) where
  zero _ := by unfold Depth; rw [norm_zero]; exact (exp_pos _).le
  one := by unfold Depth; rw [neg_zero, exp_zero]; exact WBase.one_le
  neg hx := by rwa [Depth, norm_neg]
  add hx hy := (IsUltrametricDist.norm_add_le_max ..).trans (max_le hx hy)
  mul hx hy := by
    rw [Depth, neg_add, exp_add]
    exact (norm_mul_le ..).trans (mul_le_mul hx hy (norm_nonneg _) (exp_pos _).le)

variable (p) [NormedAlgebra (Cp p) A]

def Bounded (k : ℕ) (h : ℝ) (x : ℕ → A) : Prop := Cap p Depth k h x

theorem bounded_closed (k : ℕ) : Closed (Bounded (A := A) p k) :=
  depth_closed.cap p k

variable {p}

/-- Read a ghost sequence from a Witt vector starting at slot `j`. -/
def seq (j : ℤ) (x : W p A) : ℕ → A := fun n => W.ghost (j + n) x

theorem d_seq (j : ℤ) (x : W p A) :
    D p (seq j x) = seq (j+1) (W.D x) := by
  funext n
  have : j+1+n = j+n+1 := by omega
  simp [D,seq,W.ghost_eq,W.seq_D,W.delta,W.shift,this,← add_assoc]

theorem coord_seq (j : ℤ) (x : W p A) (i : ℕ) :
    coord p (seq j x) i = W.ghost (j+i) (W.D^[i] x) := by
  induction i generalizing j x with
  | zero => rfl
  | succ i ih =>
    rw [coord_succ, d_seq, ih, show j+1+i = j+(i+1:ℕ) by omega]; rfl

variable (p) in
/-- Choose the first slot sufficiently far back that the relevant
powers of p times the depth are ≤ log p throughout. -/
def Early (j : ℤ) (k : ℕ) (h : ℝ) : Prop :=
  ∀ i < k, (q:ℝ)^(j+(i:ℤ)) * h ≤ log q

theorem deep_iff_bounded {j : ℤ} {x : W p A} (hj : Early p j k h) :
    W.Deep k h x ↔ Bounded p k ((q:ℝ)^j * h) (seq j x) := by
  rw [W.deep_iff, Bounded, Cap]
  refine forall_congr' fun i => forall_congr' fun hi => ?_
  rw [W.high_ghost (hj i hi), zpow_add₀ (W.q_pos p).ne', zpow_natCast,
    coord_seq, ← mul_assoc, mul_comm ((q:ℝ)^j)]
  rfl

theorem Early.mono {j : ℤ} {g : ℝ} (hj : Early p j k h) (hle : g ≤ h) :
    Early p j k g :=
  fun _ hi => (mul_le_mul_of_nonneg_left hle (W.qpow_pos p _).le).trans (hj _ hi)

theorem exists_early (p : Nat.Primes) (k : ℕ) (h : ℝ) :
    ∃ j, Early p j k h := by
  obtain ⟨j,hj⟩ := W.exists_bound p (max h 0)
  use j-k
  refine Early.mono ?_ (le_max_left h 0)
  intro i hi
  refine (mul_le_mul_of_nonneg_right ?_ (le_max_right _ _)).trans hj
  exact zpow_right_mono₀ (by exact_mod_cast p.prop.one_lt.le) (by omega)

end Norm

/-! ## Spectral projections -/

variable {S : Scene} {M : Model S (Cp p)} {F : Frame S}
variable {U V : Set F.M} {x y : ℕ → M.A}

/-- Piece over momentum cell U. -/
def piece (U : Set F.M) : (ℕ → M.A) →+ (ℕ → M.A) where
  toFun x i := M.act.e F (((q:ℝ)^i) • U) (x i)
  map_zero' := funext fun _ => map_zero _
  map_add' _ _ := funext fun _ => map_add _ _ _

theorem piece_apply (U : Set F.M) (x : ℕ → M.A) (i : ℕ) :
    piece U x i = M.act.e F (((q:ℝ)^i) • U) (x i) := rfl

theorem piece_univ (F : Frame S) (x : ℕ → M.A) :
    piece (univ : Set F.M) x = x := by
  funext i
  rw [piece_apply, smul_set_univ₀ (pow_pos (W.q_pos p) i).ne', M.act.univ]

theorem piece_empty (F : Frame S) (x : ℕ → M.A) :
    piece (∅ : Set F.M) x = 0 := by
  funext i; simp [piece_apply, M.act.empty]

theorem piece_cut {u : F.M} {b : ℝ} (H : IsCut U u b) (x : ℕ → M.A) :
    piece (U ∩ half u b) x + piece (U ∩ half (-u) (-b)) x = piece U x := by
  funext i
  have hi := pow_pos (W.q_pos p) i
  simpa [piece_apply, smul_set_inter₀ hi.ne', half_smul _ _ hi]
    using M.act.cut F (H.smul hi) (x i)

theorem piece_piece (hU : IsCell U) (x : ℕ → M.A) :
    piece U (piece U x) = piece U x :=
  funext fun i => M.act.idempotent F (hU.smul (pow_pos (W.q_pos p) i)) _

private theorem disj_smul (hd : Disjoint U V) {r : ℝ} (hr : 0 < r) :
    Disjoint (r • U) (r • V) := by
  rw [disjoint_iff_inter_eq_empty, ← smul_set_inter₀ hr.ne',
    disjoint_iff_inter_eq_empty.mp hd]
  simp

theorem piece_disjoint (hU : IsCell U) (hV : IsCell V) (hd : Disjoint U V)
    (hx : piece V x = x) :
    piece U x = 0 := by
  funext i
  have hi := pow_pos (W.q_pos p) i
  exact M.act.disjoint_range F (hU.smul hi) (hV.smul hi) (disj_smul hd hi) (congrFun hx i)

theorem d_supported (hU : IsCell U) (hx : piece U x = x) :
    piece ((q:ℝ) • U) (D p x) = D p x := by
  have a (i : ℕ) : M.act.e F (((q:ℝ)^i) • U) (x i) = x i := congrFun hx i
  funext i
  rw [piece_apply, D, smul_smul, map_smul, map_sub, ← pow_succ, a,
    pow_succ', ← smul_smul, M.act.pow_support F (hU.smul (pow_pos (W.q_pos p) _))
      (a i) _ p.prop.ne_zero]

theorem coord_supported (hU : IsCell U) (hx : piece U x = x) (i : ℕ) :
    M.act.e F (((q:ℝ)^i) • U) (coord p x i) = coord p x i := by
  induction i generalizing x U with
  | zero => exact congrFun hx 0
  | succ i ih =>
    rw [coord_succ, pow_succ, ← smul_smul]
    exact ih (hU.smul (W.q_pos p)) (d_supported hU hx)

theorem coord_piece_of_zero {i : ℕ} (hx : ∀ j < i, x j = 0) (U : Set F.M) :
    coord p (piece U x) i = M.act.e F (((q:ℝ)^i) • U) (coord p x i) := by
  have a (V : Set F.M) (z : M.A) :
      M.act.e F V ((q:M.A)^i * z) = (q:M.A)^i * M.act.e F V z := by
    rw [← Nat.cast_pow, ← nsmul_eq_mul, map_nsmul, nsmul_eq_mul]
  apply ((W.p_unit_alg p M.A).pow i).mul_right_inj.mp
  rw [← at_coord, ← a, ← at_coord p hx, piece_apply]
  intro j hj; rw [piece_apply, hx j hj, map_zero]

/-- Projection lemma: coordinate bounds persist in any piece. -/
theorem bounded_piece (hU : IsCell U) (hx : Bounded p k h x) :
    Bounded p k h (piece U x) := by
  induction k generalizing x h U with
  | zero => exact cap_zero p
  | succ k ih =>
    induction hU with
    | univ => rwa [piece_univ]
    | empty => rw [piece_empty]; exact (bounded_closed p _).zero _
    | @cut U hU u b hu hb cutIH =>
      have H : IsCut U u b := ⟨hU,hu,hb⟩
      let y := piece (U ∩ half u b) x
      let z := piece (U ∩ half (-u) (-b)) x
      rw [Bounded, cap_succ]
      constructor
      · exact (M.contraction F (H.left.smul (pow_pos (W.q_pos p) _)) _).trans
          (((cap_succ p).mp hx).1)
      · have a : Bounded p k h x := Cap.shorten hx k.le_succ
        have c := bounded_closed (A := M.A) p k
        have d : Bounded p k (q*h) (D p y + D p z) := by
          rw [← piece_cut H] at cutIH
          have dyz : Bounded p k (q*h) (D p (y+z)) := ((cap_succ p).mp cutIH).2
          rw [d_add] at dyz
          simpa [y,z] using c.add dyz (cross_cap p c (ih H.left a) (ih H.flip.left a))
        have pp := W.q_pos p
        have e := ih (H.left.smul pp) d
        have disj : Disjoint (U ∩ half u b) (U ∩ half (-u) (-b)) :=
          disjoint_left.mpr (by simp; exact fun _ _ ht _ => ht.le)
        rw [map_add, d_supported H.left (piece_piece H.left _),
          piece_disjoint (H.left.smul pp) (H.flip.left.smul pp) (disj_smul disj pp)
            (d_supported H.flip.left (piece_piece H.flip.left _)), add_zero] at e
        exact e

theorem seq_wact (hU : IsCell U) (j : ℤ) (w : W p M.A) :
    seq j (M.wact.e F U w) = piece (((q:ℝ)^j) • U) (seq j w) := by
  funext i
  rw [piece_apply, seq, seq, M.ghost_e F hU, zpow_add₀ (W.q_pos p).ne', zpow_natCast,
    mul_comm, smul_smul]

end OAI.NumberTheory.BSD.C02.Tent.Ghost
