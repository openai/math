module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.Arch.SpoolSide
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.Compass

/-!
# Arch launches: elementary stability

Cost accounting for comparisons between two nearby configurations.
Used here to get stability of the corotating screen coordinates.

-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.Arch

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

open scoped KSize Probe KArith

open Ultra Set ZoomCalc AxK Geod DSL
open ZoomCalc.Cart (size)
open scoped Matrix ZoomCalc.Fast.Table ZoomCalc.Fast

variable [Zoom]

/-! ## Comparison counting

For some estimates we do a coarse count of powers of a budget
factor. Simultaneously we compare two configurations, each paying
these factors, difference paying additionally an error factor.
Both fields can be on either side of the comparison.

Use a natural number degree to keep arithmetic cheap and
unambiguous. This is just bookkeeping for Lipschitz estimates;
the helpers let us bound somewhat long expressions compositionally
while calling the full inequality solver mainly on *end results*
rather than inside computations. -/

namespace Tally
open ZoomCalc.Cart ZoomCalc.BigZ

structure Account where
  b : K
  e : K
  large : 10 ≤ b
  nn : 0 ≤ e

variable {A B C : Type}
  [AddCommGroup A] [Module K A] [Prices A] [Arcs A] [Cart A]
  [AddCommGroup B] [Module K B] [Prices B] [Arcs B] [Cart B]
  [AddCommGroup C] [Module K C] [Prices C] [Arcs C] [Cart C]

/-- Compare two configurations at degree n. -/
structure Pair (r : Account) (x y : A) (n : ℕ) : Prop where
  left : size x ≤ r.b^n
  right : size y ≤ r.b^n
  gap : size (x-y) ≤ r.e * r.b^n

namespace Account
variable (r : Account) (n : ℕ)

theorem one : 1 ≤ r.b := (by karith : (1:K) ≤ 10).trans r.large

theorem pos : 0 < r.b := zero_lt_one.trans_le r.one

theorem power : 0 ≤ r.b^n := pow_nonneg r.pos.le _

end Account

namespace Pair
open scoped ZoomCalc.KRing

variable {r : Account} {x y : A} {n m : ℕ}

theorem raise (h : Pair r x y n) (hm : n ≤ m) : Pair r x y m :=
  let hp := pow_le_pow_right₀ r.one hm
  ⟨h.left.trans hp, h.right.trans hp,
    h.gap.trans (mul_le_mul_of_nonneg_left hp r.nn)⟩

theorem map {F : A → B} (h : Pair r x y n)
    (h0 : ∀ v, size (F v) ≤ size v)
    (h1 : size (F x - F y) ≤ size (x - y)) : Pair r (F x) (F y) n :=
  ⟨(h0 x).trans h.left, (h0 y).trans h.right, h1.trans h.gap⟩

variable [GenericTheory]

theorem same (h : size x ≤ r.b^n) : Pair r x x n := by
  refine ⟨h,h,?_⟩
  rw [sub_self,size_zero]
  exact mul_nonneg r.nn (r.power n)

theorem one (r : Account) : Pair r (1:K) 1 0 := by
  apply same
  rw [size_k,abs_one,pow_zero]

theorem scalar {x y : K} :
    Pair r x y n ↔ |x| ≤ r.b^n ∧ |y| ≤ r.b^n ∧ |x-y| ≤ r.e * r.b^n := by
  rw [←size_k,←size_k,←size_k]
  exact ⟨fun h => ⟨h.left,h.right,h.gap⟩,fun h => ⟨h.1,h.2.1,h.2.2⟩⟩

theorem neg (h : Pair r x y n) : Pair r (-x) (-y) n :=
  h.map (fun v => (size_neg v).le) (by rw [neg_sub_neg,size_sub_rev])

private theorem add_same {u v : A}
    (h : Pair r x y n) (j : Pair r u v n) : Pair r (x+u) (y+v) (n+1) := by
  have ht : r.b^n + r.b^n ≤ r.b^(n+1) := by
    rw [← mul_two,pow_succ]
    have : 2 ≤ r.b := le_trans (by karith) r.large
    exact mul_le_mul_of_nonneg_left this (r.power n)
  refine ⟨(size_add_le ..).trans ((add_le_add h.left j.left).trans ht),
    (size_add_le ..).trans ((add_le_add h.right j.right).trans ht), ?_⟩
  rw [add_sub_add_comm]
  refine (size_add_le ..).trans ((add_le_add h.gap j.gap).trans ?_)
  rw [← mul_add]
  exact mul_le_mul_of_nonneg_left ht r.nn

theorem add {u v : A}
    (h : Pair r x y n) (j : Pair r u v m) : Pair r (x+u) (y+v) (max n m+1) :=
  (h.raise (le_max_left ..)).add_same (j.raise (le_max_right ..))

theorem sub {u v : A}
    (h : Pair r x y n) (j : Pair r u v m) : Pair r (x-u) (y-v) (max n m+1) := by
  rw [sub_eq_add_neg,sub_eq_add_neg]; exact h.add j.neg

theorem bilinear (F : A → B → C) {u v : B}
    (h : Pair r x y n) (j : Pair r u v m)
    (hs : ∀ x u, size (F x u) ≤ 5 * size x * size u)
    (hd : F x u - F y v = F (x-y) u + F y (u-v)) :
    Pair r (F x u) (F y v) (n+m+1) := by
  have prod {x : A} {u : B} {a b : K} (ha : size x ≤ a) (hb : size u ≤ b) :
      size (F x u) ≤ 5*a*b := by
    have five : (0:K) ≤ 5 := by karith
    exact (hs ..).trans (mul_le_mul (mul_le_mul_of_nonneg_left ha five)
      hb (size_nonneg _) (mul_nonneg five ((size_nonneg _).trans ha)))
  have s : 5 * r.b^n * r.b^m ≤ r.b^(n+m+1) := by
    rw [mul_assoc,←pow_add,pow_succ']
    exact mul_le_mul_of_nonneg_right (le_trans (by karith) r.large) (r.power _)
  refine ⟨(prod h.left j.left).trans s,(prod h.right j.right).trans s,?_⟩
  rw [hd]
  refine (size_add_le ..).trans ((add_le_add (prod h.gap j.left)
    (prod h.right j.gap)).trans ?_)
  rw [pow_succ',pow_add]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_right r.large (mul_nonneg (r.power _) (r.power _))) r.nn)
  generalize r.b^n = a, r.b^m = b
  exact le_of_eq (by kring)

theorem smul {a b : K}
    (p : Pair r a b n) (q : Pair r x y m) : Pair r (a • x) (b • y) (n+m+1) := by
  refine bilinear (· • ·) p q ?_ ?_
  · intro i v
    rw [size_smul,size_k,mul_assoc]
    exact le_mul_of_one_le_left (mul_nonneg (abs_nonneg _) (size_nonneg _)) (by karith)
  · rw [sub_smul,smul_sub,sub_add_sub_cancel]

theorem mul {x y a b : K}
    (p : Pair r x y n) (q : Pair r a b m) : Pair r (x*a) (y*b) (n+m+1) :=
  p.smul q

section
variable {k : ℕ}

theorem eval {x y : KV k} (p : Pair r x y n) (i : Fin k) :
    Pair r (x i) (y i) n :=
  p.map (fun v => size_apply_le v i) (size_apply_le (x-y) i)

theorem of_eval {x y : KV k} (p : ∀ i, Pair r (x i) (y i) n) :
    Pair r x y n :=
  ⟨size_pi_le (r.power _) fun i => (p i).left,
   size_pi_le (r.power _) fun i => (p i).right,
   size_pi_le (mul_nonneg r.nn (r.power _)) fun i => (p i).gap⟩

omit [GenericTheory] in
private theorem five (hk : k ≤ 5) : (Fintype.card (Fin k):K) ≤ 5 := by
  rw [Fintype.card_fin]
  exact_mod_cast hk

theorem dot {x y a b : KV k}
    (p : Pair r x y n) (q : Pair r a b m) (hk : k ≤ 5 := by decide) :
    Pair r (x ⬝ᵥ a) (y ⬝ᵥ b) (n+m+1) := by
  refine bilinear (· ⬝ᵥ ·) p q ?_ ?_
  · intro v w
    rw [size_k,mul_assoc]
    exact (BigZ.abs_dotProduct_le ..).trans (mul_le_mul_of_nonneg_right (five hk)
      (mul_nonneg (size_nonneg _) (size_nonneg _)))
  · rw [sub_dotProduct,dotProduct_sub,sub_add_sub_cancel]

theorem mv {x y : Mat4 K} {a b : K4}
    (p : Pair r x y n) (q : Pair r a b m) :
    Pair r (x *ᵥ a) (y *ᵥ b) (n+m+1) := by
  refine bilinear (· *ᵥ ·) p q ?_ ?_
  · intro v w
    rw [mul_assoc]
    exact (size_mulVec_le ..).trans (mul_le_mul_of_nonneg_right (five (by decide))
      (mul_nonneg (size_nonneg _) (size_nonneg _)))
  · rw [Matrix.sub_mulVec,Matrix.mulVec_sub,sub_add_sub_cancel]

end

variable {u v : K}

theorem recip (h : Pair r u v n)
    (hu : r.b⁻¹ ≤ |u|) (hv : r.b⁻¹ ≤ |v|) :
    Pair r u⁻¹ v⁻¹ (n+2) := by
  have t := inv_pos.mpr r.pos
  have up := t.trans_le hu
  have vp := t.trans_le hv
  have a : |u⁻¹| ≤ r.b := by rw [abs_inv,inv_le_comm₀ up r.pos]; exact hu
  have b : |v⁻¹| ≤ r.b := by rw [abs_inv,inv_le_comm₀ vp r.pos]; exact hv
  have z : r.b ≤ r.b^(n+2) := le_self_pow₀ r.one (by omega)
  refine scalar.mpr ⟨a.trans z,b.trans z,?_⟩
  rw [show u⁻¹-v⁻¹ = (v-u)*(u⁻¹*v⁻¹) by kring [abs_pos.mp up,abs_pos.mp vp],
      abs_mul,abs_mul,abs_sub_comm, pow_add,sq,← mul_assoc r.e]
  exact mul_le_mul (scalar.mp h).2.2 (mul_le_mul a b (abs_nonneg _) r.pos.le)
    (mul_nonneg (abs_nonneg _) (abs_nonneg _)) (mul_nonneg r.nn (r.power n))

theorem sqrt (h : Pair r u v n)
    (u0 : 0 ≤ u) (v0 : 0 ≤ v) (hu : r.b⁻¹ ≤ K.sqrt u) :
    Pair r (K.sqrt u) (K.sqrt v) (n+1) := by
  obtain ⟨l,w,g⟩ := scalar.mp h
  have low := one_le_pow₀ r.one (n := n)
  have one {x : K} (x0 : 0 ≤ x) (hx : |x| ≤ r.b^n) :
      |K.sqrt x| ≤ r.b^(n+1) := by
    apply le_trans _ (pow_le_pow_right₀ r.one (Nat.le_succ n))
    apply le_of_sq_le_sq _ (r.power n)
    rw [sq_abs, K.sq_sqrt x0]
    exact ((le_abs_self _).trans hx).trans (le_self_pow₀ low (by decide))
  refine scalar.mpr ⟨one u0 l,one v0 w,?_⟩
  rw [pow_succ, ← mul_assoc, ← mul_inv_le_iff₀ r.pos]
  refine le_trans (mul_le_mul_of_nonneg_left
    (hu.trans (le_add_of_nonneg_right (K.sqrt_nonneg v))) (abs_nonneg _)) ?_
  nth_rw 1 [show K.sqrt u + K.sqrt v = |K.sqrt u + K.sqrt v| from
    (abs_of_nonneg (add_nonneg (K.sqrt_nonneg _) (K.sqrt_nonneg _))).symm]
  rw [← abs_mul, mul_comm, ← sq_sub_sq, K.sq_sqrt u0, K.sq_sqrt v0]
  exact g

end Pair
end Tally

open ZoomCalc.Cart ZoomCalc.BigZ Tally Lookout Geod.Round

theorem Lookout.rotM_gap [GenericTheory] (θ φ : K) :
    size (rotM θ - rotM φ) ≤ |θ - φ| := by
  apply size_matrixK_le (abs_nonneg _)
  have c := K.abs_cos_sub_cos_le θ φ
  have s := K.abs_sin_sub_sin_le θ φ
  have s' : |-K.sin θ - -K.sin φ| ≤ |θ-φ| := by rw [neg_sub_neg,abs_sub_comm]; exact s
  have eq (v : K) : |v-v| ≤ |θ-φ| := by rw [sub_self,abs_zero]; exact abs_nonneg _
  intro i j
  rw [Matrix.sub_apply]
  fin_cases i <;> fin_cases j <;> first
    | exact eq 0
    | exact eq 1
    | exact c
    | exact s
    | exact s'

theorem Lookout.turn_ksp [AxK.Theory] (θ : K) (x : K4) :
    Round.turn θ (ksp x) = ksp (rotM θ *ᵥ x) := by
  rw [Round.turn,rotM_mulVec]
  ext i
  fin_cases i <;> rfl

theorem Lookout.T_gap [GenericTheory] (x y : K4) :
    |T x - T y| ≤ size (x-y) := by
  have h : (1:K) ≤ K.sqrt 27 := by ksize []
  rw [T,T,← sub_div,abs_div,abs_of_pos (zero_lt_one.trans_le h)]
  exact (div_le_self (abs_nonneg _) h).trans (Compass.comp (x-y) 0)

variable [GenericTheory]

namespace Tally.Pair
variable {r : Account} {n m : ℕ}

theorem space {x y : K4} (p : Pair r x y n) :
    Pair r (ksp x) (ksp y) n :=
  of_eval fun i => p.eval i.succ

theorem time {x y : K4} (p : Pair r x y n) : Pair r (T x) (T y) n := by
  refine p.map (fun v => ?_) ?_
  · rw [size_k]
    simpa [T] using T_gap v 0
  · rw [size_k]
    exact T_gap x y

theorem axial_pair {x y : KV 3} (p : Pair r x y n) :
    Pair r (axial x) (axial y) n := by
  apply of_eval; intro i; fin_cases i
  · exact (p.eval 1).neg
  · exact p.eval 0
  · exact show Pair r (0:K) 0 n from same (by rw [size_zero]; exact r.power _)

theorem wedge_pair {x y a b : KV 3} (p : Pair r x y n) (q : Pair r a b m) :
    Pair r (wedge x a) (wedge y b) (n+m+2) := by
  have h (i j : Fin 3) :
      Pair r (x i * a j - x j * a i) (y i * b j - y j * b i) (n+m+2) := by
    have z := ((p.eval i).mul (q.eval j)).sub ((p.eval j).mul (q.eval i))
    rwa [max_self] at z
  apply of_eval; intro i; fin_cases i
  · exact h 1 2
  · exact h 2 0
  · exact h 0 1

end Tally.Pair

namespace Lookout

/-- Positions for comparison. Possibly large in time. -/
structure Sites (r : Account) (S : K) (x y : K4) : Prop where
  lo : r.b⁻¹ ≤ S
  hi : S ≤ 1
  left : srad x ∈ Icc 2 4
  right : srad y ∈ Icc 2 4
  gap : size (x-y) ≤ r.e

namespace Sites

variable {r : Account} {S : K} {x y : K4}
variable (h : Sites r S x y)
include h

omit [GenericTheory] in
theorem pos : 0 < S := (inv_pos.mpr r.pos).trans_le h.lo

theorem S_inv : Pair r S⁻¹ S⁻¹ 1 := by
  apply Pair.same
  rw [size_k,abs_of_pos (inv_pos.mpr h.pos),pow_one,inv_le_comm₀ h.pos r.pos]
  exact h.lo

theorem radius : Pair r (srad x) (srad y) 1 := by
  rw [Pair.scalar,pow_one]
  have low := r.large
  obtain ⟨a,b⟩ := h.left
  obtain ⟨c,d⟩ := h.right
  refine ⟨abs_le.mpr ⟨by karith [a,low],by karith [b,low]⟩,
    abs_le.mpr ⟨by karith [c,low],by karith [d,low]⟩,?_⟩
  rw [mul_comm]
  exact (Compass.srad_lip ..).trans
    (mul_le_mul (by karith [low]) h.gap (size_nonneg _) r.pos.le)

theorem radius_inv : Pair r (srad x)⁻¹ (srad y)⁻¹ 3 := by
  have one := inv_le_one_of_one_le₀ r.one
  apply h.radius.recip
  · exact le_trans (by karith [one,h.left.1]) (le_abs_self _)
  · exact le_trans (by karith [one,h.right.1]) (le_abs_self _)

theorem radial : Pair r (dr x) (dr y) 1 := by
  have d : 1 ≤ r.b^1 := one_le_pow₀ r.one
  refine ⟨(Compass.dr_size _).trans d, (Compass.dr_size _).trans d, ?_⟩
  have a : 1 ≤ srad x := by karith [h.left.1]
  have b : 0 < srad y := by karith [h.right.1]
  rw [pow_one, mul_comm]
  exact (Compass.dr_lip a b.ne').trans
    (mul_le_mul (by karith [r.large]) h.gap (size_nonneg _) r.pos.le)

omit [GenericTheory] in
theorem S_small : |S/3| ≤ 1 := by
  exact abs_le.mpr ⟨by karith [h.pos], by karith [h.hi]⟩

variable [AxK.Theory]

theorem turn_pair :
    Pair r (rotM (-S/3*T x)) (rotM (-S/3*T y)) 0 := by
  have w (t : K) : size (rotM t) ≤ r.b^0 := by
    rw [pow_zero]
    exact Turnover.iso_size (Turnover.rot_iso t)
  refine ⟨w _,w _,?_⟩
  rw [pow_zero,mul_one]
  apply (rotM_gap ..).trans
  rw [← mul_sub,abs_mul, neg_div, abs_neg]
  exact (mul_le_of_le_one_left (abs_nonneg _) h.S_small).trans ((T_gap ..).trans h.gap)

theorem n_pair : Pair r (n S x) (n S y) 2 := by
  rw [n,n,← ksp_dr,← ksp_dr,turn_ksp,turn_ksp]
  exact (h.turn_pair.mv h.radial).space

theorem dn_pair {v w : K4} (p : Pair r v w 1) :
    Pair r (dn S x v) (dn S y w) 12 := by
  have c : Pair r (S/3) (S/3) 0 := Pair.same (by rw [size_k,pow_zero]; exact h.S_small)
  rw [dn,dn,turn_ksp,turn_ksp]
  have a := (h.turn_pair.mv p).space.sub ((h.radial.dot p).smul h.n_pair)
  have b := (c.mul p.time).smul h.n_pair.axial_pair
  exact (h.radius_inv.smul a).sub b

end Sites

structure Views (r : Account) (S : K) (g g' : Background K) (z z' : Phase K)
    : Prop extends Sites r S z.1 z'.1 where
  vel : Pair r (Geod.vel g z) (Geod.vel g' z') 1

namespace Views

variable {r : Account} {S : K} {g g' : Background K} {z z' : Phase K}
variable (h : Views r S g g' z z')
include h

theorem pace_pair : Pair r (pace g z) (pace g' z') 1 := h.vel.time

theorem V_pair : Pair r (Round.V S g z) (Round.V S g' z') 5 := by
  rw [Round.V,Round.V,div_eq_mul_inv,div_eq_mul_inv]
  exact (h.radial.dot h.vel).mul h.S_inv

variable [AxK.Theory]

theorem W_pair : Pair r (W S g z) (W S g' z') 12 :=
  h.dn_pair h.vel

variable (s : r.b⁻¹ ≤ speed S g z)
include s

theorem speed_pair : Pair r (speed S g z) (speed S g' z') 26 :=
  let nn (x : KV 3) : 0 ≤ x ⬝ᵥ x := Finset.sum_nonneg (fun _ _ => mul_self_nonneg _)
  (h.W_pair.dot h.W_pair).sqrt (nn _) (nn _) s

variable (s' : r.b⁻¹ ≤ speed S g' z')
include s'

theorem front_pair : Pair r (front S g z) (front S g' z') 41 :=
  ((h.speed_pair s).recip (s.trans (le_abs_self _)) (s'.trans (le_abs_self _))).smul h.W_pair

theorem pitch_pair : Pair r (Round.pitch S g z) (Round.pitch S g' z') 44 :=
  (h.n_pair.axial_pair.dot (h.front_pair s s')).neg

theorem coords_pair (hp : r.b⁻¹ ≤ |pace g z|) (hp' : r.b⁻¹ ≤ |pace g' z'|)
    {v v' : K4} (p : Pair r v v' 1) :
    Pair r (coords S g z v) (coords S g' z' v') 58 := by
  have tw := p.time.mul (h.pace_pair.recip hp hp')
  have ra := h.radial.dot (p.sub (tw.smul h.vel))
  have side := h.n_pair.wedge_pair (h.front_pair s s')
  have c : Pair r (K.sqrt 3)⁻¹ (K.sqrt 3)⁻¹ 0 :=
    Pair.same (by
      rw [size_k,pow_zero,abs_inv]
      exact inv_le_one_of_one_le₀ ((by ksize [] : (1:K) ≤ K.sqrt 3).trans (le_abs_self _)))
  simp only [coords,div_eq_mul_inv]
  apply Pair.of_eval; intro i; fin_cases i
  · exact (ra.mul c).raise (by decide)
  · exact side.dot (h.dn_pair p)

end Views

/-- Margin from the persistent frame bounds. -/
structure Perch (S : K) (g : Background K) (z : Phase K) : Prop where
  band : |srad z.1 - 3| ≤ 0.001
  velocity : size (Geod.vel g z) ≤ 10
  time : 0.99 ≤ |pace g z|
  angular : 0.99 ≤ speed S g z

omit [GenericTheory] in
theorem perch_frame {S : K} {g : Background K} {z : Phase K}
    (fr : Round.Frame S g z) : Perch S g z :=
  ⟨fr.band,fr.bounds.2,fr.pace.1.trans (le_abs_self _),fr.speed⟩

variable [AxK.Theory]

theorem Perch.reverse {S : K} {g : Background K} {z : Phase K}
    (p : Perch S g z) (hr : ReversibleAt g z.1) (σ : Bool) :
    Perch S g (onSide σ z) where
  band := by simpa only [onSide,Turnover.sided_srad] using p.band
  velocity := by rw [flip_vel _ _ _ hr, Turnover.sided_size]; exact p.velocity
  time := by rw [flip_pace _ _ _ hr, abs_mul,Turnover.abs_sign,one_mul]; exact p.time
  angular := by rw [flip_speed _ _ _ _ hr]; exact p.angular

variable [Request] [Design] [Block]

/-- Stability estimates with our coarse slot budget. -/
structure Readout (S d : K) (g g' : Background K) (z z' : Phase K) : Prop where
  radial : |Round.V S g z - Round.V S g' z'| ≤ d^s 640
  pitch : |Round.pitch S g z - Round.pitch S g' z'| ≤ d^s 640
  column (v w : K4) : size v ≤ (d^s 611.7)⁻¹ → size (v-w) ≤ d^s 647 →
    size (coords S g z v) ≤ (d^s 611.8)⁻¹ ∧
    size (coords S g z v - coords S g' z' w) ≤ d^s 640

end Lookout

namespace Tally.Account

/-- Start the tally from one reference configuration. -/
theorem start {A : Type} [AddCommGroup A] [Module K A] [Prices A] [Arcs A] [Cart A]
    (r : Account) {x y : A} (ha : size x + r.e ≤ r.b) (hb : size (x-y) ≤ r.e) :
    Pair r x y 1 := by
  constructor
  · rw [pow_one]
    exact (le_add_of_nonneg_right r.nn).trans ha
  · rw [pow_one]
    calc
      _ ≤ size (y-x) + size x := size_le_size_sub_add ..
      _ ≤ _ := by rw [size_sub_rev,add_comm]; exact (add_le_add le_rfl hb).trans ha
  · rw [pow_one]
    exact hb.trans (le_mul_of_one_le_right r.nn r.one)

end Tally.Account

namespace Forge.Strung
variable [AxK.Theory] [Request] [Design] [Block]
variable {f : Forge K} {dw : ℝ} {C E : K} (h : f.Strung dw C E)

include h

/-- Stability of the screen coordinates. Positions do not need an absolute time bound. -/
theorem readout {g g' : Background K} {z z' : Phase K}
    (p : Perch f.S g z) (px : size (z.1 - z'.1) ≤ f.d^s 647)
    (pv : size (Geod.vel g z - Geod.vel g' z') ≤ f.d^s 647) :
    Readout f.S f.d g g' z z' := by
  have hh := h.ruler
  let r : Account :=
    { b := (f.d^s 611.75)⁻¹, e := f.d^s 647,
      large := by rodprobe hh, nn := by rodprobe hh }
  have b : r.b = (f.d^s 611.75)⁻¹ := rfl
  have e : r.e = f.d^s 647 := rfl
  have hi : r.b^58 ≤ (f.d^s 611.8)⁻¹ ∧ r.e * r.b^58 ≤ f.d^s 640 := by
    rodprobe hh [b,e]
  have rx : srad z.1 ∈ Icc 2 4 ∧ srad z'.1 ∈ Icc 2 4 := by
    rodprobe +scalar hh [p.band, px, Compass.srad_lip z.1 z'.1]
  have S : r.b⁻¹ ≤ f.S ∧ f.S ≤ 1 := by rodprobe hh [b,h.scales]
  have t : Views r f.S g g' z z' :=
    ⟨⟨S.1,S.2,rx.1,rx.2,px⟩,r.start (by rodprobe +scalar hh [p.velocity,b,e]) pv⟩

  have close {u v : K} {n : ℕ} (a : Pair r u v n) (n58 : n ≤ 58) :
      |u-v| ≤ f.d^s 640 :=
    (Pair.scalar.mp (a.raise n58)).2.2.trans hi.2
  have small : r.b⁻¹ + f.d^s 640 ≤ 0.99 := by rodprobe hh [b]
  have lo : r.b⁻¹ ≤ 0.99 :=
    (le_add_of_nonneg_right (pow_nonneg h.d_pos.le _)).trans small
  have sz := lo.trans p.angular
  have sz' : r.b⁻¹ ≤ speed f.S g' z' := by
    have zub := (abs_le.mp (close (t.speed_pair sz) (by decide))).2
    karith [small,p.angular,zub]
  have tp : r.b⁻¹ ≤ |pace g' z'| := by
    have zub : |pace g z| - |pace g' z'| ≤ f.d^s 640 :=
      (abs_le.mp ((abs_abs_sub_abs_le_abs_sub ..).trans (close t.pace_pair (by decide)))).2
    karith [small,p.time,zub]
  refine ⟨close t.V_pair (by decide), close (t.pitch_pair sz sz') (by decide), ?_⟩
  intro v w hv hw
  have q := r.start (by rodprobe +scalar hh [hv,b,e]) hw
  have c := t.coords_pair sz sz' (lo.trans p.time) tp q
  exact ⟨c.left.trans hi.1, c.gap.trans hi.2⟩

theorem coords_le {g : Background K} {z : Phase K} (fr : Round.Frame f.S g z)
    {v : K4} (hv : size v ≤ (f.d^s 611.7)⁻¹) :
    size (coords f.S g z v) ≤ (f.d^s 611.8)⁻¹ := by
  have s (x : K4) : size (x-x) ≤ f.d^s 647 := by
    rw [sub_self,size_zero]; exact pow_nonneg h.d_pos.le _
  exact ((h.readout (perch_frame fr) (s _) (s _)).column v v hv (s _)).1

end Forge.Strung

/-! ## Radial columns

The time correction to a radial variation will have small effect
on the angular coordinate (it only enters through the corotation)
and also small effect on the radial coordinate if radial velocity
is small. -/

namespace Lookout

omit [GenericTheory] in
private theorem unit_small {a : KV 3} (ha : a ⬝ᵥ a = 1) (i : Fin 3) :
    |a i| ≤ 1 := by
  apply le_of_sq_le_sq _ zero_le_one
  rw [sq_abs, one_pow, ← ha, sq]
  exact Finset.single_le_sum (f := fun j => a j * a j)
    (fun _ _ => mul_self_nonneg _) (Finset.mem_univ _)

theorem side_small {S : K} {g : Background K} {z : Phase K} (fr : Frame S g z) :
    size (side S g z) ≤ 2 := by
  let a := n S z.1
  let b := front S g z
  have one (i j : Fin 3) : |a i * b j| ≤ 1 := by
    rw [abs_mul]
    exact (mul_le_of_le_one_left (abs_nonneg _) (unit_small fr.nn ..)).trans (unit_small fr.ff ..)
  have two (i j : Fin 3) : |a i * b j - a j * b i| ≤ 2 :=
    (abs_sub ..).trans ((add_le_add (one i j) (one j i)).trans (by karith))
  apply Compass.size_le (by karith)
  intro i; fin_cases i
  · exact two 1 2
  · exact two 2 0
  · exact two 0 1

theorem side_axial {S : K} {g : Background K} {z : Phase K} (fr : Frame S g z) :
    |side S g z ⬝ᵥ axial (n S z.1)| ≤ 6 := by
  have low : size (axial (n S z.1)) ≤ 1 := by
    apply Compass.size_le zero_le_one
    intro i; fin_cases i
    · show |-(n S z.1 1)| ≤ 1
      rw [abs_neg]
      exact unit_small fr.nn _
    · exact unit_small fr.nn 0
    · show |(0:K)| ≤ 1
      rw [abs_zero]; exact zero_le_one
  refine (BigZ.abs_dotProduct_le ..).trans ?_
  rw [Fintype.card_fin, Nat.cast_ofNat]
  have h := mul_le_mul (side_small fr) low (size_nonneg _) (by karith)
  karith [h]

end Lookout

namespace Forge.Strung
variable [AxK.Theory] [Request] [Design] [Block]
variable {f : Forge K} {dw : ℝ} {C E : K} (h : f.Strung dw C E)

include h

theorem radial_column {g : Background K} {z : Phase K} (fr : Frame f.S g z)
    (hz : |Round.V f.S g z| ≤ 30) {b : K} (hb : |b| ≤ 1e6) :
    let c := coords f.S g z (dr z.1 + b • dt)
    c 0 ∈ Icc 0.57 0.59 ∧ |c 1| ≤ f.m^998 := by
  have hx : 0 < srad z.1 := by karith [(abs_le.mp fr.band).1]

  have pos : 0 < f.S := (pow_pos h.ruler.pos _).trans_le h.scales.1
  have te : T dt = 1 / K.sqrt 27 := rfl
  have v : dr z.1 ⬝ᵥ Geod.vel g z = Round.V f.S g z * f.S :=
    (div_mul_cancel₀ _ pos.ne').symm
  dsimp only
  rw [coords_add,coords_smul,coords_dr _ _ _ hx,coords,
    dotProduct_sub,dotProduct_smul,dr_dt,v,dn_dt,dotProduct_neg,dotProduct_smul,te]
  simp only [Pi.add_apply,Pi.smul_apply, Matrix.cons_val_zero,Matrix.cons_val_one, smul_eq_mul]
  rodprobe +scalar h.ruler [fr.pace,hz,hb,h.scales,side_axial fr]

end Forge.Strung

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.Arch
