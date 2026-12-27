module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Spectrum.Edge.Schedule

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Spectrum

namespace Edge

open Press Gauss MeasureTheory Filter
open scoped Topology Classical

universe u v
variable {d : Type} [Fintype d]

variable {R : Type v} [Ring R] [Algebra ℚ R]
variable {M : Arena R} {D : Market R d}

open Ops Space Layer
variable {X : Space M D} {Y : Layer X}

variable {P : Shifts d} {p : Test P}
  {S : Finset P.Letter} {E : Finset P.EqIdx}
  {B J K q n : ℕ} {r τ η : ℝ} {F : Platform X p η n}
variable {c : ℝ}
open Finsupp (degree)

/-!
# Transfer-variable travel budgets
-/

lemma tv_prod (t : Option d → X.A) (k a) : tv t k a = ∏ j, t j ^ up k a j :=
  Finsupp.prod_fintype _ _ (fun _ => pow_zero _)

theorem Position.nonneg (h : Position F Y c) : 0 ≤ c := zero_le_one.trans h.slope

theorem Position.tv (h : Position F Y c) (k a) : Y.V c (tv F.t k a) 0 := by
  simpa [tv_prod] using v_prod (s := Finset.univ) (fun j _ => (h.t_v j).pow_zero (up k a j))

namespace Platform

variable (F)

theorem tv_aug [Nonempty d] {k a} (h : Fits k a) (hk : 0 < k) :
    X.aug (tv F.t k a) = 0 := by
  have : 0 < degree (up k a) := by rw [degree_up h]; positivity
  rw [Finsupp.degree_eq_sum] at this
  obtain ⟨j,hj,h⟩ := Finset.exists_ne_zero_of_sum_ne_zero this.ne'
  rw [tv_prod, map_prod]
  apply Finset.prod_eq_zero hj
  rw [map_pow, F.t_aug, zero_pow h]

theorem t_rough (he : η ≤ 1) (i : F.w.Face) (j) :
    X.Conf mainPage (F.t j) ⟨F.frame.dir i, 2/N n⟩ := by
  apply (F.t_frame j i).mono
  have := (i.val.bound (tick j)).trans (tick_norm j)
  rw [← add_div]
  exact div_le_div_of_nonneg_right (by linarith) (by positivity)

def move (k : ℕ) (a : d → ℤ) : Plane d := (0, fun j => k + (a j : ℝ))

theorem move_eq {k a} (h : Fits (d := d) k a) :
    move k a = ∑ j, (up k a j : ℝ) • tick j := by
  rw [Fintype.sum_option, tick_none, smul_zero, zero_add, sum_tick]
  unfold move
  congr 1
  ext j
  exact_mod_cast (up_some h j).symm

/-- Tracking frequency from transfer exponents. -/
theorem tv_frame (i : F.w.Face) {k a} (h : Fits k a) :
    X.Conf mainPage (tv F.t k a) ⟨F.frame.dir i,
      i.val.f (move k a) / N n + dim d * (2 * k * (η / N n))⟩ := by
  rw [tv_prod]
  refine (conf_prod (s := Finset.univ) (fun j _ => (F.t_frame j i).pow (up k a j))).mono ?_
  simp only [mul_add, Finset.sum_add_distrib]
  rw [move_eq h, map_sum, Finset.sum_div, ← Finset.sum_mul,
    ← Nat.cast_sum, ← Finsupp.degree_eq_sum, degree_up h]
  simp [dim, mul_div_assoc, mul_assoc]

variable {G : Type*}

/-- Transfer factor of a monomial at clearance k. -/
def ticket (k : ℕ) (a : Expo d G) : X.A :=
  tv F.t (k - token n * degree a.2) a.1

/-- Cleared numerator of a polynomial at clearance k. -/
def read (v : G → X.A) (k) := pn F.t (token n) v k

theorem read_eq (v : G → X.A) (k) (f : Poly d G) :
    F.read v k f = ∑ a ∈ f.coeff.support, f.coeff a • (F.ticket k a * mpow v a.2) := rfl

end Platform

theorem Position.ticket {G : Type*} (h : Position F Y c) (k) (a : Expo d G) :
    Y.V c (F.ticket k a) 0 := h.tv ..

/-- Intended displacement for a letter. -/
def dest (J : ℕ) (b : Foot (d → ℝ)) (i : Axis d) : ℝ := edge b.horiz i + i.f (drift J)

/-- One successful transfer at the clearance corresponding to letter power k. -/
structure Trip (F : Platform X p η n) (J : ℕ) (τ : ℝ) (b : Foot (d → ℝ)) (k : ℕ)
    {G : Type*} (a : Expo d G) : Prop where
  clears : Clears (token n) (k * big J n) a
  frame (i : F.w.Face) : X.Conf mainPage (F.ticket (k * big J n) a)
    ⟨F.frame.dir i, k * (dest J b i.val + τ/8)⟩
  aug : X.aug (F.ticket (k * big J n) a) = 0

variable {G : Type*} {k : ℕ} {b : Foot (d → ℝ)}

private theorem coarse_shift {a : Expo d G} {y : d → ℝ}
    (hb : ‖y‖ + 3 ≤ J) (he : η ≤ 1)
    (h : ∀ i, |(a.1 i : ℝ) - N n*k*y i| ≤ N n*k*η) (j : d) :
    ((a.1 j).natAbs + k*(2*N n)) ≤ k * big J n := by
  have absle : |(a.1 j : ℝ)| ≤ (N n : ℝ)*k*(J-2 : ℝ) := calc
    _ ≤ |(a.1 j : ℝ) - N n*k*y j| + |N n*k*y j| := by
      simpa using abs_add_le ((a.1 j : ℝ) - N n*k*y j) (N n*k*y j)
    _ ≤ N n*k*η + N n*k*‖y‖ := by
      rw [abs_mul, abs_of_nonneg (show 0 ≤ (N n : ℝ) * k by positivity)]
      exact add_le_add (h j) (mul_le_mul_of_nonneg_left (norm_le_pi_norm y j) (by positivity))
    _ ≤ _ := by rw [← mul_add]; gcongr; linarith
  apply (Nat.cast_le (α := ℝ)).mp
  unfold big
  push_cast
  rw [Nat.cast_natAbs, Int.cast_abs]
  linarith

private theorem trip_fine (g : Gauge d J K q τ η n)
    {a : Expo d G} (ha : degree a.2 ≤ n*k) (i : Axis d)
    {y} (hy : y ∈ b.pts) (h : ∀ i, |(a.1 i : ℝ) - N n*k*y i| ≤ N n*k*η)
    (hw : token n * degree a.2 ≤ k * big J n) :
    i.f (Platform.move (k * big J n - token n * degree a.2) a.1) / N n ≤
      k * (dest J b i + η + token n*n/(N n : ℝ)) := by
  have he := g.ep
  have move :
      ‖Platform.move (k * big J n - token n * degree a.2) a.1 -
        ((N n : ℝ)*k) • ((0,y) + drift J)‖ ≤ N n*k*η + token n*n*k := by
    rw [Prod.norm_def, max_le_iff, pi_norm_le_iff_of_nonneg (by positivity)]
    constructor
    · simp [Platform.move]
      positivity
    intro j
    simp [Platform.move, drift, Nat.cast_sub hw]
    unfold big
    push_cast
    have err : (token n : ℝ) * degree a.2 ≤ token n*n*k := by
      rw [mul_assoc]
      exact_mod_cast Nat.mul_le_mul_left _ ha
    have : 0 ≤ (token n : ℝ)*degree a.2 := by positivity
    rw [abs_le]
    constructor <;> linarith [(abs_le.mp (h j)).1, (abs_le.mp (h j)).2]
  have hi := (i.bound _).trans move
  rw [map_sub, map_smul, map_add, smul_eq_mul] at hi
  have hb := le_edge (show (0,y) ∈ b.horiz.pts from ⟨⟨le_rfl,le_rfl⟩,hy⟩) i
  rw [div_le_iff₀ (N_rpos g.np), mul_assoc, add_mul, div_mul_cancel₀ _ (N_rpos g.np).ne']
  unfold dest
  linarith [mul_le_mul_of_nonneg_left hb (show 0 ≤ (N n : ℝ) * k by positivity)]

theorem trip [Nonempty d] (F : Platform X p η n) (g : Gauge d J K q τ η n)
    {a : Expo d G} {y} (hk : 0 < k) (hy : y ∈ b.pts) (hb : ‖y‖ + 3 ≤ J)
    (ha : degree a.2 ≤ n*k)
    (h : ∀ i, |(a.1 i : ℝ) - N n*k*y i| ≤ N n*k*η) :
    Trip F J τ b k a := by
  have hl : token n * degree a.2 ≤ k*N n := calc
    _ ≤ token n * (n*k) := Nat.mul_le_mul_left _ ha
    _ ≤ _ := by
      rw [← mul_assoc, mul_comm]
      exact Nat.mul_le_mul_left _ (le_trans (Nat.le_add_left ..) g.hub_small)
  have freq (j : d) : token n * degree a.2 + (a.1 j).natAbs < k * big J n := by
    have := coarse_shift hb g.es h j
    rw [mul_left_comm k 2] at this
    have := Nat.mul_pos hk (N_pos g.np)
    omega
  have hw : token n * degree a.2 < k * big J n :=
    lt_of_le_of_lt (Nat.le_add_right ..) (freq (Classical.arbitrary d))
  have fits : Fits (k * big J n - token n * degree a.2) a.1 := fun j => by
    have := freq j; omega
  refine ⟨⟨hw.le, fits⟩, fun i => (F.tv_frame i fits).mono ?_, F.tv_aug fits (by omega)⟩
  have he := g.ep
  have hp := dim_pos (d := d)
  have err : dim d * (2 * ((k * big J n - token n * degree a.2 : ℕ) : ℝ) * (η / N n)) ≤
      dim d * (2 * (k * big J n : ℝ) * (η / N n)) := by
    gcongr
    exact_mod_cast Nat.sub_le ..
  linarith [trip_fine g ha i.val hy h hw.le,
    mul_le_mul_of_nonneg_left g.shift (Nat.cast_nonneg (α := ℝ) k)]

structure Flight (F : Platform X p η n) (J : ℕ) (τ : ℝ) (b : Foot (d → ℝ)) (k : ℕ)
    (f : Poly d G) : Prop where
  deg : f.DegreeLE (n*k)
  trip : ∀ a ∈ f.coeff.support, Trip F J τ b k a

theorem flight [Nonempty d] (F : Platform X p η n) (g : Gauge d J K q τ η n)
    (hk : 0 < k) (hb : ∀ y ∈ b.pts, ‖y‖ + 3 ≤ J)
    {f : Poly d G} (hd : f.DegreeLE (n*k)) (hs : f.Motion (N n*k) b η) :
    Flight F J τ b k f := by
  refine ⟨hd,fun a ha => ?_⟩
  obtain ⟨y,hy,h⟩ := hs a ha
  rw [Nat.cast_mul] at h
  exact trip F g hk hy (hb y hy) (hd a ha) h

variable {f : Poly d G}

theorem Flight.clear (h : Flight F J τ b k f) : Clear (token n) (k*big J n) f :=
  fun a ha => (h.trip a ha).clears

theorem Flight.aug (h : Flight F J τ b k f) (v : G → X.A) :
    X.aug (F.read v (k*big J n) f) = 0 := by
  rw [Platform.read_eq, map_sum]
  refine Finset.sum_eq_zero (fun a ha => ?_)
  rw [map_smul, map_mul, (h.trip a ha).aug, zero_mul, smul_zero]

theorem Position.den (h : Position F Y c) (J) : Y.V c (F.den J) 0 := h.tv ..

variable {m : Mesh P S E B K η n n Set.univ R} (w : Bench F m J q r τ)

namespace Bench
include w

theorem Jp : 0 < J := by have := w.b.J_big; omega

theorem den_aug [Nonempty d] : X.aug (F.den J) = 0 := by
  exact F.tv_aug (fits_zero _) (Nat.mul_pos w.Jp (N_pos w.g.np))

theorem den_conf (i : F.w.Face) :
    X.Conf mainPage (F.den J) ⟨F.frame.dir i, i.val.f (drift J) + τ⟩ := by
  have err : dim d * (2 * big J n * (η/N n)) ≤ τ := by
    have h0 : 0 ≤ token n * n / (N n : ℝ) := by positivity
    linarith [w.g.tp, w.g.ep, w.g.shift]
  refine (F.tv_frame i (fits_zero _)).mono (add_le_add ?_ err)
  have : Platform.move (d := d) (big J n) 0 = (N n : ℝ) • drift J := by
    ext <;> simp [Platform.move, big, drift, mul_comm]
  rw [this, map_smul, smul_eq_mul, mul_div_cancel_left₀ _ (N_rpos w.g.np).ne']

theorem read_has {k} {f : Poly d m.G} (hf : Clear (token n) k f) :
    w.T.has k (m.eval f) (F.read w.gen k f) :=
  w.T.pn_comp _ _ m.eval hf
    (fun j a ha => by rw [m.eval_z]; exact w.z j a ha)
    w.gen_has

theorem den_has : w.T.has (big J n) 1 (F.den J) :=
  w.z _ 0 (fits_zero _)

variable [Nonempty d] {l : P.Letter}

theorem direct_flight (hl : l ∈ S) (hd : l ∈ m.direct) :
    Flight F J τ (P.shape l) 1 (m.formula l) := by
  obtain ⟨_,hd,hs,_⟩ := m.direct_ok l hl hd
  exact flight F w.g Nat.one_pos (w.b.J_shift l hl) (by simpa) (by simpa)

theorem direct_clear (hl : l ∈ S) (hd : l ∈ m.direct) :
    Clear (token n) (big J n) (m.formula l) := by simpa using (w.direct_flight hl hd).clear

theorem direct_eq (hl : l ∈ S) (hd : l ∈ m.direct) :
    F.read w.gen (big J n) (m.formula l) = w.op l := by
  have := w.read_has (w.direct_clear hl hd)
  rw [(m.direct_ok l hl hd).1] at this
  exact w.T.unique this (w.op_has l hl)

theorem power_flight (hl : l ∈ S) (hp : l ∈ m.power) :
    ∃ (k : ℕ) (f : Poly d m.G), 0 < k ∧ k ≤ n^K ∧
      w.op l ^ k = F.read w.gen (k * big J n) f ∧
      Flight F J τ (P.shape l) k f ∧ f.LinearLE m.basic 0 := by
  obtain ⟨k,f,hk,hk',_,he,hd,hs,hlin⟩ := m.power_ok l hl hp
  have hf := flight F w.g hk (w.b.J_shift l hl) hd hs
  refine ⟨k, f, hk, hk', ?_, hf, hlin⟩
  have := w.read_has hf.clear
  rw [he] at this
  exact w.T.unique (by rw [Nat.mul_comm]; exact w.T.pow (w.op_has l hl) k) this

end Bench

omit [Fintype d] in
theorem clear_support {l e s : ℕ}
    (hd : f.DegreeLE e) (hs : f.SupportLE s) (hk : l*e+s ≤ k) :
    Clear l k f := by
  intro a ha
  have hle := Nat.mul_le_mul_left l (hd a ha)
  exact ⟨by omega, fun j => by have := hs a ha j; omega⟩

omit [Fintype d] in
theorem hub_clear (hd : f.DegreeLE n) (hs : f.SupportLE n) :
    Clear (token n) (hub n) f :=
  clear_support hd hs (by rfl)

namespace Bench
include w

theorem room : hub n + (token n*n + B*N n) ≤ q*big J n := calc
  _ ≤ N n + B*N n := by rw [← add_assoc]; exact add_le_add w.g.hub_small le_rfl
  _ ≤ big J n := by rw [← one_add_mul]; exact Nat.mul_le_mul_right _ (by have := w.b.J_big; omega)
  _ ≤ _ := Nat.le_mul_of_pos_left _ w.b.qp

theorem multiplier_clear (hd : f.DegreeLE n) (hs : f.SupportLE (B*N n)) :
    Clear (token n) (q*big J n - hub n) f :=
  clear_support hd hs (by have := w.room; omega)

end Bench

/-! ## Further monomial bounds -/

def Only (basic : Set G) (m : G →₀ ℕ) : Prop :=
  ∀ i ∈ m.support, i ∈ basic

/-- Factor off a non-basic generator if any. -/
theorem only_or (basic : Set G) (m : G →₀ ℕ) :
    Only basic m ∨ ∃ i ∉ basic, ∃ m', m = m' + Finsupp.single i 1 ∧
      Poly.linDegree basic m = Poly.linDegree basic m' + 1 := by
  by_cases h : Only basic m
  · left; exact h
  right
  unfold Only at h; push Not at h
  obtain ⟨i,hi,hn⟩ := h
  have le : Finsupp.single i 1 ≤ m := by
    simpa using Nat.one_le_iff_ne_zero.mpr (Finsupp.mem_support_iff.mp hi)
  obtain ⟨m',rfl⟩ := exists_add_of_le le
  refine ⟨i,hn,m',add_comm ..,?_⟩
  rw [map_add, add_comm]
  simp [Poly.linDegree, Finsupp.weight_single, hn]

theorem only_zero {basic : Set G} {m : G →₀ ℕ} (h : Poly.linDegree basic m ≤ 0) :
    Only basic m := by
  rcases only_or basic m with h|⟨_,_,_,_,e⟩
  · exact h
  · omega

variable {v v' : G → X.A} {e : G →₀ ℕ} {s : ℝ}

theorem mpow_congr (h : ∀ i ∈ e.support, v i = v' i) : mpow v e = mpow v' e :=
  Finset.prod_congr rfl fun i hi => by dsimp; rw [h i hi]

theorem conf_mpow {u : Dir d}
    (h : ∀ i ∈ e.support, X.Conf mainPage (v i) ⟨u,s⟩) :
    X.Conf mainPage (mpow v e) ⟨u,degree e * s⟩ := by
  refine exp_induct_on e h ?_ (fun e i hi ih => ?_)
  · simp; exact conf_one le_rfl
  rw [mpow_add, mpow_single, map_add, Finsupp.degree_single, Nat.cast_add, Nat.cast_one,
    add_mul, one_mul]
  exact ih.mul hi

theorem Platform.hub_travel (F : Platform X p η n) (he : η ≤ 1)
    {a : Expo d G} (ha : Clears (token n) (hub n) a) (i : F.w.Face) :
    X.Conf mainPage (F.ticket (hub n) a) ⟨F.frame.dir i,
      dim d * (2 * hub n * (2 / N n))⟩ := by
  refine (conf_mpow (fun j _ => F.t_rough he i j)).mono ?_
  rw [degree_up ha.2, Nat.cast_mul, Nat.cast_mul, Nat.cast_ofNat, mul_assoc]
  unfold dim
  gcongr
  exact Nat.sub_le ..

theorem v_mpow (h : ∀ i ∈ e.support, Y.V c (v i) (-s)) :
    Y.V c (mpow v e) (-(degree e * s)) :=
  (close_mpow (r := 0) fun i hi => (h i hi).close).left

theorem fee_nn : 0 ≤ fee n := by unfold fee; positivity

theorem Position.close_read (h : Position F Y c) (k : ℕ) {l : ℕ}
    (hd : f.DegreeLE l)
    (hv : ∀ a ∈ f.coeff.support, ∀ i ∈ a.2.support, Y.Close c s (fee n) (v i) (v' i)) :
    Y.Close c s (l*fee n) (F.read v k f) (F.read v' k f) := by
  rw [Platform.read_eq, Platform.read_eq]
  refine close_sum fun a ha => Close.smul ?_ _
  have ht : Y.V c (F.ticket k a) (-0) := by rw [neg_zero]; exact h.ticket ..
  refine (ht.close.mul (close_mpow (hv a ha))).mono ?_
  rw [zero_add]
  exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (hd a ha)) fee_nn

theorem Position.read (h : Position F Y c) (k : ℕ) (hd : f.DegreeLE n)
    (hv : ∀ i, Y.V c (v i) (-fee n)) :
    Y.V c (F.read v k f) (-beta n) :=
  (h.close_read (s := 0) k hd (fun _ _ i _ => (hv i).close)).left

end Edge
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Spectrum
