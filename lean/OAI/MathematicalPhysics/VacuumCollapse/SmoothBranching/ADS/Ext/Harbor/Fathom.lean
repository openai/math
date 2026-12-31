module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Harbor.Wake

/-!
# Pulling the null root through the base change

Optical transplant (ADS roptic). We want agreement with the
toric Hamiltonian to first order at the photon sphere, and the
normal Hessian there. We use the *exact* pulled null equation:
the defect is given by the donor off-shell correction on the rotated
state, times a scalar multiplier in which only the value on the photon
sphere matters. This file has:

* pointwise root algebra;
* differentiation and a criterion at an anchor;
* application of the criterion to the legacy base change;
* the startup estimates (positive cone and Hessian);
* stationary application.

In the active case we verify the criterion later.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Harbor

set_option autoImplicit false

@[expose] public section
noncomputable section

open scoped VacuumCollapse.Extensions.Matrix ZoomCalc.KGrow KArith
open Ultra ZoomCalc AxK
open scoped Matrix Matrix.Norms.Elementwise

open Filter Set G
open scoped FastInstances Gear Stores Quick Bridge

sb_fix_matrix
open Matrix

namespace Soundings

/-! ## Pulling an off-shell root -/

section
variable {R : Type} [Field R]

def pair (g : Matrix (Fin 4) (Fin 4) R) (v w : Fin 4 → R) := v ⬝ᵥ (g⁻¹ *ᵥ w)

/-- The time covector of the coordinate system in question. -/
def du : Fin 4 → R := Pi.single 0 1

variable {g g' J : Matrix (Fin 4) (Fin 4) R} {L : R}

theorem time_pair (g : Matrix (Fin 4) (Fin 4) R) (v) : pair g du v = (g⁻¹ *ᵥ v) 0 := by
  rw [pair, du, single_dotProduct, one_mul]

theorem time_sq (g : Matrix (Fin 4) (Fin 4) R) : pair g du du = g⁻¹ 0 0 := by
  rw [time_pair, du]
  exact (dotProduct_single _ _ _).trans (mul_one _)

theorem pair_symm (s : g.IsSymm) (v w) : pair g v w = pair g w v := by
  unfold pair
  rw [dotProduct_mulVec, dotProduct_comm, ← mulVec_transpose, s.inv.eq]

theorem pair_sub (g : Matrix (Fin 4) (Fin 4) R) (v w z) (t : R) :
    pair g v (w - t • z) = pair g v w - t*pair g v z := by
  unfold pair
  rw [mulVec_sub, mulVec_smul, dotProduct_sub, dotProduct_smul, smul_eq_mul]

theorem sub_pair (g : Matrix (Fin 4) (Fin 4) R) (v w z) (t : R) :
    pair g (w - t • z) v = pair g w v - t*pair g z v := by
  unfold pair
  rw [sub_dotProduct, smul_dotProduct, smul_eq_mul]

theorem pair_smul (g : Matrix (Fin 4) (Fin 4) R) (v w) (t : R) : pair g v (t • w) = t*pair g v w := by
  unfold pair
  rw [mulVec_smul, dotProduct_smul, smul_eq_mul]

theorem smul_pair (g : Matrix (Fin 4) (Fin 4) R) (v w) (t : R) : pair g (t • v) w = t*pair g v w := by
  unfold pair
  rw [smul_dotProduct, smul_eq_mul]

theorem original (e : g = Jᵀ * (L • g') * J) (d : g.det ≠ 0) (v w) :
    pair g' v w = L*pair g (Jᵀ *ᵥ v) (Jᵀ *ᵥ w) := by
  have i : Jᵀ * ((L • g') * (J * g⁻¹)) = 1 := by
    rw [← mul_assoc, ← mul_assoc, ← e, mul_nonsing_inv g d.isUnit]
  have r : g'⁻¹ = L • (J * g⁻¹ * Jᵀ) := by
    apply inv_eq_right_inv
    rw [Matrix.mul_smul, ← Matrix.smul_mul, ← mul_assoc]
    exact mul_eq_one_comm.mp i
  unfold pair
  rw [r, smul_mulVec, dotProduct_smul, smul_eq_mul, ← mulVec_mulVec, ← mulVec_mulVec,
      dotProduct_mulVec, ← mulVec_transpose]

def discr (g : Matrix (Fin 4) (Fin 4) R) (v) := pair g du v ^2 - pair g du du * pair g v v

theorem discr_shift (s : ∀ v w, pair g v w = pair g w v) (v) (t : R) :
    discr g (v-t • du) = discr g v := by
  rw [discr, discr, pair_sub, pair_sub, sub_pair, sub_pair, s v du]
  ring

def residual (α : R → R) (g : Matrix (Fin 4) (Fin 4) R) (v) :=
  (pair g du v - α (discr g v))/pair g du du

/-- Written at spatial momentum, this is root plus the time component. -/
theorem residual_split (α : R → R) (s : ∀ v w, pair g v w = pair g w v)
    (a : pair g du du ≠ 0) (v) :
    let x := v - v 0 • du
    let p := g⁻¹ *ᵥ x
    let b := g⁻¹ 0 0
    residual α g v = (p 0 - α (p 0^2 - b * (x ⬝ᵥ p)))/b + v 0 := by
  intro x p b
  have d : discr g x = discr g v := discr_shift s v _
  have t : p 0 = pair g du x := (time_pair _ _).symm
  have r : b = pair g du du := (time_sq _).symm
  rw [residual, r, t, show pair g du x ^2 - pair g du du * (x ⬝ᵥ p) = discr g v from d]
  dsimp only [x]
  rw [pair_sub, sub_right_comm (pair g du v) (v 0 * _),
      sub_div _ (v 0 * _), mul_div_cancel_right₀ _ a, sub_add_cancel]

theorem drop_time (v : Fin 4 → R) : v - v 0 • du = Fin.cons 0 (fun i => v i.succ) := by
  funext i
  refine Fin.cases ?_ (fun j => ?_) i
  · rw [Pi.sub_apply, Pi.smul_apply, du, Pi.single_eq_same, smul_eq_mul, mul_one, sub_self]
    rfl
  · rw [Pi.sub_apply, Pi.smul_apply, du, Pi.single_eq_of_ne (Fin.succ_ne_zero _),
        smul_zero, sub_zero, Fin.cons_succ]

variable [LinearOrder R] [IsStrictOrderedRing R]
variable {α : R → R} {v : Fin 4 → R} {q : R}

theorem null_residual (s : ∀ x y, pair g x y = pair g y x) (a : pair g du du ≠ 0)
    (sqrt : ∀ x, 0 < α x → (α x)^2 = x) (e : residual α g v = q)
    (f : 0 < pair g du (v - q • du)) :
    pair g (v-q • du) (v-q • du) = 0 := by
  let x := v-q • du
  have d : discr g x = discr g v := discr_shift s v q
  have t : α (discr g v) = pair g du x := by
    dsimp only [x]
    rw [pair_sub]
    rw [eq_sub_iff_add_eq]
    exact (sub_eq_iff_eq_add'.mp ((div_eq_iff a).mp e)).symm
  have z := sqrt _ (t.symm ▸ f)
  rw [t, ← d, discr] at z
  exact (mul_eq_zero.mp (sub_eq_self.mp z.symm)).resolve_left a

structure SafePull (g : Matrix (Fin 4) (Fin 4) R) (h β : Fin 4 → R) (Q : R) : Prop where
  symm : g.IsSymm
  det : g.det ≠ 0
  tilt : pair g h h ≠ 0
  forward : 0 < pair g h (β-Q • h)

def Null (g : Matrix (Fin 4) (Fin 4) R) (v) := pair g v v = 0

theorem pull_null (s : g = Jᵀ * (L • g') * J) (l : 0 < L)
    (sqrt : ∀ x, 0 < α x → (α x)^2 = x)
    (root : (∀ x y, pair g' x y = pair g' y x) → pair g' du du ≠ 0 → residual α g' v = q)
    {C : R} (c : 0 < C) :
    let h := Jᵀ *ᵥ du
    let β := C • (Jᵀ *ᵥ v)
    SafePull g h β (C*q) → Null g (β-(C*q) • h) := by
  intro h β m
  have o := original s m.det
  have sym x y : pair g' x y = pair g' y x := by rw [o, o y x, pair_symm m.symm]
  have a : pair g' du du ≠ 0 := (o du du).symm ▸ mul_ne_zero l.ne' m.tilt
  have e : β-(C*q) • h = C • (Jᵀ *ᵥ (v-q • du)) := by
    rw [mulVec_sub, mulVec_smul, smul_sub, ← mul_smul]
  have p := m.forward
  rw [e, pair_smul] at p
  have z := null_residual sym a sqrt (root sym a)
    ((o du _).symm ▸ mul_pos l (pos_of_mul_pos_right p c.le))
  rw [o] at z
  rw [Null, e, pair_smul, smul_pair, (mul_eq_zero.mp z).resolve_left l.ne', mul_zero, mul_zero]

end

theorem residual_real {g : Mat 4 4} (v : V 4) (s : ∀ x y, pair g x y = pair g y x)
    (a : pair g du du ≠ 0) :
    residual Real.sqrt g v = OpticK.rootR g (sp v) + v 0 := by
  rw [residual_split _ s a, drop_time]
  rfl

variable [Zoom]

theorem residual_K {g : KMat 4 4} (v : KV 4) (s : ∀ x y, pair g x y = pair g y x)
    (a : pair g du du ≠ 0) :
    residual K.sqrt g v = OpticK.root g (ksp v) + v 0 := by
  rw [residual_split _ s a, drop_time]
  rfl

/-! ## Scalar factor -/

def ratio (g : KMat 4 4) (h β) := pair g h β / pair g du β

structure Taut (g : KMat 4 4) (h β : KV 4) : Prop where
  det : g.det ≠ 0
  tilt : pair g h h ≠ 0
  clock : pair g du du ≠ 0
  course : 0 < pair g du β
  heading : 0 < pair g h β

def spline (g : KMat 4 4) (h β) (Q) :=
  (2*pair g h β - Q*pair g h h)/(pair g du β + K.sqrt (discr g β))

section

variable {g : KMat 4 4} {h β : KV 4} {Q : K}

theorem spline_factor (s : g.IsSymm) (a : pair g du du ≠ 0) (t : 0 < pair g du β)
    (d : 0 < discr g β) (null : Null g (β-Q • h)) :
    residual K.sqrt g β = Q*spline g h β Q := by
  rw [Null, pair_sub, sub_pair, sub_pair, pair_symm s β h] at null
  have e : pair g β β = Q * (2*pair g h β-Q*pair g h h) := by karith [null]
  rw [spline, residual, ← mul_div_assoc, ← e]
  apply (div_eq_div_iff a (add_pos t (K.sqrt_pos.mpr d)).ne').mpr
  rw [mul_comm, ← sq_sub_sq, K.sq_sqrt d.le, discr]
  karith

theorem spline_safe (t : 0 < pair g du β)
    (n : Null g (β-Q • h)) (e : Q = 0) :
    spline g h β Q = ratio g h β ∧ 0 < discr g β := by
  rw [e, zero_smul, sub_zero, Null] at n
  rw [spline, e, discr, n, mul_zero, sub_zero, K.sqrt_sq t.le, zero_mul, sub_zero,
    ← two_mul, mul_div_mul_left _ _ (two_ne_zero)]
  exact ⟨rfl, pow_pos t _⟩

end

variable [ArcTheory]

theorem near_pos {f : TS K → K} {z} (hf : HolAt f z) (h : 0 < f z) :
    ∀ᶠ y in nhdsZ z, 0 < f y := by
  obtain ⟨p, a⟩ := exists_low h.ne'
  obtain ⟨q, b⟩ := hf.contAtZ p
  refine mem_nhdsZ.mpr ⟨q, fun y hy => ?_⟩
  have d := (abs_lt.mp (High.abs_lt (b hy) a)).1
  rw [abs_of_pos h] at d
  change 0 < f y
  karith [d]

theorem near_nonzero {f : TS K → K} {z} (hf : HolAt f z) (h : f z ≠ 0) :
    ∀ᶠ y in nhdsZ z, f y ≠ 0 :=
  (near_pos (hf.pow 2) (sq_pos_of_ne_zero h)).mono fun _ hy =>
    fun e => (pow_ne_zero_iff (by decide : 2 ≠ 0)).mp hy.ne' e

variable [ElemTheory]

theorem factor {g : TS K → KMat 4 4} {h β : TS K → KV 4} {Q D : TS K → K}
    {z : TS K} (G : HolAt g z) (H : HolAt h z) (B : HolAt β z) (C : HolAt Q z)
    (t : Taut (g z) (h z) (β z)) (e : Q z = 0)
    (de : ∀ y, D y = OpticK.root (g y) (ksp (β y)) + β y 0)
    (n : ∀ᶠ y in nhdsZ z, (g y).IsSymm ∧
      (SafePull (g y) (h y) (β y) (Q y) → Null (g y) (β y-Q y • h y))) :
    ∃ F, HolAt F z ∧ F z = ratio (g z) (h z) (β z) ∧ D =ᶠ[nhdsZ z] fun y => Q y * F y := by
  let P {x y : TS K → KV 4} (a : HolAt x z) (b : HolAt y z) :
      HolAt (fun w => pair (g w) (x w) (y w)) z :=
    a.dotZ ((G.matrix_invZ t.det).mulVecZ b)
  let u := HolAt.const (x:=z) (du (R:=K))
  let c := P u B
  have n' : ∀ᶠ y in nhdsZ z, Null (g y) (β y-Q y • h y) := by
    have b : 0 < pair (g z) (h z) (β z-Q z • h z) := by
      rw [e, zero_smul, sub_zero]
      exact t.heading
    filter_upwards [n, near_nonzero G.detZ t.det, near_nonzero (P H H) t.tilt,
      near_pos (P H (B.sub (C.smul H))) b]
    exact fun y m a b c => m.2 ⟨m.1, a, b, c⟩
  have d : HolAt (fun y => discr (g y) (β y)) z :=
    (c.pow 2).sub ((P u u).mul (P B B))
  have n₀ := of_eventually_nhdsZ n'
  obtain ⟨v, pos⟩ := spline_safe t.course n₀ e
  obtain ⟨r, l⟩ := exists_low pos.ne'
  refine ⟨fun y => spline (g y) (h y) (β y) (Q y), ?_, v, ?_⟩
  · have s := HolAt.comp (g:=K.sqrt) (f:=fun y => discr (g y) (β y)) ⟨_, hol_sqrt l⟩ d
    exact (((HolAt.const 2).mul (P H B)).sub (C.mul (P H H))).div (c.add s)
      (add_pos t.course (K.sqrt_pos.mpr pos)).ne'
  filter_upwards [n, n', near_pos d pos, near_pos c t.course, near_nonzero (P u u) t.clock]
    with y m n gd ct ca
  rw [de y, ← residual_K _ (pair_symm m.1) ca]
  exact spline_factor m.1 ca ct gd n

def quadratic (f : TS K → K) (z v w) := difZ (fun y => difZ f y v) z w

attribute [local irreducible] difZ HasDifZ

def Vanish (f : TS K → K) (z) := f z = 0 ∧ ∀ v, difZ f z v = 0

omit [ArcTheory] [ElemTheory] in
theorem Vanish.congr {f g : TS K → K} {z} (h : Vanish f z) (e : f =ᶠ[nhdsZ z] g) :
    Vanish g z :=
  let a := of_eventually_nhdsZ e
  ⟨a.symm.trans h.1, fun _ => (difZ_congr e.symm _).trans (h.2 _)⟩

omit [ArcTheory] [ElemTheory] in
theorem quadratic_congr {f g : TS K → K} {z} (e : f =ᶠ[nhdsZ z] g) (v w) :
    quadratic f z v w = quadratic g z v w :=
  difZ_congr ((eventually_eventually_nhdsZ e).mono fun _ h => difZ_congr h v) _

omit [ElemTheory] in
theorem quadratic_factor {f g D : TS K → K} {z}
    (a : HolAt f z) (b : HolAt g z) (h : Vanish f z)
    (e : D =ᶠ[nhdsZ z] fun y => f y*g y) :
    Vanish D z ∧ ∀ v w, quadratic D z v w = quadratic f z v w * g z := by
  refine ⟨Vanish.congr ?_ e.symm, fun v w => ?_⟩
  · exact ⟨mul_eq_zero_of_left h.1 _, fun v => by rw [a.difZ_mul b, h.1, h.2, zero_mul, zero_mul, add_zero]⟩
  rw [quadratic_congr e]
  have r : (fun y => difZ (fun x => f x*g x) y v) =ᶠ[nhdsZ z]
      fun y => difZ f y v * g y + f y * difZ g y v :=
    (a.eventually.and b.eventually).mono fun _ t => t.1.difZ_mul t.2 v
  have c := a.holAt_difZ_const v
  have d := b.holAt_difZ_const v
  rw [quadratic, quadratic, difZ_congr r, (c.mul b).difZ_add (a.mul d),
      c.difZ_mul b, a.difZ_mul d, h.2, h.2, h.1, zero_mul, zero_mul, zero_mul, add_zero, add_zero, add_zero]

end Soundings

/-! ## Criterion for the optical transplant -/

open Soundings

section
variable [Zoom]

def principal (I a c b d : K) :=
  weight * (-I * a * b/3 + 3*c*d/I)

variable [Request] [Design] [Block]

def Leaf (p : Port) (D : TS K → K) (z) :=
  Vanish D z ∧ ∀ a c b d : K, |a| ≤ 1 → |c| ≤ 1 → |b| ≤ 1 → |d| ≤ 1 →
    |quadratic D z (normal a c) (normal b d) - principal z.I a c b d| < p.pow (s 258)

theorem Leaf.congr {p : Port} {f g : TS K → K} {z}
    (h : Leaf p f z) (e : f =ᶠ[nhdsZ z] g) : Leaf p g z :=
  ⟨h.1.congr e, fun a c b d => by rw [← quadratic_congr e]; exact h.2 a c b d⟩

def OnKeel (b : Lens K) (p : Port) (G : Pot) (min : K) :=
  ∀ z ∈ p.tube, min ≤ z.c → z.foot=z → Leaf p (b.defect G) z

theorem OnKeel.charted {b p G min} (h : OnKeel b p G min) : b.Charted p G min where
  jet z a b c := (h z a b c).1
  normal_hessian z m n t a c b d u v w x := ((h z m n t).2 a c b d u v w x).le

theorem Leaf.slide {f : TS K → K} {z h : TS K} {p}
    (k : Leaf p f (z+h)) (i : (z+h).I = z.I) (e : ∀ᶠ y in nhdsZ z, f (y+h)=f y) : Leaf p f z := by
  have eq := of_eventually_nhdsZ e
  refine ⟨⟨eq.symm.trans k.1.1, fun v => (d_translate e v).symm.trans (k.1.2 _)⟩, ?_⟩
  have e' v w : quadratic f (z+h) v w = quadratic f z v w :=
    d_translate ((eventually_eventually_nhdsZ e).mono fun _ r => d_translate r _) _
  intro a c b d
  rw [← e', ← i]
  exact k.2 a c b d

namespace Helm

variable (k : Helm K)

def seat (z) := k.entry (k.sit z)
def tail (z) := C z * k.Q (k.target z)
def head (z) := C z • k.pull (k.sit z)
def tip (z) := (k.J (k.sit z))ᵀ *ᵥ du

/-- Null test for the exact jet. -/
def Check (G : Pot) (z) :=
  (G (k.seat z)).IsSymm ∧
  (SafePull (G (k.seat z)) (k.tip z) (k.head z) (k.tail z) →
    Null (G (k.seat z)) (k.head z - k.tail z • k.tip z))

/-- Open estimates for the signs and Hessian. -/
def Buoyant (p : Port) (g : KMat 4 4) (z) :=
  Taut g (k.tip z) (k.head z) ∧
    ∀ a c b d : K, |a| ≤ 1 → |c| ≤ 1 → |b| ≤ 1 → |d| ≤ 1 →
      |quadratic k.tail z (normal a c) (normal b d) * ratio g (k.tip z) (k.head z) -
        principal z.I a c b d| < p.pow (s 258)

omit [Request] [Design] [Block] in
theorem defect_eq (G : Pot) (z) :
    k.lens.defect G z = OpticK.root (G (k.seat z)) (ksp (k.head z)) + k.head z 0 := by
  change _ - (-(k.head z 0)-k.lens.ham z) - _ = _
  rw [sub_sub, sub_add_cancel, sub_neg_eq_add]
  rfl

section
omit [Request] [Design] [Block]

theorem target_radial (z) : (k.target z).2.2 1 = (C z)⁻¹ * z.2.2 1 := rfl

theorem target_foot {z : TS K} (h : z.foot=z) : (k.target z).foot = k.target z := by
  rw [TS.foot_eq] at h ⊢
  rw [target_radial, h.2, mul_zero, target_r, h.1]
  exact ⟨rfl, rfl⟩
end

variable {k}
variable [Bell] [AlmanacTables] [Morn] [Stores]
variable {p : Port} {r : Hy (Helm ℝ)} {z : TS K}

namespace Ships

variable (H : Ships p k r)
include H

theorem hol_tip (d : p.Deep z) : HolAt k.tip z :=
  at_swell H.toScale fun _ a m =>
    ((H.run d a m).J H.toKit).transposeZ.mulVecZ (Arc.const _)

theorem hol_head (d : p.Deep z) : HolAt k.head z :=
  at_swell H.toScale fun _ a m =>
    ((a.snd.snd.apply 0).neg).smul ((H.run d a m).pull H.toStock)

theorem hol_seat (d : p.Deep z) : HolAt k.seat z :=
  at_swell H.toScale fun _ a m => (H.run d a m).entry H.toKit

theorem chest (d : p.Deck z) : Chest (k.target z) :=
  ((H.seat d).outside H.toSound).chest

theorem holQ_target (d : p.Deck z) : HolAt k.Q (k.target z) :=
  ⟨_, H.holQ _ (H.chest d)⟩

theorem hol_tail (d : p.Deep z) : HolAt k.tail z :=
  ((HolAt.id.snd.snd.apply 0).neg).mul ((H.holQ_target d.deck).comp (H.at_target d))

theorem small_tail (d : p.Deep z) (f : z.foot=z) : Vanish k.tail z := by
  obtain ⟨a, b⟩ := H.jet _ (H.chest d.deck) (k.target_foot f)
  let t := H.holQ_target d.deck
  let g := H.at_target d
  have c : HolAt C z := (HolAt.id.snd.snd.apply 0).neg
  unfold tail
  refine ⟨mul_eq_zero_of_right _ a, fun v => ?_⟩
  rw [c.difZ_mul (t.comp g), t.difZ_comp g, b, a, mul_zero, mul_zero, add_zero]

theorem leaf {G : Pot}
    (d : p.Deep z) (f : z.foot=z)
    (h : HolAt G (k.seat z))
    (n : ∀ᶠ y in nhdsZ z, k.Check G y)
    (a : k.Buoyant p (G (k.seat z)) z) :
    Leaf p (k.lens.defect G) z := by
  let q := H.hol_tail d
  let s := H.small_tail d f
  obtain ⟨_, b, r, e⟩ := factor (h.comp (H.hol_seat d)) (H.hol_tip d)
    (H.hol_head d) q a.1 s.1 (k.defect_eq G) n
  obtain ⟨v, l⟩ := quadratic_factor q b s e
  exact ⟨v, fun _ _ _ _ => by rw [l, r]; exact a.2 _ _ _ _⟩

end Ships

theorem Echo.onKeel {b : Lens K} (H : Echo p k r b) {G : Pot} {min}
    (a : OnKeel k.lens p G min) : OnKeel b p G min := by
  intro z f u e
  refine (a z f u e).congr (((H.deep f).eventually H.toScale).mono fun y d => ?_)
  rw [Lens.defect, Lens.defect, H.x_eq d, H.mom_eq d, H.sigma_eq d, H.ham_eq d]

end Helm

/-! ## Reading the donor quadratic comparison -/

omit [Request] [Design] [Block]

namespace Soundings

theorem normal_I (z : TS K) (a c t : K) : TS.I (z+t • normal a c) = z.I := by
  simp only [TS.I, normal, Prod.snd_add, Prod.fst_add, Prod.smul_snd, Prod.smul_fst,
    Pi.add_apply, Pi.smul_apply, vec3_0, vec3_2, smul_zero, add_zero]

theorem d_line {f : TS K → K} {z v A B C}
    (e : ∀ t, f (z+t • v) = A+t*(B+t*C)) : difZ f z v = B := by
  rw [← difZ_line, funext e]
  let h := HasDifZ.id (x:=(0:K)) (v:=1)
  rw [((HasDifZ.const A).add (h.mul ((HasDifZ.const B).add (h.mul (.const C))))).difZ]
  karith

theorem d_quadratic (z : TS K) (a c) :
    difZ Tor.initialQ z (normal a c) =
      principal z.I a c (z.2.1 1 - 3) (z.2.2 1) := by
  apply d_line (A:=Tor.initialQ z) (C:=principal z.I a c a c / 2)
  intro t
  rw [Tor.initialQ, normal_I, Tor.initialQ, principal, principal, Tor.nu, one_div, weight]
  simp only [normal, Prod.snd_add, Prod.fst_add, Prod.smul_snd, Prod.smul_fst,
    Pi.add_apply, Pi.smul_apply, vec3_1, smul_eq_mul, div_eq_mul_inv, _root_.mul_inv_rev]
  karith

theorem principal_eq (z : TS K) (a c b d) :
    quadratic Tor.initialQ z (normal a c) (normal b d) = principal z.I a c b d := by
  apply d_line (A:=principal z.I a c (z.2.1 1 - 3) (z.2.2 1)) (C:=0)
  intro t
  rw [d_quadratic, normal_I]
  simp only [principal, normal, Prod.snd_add, Prod.fst_add, Prod.smul_snd, Prod.smul_fst,
    Pi.add_apply, Pi.smul_apply, vec3_1, smul_eq_mul, div_eq_mul_inv]
  karith

theorem normal_price {a c : K} (h : Price 0 a) (g : Price 0 c) : Price 0 (normal a c) :=
  Price.pair .zero (.pair (TS.three .zero h .zero) (TS.three .zero g .zero))

theorem quadratic_price [ArcTheory] {f g : TS K → K} {r p z v w}
    (a : Hol f (disc r z)) (b : Hol g (disc r z))
    (h : ∀ y ∈ disc r z, Price p (f y-g y)) (i : Price 0 v) (j : Price 0 w) :
    Price (p-2*r) (quadratic f z v w - quadratic g z v w) := by
  have c := a.hol_difZ_const (.disc ..) v
  have d := b.hol_difZ_const (.disc ..) v
  have k : ∀ y ∈ disc r z, Price (p+0-r) (difZ f y v - difZ g y v) := by
    intro y e
    rw [← (a.at_disc e).difZ_sub (b.at_disc e)]
    exact (a.sub b).price_difZ_disc h e i
  rw [quadratic, quadratic, ← (c.at_disc mem_disc_self).difZ_sub (d.at_disc mem_disc_self)]
  exact ((c.sub d).price_difZ_disc k mem_disc_self j).mono (by karith)

theorem initial_hol [ArcTheory] [ElemTheory] {z : TS K} (h : z.Crown) :
    Hol Tor.initialQ (disc 0 z) :=
  let i := Hol.id (A:=TS K) (U:=disc 0 z)
  have j : Hol TS.I (disc 0 z) := TS.fringe_I.hol TS.cozy_daylight h
  have r := (i.snd.fst.apply 1).sub (.const 3)
  have p := (Hol.const 3).mul ((i.snd.snd.apply 1).pow 2)
  have q y (m : y ∈ disc 0 z) : ExactPrice 0 (2*y.I) := by kgrow [(h.near m).I_exact]
  (Hol.const _).mul ((p.div ((Hol.const 2).mul j) q).sub
    ((j.mul (r.pow 2)).div (p:=0) (.const _) (fun _ _ => by kgrow [])))

end Soundings

end

variable [Request] [Design] [Block] [Bridge]

namespace Trip

open Helm G.Tor
variable (d : Trip) {z : TS K}

theorem tail_regular (h : standard.Deep z) :
    Hol d.k.tail (disc width z) := by
  rw [← w]
  intro y a m
  let r := d.ships.run h a (fun _ hy => Port.Mist.disc standard_scale (m hy))
  have o := r.out d.stock
  have g := d.holQ (r.head.outside (k:=d.k) sound).chest.well
  exact (a.snd.snd.apply 0).neg.mul (g o.arc (fun _ => o.mist))

theorem equi_quadratic (h : standard.Deck z) :
    C z * initialQ (d.k.target z) = initialQ z := by
  unfold initialQ
  rw [← d.ships.target_I h, ← Ships.target_pr (k:=d.k) h, target_r]
  have m (p r : K) : 3 * (C z*p)^2 / (2*(C z*r)) = C z * (3*p^2/(2*r)) := by
    rw [mul_left_comm 2 (C z), mul_pow, pow_two (C z), mul_assoc (C z),
        mul_left_comm 3 (C z), mul_div_mul_left _ _ h.Cpos.ne',
        mul_left_comm 3 (C z), mul_div_assoc]
  rw [m]
  karith

theorem tail_price (h : standard.Deck z) :
    Price (2*width + s 295) (d.k.tail z - initialQ z) := by
  rw [← d.equi_quadratic h, tail, ← mul_sub]
  let g := d.ships.seat h
  have a : d.aperture ≤ 2 := d.opening.trans (by karith)
  exact ((C_price g).mul (d.form.quadratic _ (d.out_far g a))).mono (by unfold width; eprice [])

theorem tail_hessian (h : standard.Deep z)
    {a c b t : K} (ha : Price 0 a) (hc : Price 0 c) (hb : Price 0 b) (ht : Price 0 t) :
    Price (s 295) (quadratic d.k.tail z (normal a c) (normal b t) - principal z.I a c b t) := by
  rw [← principal_eq]
  exact (quadratic_price (d.tail_regular h)
    ((Soundings.initial_hol h.deck.crown).mono (disc_anti Crest.width_pos.le))
    (fun _ g => d.tail_price (deep_disc h g).deck)
    (normal_price ha hc) (normal_price hb ht)).mono (by karith)

theorem buoy_of_ratio (h : standard.Deep z) {g}
    (taut : Taut g (d.k.tip z) (d.k.head z))
    (r : Price (s 260) (Soundings.ratio g (d.k.tip z) (d.k.head z) - 1)) :
    d.k.Buoyant standard g z := by
  refine ⟨taut, fun a c b t u v w x => ?_⟩
  have ha : Price 0 a := Price.one.of_abs_le (by rwa [abs_one])
  have hb : Price 0 b := Price.one.of_abs_le (by rwa [abs_one])
  have hc : Price 0 c := Price.one.of_abs_le (by rwa [abs_one])
  have ht : Price 0 t := Price.one.of_abs_le (by rwa [abs_one])
  have i : Price 0 (principal z.I a c b t) := by
    unfold principal weight
    kgrow [h.deck.crown.I_exact, ha, hb, hc, ht]
  rw [standard_pow]
  let n := d.tail_hessian h ha hc hb ht
  have m := price_of_diff (n.mono (by eprice [])) i
  have k := ((m.mul r).add (n.mono (by eprice []))).high
    (show (s 258:ℝ) < 0 + s 260 by eprice [])
  rw [mul_sub, mul_one, sub_add_sub_cancel] at k
  exact k.abs_lt_mon

/-! ## Positive cone in the comparison region -/

open Shoal

def basis : Pot := chart polar (Screen.schwarz 1)
def lapse (x : KV 4) := (x 2)^2 / KerrK.delta 0 (x 2)

structure Anchorage (x : KV 4) : Prop where
  price : Price 0 (basis x)
  det : Low 0 (basis x).det
  positive : 0 < lapse x
  exactCost : ExactPrice 0 (lapse x)
  clock (v) : pair (basis x) du v = -(lapse x * v 0)

private theorem anchor {x} (h : x ∈ Aurora.yard) : Anchorage x := by
  obtain ⟨a, b⟩ := yard_range h
  have r := yard_patch h
  have s := polar_jac (yard_price h)
  have r₀ : 2.1 ≤ srad (polar x) := by rw [srad_polar r]; karith [a]
  have g := schwarz_eq (x:=polar x) (by karith [r₀])
  have e : |(0:K)| < 1 := by rw [abs_zero]; karith
  have f := (KerrK.rplus_le 0).trans_lt (by karith [a] : 2 < x 2)
  have p : basis x = KerrK.polarBL 0 x := by
    rw [basis, chart, g, jac_polar, KerrK.polar_bl e r f]
  have d : 1 ≤ KerrK.delta 0 (x 2) := by unfold KerrK.delta; karith [a, sq_nonneg (x 2-3)]
  refine ⟨?_, ?_, div_pos (pow_pos (by karith [a]) _) (by karith [d]), ?_, ?_⟩
  · rw [basis, chart, g]
    have p := KerrK.price_bl (a:=0) (by rw [abs_zero]; karith) r₀
    have st : Price 0 (Cal.Jac polar x)ᵀ := fun i j => s j i
    exact ((st.mul p).mul s).mono (by karith)
  · rw [p, KerrK.det_polarBL e r f, KerrK.sigmaPolar,
        show (0:K)^2 = 0 by karith, zero_mul, add_zero]
    kgrow [a, cos_bound (y:=x 3) (by karith [h.2])]
  · have l : Price 0 (KerrK.delta 0 (x 2)) := by unfold KerrK.delta; kgrow [yard_price h]
    unfold lapse; kgrow [a, d, l, yard_price h]
  · intro v
    rw [p, time_pair, KerrK.inv_polarBL e r f]
    simp only [KerrK.polarInvBL, show (0:K)^2 = 0 by karith, mul_zero, zero_mul, zero_div, add_zero]
    rw [Matrix.mulVec, dotProduct, Fin.sum_univ_four]
    change (-((x 2)^2) / _) * _ + 0 * _ + 0 * _ + 0 * _ = _
    rw [zero_mul, zero_mul, zero_mul, add_zero, add_zero, add_zero, neg_div, neg_mul]
    rfl

omit [Bridge] in
private theorem one (i : Fin 4) : Price 0 (Pi.single i 1 : KV 4) := by
  intro j; rw [Pi.single_apply]
  split
  · exact Price.one
  exact Price.zero

structure Moor (x : KV 4) (g : KMat 4 4) : Prop where
  det : Low 0 g.det
  compare {w v} : Price (s 260) (w-du) → Price 0 v →
    Price (s 260) (pair g w v - -(lapse x * v 0))

private theorem Anchorage.moor {x g} (h : Anchorage x)
    (c : Price (s 260) (g-basis x)) : Moor x g := by
  have a := c.high (show 0 < (s 260:ℝ) by eprice [])
  have d := low_det_stable h.price h.det a
  have u := ((price_of_diff a.price h.price).matrix_invZ d).mono (show 0 ≤ _ by karith)
  have t := (h.price.matrix_invZ h.det).mono (show 0 ≤ _ by karith)
  have p : Price (s 260) (g⁻¹-(basis x)⁻¹) := by
    rw [Matrix.inv_sub_inv]
    · exact ((u.mul c.sub_symm).mul t).mono (by karith)
    · rw [isUnit_iff_isUnit_det, isUnit_iff_isUnit_det]
      exact iff_of_true d.ne_zero.isUnit h.det.ne_zero.isUnit
  refine ⟨d, fun {w v} m n => ?_⟩
  rw [← h.clock v]
  apply Price.sub_trans (b:=pair g du v)
  · unfold pair
    rw [← sub_dotProduct]
    exact (m.dotZ (u.mulVec n)).mono (by karith)
  · unfold pair
    rw [← dotProduct_sub, ← sub_mulVec]
    exact ((one 0).dotZ (p.mulVec n)).mono (by karith)

omit [Bridge] in
private theorem low' {x y : K} (h : Price (s 260) (x-y)) (l : Low 0 y) : Low 0 x :=
  add_sub_cancel y x ▸ l.add (h.high (by eprice []))

omit [Bridge] in
private theorem positive' {x y : K} (h : Price (s 260) (x-y)) (l : Low 0 y) (p : 0 < y) :
    0 < x := by
  have e := (abs_lt.mp ((h.high (by eprice [])).abs_lt l)).1
  rw [abs_of_pos p] at e
  karith [e]

private theorem Anchorage.taut {x g h β} (a : Anchorage x)
    (c : Price (s 260) (g-basis x))
    (t : Price (s 260) (h-du)) (b : Price 0 β)
    (l : Low 0 (β 0)) (p : β 0 < 0) :
    Taut g h β ∧ Price (s 260) (Soundings.ratio g h β-1) := by
  have m := a.moor c
  have L {v : K} (k : Low 0 v) : Low 0 (-(lapse x * v)) := by kgrow [a.exactCost, k]
  have j := m.compare t b
  have n : Price (s 260) (du - (du : KV 4)) := by rw [sub_self]; exact .zero
  have u := m.compare n b
  have d := low' u (L l)
  have h₀ := price_of_diff (t.mono (by eprice [])) (one 0)
  have e : Low 0 ((du : KV 4) 0) := by rw [du, Pi.single_eq_same]; kgrow []
  have q := neg_pos.mpr (mul_neg_of_pos_of_neg a.positive p)
  refine ⟨⟨m.det.ne_zero, (low' (m.compare t h₀) (L (low' (t 0) e))).ne_zero,
    (low' (m.compare n (one 0)) (L e)).ne_zero,
    positive' u (L l) q, positive' j (L l) q⟩, ?_⟩
  rw [Soundings.ratio, ← div_self d.ne_zero, ← sub_div]
  exact ((j.sub_trans u.sub_symm).div d).mono (by karith)

theorem tip_price (h : standard.Deck z) : Price (s 260) (d.k.tip z - du) := by
  intro i
  rw [← mul_one ((d.k.tip z-(du:KV 4)) i), ← dotProduct_single, sub_dotProduct,
      tip, mulVec_transpose, ← dotProduct_mulVec, ← dotProduct_sub]
  exact ((one 0).dotZ (d.J_near (d.ships.seat h) (one i))).mono (by eprice [])

theorem head_price (h : standard.Deck z) :
    Price 0 (d.k.head z) ∧ Low 0 (d.k.head z 0) ∧ d.k.head z 0 < 0 := by
  let β := d.k.head z
  have i := h.crown
  have f := d.freq_cost (q:=(z.1, z.c)) (Price.one.of_le i.c_pos.le i.c_le)
  have a : Price (s 260) (-β 0 - z.I*weight) := by
    rw [← sub_add_sub_cancel _ (z.I*d.k.lens.freq (z.1, z.c)) _, ← mul_sub]
    exact ((d.sigma_cost h).mono (by eprice [])).add
      ((i.I_exact.price.mul f).mono (by eprice []))
  have W : ExactPrice 0 (z.I*weight) := by kgrow [weight_bounds.1, weight_bounds.2, i.I_exact]
  refine ⟨?_, ?_, neg_pos.mp (positive' a W.low (mul_pos i.I_pos (by karith [weight_bounds.1])))⟩
  · intro j; refine Fin.cases ?_ (fun j => ?_) j
    · rw [← neg_neg (d.k.head z 0)]
      exact (price_of_diff (a.mono (by eprice [])) W.price).neg
    · exact price_of_diff (((d.mom_cost h).mono (by eprice [])) j) ((h.well sound).mom j)
  · rw [← neg_neg (d.k.head z 0)]
    exact (low' a W.low).neg

theorem day_seat (h : standard.Deck z) : d.k.seat z ∈ Legacy.day := by
  have g := (d.ships.seat h).shallow d.kit
  refine ⟨g.1, ?_⟩
  rw [← standard_s]
  exact g.2

theorem buoyant (h : standard.Deep z) {g}
    (c : Price (s 260) (g-basis (d.k.seat z))) :
    d.k.Buoyant standard g z :=
  let a := anchor (Fore.day_yard (d.day_seat h.deck))
  let b := d.head_price h.deck
  let t := a.taut c (d.tip_price h.deck) b.1 b.2.1 b.2.2
  d.buoy_of_ratio h t.1 t.2

theorem day_bright {x} (h : x ∈ Legacy.day) :
    Price (s 260) (bright x - basis x) := by
  have a := Tack.Tied.continuation _ h
  have i := Fore.day_yard h
  have b := chart_cost (polar_jac (yard_price i)) (early_price (yard_maps i))
  exact (a.mono (by
    unfold width; eprice [Morn.Ready.toll_large])).sub_trans (b.mono (by eprice []))

/-! ## Stationary application -/

theorem day_check (h : standard.Deck z) : day.k.Check bright z := by
  refine ⟨Tack.Tied.symm _ (day.day_seat h), ?_⟩
  let y := day.k.old z
  let u := day.k.target z
  let g := Aurora.round y.loc
  let J := day.k.J (day.k.sit z)
  have e : bright (day.k.seat z) = Jᵀ * ((1:K) • g) * J := by
    have l : y.loc = day.k.pass (day.k.seat z) := ktx_ksp (n:=3) (day.k.pass (day.k.seat z))
    unfold g
    rw [l, one_smul]
    rfl
  apply pull_null e one_pos (α:=K.sqrt) (fun _ p => K.sq_sqrt (K.sqrt_pos.mp p).le)
      (q:=day.k.Q u) (v:=day.k.cov (day.k.sit z)) _ h.Cpos
  intro s a
  rw [residual_K _ s a]
  have oy := day.old_shore (day.ships.seat h) (day.opening.trans (by karith))
  have k : day.b.pkl Aurora.round day.k.A day.k.Q y = 0 := by
    rw [day_A]
    exact day.form.equation _ oy
  have cast : y.castTo day.k.A = u := day.ships.cast h
  rw [Booth.pkl_eq, cast, Booth.target, sub_eq_zero] at k
  rw [Helm.cov, ksp_ktx]
  change OpticK.root g (y.2.2 + (gradTS day.k.A y).2.1) +
    ((gradTS day.k.A y).1 - u.I * day.k.f (u.1, u.c)) = _
  rw [day_f, ← add_sub_assoc]
  unfold g
  rw [k]
  exact add_sub_cancel_left _ _

theorem day_keel : OnKeel day.k.lens standard bright 0.08 := by
  intro z hz _ f
  have g := standard_scale.deep hz
  have a := day.day_seat g.deck
  exact day.ships.leaf g f ⟨_, Tack.Tied.clear _ a⟩
    ((g.eventually standard_scale).mono fun _ h => day_check h.deck)
    (day.buoyant g (day_bright a))

end Trip

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Harbor
