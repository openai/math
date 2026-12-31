module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.G.GeoTorRotor
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseFixedPrice
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.KArith

/-!
# Symmetries of optical problems

Several transformations of the optical variables will occur both in
formulating invariant problems and in solving them:

* action of positive scalars on momenta;
* shifts in longitude and time;
* reversal of latitude;
* reversal of time accompanied by a reversal of longitude.

Here we treat them together. `Motion.Law S k f` says f transforms
by a scalar k through S. The action by a motion is affine,
conformally symplectic at fixed time.

We include a Picard lemma for finding an optical field with such
symmetries.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.G.Tor

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

open ZoomCalc Set
open scoped FastAdd

variable [Zoom]

/-- Signs for time/longitude and latitude, shifts for time/longitude,
and positive momentum scale. -/
structure Motion where
  e : K
  d : K
  t : K
  φ : K
  l : K
  e_sq : e ^ 2 = 1
  d_sq : d ^ 2 = 1
  pos : 0 < l

namespace Motion

variable (m : Motion)

def sx : KV 3 := vec3 m.e 1 m.d

def sp (i : Fin 3) : K := (m.l * m.e) * m.sx i

def act (z : TS K) : TS K :=
  (m.e*z.1 + m.t, (fun i => m.sx i * z.2.1 i) + vec3 m.φ 0 0,
    fun i => m.sp i * z.2.2 i)

/-- Transformation law on pairs of related points (we only ask
that both lie in the specified domain). -/
def Law (S : Set (TS K)) (k : K) (f : TS K → K) : Prop :=
  ∀ ⦃z⦄, z ∈ S → m.act z ∈ S → f (m.act z) = k * f z

end Motion

variable {m : Motion} {S T : Set (TS K)} {f g : TS K → K} {k : K}

namespace Motion.Law

theorem mono (h : m.Law S k f) (i : T ⊆ S) : m.Law T k f :=
  fun _ hx hy => h (i hx) (i hy)

theorem congr (h : m.Law S k f) (e : EqOn f g S) : m.Law S k g :=
  fun _ hx hy => by rw [← e hx, ← e hy]; exact h hx hy

theorem zero : m.Law S k 0 :=
  fun _ _ _ => (mul_zero _).symm

theorem add (h : m.Law S k f) (j : m.Law S k g) :
    m.Law S k (fun x => f x + g x) :=
  fun _ hx hy => by beta_reduce; rw [h hx hy, j hx hy, mul_add]

theorem sub (h : m.Law S k f) (j : m.Law S k g) :
    m.Law S k (fun x => f x - g x) :=
  fun _ hx hy => by beta_reduce; rw [h hx hy, j hx hy, mul_sub]

theorem smul (h : m.Law S k f) (a : K) :
    m.Law S k (fun x => a * f x) :=
  fun _ hx hy => by beta_reduce; rw [h hx hy, mul_left_comm]

end Motion.Law

/-! ## Picard lemma -/

/-- The hypothesis that will serve as our basic invariant:
given price through the pad, and law of a degree-one Hamiltonian
for the symmetries specified. -/
structure Ribbon (P : Pad (TS K)) (o : Set Motion) (p : ℝ) (f : TS K → K) : Prop
    extends Fringe P p f where
  law {a : Motion} : a ∈ o → a.Law P.s a.l f

namespace Ribbon
open scoped RealArith

variable {P : Pad (TS K)} {o : Set Motion} {p q : ℝ}

theorem zero : Ribbon P o p 0 :=
  ⟨.const .zero, fun _ => .zero⟩

theorem mono (h : Ribbon P o p f) (l : q ≤ p) :
    Ribbon P o q f :=
  ⟨h.toFringe.mono l,h.law⟩

theorem reprice (h : Ribbon P o p f) (l : ∀ x ∈ P.s, Price q (f x)) :
    Ribbon P o q f :=
  ⟨h.toFringe.reprice l,h.law⟩

theorem add (h : Ribbon P o p f) (j : Ribbon P o p g) :
    Ribbon P o p (f + g) :=
  ⟨h.toFringe.add j.toFringe, fun a => (h.law a).add (j.law a)⟩

theorem sub (h : Ribbon P o p f) (j : Ribbon P o p g) :
    Ribbon P o p (f - g) :=
  ⟨h.toFringe.sub j.toFringe, fun a => (h.law a).sub (j.law a)⟩

theorem smul (h : Ribbon P o p f) {c : K} (j : Price q c) :
    Ribbon P o (q+p) (c • f) :=
  ⟨(Fringe.const j).mul h.toFringe, fun a => (h.law a).smul c⟩

theorem line (h : Ribbon P o p f) (j : Ribbon P o p g) {c : K} (k : Price 0 c) :
    Ribbon P o p (f + c • g) :=
  h.add ((j.smul k).mono (zero_add _).ge)

theorem limit (h : ∀ r, ∃ g, Ribbon P o p g ∧ ∀ x ∈ P.s, Price r (g x - f x)) :
    Ribbon P o p f where
  toFringe := .limit fun r => let ⟨_,a,b⟩ := h r; ⟨_,a.toFringe,b⟩
  law {a} m := by
    intro x hx hy
    refine eq_of_price fun r => ?_
    obtain ⟨s,w⟩ := exists_price a.l
    obtain ⟨_,j,k⟩ := h (max r (r-s))
    apply ((k _ hy).sub_symm.mono (le_max_left ..)).sub_trans
    rw [j.law m hx hy, ← mul_sub]
    exact (w.mul ((k _ hx).mono (le_max_right ..))).mono (by rarith)

open Filter

/-- Picard with an additional closed invariant.
The main hypothesis is an improved bound (relative to a fixed
source), for all inputs satisfying the basic invariant. Thanks
to analyticity on lines we get Lipschitz estimates without further
assumptions, even on the dependence of the operation on the values
off the pad. -/
theorem picard_extra [ArcTheory] (op : (TS K → K) → TS K → K)
    (src : TS K → K) (gap : p < q)
    (gain : ∀ ⦃f⦄, Ribbon P o p f → ∀ x ∈ P.s, Price q (op f x - src x))
    (arc : ∀ ⦃f g⦄, Ribbon P o p f → Ribbon P o p g → ∀ x ∈ P.s,
      Arc (fun t => op (f + t • g) x))
    (extra : (TS K → K) → Prop)
    (zero : extra 0)
    (step : ∀ ⦃f⦄, Ribbon P o p f → extra f → Ribbon P o p (op f) ∧ extra (op f))
    (limit : ∀ ⦃f⦄, Ribbon P o p f →
      (∀ r, ∃ g, Ribbon P o p g ∧ extra g ∧ ∀ x ∈ P.s, Price r (g x - f x)) → extra f) :
    ∃ f, Ribbon P o p f ∧ extra f ∧ EqOn (op f) f P.s := by
  let d := q-p
  have pos : 0 < d := sub_pos.mpr gap
  let cut (f : TS K → K) := fun x : P.s => f x
  have lip {f g r} (h : Ribbon P o p f) (j : Ribbon P o p g)
      (k : Price r (cut f - cut g)) :
      Price (r+d) (cut (op f) - cut (op g)) := by
    intro x
    change Price _ (op f x - op g x)
    rcases le_or_gt r p with l|l
    · exact ((gain h x x.2).sub_trans (gain j x x.2).sub_symm).mono (by unfold d; rarith [l])
    have t := (h.sub j).reprice (q := r) fun z hz => k ⟨z,hz⟩
    have t := (t.smul (Price.mon (-(r-p)))).mono (q := p) (by rarith)
    have a := ((arc j t x x.2).sub (.const (src x))).price_sub
      (fun _ ht => gain (j.line t (High.price ht)) x x.2)
      ((Price.mon _).high (sub_pos.mpr l))
      zero_mem_delta (q := r-p) (by rw [sub_zero]; exact .mon _)
    rw [sub_sub_sub_cancel_right, zero_smul, add_zero, mon_neg,
      smul_inv_smul₀ (mon_pos _).ne', add_sub_cancel] at a
    exact a.mono (by unfold d; rarith)

  let seq (n : ℕ) := op^[n] (0 : TS K → K)
  have ok (n) : Ribbon P o p (seq n) ∧ extra (seq n) := by
    induction n with
    | zero => exact ⟨.zero, zero⟩
    | succ n ih => unfold seq; rw [Function.iterate_succ']; exact step ih.1 ih.2
  have suc (n) : seq (n+1) = op (seq n) := Function.iterate_succ_apply' ..
  have c : PriceCauchy (fun n => cut (seq n)) := by
    have bound (n : ℕ) : Price (p+n*d) (cut (seq (n+1)) - cut (seq n)) := by
      induction n with
      | zero =>
        rw [Nat.cast_zero, zero_mul, add_zero]
        exact fun x => ((ok 1).1.sub (ok 0).1).price x.2
      | succ n ih =>
        rw [Nat.cast_succ, add_mul, one_mul, ← add_assoc]
        rw [suc n, suc (n+1)]
        exact lip (ok _).1 (ok _).1 ih
    refine priceCauchy_of_succ fun r => ?_
    filter_upwards [tendsto_natCast_atTop_atTop.eventually
      (eventually_ge_atTop ((r-p)/d))] with n hn
    exact (bound n).mono (sub_le_iff_le_add'.mp ((div_le_iff₀ pos).mp hn))

  obtain ⟨y,hy⟩ := c.complete
  classical
  let f x := if h : x ∈ P.s then y ⟨x,h⟩ else 0
  have e : cut f = y := funext fun x => dite_eq_left x.2
  rw [← e] at hy
  have i : Ribbon P o p f := .limit fun r =>
    let ⟨n,h⟩ := (hy r).exists
    ⟨_,(ok n).1,fun x hx => h ⟨x,hx⟩⟩
  refine ⟨f,i,limit i (fun r => ?_),?_⟩
  · obtain ⟨n,h⟩ := (hy r).exists
    exact ⟨_,(ok n).1,(ok n).2,fun x hx => h ⟨x,hx⟩⟩
  have k : cut (op f) = cut f := eq_of_price fun r => by
    obtain ⟨n,a,b⟩ := ((hy r).and ((tendsto_add_atTop_nat 1).eventually (hy r))).exists
    simp only [suc n] at b
    exact ((lip (ok n).1 i a).sub_symm.mono (by rarith [pos])).sub_trans b
  exact fun x hx => congrFun k ⟨x,hx⟩

theorem picard [ArcTheory] (op : (TS K → K) → TS K → K)
    (src : TS K → K) (gap : p < q)
    (step : ∀ ⦃f⦄, Ribbon P o p f → Ribbon P o p (op f) ∧
      ∀ x ∈ P.s, Price q (op f x - src x))
    (arc : ∀ ⦃f g⦄, Ribbon P o p f → Ribbon P o p g → ∀ x ∈ P.s,
      Arc (fun t => op (f + t • g) x)) :
    ∃ f, Ribbon P o p f ∧ EqOn (op f) f P.s :=
  let ⟨_,i,_,e⟩ := picard_extra op src gap (fun _ h => (step h).2) arc
    (fun _ => True) trivial (fun _ h _ => ⟨(step h).1,trivial⟩) (fun _ _ _ => trivial)
  ⟨_,i,e⟩

end Ribbon

/-! ## Pointwise formulas -/

namespace Motion
open scoped KArith

open Filter TS
variable (m) (z : TS K)

theorem e_or : m.e = 1 ∨ m.e = -1 := sq_eq_one_iff.mp m.e_sq
theorem d_or : m.d = 1 ∨ m.d = -1 := sq_eq_one_iff.mp m.d_sq

theorem sx_sq (i) : m.sx i ^ 2 = 1 := by
  fin_cases i
  exact m.e_sq
  exact one_pow _
  exact m.d_sq

theorem sp_sx (i) : m.sp i * m.sx i = m.l * m.e := by
  rw [sp, mul_assoc, ← sq, m.sx_sq, mul_one]

theorem e_ne : m.e ≠ 0 := by rcases m.e_or with h|h <;> simp [h]
theorem sx_ne (i) : m.sx i ≠ 0 := by
  rcases sq_eq_one_iff.mp (m.sx_sq i) with h|h <;> simp [h]

theorem sp_ne (i) : m.sp i ≠ 0 :=
  mul_ne_zero (mul_ne_zero m.pos.ne' m.e_ne) (m.sx_ne i)

def lin (v : TS K) : TS K :=
  (m.e*v.1, (fun i => m.sx i * v.2.1 i), fun i => m.sp i * v.2.2 i)

theorem lin_tick : m.lin tick = m.e • tick := by
  simp [lin, tick]
  rfl

theorem lin_ex (i) : m.lin (ex i) = m.sx i • ex i := by
  ext
  all_goals simp [lin, ex, Pi.single_apply, mul_ite]
  split
  · subst_vars; rfl
  · rfl

theorem lin_ep (i) : m.lin (ep i) = m.sp i • ep i := by
  ext
  all_goals simp [lin, ep, Pi.single_apply, mul_ite]
  split
  · subst_vars; rfl
  · rfl

theorem act_add (v) : m.act (z+v) = m.act z + m.lin v := by
  ext
  all_goals simp [act, lin, mul_add, add_right_comm]

theorem lin_smul (a : K) (v) : m.lin (a • v) = a • m.lin v := by
  ext
  all_goals simp [lin, mul_left_comm _ a]

theorem hasDifZ_act (v) : HasDifZ m.act z v (m.lin v) := by
  intro p; refine ⟨0, fun _ _ h => ?_⟩
  rw [act_add, add_sub_cancel_left, lin_smul, inv_smul_smul₀ h, sub_self]
  exact .zero

theorem holAt_act : HolAt m.act z :=
  let p := HolAt.id (x := z)
  (((HolAt.const _).mul p.fst).add (.const _)).pair
    (((holAt_pi_iff.mpr fun i => (HolAt.const _).mul (p.snd.fst.apply i)).add (.const _)).pair
      (holAt_pi_iff.mpr fun i => (HolAt.const _).mul (p.snd.snd.apply i)))

/-- Local transformation law between two fields. -/
structure Link (k : K) (f g : TS K → K) (z : TS K) : Prop where
  left : HolAt f z
  right : HolAt g (m.act z)
  law : ∀ᶠ y in nhdsZ z, g (m.act y) = k * f y

section
variable [ArcTheory] {m z}

theorem Law.link (h : m.Law S k f) (x : S ∈ nhdsZ z) (y : S ∈ nhdsZ (m.act z))
    (a : HolAt f z) (b : HolAt f (m.act z)) : m.Link k f f z := by
  refine ⟨a,b,?_⟩
  filter_upwards [x,(m.holAt_act z).contAtZ.tendsto y] with _ hx hy
  exact h hx hy

namespace Link

theorem slope (h : m.Link k f g z) (v) :
    difZ g (m.act z) (m.lin v) = k * difZ f z v := by
  rw [← ((m.hasDifZ_act z v).comp h.right).difZ, difZ_congr h.law,
    ((HasDifZ.const k).mul (h.left.hasDifZ v)).difZ, zero_mul, zero_add]

theorem tick (h : m.Link k f g z) :
    m.e * (gradTS g (m.act z)).1 = k * (gradTS f z).1 := by
  have e := h.slope TS.tick
  rw [lin_tick, h.right.difZ_dir_smul] at e
  exact e

theorem ex (h : m.Link k f g z) (i) :
    m.sx i * (gradTS g (m.act z)).2.1 i = k * (gradTS f z).2.1 i := by
  have e := h.slope (TS.ex i)
  rw [lin_ex, h.right.difZ_dir_smul] at e
  exact e

theorem ep (h : m.Link k f g z) (i) :
    m.sp i * (gradTS g (m.act z)).2.2 i = k * (gradTS f z).2.2 i := by
  have e := h.slope (TS.ep i)
  rw [lin_ep, h.right.difZ_dir_smul] at e
  exact e

variable (h : m.Link (m.l*m.e) f g z)
include h

theorem grad_t :
    (gradTS g (m.act z)).1 = m.l * (gradTS f z).1 := by
  apply mul_left_cancel₀ (m.e_ne)
  rw [h.tick]; karith

theorem grad_x (i) :
    (gradTS g (m.act z)).2.1 i = m.sp i * (gradTS f z).2.1 i := by
  apply mul_left_cancel₀ (m.sx_ne i)
  rw [h.ex, ← mul_assoc (m.sx i), mul_comm (m.sx i), m.sp_sx]

theorem grad_p (i) :
    (gradTS g (m.act z)).2.2 i = m.sx i * (gradTS f z).2.2 i := by
  apply mul_left_cancel₀ (m.sp_ne i)
  rw [h.ep, ← mul_assoc (m.sp i), m.sp_sx]

theorem cast :
    castTo g (m.act z) = m.act (castTo f z) := by
  refine Prod.ext rfl (Prod.ext (funext fun i => ?_) rfl)
  change _ + (gradTS g (m.act z)).2.2 i = _
  rw [h.grad_p]
  simp only [act, castTo, Pi.add_apply]
  karith

omit h in
theorem ham (h : m.Link m.l f g z) :
    TS.ham g (m.act z) = m.e • m.lin (TS.ham f z) := by
  ext i
  · simp [TS.ham, lin]
  · simp only [TS.ham, lin, Prod.smul_snd, Prod.smul_fst, Pi.smul_apply, smul_eq_mul]
    apply mul_left_cancel₀ (m.sp_ne i)
    rw [h.ep, mul_left_comm _ m.e, ← mul_assoc (m.sp i), m.sp_sx]
    rcases m.e_or with h|h <;> simp [h]
  · simp only [TS.ham, lin, Prod.smul_snd, Pi.smul_apply, smul_eq_mul, Pi.neg_apply]
    apply mul_left_cancel₀ (m.sx_ne i)
    rw [mul_neg, h.ex, mul_left_comm _ m.e, ← mul_assoc (m.sx i),
      mul_comm (m.sx i), m.sp_sx]
    rcases m.e_or with h|h <;> simp [h]

end Link
end

/-! ## Angular coordinates -/

theorem t_act : (m.act z).1 = m.e * z.1 + m.t := rfl
theorem φ_act : (m.act z).2.1 0 = m.e * z.2.1 0 + m.φ := rfl
theorem r_act : (m.act z).2.1 1 = z.2.1 1 :=
  (add_zero _).trans (one_mul _)
theorem y_act : (m.act z).2.1 2 = m.d * z.2.1 2 := add_zero _
theorem pφ_act : (m.act z).2.2 0 = m.l * z.2.2 0 := by
  change m.l * m.e * m.e * _ = _
  rw [mul_assoc m.l, ← sq, m.e_sq, mul_one]

theorem pr_act : (m.act z).2.2 1 = m.l * m.e * z.2.2 1 := by
  change _ * 1 * _ = _
  rw [mul_one]
theorem py_act : (m.act z).2.2 2 = m.l * m.e * m.d * z.2.2 2 := rfl

theorem foot_act : (m.act z).foot = m.act z.foot := by
  ext i
  · rfl
  · fin_cases i
    · rfl
    · exact (m.r_act _).symm
    · rfl
  · fin_cases i
    · rfl
    · exact (mul_zero _).symm
    · rfl

theorem cos_act : K.cos ((m.act z).2.1 2) = K.cos (z.2.1 2) := by
  rw [y_act]
  rcases m.d_or with h|h <;> simp [h, K.cos_neg]

theorem I_act : (m.act z).I = m.l * z.I := by
  rw [I, cos_act, pφ_act, py_act, mul_div_assoc, mul_pow, mul_pow, mul_pow, mul_pow,
    m.d_sq, m.e_sq, mul_one, mul_one, ← mul_add,
    K.sqrt_mul (sq_nonneg _), K.sqrt_sq m.pos.le]
  rfl

theorem c_act : (m.act z).c = z.c := by
  rw [TS.c, I_act, pφ_act, ← mul_neg, mul_div_mul_left _ _ m.pos.ne']
  rfl

theorem u_act : (m.act z).u = m.d * z.u := by
  rw [u, u, y_act]
  rcases m.d_or with h|h <;> simp [h, K.sin_neg]

theorem v_act : (m.act z).v = m.e * m.d * z.v := by
  rw [v, v, I_act, py_act, cos_act, ← mul_div_assoc,
    ← mul_div_mul_left _ z.I m.pos.ne']
  congr 1
  karith

theorem twist_sign (c u v) :
    twist c (m.d * u) (m.e*m.d * v) = m.e * twist c u v := by
  rcases m.e_or with h|h <;> rcases m.d_or with g|g <;>
    simp [twist, h, g, neg_div, K.arctan_neg]

theorem L_act : (m.act z).L = m.e * z.L + m.φ := by
  rw [L, L, c_act, u_act, v_act, φ_act, twist_sign]
  karith

theorem act_of (t φ r y a b c) :
    m.act (of t φ r y a b c) =
      of (m.e*t+m.t) (m.e*φ+m.φ) r (m.d*y) (m.l*a) (m.l*m.e*b) (m.l*m.e*m.d*c) := by
  ext i
  · rfl
  · fin_cases i
    · rfl
    · exact m.r_act _
    · exact m.y_act _
  · fin_cases i
    · exact m.pφ_act _
    · exact m.pr_act _
    · rfl

theorem act_dial (t L u v a r b) :
    m.act (dial t L u v a r b) =
      dial (m.e*t+m.t) (m.e*L+m.φ) (m.d*u) (m.e*m.d*v) (m.l*a) r (m.l*m.e*b) := by
  unfold dial
  simp only [act_of, mul_pow, m.d_sq, m.e_sq, one_mul, twist_sign]
  congr 1
  · karith
  · rcases m.d_or with h|h <;> simp [h, neg_div, K.arctan_neg]
  · rw [← mul_div_assoc]
    congr 1
    karith

theorem act_rotor (j k) :
    m.act (z.rotor j k) = (m.act z).rotor (m.e*j) (m.e*k) := by
  rw [rotor, rotor, L_act, u_act, v_act, pφ_act, r_act, pr_act, t_act, act_dial]
  congr 1
  · karith
  all_goals
    rcases m.e_or with h|h <;>
      simp only [h, one_mul, neg_one_mul, K.cos_neg, K.sin_neg] <;> karith

/-! ## Momentum scales and shifts -/

def scale {s : K} (hs : 0 < s) : Motion := ⟨1,1,0,0,s,one_pow _, one_pow _,hs⟩

def shift (t φ : K) : Motion := ⟨1,1,t,φ,1,one_pow _,one_pow _,one_pos⟩

theorem act_scale {s : K} (hs : 0 < s) : (scale hs).act z = z.rise s := by
  apply TS.same
  all_goals simp only [t_act, φ_act, r_act, y_act, pφ_act, pr_act, py_act, scale,
    rise_app, rise_pos, rise_fst, mul_one, one_mul, add_zero]

theorem act_shift (t φ) : (shift t φ).act z = z + slide t φ := by
  have d := slide_drift t φ
  apply TS.same
  all_goals simp only [t_act, φ_act, r_act, y_act, pφ_act, pr_act, py_act, shift,
    d.add_p, d.add_r, d.add_y, one_mul]
  all_goals rfl

end Motion

theorem lofted_iff :
    Lofted S f ↔ ∀ ⦃s⦄ (hs : 0 < s), (Motion.scale hs).Law S s f := by
  constructor
  · intro h s hs z hx
    rw [Motion.act_scale]
    exact h hx hs
  · intro h z hx s hs
    rw [← Motion.act_scale z hs]
    exact h hs hx

theorem shift_law {t a} :
    (Motion.shift t a).Law S 1 f ↔
      ∀ ⦃z⦄, z ∈ S → z + TS.slide t a ∈ S → f (z + TS.slide t a) = f z := by
  simp only [Motion.Law, Motion.act_shift, one_mul]

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.G.Tor
