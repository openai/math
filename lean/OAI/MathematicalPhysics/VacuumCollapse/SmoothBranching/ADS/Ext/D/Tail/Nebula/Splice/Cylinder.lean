module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseSolveAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseIntegrationAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseFair
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseShadow
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.CommonKVec
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.T.Glide.Regular
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.TGlideEcho
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseArcRender
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.TensorRing.Gen

/-!
# Jacobi transport for a divergence cost

For renewal away from apertures; compare ADS glider constraint sweep.
Here we solve for a **spacetime** density with good estimates.
In glider coordinates at fixed levels, v advances angle with unit
speed, has zero coordinate divergence and is a geodesic velocity.
Seek the density in the form

    v ⊗ X + X ⊗ v − η v ⊗ v,

solving transport first for X (using the boosted frame),
then for η. See the response in the last section.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.Tail.Nebula.Splice

set_option autoImplicit false

@[expose] public section
noncomputable section

/-!
# Transport on histories

We solve the ordinary system
`Y' + B Y = χ · S`
on a fixed history interval, with limited coefficient matrix `B`, as part of a
transport solver. `χ` depends on a time origin, erasing sources before that time;
short shifts of the interval (and of the time origin) reparameterize the output.
Keeping the interval fixed during construction lets us prove analyticity in
parameters without any varying-endpoint issues.
-/

section

open ZoomCalc Ultra

namespace History

open Set
open ZoomCalc.Cart (size)
open scoped Matrix

variable [Zoom]

def I : Set K := Icc (-30) 10

theorem I_mem : (-20 : K) ∈ I := ⟨by norm_num, by norm_num⟩

theorem I_zero : (0 : K) ∈ I := ⟨by norm_num, by norm_num⟩

theorem conn : I.OrdConnected := ordConnected_Icc

theorem I_limited {t} (ht : t ∈ I) : Limited t := by
  apply Limited.of_bound (r := 30)
  rw [map_ofNat]
  exact abs_le.mpr ⟨ht.1, ht.2.trans (by norm_num)⟩

variable {n : ℕ}

def rhs (B : K → KMat n n) (S : K → KV n) (e t : K) (X : KV n) : KV n :=
  (t+e+2).smoothTransition • S t - B t *ᵥ X

def y (B : K → KMat n n) (S : K → KV n) (e : K) :=
  flowZ (rhs B S e) (-20) 0

theorem y_init {B : K → KMat n n} {S e} : y B S e (-20) = 0 := flowZ_self ..

structure Good (p : ℝ) (B : K → KMat n n) (S : K → KV n) : Prop where
  lb : LiftsOn B I
  ls : LiftsOn S I
  limited : ∀ t ∈ I, Limited (B t)
  price : ∀ t ∈ I, Price p (S t)

def weight (M : KMat n n) : K := ∑ i, ∑ j, |M i j|

theorem weight_nn (M : KMat n n) : 0 ≤ weight M := by unfold weight; positivity

theorem weight_limited {M : KMat n n} (h : Limited M) : Limited (weight M) := by
  obtain ⟨m, hm⟩ := h
  have : Shadows (weight M) (∑ i, ∑ j, |m i j|) :=
    .sum fun i _ => .sum fun j _ => (hm.entry i j).abs
  exact this.limited

section ODE
variable [GenericTheory]

theorem weight_bound (M : KMat n n) (x : KV n) :
    size (M *ᵥ x) ≤ weight M * size x := by
  rw [Cart.size_le_iff]
  refine ⟨mul_nonneg (weight_nn _) (Cart.size_nonneg _), ?_⟩
  rintro ⟨i, _⟩
  change |∑ j, M i j * x j| ≤ _
  calc
    _ ≤ ∑ j, |M i j * x j| := Finset.abs_sum_le_sum_abs ..
    _ ≤ ∑ j, |M i j| * size x := by
      refine Finset.sum_le_sum fun j _ => ?_
      rw [abs_mul]
      let k : Cart.Index (KV n) := ⟨j, ()⟩
      have := Cart.abs_coord_le_size x k
      exact mul_le_mul_of_nonneg_left this (abs_nonneg _)
    _ ≤ weight M * size x := by
      rw [← Finset.sum_mul]
      apply mul_le_mul_of_nonneg_right _ (Cart.size_nonneg x)
      exact Finset.single_le_sum (f := fun i => ∑ j, |M i j|) (by intros; positivity)
        (Finset.mem_univ i)

variable [IntegrationTheory]

theorem int_limited {f : K → K} (l : LiftsOn f I) (h : ∀ t ∈ I, Limited (f t))
    {a b : K} (s : uIcc a b ⊆ I) :
    Limited |∫ᶻ t in a..b, f t| := by
  have hs : (boxZ a b).set ⊆ I := boxZ_set_k a b ▸ s
  rcases size_integralZ_le_or_zero (l.mono hs) with z | ⟨t, ht, g⟩
  · rw [z]
    exact Limited.zero.abs
  · rw [Cart.size_k, boxZ_mass_k, Cart.size_k] at g
    have d := (I_limited (s right_mem_uIcc)).sub (I_limited (s left_mem_uIcc))
    exact (d.abs.mul (h _ (hs ht)).abs).of_le (abs_nonneg _) g

variable {p : ℝ} {B : K → KMat n n} {S : K → KV n}

theorem Good.soft (h : Good p B S) (e : K) :
    FlowSoftZ (rhs B S e) I (fun _ => univ) (fun t => weight (B t)) := by
  have l : LiftsOn (fun t => weight (B t)) I :=
    .sum fun i _ => .sum fun j _ => (h.lb.entry i j).abs
  refine .of_limited ?_ ?_ l (fun t _ => weight_nn _) ?_
  · refine LiftsOn.sub (.smul ?_ (h.ls.comp LiftsOn.id.fst fun _ g => g.1))
      (.mulVec (h.lb.comp LiftsOn.id.fst fun _ g => g.1) LiftsOn.id.snd)
    exact ((LiftsOn.id.fst.add (.const e)).add (.const 2)).smoothTransition
  · intros t _ x _ y _
    unfold rhs
    rw [sub_sub_sub_cancel_left, ← neg_sub, ← Matrix.mulVec_sub, Cart.size_neg]
    exact weight_bound ..
  · intro a b s
    obtain ⟨c, h⟩ := (int_limited l (fun t g => weight_limited (h.limited t g)) s).bound
    rw [abs_abs] at h
    exact ⟨c, h.le⟩

variable [SolveTheory]

theorem Good.flow (h : Good p B S) (e : K) :
    FlowZ (rhs B S e) (y B S e) I :=
  (h.soft e).toFlowLipZ.ivp conn I_mem 0

theorem Good.bound (h : Good p B S) (e : K) {t} (ht : t ∈ I) :
    Price p (y B S e t) := by
  rw [← sub_zero (y B S e t)]
  refine ((h.soft e).price_defect_iff conn I_mem (h.flow e).toSolvesZ
    (fun _ _ => trivial) (.const 0) (fun _ _ => trivial)).mp ?_ _ ht
  intro b hb
  rw [defectZ, y_init, sub_zero, zero_sub]
  apply Price.neg
  rw [← zero_add p]
  have s : (boxZ (-20) b).set ⊆ I := by
    rw [boxZ_set_k]; exact conn.uIcc_subset I_mem hb
  refine price_integralZ_finite ?_ ?_ ?_
  · rw [boxZ_mass_k]
    exact ((I_limited hb).sub (I_limited I_mem)).price
  · exact ((h.soft e).toFlowLipZ.lifts_rhs (.const 0) (fun _ _ => trivial)).mono s
  · intro u hu
    rw [rhs, Matrix.mulVec_zero, sub_zero, ← zero_add p]
    exact (Price.smoothTransition _).smul (h.price u (s hu))

theorem Good.zero (h : Good p B S) (e : K) {t} (ht : t ∈ I)
    (zero : ∀ u ∈ uIcc (-20) t, rhs B S e u 0 = 0) : y B S e t = 0 := by
  symm
  refine (h.flow e).unique (z := fun _ => 0) (conn.uIcc_subset I_mem ht) ?_ y_init.symm
  refine .of_hasDifZ (.const 0) ((LiftsOn.const 0).congr fun u g => (zero u g).symm) ?_
  intro u hu
  rw [zero u hu.mem]
  exact .const _

theorem Good.rest (h : Good p B S) (e : K) (zero : ∀ t ∈ I, S t = 0) :
    y B S e 0 = 0 := by
  refine h.zero e I_zero fun t ht => ?_
  rw [rhs, zero t (conn.uIcc_subset I_mem I_zero ht), smul_zero, Matrix.mulVec_zero, sub_zero]

theorem Good.past (h : Good p B S) {e : K} (he : e ≤ 10) {t} (ht : t ∈ I)
    (past : t ≤ -15) : y B S e t = 0 := by
  refine h.zero e ht fun u g => ?_
  have up : u ≤ -15 := g.2.trans (sup_le (by norm_num) past)
  rw [rhs, K.smoothTransition.zero_of_nonpos (by linarith only [he, up]),
    zero_smul, Matrix.mulVec_zero, sub_zero]

theorem Good.shift (h : Good p B S) {e : K} (he : e ≤ 10) {r : K} (hr : |r| ≤ 1) :
    y (fun t => B (r+t)) (fun t => S (r+t)) (e+r) 0 = y B S e r := by
  rw [abs_le] at hr
  have m : MapsTo (fun t => r+t) (uIcc (-20) 0) I := by
    rw [uIcc_of_le (by norm_num)]
    intro t g
    exact ⟨by linarith only [hr.1, g.1], by linarith only [hr.2, g.2]⟩
  have w := (h.flow e).affine (J := uIcc (-20) 0) (a := r) (c := 1) (by simpa only [mul_one])
  have eq : (fun t => rhs B S e (r+t)) =
      rhs (fun t => B (r+t)) (fun t => S (r+t)) (e+r) := by
    funext t X
    rw [rhs, rhs, show r+t+e = t+(e+r) by abel]
  simp only [one_smul, mul_one, eq] at w
  have f := w.flow_eq (a := -20) (b := 0) Subset.rfl
  rw [h.past he (m left_mem_uIcc) (by linarith only [hr.2]), add_zero] at f
  exact f

end ODE

theorem near_one : NearZ (0 : K) {r | |r| ≤ 1} := by
  refine (NearZ.disc 0 0).mono fun r h => ?_
  have hr : High 0 r := by rwa [← sub_zero r]
  exact (hr.shadows.abs.lt .one (by norm_num)).le

theorem near_I : NearZ (0 : K) I := by
  refine near_one.mono fun r h => ?_
  obtain ⟨l, u⟩ := abs_le.mp h
  exact ⟨(show (-30 : K) ≤ -1 by norm_num).trans l, u.trans (by norm_num)⟩

variable [GenericTheory] [IntegrationTheory] [SolveTheory] {p : ℝ}

/-- To identify the derivative of a candidate `u` along a path, check that
shifting the path's base point gives shifted history data. -/
theorem Good.hasDif {B : K → KMat n n} {S : K → KV n} {e} {u : K → KV n}
    (h : Good p B S) (he : e ∈ Icc 0 10)
    (rebase : ∀ᶠ r in nhdsZ (0 : K),
      u r = y (fun t => B (r+t)) (fun t => S (r+t)) (e+r) 0) :
    HasDifZ u 0 1 (S 0 - B 0 *ᵥ u 0) := by
  have eq : NearZ (0 : K) {r | y B S e r = u r} := by
    refine ((show NearZ _ _ from rebase).inter near_one).mono fun r hr => ?_
    exact (hr.1.trans (h.shift he.2 hr.2)).symm
  have g := (h.flow e).toSolvesZ.hasDifZ near_I
  rw [rhs, K.smoothTransition.one_of_one_le (by linarith only [he.1]), one_smul,
    show y B S e 0 = u 0 from eq.mem] at g
  exact g.congr eq

/-- Joint liftability through parameter range. -/
theorem lifts {P R : Type} [Reps P R] {U : Set P}
    {B : P → K → KMat n n} {S : P → K → KV n} {e : P → K}
    (h : ∀ x ∈ U, Good p (B x) (S x))
    (b : LiftsOn (Function.uncurry B) (U ×ˢ I))
    (s : LiftsOn (Function.uncurry S) (U ×ˢ I))
    (l : LiftsOn e U) :
    LiftsOn (fun x => y (B x) (S x) (e x) 0) U := by
  have sub := conn.uIcc_subset I_mem I_zero
  refine liftsOn_flowZ (D := fun _ _ => univ)
    (fun x g => ((h x g).flow (e x)).mono sub) ?_
    (fun x g => ⟨1, zero_lt_one, fun _ _ _ _ => trivial⟩)
    (.const _) ((LiftsOn.const 0).congr fun _ _ => y_init.symm) (.const _)
  let f (z : P × K × KV n) := (z.1, z.2.1)
  refine (LiftsOn.smul ?_ (s.comp (f := f) ?_ ?_)).sub
    ((b.comp (f := f) ?_ ?_).mulVec LiftsOn.id.snd.snd)
  · exact ((LiftsOn.id.snd.fst.add (l.comp LiftsOn.id.fst (fun _ g => g.1))).add
      (.const 2)).smoothTransition
  all_goals first
    | exact LiftsOn.id.fst.pair LiftsOn.id.snd.fst
    | exact fun _ g => ⟨g.1, sub g.2.1⟩

theorem arc [ElemTheory]
    {B : K → K → KMat n n} {S : K → K → KV n} {e : K → K}
    (h : ∀ x ∈ delta, Good p (B x) (S x))
    (b : ∀ t ∈ I, Arc (fun x => B x t))
    (s : ∀ t ∈ I, Arc (fun x => S x t))
    (l : Arc e) (lim : ∀ x ∈ delta, e x ∈ Icc 0 10) :
    Arc (fun x => y (B x) (S x) (e x) 0) := by
  have sub := conn.uIcc_subset I_mem I_zero
  refine arc_solution (d := p - 1) (c := fun _ _ => 0)
    (fun x g => ((h x g).flow (e x)).toSolvesZ.mono sub)
    (fun x g => ⟨_, ((h x g).soft (e x)).mono sub (fun _ _ => subset_univ _)⟩)
    (fun _ _ => .const 0) ?_ (fun _ _ => .const _) ?_ ?_
  · intro x g t ht
    rw [disc, mem_ofPred, sub_zero]
    exact ((h x g).bound (e x) (sub ht)).high (by linarith only)
  · intro t ht z hz _
    refine Arc.sub (Arc.smul ((((Arc.const t).add l).add
      (.const 2)).smoothTransition ?_) (s _ (sub ht))) ((b _ (sub ht)).mulVecZ hz)
    have small x hx : Price 0 (e x) :=
      (I_limited ⟨le_trans (by norm_num) (lim x hx).1, (lim x hx).2⟩).price
    intro x hx
    rw [add_sub_add_right_eq_sub, add_sub_add_left_eq_sub]
    exact (small x hx).sub (small 0 High.zero)
  · simp only [y_init]
    exact .const _

end History
end

/-!
# Lines used for Jacobi transport

Integrate the glider velocity in chart coordinates for lines covering any
history interval. On any such fixed history the flow preserves anisotropic
boxes: widths looser (bigger radii) in T, Z than in s, p; these last
coordinates just have constant rates of motion.
-/

section

open ZoomCalc Ultra

namespace Course

open T.Glide Set

variable [Zoom] (b : Spine K)

def vel (q : KV 4) (r : K) := b.k (q 2) (q 3+r)

def line (q : KV 4) (t : K) : KV 4 := q + ∫ᶻ r in 0..t, vel b q r

def Sym (d : KV 4) : Prop := d 2 = 0 ∧ Turn (d 3)

variable {b} {q : KV 4}

/-- Any translation in T/Z combined with turns. -/
theorem Sym.form {d : KV 4} (h : Sym d) (q : KV 4) :
    q + d = slide (d 0) (d 1) (q + Pi.single 3 (d 3)) := by
  ext i
  fin_cases i <;> simp [slide, h.1]

theorem Sym.deck {d : KV 4} (h : Sym d) : Deck (Pi.single 3 (d 3)) := by
  simp [Deck, h.2]
  simp [Turn]

section
variable {w : ℝ} (r : b.Regular w)
include r

theorem sym_vel {d} (h : Sym d) (hq : q ∈ b.band) : b.vel (q + d) = b.vel q := by
  rw [← r.vel_deck hq h.deck]
  simp [Spine.vel, h.1]

theorem sym_metric {d} (h : Sym d) (hq : q ∈ b.band) : b.g (q + d) = b.g q := by
  rw [h.form q, r.g_slide, r.g_deck hq h.deck]
  show b.Wide ((q+_) 2)
  simpa using (show b.Wide (q 2) from hq)

theorem sym_line {d} (h : Sym d) (hq : q ∈ b.band) (t : K) :
    line b (q+d) t = line b q t + d := by
  have e : vel b (q+d) = vel b q := by
    funext s
    let k := ![q 0, q 1, q 2, q 3+s]
    simp only [vel, Pi.add_apply, add_right_comm (q 3) (d 3)]
    exact sym_vel (q := k) r h hq
  rw [line, line, e, add_right_comm]

theorem line_2 (hq : q ∈ b.band) (t : K) : line b q t 2 = q 2 := by
  have e s : vel b q s 2 = 0 := r.vel_p (q := ![0, 0, q 2, q 3+s]) hq
  simp only [line, Pi.add_apply, integralZ_apply, e, integralZ_const, smul_zero, add_zero]

theorem line_3 (hq : q ∈ b.band) (t : K) : line b q t 3 = q 3 + t := by
  have e s : vel b q s 3 = 1 := r.vel_s (q := ![0, 0, q 2, q 3+s]) hq
  simp only [line, Pi.add_apply, integralZ_apply, e, integralZ_const, boxZ_mass_k,
    sub_zero, smul_eq_mul, mul_one]

theorem lifts_vel (hq : q ∈ b.band) {U} : LiftsOn (vel b q) U :=
  r.k_reg.lifts.comp ((LiftsOn.const (q 2)).pair ((LiftsOn.const (q 3)).add .id)) fun _ _ => hq

variable [IntegrationTheory]

theorem line_line (hq : q ∈ b.band) (s t : K) :
    line b (line b q s) t = line b q (s+t) := by
  have e : vel b (line b q s) = fun u => vel b q (u+s) := by
    funext u
    rw [vel, vel, line_2 r hq, line_3 r hq, add_assoc, add_comm s u]
  rw [line, e, boxZ_translate (lifts_vel r hq), zero_add, add_comm t s, line, add_assoc,
    boxZ_add_k (lifts_vel r hq)]
  rfl

theorem line_zero (hq : q ∈ b.band) : line b q 0 = q := by
  unfold line
  have := boxZ_add_k (a:=0) (b:=0) (c:=0) (lifts_vel r hq)
  simpa using this

theorem tangent (hq : q ∈ b.band) : HasDifZ (line b q) 0 1 (b.vel q) := by
  have h := hasDifZ_primitive (a := 0) (b := 0) (lifts_vel r hq) (subset_univ _) .univ
  have e : vel b q 0 = b.vel q := by rw [vel, add_zero]; rfl
  rw [e] at h
  have := (HasDifZ.const q).add h
  rw [zero_add] at this
  exact this

theorem lifts : LiftsOn (Function.uncurry (line b)) (b.band ×ˢ univ) := by
  unfold Function.uncurry line
  refine LiftsOn.id.fst.add ?_
  refine liftsOn_boxZ (s := b.band ×ˢ univ) (b := Prod.snd)
    (f := fun z : KV 4 × K => vel b z.1) (.const 0) LiftsOn.id.snd ?_
  exact r.k_reg.lifts.comp (f := fun a : (KV 4 × K) × K => (a.1.1 2, a.1.1 3 + a.2))
    ((LiftsOn.id.fst.fst.apply 2).pair
      ((LiftsOn.id.fst.fst.apply 3).add LiftsOn.id.snd)) fun _ g => g.1.1

theorem hol (hq : q ∈ b.band) {U} (band : U ⊆ b.band) (sub : U ⊆ disc w q)
    (t : K) : Hol (fun q => line b q t) U := by
  intro f hf m
  refine hf.add (arc_integralZ_finite (f := fun x => vel b (f x)) ?_
    (fun _ hx => lifts_vel r (band (m hx))))
  intro s _
  refine r.k_reg.hol (q 2, q 3+s) hq ((hf.apply 2).pair ((hf.apply 3).add (.const s)))
    fun x hx => ?_
  have hi : High w (f x - q) := sub (m hx)
  change High w (f x 2-q 2, (f x 3+s)-(q 3+s))
  rw [add_sub_add_right_eq_sub]
  exact (hi.apply 2).pair (hi.apply 3)

variable [ArcTheory] [GenericTheory]

theorem box_line (hq : q ∈ b.band) {q'} (hq' : q' ∈ b.band) {m : Fin 4 → ℝ}
    (h : q' ∈ box m q)
    (ws : w ≤ m 3) (wp : m 3 ≤ m 2) (wt : m 0 ≤ m 3 - 2*w) (wz : m 1 ≤ m 3 - 2*w)
    {t : K} (ht : Price 0 t) : line b q' t ∈ box m (line b q t) := by
  have vh s : High (m 3-2*w) (vel b q' s - vel b q s) := by
    have hi : High (m 3) ((q' 2, q' 3+s)-(q 2, q 3+s)) := by
      change High _ (_, _)
      exact ((h 2).mono wp).pair (by rw [add_sub_add_right_eq_sub]; exact h 3)
    have k := (r.k_reg.hol (q 2, q 3+s) hq).high_sub_disc
      (r.k_reg.val _ hq) (hi.mono ws) mem_disc_self hi
    exact k.mono (by linarith only)
  have d : High (m 3 - 2*w)
      ((∫ᶻ s in 0..t, vel b q' s) - ∫ᶻ s in 0..t, vel b q s) := by
    rw [← integralZ_sub, ← zero_add (m 3 - 2*w)]
    refine high_integralZ_finite ?_ ((lifts_vel r hq').sub (lifts_vel r hq)) (fun s _ => vh s)
    rwa [boxZ_mass_k, sub_zero]

  have tz i (l : m i ≤ m 3 - 2*w) : High (m i) (line b q' t i - line b q t i) := by
    rw [line, line, Pi.add_apply, Pi.add_apply, add_sub_add_comm]
    exact (h i).add ((d.apply i).mono l)
  intro i
  fin_cases i
  · exact tz 0 wt
  · exact tz 1 wz
  · change High _ (line b q' t 2 - line b q t 2)
    rw [line_2 r hq', line_2 r hq]
    exact h 2
  · change High _ (line b q' t 3 - line b q t 3)
    rw [line_3 r hq', line_3 r hq, add_sub_add_right_eq_sub]
    exact h 3

end

/-! ## A cylinder for transport in glider coordinates -/

open scoped Matrix

/-- Variables: a passive parameter and a point in the chart. -/
abbrev Dom := K × KV 4

/-- An anisotropic cylinder. Widths may depend on pitch. -/
structure Cylinder where
  b : Spine K
  pitches : Set K
  m : K → Fin 4 → ℝ
  mv : ℝ
  /-- Cost of background geometry. -/
  w : ℝ
  /-- A width upper bound. -/
  k : ℝ
  /-- Chosen translations to be symmetries. -/
  shifts : Set Dom

namespace Cylinder

variable (c : Cylinder)

def region : Set (KV 4) := {q | q 2 ∈ c.pitches}
def arena : Set Dom := univ ×ˢ c.region
def bin (q : KV 4) := box (c.m (q 2)) q
def pen (z : Dom) := disc c.mv z.1 ×ˢ c.bin z.2

structure Good : Prop where
  reg : c.b.Regular c.w
  band : c.region ⊆ c.b.band
  inside : ∀ q ∈ c.region, c.bin q ⊆ c.region
  lo : ∀ p ∈ c.pitches, ∀ i, c.w ≤ c.m p i
  shear : ∀ p ∈ c.pitches, c.m p 0 ≤ c.m p 3 - 2*c.w ∧
    c.m p 1 ≤ c.m p 3 - 2*c.w ∧ c.m p 3 ≤ c.m p 2
  hi : ∀ p ∈ c.pitches, ∀ i, c.m p i ≤ c.k
  mv : c.mv ≤ c.k
  shifts : ∀ d ∈ c.shifts, Sym d.2

def next (z : Dom) (t : K) : Dom := (z.1, line c.b z.2 t)

section
variable {A R : Type} [Prices A] [Arcs A] [Reps A R]

/-- A regular field at price `p`. -/
structure Air (p : ℝ) (f : Dom → A) : Prop where
  lifts : LiftsOn f c.arena
  hol : ∀ z ∈ c.arena, Hol f (c.pen z)
  price : ∀ z ∈ c.arena, Price p (f z)
  sym : ∀ d ∈ c.shifts, ∀ z ∈ c.arena, f (z+d) = f z

end

theorem wide (z : Dom) : WideZ (c.pen z) :=
  (WideZ.disc ..).prod (.box ..)

theorem self_pen (z : Dom) : z ∈ c.pen z := ⟨mem_disc_self, mem_box_self⟩

variable {c} {z : Dom}

section
variable (g : c.Good)
include g

theorem Good.stay (h : z ∈ c.arena) : c.pen z ⊆ c.arena :=
  fun _ hu => ⟨trivial, g.inside _ h.2 hu.2⟩

theorem Good.pocket (h : z ∈ c.arena) : disc c.k z ⊆ c.pen z := by
  intro u hu
  have hi : High c.k (u-z) := hu
  exact ⟨hi.fst.mono g.mv, disc_subset_box (g.hi _ h.2) hi.snd⟩

theorem Good.near (h : z ∈ c.arena) : NearZ z c.arena :=
  ((c.wide z).near (c.self_pen z)).mono (g.stay h)

theorem Good.sub (h : q ∈ c.region) : c.bin q ⊆ disc c.w q :=
  fun _ hu => high_pi_iff.mpr fun i => (hu i).mono (g.lo _ h i)

theorem Good.shift {d} (hd : d ∈ c.shifts) (h : z ∈ c.arena) : z+d ∈ c.arena := by
  refine ⟨trivial, ?_⟩
  change z.2 2 + d.2 2 ∈ c.pitches
  rw [(g.shifts _ hd).1, add_zero]
  exact h.2

theorem Good.pitch (h : z ∈ c.arena) (t : K) : (c.next z t).2 2 = z.2 2 :=
  line_2 g.reg (g.band h.2) t

theorem Good.forward (h : z ∈ c.arena) (t : K) : c.next z t ∈ c.arena :=
  ⟨trivial, show (c.next z t).2 2 ∈ c.pitches from (g.pitch h t).symm ▸ h.2⟩

theorem Good.move {d} (hd : d ∈ c.shifts) (h : z ∈ c.arena) (t : K) :
    c.next (z+d) t = c.next z t + d :=
  Prod.ext rfl (sym_line g.reg (g.shifts d hd) (g.band h.2) t)

variable [IntegrationTheory]

theorem Good.lift : LiftsOn (Function.uncurry c.next) (c.arena ×ˢ History.I) :=
  LiftsOn.id.fst.fst.pair ((lifts g.reg).comp
    (LiftsOn.id.fst.snd.pair LiftsOn.id.snd) fun _ h => ⟨g.band h.1.2, trivial⟩)

theorem Good.fly (h : z ∈ c.arena) (t : K) : Hol (fun u => c.next u t) (c.pen z) := by
  have he : Hol (fun q => line c.b q t) (c.bin z.2) :=
    hol g.reg (g.band h.2) ((g.inside _ h.2).trans g.band) (g.sub h.2) t
  exact Hol.id.fst.pair (he.comp Hol.id.snd fun _ hu => hu.2)

theorem Good.roll (h : z ∈ c.arena) (s t : K) :
    c.next (c.next z s) t = c.next z (s+t) :=
  Prod.ext rfl (line_line g.reg (g.band h.2) ..)

theorem Good.center (h : z ∈ c.arena) : c.next z 0 = z :=
  Prod.ext rfl (line_zero g.reg (g.band h.2))

theorem Good.tangent (h : z ∈ c.arena) :
    HasDifZ (c.next z) 0 1 (0, c.b.vel z.2) :=
  (HasDifZ.const z.1).pair (Course.tangent g.reg (g.band h.2))

theorem Good.preserve [ArcTheory] [GenericTheory] (h : z ∈ c.arena) {t} (ht : t ∈ History.I) :
    MapsTo (fun u => c.next u t) (c.pen z) (c.pen (c.next z t)) := by
  intro u hu
  refine ⟨hu.1, ?_⟩
  unfold bin
  rw [g.pitch h]
  obtain ⟨l, r, s⟩ := g.shear _ h.2
  exact box_line g.reg (g.band h.2) (g.band (g.stay h hu).2) hu.2 (g.lo _ h.2 _) s l r
    (History.I_limited ht).price

end

section
variable {A R : Type} [Prices A] [Arcs A] [Reps A R] {p : ℝ} {f : Dom → A}

theorem Air.germ (h : c.Air p f) (hz : z ∈ c.arena) : HolAt f z :=
  (h.hol _ hz).atZ ((c.wide z).near (c.self_pen z))

variable [IntegrationTheory]

theorem Air.paths (h : c.Air p f) (g : c.Good) :
    LiftsOn (fun x => f (c.next x.1 x.2)) (c.arena ×ˢ History.I) :=
  h.lifts.comp g.lift fun _ hx => g.forward hx.1 _

theorem Air.path (h : c.Air p f) (g : c.Good) (hz : z ∈ c.arena) :
    LiftsOn (fun t => f (c.next z t)) History.I :=
  (h.paths g).comp ((LiftsOn.const z).pair .id) fun _ ht => ⟨hz, ht⟩

theorem Air.within [ArcTheory] [GenericTheory] (h : c.Air p f) (g : c.Good)
    (hz : z ∈ c.arena) {t} (ht : t ∈ History.I) :
    Hol (fun u => f (c.next u t)) (c.pen z) :=
  (h.hol _ (g.forward hz t)).comp (g.fly hz t) (g.preserve hz ht)

end

/-! ## Transport -/

variable {n : ℕ}

def solve (c : Cylinder) (B : Dom → KMat n n) (S : Dom → KV n) (e : Dom → K) (z : Dom) :=
  History.y (fun t => B (c.next z t)) (fun t => S (c.next z t)) (e z) 0

structure System (c : Cylinder) (p : ℝ) (B : Dom → KMat n n) (S : Dom → KV n)
    (e : Dom → K) : Prop extends c.Good where
  coeff : c.Air 0 B
  small : ∀ z ∈ c.arena, Limited (B z)
  source : c.Air p S
  clock : c.Air 0 e
  range : ∀ z ∈ c.arena, e z ∈ Icc 0 10

variable {p : ℝ} {B : Dom → KMat n n} {S : Dom → KV n} {e : Dom → K}
    (h : c.System p B S e)
include h

variable [IntegrationTheory]

theorem System.trace (hz : z ∈ c.arena) :
    History.Good p (fun t => B (c.next z t)) (fun t => S (c.next z t)) :=
  ⟨h.coeff.path h.toGood hz, h.source.path h.toGood hz,
    fun _ _ => h.small _ (h.forward hz _),
    fun _ _ => h.source.price _ (h.forward hz _)⟩

variable [SolveTheory] [GenericTheory]

theorem System.zero (hz : z ∈ c.arena)
    (zero : ∀ u ∈ c.arena, u.2 2 = z.2 2 → S u = 0) :
    c.solve B S e z = 0 :=
  (h.trace hz).rest _ (fun _ _ => zero _ (h.forward hz _) (h.pitch hz _))

variable [ArcTheory] [ElemTheory]

theorem System.air : c.Air p (c.solve B S e) where
  price _ hz := (h.trace hz).bound _ History.I_zero
  lifts := History.lifts (fun _ => h.trace) (h.coeff.paths h.toGood)
    (h.source.paths h.toGood) h.clock.lifts
  hol z hz _ a m :=
    History.arc (fun _ ht => h.trace (h.stay hz (m ht)))
      (fun _ ht => h.coeff.within h.toGood hz ht a m)
      (fun _ ht => h.source.within h.toGood hz ht a m)
      (h.clock.hol z hz a m)
      (fun _ ht => h.range _ (h.stay hz (m ht)))
  sym d hd z hz := by
    simp only [solve, h.clock.sym d hd z hz, h.move hd hz,
      h.source.sym d hd _ (h.forward hz _), h.coeff.sym d hd _ (h.forward hz _)]

theorem System.equation (hz : z ∈ c.arena)
    (shear : ∀ᶠ t in nhdsZ 0, e (c.next z t) = e z + t) :
    difZ (c.solve B S e) z (0, c.b.vel z.2) = S z - B z *ᵥ c.solve B S e z := by
  have a := h.air.germ (h.forward hz 0)
  have d := a.hasDifZ_comp (h.tangent hz)
  have e' : difZ (c.solve B S e) (c.next z 0) (0, c.b.vel z.2) =
      S (c.next z 0) - B (c.next z 0) *ᵥ c.solve B S e (c.next z 0) := by
    refine d.uniq ((h.trace hz).hasDif (h.range _ hz) ?_)
    filter_upwards [shear] with t he
    simp only [solve, he, h.roll hz]
  rwa [h.center hz] at e'

end Cylinder
end Course
end

/-!
# More field calculus and transport on a glider cylinder
-/

open ZoomCalc Ultra

namespace Course.Cylinder
open scoped TensorRing.Gen

open T.Glide Set
open scoped Matrix

variable [Zoom] {c : Cylinder} {p q : ℝ} {z : Dom}

namespace Air

section
variable {A R : Type} [Prices A] [Arcs A] [Reps A R] {f g : Dom → A}

theorem const {x : A} (h : Price p x) : c.Air p (fun _ => x) :=
  ⟨.const _, fun _ _ => .const _, fun _ _ => h, fun _ _ _ _ => rfl⟩

theorem reprice (h : c.Air p f) (hp : ∀ z ∈ c.arena, Price q (f z)) :
    c.Air q f :=
  { h with price := hp }

theorem congr (h : c.Air p f) (k : c.Good) (e : EqOn f g c.arena) : c.Air p g where
  lifts := h.lifts.congr e
  hol z hz := (h.hol z hz).congr (e.mono (k.stay hz))
  price z hz := e hz ▸ h.price z hz
  sym d hd z hz := by rw [← e hz, ← e (k.shift hd hz), h.sym d hd z hz]

theorem mono (h : c.Air p f) (lt : q ≤ p) : c.Air q f :=
  h.reprice (fun z hz => (h.price z hz).mono lt)

variable [AddCommGroup A] [Module K A] [Cart A]

theorem dif [AddCommGroup R] [Module ℝ R] [RepsCart A R]
    [TransferTheory] [FilterTheory] [ArcTheory] (h : c.Air p f) (k : c.Good)
    {v : Dom} (hv : Price 0 v) :
    c.Air (p-c.k) (fun z => difZ f z v) := by
  constructor
  · exact (h.lifts.difZ_local (r := c.k)
      (fun z hz => ⟨(k.pocket hz).trans (k.stay hz), (h.hol z hz).mono (k.pocket hz)⟩)).comp
      (f := fun z => (z, v)) (LiftsOn.id.pair (.const _)) fun _ hz => ⟨hz, trivial⟩
  · exact fun z hz => (h.hol z hz).hol_difZ_const (c.wide _) v
  · intro z hz
    rw [← add_zero p]
    exact ((h.hol z hz).mono (k.pocket hz)).price_difZ_disc
      (fun u hu => h.price u (k.stay hz (k.pocket hz hu))) mem_disc_self hv
  · intro d hd z hz
    have a : HasDifZ (fun u => u+d) z v v := by
      simpa only [add_zero] using (HasDifZ.id (x:=z) (v:=v)).add (.const d)
    have g := (h.germ (k.shift hd hz)).hasDifZ_comp (f := fun u : Dom => u+d) (x := z) a
    apply HasDifZ.uniq _ ((h.germ hz).hasDifZ v)
    exact g.congr ((k.near hz).mono fun _ hu => h.sym d hd _ hu)

end

theorem add {f g : Dom → K} (h : c.Air p f) (j : c.Air p g) :
    c.Air p (fun z => f z + g z) :=
  ⟨h.lifts.add j.lifts, fun z hz => (h.hol z hz).add (j.hol z hz),
    fun z hz => (h.price z hz).add (j.price z hz),
    fun d hd z hz => by rw [h.sym d hd z hz, j.sym d hd z hz]⟩

theorem sub {f g : Dom → K} (h : c.Air p f) (j : c.Air p g) :
    c.Air p (fun z => f z - g z) :=
  ⟨h.lifts.sub j.lifts, fun z hz => (h.hol z hz).sub (j.hol z hz),
    fun z hz => (h.price z hz).sub (j.price z hz),
    fun d hd z hz => by rw [h.sym d hd z hz, j.sym d hd z hz]⟩

theorem mul {f g : Dom → K} (h : c.Air p f) (j : c.Air q g) :
    c.Air (p+q) (fun z => f z * g z) :=
  ⟨h.lifts.mul j.lifts, fun z hz => (h.hol z hz).mul (j.hol z hz),
    fun z hz => (h.price z hz).mul (j.price z hz),
    fun d hd z hz => by rw [h.sym d hd z hz, j.sym d hd z hz]⟩

variable {ι κ : Type}

theorem sum [Fintype ι] {f : ι → Dom → K} (h : ∀ i, c.Air p (f i)) :
    c.Air p (fun z => ∑ i, f i z) :=
  ⟨.sum fun i _ => (h i).lifts,
    fun z hz => .sum fun i _ => (h i).hol z hz,
    fun z hz => .sum fun i _ => (h i).price z hz,
    fun d hd z hz => Finset.sum_congr rfl fun i _ => (h i).sym d hd z hz⟩

theorem pi {f : Dom → ι → K} (h : ∀ i, c.Air p (fun z => f z i)) :
    c.Air p f :=
  ⟨.pi fun i => (h i).lifts,
    fun z hz => hol_pi_iff.mpr fun i => (h i).hol z hz,
    fun z hz => price_pi_iff.mpr fun i => (h i).price z hz,
    fun d hd z hz => funext fun i => (h i).sym d hd z hz⟩

theorem apply {f : Dom → ι → K} (h : c.Air p f) (i : ι) :
    c.Air p (fun z => f z i) :=
  ⟨h.lifts.apply i, fun z hz => (h.hol z hz).apply i, fun z hz => (h.price z hz).apply i,
    fun d hd z hz => by rw [h.sym d hd z hz]⟩

theorem matrix {f : Dom → Matrix ι κ K} (h : ∀ i j, c.Air p (fun z => f z i j)) :
    c.Air p f :=
  ⟨.matrix fun i j => (h i j).lifts,
    fun z hz => hol_matrix_iffZ.mpr fun i j => (h i j).hol z hz,
    fun z hz => price_matrix_iff.mpr fun i j => (h i j).price z hz,
    fun d hd z hz => Matrix.ext fun i j => (h i j).sym d hd z hz⟩

theorem entry {f : Dom → Matrix ι κ K} (h : c.Air p f) (i : ι) (j : κ) :
    c.Air p (fun z => f z i j) :=
  ⟨h.lifts.entry i j, fun z hz => (h.hol z hz).entryZ i j,
    fun z hz => price_matrix_iff.mp (h.price z hz) i j,
    fun d hd z hz => by rw [h.sym d hd z hz]⟩

theorem mulVec [Fintype κ] {f : Dom → Matrix ι κ K} {g : Dom → κ → K}
    (h : c.Air p f) (j : c.Air q g) :
    c.Air (p+q) (fun z => f z *ᵥ g z) :=
  pi fun i => sum fun k => (h.entry i k).mul (j.apply k)

theorem matMul [Fintype κ] {β : Type} {f : Dom → Matrix ι κ K} {g : Dom → Matrix κ β K}
    (h : c.Air p f) (r : c.Air q g) :
    c.Air (p+q) (fun z => f z * g z) :=
  matrix fun i j => sum fun k => (h.entry i k).mul (r.entry k j)

section
variable {A R : Type} [Reps A R] [Prices A] [Arcs A] [AddCommGroup A] [Module K A]
    [Cart A] {f : Dom → A} [ArcTheory]

theorem dif_slice (h : c.Air p f) (hz : z ∈ c.arena) (v : KV 4) :
    difZ (fun q => f (z.1, q)) z.2 v = difZ f z (0, v) :=
  ((h.germ hz).hasDifZ_comp (f := fun q => (z.1, q)) (x := z.2)
    ((HasDifZ.const z.1).pair .id)).difZ

omit [AddCommGroup A] [Module K A] [Cart A] in
theorem slice (h : c.Air p f) (hz : z ∈ c.arena) :
    HolAt (fun q => f (z.1, q)) z.2 :=
  (h.germ hz).comp (f := fun q => (z.1, q)) (x := z.2) ((HolAt.const z.1).pair .id)

theorem part [AddCommGroup R] [Module ℝ R] [RepsCart A R] [TransferTheory] [FilterTheory]
    (h : c.Air p f) (k : c.Good) (i : Fin 4) :
    c.Air (p-c.k) (fun z => difZ (fun q => f (z.1, q)) z.2 (Pi.single i 1)) := by
  refine (h.dif k (v := (0, Pi.single i 1)) ?_).congr k (fun z hz => (h.dif_slice hz _).symm)
  refine Price.zero.pair (price_pi_iff.mpr fun j => ?_)
  rw [Pi.single_apply]
  split
  · exact .one
  · exact .zero

end

end Air

section
variable (g : c.Good)
include g

theorem Good.airVel : c.Air (-c.w) (fun z => c.b.vel z.2) where
  lifts := g.reg.k_reg.lifts.comp (f := fun z : Dom => (z.2 2, z.2 3))
    ((LiftsOn.id.snd.apply _).pair (LiftsOn.id.snd.apply _)) fun _ hz => g.band hz.2
  hol z hz := (g.reg.k_reg.hol (z.2 2, z.2 3) (g.band hz.2)).comp
    (f := fun z : Dom => (z.2 2, z.2 3))
    ((Hol.id.snd.apply 2).pair (Hol.id.snd.apply 3)) fun u (hu : u ∈ c.pen z) =>
      have hi : High c.w (u.2-z.2) := g.sub hz.2 hu.2
      (hi.apply 2).pair (hi.apply 3)
  price z hz := g.reg.k_reg.val (z.2 2, z.2 3) (g.band hz.2) _ mem_disc_self
  sym d hd _ hz := sym_vel g.reg (g.shifts d hd) (g.band hz.2)

theorem Good.airMetric : c.Air (-c.w) (fun z => c.b.g z.2) where
  lifts := g.reg.g_reg.lifts.comp LiftsOn.id.snd fun _ hz => g.band hz.2
  hol _ hz := (g.reg.g_reg.hol _ (g.band hz.2)).comp Hol.id.snd fun _ hu => g.sub hz.2 hu.2
  price _ hz := g.reg.g_reg.val _ (g.band hz.2) _ mem_disc_self
  sym d hd _ hz := sym_metric g.reg (g.shifts d hd) (g.band hz.2)

theorem Good.airInv : c.Air (-c.w) (fun z => (c.b.g z.2)⁻¹) where
  lifts := g.reg.g_inv_reg.lifts.comp LiftsOn.id.snd fun _ hz => g.band hz.2
  hol _ hz := (g.reg.g_inv_reg.hol _ (g.band hz.2)).comp Hol.id.snd fun _ hu => g.sub hz.2 hu.2
  price _ hz := g.reg.g_inv_reg.val _ (g.band hz.2) _ mem_disc_self
  sym d hd z hz := congrArg Inv.inv (g.airMetric.sym d hd z hz)

variable [ArcTheory] [TransferTheory] [FilterTheory]

theorem Good.airJac : c.Air (-c.w-c.k) (fun z => T.Glide.jac c.b.vel z.2) :=
  .matrix fun i j => (g.airVel.apply i).part g j

theorem Good.airChrist (i j k : Fin 4) :
    c.Air (-2*c.w-c.k) (fun z => EE.Spot.christ c.b.g z.2 i j k) := by
  have hhalf : Price 0 (EE.half : K) := by
    simpa only [EE.half, map_inv₀, map_ofNat] using Price.real (2⁻¹)
  have d (j k a : Fin 4) : c.Air (-c.w-c.k) (fun z => EE.Spot.dm c.b.g z.2 j k a) :=
    (g.airMetric.entry k a).part g j
  rw [show -2*c.w-c.k = 0 + (-c.w + (-c.w-c.k)) by ring]
  exact (Air.const hhalf).mul (Air.sum fun a =>
    (g.airInv.entry i a).mul (((d j k a).add (d k j a)).sub (d a j k)))

theorem Good.airConn : c.Air (-3*c.w-c.k) (fun z => c.b.velConn z.2) := by
  rw [show -3*c.w-c.k = (-2*c.w-c.k)+ -c.w by ring]
  exact .matrix fun i j => .sum fun k => (g.airChrist i k j).mul (g.airVel.apply k)

end

/-! ## The two transports for Jacobi divergence -/

section Data
variable (c) (S : Dom → KV 4) (e : Dom → K)

def coeff (z : Dom) : KMat 4 4 :=
  T.Glide.jac c.b.vel z.2 + c.b.velConn z.2 + c.b.velConn z.2

def low (z : Dom) : KMat 4 4 :=
  c.b.boostFrame⁻¹ * c.coeff z * c.b.boostFrame

def boosted (z : Dom) : KV 4 := c.b.boostFrame⁻¹ *ᵥ S z

/-- Solve `∂_v X + coeff X = S` in a better frame. -/
def X (z : Dom) := c.b.boostFrame *ᵥ c.solve c.low (c.boosted S) e z

def divX (z : Dom) : K :=
  ∑ i, difZ (fun q => c.X S e (z.1, q) i) z.2 (Pi.single i 1)

def send (z : Dom) : KV 4 := fun _ => c.divX S e z

def eta (z : Dom) := c.solve (fun _ => 0) (c.send S e) e z 0

/-- The density output in glider coordinates. -/
def response (z : Dom) : KMat 4 4 :=
  let v := c.b.vel z.2
  let x := c.X S e z
  Matrix.of fun i j => x i * v j + v i * x j - c.eta S e z * v i * v j

def Shear (z : Dom) : Prop :=
  ∀ᶠ t in nhdsZ 0, e (c.next z t) = e z + t

end Data

theorem symm_response (c : Cylinder) (S e) (z : Dom) : (c.response S e z).IsSymm := by
  ext i j
  simp only [response, Matrix.transpose_apply, Matrix.of_apply]
  ring

structure Jacobi (c : Cylinder) (p : ℝ) (S : Dom → KV 4) (e : Dom → K) : Prop extends c.Good where
  boost : c.b.Boosted c.w
  k_nn : 0 ≤ c.k
  source : c.Air p S
  clock : c.Air 0 e
  range : ∀ z ∈ c.arena, e z ∈ Icc 0 10

namespace Jacobi

variable {S : Dom → KV 4} {e : Dom → K} (h : c.Jacobi p S e)
include h

theorem small (hz : z ∈ c.arena) : Limited (c.low z) := by
  rw [low, coeff, mul_add, mul_add, add_mul, add_mul]
  exact ((h.boost.jac (h.band hz.2)).add (h.boost.conn (h.band hz.2))).add
    (h.boost.conn (h.band hz.2))

variable [ArcTheory] [TransferTheory] [FilterTheory]

theorem first : c.System (-c.w+p) c.low (c.boosted S) e := by
  have a : c.Air (-3*c.w-c.k) c.coeff := by
    have j := h.airJac.mono (q := -3*c.w-c.k) (by linarith only [h.reg.width])
    exact .matrix fun i k => ((j.entry i k).add (h.airConn.entry i k)).add (h.airConn.entry i k)
  have b := ((Air.const h.boost.frame_inv).matMul a).matMul (Air.const h.boost.frame)
  exact ⟨h.toGood, b.reprice (fun _ hz => (h.small hz).price), fun _ => h.small,
    (Air.const h.boost.frame_inv).mulVec h.source, h.clock, h.range⟩

variable [IntegrationTheory] [GenericTheory] [SolveTheory]

theorem zeroX (hz : z ∈ c.arena)
    (zero : ∀ u ∈ c.arena, u.2 2 = z.2 2 → S u = 0) :
    c.X S e z = 0 := by
  rw [X, h.first.zero hz, Matrix.mulVec_zero]
  intro u hu eq
  rw [boosted, zero u hu eq, Matrix.mulVec_zero]

variable [ElemTheory]

theorem airX : c.Air (p-2*c.w) (c.X S e) := by
  rw [show p-2*c.w = -c.w+(-c.w+p) by ring]
  exact (Air.const h.boost.frame).mulVec h.first.air

theorem second : c.System (p-2*c.w-c.k) (fun _ => 0) (c.send S e) e :=
  ⟨h.toGood, Air.const .zero, fun _ _ => .zero,
    .pi fun _ => .sum fun i => (h.airX.apply i).part h.toGood i,
    h.clock, h.range⟩

theorem airEta : c.Air (p-2*c.w-c.k) (c.eta S e) := h.second.air.apply 0

theorem air : c.Air (p-4*c.w-c.k) (c.response S e) := by
  have wu := h.reg.width
  have ku := h.k_nn
  apply Air.matrix
  intro i j
  have x := h.airX
  have v := h.airVel
  refine Air.sub (.add (((x.apply i).mul (v.apply j)).mono ?_)
    (((v.apply i).mul (x.apply j)).mono ?_))
    (((h.airEta.mul (v.apply i)).mul (v.apply j)).mono ?_)
  all_goals linarith only [wu, ku]

theorem dead {P : Set K}
    (stable : ∀ z ∈ c.arena, z.2 2 ∈ P → ∀ u ∈ c.pen z, u.2 2 ∈ P)
    (zero : ∀ z ∈ c.arena, z.2 2 ∈ P → S z = 0)
    (hz : z ∈ c.arena) (hzP : z.2 2 ∈ P) :
    c.response S e z = 0 := by
  have x u hu hp := h.zeroX (z := u) hu (fun a ha e => zero a ha (e.symm ▸ hp))
  have dx u (hu : u ∈ c.arena) (eq : u.2 2 = z.2 2) : c.send S e u = 0 := by
    have hp : u.2 2 ∈ P := eq.symm ▸ hzP
    funext i
    change c.divX S e u = 0
    unfold divX
    apply Finset.sum_eq_zero
    intro j _
    rw [(h.airX.apply j).dif_slice hu]
    exact ((HasDifZ.const 0).congr
      (((c.wide u).near (c.self_pen u)).mono fun a ha =>
        (congrFun (x _ (h.stay hu ha) (stable u hu hp a ha)) j).symm)).difZ
  have e0 : c.eta S e z = 0 := congrFun (h.second.zero hz dx) 0
  ext i j
  simp [response, e0, x z hz hzP]

theorem transport (hz : z ∈ c.arena) (sh : c.Shear e z) :
    difZ (fun q => c.X S e (z.1, q)) z.2 (c.b.vel z.2) +
      c.coeff z *ᵥ c.X S e z = S z := by
  rw [h.airX.dif_slice hz]
  have d := (HasDifZ.const c.b.boostFrame).mulVecZ
    ((h.first.air.germ hz).hasDifZ (0, c.b.vel z.2))
  rw [Matrix.zero_mulVec, zero_add, h.first.equation hz sh] at d
  have cancel : c.b.boostFrame * c.b.boostFrame⁻¹ = 1 :=
    Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr h.boost.frame_det)
  unfold X
  rw [d.difZ, Matrix.mulVec_sub, boosted, Matrix.mulVec_mulVec, cancel,
    Matrix.one_mulVec, Matrix.mulVec_mulVec, low, ← mul_assoc, ← mul_assoc,
    cancel, one_mul, Matrix.mulVec_mulVec, sub_add_cancel]

theorem eta_transport (hz : z ∈ c.arena) (sh : c.Shear e z) :
    difZ (fun q => c.eta S e (z.1, q)) z.2 (c.b.vel z.2) = c.divX S e z := by
  rw [h.airEta.dif_slice hz]
  have d := (h.second.air.germ hz).hasDifZ (0, c.b.vel z.2)
  rw [h.second.equation hz sh, Matrix.zero_mulVec, sub_zero] at d
  exact (d.apply 0).difZ

end Jacobi

/-! ## Divergence calculation -/

variable [ArcTheory]
local notation "V" => KV 4
local notation "M" => KMat 4 4
local notation "δ" i:max => Pi.single i (1 : K)

private theorem expandDif {A : Type} [AddCommGroup A] [Module K A] [Prices A] [Arcs A] [Cart A]
    {x : V} {f : V → A} (hf : HolAt f x) (v : V) :
    difZ f x v = ∑ i, v i • difZ f x (δ i) := by
  simp_rw [← hf.difZ_dir_smul, ← hf.difZ_dir_sum, ← Pi.single_smul]
  simp only [smul_eq_mul, mul_one, Finset.univ_sum_single]

section
variable {g : V → M} {x : V} (hg : HolAt g x) (hs : ∀ᶠ y in nhdsZ x, (g y).IsSymm)

include hg in
private theorem part (j k a : Fin 4) :
    EE.Spot.dm g x j k a = difZ g x (δ j) k a :=
  ((hg.hasDifZ _).entryZ k a).difZ

include hs
omit [ArcTheory] in
private theorem part_sym (j k a : Fin 4) :
    EE.Spot.dm g x j k a = EE.Spot.dm g x j a k :=
  difZ_congr (hs.mono fun _ h => h.apply a k) _

omit [ArcTheory] in
private theorem conn_sym (i a j : Fin 4) :
    EE.Spot.christ g x i a j = EE.Spot.christ g x i j a := by
  unfold EE.Spot.christ EE.christ
  congr 1
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [add_comm, part_sym hs k a j]

include hg

private theorem connect (v : V) (i : Fin 4) :
    connection g x v i = ∑ a, ∑ j, EE.Spot.christ g x i a j * v a * v j := by
  rw [connection, expandDif hg v]
  simp only [Matrix.mulVec, dotProduct, Pi.sub_apply, T.Glide.pair, Matrix.sum_apply,
    Matrix.smul_apply, smul_eq_mul, EE.Spot.christ, EE.christ, EE.half, map_inv₀, map_ofNat,
    ← part hg]
  tensor_ring [part_sym hs]

end

section
variable {v Y : V → V} {e : V → K} {x : V}
    (hv : HolAt v x) (hY : HolAt Y x) (he : HolAt e x)
include hv hY he

private def field (v Y : V → V) (e : V → K) (x : V) : M :=
  Matrix.of fun i j => Y x i * v x j + v x i * Y x j - e x * v x i * v x j

private theorem der_field (a i j : Fin 4) :
    EE.Spot.dm (field v Y e) x a i j =
      difZ Y x (δ a) i * v x j + Y x i * difZ v x (δ a) j +
      (difZ v x (δ a) i * Y x j + v x i * difZ Y x (δ a) j) -
      ((difZ e x (δ a) * v x i + e x * difZ v x (δ a) i) * v x j +
        e x * v x i * difZ v x (δ a) j) := by
  have d := hY.hasDifZ (δ a)
  have r := hv.hasDifZ (δ a)
  exact ((((d.apply i).mul (r.apply j)).add ((r.apply i).mul (d.apply j))).sub
    (((he.hasDifZ _).mul (r.apply i)).mul (r.apply j))).difZ

private def gamma (g : V → M) (v : V → V) (x : V) : M :=
  Matrix.of fun i j => ∑ k, EE.Spot.christ g x i k j * v x k

private theorem divergence_formula {g : V → M} (hg : HolAt g x)
    (hs : ∀ᶠ y in nhdsZ x, (g y).IsSymm) (i : Fin 4) :
    EE.Spot.divDen g (field v Y e) x i =
      (difZ Y x (v x) + ((T.Glide.jac v x + gamma g v x + gamma g v x) *ᵥ Y x)) i +
      (∑ a, difZ v x (δ a) a) * (Y x i - e x * v x i) +
      ((∑ a, difZ Y x (δ a) a) - difZ e x (v x)) * v x i -
      e x * (difZ v x (v x) + connection g x (v x)) i := by
  rw [expandDif hY (v x), expandDif he (v x), expandDif hv (v x)]
  simp only [EE.Spot.divDen, EE.divDen, der_field hv hY he, Pi.add_apply,
    connect hg hs]
  have ja i j : T.Glide.jac v x i j = difZ v x (δ j) i := ((hv.hasDifZ _).apply i).difZ
  simp only [field, Matrix.mulVec, dotProduct, Matrix.add_apply, gamma, Matrix.of_apply, ja,
    Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  tensor_ring! [conn_sym hs]

end

omit [ArcTheory] in
theorem Good.metric_sym {q} (g : c.Good) (hq : q ∈ c.region) : (c.b.g q).IsSymm := by
  rw [Spine.g]
  apply Matrix.IsSymm.smul
  rw [T.Glide.pull, Matrix.IsSymm, Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose,
    g.reg.cart_symm (g.reg.toCharted.into (g.band hq)), mul_assoc]

omit [ArcTheory] in
theorem Good.region_near {q} (g : c.Good) (hq : q ∈ c.region) : NearZ q c.region :=
  ((WideZ.box ..).near mem_box_self).mono (g.inside q hq)

theorem Good.diag (g : c.Good) (hz : z ∈ c.arena) (i : Fin 4) :
    difZ c.b.vel z.2 (δ i) i = 0 := by
  have d := ((g.airVel.slice hz).hasDifZ (δ i)).apply i
  by_cases l : i = 2
  · subst i
    exact d.uniq ((HasDifZ.const 0).congr
      ((g.region_near hz.2).mono fun _ h => (g.reg.vel_p (g.band h)).symm))
  by_cases r : i = 3
  · subst i
    exact d.uniq ((HasDifZ.const 1).congr
      ((g.region_near hz.2).mono fun _ h => (g.reg.vel_s (g.band h)).symm))
  have p : HasDifZ (fun q => (q 2, q 3)) z.2 (δ i) 0 := by
    have a := HasDifZ.id (x:=z.2) (v:=δ i)
    simpa only [Pi.single_eq_of_ne (Ne.symm l), Pi.single_eq_of_ne (Ne.symm r)]
      using! (a.apply 2).pair (a.apply 3)
  have k := (g.reg.k_reg.hol (z.2 2, z.2 3) (g.band hz.2)).atZ (.disc ..)
  have t := k.hasDifZ_comp (f := fun q : V => (q 2, q 3)) (x := z.2) p
  have zero : difZ (Function.uncurry c.b.k) (z.2 2, z.2 3) 0 = 0 :=
    map_zero k.difZLinear
  rw [zero] at t
  exact d.uniq (t.apply i)

variable [TransferTheory] [FilterTheory] [IntegrationTheory] [GenericTheory] [SolveTheory]
    [ElemTheory]

theorem Jacobi.divergence {S : Dom → KV 4} {e : Dom → K}
    (h : c.Jacobi p S e) (hz : z ∈ c.arena) (sh : c.Shear e z) :
    EE.Spot.divDen c.b.g (fun q => c.response S e (z.1, q)) z.2 = S z := by
  let Y (q : V) := c.X S e (z.1, q)
  let a (q : V) := c.eta S e (z.1, q)
  have hv : HolAt c.b.vel z.2 := h.airVel.slice hz
  have hy : HolAt Y z.2 := h.airX.slice hz
  have ha : HolAt a z.2 := h.airEta.slice hz
  have hg : HolAt c.b.g z.2 := h.airMetric.slice hz
  have hs : ∀ᶠ q in nhdsZ z.2, (c.b.g q).IsSymm :=
    (h.region_near hz.2).mono fun _ => h.metric_sym
  have ea : difZ a z.2 (c.b.vel z.2) = ∑ i, difZ Y z.2 (δ i) i :=
    (h.eta_transport hz sh).trans (Finset.sum_congr rfl fun i _ =>
      ((hy.hasDifZ (δ i)).apply i).difZ)
  funext i
  change EE.Spot.divDen c.b.g (field c.b.vel Y a) z.2 i = _
  rw [divergence_formula hv hy ha hg hs, h.reg.geo (h.band hz.2), Pi.zero_apply,
    mul_zero, sub_zero, ea, sub_self, zero_mul, add_zero,
    Finset.sum_eq_zero (fun j _ => h.diag hz j), zero_mul, add_zero]
  exact congrFun (h.transport hz sh) i

end Course.Cylinder

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.Tail.Nebula.Splice
