module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.T.Det.Rim
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.T.Glide.BeltGeometry
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.T.Glide.Jac
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseIntegrationGenericAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseFixedPrice
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseArcMean
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseZPrice

/-!
# The glider at a crossing

Through the unboosted belt frame. Supplies the `Rim` hypothesis
of `Stock` and more data at an equatorial crossing. In particular,
the mirror effect on the pose and the corresponding diagonal
Jacobian will be used when aligning flags for Weyl jet comparison.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.T.Det

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

section
open ZoomCalc Glide Matrix Filter Stage

/-! ## Inverting coordinates -/

section
variable [Zoom] {A : Type} [AddCommGroup A] [Module K A] [Prices A] [Arcs A] [Cart A]
  {w : ℝ} {x : A} {f : A → A} {M : A →ₗ[K] A}

structure Rise (f : A → A) (M : A →ₗ[K] A) (w : ℝ) (x : A) : Prop where
  hol : Hol f (disc w x)
  iso {p y} : Price p (M y) ↔ Price p y
  lip : ∃ d > 0, PriceLip d (fun y => y - M (f y)) (disc w x)

open Classical in
def back (f : A → A) (w : ℝ) (x z : A) : A :=
  if h : ∃ y ∈ disc w x, f y = z then h.choose else 0

namespace Rise
variable {y z : A}

lemma price (h : Rise f M w x) (hy : y ∈ disc w x) (hz : z ∈ disc w x)
    {p} : Price p (y-z) ↔ Price p (f y - f z) := by
  obtain ⟨d,hd,g⟩ := h.lip
  rw [g.price_iff hd hy hz (exists_price _), sub_right_comm y, sub_self, sub_right_comm z,
    sub_self, zero_sub, zero_sub, ←neg_sub_neg, neg_neg, neg_neg, ←map_sub, h.iso]
  constructor <;> intro h' <;> rw [←neg_sub] <;> exact h'.neg

lemma into (h : Rise f M w x) (hy : y ∈ disc w x) :
    f y ∈ disc w (f x) :=
  let ⟨_,p,q⟩ := hy
  ((h.price hy mem_disc_self).mp q).high p

private lemma basin (h : Rise f M w x) (hz : z ∈ disc w (f x)) :
    BasinZ (fun y => y - M (f y) + M z) (disc w x) := by
  obtain ⟨d,hd,g⟩ := h.lip
  refine .of_disc (fun y hy u hu p q => ?_) hd ?_
  · rw [add_sub_add_right_eq_sub]
    exact g.price hy hu q
  · obtain ⟨_,p,q⟩ := hz
    change High w _
    rw [sub_add_eq_add_sub, add_comm, sub_right_comm, add_sub_cancel_right, ←map_sub]
    exact (h.iso.mpr q).high p

private lemma fixed (h : Rise f M w x) (hz : z ∈ disc w (f x)) :
    let y := fixedZ (fun a => a - M (f a) + M z) (disc w x)
    y ∈ disc w x ∧ f y = z := by
  intro y
  obtain ⟨g,e⟩ := (basin h hz).spec
  refine ⟨g, eq_of_price (fun p => h.iso.mp ?_)⟩
  have e : y - (M (f y) - M z) = y := by rw [sub_sub_eq_add_sub, ←sub_add_eq_add_sub]; exact e
  rw [map_sub, sub_eq_self.mp e]
  exact .zero

lemma spec (h : Rise f M w x) (hz : z ∈ disc w (f x)) :
    back f w x z ∈ disc w x ∧ f (back f w x z) = z := by
  have e : ∃ y ∈ disc w x, f y = z := ⟨_, h.fixed hz⟩
  rw [back, dite_eq_left e]
  exact e.choose_spec

lemma back_eq (h : Rise f M w x) (hy : y ∈ disc w x) (e : f y = z) :
    back f w x z = y := by
  subst z
  obtain ⟨m,e⟩ := h.spec (h.into hy)
  exact eq_of_price fun _ => (h.price m hy).mpr (by rw [e, sub_self]; exact .zero)

lemma hol_param [ArcTheory] {B : Type} [Arcs B] {g : B → A → A} {a : B → A} {U}
    (hg : Hol (fun p => g p.1 p.2) (U ×ˢ disc w x))
    (ha : Hol a U)
    (h : ∀ b ∈ U, Rise (g b) M w x)
    (hua : ∀ b ∈ U, a b ∈ disc w (g b x)) :
    Hol (fun b => back (g b) w x (a b)) U := by
  exact (hol_fixedZ_prod (fun b hb => basin (h b hb) (hua b hb))
    ((Hol.id.snd.sub (hg.linear M)).add ((ha.linear M).comp Hol.id.fst (fun _ h => h.1)))).congr
    (fun b hb => by obtain ⟨m,e⟩ := fixed (h b hb) (hua b hb); exact ((h b hb).back_eq m e).symm)

variable [ArcTheory]

lemma inverse (h : Rise f M w x) : Hol (back f w x) (disc w (f x)) :=
  hol_param (g := fun _ => f)
    (h.hol.comp Hol.id.snd (fun _ h => h.2)) .id (fun _ _ => h) (fun _ h => h)

lemma make (hf : Hol f (disc w x))
    (iso : ∀ {p y}, Price p (M y) ↔ Price p y)
    {d} (hd : 0 < d)
    (der : ∀ y ∈ disc w x, ∀ v, Price 0 v → Price d (v - M (difZ f y v))) :
    Rise f M w x := by
  refine ⟨hf, iso, _, hd, fun y hy z hz p q => ?_⟩
  rw [add_comm]
  refine (Hol.id.sub (hf.linear M)).price_sub_of_difZ ?_ hy hz q
  intro t ht v hv
  rw [(HasDifZ.id.sub (((hf.atZ (show NearZ t _ from ⟨_, disc_subset ht⟩)).hasDifZ _).linear M)).difZ]
  exact der _ ht v hv

end Rise
end

/-! ## Pose map -/

section
variable [Zoom] {x : KV 2}

lemma deriv_stack {A : Type} [AddCommGroup A] [Module K A]
    {f g : A → KV 2} {x v : A} {u w}
    (h : HasDifZ f x v u) (i : HasDifZ g x v w) :
    HasDifZ (fun y => stack2 (f y) (g y)) x v (stack2 u w) := by
  rw [hasDifZ_pi_iff]
  intro j
  fin_cases j
  · exact h.apply 0
  · exact h.apply 1
  · exact i.apply 0
  · exact i.apply 1

lemma deriv_vec {A : Type} [AddCommGroup A] [Module K A]
    {f g : A → K} {x v : A} {u w}
    (h : HasDifZ f x v u) (i : HasDifZ g x v w) :
    HasDifZ (fun y => vec2 (f y) (g y)) x v (vec2 u w) := by
  rw [hasDifZ_pi_iff]
  intro j; fin_cases j <;> assumption

lemma hol_vec {A : Type} [Arcs A] {U : Set A} {f g : A → K}
    (h : Hol f U) (i : Hol g U) :
    Hol (fun y => vec2 (f y) (g y)) U := by
  rw [hol_pi_iff]
  intro j; fin_cases j <;> assumption

def rake (f : KV 2 → KV 2) (x : KV 2) : KMat 2 2 :=
  of fun i j => difZ f x (Pi.single j 1) i

variable [ArcTheory] {f : KV 2 → KV 2}

lemma rake_mul (h : HolAt f x) (v : KV 2) :
    rake f x *ᵥ v = difZ f x v := by
  ext i
  have e : v 0 • Pi.single 0 1 + v 1 • Pi.single 1 1 = v := by ext j; fin_cases j <;> simp
  simp only [rake, mulVec, dotProduct, of_apply, Fin.sum_univ_two]
  conv_rhs => rw [←e, h.difZ_dir_add, h.difZ_dir_smul, h.difZ_dir_smul]
  rw [Pi.add_apply, Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul,
    mul_comm (v 0), mul_comm (v 1)]

lemma hol_rake {w} (h : Hol f (disc w x)) :
    Hol (rake f) (disc w x) := by
  change Hol (fun y i j => rake f y i j) _
  exact hol_pi_iff.mpr fun i => hol_pi_iff.mpr fun _ =>
    (h.hol_difZ_const (.disc ..) _).apply i

omit [ArcTheory] in
lemma hol_diag {A : Type} [Arcs A] {f g : A → KMat 2 2} {U}
    (h : Hol f U) (k : Hol g U) :
    Hol (fun x => diag2 (f x) (g x)) U := by
  change Hol (fun x i j => diag2 (f x) (g x) i j) _
  rw [hol_pi_iff]
  change Hol (fun x i => f x i) _ at h
  change Hol (fun x i => g x i) _ at k
  intro i
  fin_cases i
  · exact hol_stack2 (h.apply 0) (.const _)
  · exact hol_stack2 (h.apply 1) (.const _)
  · exact hol_stack2 (.const _) (k.apply 0)
  · exact hol_stack2 (.const _) (k.apply 1)

end

variable [Request] [Design] [Block] [Ridge] [Loop]

def stance (l : Lane) (b : Spine K) (z : KV 2) :=
  b.pose (.base l) (z 0) (z 1)

def root (z : KV 2) : K × K := (z 0, z 1)

def two (z : K × K) : KV 2 := vec2 z.1 z.2

section
variable {l : Lane} {b : Ann K} {x y z : KV 2} {w : ℝ}

lemma stance_hol (a : Kit l b) (hz : z 0 ∈ disc 0 b.p₀) :
    Hol (stance l b.toSpine) (disc (s 282) z) := by
  change Hol (fun z' => Function.uncurry (b.pose (.base l)) (root z')) _
  have m : root z ∈ b.cyl := central a.regular hz
  refine (a.pose.hol _ m).comp
    (show Hol root _ from (Hol.id.apply 0).pair (Hol.id.apply 1)) ?_
  intro y hy
  change High _ _
  change High _ ((y 0 - z 0), y 1 - z 1)
  obtain ⟨_,p,q⟩ := hy
  exact ⟨_,p,q.apply 0,q.apply 1⟩

def board (l : Lane) (b : Spine K) (q : KV 4) :=
  stack2 (top2 q) (stance l b (bot2 q))

lemma board_hol (a : Kit l b) {q : KV 4} (hq : q 2 ∈ disc 0 b.p₀) :
    HolAt (board l b.toSpine) q := by
  refine ⟨s 282, hol_stack2 (hol_top2 .id)
    ((stance_hol a (z := bot2 q) hq).comp (hol_bot2 .id) ?_)⟩
  intro y hy
  obtain ⟨_,p,q⟩ := hy
  exact ⟨_,p,fun i => by fin_cases i; exact q.apply 2; exact q.apply 3⟩

variable [ArcTheory]

lemma jac_board (a : Kit l b) {q : KV 4} (hq : q 2 ∈ disc 0 b.p₀) :
    Glide.jac (board l b.toSpine) q =
      diag2 1 (rake (stance l b.toSpine) (bot2 q)) := by
  have h := (stance_hol a (z := bot2 q) hq).atZ (.disc ..)
  unfold board
  generalize stance l b.toSpine = f at h ⊢
  refine jac_eq_of_hasDifZ fun v => ?_
  rw [diag2_mulVec, one_mulVec, rake_mul h]
  have ht : HasDifZ top2 q v (top2 v) :=
    deriv_vec (HasDifZ.id.apply 0) (HasDifZ.id.apply 1)
  have hb : HasDifZ bot2 q v (bot2 v) :=
    deriv_vec (HasDifZ.id.apply 2) (HasDifZ.id.apply 3)
  exact deriv_stack ht (hb.comp h)

variable [Belt.Geometry]

omit [ArcTheory] in
lemma bound (a : Kit l b) (hz : z 0 ∈ disc 0 b.p₀) :
    Cart.size (stance l b.toSpine z) ≤ 20 :=
  le_trans ((Belt.Geometry.base l).box_small
    (a.position.box (z 1) (central a.regular hz))).le (by norm_num)

omit [ArcTheory] [Belt.Geometry] in
lemma send_board (l : Lane) (b : Spine K) (q : KV 4) :
    (Belt.base l).send4 (board l b q) =
    (Belt.base l).send (q 0) (q 1) (b.pose (.base l) (q 2) (q 3)) := by
  rw [Belt.send4, board, bot2_stack2]
  rfl

lemma chart_jac (a : Kit l b) {q : KV 4} (hq : q 2 ∈ disc 0 b.p₀) :
    Glide.jac b.chart q =
      (Belt.base l).jac (q 0) (q 1) (stance l b.toSpine (bot2 q)) *
        diag2 1 (rake (stance l b.toSpine) (bot2 q)) := by
  have e : b.chart =ᶠ[nhdsZ q] (Belt.base l).send4 ∘ board l b.toSpine := by
    refine mem_nhdsZ.mpr ⟨0, fun y hy => ?_⟩
    have m := central a.regular (onward hq ((show High _ _ from hy).apply 2))
    change b.chart y = _
    rw [a.position.chart (q := y) m, Function.comp_apply, send_board]
  have m : board l b.toSpine q ∈ Belt.patch := by
    change Cart.size (bot2 _) ≤ _
    rw [board, bot2_stack2]
    exact bound a hq
  have g := Belt.Geometry.base l
  rw [jac_congr e, jac_comp ((g.send_rate.hol _ m).atZ (.disc ..))
    (board_hol a hq), g.jac_send m, jac_board a hq, board, bot2_stack2]
  rfl

omit [ArcTheory] in
lemma charge_jac (a : Kit l b) (t y z) :
    (Belt.base l).jac t y z * gauge b.toSpine =
      b.len • (Belt.base l).frame t y z := by
  have g := Belt.Geometry.base l
  ext i j
  rw [Matrix.smul_apply, smul_eq_mul, gauge, mul_diagonal, a.regular.red, a.position.len]
  fin_cases j
  · change _ * (_ * _) = _
    erw [g.jac_zero, g.frame_zero, ← K.sqrt_real, map_ofNat]
    ring
  · change _ * (_ / _) = _
    erw [g.jac_one, g.frame_one]
    ring
  · rw [g.jac_mer _ _ _ _ _ (by decide)]
    exact mul_one _
  · rw [g.jac_mer _ _ _ _ _ (by decide)]
    exact mul_one _

omit [ArcTheory] [Ridge] [Loop] [Belt.Geometry] in
lemma gauge_comm (b : Spine K) (M : KMat 2 2) :
    diag2 1 M * gauge b = gauge b * diag2 1 M := by
  have e : gauge b = diag2 (diagonal (vec2 (b.len*b.red) (b.len/3))) 1 := by
    ext i j; fin_cases i <;> fin_cases j <;> rfl
  rw [e, diag2_mul, diag2_mul, one_mul, one_mul, mul_one, mul_one]

omit [ArcTheory] [Ridge] [Loop] [Belt.Geometry] in
private lemma align (A B C G F : KMat 4 4) {s : K} (hs : s ≠ 0)
    (h : A*B = s • (F*C)) :
    Bᵀ * ((s^2)⁻¹ • (Aᵀ * G * A)) * B = Cᵀ * (Fᵀ * G * F) * C := by
  rw [Matrix.mul_smul, smul_mul, ←mul_assoc, mul_assoc _ A B, ←mul_assoc _ _ G,
    ←transpose_mul, h, transpose_smul, transpose_mul, smul_mul, smul_mul,
    Matrix.mul_smul, smul_smul s, ← sq, inv_smul_smul₀ (pow_ne_zero _ hs)]
  simp only [Matrix.mul_assoc]

/-- `plate` written entirely with belt frame and pose Jacobian. -/
lemma plate_eq (a : Kit l b) (hz : z 0 ∈ disc 0 b.p₀) :
    plate b.toSpine (root z) =
      let S := diag2 1 (rake (stance l b.toSpine) z)
      Sᵀ * (Belt.base l).met b.gCart (stance l b.toSpine z) * S := by
  let q := ![0,0,z 0,z 1]
  have chart : b.chart q = (Belt.base l).send 0 0 (stance l b.toSpine z) :=
    a.position.chart (central a.regular hz)
  change (gauge _)ᵀ * b.g q * _ = _
  rw [Spine.g, Glide.pull, chart]
  refine align _ _ _ _ _ a.regular.len.pos.ne' ?_
  rw [chart_jac a hz, show bot2 q = z from vec2_eta z,
    mul_assoc, gauge_comm, ←mul_assoc, charge_jac a, smul_mul]
  rfl

variable [GenericTheory]

omit [ArcTheory] in
lemma stance_free (a : Kit l b) (hz : z 0 ∈ disc 0 b.p₀) :
    ∀ y ∈ disc (s 282) z, Price 0 (stance l b.toSpine y) := by
  intro y hy
  apply Cart.price_size.mp
  have h := bound a (z := y) (onward hz (((show High _ _ from hy).apply 0).mono (by price [])))
  zprice +sign [h, Cart.size_nonneg (stance l b.toSpine y)]

lemma on_rim (a : Kit l b) (w : Weld l b.gCart (s 280)) : Rim l b := by
  refine ⟨a.regular, sized_of_position a.position a.regular.len.pos.ne', ?_⟩
  intro p hp
  let z := two p
  have hz : z 0 ∈ disc 0 b.p₀ := hp
  let f := stance l b.toSpine
  have h := stance_hol a hz
  have sub : disc (s 284) z ⊆ disc (s 282) z :=
    fun _ g => (show High _ _ from g).mono (by price [])
  have m : Hol (fun y => (Belt.base l).met b.gCart (f y)) (disc (s 284) z) :=
    (w.hol (f z) (a.position.box _ (central a.regular hz))).comp
      (h.mono sub) (fun _ g => (h.high_sub_disc (stance_free a hz)
        (sub g) mem_disc_self g).mono (by price []))
  have r := (hol_diag (.const 1) (hol_rake h)).mono sub
  have t := r.linear (transposeLinearEquiv _ _ K K).toLinearMap
  have k : Hol (fun y => plate b.toSpine (root y)) (disc (s 284) z) :=
    ((t.mul m).mul r).congr (fun y g => (plate_eq a
      (onward hz (((show High _ _ from g).apply 0).mono (by price [])))).symm)
  have v : Hol two (disc (s 284) p) := hol_vec Hol.id.fst Hol.id.snd
  have e : plate b.toSpine = (fun r => plate b.toSpine (root (two r))) :=
    funext fun r => congrArg (plate b.toSpine) (by rfl : r = root (two r))
  rw [e]
  exact k.comp v (fun _ ⟨_,p,q⟩ => ⟨_,p,fun i => by fin_cases i; exact q.1; exact q.2⟩)

end

theorem provideStock [Forecast] [Gold] [Tuned] [MainBase] [BareMain] [DiskBase] [BareDisk]
    [Fleet] [Fleet.True] [ArcTheory] [Belt.Geometry] [GenericTheory] :
    Stock where
  rim l := by
    refine on_rim (Fleet.good l).toKit ?_
    cases l with
    | main =>
      rw [Fleet.True.main, BareMain.ann]
      change Weld .main (Tuned.run MainBase.g).gCart _
      rw [Tuned.gCart MainBase.adjusted]
      exact MainBase.adjusted.weld
    | disk i =>
      rw [Fleet.True.disk, BareDisk.gCart]
      exact (DiskBase.weld i).mono (by price [])

/-! ## Equator -/

def cross (j : Fin 2) (p : K) := vec2 p (half j)

def sign [Zoom] (j : Fin 2) : K := vec2 1 (-1) j

section
variable [GenericTheory]

omit [Ridge] [Loop] in
lemma abs2 (z : KV 2) (i : Fin 2) : |z i| ≤ Cart.size z :=
  Cart.abs_coord_le_size z (show Cart.Index (KV 2) from ⟨i, ()⟩)

omit [Ridge] [Loop] in
lemma mirror_size (z : KV 2) : Cart.size (Belt.mirror z) ≤ Cart.size z := by
  refine Cart.size_le_iff.mpr ⟨Cart.size_nonneg _, ?_⟩
  rintro ⟨i, _⟩
  fin_cases i
  · exact abs2 z 0
  · change |-z 1| ≤ _
    rw [abs_neg]
    exact abs2 z 1

variable [Belt.Geometry] {b : Ann K} {p t : K}

omit [GenericTheory] [Ridge] [Loop] [Belt.Geometry] in
lemma twice (j : Fin 2) : Turn (2 * half j) := by
  have a : Turn (2 * (0 : K)) := by rw [Turn, mul_zero, zero_div]; exact .zero
  fin_cases j
  · exact a
  · change Turn (2 * K.pi)
    rw [Turn, div_self (by zprice [])]; exact .one

lemma mirror_pose (a : Kit .main b) (hp : p ∈ disc 0 b.p₀)
    (j : Fin 2) (t) :
    let z := vec2 p t
    let y := vec2 p (2*half j - t)
    stance .main b.toSpine y = Belt.mirror (stance .main b.toSpine z) := by
  intro z y
  let q := vec4 0 0 p t
  let q' := vec4 0 0 p (2*half j - t)
  have m := central a.regular hp
  have d : Deck (q' - Glide.flip q) := by
    have ht : Turn (0 : K) := by rw [Turn, zero_div]; exact .zero
    change 0 - -0 = (0 : K) ∧ Turn (0 - -0) ∧ p-p=0 ∧ Turn (2*half j - t - -t)
    rw [neg_zero, sub_self, sub_self, sub_neg_eq_add, sub_add_cancel]
    exact ⟨rfl, ht, rfl, twice j⟩
  have c := a.regular.toCharted
  have e : b.chart q = (Belt.base .main).send 0 0 (stance .main b.toSpine z) :=
    a.position.chart m
  have g := Belt.Geometry.base .main
  change (Belt.base .main).find (b.chart q') = _
  rw [(c.chart_eq (q := q') (r := Glide.flip q) m m).mpr d, c.chart_flip (q := q) m,
    e, ←g.send_rev]
  exact g.find_send (-0) (-0) ((mirror_size _).trans (bound a hp))

lemma equator (a : Kit .main b) (hp : p ∈ disc 0 b.p₀)
    (j : Fin 2) : stance .main b.toSpine (cross j p) 1 = 0 := by
  have e := mirror_pose a hp j (half j)
  rw [two_mul, add_sub_cancel_right] at e
  let z := stance .main b.toSpine (cross j p)
  have h : z 1 = - z 1 := congrFun e 1
  change z 1 = 0
  linear_combination h / 2

variable [ArcTheory]

def axle (b : Spine K) (j : Fin 2) (p : K) : KV 2 :=
  let R := rake (stance .main b) (cross j p)
  vec2 (R 0 0) (R 1 1)

private lemma axis (a : Kit .main b) (hp : p ∈ disc 0 b.p₀) (j : Fin 2) :
    let R := rake (stance .main b.toSpine) (cross j p)
    R 1 0 = 0 ∧ R 0 1 = 0 ∧
      R 0 0 = b.poseP (.base .main) p (half j) 0 ∧
      R 1 1 = b.poseT (.base .main) p (half j) 1 := by
  let f := stance .main b.toSpine
  let e₀ : KV 2 := Pi.single 0 1
  let e₁ : KV 2 := Pi.single 1 1
  have P : HasDifZ (cross j) p 1 e₀ := by
    rw [show e₀ = vec2 1 0 from ext2 (by simp [e₀]) (by simp [e₀])]
    exact deriv_vec HasDifZ.id (.const _)
  have T : HasDifZ (vec2 p) (half j) 1 e₁ := by
    rw [show e₁ = vec2 0 1 from ext2 (by simp [e₁]) (by simp [e₁])]
    exact deriv_vec (.const _) HasDifZ.id
  have c : HolAt f (cross j p) := (stance_hol a hp).atZ (.disc ..)
  have d := P.comp c
  have k := T.comp c
  refine ⟨?_, ?_, congrFun d.difZ.symm 0, congrFun k.difZ.symm 1⟩
  · exact ((d.apply 1).congr (g := fun _ => 0)
      (mem_nhdsZ.mpr ⟨0, fun _ h => equator a (onward hp h) j⟩)).uniq (.const _)
  · let g (t : K) := vec2 p (2*half j - t)
    have T' : HasDifZ g (half j) 1 (-e₁) := by
      rw [show -e₁ = vec2 0 (0-1) from ext2 (by simp [e₁]) (by simp [e₁])]
      exact deriv_vec (.const _) ((HasDifZ.const _).sub .id)
    have eq : g (half j) = cross j p := by simp [g, cross, two_mul]
    have k' := T'.comp (show HolAt f (g (half j)) by rwa [eq])
    rw [eq, c.difZ_dir_neg] at k'
    let x := difZ f (cross j p) e₁ 0
    have h : -x = x :=
      ((k'.apply 0).congr (Eventually.of_forall fun t => congrFun (mirror_pose a hp j t) 0)).uniq
        (k.apply 0)
    change x = 0
    linear_combination -h / 2

lemma rake_diag (a : Kit .main b) (hp : p ∈ disc 0 b.p₀) (j : Fin 2) :
    rake (stance .main b.toSpine) (cross j p) =
      Matrix.diagonal (axle b.toSpine j p) := by
  obtain ⟨c,d,_⟩ := axis a hp j
  ext r s
  fin_cases r <;> fin_cases s
  · rfl
  · exact d
  · exact c
  · rfl

lemma axle_price (a : Kit .main b) (hp : p ∈ disc 0 b.p₀)
    (j i : Fin 2) : ExactPrice 0 (axle b.toSpine j p i) ∧
      0 < sign j * axle b.toSpine j p i := by
  have c : (half j).cos = (sign j : K) := by
    fin_cases j
    · exact K.cos_zero
    · exact K.cos_pi
  obtain ⟨_,_,u,v⟩ := axis a hp j
  have m := central a.regular hp
  have g : |axle b.toSpine j p i - sign j| ≤ 0.00001 := by
    rw [←c]
    fin_cases i
    · have d := (abs2 _ 0).trans (a.position.poseP (half j) m)
      rw [a.position.orient, ite_eq_left rfl, neg_one_smul, Pi.add_apply, ←u] at d
      rw [sub_eq_add_neg]
      exact d
    · have d := (abs2 _ 1).trans (a.position.poseT (half j) m)
      rw [Pi.sub_apply, ←v] at d
      exact d
  generalize axle _ _ _ _ = x at *
  obtain ⟨d,e⟩ := abs_le.mp g
  have s : (sign j : K) = 1 ∨ (sign j : K) = -1 := by fin_cases j; left; rfl; right; rfl
  rcases s with s|s
  · rw [s] at d e ⊢
    have : 0.9 ≤ x := by linear_combination d
    have : x ≤ 1.1 := by linear_combination e
    zprice +sign [‹0.9 ≤ x›, this]
  · rw [s] at d e ⊢
    have : x ≤ -0.9 := by linear_combination e
    have : -1.1 ≤ x := by linear_combination d
    zprice +sign [‹x ≤ -0.9›, this]

lemma stance_rise (a : Kit .main b) (hp : p ∈ disc 0 b.p₀) (j : Fin 2) :
    ∃ M, Rise (stance .main b.toSpine) M (s 284) (cross j p) := by
  let x := cross j p
  let f := stance .main b.toSpine
  let z := axle b.toSpine j p
  let M := (diagonal (fun i => (z i)⁻¹)).toLin'
  have e (v : KV 2) i : M v i = (z i)⁻¹ * v i :=
    mulVec_diagonal (fun i => (z i)⁻¹) v i
  have g (i) : ExactPrice 0 (z i) := (axle_price a hp j i).1
  have iso {p y} : Price p (M y) ↔ Price p y := by
    constructor
    · intro h i
      have k := h i
      rw [e] at k
      zprice [g i,k]
    · intro h i
      rw [e]; zprice [g i,h i]
  have h : Hol f (disc (s 282) x) := stance_hol a hp
  have sub : disc (s 284) x ⊆ disc (s 282) x :=
    fun _ q => (show High _ _ from q).mono (by price [])
  refine ⟨M, Rise.make (h.mono sub) iso (d := 1) (by norm_num) ?_⟩
  intro y hy v hv
  have d := (h.hol_difZ_const (.disc ..) v).price_sub_disc
    (fun _ u => h.price_difZ_disc (stance_free a hp) u hv)
    (mem_disc_self) (sub hy)
    (show Price (s 284) (x-y) by rw [←neg_sub]; exact (show High _ _ from hy).price.neg)
  have r : M (difZ f x v) = v := by
    have eq : rake f x = diagonal z := rake_diag a hp j
    ext i
    rw [←rake_mul (h.atZ (.disc ..)), eq, e, mulVec_diagonal, inv_mul_cancel_left₀]
    zprice [g i]
  have i := iso.mpr (d.mono (show 1 ≤ _ by price []))
  rwa [map_sub,r] at i

lemma stance_seek (a : Kit .main b) (hp : p ∈ disc 0 b.p₀) {j : Fin 2}
    {y : KV 2} (hy : y 1 = 0)
    {r : ℝ} (hr : s 284 < r) (d : Price r (y - stance .main b.toSpine (cross j p))) :
    ∃ q, Price r (q-p) ∧ stance .main b.toSpine (cross j q) = y := by
  obtain ⟨M,h⟩ := stance_rise a hp j
  obtain ⟨z,m,e⟩ : ∃ z ∈ disc (s 284) (cross j p), stance .main b.toSpine z = y :=
    ⟨_,h.spec (d.high hr)⟩
  have pr : Price r (z - cross j p) := (h.price m mem_disc_self).mpr (by rw [e]; exact d)
  let z' := vec2 (z 0) (2*half j - z 1)
  have d' : Price r (z' - cross j p) := by
    intro i
    fin_cases i
    · exact pr 0
    · change Price r (2*half j - z 1 - half j)
      rw [two_mul,sub_right_comm,add_sub_cancel_right,←neg_sub]
      exact (pr 1).neg
  have e' : stance .main b.toSpine z' = y := by
    have h0 := onward hp (((show High _ _ from m).apply 0).mono (by price []))
    have k := mirror_pose a h0 j (z 1)
    change stance .main b.toSpine z' = _ at k
    rw [k, vec2_eta, e]
    exact ext2 rfl (by change -y 1 = y 1; rw [hy, neg_zero])
  have eq : 2*half j - z 1 = z 1 :=
    congrFun ((h.back_eq (d'.high hr) e').symm.trans (h.back_eq m e)) 1
  have eq : cross j (z 0) = z :=
    ext2 rfl (by change half j = z 1; linear_combination eq / 2)
  exact ⟨z 0, pr 0, by rw [eq,e]⟩

end

end

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance]
  SmoothBranching.ADS.Ext.T.Det.provideStock

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.T.Det
