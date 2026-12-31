module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.T.Glide.Wing.Toolbox
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.T.Glide.RateTools

/-!
# Pose chart and gliders

* Setup for the wing construction: limited low jets, rate tools.
  Fix the data (`Station`). Domain dictionary including margins used in
  differentiating rate estimates. Physical, belt-unit and PP bases
  and metrics. Ordinary and Gaussian meridian blocks.
* The pose chart; glider equations there.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.T.Glide.Wing

set_option autoImplicit false

@[expose] public section
noncomputable section
open scoped KSolve

section

open ZoomCalc Filter Set
open scoped Topology

open ZoomCalc.Cart ZoomCalc.BigZ Jacobian
open scoped Matrix Matrix.Norms.Elementwise FastInstances FastInstances.Elementwise Swift

open Front

variable [Zoom] {n m : ℕ}

section

variable {B S : Type} [AddCommGroup B] [Module K B] [Prices B] [Arcs B] [Cart B]
    [Reps B S] [TopologicalSpace S]

/-- Low positive orders are mild. The distinction allows composition
in unbounded angles. -/
structure Airy (f : KV n → B) (x : KV n) : Prop where
  hol : HolAt f x
  first {v} : Limited v → Limited (difZ f x v)
  second {u v} : Limited u → Limited v → Limited (difZ (fun y => difZ f y v) x u)

structure Soft (f : KV n → B) (x : KV n) : Prop extends Airy f x where
  val : Limited (f x)

variable {g h : KV n → B} {x : KV n}

lemma Soft.congr (s : Soft g x) (e : g =ᶠ[nhdsZ x] h) : Soft h x where
  val := by rw [← centerZ e]; exact s.val
  hol := s.hol.congr e
  first hv := by rw [← difZ_congr e]; exact s.first hv
  second {u v} hu hv := by
    rw [← difZ_congr ((eventually_eventually_nhdsZ e).mono (fun _ e' => difZ_congr e' v))]
    exact s.second hu hv

variable [ShadowReps B S] [AddCommGroup S] [RepsGroup B S]

lemma Airy.const (b : B) : Airy (fun _ => b) x where
  hol := .const _
  first _ := by rw [(HasDifZ.const _).difZ]; exact .zero
  second _ _ := by simp only [difZ_const]; exact .zero

lemma Soft.const {b : B} (hb : Limited b) : Soft (fun _ => b) x :=
  ⟨.const _, hb⟩

variable [ArcTheory] [IsTopologicalAddGroup S]

lemma Soft.comp {f : KV m → KV n} {y}
    (s : Soft g (f y)) (t : Airy f y) : Soft (fun x => g (f x)) y where
  val := s.val
  hol := s.hol.comp t.hol
  first hv := by rw [s.hol.difZ_comp t.hol]; exact s.first (t.first hv)
  second {u v} hu hv := by
    have e : (fun y => difZ (fun x => g (f x)) y v) =ᶠ[nhdsZ y]
        fun y => difZ g (f y) (difZ f y v) :=
      ((t.hol.contAtZ.tendsto.eventually s.hol.eventually).and t.hol.eventually).mono fun _ ⟨h,k⟩ =>
        h.difZ_comp k v
    rw [difZ_congr e,
      (chain_two (t.hol.hasDifZ _) ((t.hol.holAt_difZ_const _).hasDifZ _) s.hol).difZ]
    exact (s.second (t.first hu) (t.first hv)).add (s.first (t.second hu hv))

lemma Soft.add (s : Soft g x) (t : Soft h x) : Soft (fun x => g x + h x) x where
  val := s.val.add t.val
  hol := s.hol.add t.hol
  first hv := by rw [s.hol.difZ_add t.hol]; exact (s.first hv).add (t.first hv)
  second {u v} hu hv := by
    have e : (fun y => difZ (fun x => g x + h x) y v) =ᶠ[nhdsZ x]
        fun y => difZ g y v + difZ h y v :=
      (s.hol.eventually.and t.hol.eventually).mono fun _ ⟨h,k⟩ => h.difZ_add k v
    rw [difZ_congr e, (s.hol.holAt_difZ_const _).difZ_add (t.hol.holAt_difZ_const _)]
    exact (s.second hu hv).add (t.second hu hv)

end

section

variable [ArcTheory] {B S : Type} [AddCommGroup B] [Module K B] [Prices B] [Arcs B] [Cart B]
    {x : KV n} {f : KV n → Fin m → B}

lemma slice_two (h : HolAt f x) (i u v) :
    difZ (fun y => difZ (fun z => f z i) y v) x u = difZ (fun y => difZ f y v) x u i := by
  rw [difZ_congr (h.eventually.mono fun _ h => h.difZ_apply i v),
    (h.holAt_difZ_const _).difZ_apply]

variable [Reps B S] [TopologicalSpace S] [ShadowReps B S]

lemma Airy.apply (h : Airy f x) (i) : Airy (fun x => f x i) x where
  hol := h.hol.apply i
  first hv := by rw [h.hol.difZ_apply]; exact limited_pi_iff.mp (h.first hv) i
  second hu hv := by rw [slice_two h.hol]; exact limited_pi_iff.mp (h.second hu hv) i

lemma Soft.apply (h : Soft f x) (i) : Soft (fun x => f x i) x :=
  ⟨h.toAiry.apply i, limited_pi_iff.mp h.val i⟩

lemma Airy.pi (h : ∀ i, Airy (fun x => f x i) x) : Airy f x := by
  have hf : HolAt f x := holAt_pi_iff.mpr fun i => (h i).hol
  refine ⟨hf, fun hv => limited_pi_iff.mpr fun i => ?_,
    fun hu hv => limited_pi_iff.mpr fun i => ?_⟩
  · rw [← hf.difZ_apply]
    exact (h _).first hv
  · rw [← slice_two hf]
    exact (h _).second hu hv

lemma Soft.pi (h : ∀ i, Soft (fun x => f x i) x) : Soft f x :=
  ⟨.pi fun i => (h i).toAiry, limited_pi_iff.mpr fun i => (h i).val⟩

end

lemma Airy.id (x : KV n) : Airy (fun y => y) x where
  hol := .id
  first hv := by rw [HasDifZ.id.difZ]; exact hv
  second _ _ := by simp only [HasDifZ.id.difZ, difZ_const]; exact .zero

namespace Soft

variable [ArcTheory] {x : KV n}

section

variable {f g : KV n → K}

lemma times (s : Soft f x) (t : Soft g x) : Soft (fun x => f x * g x) x where
  val := s.val.mul t.val
  hol := s.hol.mul t.hol
  first hv := by
    rw [s.hol.difZ_mul t.hol]
    exact ((s.first hv).mul t.val).add (s.val.mul (t.first hv))
  second {u v} hu hv := by
    rw [difZ_congr ((s.hol.eventually.and t.hol.eventually).mono fun _ ⟨h,k⟩ => h.difZ_mul k v)]
    have h := s.hol.holAt_difZ_const v
    have k := t.hol.holAt_difZ_const v
    rw [(h.mul t.hol).difZ_add (s.hol.mul k), h.difZ_mul t.hol, s.hol.difZ_mul k]
    exact (((s.second hu hv).mul t.val).add ((s.first hv).mul (t.first hu))).add
      (((s.first hu).mul (t.first hv)).add (s.val.mul (t.second hu hv)))

lemma sum {ι : Type} {f : KV n → ι → K} (w : Finset ι)
    (h : ∀ i, Soft (fun x => f x i) x) : Soft (fun x => ∑ i ∈ w, f x i) x := by
  classical
  induction w using Finset.induction_on with
  | empty => simpa only [Finset.sum_empty] using
      (Soft.const (b := (0:K)) (x := x) .zero)
  | insert i t hi k =>
    simp only [Finset.sum_insert hi]
    exact (h i).add k

end

variable {X Y : KV n → M}

lemma entry (h : Soft X x) (i j) : Soft (fun x => X x i j) x :=
  (apply (f := fun x i j => X x i j) h i).apply j

lemma matrix (h : ∀ i j, Soft (fun x => X x i j) x) : Soft X x :=
  pi (f := fun x i j => X x i j) fun i => .pi (h i)

lemma tr (h : Soft X x) : Soft (fun x => (X x)ᵀ) x :=
  matrix fun i j => h.entry j i

lemma mat_mul (h : Soft X x) (k : Soft Y x) : Soft (fun x => X x * Y x) x :=
  matrix fun i j => sum Finset.univ fun l => (h.entry i l).times (k.entry l j)

omit [ArcTheory] in
lemma mild {f : V → K} {x} (h : Soft f x) : Spine.MildTwo f x :=
  ⟨h.val, fun _ => h.first (lim_ev _), fun _ _ => h.second (lim_ev _) (lim_ev _)⟩

end Soft

/-! Recover from low-three estimates. -/

namespace Front

section

variable [GenericTheory] {B : Type} [AddCommGroup B] [Module K B] [Prices B] [Arcs B] [Cart B]

lemma lim_size_pi {x : Fin n → B} (h : ∀ i, Limited (size (x i))) :
    Limited (size x) := by
  have l : Limited (∑ i, size (x i)) := lim_sum h
  exact l.of_le (size_nonneg _) (size_pi_le (Finset.sum_nonneg fun _ _ => size_nonneg _)
    fun i => Finset.single_le_sum (f := fun i => size (x i))
      (fun _ _ => size_nonneg _) (Finset.mem_univ i))

lemma lim_vector_size {x : KV n} (h : Limited x) : Limited (size x) :=
  lim_size_pi fun i => by rw [size_k]; exact (lim_i h i).abs

lemma elim_size {x : K} (h : Limited (size x)) : Limited x :=
  lim_bd h (size_k _).symm.le

lemma elim_mat {X : M} (h : Limited (size X)) : Limited X :=
  limited_matrix_iff.mpr fun _ _ => lim_bd h (abs_entry_le_size ..)

variable {S : Type} [Reps B S] [TopologicalSpace S]
    {f : KV n → B} {x : KV n} {T : Set (KV n)}

lemma from_low (h : LowThree T f) (hx : x ∈ T) (a : HolAt f x)
    (e : ∀ {b : B}, Limited (size b) → Limited b) : Soft f x where
  hol := a
  val := e (by
    simpa only [iterZ_zero] using h x hx 0 (by decide) 0 (lim_size_pi fun i => i.elim0))
  first {v} hv := e (by
    simpa only [iterZ_succ, iterZ_zero] using
      h x hx 1 (by decide) (fun _ => v) (lim_size_pi fun _ => lim_vector_size hv))
  second {u v} hu hv := e (by
    have l : Limited (size (vec2 u v)) := lim_size_pi (by
      intro i
      fin_cases i
      · exact lim_vector_size hu
      · exact lim_vector_size hv)
    have g := h x hx 2 (by decide) (vec2 u v) l
    simp only [iterZ_succ, iterZ_zero] at g
    exact g)

lemma derivative_low [ArcTheory] (h : LowThree T f) (hx : x ∈ T) (a : HolAt f x)
    (e : ∀ {b : B}, Limited (size b) → Limited b)
    {w} (hw : Limited w) : Soft (fun x => difZ f x w) x where
  hol := a.holAt_difZ_const _
  val := (from_low h hx a e).first hw
  first hv := (from_low h hx a e).second hv hw
  second {u v} hu hv := e (by
    have l : Limited (size (vec3 u v w)) := lim_size_pi (by
      intro i
      fin_cases i
      · exact lim_vector_size hu
      · exact lim_vector_size hv
      · exact lim_vector_size hw)
    have g := h x hx 3 (by decide) (vec3 u v w) l
    simp only [iterZ_succ, iterZ_zero] at g
    exact g)

end

end Front

namespace Front

section
omit [Zoom]

lemma v2 {P : Fin 2 → Prop} (a : P 0) (b : P 1) : ∀ i, P i := by
  intro i; fin_cases i <;> assumption

lemma v3 {P : Fin 3 → Prop} (a : P 0) (b : P 1) (c : P 2) : ∀ i, P i := by
  intro i; fin_cases i <;> assumption

lemma v4 {P : Fin 4 → Prop} (a : P 0) (b : P 1) (c : P 2) (d : P 3) : ∀ i, P i := by
  intro i; fin_cases i <;> assumption

end

lemma lim2 {x : W} (h : Limited (x 0)) (k : Limited (x 1)) :
    Limited x := limited_pi_iff.mpr (v2 h k)

lemma lim4 {x : V} (h : Limited (x 0)) (k : Limited (x 1))
    (l : Limited (x 2)) (m : Limited (x 3)) : Limited x :=
  limited_pi_iff.mpr (v4 h k l m)

lemma lim_top {x : V} (h : Limited x) : Limited (top2 x) := lim2 (lim_i h 0) (lim_i h 1)
lemma lim_bot {x : V} (h : Limited x) : Limited (bot2 x) := lim2 (lim_i h 2) (lim_i h 3)
lemma lim_stack {x y : W} (h : Limited x) (k : Limited y) : Limited (stack2 x y) :=
  lim4 (lim_i h 0) (lim_i h 1) (lim_i k 0) (lim_i k 1)

section

variable {A : Type} [Add A] [SMul K A] {x e : A} {v : A → V} {w}

lemma diff_top (h : HasDifZ v x e w) : HasDifZ (fun y => top2 (v y)) x e (top2 w) := h.linear tops
lemma diff_bot (h : HasDifZ v x e w) : HasDifZ (fun y => bot2 (v y)) x e (bot2 w) := h.linear bots

lemma diff_stack {f g : A → W} {u v} (h : HasDifZ f x e u) (k : HasDifZ g x e v) :
    HasDifZ (fun y => stack2 (f y) (g y)) x e (stack2 u v) :=
  (h.pair k).linear stackMap

lemma diff_vec3 {p n s : A → K} {a b c}
    (h : HasDifZ p x e a) (k : HasDifZ n x e b) (l : HasDifZ s x e c) :
    HasDifZ (fun y => vec3 (p y) (n y) (s y)) x e (vec3 a b c) :=
  hasDifZ_pi_iff.mpr (v3 h k l)

lemma diff_matrix {f : A → KV n} {v} (h : HasDifZ f x e v) (D : KMat m n) :
    HasDifZ (fun y => D *ᵥ f y) x e (D *ᵥ v) :=
  h.linear (Matrix.toLin' D)

end

section

variable {A : Type} [Arcs A] [Prices A] [Sub A] {x : A} {v : A → V}

lemma hol_t (h : HolAt v x) : HolAt (fun y => top2 (v y)) x := h.linear tops
lemma hol_b (h : HolAt v x) : HolAt (fun y => bot2 (v y)) x := h.linear bots

lemma hol_stack {f g : A → W} (h : HolAt f x) (k : HolAt g x) :
    HolAt (fun y => stack2 (f y) (g y)) x :=
  (h.pair k).linear stackMap

lemma hol_vec3 {p n s : A → K}
    (h : HolAt p x) (k : HolAt n x) (l : HolAt s x) :
    HolAt (fun y => vec3 (p y) (n y) (s y)) x :=
  holAt_pi_iff.mpr (v3 h k l)

lemma hol_matrix {f : A → KV n} (h : HolAt f x) (D : KMat m n) :
    HolAt (fun y => D *ᵥ f y) x :=
  h.linear (Matrix.toLin' D)

variable {S : Type} [Reps A S] {T : Set A} {p : ℝ}

lemma rate_stack {f g : A → W} (h : Rate p T f) (k : Rate p T g) :
    Rate p T (fun x => stack2 (f x) (g x)) :=
  .pi (v4 (h.apply 0) (h.apply 1) (k.apply 0) (k.apply 1))

lemma rate_top (h : Rate p T v) : Rate p T (fun x => top2 (v x)) :=
  .pi (v2 (h.apply 0) (h.apply 1))

lemma rate_bot (h : Rate p T v) : Rate p T (fun x => bot2 (v x)) :=
  .pi (v2 (h.apply 2) (h.apply 3))

lemma rate_cols {x y : A → W} (h : Rate p T x) (k : Rate p T y) :
    Rate p T (fun t => cols (x t) (y t)) :=
  .matrix fun i => v2 (h.apply i) (k.apply i)

lemma rate_columns {x y z t : A → V} (h : Rate p T x) (k : Rate p T y)
    (l : Rate p T z) (m : Rate p T t) :
    Rate p T (fun a => columns (x a) (y a) (z a) (t a)) :=
  .matrix fun i => v4 (h.apply i) (k.apply i) (l.apply i) (m.apply i)

lemma shift_vec3 {x y z : A → K} (h : ShiftRate p T x) (k : ShiftRate p T y)
    (l : ShiftRate p T z) : ShiftRate p T (fun a => vec3 (x a) (y a) (z a)) :=
  .pi (v3 h k l)

omit [Arcs A] [Prices A] [Sub A] [Reps A S] in
lemma rows_diag {x y : A → N} {P : (A → K) → Prop}
    (h : ∀ i j, P (fun a => x a i j))
    (k : ∀ i j, P (fun a => y a i j)) (z : P (fun _ => 0)) :
    ∀ i j, P (fun a => diag2 (x a) (y a) i j) :=
  v4 (v4 (h 0 0) (h 0 1) z z) (v4 (h 1 0) (h 1 1) z z)
    (v4 z z (k 0 0) (k 0 1)) (v4 z z (k 1 0) (k 1 1))

lemma rate_diag {x y : A → N} (h : Rate p T x) (k : Rate p T y) :
    Rate p T (fun a => diag2 (x a) (y a)) :=
  .matrix (rows_diag h.entry k.entry (.const .zero))

end

lemma price_diag {p} {x y : N} (h : Price p x) (k : Price p y) :
    Price p (diag2 x y) :=
  rows_diag (x := fun _ => x) (y := fun _ => y) (P := fun f => Price p (f ())) h k .zero

lemma price_one {p : ℝ} (hp : 0 ≤ p) : Price (-p) (1 : N) :=
  Price.one.mono (neg_nonpos.mpr hp)

lemma price_ex {p} {A} (h : Price (-p) A) (hp : 0 ≤ p) : Price (-p) (ex A) :=
  price_diag h (price_one hp)

lemma price_adj2 {p} {A : N} (h : Price p A) : Price p A.adjugate := by
  rw [Matrix.adjugate_fin_two]
  exact v2 (v2 (h 1 1) (h 0 1).neg) (v2 (h 1 0).neg (h 0 0))

lemma price_inv2 {p q} {A : N} (h : Price (-p) A) (lo : Low q A.det) :
    Price (-(p+q)) A⁻¹ := by
  rw [Matrix.inv_def, Ring.inverse_eq_inv, neg_add_rev]
  exact lo.inv.smul (price_adj2 h)

omit [Zoom] in
lemma price_const {p : ℝ} (hp : 0 ≤ p) {B : Type} [Prices B] {b : B} (h : Price 0 b) :
    Price (-p) b := h.mono (neg_nonpos.mpr hp)

lemma low_pos {p} {x} (h : Pos p x) : Low p x := by
  simpa only [neg_neg, inv_inv] using h.inv.inv (inv_ne_zero h.pos.ne')

end Front

/-! ## Station

Fix an invocation of the wing construction and a belt dictionary.
The latter will hold for the small scales in `Theory`. -/

open Quay

variable [Request] [Design] [Block] [Ridge] [Loop]

set_option genSizeOf false in
set_option genInjectivity false in
structure Station where
  u : Pin
  a : Belt
  b : Spine K
  r : Roll K
  U : Set W
  w : ℝ
  w₀ : ℝ
  ok : Ready u a b r U w
  belt : a.Regular w₀

namespace Station

variable (d : Station)

lemma back : Retreat d.a d.b d.U d.w := d.ok.retreat
lemma rig : Rig d.u d.a d.b d.w := d.ok.rig
lemma size_b : d.b.Sizes d.w := d.rig.sizes
lemma follow : Follows d.u d.a d.b d.r d.w := d.ok.follows
lemma couple : Couple d.u d.b d.r := d.ok.couple
lemma steady : Steady d.u d.b d.r := d.ok.steady
lemma house : Housing d.u d.a d.b d.r d.w := d.ok.housing
lemma card : d.b.Charted d.w := d.house.charted
lemma runway : NormalMap d.b d.w := d.house.normal
lemma hw : 0 ≤ d.w := d.size_b.width
lemma tend : d.w ≤ cost d.w := by unfold cost; linarith only [d.hw]

/-! ### Domain margins -/

variable {p n' : K} {q : V}

lemma wide : 0 < d.u.wide := d.rig.wide ▸ d.size_b.wide.pos

lemma near_by_quiet (h : d.b.Quiet p) : d.b.Near p :=
  lt_trans h (by linarith only [d.size_b.quiet_small, d.size_b.quiet.pos])

lemma wide_by_near (h : d.b.Near p) : d.b.Wide p :=
  lt_trans h (by linarith only [d.size_b.near_small, d.size_b.near.pos])

private lemma err {x} (h : High 0 x) : |x| < d.u.wide / 100 := by
  have g : d.u.W / 100 ≠ 0 := div_ne_zero d.rig.tiny.1.ne' (by norm_num)
  have v := h.abs_lt (ExactPrice.real g).low
  rw [map_div₀, map_ofNat, ← Pin.wide, abs_of_pos (div_pos d.wide (by norm_num))] at v
  exact v

lemma range_disc (h : d.b.Wide p) {p'} (hp' : High 0 (p'-p)) : d.u.Range p' := by
  have v : |p - d.b.p₀| < d.u.wide := d.rig.wide ▸ h
  unfold Pin.Range
  ksolve [d.rig.center, d.err hp', v]

lemma range (h : d.b.Wide p) : d.u.Range p := d.range_disc h mem_disc_self

lemma range_small (h : d.u.Small p n') : d.u.Range p :=
  lt_trans h.1 (by linarith only [d.wide])

lemma room (h : d.u.Range p) : d.u.Room p 0 :=
  ⟨lt_trans h (by linarith only [d.wide]), by rw [abs_zero]; linarith only [d.wide]⟩

lemma room_small (h : d.u.Small p n') : d.u.Room p n' :=
  ⟨(d.room (d.range_small h)).1, lt_trans h.2 (by linarith only [d.wide])⟩

lemma limited (h : d.u.Range p) : Limited p := by
  have g : Limited (1.2 * d.u.wide) := by
    have t := Limited.real 1.2
    rw [show K.real 1.2 = 1.2 by norm_num [map_ofNat]] at t
    exact t.mul (.real _)
  rw [← sub_add_cancel p d.u.ref]
  exact (lim_bd g (show |p - d.u.ref| < _ from h).le).add (.real _)

lemma band (h : q ∈ d.b.band) : q ∈ d.u.band := d.range h

lemma band_disc (h : q ∈ d.b.band) {q'} (k : q' ∈ disc 0 q) : q' ∈ d.u.band :=
  d.range_disc h (High.apply k 2)

lemma cabin_disc {x} (h : x ∈ d.b.gdom) {y} (k : y ∈ disc 0 x) : y ∈ d.u.cabin := by
  have v : 10 * d.b.near < d.u.wide := d.rig.wide ▸ d.size_b.near_small
  constructor
  · have p : |x.1 - d.b.p₀| < d.b.near := h.1
    have e : High 0 (y.1 - x.1) := High.fst k
    ksolve [d.rig.center, p, d.err e, v]
  · have e : High 0 (y.2 2 - x.2 2) := (High.snd k).apply 2
    ksolve [h.2, d.err e, v]

lemma cabin {x} (h : x ∈ d.b.gdom) : x ∈ d.u.cabin := d.cabin_disc h mem_disc_self

/-- Wide core for taking derivatives in the strip. -/
def core : Set (KV 3) := {x | disc 0 x ⊆ d.u.strip}

lemma core_wide : WideZ d.core :=
  ⟨0, fun _ hx y hy => by show disc 0 y ⊆ _; rw [disc_eq hy]; exact hx⟩

lemma core_sub : d.core ⊆ d.u.strip := fun _ h => h mem_disc_self

private lemma in_core (h : d.u.Range p) (k : |n'| < d.u.wide) (s) :
    vec3 p n' s ∈ d.core := by
  intro y hy
  have a : High 0 (y 0 - p) := High.apply hy 0
  have b : High 0 (y 1 - n') := High.apply hy 1
  unfold Pin.Range at h
  constructor
  · ksolve [d.err a, h]
  · ksolve [d.err b, k]

lemma core_pose (h : d.u.Range p) (s) : vec3 p 0 s ∈ d.core :=
  d.in_core h ((abs_zero).trans_lt d.wide) s

lemma core_cabin (h : d.u.Small p n') (s) : vec3 p n' s ∈ d.core :=
  d.in_core (d.range_small h) (lt_trans h.2 (by linarith only [d.wide])) s

section

variable [ArcTheory]

lemma ev_range (h : d.u.Range p) : ∀ᶠ p' in nhdsZ p, d.u.Range p' :=
  (HolAt.id.sub (.const d.u.ref)).contAtZ.tendsto.eventually (persist_abs h)

lemma ev_band (h : q ∈ d.u.band) : ∀ᶠ y in nhdsZ q, y ∈ d.u.band :=
  ((HolAt.id (x := q)).apply 2).contAtZ.tendsto.eventually (d.ev_range h)

lemma ev_b (h : q ∈ d.b.band) : ∀ᶠ y in nhdsZ q, y ∈ d.b.band :=
  (((HolAt.id (x := q)).apply 2).sub (.const d.b.p₀)).contAtZ.tendsto.eventually (persist_abs h)

lemma ev_cabin (h : (p,q) ∈ d.u.cabin) : ∀ᶠ y in nhdsZ q, (p,y) ∈ d.u.cabin :=
  (((HolAt.id (x := q)).apply 2).contAtZ.tendsto.eventually (persist_abs h.2)).mono fun _ hk =>
    ⟨h.1,hk⟩

lemma ev_gdom (h : (p,q) ∈ d.b.gdom) : ∀ᶠ y in nhdsZ q, (p,y) ∈ d.b.gdom :=
  (((HolAt.id (x := q)).apply 2).contAtZ.tendsto.eventually (persist_abs h.2)).mono fun _ hk =>
    ⟨h.1,hk⟩

end

/-! ### Fiber scales

`A` is the boosted basis and `L` the belt unit basis, both in physical
fiber coordinates. Thus `B = L⁻¹ A` is the boosted basis in belt units.
-/

def L : N :=
  Matrix.diagonal (vec2 (d.b.len * d.b.red) (d.b.len / 3))

def A : N := d.b.boost.axes

def B : N := d.b.boost.fiber d.a

lemma len_ne : d.b.len ≠ 0 := d.size_b.len.pos.ne'

lemma red : d.b.red = K.real (√3) := by rw [d.size_b.red, ← K.sqrt_real, map_ofNat]

lemma red_price : ExactPrice 0 d.b.red := by rw [d.red]; exact .real (by positivity)

lemma red_ne : d.b.red ≠ 0 := d.size_b.red_pos.ne'

lemma feed : d.L * d.B = d.A := by
  unfold L B A Boost.fiber Boost.axes
  rw [← d.rig.len, ← d.red]
  ext i j
  rw [Matrix.diagonal_mul]
  fin_cases i <;> fin_cases j <;> simp <;> field_simp [d.len_ne, d.red_ne]

lemma det_A : d.A.det = d.b.ut * d.b.vz := by simp [A, Boost.axes, Spine.boost, Matrix.det_fin_two]

lemma low_A : Low (d.w + d.w) d.A.det := by
  rw [d.det_A]
  exact (low_pos d.size_b.ut).mul (low_pos d.size_b.vz)

lemma A_ne : d.A.det ≠ 0 := d.low_A.ne_zero

lemma L_ne : d.L.det ≠ 0 :=
  left_ne_zero_of_mul (by rw [← Matrix.det_mul _ d.B, d.feed]; exact d.A_ne)

lemma B_ne : d.B.det ≠ 0 :=
  right_ne_zero_of_mul (by rw [← Matrix.det_mul d.L, d.feed]; exact d.A_ne)

lemma price_A : Price (-d.w) d.A :=
  v2 (v2 d.size_b.ut.val .zero) (v2 d.size_b.uz.val d.size_b.vz.val)

lemma price_A_inv : Price (-(3*d.w)) d.A⁻¹ :=
  (price_inv2 d.price_A d.low_A).mono (le_of_eq (by ring))

lemma low_A_inv : Low (2*d.w) d.A⁻¹.det :=
  loss_iv d.A_ne (by
    rw [d.det_A, two_mul, neg_add]
    exact d.size_b.ut.val.mul d.size_b.vz.val)

lemma price_L : Price (-d.w) d.L := by
  have lo : Low 0 (3:K) := by simpa only [map_ofNat] using (ExactPrice.real (show (3:ℝ) ≠ 0 by norm_num)).low
  exact v2 (v2 (d.size_b.len.val.mul d.red_price.price |>.mono (add_zero _).ge) .zero)
    (v2 .zero (d.size_b.len.val.div lo |>.mono (sub_zero _).ge))

lemma frame_L (t y z) :
    d.a.jac t y z * ex d.L = d.b.len • d.a.frame t y z := by
  have e : ex d.L = Matrix.diagonal (vec4 (d.b.len * d.b.red) (d.b.len / 3) 1 1) := by
    ext i j; fin_cases i <;> fin_cases j <;> rfl
  ext i j
  rw [e, Matrix.mul_diagonal, Matrix.smul_apply, smul_eq_mul]
  apply v4 _ _ _ _ j
  · rw [d.belt.jac_zero, d.belt.frame_zero, vec4_0, d.red]; ring
  · rw [d.belt.jac_one, d.belt.frame_one, vec4_1]; ring
  · rw [vec4_2, mul_one, d.belt.jac_mer, d.rig.len]; decide
  · rw [vec4_3, mul_one, d.belt.jac_mer, d.rig.len]; decide

lemma frame_A (t y z) :
    d.a.jac t y z * ex d.A = d.b.len • (d.a.frame t y z * ex d.B) := by
  rw [← d.feed, ← ex_mul, ← mul_assoc, d.frame_L, smul_mul_assoc]

/-! ### Cartesian patch, PP and belt metrics -/

/-- Ambient belt metric (unit fiber). -/
def e : Sheet K := d.a.met d.b.gCart

/-- Ambient PP metric. -/
def μ : Sheet K := d.b.boost.pp d.a d.b.gCart

def canvas (q : V) : M := d.e (bot2 q)

def pp (q : V) : M := d.μ (bot2 q)

lemma μ_eq (z) : d.μ z = (ex d.B)ᵀ * d.e z * ex d.B := rfl
lemma B4_ne : (ex d.B).det ≠ 0 := by rw [det_ex]; exact d.B_ne

def patchC := patch d.a d.U

variable {z : W} {x : V}

lemma send (hz : z ∈ d.U) (t y) : d.a.send t y z ∈ d.patchC := ⟨_,hz,t,y,rfl⟩

lemma roomU (hz : z ∈ d.U) : size z ≤ 20 :=
  (d.belt.box_small (d.back.box hz)).le.trans (by norm_num)

lemma symmetry : Symmetries d.b.gCart d.patchC := d.back.symmetries

lemma evU (hz : z ∈ d.U) : ∀ᶠ z' in nhdsZ z, z' ∈ d.U := ⟨0,d.back.margin hz⟩

lemma evC (hx : x ∈ d.patchC) : ∀ᶠ x' in nhdsZ x, x' ∈ d.patchC := by
  obtain ⟨z,hz,t,y,rfl⟩ := hx
  let q := stack2 (vec2 t y) z
  have qz : bot2 q = z := bot2_stack2 ..
  have e : d.a.send4 q = d.a.send t y z := by rw [Belt.send4,qz]; rfl
  rw [← e]
  refine ⟨d.w₀, fun x hx => ?_⟩
  have hq : q ∈ Belt.patch := show size (bot2 q) ≤ 20 by rw [qz]; exact d.roomU hz
  obtain ⟨v,hv,rfl⟩ := d.belt.send_disc hq hx
  exact d.send (z := bot2 v) (d.back.margin hz (by
    rw [← qz]
    exact high_pi_iff.mpr (v2 (High.apply hv 2) (High.apply hv 3)))) _ _

open AxK in
lemma from_cart (hz : z ∈ d.U) (t y) :
    (d.a.frame t y z)ᵀ * d.b.gCart (d.a.send t y z) * d.a.frame t y z = d.e z := by
  have sh := d.belt.send_shift t 0 0 0 z
  have rz (q) : rot 0 q = q := by apply ext4 <;> simp [rot]
  simp only [zero_add, rz] at sh
  have m := d.belt.send_shift t y 0 0 z
  have f := d.belt.frame_shift t y 0 0 z
  simp only [zero_add] at m f
  rw [m,f,(d.symmetry.toric (sh ▸ d.send hz t 0)).axial, (d.symmetry.toric (d.send hz 0 0)).time]
  have orth : (rotM y)ᵀ * rotM y = 1 := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [rotM, rows4, Matrix.mul_apply, Fin.sum_univ_four] <;>
      linarith only [K.sin_sq_add_cos_sq y]
  exact (twice _ (rotM y)ᵀ _).trans (by rw [← mul_assoc (rotM y)ᵀ, orth, one_mul]; rfl)

lemma μ_cart (hz : z ∈ d.U) (t y) :
    d.μ z = (d.a.frame t y z * ex d.B)ᵀ * d.b.gCart (d.a.send t y z) *
      (d.a.frame t y z * ex d.B) := by
  rw [d.μ_eq, ← twice, d.from_cart hz]

lemma μ_rate : Rate d.w d.U d.μ := d.back.pp
lemma μ_hol (hz : z ∈ d.U) : HolAt d.μ z := d.μ_rate.atZ hz

lemma e_eq (z) : d.e z = (ex d.B)⁻¹ᵀ * d.μ z * (ex d.B)⁻¹ :=
  (twice_iv _ d.B4_ne).symm

lemma e_symm (hz : z ∈ d.U) : (d.e z).IsSymm :=
  symm_conj (d.symmetry.symm (d.send hz 0 0)) _

lemma μ_symm (hz : z ∈ d.U) : (d.μ z).IsSymm := symm_conj (d.e_symm hz) _

lemma μ_neg (hz : z ∈ d.U) : (d.μ z).det < 0 := (d.back.det hz).trans (by norm_num)

lemma e_neg (hz : z ∈ d.U) : (d.e z).det < 0 := by
  rw [d.e_eq]
  exact neg_conj (d.μ_neg hz) (iv d.B4_ne)

lemma e_close (hz : z ∈ d.U) : size (d.e z - keta 4) ≤ 1 / 10^8 := d.back.gentle.close hz

lemma e_almost (hz : z ∈ d.U) : Almost (d.e z) := (d.e_close hz).trans (by norm_num)

lemma frame_exact (hz : z ∈ d.U) (t y) :
    ExactPrice 0 (d.a.frame t y z).det := d.belt.frame_det t y (d.roomU hz)

lemma cart_eq (hz : z ∈ d.U) (t y) :
    d.b.gCart (d.a.send t y z) =
      (d.a.frame t y z)⁻¹ᵀ * d.e z * (d.a.frame t y z)⁻¹ := by
  rw [← d.from_cart hz t y, twice_iv _ (d.frame_exact hz t y).low.ne_zero]

lemma cart_neg (hx : x ∈ d.patchC) : (d.b.gCart x).det < 0 := by
  obtain ⟨z,hz,t,y,rfl⟩ := hx
  rw [d.cart_eq hz]
  exact neg_conj (d.e_neg hz) (iv (d.frame_exact hz t y).low.ne_zero)

lemma cart_mesh (hx : x ∈ d.patchC) : Mesh d.b.gCart x where
  hol := d.back.rate.atZ hx
  symmetric := (d.evC hx).mono fun _ hy => d.symmetry.symm hy
  det := (d.cart_neg hx).ne

lemma chart_C (hq : q ∈ d.u.band) : d.b.chart q ∈ d.patchC := by
  rw [d.house.chart hq]
  exact d.send (d.ok.path _ (d.room hq)) _ _

lemma tubeC : d.b.tube ⊆ d.patchC := by
  intro x hx
  obtain ⟨q,hq,rfl⟩ := d.card.onto hx
  exact d.chart_C (d.band hq)

lemma chart_tube (hq : q ∈ d.b.band) : d.b.chart q ∈ d.b.tube := by
  show d.b.Wide _
  rw [d.card.pitch_chart hq]
  exact hq

lemma e_hol (hz : z ∈ d.U) : HolAt d.e z := by
  rw [funext d.e_eq]
  exact ((HolAt.const _).mul (d.μ_hol hz)).mul (.const _)

section

variable [GenericTheory]

lemma μ_soft (hz : z ∈ d.U) : Soft d.μ z :=
  from_low d.back.pp_low hz (d.μ_hol hz) elim_mat

lemma μ_solid (hz : z ∈ d.U) : Solid (d.μ z) :=
  .ample (d.μ_soft hz).val (le_trans (le_neg.mpr (d.back.det hz).le) (neg_le_abs _))

lemma cart_low (hx : x ∈ d.patchC) : Low 0 (d.b.gCart x).det := by
  obtain ⟨z,hz,t,y,rfl⟩ := hx
  rw [d.cart_eq hz]
  have h := d.frame_exact hz t y
  have i : Low 0 (d.a.frame t y z)⁻¹.det :=
    loss_iv h.low.ne_zero (by rw [neg_zero]; exact h.price)
  simpa using low_conj (d.e_almost hz).solid.low i

lemma cart_inv [ArcTheory] :
    Rate (cost d.w) d.b.tube (fun x => (d.b.gCart x)⁻¹) :=
  ((d.back.rate.matrix_inv (fun _ h => d.cart_low h) d.hw le_rfl).restrict d.tubeC).mono
    (by rw [Fintype.card_fin, Nat.cast_ofNat, cost]; linarith only [d.hw])

end

variable [ArcTheory]

lemma pp_mesh (h : bot2 q ∈ d.U) : Mesh d.pp q where
  hol := (d.μ_hol h).comp (hol_b .id)
  symmetric := ((hol_b (HolAt.id (x := q))).contAtZ.tendsto.eventually (d.evU h)).mono
    fun _ hy => d.μ_symm hy
  det := (d.μ_neg h).ne

lemma canvas_mesh (h : bot2 q ∈ d.U) : Mesh d.canvas q where
  hol := (d.e_hol h).comp (hol_b .id)
  symmetric := ((hol_b (HolAt.id (x := q))).contAtZ.tendsto.eventually (d.evU h)).mono
    fun _ hy => d.e_symm hy
  det := (d.e_neg h).ne

lemma pp_diff (h : bot2 q ∈ d.U) (v) :
    difZ d.pp q v = difZ d.μ (bot2 q) (bot2 v) :=
  ((d.μ_hol h).hasDifZ_comp (diff_bot .id)).difZ

lemma canvas_diff (h : bot2 q ∈ d.U) (v) :
    difZ d.canvas q v = difZ d.e (bot2 q) (bot2 v) :=
  ((d.e_hol h).hasDifZ_comp (diff_bot .id)).difZ

lemma pp_soft [GenericTheory] (h : bot2 q ∈ d.U) : Soft d.pp q :=
  (d.μ_soft h).comp (.pi (v2 ((Airy.id _).apply 2) ((Airy.id _).apply 3)))

end Station

/-! ## Strip and meridian blocks -/

namespace Station

variable (d : Station) {p t : K}

def position (x : KV 3) : V := fun i => d.r.val (.pos i) x

def column (j : Fin 3) (x : KV 3) : V := difZ d.position x (Pi.single j 1)

/-- Pose meridian block (pitch, angle). -/
def D (p s : K) : N :=
  cols (bot2 (d.column 0 (vec3 p 0 s))) (bot2 (d.column 2 (vec3 p 0 s)))

/-- Normal meridian block. -/
def H (p t s : K) : N :=
  cols (bot2 (d.column 1 (vec3 p t s))) (bot2 (d.column 2 (vec3 p t s)))

lemma pos_rate : Rate d.w d.u.strip d.position := .pi fun _ => d.follow.reg _

variable {x : KV 3}

lemma val_soft [GenericTheory] (f) (h : x ∈ d.u.strip) : Soft (d.r.val f) x :=
  from_low (d.steady.low f) h ((d.follow.reg f).atZ h) elim_size

lemma val_hol (f) (h : d.u.Room p t) (s) : HolAt (d.r.val f) (vec3 p t s) :=
  (d.follow.reg f).atZ h

lemma pos_hol (h : d.u.Room p t) (s) : HolAt d.position (vec3 p t s) :=
  d.pos_rate.atZ h

variable [ArcTheory]

lemma column_rate [TransferTheory] [FilterTheory] (j) :
    Rate (2*d.w) d.core (d.column j) :=
  (d.pos_rate.restrict d.core_sub).difZ_const (lim_basis j).price d.core_wide d.hw

lemma pos_soft [GenericTheory] (h : x ∈ d.u.strip) : Soft d.position x :=
  .pi fun _ => d.val_soft _ h

lemma column_soft [GenericTheory] (h : x ∈ d.u.strip) (j) :
    Soft (d.column j) x := .pi fun i =>
  (derivative_low (d.steady.low (.pos i)) h ((d.follow.reg _).atZ h) elim_size
    (lim_basis j)).congr ((d.pos_rate.atZ h).eventually.mono fun _ h => h.difZ_apply i _)

lemma column_p (h : d.u.Room p t) (s) :
    HasDifZ (d.r.pos · t s) p 1 (d.column 0 (vec3 p t s)) := by
  have u : HasDifZ (fun p => vec3 p t s) p 1 (Pi.single 0 1) :=
    hasDifZ_pi_iff.mpr (v3 .id (.const _) (.const _))
  exact u.comp (d.pos_hol h s)

lemma column_n (h : d.u.Room p t) (s) :
    HasDifZ (d.r.pos p · s) t 1 (d.column 1 (vec3 p t s)) := by
  have u : HasDifZ (fun t => vec3 p t s) t 1 (Pi.single 1 1) :=
    hasDifZ_pi_iff.mpr (v3 (.const _) .id (.const _))
  exact u.comp (d.pos_hol h s)

lemma column_s (h : d.u.Room p t) (s) :
    HasDifZ (d.r.pos p t) s 1 (d.column 2 (vec3 p t s)) := by
  have u : HasDifZ (vec3 p t) s 1 (Pi.single 2 1) :=
    hasDifZ_pi_iff.mpr (v3 (.const _) (.const _) .id)
  exact u.comp (d.pos_hol h s)

lemma zp (h : d.u.Room p 0) (s) :
    d.r.zp p s = bot2 (d.column 0 (vec3 p 0 s)) :=
  (diff_bot (d.column_p h s)).difZ

lemma zs (h : d.u.Room p 0) (s) :
    d.r.zs p s = bot2 (d.column 2 (vec3 p 0 s)) :=
  (diff_bot (d.column_s h s)).difZ

lemma D_eq (h : d.u.Room p 0) (s) :
    d.D p s = cols (d.r.zp p s) (d.r.zs p s) := by rw [d.zp h, d.zs h]; rfl

lemma D_dz (h : d.u.Room p 0) (s) :
    Shell.dz d.r p s = d.D p s := (d.D_eq h s).symm

lemma goodD [GenericTheory] (h : d.u.Room p 0) (s) : Aileron (d.D p s) := by
  rw [d.D_eq h, Roll.zp, Roll.zs]
  have he : -d.b.orient = 1 ∨ -d.b.orient = -1 := by
    rcases d.size_b.orient with e|e <;> simp [e]
  exact aileron (s := s) he (by rw [neg_smul, sub_neg_eq_add]; exact d.follow.posP s h)
    (d.follow.posT s h)

lemma goodH [GenericTheory] (h : d.u.Room p t) (s) : Aileron (d.H p t s) := by
  rw [H, ← (diff_bot (d.column_n h s)).difZ, ← (diff_bot (d.column_s h s)).difZ]
  change Aileron (cols (difZ (d.r.z p · s) t 1) (difZ (d.r.z p t) s 1))
  exact aileron (s := s) d.size_b.orient (d.follow.posN s h) (d.follow.posT s h)

omit [ArcTheory] in
lemma position_loop (h : d.u.Room p t) {α} (ha : Turn α) (s) :
    d.position (vec3 p t (s+α)) = d.position (vec3 p t s) :=
  funext fun _ => d.follow.loops h α ha _ _

omit [ArcTheory] in
lemma z_loop (h : d.u.Room p t) {α} (ha : Turn α) (s) :
    d.r.z p t (s+α) = d.r.z p t s :=
  congrArg bot2 (d.position_loop h ha s)

omit [ArcTheory] in
lemma vel_loop (h : d.u.Room p 0) {α} (ha : Turn α) (s) :
    d.r.vel p (s+α) = d.r.vel p s :=
  funext fun _ => d.follow.loops h α ha _ _

lemma ev_strip (h : x ∈ d.u.strip) : ∀ᶠ y in nhdsZ x, y ∈ d.u.strip :=
  let id := HolAt.id (x := x)
  (((id.apply 0).sub (.const d.u.ref)).contAtZ.tendsto.eventually (persist_abs h.1)).and
    ((id.apply 1).contAtZ.tendsto.eventually (persist_abs h.2))

lemma column_loop (h : d.u.Room p t) {α} (ha : Turn α) (s j) :
    d.column j (vec3 p t (s+α)) = d.column j (vec3 p t s) := by
  let u := vec3 0 0 α
  have add (x : KV 3) : x + u = vec3 (x 0) (x 1) (x 2 + α) :=
    funext (v3 (add_zero _) (add_zero _) rfl)
  let a := vec3 p t s
  have loc : (fun x => d.position (x + u)) =ᶠ[nhdsZ a] d.position :=
    (d.ev_strip (x := a) h).mono fun x hx => by
      dsimp only
      rw [add, d.position_loop (p := x 0) (t := x 1) hx ha]
      exact congrArg d.position (funext (v3 rfl rfl rfl))
  have e : a + u = vec3 p t (s+α) := add a
  rw [← e]
  let v : KV 3 := Pi.single j 1
  have g : HasDifZ (fun x => x + u) a v v := by
    simpa only [add_zero] using (HasDifZ.id (x := a) (v := v)).add (.const u)
  have hol : HolAt d.position (a + u) := by rw [e]; exact d.pos_hol h _
  rw [column, column, ← difZ_congr loc, (g.comp hol).difZ]

lemma D_loop (h : d.u.Room p 0) {α} (ha : Turn α) (s) :
    d.D p (s+α) = d.D p s := by
  rw [D, d.column_loop h ha, d.column_loop h ha]
  rfl

lemma column_action (h : x ∈ d.u.strip) (v) :
    difZ d.position x v =
      v 0 • d.column 0 x + v 1 • d.column 1 x + v 2 • d.column 2 x := by
  have f := d.pos_rate.atZ h
  rw [column, column, column, ← f.difZ_dir_smul, ← f.difZ_dir_smul, ← f.difZ_dir_smul,
    ← f.difZ_dir_add, ← f.difZ_dir_add]
  congr 1
  ext i
  fin_cases i <;> simp

/-- Meridian derivative at zero normal displacement, varying pitch and angle. -/
lemma meridian (h : d.u.Range p) (s a c) :
    bot2 (difZ d.position (vec3 p 0 s) (vec3 a 0 c)) = d.D p s *ᵥ vec2 a c := by
  rw [d.column_action (d.room h : vec3 p 0 s ∈ d.u.strip), D, cols_mul]
  simp

/-- Derivative, varying normal coordinate and angle. -/
lemma transverse (h : d.u.Room p t) (s b c) :
    difZ d.position (vec3 p t s) (vec3 0 b c) =
      b • d.column 1 (vec3 p t s) + c • d.column 2 (vec3 p t s) := by
  rw [d.column_action (h : vec3 p t s ∈ d.u.strip)]
  simp

/-! ### Restrictions to pose band -/

variable {q : V}

def pick (_ : Station) (q : V) := vec3 (q 2) (0:K) (q 3)

def pose (q : V) := d.r.z (q 2) 0 (q 3)

def rudder (q : V) := d.r.vel (q 2) (q 3)

omit [ArcTheory] in
lemma pick_core (h : q ∈ d.u.band) : d.pick q ∈ d.core := d.core_pose h _

omit [ArcTheory] in
lemma pick_strip (h : q ∈ d.u.band) : d.pick q ∈ d.u.strip := d.room h

omit [ArcTheory] in
lemma poseU (h : q ∈ d.u.band) : d.pose q ∈ d.U := d.ok.path _ (d.room h)

omit [ArcTheory] in
lemma pick_shift : ShiftRate 0 d.u.band d.pick :=
  shift_vec3 ((.id le_rfl : ShiftRate 0 d.u.band _).apply 2) (.const _) ((ShiftRate.id le_rfl).apply 3)

lemma pick_airy (q) : Airy d.pick q :=
  .pi (v3 ((Airy.id q).apply 2) (.const _) ((Airy.id q).apply 3))

lemma pose_rate : Rate d.w d.u.band d.pose := rate_bot
  ((d.pos_rate.comp_shift d.pick_shift (fun _ h => d.pick_strip h) le_rfl d.hw).mono (zero_add _).le)

lemma rudder_rate : Rate d.w d.u.band d.rudder :=
  .pi fun i =>
    ((d.follow.reg (.vel i)).comp_shift d.pick_shift (fun _ h => d.pick_strip h)
      le_rfl d.hw).mono (zero_add _).le

lemma D_rate [TransferTheory] [FilterTheory] :
    Rate (2*d.w) d.u.band (fun q => d.D (q 2) (q 3)) := by
  have j (i) := ((d.column_rate i).comp_shift d.pick_shift (fun _ h => d.pick_core h)
    le_rfl (by linarith only [d.hw])).mono (zero_add _).le
  exact rate_cols (rate_bot (j 0)) (rate_bot (j 2))

lemma pose_diff (h : q ∈ d.u.band) (v) :
    HasDifZ d.pose q v (d.D (q 2) (q 3) *ᵥ bot2 v) := by
  have j : HasDifZ d.pick q v (vec3 (v 2) 0 (v 3)) :=
    diff_vec3 (HasDifZ.id.apply 2) (.const _) (HasDifZ.id.apply 3)
  show HasDifZ _ _ _ (_ *ᵥ vec2 _ _)
  rw [← d.meridian h]
  exact diff_bot (j.comp (d.pos_rate.atZ (d.pick_strip h)))

lemma pose_hol (h : q ∈ d.u.band) : HolAt d.pose q := d.pose_rate.atZ h

variable [GenericTheory]

lemma rudder_soft (h : q ∈ d.u.band) : Soft d.rudder q :=
  .pi fun i => (d.val_soft (.vel i) (d.pick_strip h)).comp (d.pick_airy _)

lemma pose_soft (h : q ∈ d.u.band) : Soft d.pose q :=
  let s := (d.pos_soft (d.pick_strip h)).comp (d.pick_airy _)
  .pi (v2 (s.apply 2) (s.apply 3))

lemma D_soft (h : q ∈ d.u.band) :
    Soft (fun q => diag2 1 (d.D (q 2) (q 3))) q := by
  have s (j) := (d.column_soft (d.pick_strip h) j).comp (d.pick_airy _)
  refine .matrix (rows_diag (P := fun f => Soft f q) (fun i j => .const ?_) ?_ (.const .zero))
  · rw [Matrix.one_apply]; split
    · exact .one
    · exact .zero
  · exact v2 (v2 ((s 0).apply 2) ((s 2).apply 2)) (v2 ((s 0).apply 3) ((s 2).apply 3))

end Station
end

/-!
# In the pose chart

The map `F` to PP coordinates has linear fiber part and pose meridian
part. Pull back metric and geodesic data; check momentum identities and
costs. Quantitative connection bounds via a change of frame on source.
-/

open ZoomCalc Filter Set
open scoped Topology

open ZoomCalc.Cart ZoomCalc.BigZ Jacobian
open scoped Matrix Matrix.Norms.Elementwise FastInstances FastInstances.Elementwise Swift

open Front Quay

variable [Zoom]

namespace Station

variable [Request] [Design] [Block] [Ridge] [Loop] (d : Station)

/-! ## Pose chart -/

/-- Change of coordinates from the pose chart. -/
def F (q : V) := stack2 (d.A⁻¹ *ᵥ top2 q) (d.pose q)

/-- Meridian part of the differential. -/
def S (q : V) := diag2 1 (d.D (q 2) (q 3))

lemma botF (q) : bot2 (d.F q) = d.pose q := bot2_stack2 ..

lemma ppF (q) : d.pp (d.F q) = d.μ (d.pose q) := by rw [pp, d.botF]

variable {q : V}

section

variable [ArcTheory]

lemma holF (h : q ∈ d.u.band) : HolAt d.F q :=
  hol_stack (hol_matrix (hol_t .id) _) (d.pose_hol h)

lemma jacF (h : q ∈ d.u.band) :
    jac d.F q = diag2 d.A⁻¹ (d.D (q 2) (q 3)) :=
  jac_eq_of_hasDifZ fun v => by
    rw [diag2_mulVec]
    exact diff_stack (diff_matrix (diff_top .id) _) (d.pose_diff h _)

lemma jacF_boost (h : q ∈ d.u.band) :
    jac d.F q * ex d.A = d.S q := by
  rw [d.jacF h, ex, diag2_mul, iv_mul d.A_ne, mul_one, S]

lemma jacF_unit (h : q ∈ d.u.band) :
    ex d.B * (jac d.F q * ex d.L) = d.S q := by
  have binv : d.A⁻¹ * d.L = d.B⁻¹ := by
    refine (Matrix.inv_eq_left_inv ?_).symm
    rw [mul_assoc, d.feed, iv_mul d.A_ne]
  rw [d.jacF h, ex, ex, diag2_mul, diag2_mul, binv, mul_iv d.B_ne, mul_one, one_mul, S]

lemma jac_chart_belt (h : q ∈ d.u.band) :
    jac d.b.chart q = d.a.jac (q 0) (q 1) (d.pose q) * d.S q := by
  let f := fun v => stack2 (top2 v) (d.pose v)
  have eq (v) : bot2 (f v) = d.pose v := bot2_stack2 ..
  have hx : f q ∈ Belt.patch := by
    show size (bot2 _) ≤ _
    rw [eq]
    exact d.roomU (d.poseU h)
  have loc : d.b.chart =ᶠ[nhdsZ q] d.a.send4 ∘ f :=
    (d.ev_band h).mono fun v hv => by
      rw [d.house.chart hv, Function.comp_apply, Belt.send4, eq]; rfl
  have F : HolAt f q := hol_stack (hol_t .id) (d.pose_hol h)
  have jacf : jac f q = d.S q :=
    jac_eq_of_hasDifZ fun v => by
      rw [S, diag2_mulVec, Matrix.one_mulVec]
      exact diff_stack (diff_top .id) (d.pose_diff h _)
  rw [jac_congr loc, jac_comp (d.belt.send_rate.atZ hx) F, jacf, d.belt.jac_send hx, eq]
  rfl

lemma commute_boost (h : q ∈ d.u.band) :
    ex d.A * jac d.F q = d.S q := by
  rw [d.jacF h, ex, diag2_mul, mul_iv d.A_ne, one_mul, S]

lemma jac_chart (h : q ∈ d.u.band) :
    jac d.b.chart q =
      d.b.len • (d.a.frame (q 0) (q 1) (d.pose q) * ex d.B * jac d.F q) := by
  rw [d.jac_chart_belt h, ← d.commute_boost h, ← mul_assoc, d.frame_A, smul_mul_assoc]

lemma jac_unit (h : q ∈ d.u.band) :
    jac d.b.chart q * ex d.L =
      d.b.len • (d.a.frame (q 0) (q 1) (d.pose q) * d.S q) := by
  rw [d.jac_chart h, smul_mul_assoc, mul_assoc, mul_assoc, d.jacF_unit h]

lemma g_eq (h : q ∈ d.u.band) :
    d.b.g q = (jac d.F q)ᵀ * d.μ (d.pose q) * jac d.F q := by
  rw [Spine.g, pull, d.jac_chart h, Matrix.transpose_smul, smul_mul_assoc, smul_mul_assoc,
    Matrix.mul_smul, smul_smul d.b.len, ← pow_two, inv_smul_smul₀ (pow_ne_zero _ d.len_ne),
    d.μ_cart (d.poseU h) (q 0) (q 1), twice, d.house.chart h]
  rfl

variable [GenericTheory]

lemma S_solid (h : q ∈ d.u.band) : Solid (d.S q) :=
  (d.goodD (d.room h) _).solid

lemma jacF_low (h : q ∈ d.u.band) :
    Low (2*d.w) (jac d.F q).det := by
  have t := (d.S_solid h).low
  rw [S, det_diag, Matrix.det_one, one_mul] at t
  rw [d.jacF h, det_diag]
  simpa using d.low_A_inv.mul t

lemma g_route (h : q ∈ d.u.band) : Route d.b.g d.pp d.F q where
  target := d.pp_mesh (by rw [d.botF]; exact d.poseU h)
  hol := d.holF h
  jacDet := (d.jacF_low h).ne_zero
  eqn := (d.ev_band h).mono fun _ h => by rw [pull, d.ppF, d.g_eq h]

lemma g_mesh (h : q ∈ d.u.band) : Mesh d.b.g q :=
  (d.g_route h).source

lemma g_low (h : q ∈ d.u.band) : Low (4*d.w) (d.b.g q).det := by
  rw [d.g_eq h]
  exact (low_conj (d.μ_solid (d.poseU h)).low (d.jacF_low h)).mono (le_of_eq (by ring))

end

/-! ## Metric costs -/

section

variable [ArcTheory]

lemma g_same (h : q ∈ d.u.band) {v : V} (hp : v 2 = q 2) (hs : v 3 = q 3) :
    d.b.g v = d.b.g q := by
  have k : d.u.Range (v 2) := by rw [hp]; exact h
  rw [d.g_eq (q := v) k, d.g_eq h, d.jacF (q := v) k, d.jacF h, pose, hp, hs, pose]

lemma g_deck (h : q ∈ d.u.band) {v} (k : Deck v) :
    d.b.g (q+v) = d.b.g q := by
  have e : (q+v) 2 = q 2 := by rw [Pi.add_apply, k.2.2.1, add_zero]
  have a : d.u.Range ((q+v) 2) := by rw [e]; exact h
  rw [d.g_eq (q := q+v) a, d.g_eq h, d.jacF (q := q+v) a, d.jacF h, pose, e, Pi.add_apply,
    d.D_loop (d.room h) k.2.2.2, d.z_loop (d.room h) k.2.2.2, pose]

variable [TransferTheory] [FilterTheory]

lemma g_rate : Rate (9*d.w) d.b.band d.b.g := by
  have hw := d.hw
  have hw3 : 0 ≤ 3*d.w := by positivity
  have K : Rate (3*d.w) d.u.band (fun q => diag2 d.A⁻¹ (d.D (q 2) (q 3))) :=
    rate_diag (.const d.price_A_inv) (d.D_rate.mono (by linarith))
  have G := d.μ_rate.comp d.pose_rate (fun _ h => d.poseU h) hw hw
  have H := (K.transpose.matMul G hw3 (by positivity)).matMul K (by positivity) hw3
  refine (((H.mono (show _ ≤ 9*d.w by linarith)).restrict (fun _ h => d.band h))).congr
    fun q h y hy => ?_
  have v := d.band_disc h (disc_anti (by positivity) hy)
  dsimp only
  rw [d.g_eq v, d.jacF v]

variable [GenericTheory]

lemma g_inv_rate : Rate (cost d.w) d.b.band (fun q => (d.b.g q)⁻¹) := by
  have hw := d.hw
  refine (d.g_rate.matrix_inv (fun _ h => d.g_low (d.band h))
    (by positivity) (by positivity)).mono ?_
  rw [Fintype.card_fin, Nat.cast_ofNat, cost]
  linarith

lemma metric : d.b.MetricOK (cost d.w) where
  cart_symm h := d.symmetry.symm (d.tubeC h)
  cart_det h := d.cart_neg (d.tubeC h)
  toric h := d.symmetry.toric (d.tubeC h)
  rev h := d.symmetry.rev (d.tubeC h)
  cart_reg := (d.back.rate.restrict d.tubeC).mono d.tend
  cart_inv_reg := d.cart_inv
  g_reg := d.g_rate.mono (by unfold cost; linarith only [d.hw])
  g_inv_reg := d.g_inv_rate
  g_slide h _ _ := d.g_same (d.band h) (add_zero _) (add_zero _)
  g_deck h := d.g_deck (d.band h)

end

/-! ## Ricci transfer -/

open EE.Spot (ricci)

def scaled (x : V) := (d.b.len ^ 2)⁻¹ • d.b.gCart x

lemma cart_route (h : q ∈ d.b.band) : Route d.b.g d.scaled d.b.chart q where
  target := (d.cart_mesh (d.chart_C (d.band h))).scale
    (inv_ne_zero (pow_ne_zero _ d.len_ne))
  hol := d.card.chart_reg.atZ h
  jacDet := d.card.chart_det h
  eqn := .of_forall fun _ => by rw [Spine.g, pull, pull, scaled, Matrix.mul_smul, smul_mul_assoc]

lemma scaled_ricci [Cal.ZoomTheory] {x} (h : x ∈ d.patchC) :
    ricci d.scaled x = ricci d.b.gCart x :=
  EE.Spot.ricci_smul (inv_ne_zero (pow_ne_zero _ d.len_ne)) (d.cart_mesh h).spot.nice

lemma vacuum_g [Cal.ZoomTheory] [ArcTheory] [EE.Theory]
    (h : q ∈ d.b.band) {lam : K}
    (v : ricci d.b.gCart (d.b.chart q) = lam • d.b.gCart (d.b.chart q)) :
    ricci d.b.g q = (lam * d.b.len ^ 2) • d.b.g q := by
  apply (d.cart_route h).ricci_eq
  rw [d.scaled_ricci (d.chart_C (d.band h)), v, scaled, mul_smul,
    smul_inv_smul₀ (pow_ne_zero _ d.len_ne)]

/-! ## Velocities -/

variable {p : K}

def Y (p) := d.r.Y d.b.orient p

lemma ell (h : d.u.Range p) : 1/2 < d.b.ℓ p ∧ d.b.ℓ p < 2 := by
  rw [d.couple.ℓ (d.room h)]
  exact d.steady.ell h

lemma ell_ne (h : d.u.Range p) : d.r.ℓ p ≠ 0 := by linarith only [(d.steady.ell h).1]

lemma xi_pos (h : d.u.Range p) (s) : 0 < d.r.ξ p s := (d.steady.pos s h).2.1

lemma orient_sq : d.b.orient ^ 2 = 1 := by
  rcases d.size_b.orient with e|e <;> rw [e] <;> norm_num

lemma Y_bot (p) : bot2 (d.Y p) = 0 := by simp [Y, Roll.Y, bot2]; exact ext2 rfl rfl

lemma U_bot (p) : bot2 (d.r.U p) = 0 := by simp [Roll.U, bot2]; exact ext2 rfl rfl

lemma dirY (h : d.u.Range p) : d.b.dirY p = ex d.A *ᵥ d.Y p := by
  refine halves ?_ ?_
  · rw [t_ex, Y, Roll.Y, t_smul, Matrix.mulVec_smul]
    ext i; fin_cases i <;>
      simp [Spine.dirY, Spine.ct, Spine.cz, Spine.E, d.couple.ℓ (d.room h), A, Boost.axes,
        Spine.boost, Matrix.mulVec, dotProduct, top2, Fin.sum_univ_two, div_eq_mul_inv, mul_comm]
  · rw [b_ex, d.Y_bot]
    exact ext2 rfl rfl

lemma dirU (h : d.u.Range p) : d.b.dirU p = ex d.A *ᵥ d.r.U p := by
  refine halves ?_ ?_
  · rw [t_ex, Roll.U, t_smul, Matrix.mulVec_smul]
    ext i; fin_cases i <;>
      simp [Spine.dirU, Spine.cu, d.couple.ℓ (d.room h), A, Boost.axes,
        Spine.boost, Matrix.mulVec, dotProduct, top2, Fin.sum_univ_two, div_eq_mul_inv, mul_comm]
  · rw [b_ex, d.U_bot]
    exact ext2 rfl rfl

lemma orbit (h : d.u.Range p) : d.r.Orbit d.b.orient d.μ p := d.ok.orbit (d.room h)

lemma profile (h : d.u.Range p) : d.r.Profile d.b.orient d.μ p :=
  d.ok.profile (d.room h)

/-- Velocity with unscaled PP fiber components (pose meridian coordinates). -/
def raised (q : V) := stack2 (top2 (d.rudder q)) (vec2 0 1)

lemma vel (h : q ∈ d.u.band) :
    d.b.vel q = stack2 (d.A *ᵥ top2 (d.rudder q)) (vec2 0 1) :=
  d.couple.k _ (d.room h)

lemma vel_2 (h : q ∈ d.u.band) : d.b.vel q 2 = 0 := by rw [d.vel h]; rfl

lemma vel_3 (h : q ∈ d.u.band) : d.b.vel q 3 = 1 := by rw [d.vel h]; rfl

lemma vel_boost (h : q ∈ d.u.band) : d.b.vel q = ex d.A *ᵥ d.raised q := by
  rw [d.vel h, ex, diag2_mulVec, raised, top2_stack2, bot2_stack2, Matrix.one_mulVec]

lemma vel_flip (h : q ∈ d.u.band) : d.b.vel (flip q) = d.b.vel q := by
  rw [d.vel (q := flip q) h, d.vel h]
  have k : top2 (d.rudder (flip q)) = top2 (d.rudder q) := by
    change top2 (d.r.vel (q 2) (-(q 3))) = _
    rw [(d.follow.rev (d.room h)).vel]
    exact ext2 (neg_neg _) (neg_neg _)
  rw [k]

lemma vel_deck (h : q ∈ d.u.band) {v} (k : Deck v) :
    d.b.vel (q+v) = d.b.vel q := by
  rw [Spine.vel, Pi.add_apply, k.2.2.1, add_zero, Pi.add_apply, Spine.vel,
    d.couple.k _ (d.room h), d.couple.k _ (d.room h), d.vel_loop (d.room h) k.2.2.2]

section

variable [ArcTheory]

lemma vel_hol (h : q ∈ d.u.band) : HolAt d.b.vel q :=
  (hol_stack (hol_matrix (hol_t (d.rudder_rate.atZ h)) d.A) (.const _)).congr
    ((d.ev_band h).mono fun _ h => (d.vel h).symm)

lemma jacF_fiber (h : q ∈ d.u.band) {v} (hv : bot2 v = 0) :
    jac d.F q *ᵥ ex d.A *ᵥ v = v := by
  rw [Matrix.mulVec_mulVec, d.jacF_boost h, S, diag2_mulVec, hv, Matrix.mulVec_zero, ← hv,
    Matrix.one_mulVec, stack2_eta]

lemma push_Y (h : q ∈ d.u.band) (k : d.u.Range p) :
    jac d.F q *ᵥ d.b.dirY p = d.Y p := by rw [d.dirY k, d.jacF_fiber h (d.Y_bot _)]

lemma push_U (h : q ∈ d.u.band) (k : d.u.Range p) :
    jac d.F q *ᵥ d.b.dirU p = d.r.U p := by rw [d.dirU k, d.jacF_fiber h (d.U_bot _)]

lemma tangent (h : d.u.Range p) (s) : d.r.zs p s = bot2 (d.r.vel p s) := by
  rw [d.zs (d.room h), ← (d.column_s (d.room h) s).difZ, (d.orbit h).drift, b_sub, bot2_stack2,
    sub_zero]

lemma push_vel (h : q ∈ d.u.band) : jac d.F q *ᵥ d.b.vel q = d.rudder q := by
  rw [d.vel_boost h, Matrix.mulVec_mulVec, d.jacF_boost h, raised, S, diag2_mulVec, top2_stack2,
    bot2_stack2, Matrix.one_mulVec, d.D_eq (d.room h), cols_mul]
  simp [d.tangent h, rudder]

end

lemma pp_mom (h : q ∈ d.u.band) : d.pp (d.F q) *ᵥ d.rudder q = d.r.mom (q 2) (q 3) := by
  rw [d.ppF, rudder, (d.orbit h).vel]
  exact vec_iv (d.μ_neg (d.poseU h)).ne _

lemma Y_mom (h : q ∈ d.u.band) (p) :
    pair (d.pp (d.F q)) (d.Y p) (d.rudder q) =
      -(d.r.ℓ (q 2) / d.r.ℓ p) * (q 2 - p) := by
  have m := (d.orbit h).momenta (q 3)
  have m0 : d.r.mom (q 2) (q 3) 0 = d.r.ℓ (q 2) * (d.b.orient * q 2) := congrFun m 0
  have m1 : d.r.mom (q 2) (q 3) 1 = d.r.ℓ (q 2) * 1 := congrFun m 1
  rw [pair, d.pp_mom h]
  simp [dotProduct, Y, Roll.Y, Fin.sum_univ_four, m0, m1]
  rcases d.size_b.orient with e|e <;> rw [e] <;> ring

lemma U_mom (h : q ∈ d.u.band) :
    pair (d.pp (d.F q)) (d.r.U (q 2)) (d.rudder q) = 1 := by
  have m : d.r.mom (q 2) (q 3) 1 = d.r.ℓ (q 2) * 1 := congrFun ((d.orbit h).momenta (q 3)) 1
  rw [pair, d.pp_mom h]
  simp [dotProduct, Roll.U, Fin.sum_univ_four, m, d.ell_ne h]

lemma momentum [ArcTheory] (h : q ∈ d.u.band) :
    (d.a.frame (q 0) (q 1) (d.pose q) * ex d.B)ᵀ *ᵥ
        (d.b.gCart (d.b.chart q) *ᵥ (jac d.b.chart q *ᵥ d.b.vel q)) =
      d.b.len • d.r.mom (q 2) (q 3) := by
  rw [d.jac_chart h, Matrix.smul_mulVec, ← Matrix.mulVec_mulVec, d.push_vel h,
    Matrix.mulVec_smul, Matrix.mulVec_smul, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec,
    ← d.pp_mom h, d.ppF, d.μ_cart (d.poseU h) (q 0) (q 1), d.house.chart h]
  rfl

section

variable [ArcTheory] [GenericTheory]

lemma Y_charge (h : q ∈ d.u.band) (k : d.u.Range p) :
    pair (d.b.g q) (d.b.dirY p) (d.b.vel q) =
      -(d.b.ℓ (q 2) / d.b.ℓ p) * (q 2 - p) := by
  rw [(d.g_route h).pairing, d.push_vel h, d.push_Y h k, d.Y_mom h,
    d.couple.ℓ (d.room h), d.couple.ℓ (d.room k)]

lemma charges (h : q ∈ d.u.band) :
    pair (d.b.g q) (d.b.vel q) (d.b.dirY (q 2)) = 0 ∧
    pair (d.b.g q) (d.b.vel q) (d.b.dirU (q 2)) = 1 := by
  constructor
  · rw [pair_swap (d.g_mesh h).sym, d.Y_charge h h, sub_self, mul_zero]
  · rw [pair_swap (d.g_mesh h).sym, (d.g_route h).pairing, d.push_vel h, d.push_U h h, d.U_mom h]

lemma length_Y (h : q ∈ d.u.band) :
    pair (d.b.g q) (d.b.dirY (q 2)) (d.b.dirY (q 2)) = d.r.A (q 2) (q 3) ^ 2 := by
  rw [(d.g_route h).pairing, d.push_Y h h, d.ppF]
  exact (d.profile h).a _

/-! ## Hamilton equations along gliders -/

section

omit [ArcTheory] [GenericTheory]

lemma path_p (h : q ∈ d.u.band) (t : K) : (q + t • d.b.vel q) 2 = q 2 := by simp [d.vel_2 h]
lemma path_s (h : q ∈ d.u.band) (t : K) : (q + t • d.b.vel q) 3 = q 3 + t • (1 : K) := by simp [d.vel_3 h]

lemma path_band (h : q ∈ d.u.band) (t : K) : q + t • d.b.vel q ∈ d.u.band := by
  show d.u.Range _
  rw [d.path_p h]
  exact h

def speedSq (p s) := d.r.mom p s ⬝ᵥ d.r.vel p s

lemma speed_lifts (h : d.u.Range p) (I) : LiftsOn (d.speedSq p) I := by
  have i : LiftsOn (vec3 p 0) I := .pi (v3 (.const _) (.const _) .id)
  have g (f) := (d.follow.reg f).lifts.comp i (fun _ _ => d.room h)
  exact LiftsOn.sum (s := Finset.univ) fun j _ => (g (.mom j)).mul (g (.vel j))

end

lemma geodesic (h : q ∈ d.u.band) :
    difZ d.b.vel q (d.b.vel q) + connection d.b.g q (d.b.vel q) = 0 := by
  apply (d.g_route h).hamilton (d.vel_hol h) (d.rudder_rate.atZ h)
    ((d.ev_band h).mono fun _ hy => d.push_vel hy)
  calc
    _ = difZ (d.r.mom (q 2)) (q 3) 1 := difZ_congr_line (.of_forall fun t => by
      rw [d.pp_mom (d.path_band h t), d.path_p h, d.path_s h])
    _ = _ := by
      rw [(d.orbit h).geo]
      ext i
      have hu : bot2 (d.F q) ∈ d.U := by rw [d.botF]; exact d.poseU h
      rw [d.pp_diff hu, d.botF]; rfl

lemma speed (h : q ∈ d.u.band) :
    pair (d.b.g q) (d.b.vel q) (d.b.vel q) = d.speedSq (q 2) (q 3) := by
  rw [(d.g_route h).pairing, d.push_vel h, pair, d.pp_mom h, dotProduct_comm]
  rfl

lemma speed_diff (h : q ∈ d.u.band) :
    HasDifZ (d.speedSq (q 2)) (q 3) 1 0 :=
  ((d.g_mesh h).speed (d.vel_hol h) (d.geodesic h)).congr_line (.of_forall fun t => by
    rw [d.speed (d.path_band h t), d.path_p h, d.path_s h])

lemma null [IntegrationTheory] (h : q ∈ d.u.band) :
    pair (d.b.g q) (d.b.vel q) (d.b.vel q) = 0 :=
  (d.speed h).trans ((eq_of_hasDifZ_zero (d.speed_lifts h (Set.uIcc 0 (q 3)))
    (fun s _ => d.speed_diff (q := vec4 0 0 (q 2) s) h)).trans (d.orbit h).null)

lemma geo_pitch (h : q ∈ d.u.band) : Γ d.b.g q (d.b.vel q) (d.b.vel q) 2 = 0 := by
  have loc : (fun y => d.b.vel y 2) =ᶠ[nhdsZ q] fun _ => 0 :=
    (d.ev_band h).mono fun _ hy => d.vel_2 hy
  rw [(d.g_mesh h).diagonal, eq_neg_of_add_eq_zero_right (d.geodesic h), Pi.neg_apply,
    ← (d.vel_hol h).difZ_apply, difZ_congr loc, difZ_const, neg_zero]

end

/-! ## Normal momentum and bending -/

lemma normal (h : d.u.Range p) : d.r.Normal d.μ p 0 := d.ok.normal (d.room h)

lemma Ncon {x s} (h : bot2 x = d.r.z p 0 s) (k : d.u.Range p) :
    d.pp x *ᵥ d.r.N p 0 s = d.r.con p 0 s := by
  rw [pp, h, (d.normal k).vel]
  exact vec_iv (d.μ_neg (d.ok.path _ (d.room k))).ne _

section

variable [ArcTheory]

lemma normal_push (h : q ∈ d.u.band) (v) :
    d.r.con (q 2) 0 (q 3) ⬝ᵥ (jac d.F q *ᵥ v) = -d.r.ξ (q 2) (q 3) * v 2 := by
  let xp := difZ (d.r.pos · 0 (q 3)) (q 2) 1
  have bot : bot2 (jac d.F q *ᵥ v) = bot2 (v 2 • xp + v 3 • d.r.vel (q 2) (q 3)) := by
    rw [d.jacF h, b_diag, d.D_eq (d.room h), cols_mul, d.tangent h, d.zp (d.room h),
      ← (d.column_p (d.room h) _).difZ, b_add, b_smul, b_smul]
    rfl
  obtain ⟨a,b⟩ := (d.normal h).foot (q 3)
  have c : _ ⬝ᵥ xp = _ := (d.profile h).xi (q 3)
  rw [same_dot a bot, dotProduct_add, dotProduct_smul, dotProduct_smul, b, smul_zero, add_zero,
    c, smul_eq_mul, mul_comm]

lemma normal_lower (h : q ∈ d.u.band) :
    (jac d.F q)ᵀ *ᵥ d.r.con (q 2) 0 (q 3) = -d.r.ξ (q 2) (q 3) • ev 2 := by
  ext i
  have p := d.normal_push h (ev i)
  rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, ev, dotProduct_single, mul_one] at p
  rw [p]
  simp [ev, Pi.single_apply, eq_comm]

lemma aperture [GenericTheory] (h : q ∈ d.u.band) :
    d.r.ξ (q 2) (q 3) ^ 2 * (d.b.g q)⁻¹ 2 2 = 1 := by
  let J := jac d.F q
  have g := d.g_route h
  have expr : (d.b.g q)⁻¹ = J⁻¹ * (d.μ (d.pose q))⁻¹ * J⁻¹ᵀ := by
    rw [d.g_eq h, Matrix.mul_inv_rev, Matrix.mul_inv_rev, mul_assoc, Matrix.transpose_nonsing_inv]
  let a := -d.r.ξ (q 2) (q 3) • ev 2
  have inva : J⁻¹ᵀ *ᵥ a = d.r.con (q 2) 0 (q 3) := by
    unfold a J
    rw [← d.normal_lower h, Matrix.mulVec_mulVec, ← Matrix.transpose_mul, mul_iv g.jacDet,
      Matrix.transpose_one, Matrix.one_mulVec]
  calc
    _ = pair (d.b.g q)⁻¹ a a := by
      unfold a
      rw [pair_left_smul, pair_right_smul, pair_ev_left, ev_col]
      ring
    _ = _ := by
      rw [expr]
      refine (pair_conj J⁻¹ᵀ _ _ a a).trans ?_
      rw [inva, pair, pose, ← (d.normal h).vel, (d.normal h).norm]

lemma ambient_bend {x s} (h : bot2 x = d.r.z p 0 s) (k : d.u.Range p) :
    -2 * (d.r.con p 0 s ⬝ᵥ Γ d.pp x (d.r.vel p s) (d.Y p)) = d.r.B p s := by
  have hm : bot2 x ∈ d.U := h ▸ d.ok.path _ (d.room k)
  have m := d.pp_mesh hm
  have test (w : V) : d.r.con p 0 s ⬝ᵥ w = pair (d.pp x) (d.r.N p 0 s) w := by
    rw [pair_swap m.sym, pair, d.Ncon h k, dotProduct_comm]
  have zero : difZ d.pp x (d.Y p) = 0 := by
    rw [d.pp_diff hm, d.Y_bot]
    exact map_zero (d.μ_hol hm).difZLinear
  rw [test, neg_mul, m.koszul, zero, pair_zero, add_zero, pair_swap (m.diff_sym _) (d.Y p),
    d.pp_diff hm, d.pp_diff hm, h, neg_sub, (d.profile k).b]
  rfl

end
end Station

lemma Route.mixed_const [ArcTheory] {G g F x} (r : Route G g F x)
    (u v) {z} (e : ∀ᶠ y in nhdsZ x, jac F y *ᵥ v = z) :
    jac F x *ᵥ Γ G x u v = Γ g (F x) (jac F x *ᵥ u) z := by
  have b : (fun y => difZ F y v) =ᶠ[nhdsZ x] fun _ => z :=
    (e.and r.hol.eventually).mono fun _ ⟨e,h⟩ => (jac_mulVec h v).symm.trans e
  rw [r.mixed, centerZ e, difZ_jac r.hol, difZ_congr b, difZ_const, add_zero]

namespace Station

variable [Request] [Design] [Block] [Ridge] [Loop] (d : Station)
variable {p : K} {q : V}

lemma bend [ArcTheory] [GenericTheory] (h : q ∈ d.u.band) :
    2 * d.r.ξ (q 2) (q 3) * Γ d.b.g q (d.b.vel q) (d.b.dirY (q 2)) 2 =
      d.r.B (q 2) (q 3) := by
  have e := (d.g_route h).mixed_const (d.b.vel q) _
    ((d.ev_band h).mono fun _ hy => d.push_Y hy h)
  have z : bot2 (d.F q) = d.r.z (q 2) 0 (q 3) := d.botF q
  rw [d.push_vel h, rudder] at e
  rw [← d.ambient_bend z h, ← e, d.normal_push h]
  ring

/-! ## Boosted connection -/

/-- The metric written with boosted fiber coordinates but still pose
meridian coordinates. -/
def boostedG (x : V) := (d.S x)ᵀ * d.μ (d.pose x) * d.S x

lemma boost_eq : d.b.boostFrame = ex d.A := rfl

lemma A4_ne : (ex d.A).det ≠ 0 := by rw [det_ex]; exact d.A_ne

section

variable [ArcTheory] [GenericTheory]

lemma boost_soft (h : q ∈ d.u.band) : Soft d.boostedG q :=
  ((d.D_soft h).tr.mat_mul ((d.μ_soft (d.poseU h)).comp (d.pose_soft h).toAiry)).mat_mul
    (d.D_soft h)

lemma boost_solid (h : q ∈ d.u.band) : Solid (d.boostedG q) :=
  (d.μ_solid (d.poseU h)).conj (d.S_solid h)

lemma raised_soft (h : q ∈ d.u.band) : Soft d.raised q :=
  .pi (v4 ((d.rudder_soft h).apply 0) ((d.rudder_soft h).apply 1) (.const .zero) (.const .one))

lemma boost_route (h : q ∈ d.u.band) : Route d.boostedG d.b.g (fun x => ex d.A *ᵥ x) q where
  target := d.g_mesh (by show d.u.Range _; rw [p_ex]; exact h)
  hol := hol_matrix .id _
  jacDet := by rw [jac_mulVec_const]; exact d.A4_ne
  eqn := (d.ev_band h).mono fun x hx => by
    rw [pull, jac_mulVec_const, d.g_same hx (p_ex ..) (s_ex ..), d.g_eq hx, twice,
      d.jacF_boost hx]
    rfl

omit [ArcTheory] [GenericTheory] in
lemma boosted_velocity (h : q ∈ d.u.band) :
    d.b.vel (ex d.A *ᵥ q) = ex d.A *ᵥ d.raised q :=
  (by rw [Spine.vel, p_ex, s_ex]; rfl : _ = d.b.vel q).trans (d.vel_boost h)

lemma boosted_derivative (h : q ∈ d.u.band) (v) :
    jac d.b.vel (ex d.A *ᵥ q) *ᵥ ex d.A *ᵥ v = ex d.A *ᵥ difZ d.raised q v := by
  have hol := d.vel_hol (q := ex d.A *ᵥ q) (by show d.u.Range _; rw [p_ex]; exact h)
  have e : (fun x => d.b.vel (ex d.A *ᵥ x)) =ᶠ[nhdsZ q] fun x => ex d.A *ᵥ d.raised x :=
    (d.ev_band h).mono fun _ hx => d.boosted_velocity hx
  rw [jac_mulVec hol, ← ((diff_matrix HasDifZ.id _).comp hol).difZ, difZ_congr e]
  exact (diff_matrix ((d.raised_soft h).hol.hasDifZ v) _).difZ

omit [ArcTheory] [GenericTheory] in
lemma connection_vec (q v) :
    d.b.velConn q *ᵥ v = Γ d.b.g q (d.b.vel q) v := by
  ext i
  simp only [Matrix.mulVec, dotProduct, Spine.velConn, Matrix.of_apply, Finset.sum_mul, Γ]
  rw [Finset.sum_comm]

lemma boosted_conn (h : q ∈ d.u.band) (v) :
    d.b.velConn (ex d.A *ᵥ q) *ᵥ ex d.A *ᵥ v =
      ex d.A *ᵥ Γ d.boostedG q (d.raised q) v := by
  have e := (d.boost_route h).mixed_const (d.raised q) v
    (z := ex d.A *ᵥ v) (.of_forall fun _ => by rw [jac_mulVec_const])
  rw [jac_mulVec_const] at e
  rw [d.connection_vec, d.boosted_velocity h, e]

omit [ArcTheory] [GenericTheory] in
private lemma lim_conjugate {F : V → M}
    (k : ∀ y ∈ d.u.band, ∀ v, Limited v →
      Limited ((ex d.A)⁻¹ *ᵥ F (ex d.A *ᵥ y) *ᵥ ex d.A *ᵥ v))
    (h : q ∈ d.u.band) :
    Limited (d.b.boostFrame⁻¹ * F q * d.b.boostFrame) := by
  let y := ex d.A⁻¹ *ᵥ q
  have hy : y ∈ d.u.band := by show d.u.Range _; unfold y; rw [p_ex]; exact h
  have qy : ex d.A *ᵥ y = q := by rw [← vec_iv d.A4_ne q, iv_ex d.A_ne]
  rw [d.boost_eq, ← qy]
  refine limited_matrix_iff.mpr fun i j => ?_
  rw [← ev_col (_ * ex d.A), ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
  exact lim_i (k y hy _ (lim_ev j)) i

lemma boosted : d.b.Boosted (cost d.w) where
  jac h := d.lim_conjugate (fun y hy v hv => by
    rw [d.boosted_derivative hy, iv_vec d.A4_ne]
    exact (d.raised_soft hy).first hv) (d.band h)
  conn h := d.lim_conjugate (fun y hy v hv => by
    rw [d.boosted_conn hy, iv_vec d.A4_ne]
    exact (d.boost_route hy).source.Γ_lim (d.boost_solid hy).inv
      (fun _ hu => (d.boost_soft hy).first hu) (d.raised_soft hy).val hv) (d.band h)
  frame := (price_ex d.price_A d.hw).mono (neg_le_neg d.tend)
  frame_det := d.A4_ne
  frame_inv := by
    rw [d.boost_eq, iv_ex d.A_ne]
    exact (price_ex d.price_A_inv (by linarith only [d.hw])).mono
      (by unfold cost; linarith only [d.hw])

end

/-! ## Regularity in pitch -/

def scope := {p | d.u.Range p}

lemma orient_price : ExactPrice 0 d.b.orient := by
  rcases d.size_b.orient with e|e <;> rw [e]
  · exact .one
  · exact ExactPrice.one.neg

lemma ell_limited (h : d.u.Range p) : Limited (d.r.ℓ p) :=
  Limited.of_bound (r := 2) (by rw [map_ofNat]; ksolve [d.steady.ell h])

lemma ell_inv (h : d.u.Range p) : Limited (d.r.ℓ p)⁻¹ :=
  lim_recip ((d.steady.ell h).1.le.trans (le_abs_self _))

lemma ell_exact (h : d.u.Range p) : ExactPrice 0 (d.r.ℓ p) :=
  ⟨(d.ell_limited h).price, by
    simpa only [neg_zero, inv_inv] using (d.ell_inv h).price.inv (inv_ne_zero (d.ell_ne h))⟩

lemma orient_limited : Limited d.b.orient := by
  rcases d.size_b.orient with e|e <;> rw [e]
  · exact .one
  · exact Limited.one.neg

lemma limY (h : d.u.Range p) : Limited (d.Y p) := by
  rw [Y, Roll.Y, div_eq_mul_inv]
  exact (d.orient_limited.neg.mul (d.ell_inv h)).smul
    (lim4 .one (d.orient_limited.neg.mul (d.limited h)) .zero .zero)

lemma limU (h : d.u.Range p) : Limited (d.r.U p) :=
  (d.ell_inv h).smul (lim4 .zero .one .zero .zero)

lemma limMean [GenericTheory] (h : d.u.Range p) : Limited (d.r.mean p) :=
  limited_pi_iff.mpr fun i => (d.val_soft (.mean i) (x := vec3 p 0 0) (d.room h)).val

variable [ArcTheory]

lemma pitch_rate (f) :
    Rate d.w d.scope (fun p => d.r.val f (vec3 p 0 0)) :=
  ((d.follow.reg f).comp_shift (shift_vec3 (.id le_rfl) (.const _) (.const _))
    (fun _ h => d.room h) le_rfl d.hw).mono (zero_add _).le

lemma mean_rate : Rate d.w d.scope d.r.mean := .pi fun _ => d.pitch_rate _

lemma ell_rate : Rate d.w d.b.pitches d.b.ℓ :=
  ((d.pitch_rate .ℓ).restrict (fun _ h => d.range h)).congr fun _ h _ k =>
    (d.couple.ℓ (d.room (d.range_disc h (disc_anti d.hw k)))).symm

lemma reciprocal : Rate (2*d.w) d.scope (fun p => (d.r.ℓ p)⁻¹) :=
  ((d.pitch_rate .ℓ).inv (fun _ h => (d.ell_exact h).low) d.hw le_rfl).mono (add_zero _).le

lemma Y_rate : Rate (2*d.w) d.scope d.Y := by
  have o : Rate 0 d.scope (fun _ => -d.b.orient) :=
    .const (price_const le_rfl d.orient_price.price.neg)
  have i : Rate 0 d.scope (fun p => p) :=
    .id le_rfl (fun _ h => price_const le_rfl (d.limited h).price)
  have vec : Rate 0 d.scope (fun p => vec4 (1:K) (-d.b.orient * p) 0 0) :=
    .pi (v4 (.const (price_const le_rfl .one)) ((o.mul i le_rfl le_rfl).mono (add_zero _).le)
      (.const .zero) (.const .zero))
  have hw := d.hw
  unfold Y Roll.Y
  simp only [div_eq_mul_inv]
  exact ((o.mul d.reciprocal le_rfl (by positivity)).smul vec (by positivity) le_rfl).mono
    (by linarith)

lemma U_rate : Rate (2*d.w) d.scope d.r.U :=
  (d.reciprocal.smul (.const (price_const le_rfl (lim4 .zero .one .zero .zero).price))
    (by linarith only [d.hw]) le_rfl).mono (add_zero _).le

lemma drift_rate : Rate (2*d.w) d.b.pitches (fun p => vec2 (d.b.τ p) (d.b.dz p)) := by
  have h := (Rate.const d.price_A).mulVec d.mean_rate d.hw d.hw
  exact ((h.restrict (fun _ h => d.range h)).mono (two_mul _).ge).congr fun _ hp _ k =>
    (d.couple.drift (d.room (d.range_disc hp (disc_anti (by linarith only [d.hw]) k)))).symm

omit [ArcTheory] in
lemma two_nonneg : 0 ≤ 2*d.w := by linarith only [d.hw]

omit [ArcTheory] in
lemma two_le : 2*d.w ≤ cost d.w := by unfold cost; linarith only [d.hw]

lemma τ_rate : Rate (cost d.w) d.b.pitches d.b.τ :=
  (d.drift_rate.apply 0).mono d.two_le

lemma dz_rate : Rate (cost d.w) d.b.pitches d.b.dz :=
  (d.drift_rate.apply 1).mono d.two_le

lemma k_rate : Rate (cost d.w) d.b.cyl (Function.uncurry d.b.k) := by
  have v : Rate d.w d.b.cyl (fun x => d.r.vel x.1 x.2) :=
    .pi fun i => ((d.follow.reg (.vel i)).comp_shift
      (shift_vec3 (ShiftRate.id le_rfl).fst (.const _) (ShiftRate.id le_rfl).snd)
      (fun _ h => d.room (d.range h)) le_rfl d.hw).mono (zero_add _).le
  have f := ((Rate.const d.price_A).mulVec (rate_top v) d.hw d.hw).mono (two_mul _).ge
  have p : Price (-(2*d.w)) (vec2 (0:K) 1) := price_const d.two_nonneg (lim2 .zero .one).price
  exact ((rate_stack f (.const p)).congr fun _ h _ k =>
    (d.couple.k _ (d.room (d.range_disc h (High.fst (disc_anti d.two_nonneg k))))).symm).mono d.two_le

omit [ArcTheory] in
private lemma light {x y} (h : Pos d.w x) (k : x/2 < y) (v : Price (-cost d.w) y) :
    Pos (cost d.w) y := by
  have two : Price 0 (2:K) := by rw [← map_ofNat K.real]; exact .real _
  have lo := ((low_pos h).div two two_ne_zero).mono ((sub_zero _).trans_le d.tend)
  exact ⟨lt_trans (half_pos h.pos) k, v,
    (lo.of_abs_le ((abs_of_pos (half_pos h.pos)).trans_le (k.le.trans (le_abs_self y)))).inv⟩

lemma τ_price (h : d.b.Wide p) : Pos (cost d.w) (d.b.τ p) :=
  d.light d.size_b.ut (d.steady.drift (d.range h)).1 (d.τ_rate.price h)

lemma dz_price (h : d.b.Wide p) : Pos (cost d.w) (d.b.dz p) :=
  d.light d.size_b.uz (d.steady.drift (d.range h)).2 (d.dz_rate.price h)

/-! ## Gliders -/

lemma gliders [GenericTheory] [IntegrationTheory] : d.b.Gliders (cost d.w) where
  null h := d.null (d.band h)
  geo h := d.geodesic (d.band h)
  momenta h := d.charges (d.band h)
  vel_t {q} h := d.light d.size_b.ut (d.steady.vel _ (d.range h)).1
    (d.k_rate.price (x := (q 2, q 3)) h 0)
  vel_z {q} h := d.light d.size_b.uz (d.steady.vel _ (d.range h)).2
    (d.k_rate.price (x := (q 2, q 3)) h 1)
  vel_p h := d.vel_2 (d.band h)
  vel_s h := d.vel_3 (d.band h)
  vel_flip h := d.vel_flip (d.band h)
  vel_deck h := d.vel_deck (d.band h)
  ℓ_pos h := d.ell (d.range h)
  τ_pos := d.τ_price
  dz_pos := d.dz_price
  k_reg := d.k_rate
  ℓ_reg := d.ell_rate.mono d.tend
  τ_reg := d.τ_rate
  dz_reg := d.dz_rate

lemma flight (h : d.b.Wide p) : (d.b.flight p).Valid (cost d.w) := by
  have k := d.range h
  have H : -cost d.w ≤ -d.w + 0 := by linarith only [d.tend]
  have e : ExactPrice 0 (d.b.ℓ p) := by rw [d.couple.ℓ (d.room k)]; exact d.ell_exact k
  have t : Low (cost d.w) (d.b.ct p) :=
    ((d.orient_price.neg.div e).low.mul (low_pos d.size_b.ut)).mono (by linarith only [d.tend])
  have u : Low (cost d.w) (d.b.cu p) :=
    ((low_pos d.size_b.vz).div e.price e.low.ne_zero).mono (by linarith only [d.tend])
  have y : Price (-cost d.w) (d.b.dirY p) := by
    rw [d.dirY k]
    exact ((price_ex d.price_A d.hw).mulVec (d.limY k).price).mono H
  have z : Price (-cost d.w) (d.b.dirU p) := by
    rw [d.dirU k]
    exact ((price_ex d.price_A d.hw).mulVec (d.limU k).price).mono H
  have τ := d.τ_price h
  exact ⟨τ.pos, t.ne_zero, u.ne_zero, y 0, y 1, z 1, τ.val, (d.dz_price h).val,
    t.inv, u.inv, τ.inv⟩

/-! ## Plane regularity

Here reduce the plane law to the one curvature identity. -/

lemma profile_rate (h : d.u.Range p) (f) :
    Rate (cost d.w) univ (fun s => d.r.val f (vec3 p 0 s)) :=
  ((d.follow.reg f).comp_shift (shift_vec3 (.const p) (.const _) (.id le_rfl))
    (fun _ _ => d.room h) le_rfl d.hw).mono ((zero_add _).trans_le d.tend)

lemma profile_reg (h : d.u.Range p) (f)
    (e : Function.Even (fun s => d.r.val f (vec3 p 0 s))) :
    J.Plane.Reg (fun s => d.r.val f (vec3 p 0 s)) (cost d.w) where
  lifts := (d.profile_rate h f).lifts
  hol s := (d.profile_rate h f).hol s trivial
  even := e
  periodic s i hi := d.follow.loops (d.room h) _ (by
    rw [Turn, mul_div_cancel_right₀ _ (mul_ne_zero two_ne_zero K.pi_pos.ne')]; exact hi) _ _

omit [ArcTheory] in
lemma A_pos (h : d.u.Range p) (s) : 0 < d.r.A p s := (d.steady.pos s h).1

omit [ArcTheory] in
lemma plane (h : d.u.Range p) : d.b.plane p = d.r.plane p :=
  d.couple.plane (d.room h)

lemma A_hol (h : d.u.Range p) (s) : HolAt (d.r.A p) s := (d.profile_rate h .A).atZ trivial

lemma xi_hol (h : d.u.Range p) (s) : HolAt (d.r.ξ p) s := (d.profile_rate h .ξ).atZ trivial

lemma W_diff [IntegrationTheory] (h : d.u.Range p) (s) :
    HasDifZ (d.r.plane p).W s 1 (1 / d.r.A p s ^ 2 - (d.r.plane p).f s * d.r.ξ p s) := by
  have l : LiftsOn (d.r.A p) univ := (d.profile_rate h .A).lifts
  have n : ∀ t ∈ @univ K, d.r.A p t ^ 2 ≠ 0 := fun t _ => pow_ne_zero _ (d.A_pos h t).ne'
  have f : LiftsOn (d.r.plane p).f univ := (d.profile_rate h .B).lifts.div (l.pow 2) n
  exact hasDifZ_primitive
    (((LiftsOn.const 1).div (l.pow 2) n).sub (f.mul (d.profile_rate h .ξ).lifts))
    (subset_univ _) ⟨0, subset_univ _⟩

lemma law (h : d.u.Range p)
    (vac : ∀ s, d.r.C p s =
      -(difZ (fun t => difZ (d.r.A p) t 1) s 1) / d.r.A p s +
      d.r.B p s ^ 2 / (2 * d.r.A p s ^ 2)) :
    Law (d.b.plane p) (cost d.w) := by
  have osc (s) : (d.r.plane p).k s = d.r.oscillator p s := by
    unfold J.Plane.k Roll.plane Roll.oscillator
    dsimp only
    rw [vac]
    ring
  have rev := d.follow.rev (d.room h)
  rw [d.plane h]
  exact {
    nonneg := d.hw.trans d.tend
    A_reg := d.profile_reg h .A rev.A
    B_reg := d.profile_reg h .B rev.B
    C_reg := d.profile_reg h .C rev.C
    ρ_reg := d.profile_reg h .ρ rev.ρ
    ξ_reg := d.profile_reg h .ξ rev.ξ
    A_pos := d.A_pos h
    ρ_pos s := (d.steady.pos s h).2.2
    ξ_pos := d.xi_pos h
    vacuum := vac
    width s := by rw [osc]; exact (d.profile h).width s
    center := (d.profile h).center }

omit [ArcTheory] in
lemma phi (h : d.u.Range p) : (d.b.plane p).Φ = d.b.Φ p := by
  rw [d.plane h, (d.profile h).phi, d.couple.phi (d.room h)]

omit [ArcTheory] in
lemma omega (h : d.u.Range p) : (d.b.plane p).Ω = d.b.Ω p := by
  rw [d.plane h, (d.profile h).omega, d.couple.omega (d.room h)]

/-! ## Moving coordinates: matrix and costs -/

section

omit [ArcTheory]

def adv (p : K) := stack2 (d.r.mean p) 0
def step (p : K) := d.adv p + ev 3

/-- Moving to physical Gaussian coordinates. -/
def motion (p : K) := ex d.A * columns (d.Y p) (d.r.U p) (ev 2) (d.step p)

lemma bot_adv (p) : bot2 (d.adv p) = 0 := bot2_stack2 ..
lemma bot_step (p) : bot2 (d.step p) = Pi.single 1 1 := by simp [step, d.bot_adv]

lemma bot_motion (p y) : bot2 (d.motion p *ᵥ y) = bot2 y := by
  rw [motion, ← Matrix.mulVec_mulVec, b_ex, columns_mul]
  simp only [b_add, b_smul, d.Y_bot, d.U_bot, d.bot_step, b_2, smul_zero, zero_add]
  ext i
  fin_cases i <;> simp [bot2]

lemma exE2 : ex d.A *ᵥ ev 2 = ev 2 := halves (by simp) (by simp)

lemma ex_step (h : d.u.Range p) : ex d.A *ᵥ d.step p = d.b.drift p := by
  refine halves ?_ ?_
  · rw [t_ex, step, t_add, adv, top2_stack2, t_3, add_zero]
    exact (d.couple.drift (d.room h)).symm
  · rw [b_ex, d.bot_step]
    exact ext2 rfl rfl

lemma moving_eq (h : d.u.Range p) :
    d.b.moving p = fun y => d.motion p *ᵥ y := by
  funext y
  rw [motion, ← Matrix.mulVec_mulVec, columns_mul]
  simp only [Matrix.mulVec_add, Matrix.mulVec_smul, d.exE2, d.ex_step h, ← d.dirY h, ← d.dirU h]
  rw [ev, ← Pi.single_smul, smul_eq_mul, mul_one]
  rfl

lemma hol_moving (h : d.u.Range p) (y) : HolAt (d.b.moving p) y := by
  rw [d.moving_eq h]
  exact hol_matrix .id _

lemma jac_moving (h : d.u.Range p) (y) : jac (d.b.moving p) y = d.motion p := by
  rw [d.moving_eq h, jac_mulVec_const]

lemma motion_n (p) : d.motion p *ᵥ ev 2 = ev 2 := by
  rw [motion, ← Matrix.mulVec_mulVec, ev_column]
  exact d.exE2

lemma motion_Y (h : d.u.Range p) : d.motion p *ᵥ ev 0 = d.b.dirY p := by
  rw [motion, ← Matrix.mulVec_mulVec, ev_column]
  exact (d.dirY h).symm

lemma motion_s (h : d.u.Range p) : d.motion p *ᵥ ev 3 = d.b.drift p := by
  rw [motion, ← Matrix.mulVec_mulVec, ev_column]
  exact d.ex_step h

def weight (p) := (cols (top2 (d.Y p)) (top2 (d.r.U p))).det

lemma weight_eq (p) :
    d.weight p = -d.b.orient * ((d.r.ℓ p)⁻¹ * (d.r.ℓ p)⁻¹) := by
  simp [weight, det_cols, detPair, Y, Roll.Y, Roll.U, top2]
  ring

lemma weight_exact (h : d.u.Range p) : ExactPrice 0 (d.weight p) := by
  rw [d.weight_eq]
  have i := (d.ell_exact h).inv
  simpa only [neg_zero, add_zero] using d.orient_price.neg.mul (i.mul i)

lemma weight_inv (h : d.u.Range p) : Limited (d.weight p)⁻¹ := by
  rw [d.weight_eq, mul_inv, mul_inv, inv_inv]
  have e : (-d.b.orient)⁻¹ = -d.b.orient := by
    rcases d.size_b.orient with e|e <;> simp [e]
  rw [e]
  exact d.orient_limited.neg.mul ((d.ell_limited h).mul (d.ell_limited h))

lemma low_motion (h : d.u.Range p) : Low (d.w+d.w) (d.motion p).det := by
  rw [motion, Matrix.det_mul, det_ex, det_up (d.Y_bot p) (d.U_bot p),
    b_2, d.bot_step, det_cols (Pi.single 0 1)]
  have e : detPair (Pi.single 0 1) (Pi.single 1 1) = 1 := by simp [detPair]
  rw [e, mul_one]
  exact (d.low_A.mul (d.weight_exact h).low).mono (add_zero _).le

lemma back_motion (h : d.u.Range p) (z) : bot2 ((d.motion p)⁻¹ *ᵥ z) = bot2 z := by
  rw [← d.bot_motion p, vec_iv (d.low_motion h).ne_zero]

lemma moving_b (h : d.u.Range p) (y) : bot2 (d.b.moving p y) = bot2 y := by
  rw [d.moving_eq h, d.bot_motion]

lemma moving_n (h : d.u.Range p) (y) : d.b.moving p y 2 = y 2 := congrFun (d.moving_b h y) 0
lemma moving_s (h : d.u.Range p) (y) : d.b.moving p y 3 = y 3 := congrFun (d.moving_b h y) 1

end

lemma adv_rate : Rate (2*d.w) d.scope d.adv :=
  rate_stack (d.mean_rate.mono (by linarith only [d.hw])) (.const .zero)

lemma motion_rate : Rate (3*d.w) d.scope d.motion := by
  have e (i) : Rate (2*d.w) d.scope (fun _ => ev i) :=
    .const (price_const d.two_nonneg (lim_ev _).price)
  have b := rate_columns d.Y_rate d.U_rate (e 2) (d.adv_rate.add (e 3))
  exact ((Rate.const (price_ex d.price_A d.hw)).matMul b d.hw d.two_nonneg).mono
    (le_of_eq (by ring))

lemma motion_inv_rate : Rate (38*d.w) d.scope (fun p => (d.motion p)⁻¹) := by
  have hw := d.hw
  exact (d.motion_rate.matrix_inv (fun _ h => d.low_motion h)
    (by positivity) (by positivity)).mono (by rw [Fintype.card_fin, Nat.cast_ofNat]; linarith)

end Station

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.T.Glide.Wing
