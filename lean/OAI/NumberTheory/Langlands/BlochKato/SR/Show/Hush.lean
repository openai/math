module

public import OAI.NumberTheory.Langlands.BlochKato.SR.Show.Beat
import OAI.NumberTheory.Langlands.BlochKato.SR.EditTap
import OAI.NumberTheory.Langlands.BlochKato.Eye.Readings
import OAI.NumberTheory.Langlands.EN.GeoBasic

/-!
# Small stake leak from heat

For SR endpoint scores. Consequences of arena heat gain estimates:
leak is small at large positive logs; in particular, average stake
leak through the sky tends to zero.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.SR.Show

open EN Lab Cal _root_.MeasureTheory Filter
open scoped Topology GroupTheory.Langlands.FastLie

variable {K : Type} [Group K] [TopologicalSpace K] [GalCompact K]
  {n m : ℕ} {B : Movie K n m} {S : Roll K}
  {T : Screen B S} {a : T.R}

def wage (T : Screen B S) (a : T.R) : ℝ :=
  bound n m * √(mass n m + Fintype.card a.ι / (n:ℝ)^2)

namespace Warmup

variable {A : Arena T} (q : Warmup A) (o : Bool)
include q

lemma gain_nn (x : A.g.X a) {r s} (h : r ≤ s) : 0 ≤ A.gain o x r s :=
  (mul_nonneg (q.leak_nn o x s) (sub_nonneg.mpr h)).trans (q.leak_gap ..)

lemma leak_le (x : A.g.X a) (s) : A.leak o x s ≤ 2 := by
  have l := q.lip o x x s (s-1)
  rw [dist_self, zero_pow (by decide), zero_add, sub_sub_cancel, one_pow, Real.sqrt_one] at l
  have g := q.leak_gap o x s (s-1)
  rw [Arena.gain,sub_sub_cancel] at g
  linarith only [g,(abs_le.mp l).2]

lemma gain_compare (x y : A.g.X a) (r s) :
    A.gain o x r s ≤ A.gain o y r s + 2*dist x y := by
  have l (z) : |A.J o x z - A.J o y z| ≤ dist x y := by
    simpa [Real.sqrt_sq dist_nonneg] using q.lip o x y z z
  unfold Arena.gain
  linarith only [(abs_le.mp (l r)).1, (abs_le.mp (l s)).2]

lemma origin_mem (a : T.R) : A.g.o a ∈ (side (A.g.d a) o).dom := by
  cases o
  · exact (q.capped.mem a).1
  exact (q.capped.mem a).2

lemma gain_heat (a : T.R) {j : ℕ} (hj : j ≤ A.s.K) {r} (hr : 0 ≤ r) :
    stakeW A.s.C j * A.gain o (A.g.o a) (5*j) (5*j+r) ≤ wage T a * r := by
  have eq : ((A.G o).d a).h = side (A.g.d a) o := by cases o <;> rfl
  have mem := q.origin_mem o a
  have heat := q.heat o (A.g.o a) r (eq.symm ▸ mem) hr
  rw [eq, q.capped.zero, sub_zero] at heat
  have dom := (q.hot.raises a o hr _ mem).1
  have cap := q.capped.upper a o dom
  rw [← Real.sqrt_sq dist_nonneg, q.hot.move a _ hr, Grove.mass, q.slots, Real.sqrt_mul
    (sq_nonneg _), Real.sqrt_sq hr,mul_comm r,← mul_assoc] at cap
  exact (Finset.single_le_sum
    (f := fun k => stakeW A.s.C k * A.gain o (A.g.o a) (5*k) (5*k+r))
    (fun _ _ => mul_nonneg (stakeW.pos A.s.cpos _).le (q.gain_nn o _ (le_add_of_nonneg_right hr)))
    (Finset.mem_range.mpr (Nat.lt_add_one_iff.mpr hj))).trans (heat.trans cap)

end Warmup

structure Entree (Y : Sky T) : Prop extends Y.Ready where
  intro p : Warmup (Y.A p)

namespace Entree

variable {Y : Sky T} (e : Entree Y)
include e

lemma running : T.Running := (e.intro 0).toRunning

lemma c_pos : 0 < Y.C := e.w 0 ▸ (Y.A 0).s.cpos

lemma gain (a : T.R) {δ : ℝ} (hδ : 0 < δ) :
    ∃ r : ℝ, 0 ≤ r ∧ ∀ᶠ p in Y.U.f,
      ∀ o s, r ≤ s →
        (Y.A p).gain o ((Y.A p).g.o a) r s ≤ δ*(s-r) := by
  obtain ⟨j,hj⟩ := ((stakeW.tendsto e.c_pos).eventually (eventually_ge_atTop (wage T a / δ))).exists
  refine ⟨5*j, by positivity, ?_⟩
  filter_upwards [e.K.eventually (eventually_ge_atTop j)] with p k o s hs
  have h := (e.intro p).gain_heat o a k (sub_nonneg.mpr hs)
  rw [add_sub_cancel, e.w] at h
  rw [← mul_le_mul_iff_right₀ (stakeW.pos e.c_pos j), ← mul_assoc]
  exact h.trans (mul_le_mul_of_nonneg_right ((div_le_iff₀ hδ).mp hj) (sub_nonneg.mpr hs))

lemma leak (a : T.R) (R) {δ : ℝ} (hδ : 0 < δ) :
    ∃ K : ℕ, ∀ᶠ p in Y.U.f,
      ∀ o x, dist x ((Y.A p).g.o a) ≤ R →
        ∀ j : ℕ, K ≤ j → (Y.A p).leak o x (5*j) ≤ δ := by
  obtain ⟨r,_,g⟩ := e.gain a (half_pos hδ)
  obtain ⟨k,hk⟩ := exists_nat_gt (r + 4*R/δ)
  refine ⟨k, ?_⟩
  filter_upwards [g] with p hp o x hx j hj
  have lo : 4*R/δ < 5*j-r := by
    have : (k : ℝ) ≤ j := by exact_mod_cast hj
    linarith only [this,hk,Nat.cast_nonneg (α := ℝ) k]
  have z : 0 ≤ R := dist_nonneg.trans hx
  have hi : 0 < 5*j-r := lt_of_le_of_lt (by positivity) lo
  rw [← mul_le_mul_iff_left₀ hi]
  refine ((e.intro p).leak_gap o x _ _).trans
    (((e.intro p).gain_compare o x ((Y.A p).g.o a) _ _).trans ?_)
  linarith only [hx,hp o _ (sub_pos.mp hi).le,(div_lt_iff₀ hδ).mp lo]

lemma fades (j : ℕ) : Tendsto (fun p => (Y.A p).s.π j) Y.U.f (𝓝 0) := by
  simp_rw [Stakes.π,e.w, fun p => (e.arena p).temp]
  exact tendsto_const_nhds.div_atTop (e.P.const_mul_atTop e.running.d_pos)

open Finset in
lemma hush (a : T.R) (R) {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ p in Y.U.f, ∀ o x, dist x ((Y.A p).g.o a) ≤ R →
      ∑ j : Fin ((Y.A p).s.K+1), (Y.A p).s.π j.val * (Y.A p).leak o x (5*j.val) ≤ δ := by
  obtain ⟨k,hk⟩ := e.leak a R hδ
  have z : Tendsto (fun p => ∑ j ∈ range k, (Y.A p).s.π j) Y.U.f (𝓝 0) := by
    simpa using tendsto_finsetSum (range k) (fun j _ => e.fades j)
  filter_upwards [hk,z.eventually_le_const (show 0 < δ/4 by positivity),
    e.K.eventually (eventually_ge_atTop k)] with p hp h kp o x hx
  let s := (Y.A p).s
  have i : k ≤ s.K+1 := Nat.le_add_right_of_le kp
  let f (j : ℕ) := s.π j * (Y.A p).leak o x (5*j)
  change ∑ j : Fin (s.K+1), f ↑j ≤ δ
  rw [Fin.sum_univ_eq_sum_range, ← sum_range_add_sum_Ico _ i]
  refine le_trans (add_le_add
    (sum_le_sum (g := fun j => s.π j * 2) (fun j _ =>
      mul_le_mul_of_nonneg_left ((e.intro p).leak_le o x (5*j)) (s.π_pos j).le))
    (sum_le_sum (g := fun j => s.π j * δ) (fun j hj =>
      mul_le_mul_of_nonneg_left (hp o x hx j (mem_Ico.mp hj).1) (s.π_pos j).le))) ?_
  rw [← sum_mul, ← sum_mul]
  have tail : ∑ j ∈ Ico k (s.K+1), s.π j ≤ 1/2 :=
    le_trans (sum_le_sum_of_subset_of_nonneg
      (fun j hj => mem_range.mpr (mem_Ico.mp hj).2) (fun j _ _ => (s.π_pos j).le)) s.π_total
  exact (add_le_add (mul_le_mul_of_nonneg_right h (by norm_num))
    (mul_le_mul_of_nonneg_right tail hδ.le)).trans (by linarith)

end Entree

/-! ## Auxiliary plain verse

Besides the tiny mean leak, we need a high secant of the plain auxiliary
reading, across all ray panels. The gap estimate on an axis-only trial
(no tuned slopes) bounds the discrepancy with the front.
-/

namespace Plain

abbrev gauge (A : Venue T) (o : Bool) (a : T.R) (s : ℝ) : Paint T a A.Face :=
  fun i z => s • stakeTone A (!o) a i z.2

lemma smul_single {Y : Lab finiteKit} {Z : Type} (f : Y → Z) (s t : ℝ) :
    s • Tone.single f t = Tone.single f (s*t) := by
  rw [← smul_one f t, smul_smul, smul_one]

lemma badge {A : Venue T} (v : A.Good) (o : Bool) (a : T.R) {s} (hs : 0 ≤ s) :
    Badge (gauge A o a s) (fun _ _ => s*A.s.d) where
  temp _ := measurable_const
  meas i := (meas_mark v i (fun g => s • A.stake (!o) a i g)).comp measurable_snd
  cap := ⟨_,mul_nonneg hs A.s.dpos.le,fun _ _ => le_rfl⟩
  count _ _ := ⟨mul_nonneg hs A.s.dpos.le,_,front_row ..,smul_single ..⟩

abbrev row (A : Venue T) (o : Bool) (a : T.R) i g (x : T.plus i a) :=
  x.2 + blockRead (B := B) (A.read (!o) i g) x.1.1

section
variable (T : Screen B S) (o : Bool) (a : T.R)

abbrev mic := (knob T (!o) 0).kit n
abbrev pair := Rack.sum a (mic T o)
abbrev joint := Join.plain a (mic T o)

abbrev pack (i) : Gate (T.plus i a).lab (T.reg i (pair T o a)).lab :=
  T.pack i (joint T o a)

end

section

variable (A : Arena T) (o : Bool) (a : T.R)

abbrev pin (r : ℝ) : T.Rep (pair T o a) :=
  fun i => push (pack T o a i) (stakeAt (!o) (seat A (A.g.o a)) r i)

abbrev point (r : ℝ) := A.g.split (joint T o a) (A.g.o a) r

abbrev pipe : Brush T (T.reg · (pair T o a)) :=
  fun i g => Tone.pull (pack T o a i).symm (A.stake (!o) a i g)

abbrev note := Note.axis (pipe A o a)

lemma packed_row i g : Row T i (T.reg i (pair T o a))
    (row A.toVenue o a i g ∘ (pack T o a i).symm) :=
  let j := front_row A.toVenue (!o) a i g
  ⟨fun x y => j.add ((pack T o a i).symm x) ((pack T o a i).symm y),
    j.onto.comp (pack T o a i).symm.surjective⟩

lemma warm : (pipe A o a).Warm (A.s.d^2) :=
  ⟨Entries n, inferInstance, A.s.d, A.s.dpos.le,
   by rw [speed_one T,mul_one], fun i g =>
     ⟨_, (packed_row A o a i g).onto, (packed_row A o a i g).add, rfl⟩⟩

variable {A} (q : Warmup A)
include q

lemma limited : (pipe A o a).Limited A.s.d :=
  ⟨fun i g => ((packed_row A o a i g).hit_cool q.toRunning A.s.dpos.le).good,
    fun i g => ((packed_row A o a i g).hit_cool q.toRunning A.s.dpos.le).speed⟩

lemma sees (r) : A.Sees (point A o a r) (pin A o a r) :=
  q.ins (joint T o a) _ _

lemma value (r b) :
    point A o a r ∈ (side (A.g.d _) b).dom ∧ side (A.g.d _) b (point A o a r) = 0 := by
  obtain ⟨mem,lo⟩ := q.law.ins_good (joint T o a) (ballQ r) b _ (q.origin_mem b a)
  have hi := (q.law.drop_good (joint T o a) b _ mem).2
  rw [q.law.drop_ins] at hi
  exact ⟨mem, (le_antisymm hi lo).trans (q.capped.zero ..)⟩

lemma dist_point (r) : dist (A.g.o _) (point A o a r) = |r| := by
  have z : A.g.split (joint T o a) (A.g.o _) 0 = A.g.o _ := by
    rw [Grove.split, ballQ_zero,q.law.ins_o]
  have m : A.g.mass (mic T o) = 1 := by
    rw [Grove.mass,q.slots,div_eq_inv_mul]
    simpa [speed] using speed_one T
  rw [← Real.sqrt_sq dist_nonneg, ← z, point, q.law.split_dist, m]
  simp [Real.sqrt_sq_eq_abs]

omit q in
lemma J_turn {s : ℝ} (hs : 0 < s) (i : T.I) (x : State (T.E i).X (T.plus i a).lab)
    t z :
    ((T.view o i).ray A.p s).J x (s • t) z =
      s * ((T.view (!o) i).ray A.p (s⁻¹)).J x t z.swap := by
  let J (s : ℝ) := ((T.E i).ray A.p s).J x
  cases o
  · change J s _ _ = s * (s⁻¹ * J (s⁻¹⁻¹) (s⁻¹⁻¹ • t) z.swap.swap)
    rw [inv_inv, Prod.swap_swap, mul_inv_cancel_left₀ hs.ne']
  · change s * J (s⁻¹) (s⁻¹ • s • t) z.swap = _
    rw [inv_smul_smul₀ hs.ne']
    rfl

abbrev raw (A : Arena T) (o : Bool) (a : T.R) r :=
  stakeAt (!o) (seat A (A.g.o a)) r

lemma obs {s : ℝ} (hs : 0 < s) (W : Window A.toVenue)
    (R : Ribbon T.music) i r z :
    s * W.obs (!o) (s⁻¹) (note A o a) i (pin A o a r i) z.swap =
      (face A.toVenue o s R).J (gauge A.toVenue o a s) i (raw A o a r i) z -
      s * (frontBus A (!o)).J (stakeTone A.toVenue (!o) a) i (raw A o a r i) z.2 := by
  have := (q.fb (!o)).cone i
  have l := (q.ray (!o) i A.p _ q.good (inv_pos.mpr hs)).1
  have k := (q.axis (!o) i false A.p q.good).1
  simp only [Window.obs,pipe,pin,mul_sub]

  have h (g) := ((stake_single A.toVenue (!o) a i g).cool q.toRunning).good
  rw [l.J_pull _ _ (h _),k.J_pull _ _ (h _),push_symm_push,
    ← J_turn (A := A) o a hs]
  rfl

end

open scoped ENNReal

section
variable {A : Arena T} (q : Warmup A) (o : Bool) (a : T.R)
  {s : ℝ} (hs : 0 < s) {v : Bool} {t : ℝ} {h : Harvest T.music v t}
  (room : A.toVenue.HasRoom h) (mix : 0 < h.yield)
include q hs room mix

def rayPay (A : Arena T) (o : Bool) (a : T.R) (s : ℝ) (h : Harvest T.music v t) (l r : ℝ) :=
  ∑ j, (face A.toVenue o s (h.core j)).cost (gauge A.toVenue o a s) (raw A o a r) (raw A o a l)

def armPay (A : Arena T) (o : Bool) (a : T.R) (s : ℝ) (l r : ℝ) :=
  s * (frontBus A (!o)).cost (stakeTone A.toVenue (!o) a) (raw A o a r) (raw A o a l)

omit q hs room mix in
private lemma subscale {X Y : Type} [MeasurableSpace X] [MeasurableSpace Y]
    {μ : Measure X} {ν : Measure Y} {π : X → Y}
    {c : ℝ} (c0 : 0 ≤ c) (m : MeasurePreserving π μ (ENNReal.ofReal c • ν))
    {f : Y → ℝ} (i : Integrable f ν) :
    Integrable (fun x => f (π x)) μ ∧
    ∫ x, f (π x) ∂μ = c * ∫ y, f y ∂ν := by
  have j := i.smul_measure (show ENNReal.ofReal c ≠ ⊤ by simp)
  refine ⟨m.integrable_comp_of_integrable j, ?_⟩
  rw [← m.map_eq] at j
  rw [← integral_map m.measurable.aemeasurable j.aestronglyMeasurable, m.map_eq,
    integral_smul_measure,ENNReal.toReal_ofReal c0,smul_eq_mul]

omit q in
private lemma submix (i : T.I) (a' : A.Arm i → ℝ) (d' obs' : A.Face i → ℝ)
    (ia : Integrable a' (A.axisLaw i)) (id : ∀ j, Integrable d' (A.slotLaw h j i))
    (eq : ∀ z, s * obs' z.swap = d' z - s*a' z.2) :
    h.yield * (s * ∫ z, a' z ∂A.axisLaw i) - ∑ j, ∫ z, d' z ∂A.slotLaw h j i ≤
      h.yield * s * ((∫ z in (A.fieldMirror h).event i, |obs' z| ∂legMeasure ..) /
        (logPrime A.p * h.yield)) := by
  let k (z : A.Face i) := s * a' z.2 - d' z
  obtain ⟨ja,ha⟩ : Integrable (fun z => a' z.2) (A.fieldLaw h i) ∧
      (∫ z, a' z.2 ∂A.fieldLaw h i) = _ :=
    subscale mix.le (room.wingLaw i true) ia
  have jd : Integrable d' (A.fieldLaw h i) :=
    integrable_finsetSum_measure.mpr (fun j _ => id j)
  have jk : Integrable k (A.fieldLaw h i) := (ja.const_mul _).sub jd
  have lhs : (∫ z, k z ∂A.fieldLaw h i) = h.yield * (s * ∫ z, a' z ∂A.axisLaw i) -
      ∑ j, ∫ z, d' z ∂A.slotLaw h j i := by
    unfold k
    rw [integral_sub (ja.const_mul _) jd, integral_const_mul, ha, mul_left_comm,Venue.fieldLaw,
      integral_finsetSum_measure (fun j _ => id j)]

  rw [← lhs, mul_comm h.yield, mul_assoc, ← div_div, mul_div_cancel₀ _ mix.ne',
    ← mul_div_assoc, le_div_iff₀ (logPrime_pos _), mul_comm _ (logPrime A.p)]
  obtain ⟨_,e⟩ := subscale (logPrime_pos _).le (room.mirror_law i) jk.abs
  refine le_trans (mul_le_mul_of_nonneg_left ((le_abs_self _).trans (abs_integral_le_integral_abs))
    (logPrime_pos _).le) ?_
  rw [← e, ← integral_const_mul]
  refine le_of_eq (integral_congr_ae (ae_of_all _ fun z => ?_))
  have z' := eq z.swap
  rw [Prod.swap_swap] at z'
  change |k z.swap| = s * |obs' z|
  rw [← abs_of_pos hs, ← abs_mul,z']
  exact abs_sub_comm ..

omit q in
private lemma subyear
    (x : ∀ i, A.Arm i → ℝ) (y z : ∀ i, A.Face i → ℝ) (w : ℝ)
    (ha : T.U.Thick A.axisLaw) (hb : ∀ j, T.U.Thick (A.slotLaw h j))
    (hx : T.U.Tame A.axisLaw x)
    (hy : ∀ j, T.U.Tame (A.slotLaw h j) y)
    (hz : Tendsto (fun i =>
      (∫ p in (A.fieldMirror h).event i, |z i p| ∂legMeasure ..)/(logPrime A.p * h.yield)) T.U.f (𝓝 w))
    (eq : ∀ i p, s * z i p.swap = y i p - s*x i p.2) :
    h.yield * (s * T.U.mean A.axisLaw x) -
      ∑ j, T.U.mean (A.slotLaw h j) y ≤ h.yield * s * w := by
  refine le_of_tendsto_of_tendsto
    ((((hx.tendsto_mean ha).const_mul s).const_mul h.yield).sub
      (tendsto_finsetSum _ (fun j _ => (hy j).tendsto_mean (hb j))))
    (hz.const_mul _) ?_
  filter_upwards [hx.integrable ha,eventually_all.mpr (fun j => (hy j).integrable (hb j))] with i ix iy
  exact submix hs room mix i _ _ _ ix iy (eq i)

lemma ray_pay (l r : ℝ) (eff : A.Effort (!o) (s⁻¹) (A.fieldMirror h) (note A o a) A.s.d) :
    h.yield * armPay A o a s l r - rayPay A o a s h l r ≤
    h.yield * s * A.hears (!o) (s⁻¹) (A.fieldMirror h) (note A o a)
      (point A o a l) (point A o a r) := by
  let b := frontBus A (!o)
  let g := gauge A.toVenue o a s
  have L := q.frontTour (!o) a
  have S := (badge q.toGood o a hs.le).tour q.toRunning
  have B := q.fb (!o)
  have D (j) := q.rayBus o hs (room.fits_core j)
  have sep : Apart T (raw A o a r) (raw A o a l) _ :=
    q.measured.dial_dist (apart_self (seat A (A.g.o a))) (knob T (!o) 0) r l
  let f i l p := ((T.view o i).ray A.p s).J (raw A o a l i) (g i p) p
  let u i l := (A.fieldMirror h).obs (!o) (s⁻¹) (note A o a) i (pin A o a l i)
  refine subyear hs room mix
    (b.strike (stakeTone A.toVenue (!o) a) (raw A o a r) (raw A o a l))
    (fun i p => f i l p - f i r p)
    (fun i p => u i l p - u i r p)
    _ B.thick (fun j => (D j).thick)
    (B.strike L sep) (fun j => (D j).strike S sep)
    (eff.tends _ _ (sees o a q l) (sees o a q r))
    (fun i p => ?_)
  unfold u b Bus.strike
  rw [mul_sub, obs o a q hs _ h.belt, obs o a q hs _ h.belt,mul_sub]
  exact sub_sub_sub_comm _ _ _ _

def allowance (C d r : ℝ) := comboBill C d 0 0 1 1 0 0 |r|

omit hs room mix in
lemma site (big : 1 ≤ A.s.P) (r) :
    let D := ((A.G (!o)).d (pair T o a))
    let x := point A o a r
    x ∈ D.dom ∧
      comboBill (bound n m) T.d 0 0 A.s.P⁻¹ 1 (D.h x) (D.v x) (dist (A.g.o _) x) ≤
        allowance (bound n m) T.d r := by
  intro D x
  have h : D.h = side (A.g.d _) (!o) := by cases o <;> rfl
  have k : D.v = side (A.g.d _) o := by cases o <;> rfl
  have u := value o a q r (!o)
  have v := value o a q r o
  rw [← h] at u
  rw [← k] at v
  refine ⟨⟨u.1,v.1⟩, ?_⟩
  rw [u.2,v.2,dist_point o a q]
  have c : 0 ≤ bound n m := by unfold bound mass; positivity
  have d := q.d_pos
  have ip := inv_pos.mpr A.s.p_pos
  simp only [allowance,comboBill,roughBill,mul_zero]
  gcongr <;> exact inv_le_one_of_one_le₀ big

variable (cap : A.Capital)

omit hs room mix in
include cap in
lemma tap : ∃ J, Tap ((A.G (!o)).d (pair T o a)).h
    (A.edited (!o) (note A o a).edit).h (A.g.o _) A.s.P⁻¹ J T.d := by
  have t := cap.tap_h (u := 1) (!o) (inv_pos.mpr A.s.p_pos) (limited o a q)
  refine ⟨_, {t with lip := fun x y => (t.lip x y).trans (mul_le_mul_of_nonneg_right ?_ dist_nonneg) }⟩
  have u : A.s.vac ≤ 1 := sub_le_self _ (Finset.sum_nonneg (fun j _ => (A.s.π_pos j).le))
  rw [show ((1 : unitInterval) : ℝ) = 1 from rfl, mul_one, mul_comm _ A.s.vac,
    mul_assoc A.s.vac, inv_mul_cancel₀ A.s.p_pos.ne',mul_one,q.temp]
  exact mul_le_of_le_one_left q.d_pos.le u

def err (T : Screen B S) (s l r y : ℝ) :=
  4 * √(s⁻¹ / y) * (allowance (bound n m) T.d l + allowance (bound n m) T.d r)

include cap in
lemma difference (big : 1 ≤ A.s.P) (price : A.toVenue.Prices) (ear : A.Listens) (l r) :
    h.yield * (armPay A o a s l r - s * err T s l r h.yield) ≤ rayPay A o a s h l r := by
  have L : (note A o a).Limited A.s.d := limited o a q
  have eff := ear (!o) L (inv_pos.mpr hs) (room.mirror mix) trivial
  have turn : (A.G (!o)).Capped (bound n m) := by
    cases o
    · exact q.capped.flip
    exact q.capped
  have c : 0 ≤ bound n m := by unfold bound mass; positivity
  have pay : A.Guarantees (!o) (note A o a).edit 0 :=
    ((price.axis (.inl (warm A o a))).2 _ _).pays
  obtain ⟨_,t⟩ := tap q o a cap
  have p := (eff.listens pay (inv_pos.mpr A.s.p_pos) zero_lt_one).paid
    (by positivity) t (cap.tap_v _ one_pos (limited o a q))
    (turn.roof c _ false) (turn.roof c _ true)
  have mass' : (A.fieldMirror h).mass * A.s.P⁻¹ * 1 = h.yield := by
    change logPrime A.p * h.yield * _ * 1 = _
    rw [mul_one,← q.prime,mul_comm _ h.yield,mul_assoc,mul_inv_cancel₀ A.s.p_pos.ne',mul_one]
  rw [mass'] at p

  obtain ⟨ml,x⟩ := site q o a big l
  obtain ⟨mr,y⟩ := site q o a big r
  rw [mul_sub,sub_le_comm,← mul_assoc]
  exact (ray_pay q o a hs room mix l r eff).trans
    (mul_le_mul_of_nonneg_left ((p _ ml _ mr).trans (mul_le_mul_of_nonneg_left
      (add_le_add x y) (by positivity))) (mul_nonneg mix.le hs.le))

end

/-! For larger scores we want total response rather than secant. -/

abbrev spotBeat (A : Arena T) (o : Bool) (s : ℝ) (u : T.Rep a) (r : ℝ) (R : Ribbon T.music)
    (z : (face A.toVenue o s R).Spot) :=
  (face A.toVenue o s R).beat (gauge A.toVenue o a s) z u (knob T (!o) r)

/-- Auxiliary stake meter plain heat at temperature s*d responds almost fully,
on average over panels. -/
def Applauds (A : Arena T) (o : Bool) (a : T.R) (s r : ℝ)
    {v t} (h : Harvest T.music v t) (D δ : ℝ) : Prop :=
  ∀ x : A.g.X a, dist x (A.g.o _) ≤ D → ∀ u, A.Sees x u →
    ∃ f : h.I → ℝ, (∀ j, Pic (spotBeat A o s u r (h.core j)) (f j)) ∧
      h.yield * (s*T.d - δ) ≤ ∑ j, f j

private lemma cheers {A : Arena T} (q : Warmup A) (o : Bool) (a : T.R)
    {s} (hs : 0 < s) {v t} {h : Harvest T.music v t}
    (room : A.toVenue.HasRoom h)
    {l r D δ} (lt : l < r)
    (pay : h.yield * ((r-l)*(s*T.d - δ) + 2*(s*T.d*D)) ≤ rayPay A o a s h l r) :
    Applauds A o a s r h D δ := by
  intro x hx u hu
  let y := A.g.o a
  have sep : Apart T u (seat A y) (dist x y) := by
    apply (q.dist_rep x y).congr_dist
    exact squeeze_zero (fun _ => dist_nonneg) (fun i => by
      rw [Real.dist_eq]
      exact (abs_dist_sub_le ..).trans_eq (dist_comm ..)) hu
  let C := 2 * (s*T.d*D)
  let b j := face A.toVenue o s (h.core j)
  let g := gauge A.toVenue o a s
  have t := badge q.toGood o a hs.le

  have step (j) : ∃ f, Pic (spotBeat A o s u r (h.core j)) f ∧
      (b j).cost g (raw A o a r) (raw A o a l) ≤ (r-l)*f + (h.core j).area*C := by
    have p : (b j).Regular := q.rayBus o hs (room.fits_core j)
    obtain ⟨f,_,pf⟩ := p.beat_total t u (knob T (!o) r)
    refine ⟨f,pf,(p.cost (t.tour q.toRunning)
      (q.measured.dial_dist (apart_self (seat A y)) (knob T (!o) 0) r l)).mono
      ((pf.mul (r-l)).add (p.const C)) (fun z => ?_)⟩
    rw [mul_comm (r-l)]
    refine (t.compare p z sep (knob T (!o) 0) r l).trans (add_le_add le_rfl ?_)
    rw [show (b j).val z (fun _ _ => s*A.s.d) = _ from z.eval_eq tendsto_const_nhds,
      q.temp]
    exact mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left hx (mul_nonneg hs.le q.d_pos.le)) (by norm_num)
  choose f pic h' using step
  refine ⟨_,pic,?_⟩
  replace pay := pay.trans (Finset.sum_le_sum fun j _ => h' j)
  rw [mul_add,Finset.sum_add_distrib,← Finset.sum_mul,← Finset.mul_sum] at pay
  change _ + h.yield * C ≤ _ + h.yield * C at pay
  rw [add_le_add_iff_right, mul_left_comm] at pay
  exact le_of_mul_le_mul_left pay (sub_pos.mpr lt)

lemma applause {Y : Sky T} (e : Entree Y) (o : Bool) (a : T.R)
    {s} (hs : 0 < s) (D) {δ} (hd : 0 < δ) :
    ∃ r L, ∀ {v t} (h : Harvest T.music v t), L ≤ h.yield →
      ∀ᶠ p in Y.U.f, Applauds (Y.A p) o a s r h D δ := by
  have d := e.running.d_pos
  let η := δ/2/(s*T.d)
  have eta : 0 < η := by unfold η; positivity
  have id : s*T.d*η = δ/2 := mul_div_cancel₀ _ (by positivity)
  obtain ⟨l,_,g⟩ := e.gain a eta
  obtain ⟨r,lr,wide⟩ : ∃ r : ℝ, l < r ∧ 2*(s*T.d*D)+s ≤ (r-l)*(δ/2) :=
    ⟨l + max 1 ((2*(s*T.d*D)+s)/(δ/2)), lt_add_of_pos_right _ (by positivity), by
      rw [add_sub_cancel_left]
      exact (div_le_iff₀ (half_pos hd)).mp (le_max_right ..)⟩
  have small : Tendsto (err T s l r) atTop (𝓝 0) := by
    have z := (tendsto_const_nhds.div_atTop (a := s⁻¹) tendsto_id).sqrt
    unfold err
    simpa using ((z.const_mul 4).mul_const
      (allowance (bound n m) T.d l + allowance (bound n m) T.d r))
  obtain ⟨L,hL⟩ := eventually_atTop.mp
    ((eventually_gt_atTop (0:ℝ)).and (small.eventually_le_const zero_lt_one))

  refine ⟨r,L,fun h hh => ?_⟩
  obtain ⟨mix,f⟩ := hL _ hh
  filter_upwards [g,Y.fits e.toStable (some h.belt), e.P.eventually (eventually_ge_atTop 1)] with p hp room big
  have q := e.intro p
  apply cheers q o a hs room lr
  refine le_trans (mul_le_mul_of_nonneg_left ?_ mix.le)
    (difference q o a hs room mix (e.capital p) big (e.prices p) (e.listens p) l r)
  let x := (Y.A p).g.o a
  rw [armPay, show _ = _ from q.front_cost (!o) x x r l,q.temp]
  specialize hp (!o) r lr.le
  unfold Arena.gain at hp
  have hp' := mul_le_mul_of_nonneg_left hp (mul_nonneg hs.le d.le)
  rw [← mul_assoc _ η, id] at hp'
  linarith only [hp', mul_le_mul_of_nonneg_left f hs.le, wide]

end Plain
end OAI.NumberTheory.Langlands.BlochKato.SR.Show
