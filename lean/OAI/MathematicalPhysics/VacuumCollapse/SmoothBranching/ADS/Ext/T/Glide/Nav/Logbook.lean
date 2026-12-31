module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.T.Glide.Nav.Cruise
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.DrawsAt
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.Reads

/-!
# Logbook

Pass into and out of a zoom for the low-order and high-order
estimates of `Horizon`. For low orders we translate between
`Through` (the ticket's standard-size tolerance on a Cartesian
shape) and real jnorms. For high orders these diagnostics have to
agree up to width price, using `ZoomAt`.

No comparison threshold depending on requested high derivative
order is needed.

-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.T.Glide.Nav

set_option autoImplicit false

@[expose] public section
noncomputable section

open scoped Extensions.Matrix

open Set Filter Function Sailor
open scoped Topology ContDiff Matrix Matrix.Norms.Elementwise
open scoped FastInstances FastInstances.Normed FastInstances.Elementwise

sb_fix_matrix

local notation "X" => V 4
local notation "Z" => V 2
local notation "M" => Mat 4 4

open Ultra ZoomCalc
open ZoomCalc.Cart (size)

variable [Zoom]

section Cartesian

variable {A R : Type}
  [AddCommGroup A] [Module K A] [Prices A] [Arcs A] [Cart A]
  [NormedAddCommGroup R] [NormedSpace ℝ R] [Reps A R] [RepsCart A R]
variable {B S : Type}
  [AddCommGroup B] [Module K B] [Prices B] [Arcs B] [Cart B]
  [NormedAddCommGroup S] [NormedSpace ℝ S] [Reps B S] [RepsCart B S]

/- The Cartesian norm matches the sup norm on raw coordinates. -/

variable (A R) in
def Boxed : Prop := ∀ (x : R) {b : ℝ}, 0 ≤ b →
  (‖x‖ ≤ b ↔ ∀ i, |RepsCart.coord (A := A) x i| ≤ b)

lemma Boxed.k : Boxed K ℝ :=
  fun _ _ _ => ⟨fun h _ => h, fun h => h ()⟩

lemma Boxed.prod (a : Boxed A R) (b : Boxed B S) : Boxed (A × B) (R × S) := by
  intro x _ h
  rw [Prod.norm_def, max_le_iff, a _ h, b _ h]
  exact ⟨fun ⟨l, r⟩ => Sum.rec l r,
    fun g => ⟨fun i => g (.inl i), fun i => g (.inr i)⟩⟩

lemma Boxed.pi {ι : Type} [Fintype ι] (a : Boxed A R) : Boxed (ι → A) (ι → R) := by
  intro x _ h
  rw [pi_norm_le_iff_of_nonneg h]
  simp only [a _ h]
  exact ⟨fun f => Sigma.rec f, fun g i j => g ⟨i, j⟩⟩

lemma Boxed.vec {n : ℕ} : Boxed (KV n) (V n) := .pi .k
lemma Boxed.mat {m n : ℕ} : Boxed (KMat m n) (Mat m n) :=
  show Boxed (Fin m → KV n) (Fin m → V n) from .pi .vec
lemma Boxed.aux : Boxed AuxK Aux := .prod .vec .k

private lemma reads_sup {ι : Type} {g : ι → K} {f : Hy (ι → ℝ)} {s : Finset ι} (hs : s.Nonempty)
    (h : ∀ i, Reads (g i) (f i)) : Reads (s.sup' hs g) (s.sup' hs f) := by
  induction hs using Finset.Nonempty.cons_induction with
  | singleton a => simp only [Finset.sup'_singleton]; exact h a
  | cons a s ha hs ih =>
    simp only [Finset.sup'_cons hs]
    exact (h a).max ih

lemma Boxed.size {a : A} {x : Hy R} (b : Boxed A R) (hx : Reads a x) : Reads (size a) ‖x‖ := by
  let := Fintype.ofFinite (Cart.Index A)
  let f (x : R) (i : Option (Cart.Index A)) :=
    i.elim 0 (fun j => |RepsCart.coord (A := A) x j|)
  have e (y : R) : Finset.univ.sup' Finset.univ_nonempty (f y) = ‖y‖ := by
    have hpos : 0 ≤ Finset.univ.sup' Finset.univ_nonempty (f y) :=
      Finset.le_sup' (f y) (Finset.mem_univ none)
    apply le_antisymm _ ((b y hpos).mpr fun j =>
      Finset.le_sup' (f y) (Finset.mem_univ (some j)))
    apply Finset.sup'_le
    rintro (_|j) -
    · exact norm_nonneg _
    · exact (b y (norm_nonneg _)).mp le_rfl j
  have h : Reads (Cart.size a) (Finset.univ.sup' Finset.univ_nonempty (f x)) := by
    apply reads_sup
    rintro (_|j)
    · exact Reads.zero
    · exact (RepsCart.reads_iff.mp hx j).abs
  exact h.congr (.of_forall (e x))

omit [Zoom] in
private lemma by_unit {n : ℕ}
    (L : ContinuousMultilinearMap ℝ (fun _ : Fin n => R) S) {c : ℝ} (hc : 0 ≤ c)
    (h : ∀ v, (∀ i, ‖v i‖ ≤ 1) → ‖L v‖ ≤ c) : ‖L‖ ≤ c := by
  refine ContinuousMultilinearMap.opNorm_le_bound hc fun v => ?_
  let w i := ‖v i‖⁻¹ • v i
  have e : v = fun i => ‖v i‖ • w i := by
    funext i
    by_cases h : v i = 0
    · simp [w, h]
    · exact (smul_inv_smul₀ (norm_ne_zero_iff.mpr h) _).symm
  have hp : 0 ≤ ∏ i, ‖v i‖ := by positivity
  calc
    ‖L v‖ = (∏ i, ‖v i‖) * ‖L w‖ := by
      conv_lhs => rw [e]
      rw [L.map_smul_univ, norm_smul, Real.norm_of_nonneg hp]
    _ ≤ c * ∏ i, ‖v i‖ := by
      rw [mul_comm]
      gcongr
      refine h w (fun i => ?_)
      rw [norm_smul, Real.norm_of_nonneg (by positivity)]
      exact inv_mul_le_one

lemma bounded_reads {x : Hy R} {b : ℝ} (h : Ev (‖x‖ ≤ b)) : ∃ a : A, Reads a x :=
  ((Moderate.const b).of_bound (.of_le (.of_forall (norm_nonneg x)) h)).exists_norm_value

variable [TransferTheory] {f : A → B} {g : Hy (R → S)} {U : Set A}

/-- Through tolerance gives jnorm estimate, with arbitrary small slack. -/
lemma read_through (ba : Boxed A R) (bb : Boxed B S)
    (model : ModelsOn f g U) (tame : TameZ g U) {m : ℕ} {c : K} {d : ℝ}
    (h : Through m c U f) (hd : 0 ≤ d) (hcd : c < K.real d)
    {a : A} {x : Hy R} (ha : NearZ a U) (hx : Reads a x) : Ev (jnorm m g x ≤ d) := by
  simp only [jnorm_le_iff]
  refine (eventually_all_finite (finite_Iic m)).mpr fun j hj => ?_
  suffices he : Ev (∀ w, (∀ i, ‖w i‖ ≤ 1) → ‖iteratedFDeriv ℝ j g x w‖ ≤ d) from
    he.mono fun hw => by_unit _ hd hw
  refine ev_forall.mpr fun w => ev_imp.mpr fun hw => ?_
  obtain ⟨v, hv⟩ := bounded_reads (A := Fin j → A) (x := w)
    (hw.mono fun hw => (pi_norm_le_iff_of_nonneg zero_le_one).mpr hw)
  exact ((bb.size (model.reads_iterZ tame ha hx hv)).ev_lt (.real d)
    ((h a ha.mem j hj v (fun i =>
      (ba.size (hv i)).le .one (hw.mono (· i)))).trans_lt hcd)).mono le_of_lt

lemma write_through (ba : Boxed A R) (bb : Boxed B S)
    (model : ModelsOn f g U) (tame : TameZ g U) {m : ℕ} {d : ℝ} (hd : 0 ≤ d)
    (h : ∀ a ∈ U, NearZ a U ∧ ∀ x : Hy R, Reads a x → Ev (jnorm m g x ≤ d)) :
    Through m (K.real d) U f := by
  intro a ha j hj v hv
  let x : Hy R := rep a
  let w : Hy (Fin j → R) := rep v
  have hw : Reads v w := .rep v
  have hs (i) := ba.size (hw i)
  have k : K.real d * (∏ i, size (v i)) ≤ K.real d :=
    mul_le_of_le_one_right ((Reads.zero).le (.real d) (.of_forall hd))
      (Finset.prod_le_one₀ (fun i _ => Reads.zero.le (hs i) (.of_forall (norm_nonneg _)))
        (fun i _ => hv i))
  obtain ⟨hn, hj'⟩ := h a ha
  refine le_trans ((bb.size (model.reads_iterZ tame hn (.rep a) hw)).le
    ((Reads.real d).mul (Reads.finsetProd (b := fun i => ‖w i‖) (fun i _ => hs i))) ?_) k
  exact (hj' x (.rep a)).mono fun hb =>
    ContinuousMultilinearMap.le_of_opNorm_le (jnorm_le_iff.mp hb j hj) _

lemma model_ext (tame : TameZ g U) : ModelsOn (shadowExt g : A → B) g U := by
  have h := tame.models_shadowZ (B := B)
  exact h.congr (fun a ha => (readExt_eq (h ha (.rep a))).symm)

omit [TransferTheory] in
lemma near_lt {a : A} {k : A → K} {c : K}
    (h : LiftsOn k univ) (h' : k a < c) : NearZ a {x | k x < c} := by
  refine h.tendsto (.univ (x := a)) (show Iio c ∈ nhdsZ (k a) from ?_)
  have hp := sub_pos.mpr h'
  obtain ⟨p, hp'⟩ := exists_exact hp.ne'
  refine ⟨p, fun _ hy => (sub_lt_sub_iff_right (k a)).mp ?_⟩
  exact (le_abs_self _).trans_lt (((mem_disc.mp hy).abs_lt hp'.low).trans_eq (abs_of_pos hp))

omit [TransferTheory] in
lemma Boxed.near {a : A} {c : K} (h : Boxed A R) (h' : Cart.size a < c) :
    NearZ a {x | Cart.size x < c} :=
  near_lt ⟨fun x => ‖x‖, fun _ _ _ hx => h.size hx⟩ h'

end Cartesian

section Power

omit [Zoom] in
lemma fixed_order {n : Hy ℕ} {m : ℕ} (h : Ev (n ≤ m)) : ∃ i : ℕ, Ev (n = i) := by
  induction m with
  | zero => exact ⟨0, h.mono Nat.eq_zero_of_le_zero⟩
  | succ m ih =>
    rcases ev_or.mp (h.mono (·.eq_or_lt)) with h|h
    · exact ⟨_, h⟩
    · exact ih (h.mono Nat.le_of_lt_succ)

lemma step_pow [UIdx] (a) (n : ℕ) : stepR a ^ n = stepR (n*a) := by
  induction n with
  | zero => simp
  | succ n ih => rw [Nat.cast_succ, add_mul, one_mul, stepR_add, ← ih, pow_succ]

lemma step_one {a} (ha : a ≤ 0) : Ev (1 ≤ stepR a) := by
  rcases ha.eq_or_lt with rfl|ha
  · simp only [stepR_zero]; exact .of_forall le_rfl
  simpa only [stepR_zero] using (stepR_lt ha).mono le_of_lt

variable {R S : Type} [NormedAddCommGroup R] [NormedSpace ℝ R]
  [NormedAddCommGroup S] [NormedSpace ℝ S]
  {g : Hy (R → S)} {x : Hy R} {w : ℝ}

lemma rate_zoom (hw : 0 ≤ w)
    (h : ∀ n : ℕ, Ev (ContDiffAt ℝ n g x) ∧
      ‖iteratedFDeriv ℝ n g x‖ ≲[thin] stepR (0 - n*w))
    (h' : ‖fderiv ℝ g x‖ ≲[thin] 1) (m : ℕ) :
    ZoomAt thin m (stepR (-(2*w))) g x := by
  have hrate (n : ℕ) : ‖iteratedFDeriv ℝ n g x‖ ≲[thin] stepR (-(2*w)) ^ (n-1) := by
    match n with
    | 0 => simpa using (h 0).2
    | 1 => simpa only [norm_iteratedFDeriv_one, Nat.sub_self, pow_zero]
    | k+2 =>
      simp only [step_pow, Nat.reduceSubDiff]
      refine (h _).2.trans (stepR_thin_iff.mpr ?_)
      push_cast
      linarith only [mul_nonneg k.cast_nonneg hw]
  refine ZoomAt.of_iter (h m).1 ?_ (fun j hj => ?_)
  · simpa using (h 0).2
  obtain ⟨n, hn⟩ := fixed_order (hj.mono (·.2))
  refine .trans (.of_ev_eq (hn.mono (fun h => by rw [h]))) ((hrate n).trans (.of_ev_eq ?_))
  filter_upwards [hn, step_one (a := -(2*w)) (neg_nonpos.mpr (by positivity))] with _ h hp
  rw [h, max_eq_right hp]

lemma zoom_rate (hw : 0 ≤ w) (n : ℕ) (h : ZoomAt thin n (stepR (-w)) g x) :
    Ev (ContDiffAt ℝ n g x) ∧ ‖iteratedFDeriv ℝ n g x‖ ≲[thin] stepR (0 - n*w) := by
  have hj := (h.jet' (step_one (neg_nonpos.mpr hw)) (.of_forall le_rfl)).iter (.of_forall le_rfl)
  simp only [step_pow] at hj
  refine ⟨h.cd, hj.trans (stepR_thin_iff.mpr ?_)⟩
  rw [zero_sub, mul_neg, neg_le_neg_iff]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.sub_le ..) hw

end Power

namespace Cruise

variable {c : Cruise}

lemma near_zone {a : AuxK × KV 2} (ha : a ∈ c.h.zone) : NearZ a c.h.zone := by
  obtain ⟨⟨x, hx, h₁⟩, ⟨y, hy, h₂⟩⟩ := ha
  refine ⟨0, fun b hb => ?_⟩
  have h := (mem_disc.mp hb).shadows.add (h₁.pair h₂)
  rw [sub_add_cancel, zero_add] at h
  exact ⟨⟨_, hx, h.fst⟩, ⟨_, hy, h.snd⟩⟩

lemma near_inner {a : KV 2} (ha : a ∈ c.h.inner) : NearZ a c.h.inner := by
  obtain ⟨x, hx, h⟩ := ha
  refine ⟨0, fun b hb => ⟨x, hx, ?_⟩⟩
  simpa using (mem_disc.mp hb).shadows.add h

lemma zone_of_shore {x : Hy (Aux × Z)} (hx : Ev (x ∈ c.shore)) :
    ∃ a ∈ c.h.zone, Reads a x := by
  have hc : IsCompact c.shore := by
    have e : c.shore = Metric.closedBall 0 c.h.b ×ˢ c.h.box := by
      ext; simp [shore]
    rw [e]; exact (isCompact_closedBall ..).prod c.hh.compact
  obtain ⟨b, hb⟩ := hc.exists_bound_of_continuousOn continuousOn_id
  obtain ⟨a, ha⟩ := bounded_reads (A := AuxK × KV 2) (x := x)
    (hx.mono fun h => hb _ h)
  obtain ⟨_, ⟨hb, hm⟩, hs⟩ := ha.exists_shadow_mem hc hx
  exact ⟨_, ⟨⟨_, hb, hs.fst⟩, ⟨_, hm, hs.snd⟩⟩, ha⟩

lemma model_rate (c : Cruise) : RateZ (uncurry c.h.model) c.h.zone 0 0 := by
  rintro a ⟨⟨y, hy, h₁⟩, ⟨z, hz, h₂⟩⟩ x hx n
  have ht := (h₁.pair h₂).tendsto hx
  have hle : (n : ℕ∞ω) ≤ ∞ := WithTop.coe_le_coe.mpr le_top
  have h := model_smooth (p := (y, z)) c.hh hy hz
  simp only [mul_zero, sub_zero, stepR_zero]
  refine ⟨ht.eventually ((h.of_le hle).eventually (by simp)), ?_⟩
  let b := ‖iteratedFDeriv ℝ n (uncurry c.h.model) (y, z)‖ + 1
  have hv := (h.continuousAt_iteratedFDeriv hle).norm.tendsto.comp ht
  exact .trans (.of_le (.of_forall (norm_nonneg _)) (hv.eventually (ge_mem_nhds (lt_add_one _))))
    (.const b)

namespace Horizon

def liner (H : Horizon c) : Cruiser where
  run := c.roll
  δ := H.δ / 2
  r := H.r
  C := H.τ⁻¹

end Horizon

/-- A ticket validated for this cruise. -/
structure Trip (c : Cruise) where
  H : c.Horizon
  w : ℝ
  μ : Hy Sea
  ticket : Ticket H.liner c.h c.m w μ

namespace Trip
variable (t : Trip c)

abbrev liner := t.H.liner

section

variable [TransferTheory]

lemma calm : Ev (c.Calm t.H.δ t.μ) := by
  let Δ : Hy (Aux × Z → M) := uncurry t.μ - uncurry c.h.model
  have h : ModelsOn (shadowExt (uncurry t.μ) - c.h.target) Δ c.h.zone :=
    fun _ ha _ hx => (model_ext (B := KMat 4 4) t.ticket.rate.tame ha hx).sub
      (model_ext c.model_rate.tame ha hx)
  have he : Ev (∀ p ∈ c.shore,
      ContDiffAt ℝ ((c.m+100 : ℕ) : ℕ∞ω) (uncurry t.μ) p ∧
      jnorm (c.m+100) Δ p ≤ t.H.δ) := by
    refine ev_forall.mpr fun y => ev_imp.mpr fun hy => ?_
    obtain ⟨a, ha, hx⟩ := zone_of_shore hy
    exact (t.ticket.rate ha hx _).1.and
      (read_through (.prod .aux .vec) .mat h (t.ticket.rate.tame.sub c.model_rate.tame)
        t.ticket.close t.H.δ_pos.le (K.real_strictMono (half_lt_self t.H.δ_pos)) (near_zone ha) hx)
  exact (t.ticket.even.and he).mono fun h => ⟨h.1, fun p hp => (h.2 p hp).1, fun p hp => (h.2 p hp).2⟩

end

def watch : Eye Sea :=
  ⟨t.μ, thin, stepR (-(2*t.w)), step_one (neg_nonpos.mpr
    (mul_nonneg (by norm_num) t.ticket.nonneg))⟩

lemma viewing [TransferTheory] : c.eye.viewing t.watch := by
  intro y hy n
  change ZoomAt thin n ((stepR (-(2*t.w))) ^ (2^0 : ℕ)) (uncurry t.μ) y
  simp only [pow_zero, pow_one]
  obtain ⟨a, ha, hx⟩ := zone_of_shore hy
  have hb : ‖fderiv ℝ (uncurry c.h.model) y‖ ≲[thin] 1 := by
    simpa using c.model_rate.first ha hx
  refine rate_zoom t.ticket.nonneg (t.ticket.rate ha hx)
    (.trans (.of_le (.of_forall (norm_nonneg _)) ?_) ((Budget.Bound.const t.H.δ).add hb)) _
  filter_upwards [t.calm, hy] with i h hy
  have hu := (h.cd y hy).differentiableAt (by simp)
  have hv := (model_smooth (p := y) c.hh hy.1 hy.2).differentiableAt (by simp)
  have hd := (fderiv_le_jnorm (by omega)).trans (h.close y hy)
  rw [fderiv_sub hu hv] at hd
  exact (norm_le_norm_sub_add _ _).trans (add_le_add_left hd _)

abbrev In (p n : K) := t.liner.Window c.h p n

lemma center {p n} (hp : t.In p n) : t.In p 0 :=
  ⟨hp.1, (abs_zero.trans (map_zero K.real).symm).trans_lt (K.real_strictMono t.H.r_pos)⟩

lemma near_strip {z} (hz : z ∈ t.liner.strip c.h) : NearZ z (t.liner.strip c.h) :=
  (near_lt (k := fun z : KV 3 => |z 0 - K.real c.h.p|) (.abs (.sub (.apply .id 0) (.const _))) hz.1).inter
    (near_lt (k := fun z : KV 3 => |z 1|) (.abs (.apply .id 1)) hz.2)

lemma near {z} (hz : z ∈ t.liner.out c.h) : NearZ z (t.liner.out c.h) :=
  (Boxed.aux.near hz.1).prod (t.near_strip hz.2)

lemma located {a : Aux} {p n : ℝ} (ha : ‖a‖ < t.H.r)
    (hp : |p - c.h.p| < t.H.r) (hn : |n| < t.H.r) :
    dist ((a, p), n) c.berth < t.H.r := by
  rw [berth, home, Prod.dist_eq, Prod.dist_eq]
  exact max_lt (max_lt (by simpa) hp) (by simpa)

lemma param {a : AuxK} {x : Hy Aux} (ha : t.liner.Small a) (hx : Reads a x) :
    Ev (‖x‖ < t.H.r) :=
  (Boxed.aux.size hx).ev_lt (.real _) ha

lemma aux {a : AuxK} (ha : t.liner.Small a) : a ∈ c.h.aux := by
  obtain ⟨x, hx, h⟩ := (Reads.rep a).exists_shadow_mem (isCompact_closedBall 0 c.h.b)
    ((t.param ha (.rep a)).mono fun h => by
      simpa using (h.trans t.H.small).le)
  exact ⟨x, by simpa using hx, h⟩

lemma location {a : AuxK} {x : Hy Aux} (ha : t.liner.Small a) (hx : Reads a x)
    {p n : K} {u v : Hy ℝ} (hp : t.In p n) (hu : Reads p u) (hv : Reads n v) :
    Ev (dist ((x, u), v) c.berth < t.H.r) := by
  filter_upwards [t.param ha hx,
    (hu.sub (.real _)).abs.ev_lt (.real _) hp.1, hv.abs.ev_lt (.real _) hp.2] with _ h g f
  exact t.located h g f

lemma enters {z} (hz : z ∈ t.liner.out c.h) {y : Hy Logbook} (hy : Reads z y) :
    Ev (dist (cmd y) c.berth < t.H.r) :=
  t.location hz.1 hy.fst hz.2 (hy.snd 0) (hy.snd 1)

variable [TransferTheory]

lemma chart {x : Hy Deck} (hx : Ev (dist x c.berth < t.H.r)) :
    Ev (c.Chart t.H.τ t.μ x) :=
  (t.calm.and hx).mono fun h => t.H.chart _ _ h.1 h.2

lemma rate (f) : RateZ (c.page f t.μ) (t.liner.out c.h) 0 (10^10 * t.w) := by
  have hw := t.ticket.nonneg
  refine RateZ.weaken (r := 32*t.w) ?_ le_rfl (by gcongr; norm_num)
  intro z hz y hy n
  have hi : ZoomAt thin n (stepR (-(2*t.w)) ^ 16) (c.page f t.μ) y :=
    t.H.high f t.watch t.viewing t.calm y (t.enters hz hy) n
  simp only [step_pow, show (↑(16:ℕ) : ℝ) * -(2*t.w) = -(32*t.w) by push_cast; ring] at hi
  exact zoom_rate (by positivity) n hi

lemma low (f) : Through c.m (K.real t.liner.C) (t.liner.out c.h) (shadowExt (c.page f t.μ) : _ → K) := by
  refine write_through (.prod .aux .vec) .k (model_ext (t.rate f).tame) (t.rate f).tame
    (inv_nonneg.mpr t.H.τ_pos.le) (fun z hz => ⟨t.near hz, fun y hy => ?_⟩)
  refine (t.chart (t.enters hz hy)).mono fun hc => ?_
  have h := (hc.low (tick y)).bound f
  rw [eta] at h
  change _ ≤ t.H.τ⁻¹
  rwa [← one_div, le_div_iff₀' t.H.τ_pos]

lemma periodic : Ev (∀ a : Aux, ‖a‖ < t.H.r →
    ∀ p n : ℝ, |p - c.h.p| < t.H.r → |n| < t.H.r →
      (c.roll (t.μ a)).Loops p n (2*Real.pi) ∧
      (c.roll (t.μ a)).Reversible p n) := by
  refine t.calm.mono fun h a ha p n hp hn => ?_
  have hf := (t.H.chart t.μ _ h (t.located ha hp hn)).reg.self_of_nhds
  exact ⟨hf.loops n, hf.reversible n⟩

end Trip

structure Rider (c : Cruise) where
  t : Trip c
  a : AuxK
  x : Hy Aux
  small : t.liner.Small a
  rep : Reads a x
  r : Roll K
  g : Sheet K
  fields (f) : ModelsOn (r.val f) ((c.roll (t.μ x)).val f) (t.liner.strip c.h)
  metric : ModelsOn g (t.μ x) c.h.inner

namespace Rider

variable (d : Rider c)

abbrev sea : Hy (Sheet ℝ) := d.t.μ d.x
abbrev here : Hy (ℝ → Current) := fun p => ⟨d.sea, p⟩
abbrev In := d.t.In

variable [TransferTheory]

lemma draw_field (f) {z} (hz : z ∈ d.t.liner.strip c.h) :
    DrawsAt (d.r.val f) ((c.roll d.sea).val f) z := by
  have h (y : KV 3) : DrawsAt (fun z => (d.a, z)) (fun z => (d.x, z)) y :=
    (DrawsAt.const d.rep).pair .id
  have ht := (d.t.rate f).tame.comp
    (tameZ_of_drawsAt (U := d.t.liner.strip c.h) (fun y _ => h y))
    (modelsOn_of_drawsAt (fun y _ => h y)) (fun _ hy => ⟨d.small, hy⟩)
  unfold page at ht
  exact (d.fields f).drawsAt ht (d.t.near_strip hz)

omit [TransferTheory] in
lemma draw_met {z} (hz : z ∈ c.h.inner) :
    DrawsAt d.g d.sea z := by
  have h (y : KV 2) : DrawsAt (fun z => (d.a, z)) (fun z => (d.x, z)) y :=
    (DrawsAt.const d.rep).pair .id
  refine d.metric.drawsAt (d.t.ticket.rate.tame.comp
    (tameZ_of_drawsAt (fun y _ => h y)) (modelsOn_of_drawsAt (fun y _ => h y)) ?_) (near_inner hz)
  rintro _ ⟨w, hw, hs⟩
  exact ⟨d.t.aux d.small, _, interior_subset hw, hs⟩

/-- A rider's observation, with raw representatives. -/
structure Point (d : Rider c) where
  p : K
  n : K
  ok : d.In p n
  s : K
  u : Hy ℝ
  v : Hy ℝ
  b : Hy ℝ
  hu : Reads p u
  hv : Reads n v
  hb : Reads s b

def point {p n} (hp : d.In p n) (s : K) : d.Point :=
  ⟨p, n, hp, s, _, _, _, .rep _, .rep _, .rep _⟩

namespace Point

variable {d} (q : d.Point)

abbrev loc : Hy Current := d.here q.u

def mid : d.Point := { q with n := 0, ok := d.t.center q.ok, v := 0, hv := Reads.zero }
def atClock {s : K} {b : Hy ℝ} (h : Reads s b) : d.Point := { q with s, b, hb := h }
def start : d.Point := q.atClock Reads.zero

lemma chart : Ev (c.Chart d.t.H.τ d.t.μ ((d.x, q.u), q.v)) :=
  d.t.chart (d.t.location d.small d.rep q.ok q.hu q.hv)

lemma free : Ev (c.Freeboard d.t.H.τ q.loc q.v q.b) :=
  q.chart.mono fun h => h.free q.b

lemma profile : Ev (c.Profile q.loc) :=
  q.chart.mono fun h => h.reg.self_of_nhds

end Point
end Rider
end Cruise

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.T.Glide.Nav
