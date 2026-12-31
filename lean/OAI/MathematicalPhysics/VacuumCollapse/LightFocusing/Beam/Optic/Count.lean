module

public import OAI.MathematicalPhysics.VacuumCollapse.LightFocusing.Beam.Optic.StudyView

/-!
# Counting conjugate points

Provider of `CountAPI`.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.LightFocusing.Beam.Optic.Count

open scoped Extensions.Matrix

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false
sb_fix_matrix

noncomputable section
open SmoothBranching
section
open SmoothBranching.Extensions

open _root_.Set _root_.Filter SmoothBranching.Ultra SmoothBranching.Stat
open scoped Topology _root_.Matrix Matrix.Norms.Elementwise
open scoped SmoothBranching.FastInstances SmoothBranching.FastInstances.Normed SmoothBranching.FastInstances.Elementwise

/-! ## Crossing geometry -/

/-- Lagrangian identity. -/
def Lag (A B : Screen) : Prop := (Aᵀ * B).IsSymm

namespace Lag
variable {A B : Screen}

lemma eq (h : Lag A B) : Aᵀ * B = Bᵀ * A :=
  h.symm.trans (by rw [Matrix.transpose_mul, Matrix.transpose_transpose])

lemma dot (h : Lag A B) (u v : V 2) :
    (A *ᵥ u) ⬝ᵥ (B *ᵥ v) = (B *ᵥ u) ⬝ᵥ (A *ᵥ v) := by
  rw [← Matrix.vecMul_transpose _ u, ← Matrix.vecMul_transpose _ u,
    ← Matrix.dotProduct_mulVec, ← Matrix.dotProduct_mulVec,
    Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, h.eq]

lemma shift (h : Lag A B) {S : Screen} (hS : S.IsSymm) : Lag A (B + S * A) := by
  rw [Lag, mul_add]
  exact Matrix.IsSymm.add h (by
    rw [Matrix.IsSymm, Matrix.transpose_mul, Matrix.transpose_mul, hS.eq,
      Matrix.transpose_transpose, mul_assoc])

lemma add (h : Lag A B) (c : ℝ) : Lag A (B + c • A) := by
  simpa only [Matrix.smul_mul, one_mul] using h.shift (Matrix.isSymm_one.smul c)

lemma scale (h : Lag A B) (c : ℝ) : Lag A (c • B) := by
  rw [Lag, Matrix.mul_smul]
  exact Matrix.IsSymm.smul h c

lemma ratio (h : Lag A B) (hn : B.det ≠ 0) : (A * B⁻¹).IsSymm := by
  have e := Matrix.mul_nonsing_inv B (isUnit_iff_ne_zero.mpr hn)
  rw [Matrix.IsSymm, Matrix.transpose_mul, ← mul_one (B⁻¹ᵀ * Aᵀ), ← e,
    ← mul_assoc, mul_assoc B⁻¹ᵀ Aᵀ B, h.eq, ← mul_assoc _ Bᵀ, ← Matrix.transpose_mul,
    e, Matrix.transpose_one, one_mul]

/-- One can graph over velocity after shifting by c times position:
if this fails, the positions of shifted-velocity-kernel witnesses at all c
form an infinite orthogonal family. -/
lemma complement (h : Lag A B)
    (rank : ∀ v, A *ᵥ v = 0 → B *ᵥ v = 0 → v = 0) :
    ∃ c : ℝ, (B + c • A).det ≠ 0 := by
  by_contra! bad
  choose v ne vert using fun c => Matrix.exists_mulVec_eq_zero_iff.mpr (bad c)
  let x c := A *ᵥ v c
  have hop c : B *ᵥ v c = - (c • x c) := by
    simpa only [Matrix.add_mulVec, Matrix.smul_mulVec, add_eq_zero_iff_eq_neg] using vert c
  let dual c : Module.Dual ℝ (V 2) := (x c ⬝ᵥ x c)⁻¹ • dotProductBilin ℝ ℝ (x c)
  refine Infinite.not_finite (LinearIndependent.of_pairwise_dual_eq_zero_one x dual ?_ ?_).finite
  · intro c d hcd
    have e := h.dot (v c) (v d)
    rw [hop, hop, dotProduct_neg, neg_dotProduct, dotProduct_smul, smul_dotProduct,
      neg_inj, smul_eq_mul, smul_eq_mul] at e
    have hz : x c ⬝ᵥ x d = 0 :=
      by_contradiction fun nz => hcd (mul_right_cancel₀ nz e.symm)
    exact mul_eq_zero_of_right _ hz
  · intro c
    have nz : x c ≠ 0 := fun z => ne _ <| rank _ z (by rw [hop, z, smul_zero, neg_zero])
    exact inv_mul_cancel₀ (dotProduct_self_eq_zero.not.mpr nz)

end Lag

/-! ## Explicit eigenvalue tracks -/

def disc (Z : Screen) := √((Z 0 0 - Z 1 1) ^ 2 + (2 * Z 0 1) ^ 2)
def track (low : Bool) (Z : Screen) :=
  (Z 0 0 + Z 1 1 + (if low then -disc Z else disc Z)) / 2

lemma disc_sq (Z : Screen) : disc Z ^ 2 = (Z 0 0 - Z 1 1) ^ 2 + (2 * Z 0 1) ^ 2 :=
  Real.sq_sqrt (by positivity)

lemma track_cont (low) : Continuous (track low) := by
  cases low <;> unfold track disc <;> simp only [Bool.false_eq_true, ↓reduceIte] <;> fun_prop

variable {Z : Screen}

lemma track_poly (hz : Z.IsSymm) (x : ℝ) :
    (Z - x • (1 : Screen)).det = (track true Z - x) * (track false Z - x) := by
  simp only [Matrix.det_fin_two, Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply,
    zero_ne_one, one_ne_zero, ↓reduceIte, smul_eq_mul, mul_one, mul_zero, sub_zero]
  rw [hz.apply 0 1]
  simp only [track, Bool.false_eq_true, ↓reduceIte]
  linear_combination disc_sq Z / 4

lemma tracks_or (hz : Z.IsSymm) :
    track true Z = 0 ∨ track false Z = 0 ↔ Z.det = 0 := by
  rw [← mul_eq_zero]
  simp only [show Z.det = track true Z * track false Z from by simpa using track_poly hz 0]

lemma tracks_and (hz : Z.IsSymm) :
    track true Z = 0 ∧ track false Z = 0 ↔ Z = 0 := by
  refine ⟨?_, fun h => by simp [h, track, disc]⟩
  rintro ⟨a, b⟩
  simp only [track, Bool.false_eq_true, ↓reduceIte] at a b
  have d : disc Z = 0 := by linear_combination b - a
  have e := disc_sq Z
  rw [d, sq, zero_mul] at e
  obtain ⟨s, t⟩ := add_eq_zero_iff_of_nonneg (sq_nonneg _) (sq_nonneg _) |>.mp e.symm
  rw [sq_eq_zero_iff] at s t
  have z : Z 0 1 = 0 := by linear_combination t / 2
  ext i j
  rw [Matrix.zero_apply]
  have cases2 : ∀ k : Fin 2, k = 0 ∨ k = 1 := by decide
  rcases cases2 i with rfl | rfl <;> rcases cases2 j with rfl | rfl
  · linear_combination (a + b + s) / 2
  · exact z
  · exact (hz.apply 0 1).trans z
  · linear_combination (a + b - s) / 2

lemma unit_vec {A B : Screen} (h : Lag A B) (n : B.det ≠ 0) (low) :
    ∃ v, ‖v‖ = 1 ∧ A *ᵥ v = track low (A * B⁻¹) • (B *ᵥ v) := by
  let x := track low (A * B⁻¹)
  have ez : (A - x • B).det = 0 := by
    have e : (A * B⁻¹ - x • (1 : Screen)).det = 0 := by
      rw [track_poly (h.ratio n)]
      cases low <;> simp [x]
    have f := Matrix.det_mul (A * B⁻¹ - x • (1 : Screen)) B
    rwa [e, zero_mul, sub_mul, Matrix.smul_mul, one_mul, mul_assoc,
      Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr n), mul_one] at f
  obtain ⟨v, nv, ve⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr ez
  refine ⟨‖v‖⁻¹ • v, norm_smul_inv_norm nv, ?_⟩
  rw [← sub_eq_zero, ← Matrix.smul_mulVec, ← Matrix.sub_mulVec, Matrix.mulVec_smul]
  rw [ve, smul_zero]

/-- Lagrangian graph chart `(A, B)`, over the vertical (so `B` is
invertible), with positive unit crossing. -/
structure Chart (A B : ℝ → Screen) (s : Set ℝ) : Prop where
  lag : ∀ t ∈ s, Lag (A t) (B t)
  cont : ContinuousOn B s
  ne : ∀ t ∈ s, (B t).det ≠ 0
  rate : ∀ t ∈ s, ∃ C, HasDerivWithinAt A C s t ∧
    ∀ v, A t *ᵥ v = 0 → C *ᵥ v = B t *ᵥ v

namespace Chart
open SmoothBranching.Ultra.Extensions
variable {A B : ℝ → Screen} {s : Set ℝ} (h : Chart A B s) {x : ℝ}
  (low : Bool)

def signal (A B : ℝ → Screen) (low : Bool) :=
  fun t => track low (A t * (B t)⁻¹)

include h

lemma continuous : ContinuousOn (signal A B low) s := by
  intro x hx
  obtain ⟨_, r, _⟩ := h.rate x hx
  exact (track_cont low).continuousAt.comp_continuousWithinAt
    (r.continuousWithinAt.mul ((h.cont x hx).matrix_inv (h.ne x hx)))

/-- Unit upward derivative of the corresponding track at a crossing
(also for both tracks at double crossings). No regularity of eigenvectors
required: pass a unit vector to a limit and pair against its limiting
vertical image, which annihilates the horizontal plane components at x.
-/
lemma crosses (hx : x ∈ s) (hz : signal A B low x = 0) :
    HasDerivWithinAt (signal A B low) 1 s x := by
  rw [hasDerivWithinAt_iff_tendsto_slope, tendsto_iff_near]
  intro y hy
  have hn := hy.mono (nhdsWithin_mono _ sdiff_subset)
  have hm : Ev (y ∈ s) := hn.mem self_mem_nhdsWithin
  obtain ⟨C, r, cr⟩ := h.rate x hx
  have he : Ev (∃ v, ‖v‖ = 1 ∧ A y *ᵥ v = signal A B low y • (B y *ᵥ v)) :=
    hm.mono fun m => unit_vec (h.lag _ m) (h.ne _ m) low
  obtain ⟨v, hv⟩ := ev_exists.mp he
  obtain ⟨u, hu, near⟩ := (isCompact_sphere (0 : V 2) 1).exists_near
    (hv.left.mono fun e => by simpa using e)
  let w := B x *ᵥ u
  have wn : w ⬝ᵥ w ≠ 0 := dotProduct_self_eq_zero.not.mpr fun e =>
    h.ne x hx (Matrix.exists_mulVec_eq_zero_iff.mp ⟨u, by rintro rfl; simp at hu, e⟩)
  have b : Near (𝓝 w) (B y *ᵥ v) :=
    (hn.map (h.cont x hx)).tendsto.matrix_mulVec near.tendsto
  have e := ((hn.map (h.continuous low x hx)).smul b).congr (hv.right.mono fun e => e.symm)
  rw [hz, zero_smul] at e
  have vert : A x *ᵥ u = 0 :=
    Near.unique ((hn.map r.continuousWithinAt).tendsto.matrix_mulVec near.tendsto) e
  have annihilate v : w ⬝ᵥ (A x *ᵥ v) = 0 := by
    rw [← (h.lag x hx).dot u v, vert, zero_dotProduct]
  have d : Near (𝓝 (w ⬝ᵥ w)) (w ⬝ᵥ (B y *ᵥ v)) :=
    tendsto_const_nhds.dotProduct b.tendsto
  have s0 := hy.map (hasDerivWithinAt_iff_tendsto_slope.mp r)
  have n : Near (𝓝 (w ⬝ᵥ (C *ᵥ u))) (w ⬝ᵥ (slope A x y *ᵥ v)) :=
    tendsto_const_nhds.dotProduct (s0.tendsto.matrix_mulVec near.tendsto)
  rw [cr u vert] at n
  rw [← div_self wn]
  refine (n.div d wn).congr ?_
  filter_upwards [hv.right, d.ev_ne (.const _) wn] with i e non
  rw [div_eq_iff non, slope_def_module, slope_def_module, hz, sub_zero, Matrix.smul_mulVec,
    Matrix.sub_mulVec, dotProduct_smul, dotProduct_sub, annihilate, sub_zero, e, dotProduct_smul,
    smul_eq_mul, smul_eq_mul, smul_eq_mul, mul_assoc]

lemma or (hx : x ∈ s) :
    signal A B true x = 0 ∨ signal A B false x = 0 ↔ (A x).det = 0 := by
  rw [signal, signal, tracks_or ((h.lag x hx).ratio (h.ne x hx)), Matrix.det_mul, mul_eq_zero,
    Matrix.det_nonsing_inv, Ring.inverse_eq_inv, inv_eq_zero, or_iff_left (h.ne x hx)]

lemma and (hx : x ∈ s) :
    signal A B true x = 0 ∧ signal A B false x = 0 ↔ A x = 0 := by
  rw [signal, signal, tracks_and ((h.lag x hx).ratio (h.ne x hx))]
  refine ⟨fun e => ?_, fun e => by rw [e, zero_mul]⟩
  rw [← mul_one (A x), ← Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr (h.ne x hx)),
    ← mul_assoc, e, zero_mul]

end Chart

/-! ## Scalar crossings -/

/-- Continuous, with derivative 1 at every zero.
A zero forces positivity throughout the interval to the right,
negativity to the left. -/
structure Rising (s : Set ℝ) (f : ℝ → ℝ) : Prop where
  cont : ContinuousOn f s
  zero : ∀ x ∈ s, f x = 0 → HasDerivWithinAt f 1 s x

namespace Rising
variable {s : Set ℝ} {f : ℝ → ℝ} (h : Rising s f) {a b : ℝ}
include h

lemma slope {x} (hx : x ∈ s) (hz : f x = 0) {I : Set ℝ} (m : (s \ {x}) ∈ 𝓝[I] x) :
    ∀ᶠ y in 𝓝[I] x, 0 < f y / (y - x) := by
  have e := (hasDerivWithinAt_iff_tendsto_slope.mp (h.zero x hx hz)) (Ioi_mem_nhds zero_lt_one)
  filter_upwards [(nhdsWithin_le_of_mem m) e] with y hy
  simpa only [mem_preimage, mem_Ioi, slope_def_field, hz, sub_zero] using hy

lemma positive (lt : a < b) (sub : Icc a b ⊆ s) (ha : 0 ≤ f a) : 0 < f b := by
  have c := (h.cont.mono sub).preimage_isClosed_of_isClosed isClosed_Icc (isClosed_Ici (a := 0))
  rw [inter_comm] at c
  have forward : Icc a b ⊆ f ⁻¹' Ici 0 := by
    refine c.Icc_subset_of_forall_mem_nhdsGT_of_Icc_subset ha fun x hx pos => ?_
    have hx' := sub (Ico_subset_Icc_self hx)
    have m : s \ {x} ∈ 𝓝[>] x :=
      mem_of_superset (Ioc_mem_nhdsGT hx.2) fun _ hy => ⟨sub ⟨hx.1.trans hy.1.le, hy.2⟩, hy.1.ne'⟩
    have hx0 : 0 ≤ f x := pos (right_mem_Icc.mpr hx.1)
    rcases hx0.eq_or_lt with e | e
    · filter_upwards [h.slope hx' e.symm m, self_mem_nhdsWithin] with y hp hy
      exact ((div_pos_iff_of_pos_right (sub_pos.mpr hy)).mp hp).le
    · exact nhdsWithin_le_of_mem (mem_of_superset m sdiff_subset) (h.cont x hx' (Ici_mem_nhds e))
  have rb := right_mem_Icc.mpr lt.le
  refine lt_of_le_of_ne (forward rb) fun e => ?_
  have m : s \ {b} ∈ 𝓝[<] b :=
    mem_of_superset (Ico_mem_nhdsLT lt) fun _ hy => ⟨sub ⟨hy.1, hy.2.le⟩, hy.2.ne⟩
  obtain ⟨x, hx, hxx⟩ := ((h.slope (sub rb) e.symm m).and (Ico_mem_nhdsLT lt)).exists
  exact hx.not_ge (div_nonpos_of_nonneg_of_nonpos (forward (Ico_subset_Icc_self hxx))
    (sub_nonpos.mpr hxx.2.le))

lemma unique (hs : s.OrdConnected) : {x ∈ s | f x = 0}.Subsingleton := by
  have bad {x y} (hx : x ∈ s) (hy : y ∈ s) (ex : f x = 0) (ey : f y = 0) (lt : x < y) :=
    (h.positive lt (hs.out hx hy) ex.ge).ne' ey
  rintro x ⟨hx, ex⟩ y ⟨hy, ey⟩
  exact le_antisymm (not_lt.mp (bad hy hx ey ex)) (not_lt.mp (bad hx hy ex ey))

lemma spans (hs : s.OrdConnected) (ha : a ∈ s) (hb : b ∈ s)
    {x} (hx : x ∈ Icc a b) (hz : f x = 0) :
    f a ≤ 0 ∧ 0 ≤ f b := by
  have m := hs.out ha hb hx
  constructor
  · rcases hx.1.eq_or_lt with rfl | lt
    · exact hz.le
    · exact le_of_not_ge fun k => (h.positive lt (hs.out ha m) k).ne' hz
  · rcases hx.2.eq_or_lt with e | lt
    · rw [← e]; exact hz.ge
    · exact (h.positive lt (hs.out m hb) hz.ge).le

omit h
lemma count (h : Rising (uIcc a b) f) :
    {x ∈ uIcc a b | f x = 0}.ncard = if f a * f b ≤ 0 then 1 else 0 := by
  have hs : (uIcc a b).OrdConnected := ordConnected_Icc
  split
  next e =>
    have hm : 0 ∈ uIcc (f a) (f b) :=
      mem_uIcc.mpr ((mul_nonpos_iff.mp e).symm.imp id And.symm)
    obtain ⟨x, hx, hz⟩ := intermediate_value_uIcc h.cont hm
    rw [(h.unique hs).eq_singleton_of_mem ⟨hx, hz⟩, ncard_singleton]
  next e =>
    suffices emp : {x ∈ uIcc a b | f x = 0} = ∅ by rw [emp, ncard_empty]
    apply eq_empty_iff_forall_notMem.mpr
    rintro x ⟨hx, hz⟩
    apply e
    rw [mul_nonpos_iff]
    rcases mem_uIcc.mp hx with ab | ba
    · exact Or.inr (h.spans hs left_mem_uIcc right_mem_uIcc ab hz)
    · exact Or.inl (h.spans hs right_mem_uIcc left_mem_uIcc ba hz).symm

end Rising

/-! ## Counting in one chart -/

namespace Chart
variable {A B : ℝ → Screen} {s : Set ℝ} (h : Chart A B s)
include h

def hits (A B : ℝ → Screen) (s : Set ℝ) (low : Bool) :=
  {x ∈ s | signal A B low x = 0}

lemma rises (low : Bool) : Rising s (signal A B low) :=
  ⟨h.continuous low, fun _ hx hz => h.crosses low hx hz⟩

lemma hits_fin (hs : s.OrdConnected) (low : Bool) : (hits A B s low).Finite :=
  ((h.rises low).unique hs).finite

lemma hit_union :
    zeros A s = hits A B s true ∪ hits A B s false := by
  ext x
  simp only [zeros, hits, mem_ofPred_eq, mem_union, ← and_or_left]
  exact and_congr_right fun hx => (h.or hx).symm

lemma hit_inter :
    {x ∈ s | A x = 0} = hits A B s true ∩ hits A B s false := by
  ext x
  simp only [hits, mem_ofPred_eq, mem_inter_iff]
  constructor
  · rintro ⟨m, z⟩
    exact ⟨⟨m, ((h.and m).mpr z).1⟩, m, ((h.and m).mpr z).2⟩
  · rintro ⟨⟨m, b⟩, _, c⟩
    exact ⟨m, (h.and m).mp ⟨b, c⟩⟩

lemma fin (hs : s.OrdConnected) : (zeros A s).Finite :=
  h.hit_union ▸ (h.hits_fin hs true).union (h.hits_fin hs false)

lemma signal_ne {x} (m : x ∈ s) (n : (A x).det ≠ 0) (low) :
    signal A B low x ≠ 0 := by
  have e := not_or.mp ((h.or m).not.mpr n)
  cases low
  · exact e.2
  · exact e.1

omit h

def bit (A B : ℝ → Screen) (a b : ℝ) (low : Bool) : ℕ :=
  if signal A B low a * signal A B low b ≤ 0 then 1 else 0

/-- Count in one chart by endpoint signs, endpoints themselves allowed
as zeros. -/
lemma formula {a b} (h : Chart A B (uIcc a b)) :
    count A (uIcc a b) = bit A B a b true + bit A B a b false := by
  rw [count, h.hit_union, h.hit_inter,
    ncard_union_add_ncard_inter _ _ (h.hits_fin ordConnected_Icc _) (h.hits_fin ordConnected_Icc _)]
  exact congrArg₂ _ (h.rises true).count (h.rises false).count

variable {X Y : Hy (ℝ → Screen)}

structure Endpoint (A B : ℝ → Screen) (a : ℝ) (X Y : Hy (ℝ → Screen)) (x : Hy ℝ) : Prop where
  ne : (A a).det ≠ 0
  pos : Near (𝓝 (A a)) (X x)
  vel : Near (𝓝 (B a)) (Y x)

include h in
lemma near {a} (m : a ∈ s) {x : Hy ℝ} (e : Endpoint A B a X Y x) (low) :
    Near (𝓝 (signal A B low a)) (signal X Y low x) :=
  (e.pos.mul (show Near (𝓝 (B a)⁻¹) (Y x)⁻¹ from
    e.vel.tendsto.matrix_inv (h.ne a m))).map_nhds (track_cont low).continuousAt

/-- Persistence of the count from only endpoint comparison between charts,
provided reference endpoints aren't crossings. -/
lemma stable {a b} {x y : Hy ℝ} (h : Chart A B (uIcc a b))
    (l : Endpoint A B a X Y x) (r : Endpoint A B b X Y y)
    (hyp : Ev (Chart X Y (uIcc x y))) :
    Ev (count X (uIcc x y) = count A (uIcc a b)) := by
  have compare low : Ev (bit X Y x y low = bit A B a b low) := by
    have n := (h.near left_mem_uIcc l low).mul (h.near right_mem_uIcc r low)
    rcases lt_or_gt_of_ne (mul_ne_zero (h.signal_ne left_mem_uIcc l.ne low)
      (h.signal_ne right_mem_uIcc r.ne low)) with e | e
    · exact (n.ev_lt (.const _) e).mono fun d => (ite_eq_left d.le).trans (ite_eq_left e.le).symm
    · exact ((Near.const _).ev_lt n e).mono fun d => (ite_eq_right d.not_ge).trans (ite_eq_right e.not_ge).symm
  filter_upwards [hyp, compare true, compare false] with i ch t f
  rw [h.formula, ch.formula, t, f]

end Chart

/-! ## Subdivision -/

/-- Prove an interval property locally; in gluing we can avoid
any finite set of cuts. -/
lemma patching (P : ℝ → ℝ → Prop) {O : Set ℝ} (ho : O.Finite)
    (small : ∀ p ∈ band, ∃ V ∈ 𝓝[band] p,
      ∀ a b, uIcc a b ⊆ band ∩ V → P a b)
    (join : ∀ {a b}, a ∈ band → b ∈ band → ∀ {c}, a < c → c < b → c ∉ O →
      P a c → P c b → P a b)
    {a b} (hab : a ≤ b) (ha : a ∈ band) (hb : b ∈ band) : P a b := by
  choose V nh good using small
  obtain ⟨r, hr, cover⟩ := Metric.uniformity_basis_dist.lebesgue_number_lemma_nhdsWithin'
    isCompact_Icc nh
  have short {a b} (ha : a ∈ band) (hb : b ∈ band) (ab : a ≤ b) (h : b - a < r) : P a b := by
    obtain ⟨⟨p, m⟩, sub⟩ := cover a ha
    refine good p m _ _ (fun x hx => ?_)
    have xm := ordConnected_Icc.uIcc_subset ha hb hx
    rw [uIcc_of_le ab] at hx
    refine ⟨xm, sub ⟨?_, xm⟩⟩
    show dist a x < r
    rw [dist_comm, Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hx.1)]
    exact lt_of_le_of_lt (sub_le_sub_right hx.2 a) h
  obtain ⟨n, hn⟩ := exists_nat_gt ((b - a) / (r / 2))
  rw [div_lt_iff₀ (half_pos hr)] at hn
  induction n generalizing a with
  | zero => exact short ha hb hab (by simpa using lt_trans hn (by simpa using hr))
  | succ n ih =>
    rcases lt_or_ge (b - a) r with lt | far
    · exact short ha hb hab lt
    obtain ⟨c, ⟨l, u⟩, ok⟩ :=
      (Ioo_infinite (show a + r / 2 < a + r by linarith only [hr])).exists_notMem_finite ho
    have ac : a < c := lt_trans (lt_add_of_pos_right _ (half_pos hr)) l
    have cb : c < b := lt_of_lt_of_le u (by linarith only [far])
    have hc := ordConnected_Icc.out ha hb ⟨ac.le, cb.le⟩
    rw [Nat.cast_succ] at hn
    exact join ha hb ac cb ok
      (short ha hc ac.le (by linarith only [u]))
      (ih cb.le hc (by linarith only [l, hn]))

section
variable {a b c : ℝ}

lemma glue_set (ac : a ≤ c) (cb : c ≤ b) (P : ℝ → Prop) :
    {x ∈ uIcc a b | P x} = {x ∈ uIcc a c | P x} ∪ {x ∈ uIcc c b | P x} := by
  rw [uIcc_of_le ac, uIcc_of_le cb, uIcc_of_le (ac.trans cb), ← Icc_union_Icc_eq_Icc ac cb]
  ext; simp only [mem_ofPred_eq, mem_union, or_and_right]

lemma glue_ncard (ac : a ≤ c) (cb : c ≤ b) {P : ℝ → Prop} (pc : ¬ P c)
    (hf : {x ∈ band | P x}.Finite) (ha : a ∈ band) (hb : b ∈ band) :
    {x ∈ uIcc a b | P x}.ncard =
      {x ∈ uIcc a c | P x}.ncard + {x ∈ uIcc c b | P x}.ncard := by
  rw [glue_set ac cb]
  have hc := ordConnected_Icc.out ha hb ⟨ac, cb⟩
  have f {u v} (p : u ∈ band) (q : v ∈ band) : {x ∈ uIcc u v | P x}.Finite :=
    hf.subset fun _ h => ⟨ordConnected_Icc.uIcc_subset p q h.1, h.2⟩
  refine ncard_union_eq (disjoint_left.mpr ?_) (f ha hc) (f hc hb)
  rw [uIcc_of_le ac, uIcc_of_le cb]
  rintro x ⟨xa, px⟩ ⟨xb, _⟩
  exact pc (le_antisymm xa.2 xb.1 ▸ px)

lemma glue_count {D : ℝ → Screen} (ha : a ∈ band) (hb : b ∈ band)
    (ac : a ≤ c) (cb : c ≤ b) (nz : (D c).det ≠ 0) (hf : (zeros D band).Finite) :
    count D (uIcc a b) = count D (uIcc a c) + count D (uIcc c b) := by
  have dd {x} (h : D x = 0) : (D x).det = 0 := by rw [h, Matrix.det_zero]
  have s := glue_ncard ac cb (P := fun x => (D x).det = 0) nz hf ha hb
  have d := glue_ncard ac cb (P := fun x => D x = 0) (fun h => nz (dd h))
    (hf.subset fun _ h => ⟨h.1, dd h.2⟩) ha hb
  unfold count zeros
  rw [s, d, add_add_add_comm]

end

/-! ## Charts for actual pencils -/

variable {Y : Mfd 3} [Pack Y] {g : MetricField Y} {x : StateOn Y} {u : Pencil Y}

/-- Corrected slice momentum. Used also with S = 0. -/
def velocity (u : Pencil Y) (S : ℝ → Screen) (t : ℝ) :=
  tick (u.r t) • (u.P t + S t * u.D t)

def shift (u : Pencil Y) (S : ℝ → Screen) (c t : ℝ) :=
  velocity u S t + c • u.D t

/-- Good points for the coefficient and shift. -/
structure Fits (u : Pencil Y) (S : ℝ → Screen) (c t : ℝ) : Prop where
  mem : t ∈ band
  cont : ContinuousWithinAt S band t
  sym : (S t).IsSymm
  ne : (shift u S c t).det ≠ 0

section
variable (hg : OnStage g) (h : Shoots g x u) {S : ℝ → Screen} {t : ℝ}
include hg h

lemma cont (m : t ∈ band) (hc : ContinuousWithinAt S band t) (c : ℝ) :
    ContinuousWithinAt (shift u S c) band t :=
  (((h.ray.tick_cont hg) t m).smul ((h.jacobi.dp.cont t m).add
    (hc.mul (h.jacobi.dx.cont t m)))).add ((h.jacobi.dx.cont t m).const_smul c)

variable [CurvatureAPI]

lemma lag (m : t ∈ band) (hs : (S t).IsSymm) :
    Lag (u.D t) (velocity u S t) :=
  (Lag.shift (h.lagrangian hg m) hs).scale _

lemma chart {s : Set ℝ} {c} (hs : ∀ t ∈ s, Fits u S c t) :
    Chart u.D (shift u S c) s := by
  have sub : s ⊆ band := fun _ m => (hs _ m).mem
  refine ⟨fun t m => (lag hg h (sub m) (hs t m).sym).add c,
    fun t m => (cont hg h (sub m) (hs t m).cont c).mono sub,
    fun t m => (hs t m).ne, fun t m => ⟨_, (h.jacobi.dx t (sub m)).mono sub, ?_⟩⟩
  intro v e
  simp [shift, velocity, Matrix.add_mulVec, Matrix.smul_mulVec, ← Matrix.mulVec_mulVec, e]

lemma base (m : t ∈ band) :
    ∃ c, ∀ᶠ r in 𝓝[band] t, Fits u 0 c r := by
  have s := lag hg h m (S := 0) Matrix.isSymm_zero
  have rank {v} (d : u.D t *ᵥ v = 0) (p : velocity u 0 t *ᵥ v = 0) : v = 0 := by
    refine h.rank hg m v d ?_
    rw [velocity, Pi.zero_apply, zero_mul, add_zero, Matrix.smul_mulVec] at p
    exact (smul_eq_zero.mp p).resolve_left (h.ray.tick_ne hg m)
  obtain ⟨c, n⟩ := s.complement fun _ => rank
  have h0 : ContinuousWithinAt (fun _ : ℝ => (0 : Screen)) band t := continuousWithinAt_const
  have near : ∀ᶠ r in 𝓝[band] t, (shift u 0 c r).det ≠ 0 :=
    (cont hg h m h0 c).matrix_det.eventually_ne n
  refine ⟨c, ?_⟩
  filter_upwards [self_mem_nhdsWithin, near] with r mr nr
  exact ⟨mr, continuousWithinAt_const, Matrix.isSymm_zero, nr⟩

lemma finite : (zeros u.D band).Finite := by
  rw [show band = uIcc 0 1 from (uIcc_of_le zero_le_one).symm]
  refine patching (fun a b => (zeros u.D (uIcc a b)).Finite) finite_empty ?_ ?_
    zero_le_one (left_mem_Icc.mpr zero_le_one) (right_mem_Icc.mpr zero_le_one)
  · intro p m
    obtain ⟨c, w⟩ := base hg h m
    exact ⟨{r | Fits u 0 c r}, w, fun _ _ sub =>
      (chart hg h fun _ mr => (sub mr).2).fin ordConnected_Icc⟩
  · intro a b _ _ c ac cb _ f g
    rw [zeros, glue_set ac.le cb.le]
    exact f.union g

end

/-! ## Stability -/

variable [Freq] [TrackAPI] [FollowAPI] {W : World Y} (R : Study W)
variable {i : Disk Y} {p : ℝ} {t : Hy ℝ}

abbrev baseShift (c) := shift R.u 0 c

abbrev trialShift (i : Disk Y) (c : ℝ) : Hy (ℝ → Screen) :=
  shift R.v (R.coef i) c

lemma converges (v : R.Visible i p) (w : When p t) (c) :
    Near (𝓝 (baseShift R c p)) (trialShift R i c t) := by
  unfold baseShift
  rw [shift, velocity, Pi.zero_apply, zero_mul, add_zero]
  exact ((R.tick_test w).smul (R.follows.P v w)).add ((Near.const c).smul (R.follows.D w))

/-- Stable count on a given reference interval. -/
def good (p q : ℝ) :=
  ∀ ⦃s t : Hy ℝ⦄, When p s → When q t → R.u.det p ≠ 0 → R.u.det q ≠ 0 →
    Ev (count R.v.D (uIcc s t) = count R.u.D (uIcc p q))

variable [CurvatureAPI]

lemma local_chart {p q c} (h : ∀ r ∈ uIcc p q, R.Visible i r ∧ Fits R.u 0 c r) :
    good R p q := by
  intro s t ws wt np nq
  have ref : Chart R.u.D (baseShift R c) (uIcc p q) :=
    chart W.background R.refRay fun r mr => (h r mr).2
  refine ref.stable (Y := trialShift R i c)
    ⟨np, R.follows.D ws, converges R (h p left_mem_uIcc).1 ws c⟩
    ⟨nq, R.follows.D wt, converges R (h q right_mem_uIcc).1 wt c⟩ ?_
  suffices f : Ev (∀ z ∈ uIcc s t, Fits R.v (R.coef i) c z) by
    filter_upwards [W.actual, R.test, f] with j g k b
    exact chart g k b
  refine Leg.every (I := ⟨s, t⟩) fun z mz => ?_
  obtain ⟨r, m, w⟩ := ws.between wt mz
  obtain ⟨v, f⟩ := h r m
  have n := (converges R v w c).tendsto.matrix_det.eventually_ne f.ne
  filter_upwards [w.active, v.coef_good w, n] with j b e ne
  exact ⟨b, e.1.continuousWithinAt, e.2.1, ne⟩

lemma ordered {p q} (mp : p ∈ band) (mq : q ∈ band) (le : p ≤ q) : good R p q := by
  have fin := finite W.background R.refRay
  refine patching _ fin ?_ ?_ le mp mq
  · intro r m
    obtain ⟨i, v⟩ := R.visible_exists m
    obtain ⟨c, f⟩ := base W.background R.refRay m
    exact ⟨{z | R.Visible i z ∧ Fits R.u 0 c z}, (v.nhds m).and f,
      fun _ _ sub => local_chart R fun _ mem => (sub mem).2⟩
  · intro a b ma mb c ac cb ok l r s t ws wt na nb
    have mc := ordConnected_Icc.out ma mb ⟨ac.le, cb.le⟩
    have nc : R.u.det c ≠ 0 := fun e => ok ⟨mc, e⟩
    have wc := When.const mc
    have g := glue_count ma mb ac.le cb.le nc fin
    filter_upwards [ws.active, wt.active, ws.near.ev_lt (.const c) ac,
      (Near.const c).ev_lt wt.near cb, R.det_nz wc nc,
      l ws wc na nc, r wc wt nc nb, W.actual, R.test] with j ms mt sc ct ne l' r' hg h
    rw [glue_count ms mt sc.le ct.le ne (finite hg h), g, l', r']

lemma counts : R.Counts := by
  intro p q s t ws wt np nq
  rcases le_total p q with l | l
  · exact ordered R ws.mem wt.mem l ws wt np nq
  · filter_upwards [ordered R wt.mem ws.mem l wt ws nq np] with j e
    rwa [uIcc_comm s t, uIcc_comm p q]

end

public section

theorem provider [CurvatureAPI] [TrackAPI] [FollowAPI] : CountAPI where
  finite g h := finite g h
  counts R := counts R

scoped[OAI.MathematicalPhysics.VacuumCollapse.LightFocusing.Beam.Assembly] attribute [instance] LightFocusing.Beam.Optic.Count.provider

end
end

end OAI.MathematicalPhysics.VacuumCollapse.LightFocusing.Beam.Optic.Count
