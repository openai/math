module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.T.Det.Flat.Flat
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseFixedPrice
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.EE.Field

import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseArcMean
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseZPrice
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.KArith

/-!
# The Weyl coordinate pair at the equator

ADS. On a meridian disc centered at the
equator in circular vacuum, put the area first and take its harmonic
conjugate as second coordinate. We are in a regime where this change
is close to a homothety.

Near an equatorial crossing, in addition to putting in this meridian pair
(`Flat.pair`), we straighten the connection and allow linear rescalings.
The resulting charts are `Flat.lens`; metrics `Flat.glass`.
By the Weyl equations it is then enough to transmit equatorial shape
jets and the value of the base scale; cf. `Booth.screen` in
the `Match` language.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.T.Det.Flat

set_option autoImplicit false

@[expose] public section
noncomputable section
open scoped KArith

section

open ZoomCalc Cal Ell Ell.Orbit Matrix
open Round.Frame (slope)

variable [Request] [Design] [Block]

lemma slope_exact : ExactPrice 0 slope :=
  (Shadows.real _).exactPrice (by positivity)

lemma slope_pos : 0 < slope := (Shadows.real _).pos (by positivity)

section
variable {A : Type} [AddCommGroup A] [Module K A] [Prices A] [Arcs A]

/-- Nearly uniform slope, possibly very large offset. -/
structure Rise (f : A → A) (a : A) (w e : ℝ) : Prop where
  pos : 0 < e
  hol : Hol f (disc w a)
  derivative {b} : b ∈ disc w a → ∀ {v}, Price 0 v →
    Price e (difZ f b v - slope • v)

def settle (f : A → A) (x b : A) := b + slope⁻¹ • (x - f b)

def reverse (f : A → A) (a : A) (w : ℝ) (x : A) :=
  fixedZ (settle f x) (disc w a)

variable [Cart A] [ArcTheory] {f : A → A} {a b c x y : A} {w e p : ℝ}

namespace Rise

lemma price (h : Rise f a w e)
    (hb : b ∈ disc w a) (hc : c ∈ disc w a) (d : Price p (b - c)) :
    Price (e + p) (f b - f c - slope • (b - c)) := by
  rw [smul_sub, sub_sub_sub_comm]
  apply (h.hol.sub ((Hol.const slope).smul Hol.id)).price_sub_of_difZ _ hb hc d
  intro u hu v hv
  rw [(((h.hol.at_disc hu).hasDifZ v).sub
    ((HasDifZ.const slope).smul' HasDifZ.id)).difZ]
  simpa using h.derivative hu hv

lemma price_map (h : Rise f a w e)
    (hb : b ∈ disc w a) (hc : c ∈ disc w a) (d : Price p (b - c)) :
    Price p (f b - f c) := by
  zprice [h.price hb hc d, d, h.pos, slope_exact]

lemma maps (h : Rise f a w e) : Set.MapsTo f (disc w a) (disc w (f a)) := by
  intro b hb
  obtain ⟨p, hp, d⟩ := mem_disc.mp hb
  exact ⟨p, hp, h.price_map hb mem_disc_self d⟩

lemma basin (h : Rise f a w e) (hx : x ∈ disc w (f a)) :
    BasinZ (settle f x) (disc w a) := by
  apply BasinZ.of_disc _ h.pos
  · exact add_mem_disc (by zprice [slope_exact, mem_disc.mp hx])
  · intro b hb c hc p d
    have eq : settle f x b - settle f x c =
        -(slope⁻¹ • (f b - f c - slope • (b - c))) := by
      unfold settle
      rw [smul_sub _ (f b - f c), inv_smul_smul₀ slope_pos.ne']
      simp only [smul_sub]
      abel
    rw [eq]
    zprice [slope_exact, h.price hb hc d]

lemma mem (h : Rise f a w e) (hx : x ∈ disc w (f a)) :
    reverse f a w x ∈ disc w a :=
  (h.basin hx).mem

lemma right (h : Rise f a w e) (hx : x ∈ disc w (f a)) :
    f (reverse f a w x) = x := by
  have g := (h.basin hx).fixed
  rw [settle, add_eq_left, smul_eq_zero] at g
  exact (sub_eq_zero.mp (g.resolve_left (inv_ne_zero slope_pos.ne'))).symm

lemma left (h : Rise f a w e) (hb : b ∈ disc w a) :
    reverse f a w (f b) = b :=
  (h.basin (h.maps hb)).eq hb (by simp [settle])

lemma price_inverse (h : Rise f a w e) (hx : x ∈ disc w (f a))
    (hb : b ∈ disc w a) (d : Price p (x - f b)) : Price p (reverse f a w x - b) := by
  apply ((h.basin hx).price_fixed_iff hb).mpr
  rw [settle, add_sub_cancel_left]; zprice [d, slope_exact]

lemma price_sub (h : Rise f a w e) (hx : x ∈ disc w (f a)) (hy : y ∈ disc w (f a))
    (d : Price p (x - y)) :
    Price p (reverse f a w x - reverse f a w y) :=
  h.price_inverse hx (h.mem hy) (by rwa [h.right hy])

lemma hol_family {I : Type} [Arcs I] {U : Set I} {g : I → A → A} {u : I → A}
    (h : ∀ i ∈ U, Rise (g i) a w e) (d : ∀ i ∈ U, u i ∈ disc w (g i a))
    (hg : Hol (fun z => g z.1 z.2) (U ×ˢ disc w a)) (hu : Hol u U) :
    Hol (fun i => reverse (g i) a w (u i)) U :=
  hol_fixedZ_prod (fun i hi => (h i hi).basin (d i hi))
    (Hol.id.snd.add ((Hol.const _).smul
      ((hu.comp Hol.id.fst (fun _ hz => hz.1)).sub hg)))

lemma hol_reverse (h : Rise f a w e) :
    Hol (reverse f a w) (disc w (f a)) :=
  hol_family (fun _ _ => h) (fun _ hx => hx)
    (h.hol.comp Hol.id.snd (fun _ hz => hz.2)) Hol.id

end Rise
end

def pair (E : Profile) (x y : KV 2) :=
  vec2 (weight E y) (height E x y)

def cross (E : Profile) (x : KV 2) := vec2 (weight E x) 0

lemma pair_self (E : Profile) (x) : pair E x x = cross E x := by
  rw [pair, height, potential_self]; rfl

def compass (m : Meter) : KMat 2 2 :=
  Matrix.of (vec2 (flux m) (star m))

def equator (p : K) : KV 2 := vec2 p 0

variable [ArcTheory] [ElemTheory] {w e p : ℝ} {E : Profile} {x y : KV 2}

namespace Box

lemma flux_close (h : Box E x w e) (hy : y ∈ disc w x) :
    Price e (flux (dataAt E y) - vec2 slope 0) := by
  simpa [flux_eq] using flux_fair.price_sub (h.pure _ hy).close (h.near _ hy)

lemma star_close (h : Box E x w e) (hy : y ∈ disc w x) :
    Price e (star (dataAt E y) - vec2 0 slope) := by
  simpa [star_eq] using star_fair.price_sub (h.pure _ hy).close (h.near _ hy)

lemma compass_close (h : Box E x w e) (hy : y ∈ disc w x) :
    Price e (compass (dataAt E y) - slope • (1 : KMat 2 2)) := by
  have eq : slope • (1 : KMat 2 2) =
      Matrix.of (vec2 (vec2 slope 0) (vec2 0 slope)) := by
    ext i j; fin_cases i <;> fin_cases j <;> simp
  rw [eq]
  refine price_matrix_iff.mpr (Fin.forall_fin_two.mpr ⟨?_, ?_⟩)
  · exact fun j => (h.flux_close hy).apply j
  · exact fun j => (h.star_close hy).apply j

lemma hol_weight (h : Box E x w e) : Hol (weight E) (disc w x) :=
  area_fair.hol.comp h.hol fun _ hy => (h.pure _ hy).fst

variable [ZoomTheory]

lemma weight_diff (h : Box E x w e) (hy : y ∈ disc w x) (v) :
    HasDifZ (weight E) y v (flux (dataAt E y) ⬝ᵥ v) := by
  have g := h.hol_weight.at_disc hy
  exact (g.hasDifZ v).congr_value (by
    rw [difZ_eq_sum_D g]
    simp only [(h.pure _ hy).flux, smul_eq_mul, dotProduct, mul_comm])

omit [ArcTheory] [ElemTheory] [ZoomTheory] in
lemma equator_mem {a b} (d : b ∈ disc w a) :
    equator b ∈ disc w (equator a) :=
  high_pi_iff.mpr (Fin.forall_fin_two.mpr ⟨mem_disc.mp d,
    show High w (0 - (0 : K)) from by simp⟩)

lemma line {a : K} (h : Box E (equator a) w e) :
    Rise (fun b => weight E (equator b)) a w e := by
  have u : Hol equator (disc w a) :=
    hol_pi_iff.mpr (Fin.forall_fin_two.mpr ⟨Hol.id, Hol.const _⟩)
  refine ⟨h.pos, h.hol_weight.comp u (fun _ => equator_mem), ?_⟩
  intro b hb v hv
  have k : HasDifZ equator b v (equator v) :=
    hasDifZ_pi_iff.mpr (Fin.forall_fin_two.mpr ⟨.id, .const _⟩)
  rw [(k.comp (h.hol_weight.at_disc (equator_mem hb))).difZ,
    (h.weight_diff (equator_mem hb) _).difZ]
  simp only [dotProduct, equator, Fin.sum_univ_two, vec2_zero, vec2_one, mul_zero, add_zero,
    smul_eq_mul]
  rw [← sub_mul]
  exact (((h.flux_close (equator_mem hb)).apply 0).mul hv).mono (by karith)

variable [IntegrationTheory] [OrbitTheory]

lemma pair_diff (h : Box E x w e) (hy : y ∈ disc w x) (v) :
    HasDifZ (pair E x) y v (compass (dataAt E y) *ᵥ v) := by
  have f := h.height_spec.1.at_disc hy
  refine hasDifZ_pi_iff.mpr (Fin.forall_fin_two.mpr
    ⟨h.weight_diff hy v, (f.hasDifZ v).congr_value ?_⟩)
  change _ = star (dataAt E y) ⬝ᵥ v
  rw [difZ_eq_sum_D f]
  simp only [h.height_spec.2 y hy, smul_eq_mul, dotProduct, mul_comm]

lemma rise (h : Box E x w e) : Rise (pair E x) x w e := by
  refine ⟨h.pos, hol_pi_iff.mpr (Fin.forall_fin_two.mpr
    ⟨h.hol_weight, h.height_spec.1⟩), ?_⟩
  intro y hy v hv
  rw [(h.pair_diff hy _).difZ]
  simpa only [sub_mulVec, smul_mulVec, one_mulVec, add_zero]
    using (h.compass_close hy).mulVec hv

end Box
end

section

open ZoomCalc Cal Ell Ell.Orbit Matrix
open Round.Frame (slope)

variable [Request] [Design] [Block]

def reflect : KMat 2 2 := diagonal (vec2 1 (-1))

def turn (x : KV 2) := reflect *ᵥ x

lemma turn_eq (x : KV 2) : turn x = Mer.swap x := by
  apply ext2 <;> rw [turn, reflect, mulVec_diagonal]
  · exact one_mul _
  · exact neg_one_mul _

lemma square_reflect : reflect * reflect = (1 : KMat 2 2) := by
  rw [reflect, diagonal_mul_diagonal, ← diagonal_one]
  congr 1
  exact ext2 (one_mul _) (show (-1 : K) * -1 = 1 by norm_num)

@[simp] lemma turn_twice (x : KV 2) : turn (turn x) = x := by
  simp [turn, square_reflect]

lemma turn_fixed_iff (x : KV 2) : turn x = x ↔ x 1 = 0 := by
  rw [turn_eq]; constructor
  · exact fun h => neg_eq_self.mp (congrFun h 1)
  · exact fun h => ext2 rfl (neg_eq_self.mpr h)

variable {x y : KV 2} {w e p : ℝ}

lemma turn_disc (hy : y ∈ disc w x) : turn y ∈ disc w (turn x) := by
  rw [mem_disc, turn, turn, ← mulVec_sub, ← turn, turn_eq]
  have d := mem_disc.mp hy
  exact high_pi_iff.mpr (Fin.forall_fin_two.mpr ⟨d.apply 0, (d.apply 1).neg⟩)

lemma gram_switch (G : Ten K) : gram (Mer.switch G) = gram G := by
  ext i j
  have sign (i) : vec4 (-1 : K) (-1) 1 (-1) (fib i) = -1 := by fin_cases i <;> rfl
  simp [gram, Mer.switch, Mer.flipMat, sign]

lemma base_switch (G : Ten K) : base (Mer.switch G) = reflect * base G * reflect := by
  have sign (i) : vec4 (-1 : K) (-1) 1 (-1) (fib i) = -1 := by fin_cases i <;> rfl
  have rest (i) : vec4 (-1 : K) (-1) 1 (-1) (bas i) = vec2 1 (-1) i := by
    fin_cases i <;> rfl
  have m : mixed (Mer.switch G) = -(mixed G * reflect) := by
    ext i j
    simp [mixed, Mer.switch, Mer.flipMat, reflect, sign, rest]
  have b : (Mer.switch G).submatrix bas bas =
      reflect * G.submatrix bas bas * reflect := by
    ext i j
    simp [Mer.switch, Mer.flipMat, reflect, rest]
  simp only [base, slide, b, m, gram_switch, transpose_neg, transpose_mul, reflect,
    diagonal_transpose, mul_sub, sub_mul, mul_neg, neg_mul, neg_neg, mul_assoc]

lemma rotate_switch (G : Ten K) (u : KV 2) :
    rotate (Mer.switch G) (turn u) = -turn (rotate G u) := by
  have d : (base (Mer.switch G)).det = (base G).det := by
    rw [base_switch, det_mul, det_mul, mul_right_comm, ← det_mul, square_reflect, det_one, one_mul]
  have j : (base (Mer.switch G))⁻¹ *ᵥ turn u = turn ((base G)⁻¹ *ᵥ u) := by
    rw [base_switch, Matrix.mul_inv_rev, Matrix.mul_inv_rev, Matrix.inv_eq_right_inv square_reflect,
      turn, turn, mulVec_mulVec, mul_assoc, mul_assoc, square_reflect, mul_one, mulVec_mulVec]
  unfold rotate measureB
  rw [j, d, turn_eq, turn_eq]
  apply ext2
  · exact mul_neg ..
  · exact (neg_neg _).symm

/-- Reflected vacuum disc centered at the equator. -/
structure Booth (E : Profile) (x : KV 2) (w e : ℝ) : Prop extends Box E x w e where
  level : x 1 = 0
  reflection {y : KV 2} : y ∈ disc w x → E (turn y) = Mer.switch (E y)

variable {E : Profile}

namespace Booth

lemma fixed (h : Booth E x w e) : turn x = x :=
  (turn_fixed_iff x).mpr h.level

lemma maps (h : Booth E x w e) (hy : y ∈ disc w x) : turn y ∈ disc w x := by
  simpa only [h.fixed] using turn_disc hy

lemma weight_turn (h : Booth E x w e) (hy : y ∈ disc w x) :
    weight E (turn y) = weight E y := by
  simp only [weight, h.reflection hy, area, gram_switch]

lemma turn_dot (x y : KV 2) : turn x ⬝ᵥ y = x ⬝ᵥ turn y := by
  simp [turn_eq, Mer.swap, dotProduct, Fin.sum_univ_two]

variable [ArcTheory] [ElemTheory] [ZoomTheory]

lemma flux_turn (h : Booth E x w e) (hy : y ∈ disc w x) :
    flux (dataAt E (turn y)) = turn (flux (dataAt E y)) := by
  have j (v) : flux (dataAt E (turn y)) ⬝ᵥ turn v = flux (dataAt E y) ⬝ᵥ v := by
    have t : HasDifZ turn y v (turn v) := HasDifZ.id.linear reflect.toLin'
    rw [← (h.weight_diff (h.maps hy) _).difZ, ← (h.weight_diff hy _).difZ,
      ← (t.comp (h.hol_weight.at_disc (h.maps hy))).difZ]
    exact difZ_congr ⟨w, fun _ hz => h.weight_turn (disc_subset hy hz)⟩ _
  ext i
  simpa only [turn_twice, ← turn_dot _ (Pi.single i 1), dotProduct_single, mul_one]
    using j (turn (Pi.single i 1))

lemma star_turn (h : Booth E x w e) (hy : y ∈ disc w x) :
    star (dataAt E (turn y)) = -turn (star (dataAt E y)) := by
  rw [star, h.flux_turn hy, star,
    show (dataAt E (turn y)).1 = _ from h.reflection hy, rotate_switch]
  rfl

lemma height_turn (h : Booth E x w e) (hy : y ∈ disc w x) :
    height E x (turn y) = -height E x y := by
  have b : turn y - x = turn (y - x) := by
    unfold turn; rw [mulVec_sub, show reflect *ᵥ x = x from h.fixed]
  unfold height potential
  rw [← integralZ_neg]
  apply integralZ_congr
  intro t ht
  have a : x + t • turn (y - x) = turn (x + t • (y - x)) := by
    unfold turn; rw [mulVec_add, mulVec_smul, show reflect *ᵥ x = x from h.fixed]
  have d : x + t • (y - x) ∈ disc w x := by
    rw [boxZ_set_k, Set.uIcc_of_le zero_le_one] at ht
    have ht' : Price 0 t := by zprice +sign [ht.1, ht.2]
    exact add_mem_disc (by zprice [mem_disc.mp hy, ht'])
  dsimp only
  rw [b, a, h.star_turn d, neg_dotProduct, turn_dot, turn_twice]

lemma pair_turn (h : Booth E x w e) (hy : y ∈ disc w x) :
    pair E x (turn y) = turn (pair E x y) := by
  rw [pair, h.weight_turn hy, h.height_turn hy, turn_eq (pair E x y)]
  rfl

lemma pair_equator (h : Booth E x w e) (hy : y ∈ disc w x) (j : y 1 = 0) :
    pair E x y = cross E y := by
  refine ext2 rfl ?_
  exact (turn_fixed_iff (pair E x y)).mp (by rw [← h.pair_turn hy, (turn_fixed_iff _).mpr j])

lemma compass_diagonal (h : Booth E x w e) :
    compass (dataAt E x) = diagonal
      (vec2 (flux (dataAt E x) 0) (star (dataAt E x) 1)) := by
  have a := h.flux_turn mem_disc_self
  have b := h.star_turn mem_disc_self
  rw [h.fixed, turn_eq] at a b
  ext i j; fin_cases i <;> fin_cases j
  · exact (diagonal_apply_eq _ _).symm
  · exact (neg_eq_self.mp (congrFun a.symm 1))
  · exact (neg_eq_self.mp (congrFun b.symm 0))
  · exact (diagonal_apply_eq _ _).symm

end Booth

/-! ## The inverse map -/

def channel (E : Profile) (x : KV 2) (w : ℝ) := reverse (pair E x) x w

namespace Box

variable [ArcTheory] [ElemTheory] [ZoomTheory] [IntegrationTheory] [OrbitTheory]

lemma hol_channel (h : Box E x w e) : Hol (channel E x w) (disc w (cross E x)) := by
  rw [← pair_self]; exact h.rise.hol_reverse

lemma lands (h : Box E x w e) (hy : y ∈ disc w (cross E x)) :
    channel E x w y ∈ disc w x :=
  h.rise.mem (by rwa [pair_self])

lemma pair_channel (h : Box E x w e) (hy : y ∈ disc w (cross E x)) :
    pair E x (channel E x w y) = y :=
  h.rise.right (by rwa [pair_self])

lemma channel_self (h : Box E x w e) : channel E x w (cross E x) = x := by
  rw [← pair_self]
  exact h.rise.left mem_disc_self

lemma price_channel (h : Box E x w e) (hy : y ∈ disc w (cross E x))
    (d : Price p (y - cross E x)) :
    Price p (channel E x w y - x) :=
  h.rise.price_inverse (by rwa [pair_self]) mem_disc_self (by rwa [pair_self])

lemma weight_channel (h : Box E x w e) (hy : y ∈ disc w (cross E x)) :
    weight E (channel E x w y) = y 0 :=
  congrFun (h.pair_channel hy) 0

omit [ZoomTheory] [IntegrationTheory] [OrbitTheory] in
lemma compass_unit (h : Box E x w e) (hy : y ∈ disc w x) :
    IsUnit (compass (dataAt E y)).det := by
  let c := slope • (1 : KMat 2 2)
  have f := (FairZ.id (x := c) (p := 0) le_rfl (by unfold c; zprice [slope_exact])).det
  have k : c.det = slope ^ 2 := by simp [c]
  have pos := f.pos (q := 0) (by rw [k]; exact sq_nonneg _) (by rw [k]; zprice [slope_exact])
    (y := compass (dataAt E y)) (by
      norm_num
      exact (h.compass_close hy).high h.pos)
  exact isUnit_iff_ne_zero.mpr pos.ne'

lemma channel_diff (h : Box E x w e) (hy : y ∈ disc w (cross E x)) (v) :
    HasDifZ (channel E x w) y v
      ((compass (dataAt E (channel E x w y)))⁻¹ *ᵥ v) := by
  have d := (h.hol_channel.at_disc hy).hasDifZ v
  have r := ((d.comp (h.rise.hol.at_disc (h.lands hy))).congr
    (g := fun z => z) ⟨w, fun _ hz => h.pair_channel (disc_subset hy hz)⟩).difZ
  rw [HasDifZ.id.difZ, (h.pair_diff (h.lands hy) _).difZ] at r
  refine d.congr_value ?_
  symm
  calc
    _ = _ := congrArg ((compass _)⁻¹ *ᵥ ·) r
    _ = _ := by
      rw [mulVec_mulVec, nonsing_inv_mul _ (h.compass_unit (h.lands hy)), one_mulVec]

end Box

namespace Booth

variable [ArcTheory] [ElemTheory] [ZoomTheory] [IntegrationTheory] [OrbitTheory]

lemma channel_turn (h : Booth E x w e) (hy : y ∈ disc w (cross E x)) :
    channel E x w (turn y) = turn (channel E x w y) := by
  have u := h.rise.left (h.maps (h.lands hy))
  rw [h.pair_turn (h.lands hy), h.pair_channel hy] at u
  exact u

lemma channel_equator (h : Booth E x w e) {p : K} (hp : equator p ∈ disc w x) :
    channel E x w (cross E (equator p)) = equator p := by
  rw [← h.pair_equator hp rfl]
  exact h.rise.left hp

end Booth

/-! ## Shift -/

namespace Box

variable [ArcTheory] [ZoomTheory] [IntegrationTheory]

lemma shift_diff (h : Box E x w e) (hy : y ∈ disc w x) (v) :
    HasDifZ (shift E x) y v (slide (E y) *ᵥ v) := by
  apply hasDifZ_pi_iff.mpr
  intro i
  have u := (h.shift_spec.1.at_disc hy).apply i
  refine (u.hasDifZ v).congr_value ?_
  rw [difZ_eq_sum_D u]
  simp only [h.shift_spec.2 y hy, mulVec, dotProduct, smul_eq_mul, mul_comm]

lemma price_shift (h : Box E x w e) (hy : y ∈ disc w x) (d : Price p (y - x)) :
    Price p (shift E x y) := by
  have z : shift E x x = 0 := funext fun i => potential_self ..
  rw [← sub_zero (shift E x y), ← z]
  apply (h.shift_spec.1.price_sub_of_difZ (p := 0) _ hy mem_disc_self d).mono (by karith)
  intro _ hb v hv
  rw [(h.shift_diff hb v).difZ]
  exact ((slide_fair.bound _ (h.pure _ hb).fst).mulVec hv).mono (by karith)

end Box

end

section

open ZoomCalc Cal Ell Ell.Orbit Matrix

variable [Request] [Design] [Block]

/-! ## Block algebra -/

def panel (A B C D : KMat 2 2) : KMat 4 4 :=
  (fromBlocks A B C D).submatrix
    (finSumFinEquiv (m := 2) (n := 2)).symm
    (finSumFinEquiv (m := 2) (n := 2)).symm

section
variable (A B C D A' B' C' D' : KMat 2 2)

lemma panel_diag : panel A 0 0 D = diag2 A D := by
  ext i j; fin_cases i <;> fin_cases j <;> rfl

lemma panel_of (G : Ten K) :
    panel (gram G) (mixed G) (G.submatrix bas fib) (G.submatrix bas bas) = G := by
  ext i j; fin_cases i <;> fin_cases j <;> rfl

lemma panel_mul :
    panel A B C D * panel A' B' C' D' =
      panel (A * A' + B * C') (A * B' + B * D')
        (C * A' + D * C') (C * B' + D * D') := by
  unfold panel; rw [submatrix_mul_equiv, fromBlocks_multiply]

lemma panel_transpose :
    (panel A B C D)ᵀ = panel Aᵀ Cᵀ Bᵀ Dᵀ := by
  unfold panel; rw [transpose_submatrix, fromBlocks_transpose]

lemma panel_det :
    (panel A B 0 D).det = A.det * D.det := by
  rw [panel, det_submatrix_equiv_self, det_fromBlocks_zero₂₁]

lemma panel_mulVec (v : KV 4) :
    panel A B C D *ᵥ v =
      stack2 (A *ᵥ top2 v + B *ᵥ bot2 v) (C *ᵥ top2 v + D *ᵥ bot2 v) := by
  ext i
  simp only [stack2, Pi.add_apply, mulVec, dotProduct, Fin.sum_univ_four, Fin.sum_univ_two, add_assoc]
  fin_cases i <;> rfl

lemma diag_smul (s : K) : s • diag2 A D = diag2 (s • A) (s • D) := by
  ext i j; fin_cases i <;> fin_cases j <;> first | rfl | exact mul_zero _

lemma gram_diag : gram (diag2 A D) = A := by
  ext i j; fin_cases i <;> fin_cases j <;> rfl

lemma slide_diag : slide (diag2 A D) = 0 := by
  have m : mixed (diag2 A D) = 0 := by ext i j; fin_cases i <;> fin_cases j <;> rfl
  rw [slide, m, mul_zero]

lemma base_diag : base (diag2 A D) = D := by
  rw [base, slide_diag, mul_zero, sub_zero]
  ext i j; fin_cases i <;> fin_cases j <;> rfl

variable {G : Ten K}

lemma gram_symm (h : G.IsSymm) : (gram G).IsSymm := h.submatrix _

lemma base_symm (h : G.IsSymm) : (base G).IsSymm := by
  have t : ((gram G)⁻¹)ᵀ = (gram G)⁻¹ := by rw [transpose_nonsing_inv, gram_symm h]
  refine (h.submatrix _).sub ?_
  rw [slide, Matrix.IsSymm, transpose_mul, transpose_mul, t, transpose_transpose, mul_assoc]

def shear (G : Ten K) := panel A (-(slide G * D)) 0 D

lemma shear_eq (h : G.IsSymm) (d : IsUnit (gram G).det) :
    (shear A D G)ᵀ * G * shear A D G =
      diag2 (Aᵀ * gram G * A) (Dᵀ * base G * D) := by
  have b : gram G * slide G = mixed G := by
    rw [slide, ← mul_assoc, mul_nonsing_inv _ d, one_mul]
  have c : G.submatrix bas fib = (mixed G)ᵀ := by
    rw [mixed, transpose_submatrix, h]
  have r : G * shear A D G =
      panel (gram G * A) 0 ((mixed G)ᵀ * A) (base G * D) := by
    nth_rw 1 [← panel_of G]
    rw [shear, panel_mul, c, base, sub_mul]
    simp only [mul_zero, add_zero, mul_neg, ← mul_assoc, b, neg_add_cancel]
    rw [add_comm (-_), ← sub_eq_add_neg]
  have s : (slide G)ᵀ * gram G = (mixed G)ᵀ := by
    rw [← b, transpose_mul, gram_symm h]
  rw [mul_assoc, r, shear, panel_transpose, panel_mul, ← panel_diag]
  simp only [transpose_zero, transpose_neg, transpose_mul, mul_zero, zero_mul,
    add_zero, zero_add, neg_mul]
  rw [← s]
  simp [mul_assoc]

end

/-! ## Base scale -/

private lemma coframe (A : KMat 2 2) (h : A.IsSymm)
    (d : K) (hd : d ^ 2 = A.det) (v : KV 2) :
    let u := A *ᵥ v
    let C := Matrix.of (vec2 u (vec2 (d * -v 1) (d * v 0)))
    Cᵀ * C = (u ⬝ᵥ v) • A := by
  rw [det_fin_two, h.apply 0 1] at hd
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp only [Matrix.mul_apply, transpose_apply, of_apply, Matrix.smul_apply,
      smul_eq_mul, mulVec, dotProduct, Fin.sum_univ_two, Fin.zero_eta, Fin.mk_one, Fin.isValue,
      vec2_zero, vec2_one, h.apply 0 1]
  · linear_combination (v 1) ^ 2 * hd
  · linear_combination -(v 0 * v 1) * hd
  · linear_combination -(v 0 * v 1) * hd
  · linear_combination (v 0) ^ 2 * hd

lemma compass_form (m : Meter) (h : m.1.IsSymm) (d : 0 < (base m.1).det) :
    (compass m)ᵀ * compass m = sq m • base m.1 := by
  have e : base m.1 *ᵥ wind m = flux m := by
    rw [wind, mulVec_mulVec, mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr d.ne'), one_mulVec]
  have f : star m = vec2 (measureB m.1 * -wind m 1) (measureB m.1 * wind m 0) :=
    ext2 rfl rfl
  rw [compass, sq, f, ← e]
  apply coframe _ (base_symm h)
  change K.sqrt |(base m.1).det| ^ 2 = _
  rw [abs_of_pos d, K.sq_sqrt d.le]

lemma base_form {m : Meter} (h : m.1.IsSymm) (d : 0 < (base m.1).det)
    (hs : sq m ≠ 0) (hc : IsUnit (compass m).det) :
    ((compass m)⁻¹)ᵀ * base m.1 * (compass m)⁻¹ = (sq m)⁻¹ • (1 : KMat 2 2) := by
  apply smul_right_injective _ hs
  dsimp only
  rw [smul_inv_smul₀ hs, ← Matrix.smul_mul, ← Matrix.mul_smul,
    ← compass_form m h d, mul_assoc, (mul_assoc (compass m)ᵀ),
    mul_nonsing_inv _ hc, mul_one, ← transpose_mul, mul_nonsing_inv _ hc, transpose_one]

/-! ## Chart -/

def eye (E : Profile) (x : KV 2) := stack2 0 (cross E x)

def dial (L : K) := diagonal (vec2 L L⁻¹)
def setTo (r L : K) := r • dial L

variable (E : Profile) (x : KV 2) (w : ℝ) (r L : K)

/-- Weyl to flat. -/
def lens (q : KV 4) :=
  let z := channel E x w (bot2 q)
  stack2 (setTo r L *ᵥ top2 q - shift E x z) z

def glass (q : KV 4) : Ten K :=
  (r ^ 2)⁻¹ • Glide.pull (station E) (lens E x w r L) q

lemma dial_det (hL : L ≠ 0) : (dial L).det = 1 := by
  simp [dial, mul_inv_cancel₀ hL]

lemma dial_symm : (dial L).IsSymm := diagonal_transpose _

variable {E x w} {e : ℝ} {q : KV 4}

lemma bottom {p q : KV 4} (hy : q ∈ disc w p) : bot2 q ∈ disc w (bot2 p) :=
  high_pi_iff.mpr (Fin.forall_fin_two.mpr
    ⟨(mem_disc.mp hy).apply 2, (mem_disc.mp hy).apply 3⟩)

lemma field (hy : q ∈ disc w (eye E x)) : bot2 q ∈ disc w (cross E x) := by
  simpa only [eye, bot2_stack2] using bottom hy

lemma diff_top (p v : KV 4) : HasDifZ top2 p v (top2 v) :=
  let d : HasDifZ (fun q => q) p v v := .id
  hasDifZ_pi_iff.mpr (Fin.forall_fin_two.mpr ⟨d.apply 0, d.apply 1⟩)

lemma diff_bot (p v : KV 4) : HasDifZ bot2 p v (bot2 v) :=
  let d : HasDifZ (fun q => q) p v v := .id
  hasDifZ_pi_iff.mpr (Fin.forall_fin_two.mpr ⟨d.apply 2, d.apply 3⟩)

lemma diff_stack {p v : KV 4} {f g : KV 4 → KV 2} {a b}
    (h : HasDifZ f p v a) (k : HasDifZ g p v b) :
    HasDifZ (fun y => stack2 (f y) (g y)) p v (stack2 a b) := by
  apply hasDifZ_pi_iff.mpr
  intro i; fin_cases i
  · exact h.apply 0
  · exact h.apply 1
  · exact k.apply 0
  · exact k.apply 1

lemma jac_eq {f : KV 4 → KV 4} {A : KMat 4 4}
    (h : ∀ v, HasDifZ f q v (A *ᵥ v)) : Jac f q = A := by
  ext i j
  refine ((h (Pi.single j 1)).apply i).difZ.trans ?_
  simp

variable [ArcTheory] [ElemTheory] [ZoomTheory] [IntegrationTheory] [OrbitTheory]

namespace Box

lemma hol_lens (h : Box E x w e) :
    Hol (lens E x w r L) (disc w (eye E x)) :=
  let u := h.hol_channel.comp (hol_bot2 Hol.id) (fun _ => field)
  hol_stack2 (((Hol.const _).mulVecZ (hol_top2 Hol.id)).sub
    (h.shift_spec.1.comp u (fun _ hz => h.lands (field hz)))) u

lemma lens_eye (h : Box E x w e) :
    lens E x w r L (eye E x) = stack2 0 x := by
  have z : shift E x x = 0 := funext fun i => potential_self ..
  simp [lens, eye, h.channel_self, z]

lemma jac_lens (h : Box E x w e) (hy : q ∈ disc w (eye E x)) :
    let z := channel E x w (bot2 q)
    Jac (lens E x w r L) q =
      shear (setTo r L) (compass (dataAt E z))⁻¹ (E z) := by
  intro z
  have p := field hy
  apply jac_eq
  intro v
  have u := (diff_bot q v).comp (h.hol_channel.at_disc p)
  rw [(h.channel_diff p _).difZ] at u
  have s := u.comp (h.shift_spec.1.at_disc (h.lands p))
  rw [(h.shift_diff (h.lands p) _).difZ] at s
  have t : HasDifZ (fun y => setTo r L *ᵥ top2 y) q v (setTo r L *ᵥ top2 v) :=
    (diff_top q v).linear (setTo r L).toLin'
  rw [shear, panel_mulVec, zero_mulVec, zero_add, neg_mulVec, ← mulVec_mulVec, ← sub_eq_add_neg]
  exact diff_stack (t.sub s) u

end Box
end

open ZoomCalc Cal Ell Ell.Orbit Matrix Filter EE.Spot

variable [Request] [Design] [Block]

/-- Pointwise hypotheses in the Weyl gauge. -/
structure Window (g : MetricField K) (y : KV 4) : Prop where
  metric : IsMetricAt g y
  vacuum : ricci g y = 0
  station : ∀ᶠ z in hood y, bot2 z = bot2 y → g z = g y
  positive : 0 < y 2
  gram_det : (gram (g y)).det = -((y 2) ^ 2)
  axis : gram (g y) 1 1 ≠ 0
  base_pos : 0 < baseScale g y
  split : g y = diag2 (gram (g y)) (baseScale g y • 1)

namespace Window

variable {g : MetricField K} {y : KV 4}

lemma area_eq (h : Window g y) : area (g y) = y 2 := by
  change K.sqrt _ = _
  rw [h.gram_det, abs_neg, abs_of_nonneg (sq_nonneg _), K.sqrt_sq h.positive.le]

lemma shape_eq (h : Window g y) :
    shapeQ g y = (y 2)⁻¹ • gram (g y) := by
  rw [shapeQ, shape, h.area_eq]

lemma base_eq (h : Window g y) :
    base (g y) = baseScale g y • (1 : KMat 2 2) :=
  (congrArg base h.split).trans (base_diag ..)

lemma base_entry (h : Window g y) : g y 2 2 = baseScale g y :=
  (congrArg (fun M => M 2 2) h.split).trans (mul_one _)

lemma static (h : Window g y) (f : Ten K → K) {i : Fin 4} (a : i ≠ 2) (b : i ≠ 3) :
    D i (fun z => f (g z)) y = 0 := by
  refine ((HasDifZ.const (x := y) (v := 0) (f (g y))).congr_line ?_).difZ
  filter_upwards [(limZ_line y (Pi.single i 1)).tendsto.eventually h.station] with t ht
  rw [ht]
  exact ext2
    (show y 2 + _ = y 2 by simp [Ne.symm a])
    (show y 3 + _ = y 3 by simp [Ne.symm b])

lemma circular (h : ∀ᶠ z in hood y, Window g z) : Circular g y := by
  have n : ∀ i a j, D i (fun z => slide (g z) a j) y = 0 := by
    intro i a j
    refine ((HasDifZ.const 0).congr ?_).difZ
    filter_upwards [h] with z hz
    rw [hz.split, slide_diag]
    rfl
  intro a; rw [n, n]

lemma placed (h : ∀ᶠ z in hood y, Window g z) : Placed g y := by
  obtain ⟨w, d⟩ := h
  have u := d mem_disc_self
  refine ⟨⟨u.metric, ?_⟩, by rw [u.gram_det]; exact neg_neg_of_pos (pow_pos u.positive _),
    by rw [u.base_eq, det_smul, det_one]; exact mul_pos (pow_pos u.base_pos _) zero_lt_one,
    by rw [u.base_eq, Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul, mul_one]; exact u.base_pos⟩
  refine ⟨w, fun _ hz i => ?_⟩
  ext j k
  exact (d hz).static (fun M => M j k) (by fin_cases i <;> decide) (by fin_cases i <;> decide)

variable [ArcTheory] [ZoomTheory] [OrbitTheory]

lemma screen (h : ∀ᶠ z in hood y, Window g z) (hy : y 3 = 0)
    (he : ∀ᶠ z in hood y, z 3 = 0 → ∀ᶠ t : K in nhdsZ 0,
      shapeQ g (z + t • Pi.single 3 1) = shapeQ g (z - t • Pi.single 3 1)) :
    Weyl.Screen g y := by
  obtain ⟨w, d⟩ := id h
  have u := d mem_disc_self
  refine ⟨⟨u.positive, ?_, ?_, ?_, ?_, ?_, ?_, u.base_pos, ?_⟩, ?_, hy, ?_, ?_⟩
  · intro i j
    have p : HolAt (fun z => z 2) y := ⟨0, Hol.id.apply 2⟩
    refine ((p.inv u.positive.ne').mul
      ((niceM_zoom.mp u.metric.nice).entryZ (fib i) (fib j))).congr ?_
    filter_upwards [h] with z hz
    rw [hz.shape_eq]; rfl
  · filter_upwards [h] with z hz
    rw [hz.shape_eq, det_smul, Fintype.card_fin, hz.gram_det, inv_pow, mul_neg,
      inv_mul_cancel₀ (pow_ne_zero 2 hz.positive.ne')]
  · filter_upwards [h] with z hz
    rw [hz.shape_eq, Matrix.smul_apply, Matrix.smul_apply,
      (gram_symm hz.metric.isSymm).apply 0 1]
  · rw [u.shape_eq]; exact mul_ne_zero (inv_ne_zero u.positive.ne') u.axis
  · refine ⟨w, fun z hz => ?_⟩
    have m {z} (hz : z ∈ disc w y) : ∀ᶠ v in hood z, Window g v :=
      ⟨w, fun _ hv => d (disc_subset hz hv)⟩
    exact ((placed (m hz)).facts.vacuum
      ⟨w, fun _ hv => circular (m (disc_subset hz hv))⟩ (d hz).vacuum).weyl
      ((m hz).mono fun _ k => ⟨k.area_eq, k.base_eq⟩)
  · exact ((niceM_zoom.mp u.metric.nice).entryZ 2 2).congr
      (h.mono fun _ k => k.base_entry)
  · exact fun _ a b => h.mono fun _ k => k.static (fun M => base M 0 0) a b
  · filter_upwards [h] with z k
    show g z = diag2 _ _
    rw [k.shape_eq, smul_inv_smul₀ k.positive.ne']; exact k.split
  · exact fun i j => he.mono fun _ hh k => (hh k).mono fun _ ht =>
      congrArg (fun M => M i j) ht
  · exact fun _ a b i j => h.mono fun _ k => k.static (fun M => shape M i j) a b

end Window

variable [ArcTheory] [ElemTheory]

lemma sq_pos {m : Meter} (h : m ∈ disc 0 origin) : 0 < sq m :=
  sq_fair.pos (by rw [sq_eq]; exact sq_nonneg _)
    (q := 0) (by rw [sq_eq]; exact slope_exact.low.pow 2 |>.mono (by norm_num))
    (by simpa)

omit [ElemTheory] in
lemma axis_pos {G : Ten K} (h : G ∈ disc 0 η) : 0 < gram G 1 1 :=
  (gram_fair.entry 1 1).pos (show 0 ≤ (1 : K) from zero_le_one)
    (show Low 0 (1 : K) from (Shadows.one.low one_ne_zero)) (by simpa)

variable [ZoomTheory] [IntegrationTheory] [OrbitTheory]

variable {E : Profile} {x : KV 2} {w e : ℝ} {r L : K} {q : KV 4}

/-- In Weyl units. -/
def depth (E : Profile) (r : K) (z : KV 2) :=
  (r ^ 2)⁻¹ * (sq (dataAt E z))⁻¹

namespace Box

lemma formula (h : Box E x w e) (hr : r ≠ 0) (hy : q ∈ disc w (eye E x)) :
    let z := channel E x w (bot2 q)
    glass E x w r L q =
      diag2 (dial L * gram (E z) * dial L) (depth E r z • 1) := by
  intro z
  have p := h.lands (field hy)
  have m := h.pure _ p
  have n : bot2 (lens E x w r L q) = z := bot2_stack2 ..
  have g := m.metr _ n
  have b := g.isSymm
  rw [station, n] at b
  have s := base_form (m := dataAt E z) b (base_pos m.fst)
    (sq_pos m.close).ne' (h.compass_unit p)
  change _ * base (E z) * _ = _ at s
  rw [glass, Glide.pull,
    show Glide.jac _ q = _ from h.jac_lens r L hy,
    station, n, shear_eq _ _ b (isUnit_iff_ne_zero.mpr (gram_neg m.fst).ne),
    diag_smul, s, depth, mul_smul,
    setTo, transpose_smul, dial_symm, Matrix.smul_mul, Matrix.mul_smul, Matrix.smul_mul,
    smul_smul r r, ← pow_two, inv_smul_smul₀ (pow_ne_zero 2 hr)]

lemma gram_glass (h : Box E x w e) (hr : r ≠ 0) (hy : q ∈ disc w (eye E x)) :
    gram (glass E x w r L q) =
      dial L * gram (E (channel E x w (bot2 q))) * dial L := by
  rw [h.formula hr hy, gram_diag]

lemma base_glass (h : Box E x w e) (hr : r ≠ 0) (hy : q ∈ disc w (eye E x)) :
    baseScale (glass E x w r L) q =
      depth E r (channel E x w (bot2 q)) := by
  rw [baseScale, h.formula hr hy, base_diag]; exact mul_one _

lemma chart (h : Box E x w e) (hr : r ≠ 0) (hL : L ≠ 0)
    (hy : q ∈ disc w (eye E x)) :
    IsChartAt (lens E x w r L) q := by
  refine ⟨niceV_zoom.mpr ((h.hol_lens r L).at_disc hy), ?_⟩
  rw [h.jac_lens r L hy, shear, panel_det, setTo, det_smul, dial_det L hL,
    mul_one, det_nonsing_inv, Ring.inverse_eq_inv]
  exact mul_ne_zero (pow_ne_zero _ hr)
    (inv_ne_zero (h.compass_unit (h.lands (field hy))).ne_zero)

omit [ArcTheory] [ElemTheory] [IntegrationTheory] [OrbitTheory] [ZoomTheory] in
lemma spot_glass :
    glass E x w r L =
      fun y => (r ^ 2)⁻¹ • EE.Spot.pull (lens E x w r L) (station E) y := by
  funext y; rw [EE.Spot.pull, jac_self]; rfl

lemma window [EE.Theory] (h : Box E x w e) (hr : r ≠ 0) (hL : L ≠ 0)
    (hy : q ∈ disc w (eye E x)) : Window (glass E x w r L) q := by
  let z := channel E x w (bot2 q)
  have m := h.pure _ (h.lands (field hy))
  have b : bot2 (lens E x w r L q) = z := bot2_stack2 ..
  have g := (m.metr _ b).toIsMetricAt
  have c := h.chart hr hL hy
  have v := g.pull c
  have d := inv_ne_zero (pow_ne_zero 2 hr)
  have n : q 2 = area (E z) := (h.weight_channel (field hy)).symm
  constructor
  · rw [spot_glass]
    exact v.smul (nice_const _) d
  · rw [spot_glass, ricci_smul d v.nice, c.ricci_pull g, EE.Spot.pull,
      m.vacuum _ b, EE.pull, mul_zero, zero_mul]
  · exact ⟨w, fun _ ht a => by
      rw [h.formula hr (disc_subset hy ht), h.formula hr hy, a]⟩
  · rw [n]; exact area_pos m.fst
  · rw [h.gram_glass hr hy, det_mul, det_mul, dial_det L hL, mul_one, one_mul, n,
      area_formula m.fst, K.sq_sqrt (neg_nonneg.mpr (gram_neg m.fst).le), neg_neg]
  · rw [h.gram_glass hr hy, dial, mul_diagonal, diagonal_mul]
    exact mul_ne_zero (mul_ne_zero (inv_ne_zero hL) (axis_pos m.fst).ne') (inv_ne_zero hL)
  · rw [h.base_glass hr hy]
    exact mul_pos (inv_pos.mpr (sq_pos_of_ne_zero hr)) (inv_pos.mpr (sq_pos m.close))
  · rw [h.gram_glass hr hy, h.base_glass hr hy, h.formula hr hy]

end Box

theorem Booth.screen [EE.Theory] (h : Booth E x w e) (hr : r ≠ 0) (hL : L ≠ 0) :
    Weyl.Screen (glass E x w r L) (eye E x) := by
  apply Window.screen ⟨w, fun _ => h.window hr hL⟩ rfl
  refine ⟨w, fun y hy z => ?_⟩
  let v : KV 4 := Pi.single 3 1
  change ∀ᶠ t : K in nhdsZ 0,
    shapeQ _ (y + t • v) = shapeQ _ (y - t • v)
  have k : ∀ᶠ u in nhdsZ y, u ∈ disc w (eye E x) := ⟨_, disc_subset hy⟩
  filter_upwards [(limZ_line y v).tendsto.eventually k,
    (limZ_line y (-v)).tendsto.eventually k] with t ht hm
  rw [smul_neg, ← sub_eq_add_neg] at hm
  have a : (y - t • v) 2 = (y + t • v) 2 := by simp [v]
  have b : bot2 (y - t • v) = turn (bot2 (y + t • v)) := by
    rw [turn_eq]; refine ext2 a ?_
    change (y - t • v) 3 = -((y + t • v) 3); simp [z]
  rw [(h.window hr hL ht).shape_eq, (h.window hr hL hm).shape_eq,
    h.gram_glass hr ht, h.gram_glass hr hm, a, b, h.channel_turn (field ht),
    h.reflection (h.lands (field ht)), gram_switch]

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.T.Det.Flat
