module

import OAI.Analysis.NormEstimates.ProductBound.FiniteProduct
public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.Quiet.Quadrature
public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.Quiet.AxialRotationGeometry
import OAI.Analysis.AsymptoticField.Hyperfinite.SumAnalysis
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds


open OAI.Analysis.AsymptoticField.AnalyticDisc OAI.Analysis.AsymptoticField.Hyperfinite
open OAI.Analysis.NormEstimates OAI.MathematicalPhysics.NavierStokes.VorticityPreparation

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section

namespace PressureFeedback.Quiet
open Set Metric Filter IsUltrametricDist
open Analysis.AsymptoticField Asymptotic.Wind
open scoped FastCol Topology Matrix Matrix.Norms.Elementwise

section
/-!
## Averaging fields over a band

Rotate about a fixed axis over a given angle, averaging by positive
interior quadrature. We may also insert angular weights.
-/

variable [Scale]

/-- Quadrature for averaging pullbacks by rotations around axis k,
up to a given angle. -/
structure Band (c : ℝ) extends FTCRule c where
  k : Fin 3
  span : 𝓡
  norm_span : ‖span‖ = 1

/-- Angular factor to include in weights. -/
structure Tune where
  val : 𝓡 → 𝓡
  slope : 𝓡 → 𝓡
  reg : RegularOn val univ
  deriv (t) : HasDerivAt val (slope t) t
  norm (t) : ‖val t‖ ≤ 1
  disc {p t} : WDisc t 1 p → BDisc (fun z => val (p z)) 1

namespace Tune

def one : Tune :=
  ⟨fun _ => 1, fun _ => 0, .const _, fun _ => hasDerivAt_const _ 1, fun _ => norm_one.le,
    fun _ => (BDisc.const _).weaken norm_one.le⟩

def cos : Tune :=
  ⟨ccos, fun t => -csin t, regular_ccos,
    fun t => by simpa using (HasRegularDerivAlongAt.id (x := t)).ccos.hasDerivAt,
    norm_ccos_le_one, discCos⟩

def sin : Tune :=
  ⟨csin, ccos, regular_csin,
    fun t => by simpa using (HasRegularDerivAlongAt.id (x := t)).csin.hasDerivAt,
    norm_csin_le_one, discSin⟩

end Tune

variable {b : Room} {c : ℝ}

namespace Band

variable (q : Band c) (u : Tune)

def angle (i : Hyper ℕ) := q.span * q.node i
def wt (i : Hyper ℕ) := q.weight i * u.val (q.angle i)

/-- Average with angular factor. -/
def avg (f : AsymptoticVector3 → AsymptoticVector3) (x : AsymptoticVector3) :=
  total q.m (fun i => q.wt u i • roll q.k f (q.angle i) x)

lemma ni_angle : NearlyInternalOn q.angle (Iio q.m) :=
  (NearlyInternalOn.const _).mul q.ni_node

lemma ni_wt : NearlyInternalOn (q.wt u) (Iio q.m) :=
  q.ni_weight.mul (u.reg.ni.after q.ni_angle)

lemma wt_le {i} (hi : i < q.m) : ‖q.wt u i‖ ≤ c := by
  rw [wt, norm_mul]
  exact (mul_le_of_le_one_right (norm_nonneg _) (u.norm _)).trans (q.high hi)

section
variable {f} (hf : Windless b f) {x : AsymptoticVector3}
include hf

private lemma family :
    RegFamily (fun i x => q.wt u i • roll q.k f (q.angle i) x) q.m.range.carrier b.safe := by
  rw [range_carr]
  have h : RegularOn (fun p : (𝓡 × 𝓡) × AsymptoticVector3 => p.1.2 • roll q.k f p.1.1 p.2)
    (univ ×ˢ b.safe) :=
    RegularOn.id.fst.snd.smul (hf.reg_roll _ RegularOn.id.fst.fst RegularOn.id.snd (fun _ h => h.2))
  exact RegFamily.slice h (isOpen_univ.prod b.spot.isOpen).uniqueDiffOn
    (q.ni_angle.prod (q.ni_wt u)) b.spot.isOpen.uniqueDiffOn (fun _ _ _ hx => ⟨trivial, hx⟩)

lemma field (hx : x ∈ b.safe) :
    Tally q.m (fun i => q.wt u i • roll q.k f (q.angle i) x) (q.avg u f x) :=
  tally_total q.size (by rw [← range_carr]; exact (q.family u hf).eval hx)

private lemma tangent (hx : x ∈ b.safe) (v) :
    Tally q.m (fun i => q.wt u i • dirDerivWithin univ v (roll q.k f (q.angle i)) x)
      (dirDerivWithin univ v (q.avg u f) x) := by
  have ho := b.spot.isOpen
  have d : UniqueDiffOn 𝓡 b.safe := ho.uniqueDiffOn
  have h := q.family u hf
  let F i y := q.wt u i • roll q.k f (q.angle i) y
  have t : Tally q.m (fun i => dirDerivWithin b.safe v (F i) x)
    (dirDerivWithin b.safe v (q.avg u f) x) :=
    ⟨q.size, by rw [← range_carr]; exact ((h.derivs d [v]).eval hx),
      (h.dirDerivWithin_hyperSum q.size.card_range (.of_isOpen ho) d v hx).symm⟩
  have e (g : AsymptoticVector3 → AsymptoticVector3) :
    dirDerivWithin b.safe v g x = dirDerivWithin univ v g x :=
    cds_of_mem_nhds (ho.mem_nhds hx) [v]
  rw [e] at t
  exact t.congr (fun _ _ => (e _).trans
    (((hf.rolling _ _).jet hx).reg.cdr.dirDerivWithin_const_smul _ _))

lemma stirring (hx : x ∈ b.safe) (a) :
    Tally q.m (fun i => q.wt u i • stir (roll q.k f (q.angle i)) x a)
      (stir (q.avg u f) x a) := by
  refine ((q.tangent u hf hx (a ⨯₃ x)).sub ((q.field u hf hx).map _
    ((NearlyInternalOn.const a).cross .id) (map_sub (crossProduct a)))).congr fun i _ => ?_
  rw [stir_apply, smul_sub, map_smul]

private lemma trace (hx : x ∈ b.safe) : (jacobianWithin univ (q.avg u f) x).trace = 0 := by
  let diag (g : AsymptoticVector3 → AsymptoticVector3)
    (j) := dirDerivWithin univ (asymptoticUnitVec j) g x j
  have e (g) : (jacobianWithin univ g x).trace =
    diag g 0 + diag g 1 + diag g 2 := Fin.sum_univ_three _
  have t (j) : Tally q.m (fun i => q.wt u i • diag (roll q.k f (q.angle i)) j)
      (diag (q.avg u f) j) :=
    (q.tangent u hf hx (asymptoticUnitVec j)).map _ (.eval j) (fun _ _ => rfl)
  rw [e]
  refine ((((t 0).add (t 1)).add (t 2)).congr ?_).unique (.zero q.size)
  intro i _
  rw [← smul_add, ← smul_add, ← e, (hf.rolling _ _).trace hx, smul_zero]

lemma preserves : Windless b (q.avg u f) where
  spot := b.spot
  trace _ := q.trace u hf
  reg := (q.family u hf).hyperSum q.size.card_range (.of_isOpen b.spot.isOpen)
    b.spot.isOpen.uniqueDiffOn
  jet x hx := by
    have o := b.spot.isOpen
    refine ((q.family u hf).jetNorm_hyperSum q.size.card_range (.of_isOpen o)
      o.uniqueDiffOn (o.mem_nhds hx) (A := c) ?_).mono ?_
    · intro i hi
      exact ((JetBound.const _).smul ((hf.rolling _ _).jet hx)).mono
        (by rw [mul_one]; exact q.wt_le u (Hyper.mem_range.mp hi))
    · rw [Hyper.card_range, mul_comm]; exact q.count

end

/-- Integrated angular derivative, for a weighted roll with equal boundary values. -/
lemma cancel {f} (hf : Windless b f) {x} (hx : x ∈ b.safe)
    (he : u.val q.span • roll q.k f q.span x = u.val 0 • roll q.k f 0 x) :
    Tally q.m (fun i => q.weight i •
      (u.val (q.angle i) • stir (roll q.k f (q.angle i)) x (asymptoticUnitVec q.k) +
        u.slope (q.angle i) • roll q.k f (q.angle i) x)) 0 := by
  let F t := u.val t • roll q.k f t x
  let D t := u.val t • stir (roll q.k f t) x (asymptoticUnitVec q.k) + u.slope t • roll q.k f t x
  have h (t) : HasDerivAt F (D t) t := (u.deriv t).smul (hf.derivative q.k hx t)
  let z (t : 𝓡) := q.span * t
  have r : RegularOn F univ := u.reg.smul (hf.reg_roll _ .id (.const _) (fun _ _ => hx))
  have d (t) : HasDerivAt (fun t => F (z t)) (q.span • D (z t)) t :=
    (h _).scomp t (by simpa using (hasDerivAt_id' t).const_mul q.span)
  have disc (t) : BDisc (fun s => F (z (t + s))) 1 := by
    have m : WDisc (z t) 1 (fun s => z (t + s)) := by
      simp only [z, add_mul, mul_comm q.span]
      exact .line _ q.norm_span.le
    simpa using (u.disc m).smul (hf.disc_roll q.k m hx)
  have rz : RegularOn z univ := (RegularOn.const _).mul .id
  have a := (q.vector (r.after rz) d disc).smul q.span⁻¹
  have e : F (z 1) = F (z 0) := by simpa only [F, z, mul_one, mul_zero] using he
  have ne : q.span ≠ 0 := norm_pos_iff.mp (q.norm_span.symm ▸ zero_lt_one)
  rw [e, sub_self, smul_zero] at a
  exact a.congr fun i _ => by rw [smul_comm, inv_smul_smul₀ ne]; rfl

end Band

end

section
/-!
## Euler cancellation

Three successive angular averages (z; y with density sin; z) kill every
fine divergence-free field. This implements averaging over SO(3).

Track infinitesimal rotations $L_x, L_y, L_z$ on each intermediate field:

1. After z-average: $L_z f = 0$.
2. After y-average: denoting it by $g$, have $L_x g = L_z h$ and $L_y g = -h$,
   with $h$ like $g$ but using weight cos instead of sin.
3. After final z-average: now all three vanish.
-/

variable [Scale]

variable {c : ℝ} {b : Room} {f g : AsymptoticVector3 → AsymptoticVector3}

namespace FTCRule

variable (p : FTCRule c)

def z : Band c :=
  ⟨p, 2, 2 * cpi, by rw [norm_mul, norm_ofNat_col, norm_cpi, mul_one]⟩

def y : Band c := ⟨p, 1, cpi, norm_cpi⟩

private lemma sin_z : csin p.z.span = csin 0 := csin_periodic.eq
private lemma cos_z : ccos p.z.span = ccos 0 := ccos_periodic.eq

private lemma periodic (f) (k) :
    roll k f p.z.span = roll k f 0 := by
  funext x
  simp only [roll, rot, ccos_neg, csin_neg, p.sin_z, p.cos_z]

private lemma one (hf : Windless b f) : Still b (p.z.avg .one f) (asymptoticUnitVec 2) := by
  intro x hx
  have t := p.z.cancel .one hf hx (by rw [periodic]; rfl)
  refine ((p.z.stirring .one hf hx (asymptoticUnitVec 2)).congr ?_).unique t
  intro i _
  simp [Band.wt, Tune.one, z]

private structure Middle (b : Room) (g h : AsymptoticVector3 → AsymptoticVector3) : Prop where
  good : Windless b g
  auxiliary : Windless b h
  x {u} : u ∈ b.safe → stir g u (asymptoticUnitVec 0) = stir h u (asymptoticUnitVec 2)
  y {u} : u ∈ b.safe → stir g u (asymptoticUnitVec 1) = -h u

private lemma relate (hf : Windless b f) (hs : Still b f (asymptoticUnitVec 2))
    {x} (hx : x ∈ b.safe) (t) :
    csin t • stir (roll 1 f t) x (asymptoticUnitVec 0) =
      ccos t • stir (roll 1 f t) x (asymptoticUnitVec 2) := by
  have h := hf.stir_roll 1 t hx (rot 1 (-t) (asymptoticUnitVec 2))
  have zero : rot 1 (-t) 0 = 0 := by
    obtain ⟨_, e⟩ := rot_token 1 (-t)
    rw [← e, map_zero]
  rw [rot_right, hs (rot_safe _ _ hx), zero, rot_yz, ccos_neg, csin_neg, map_add,
    map_smul, map_smul, neg_smul, ← sub_eq_add_neg, sub_eq_zero] at h
  exact h.symm

private lemma two (hf : Windless b f) (hs : Still b f (asymptoticUnitVec 2)) :
    Middle b (p.y.avg .sin f) (p.y.avg .cos f) where
  good := p.y.preserves .sin hf
  auxiliary := p.y.preserves .cos hf
  x hx := by
    refine ((p.y.stirring .sin hf hx (asymptoticUnitVec 0)).congr ?_).unique
      (p.y.stirring .cos hf hx (asymptoticUnitVec 2))
    intro i _
    rw [Band.wt, Band.wt, mul_smul, mul_smul]
    exact congrArg _ (relate hf hs hx _)
  y hx := by
    have h := p.y.cancel .sin hf hx (by simp [Tune.sin, y])
    rw [eq_neg_iff_add_eq_zero]
    refine (((p.y.stirring .sin hf hx (asymptoticUnitVec 1)).add
      (p.y.field .cos hf hx)).congr ?_).unique h
    intro i _
    rw [Band.wt, Band.wt, mul_smul, mul_smul, smul_add]
    rfl

private lemma z_x {h} (m : Middle b g h) {x} (hx : x ∈ b.safe) (t) :
    stir (roll 2 g t) x (asymptoticUnitVec 0) =
      ccos t • stir (roll 2 h t) x (asymptoticUnitVec 2) + (-csin t) • roll 2 h t x := by
  have hy := rot_safe 2 t hx
  rw [m.good.stir_roll _ _ hx, rot_zx, map_add, map_smul, map_smul, m.x hy, m.y hy,
    smul_neg, ← neg_smul, rot_add_vec, rot_smul, rot_smul, m.auxiliary.along_axis _ _ hx]
  rfl

private lemma z_y {h} (m : Middle b g h) {x} (hx : x ∈ b.safe) (t) :
    stir (roll 2 g t) x (asymptoticUnitVec 1) =
      -(csin t • stir (roll 2 h t) x (asymptoticUnitVec 2) + ccos t • roll 2 h t x) := by
  have hy := rot_safe 2 t hx
  rw [m.good.stir_roll _ _ hx, rot_zy, map_sub, map_smul, map_smul, m.x hy, m.y hy,
    smul_neg, ← neg_smul, rot_sub_vec, rot_smul, rot_smul, m.auxiliary.along_axis _ _ hx,
    neg_smul, neg_add_rev, sub_eq_add_neg]
  rfl

private lemma three {h} (m : Middle b g h) (j) :
    Still b (p.z.avg .one g) (asymptoticUnitVec j) := by
  intro x hx
  have s := p.z.stirring .one m.good hx (asymptoticUnitVec j)
  simp only [Band.wt, Tune.one, mul_one] at s
  fin_cases j
  · have t := p.z.cancel .cos m.auxiliary hx (by rw [periodic]; simp only [Tune.cos, p.cos_z])
    exact (s.congr (fun _ _ => congrArg _ (z_x m hx _))).unique t
  · have t := (p.z.cancel .sin m.auxiliary hx (by
      rw [periodic]; simp only [Tune.sin, p.sin_z])).smul (-1)
    rw [smul_zero] at t
    refine (s.congr ?_).unique t
    intro i _
    rw [neg_one_smul, ← smul_neg]
    exact congrArg _ (z_y m hx _)
  · exact p.one m.good hx

lemma euler (hf : Windless b f) {x} (hx : x ∈ b.safe) :
    p.z.avg .one (p.y.avg .sin (p.z.avg .one f)) x = 0 :=
  let m := p.two (p.z.preserves .one hf) (p.one hf)
  still_zero (p.z.preserves .one m.good) (p.three m) hx

end FTCRule

lemma Solid.mul {x y d} (hx : Solid c x) (hy : Solid d y) (hc : 0 ≤ d) :
    Solid (c * d) (x * y) :=
  ⟨mul_pos hx.pos hy.pos, by rw [norm_mul]; exact mul_le_mul hx.le hy.le hc (norm_nonneg _)⟩

private lemma sin_bound {t} (l : Solid c t) (r : Solid c (1 - t)) : Solid c (csin (cpi * t)) := by
  have s : Solid c (min t (1 - t)) := (min_choice ..).elim (fun h => h.symm ▸ l) (fun h => h.symm ▸ r)
  apply s.of_le
  have X := represents_reprSeq t
  apply (X.min (Represents.one.sub X)).le (represents_cpi.mul X).csin
  have lo := Represents.zero.lt X l.pos
  have hi := X.lt Represents.one (sub_pos.mp r.pos)
  have half {x : ℝ} (l : 0 < x) (h : x ≤ 1 - x) : x ≤ Real.sin (Real.pi * x) := by
    rw [show Real.pi * x = Real.pi / 2 * (2 * x) by ring]
    exact le_trans (by linarith) (Real.le_sin_mul (by positivity) (by linarith))
  internal i
  rcases le_total (reprSeq t i) (1 - reprSeq t i) with h | h
  · exact min_le_of_left_le (half lo h)
  · apply min_le_of_right_le
    rw [← Real.sin_pi_sub, ← mul_one_sub]
    exact half (sub_pos.mpr hi) (by linarith)

lemma FTCRule.solidZ (p : FTCRule c) {i} (hi : i < p.m) : Solid c (p.z.wt .one i) := by
  rw [Band.wt, Tune.one, mul_one]
  exact p.low hi

lemma FTCRule.solidY (p : FTCRule c) (hc : 0 ≤ c) {i} (hi : i < p.m) :
    Solid (c * c) (p.y.wt .sin i) :=
  (p.low hi).mul (sin_bound (p.left hi) (p.right hi)) hc

end

section
/-!
## A positive stencil implementing Euler averaging

Flatten the nested sums and right-translate the rotation stencil
so that its last sample is at the identity.
-/

variable [Scale]

/-- Weighted rotations with costs (weight sizes, length of the list)
under control. -/
structure Stencil (r : ℝ) where
  m : Hyper ℕ
  many : 1 < m
  size : m.Poly
  count : r * ‖m.colNat‖ ≤ 1
  tag : Hyper ℕ → Tag
  ni_tag : NearlyInternal tag
  weight : Hyper ℕ → 𝓡
  ni_weight : NearlyInternalOn weight (Iio m)
  low ⦃i⦄ : i < m → Solid r (weight i)
  high ⦃i⦄ : i < m → ‖weight i‖ ≤ 1

variable {c r s : ℝ} {b : Room} {f : AsymptoticVector3 → AsymptoticVector3} {x : AsymptoticVector3}

namespace Stencil

def term (p : Stencil r) (f : AsymptoticVector3 → AsymptoticVector3) (x) (i) :=
  p.weight i • (p.tag i).pullback f x

abbrev Op := (AsymptoticVector3 → AsymptoticVector3) → (AsymptoticVector3 → AsymptoticVector3)

/-- Stencil on windless fields implements the operator L. -/
def Represents (p : Stencil r) (L : Op) : Prop :=
  ∀ ⦃b f⦄, Windless b f → ∀ ⦃x⦄, x ∈ b.safe →
    Tally p.m (p.term f x) (L f x)

lemma ni_term (p : Stencil r) (hf : Windless b f) (hx : x ∈ b.safe) :
    NearlyInternalOn (p.term f x) (Iio p.m) := by
  have t := p.ni_tag.mono (subset_univ (Iio p.m))
  have d := hf.ni.comp (Tag.ni.after (t.prod (.const x))) (fun _ _ => Tag.safe _ hx)
  have tv := (show NearlyInternal Tag.inv by ni_hyper).after t
  exact p.ni_weight.smul (Tag.ni.after (tv.prod d))

lemma band (q : Band c) (u : Tune) (hc : c ≤ 1) (hr : r ≤ c)
    (h : ∀ i < q.m, Solid r (q.wt u i)) :
    ∃ p : Stencil r, p.Represents (q.avg u) := by
  obtain ⟨a, n, e⟩ := rot_tokens q.k q.ni_angle
  refine ⟨{
    m := q.m
    many := q.many
    size := q.size
    count := (mul_le_mul_of_nonneg_right hr (norm_nonneg _)).trans q.count
    tag := a
    ni_tag := n
    weight := q.wt u
    ni_weight := q.ni_wt u
    low := fun i => h i
    high := fun _ hi => (q.wt_le _ hi).trans hc
  }, fun _ _ hf _ hx => (q.field u hf hx).congr ?_⟩
  intro i hi
  rw [roll_eq (e i hi)]
  rfl

omit [Scale] in
private lemma ni_compose {u v : Hyper ℕ → Tag} (hu : NearlyInternal u) (hv : NearlyInternal v) :
    NearlyInternal (fun i => (u i).thenDo (v i)) :=
  (show NearlyInternal
    (fun p : Tag × Tag => p.1.thenDo p.2) by ni_hyper <;> fun_prop).after (hu.prod hv)

private def product (p : Stencil r) (q : Stencil s) (hs : 0 ≤ s) : Stencil (r * s) where
  m := p.m * q.m
  many := by
    have a := p.many
    have b := q.many
    transfer i [a, b]
    exact a.trans_le (Nat.le_mul_of_pos_right _ (by omega))
  size := p.size.mul q.size
  count := by
    rw [p.size.colNat_mul q.size, norm_mul, mul_mul_mul_comm]
    exact (mul_le_mul_of_nonneg_right p.count (by positivity)).trans
      (by rw [one_mul]; exact q.count)
  tag k := (p.tag (k / q.m)).thenDo (q.tag (slotMod q.m k))
  ni_tag := ni_compose (p.ni_tag.after (by ni_hyper)) (q.ni_tag.after (by ni_hyper))
  weight k := p.weight (k / q.m) * q.weight (slotMod q.m k)
  ni_weight := (p.ni_weight.comp (by ni_hyper) (fun _ => div_slot)).mul
    (q.ni_weight.comp (by ni_hyper) (fun _ => mod_slot))
  low _ h := (p.low (div_slot h)).mul (q.low (mod_slot h)) hs
  high _ h := by
    rw [norm_mul]
    exact ProductBound.le_one (p.high (div_slot h)) (norm_nonneg _) (q.high (mod_slot h))

private lemma transport {p : Stencil r} {L} (h : p.Represents L)
    (hf : Windless b f) (hx : x ∈ b.safe) (t : Tag) :
    Tally p.m (fun i => p.weight i • (t.thenDo (p.tag i)).pullback f x)
      (t.pullback (L f) x) := by
  refine ((h hf (t.safe hx)).map _ (Tag.ni.after ((NearlyInternalOn.const t.inv).prod .id))
    (map_sub t.inv.pose)).congr ?_
  intro i _
  rw [Tag.pullback_thenDo, term, map_smul]; rfl

lemma compose {p : Stencil r} {q : Stencil s} {L M}
    (hp : p.Represents L) (hq : q.Represents M) (hs : 0 ≤ s)
    (h : ∀ ⦃b f⦄, Windless b f → Windless b (M f)) :
    ∃ t : Stencil (r * s), t.Represents (L ∘ M) := by
  refine ⟨product p q hs, fun _ _ hf _ hx =>
    tally_by_rows p.size q.size ((product p q hs).ni_term hf hx) (hp (h hf) hx) ?_⟩
  intro i _
  refine ((transport hq hf hx (p.tag i)).smul (p.weight i)).congr fun j hj => ?_
  simp only [term, product, div_pair hj, mod_pair hj, mul_smul]

private lemma zeroOp (p : FTCRule c) (hc : 0 ≤ c) (h : c ≤ 1) :
    ∃ s : Stencil (c ^ 4), s.Represents (fun _ _ => 0) := by
  obtain ⟨_, z⟩ := band p.z .one h le_rfl (fun _ => p.solidZ)
  obtain ⟨_, y⟩ := band p.y .sin h (mul_le_of_le_one_right hc h) (fun _ => p.solidY hc)
  obtain ⟨_, m⟩ := compose y z hc (fun _ _ => p.z.preserves .one)
  obtain ⟨s, e⟩ := compose z m (by positivity)
    (fun _ _ hf => p.y.preserves .sin (p.z.preserves .one hf))
  rw [show c ^ 4 = c * (c * c * c) by ring]
  refine ⟨s, fun _ _ hf _ hx => ?_⟩
  rw [← p.euler hf hx]
  exact e hf hx

end Stencil

/-- Rotation stencil implementing the zero operator, with last rotation
at the identity. -/
structure Fan (r : ℝ) extends Stencil r where
  zero : toStencil.Represents (fun _ _ => 0)
  n : Hyper ℕ
  length : m = n + 1
  home (x : AsymptoticVector3) : (tag n).pose x = x

theorem Fan.nonempty {s : ℝ} (hs : 0 < s) : Nonempty (Fan (Real.exp (-s))) := by
  let c := Real.exp (-s / 4)
  have e : Real.exp (-s) = c ^ 4 := by
    rw [show -s = (↑(4 : ℕ) : ℝ) * (-s / 4) by push_cast; ring, Real.exp_nat_mul]
  rw [e]
  have pos : 0 < c := Real.exp_pos _
  have h : c < 1 := Real.exp_lt_one_iff.mpr (by linarith)
  obtain ⟨p⟩ := FTCRule.nonempty pos h
  obtain ⟨q, hq⟩ := Stencil.zeroOp p pos.le h.le
  let n := q.m - 1
  -- Right-translate stencil so final tag poses as identity.
  let a := (q.tag n).inv
  refine ⟨{
    q with
    tag := fun i => a.thenDo (q.tag i)
    ni_tag := Stencil.ni_compose (.const _) q.ni_tag
    zero := ?_
    n := n
    length := ?_
    home := ?_ }⟩
  · intro _ _ hf _ hx
    have t := Stencil.transport hq hf hx a
    rw [Tag.pullback, map_zero] at t
    exact t
  · change q.m = q.m - 1 + 1
    have m := q.many
    transfer i [m]; omega
  · intro x
    rw [Tag.pose_thenDo]
    exact (q.tag n).right x

end

end PressureFeedback.Quiet

end

end OAI.MathematicalPhysics.NavierStokes
