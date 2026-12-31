module

public import OAI.MathematicalPhysics.NewtonianGravity.Two.U.Transmit.Defs
import OAI.MathematicalPhysics.NewtonianGravity.Two.U.Transmit.Construction.Link
import OAI.MathematicalPhysics.NewtonianGravity.Two.U.Transmit.LocalProof
import OAI.MathematicalPhysics.NewtonianGravity.CConv.Partial

noncomputable section

namespace OAI.MathematicalPhysics.NewtonianGravity.Two.U.Transmit.Construction

open Filter Set Symp Choice
open scoped ContDiff Topology RealInnerProductSpace
open scoped OAI.MathematicalPhysics.NewtonianGravity.FastNormed

/-! ## Some lemmas on convergence -/

section
variable {X Y W ι : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y]
  [NormedAddCommGroup W] [NormedSpace ℝ W]
  {l : Filter ι} {x : X} {y : Y}

def right (f : X × Y → W) (z : X × Y) :=
  fderiv ℝ (fun t => f (z.1, t)) z.2

lemma right_conv {f : ι → X × Y → W} {g : X × Y → W}
    (hf : CConv ω l (x, y) f g) :
    CConv ω l (x, y) (fun i => right (f i)) (right g) :=
  hf.fderiv_right le_top

lemma specialize_conv [FiniteDimensional ℝ Y]
    {f : ℕ → X × Y → W} {g : X × Y → W} {n : ι → ℕ} {p : ι → X}
    (hf : CConv ω atTop (x, y) f g)
    (hn : Tendsto n l atTop) (hp : Tendsto p l (𝓝 x)) :
    CConv ω l y (fun i t => f (n i) (p i, t)) (fun t => g (x, t)) :=
  cc (hf.reindex hn) ((cConv_const hp).prodMk cConv_id)

variable {R : Type} [NormedRing R]

private lemma short_pow (a : R) (n : ℕ) (h : (n : ℝ) * ‖a - 1‖ ≤ 1 / 2) :
    ‖a ^ n - 1‖ ≤ 2 * ((n : ℝ) * ‖a - 1‖) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Nat.cast_succ, add_mul, one_mul] at h ⊢
    have hn := (le_add_of_nonneg_right (norm_nonneg _)).trans h
    have sp := ih hn
    have sp' : ‖a ^ n - 1‖ ≤ 1 := sp.trans (by linarith only [hn])
    have e : a ^ (n + 1) - 1 =
        (a ^ n - 1) * (a - 1) + (a ^ n - 1) + (a - 1) := by
      rw [pow_succ, mul_sub, mul_one, sub_add_cancel, sub_mul, one_mul, sub_add_sub_cancel]
    rw [e]
    refine (norm_add_le ..).trans ?_
    have q := (norm_mul_le (a ^ n - 1) (a - 1)).trans
      (mul_le_of_le_one_left (norm_nonneg _) sp')
    have t := (norm_add_le ..).trans (add_le_add q sp)
    linarith only [t]

lemma near_one_pow [NormedSpace ℝ R] {n : ι → ℕ} {p : ι → X} {f : X → R}
    (hf : DifferentiableAt ℝ f x) (hx : f x = 1)
    (hp : Tendsto p l (𝓝 x)) (hr : Tendsto (fun i => (n i : ℝ) * ‖p i - x‖) l (𝓝 0)) :
    Tendsto (fun i => f (p i) ^ n i) l (𝓝 1) := by
  have b := hf.isBigO_sub
  rw [hx] at b
  have a := Asymptotics.isBigO_refl (fun i => (n i : ℝ)) l
  have h : Tendsto (fun i => (n i : ℝ) * ‖f (p i) - 1‖) l (𝓝 0) :=
    (a.mul (b.comp_tendsto hp).norm_left.norm_right).trans_tendsto hr
  refine tendsto_iff_norm_sub_tendsto_zero.mpr ?_
  have k := h.const_mul 2
  rw [mul_zero] at k
  exact squeeze_zero' (.of_forall fun _ => norm_nonneg _)
    ((h.eventually_le_const (show (0 : ℝ) < 1 / 2 by norm_num)).mono fun _ hi =>
      short_pow _ _ hi) k

end

/-! ## Sharp mixed asymptotics for a single passage -/

variable {ι : Type} {l : Filter ι}

section
variable {Z : Type} [NormedAddCommGroup Z] [InnerProductSpace ℝ Z]

private lemma scaled_cross (f : Z × Z → Z × Z) (g : Z → Z) (t : ℝ) (z : Z × Z) :
    t • cross f z = right (fun w => t • ((f w).1 - g w.1)) z := by
  change _ = fderiv ℝ (t • (fun v => (f (z.1, v)).1 - g z.1)) z.2
  rw [fderiv_const_smul_field, Pi.smul_apply, fderiv_sub_const]
  rfl

/-- Differentiate the first component's expansion to get a
limit for the scaled mixed derivative. -/
private lemma expand_cross [FiniteDimensional ℝ Z] {x y : Z}
    {f : ι → Z × Z → Z × Z} {g : ι → Z → Z}
    {a : ι → Z → Op Z} {b : ι → Z → Z} {A : Z → Op Z} {B : Z → Z}
    {D : ι → Op Z} {t : ι → ℝ}
    (ha : CConv ω l x a A) (hb : CConv ω l y b B)
    (hd : Tendsto (fun i => t i • D i) l (𝓝 1))
    (he : CConv ω l (x, y)
      (fun i z => t i • ((f i z).1 - g i z.1 - a i z.1 (D i (b i z.2)))) (fun _ => 0)) :
    CConv ω l (x, y) (fun i z => t i • cross (f i) z)
      (fun z => A z.1 * fderiv ℝ B z.2) := by
  have h : CConv ω l (x, y) (fun i z => t i • ((f i z).1 - g i z.1))
      (fun z => A z.1 (B z.2)) := by
    have p := cc ha (fixed (contDiffAt_fst (p := (x, y))))
    have q := cc hb (fixed (contDiffAt_snd (p := (x, y))))
    refine (he.add (p.clm_apply ((cConv_const hd).clm_apply q))).congr
      (.of_forall fun _ => ?_) (.of_forall fun _ => (zero_add _).symm)
    rw [smul_apply, map_smul, ← smul_add, sub_add_cancel]
  refine (right_conv h).congr (.of_forall fun _ => scaled_cross ..) ?_
  filter_upwards [continuousAt_snd.eventually (aevent hb.contDiffAt)] with z hz
  exact (((A z.1).hasFDerivAt.comp z.2 (adiff hz).hasFDerivAt).fderiv.symm : _)

end

variable {P Z : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup Z] [InnerProductSpace ℝ Z] [CompleteSpace Z]
  {S : Saddle P Z} {A B : Station P Z} {x y : Z}

/-- Near-reference regime for mixed asymptotics. -/
structure Sharp (S : Saddle P Z) (l : Filter ι) (n : ι → ℕ) (p : ι → P) : Prop where
  scalar : S.d S.p0 = S.r • 1
  length : Tendsto n l atTop
  parameter : Tendsto p l (𝓝 S.p0)
  rate : Tendsto (fun i => (n i : ℝ) * ‖p i - S.p0‖) l (𝓝 0)

variable {n : ι → ℕ} {p : ι → P}

namespace Chart

variable (C : Chart S)
include C

lemma normalized (h : Sharp S l n p) :
    Tendsto (fun i => (S.r ^ n i)⁻¹ • adj (S.d (p i) ^ n i)) l (𝓝 1) := by
  have hf := (adiff (C.smooth_D true)).const_smul S.r⁻¹
  have hx : S.r⁻¹ • blockD S true S.p0 = 1 := by
    change S.r⁻¹ • adj (S.d S.p0) = 1
    rw [h.scalar, adj_smul, adj_one, inv_smul_smul₀ C.valid.pos.ne']
  simpa only [Pi.smul_apply, smul_pow, inv_pow, adj_pow, blockD] using
    near_one_pow hf hx h.parameter h.rate

variable [FiniteDimensional ℝ P] [FiniteDimensional ℝ Z]

lemma amp_conv {b : Bool} (ha : Branch S b A x) (hp : Tendsto p l (𝓝 S.p0)) :
    CConv ω l x (fun i => amp S b A (p i)) (amp S b A S.p0) :=
  (cConv_param (aevent (C.branch_info ha).amp_smooth) hp : _)

lemma sharp (ha : StableAt S A x) (hb : UnstableAt S B y)
    (h : Sharp S l n p) :
    CConv ω l (x, y)
      (fun i z => (S.r ^ n i)⁻¹ • cross (link S A B (n i) (p i)) z)
      (fun z => adj (ampD S false A S.p0 z.1) * ampD S true B S.p0 z.2) := by
  obtain ⟨c, hc, hc', hsq⟩ := rate C.valid.pos C.valid.lt
  have r := tiny_sq.mpr ((C.link_info ha hb).expansion hc hc')
  have e := r.weaken (pow_pos (C.valid.pos.trans hc) _) hsq
  have err := (specialize_conv e.conv h.length h.parameter).fst
  have a := ((C.amp_conv ha h.parameter).fderiv (k' := ω) le_top).clm adjL
  exact (expand_cross (f := fun i => link S A B (n i) (p i)) (g := fun i => A.v (p i))
    (D := fun i => adj (S.d (p i) ^ n i)) (t := fun i => (S.r ^ n i)⁻¹)
    a (C.amp_conv hb h.parameter) (C.normalized h) err : _)

end Chart

/-! ## Joining and its Schur complement

First, a calculation at a fixed index and parameter.
-/

namespace Schur

variable {Z : Type}

def lpos (b : Z × Z → Z) (z : Z × Z) := (z.1, b z)
def rpos (b : Z × Z → Z) (z : Z × Z) := (b z, z.2)

/-- Endpoint momenta after inserting the connector position `b`. -/
def patch (f g : Z × Z → Z × Z) (b : Z × Z → Z) (z : Z × Z) :=
  ((f (lpos b z)).1, (g (rpos b z)).2)

variable [NormedAddCommGroup Z]

/-- Mismatch. -/
def defect (f g : Z × Z → Z × Z) (v : (Z × Z) × Z) :=
  (g (v.2, v.1.2)).1 - (f (v.1.1, v.2)).2

variable [InnerProductSpace ℝ Z]
  {f g : Z × Z → Z × Z} {b : Z × Z → Z} {z : Z × Z}

/-- Derivative with respect to right endpoint. -/
private lemma defect_right (hd : DifferentiableAt ℝ (defect f g) (z, b z)) (u : Z) :
    dv (defect f g) (z, b z) ((0, u), 0) = cross g (rpos b z) u := by
  have v := (((Vary.const z.2 u z.1).prod (Vary.id z.2 u)).prod
    (Vary.const z.2 u (b z))).post hd
  have e := v.eq.symm
  unfold dv defect at e
  dsimp only at e
  rw [fderiv_sub_const] at e
  exact e

lemma formula (hf : DifferentiableAt ℝ f (lpos b z))
    (hd : DifferentiableAt ℝ (defect f g) (z, b z))
    (hb : DifferentiableAt ℝ b z)
    (he : ∀ᶠ w in 𝓝 z, defect f g (w, b w) = 0)
    (hi : (right (defect f g) (z, b z)).IsInvertible) :
    cross (patch f g b) z =
      cross f (lpos b z) * -(right (defect f g) (z, b z)).inverse *
        cross g (rpos b z) := by
  apply ContinuousLinearMap.ext
  intro u
  let v := dv b z (0, u)
  have eq : dv (defect f g) (z, b z) ((0, u), v) = 0 :=
    (((Vary.id z (0, u)).prod (Vary.of_diff hb (0, u))).chain (Vary.const _ _ 0) hd he : _)
  have e : right (defect f g) (z, b z) v = -cross g (rpos b z) u := by
    rw [right, partial_right hd, ← defect_right hd, eq_neg_iff_add_eq_zero]
    change fderiv ℝ _ _ (0, v) + fderiv ℝ _ _ ((0, u), 0) = 0
    rw [← map_add, Prod.mk_add_mk, zero_add, add_zero]
    exact eq
  have w := (Vary.const z.2 u z.1).prod (Vary.id z.2 u)
  have r := ((w.fst.prod (w.post hb)).post hf).fst.eq
  change cross (patch f g b) z u = (dv f (lpos b z) (0, v)).1 at r
  rw [r, dv_right hf, op_mul, op_mul]
  dsimp only
  congr 1
  apply hi.injective
  rw [e, neg_apply, map_neg, hi.self_apply_inverse]

variable [FiniteDimensional ℝ Z]

/-- The Schur product formula gives convergence on the **product**
scale. The middle factor comes from the implicit equation; the
two outer factors are the scaled mixed derivatives. -/
lemma patch_conv {x y q : Z}
    {f g : ι → Z × Z → Z × Z} {b : ι → Z × Z → Z} {d : Z → Z}
    {s t : ι → ℝ} {L R : Z × Z → Op Z}
    (hf : ∀ᶠ z in l ×ˢ 𝓝 (x, q), DifferentiableAt ℝ (f z.1) z.2)
    (hd : CConv ω l ((x, y), q) (fun i => defect (f i) (g i)) (fun v => d v.2))
    (hb : CConv ω l (x, y) b (fun _ => q))
    (he : ∀ᶠ z in l ×ˢ 𝓝 (x, y), defect (f z.1) (g z.1) (z.2, b z.1 z.2) = 0)
    (hi : (fderiv ℝ d q).IsInvertible)
    (hl : CConv ω l (x, q) (fun i z => s i • cross (f i) z) L)
    (hr : CConv ω l (q, y) (fun i z => t i • cross (g i) z) R) :
    CConv ω l (x, y) (fun i z => (s i * t i) • cross (patch (f i) (g i) (b i)) z)
      (fun z => L (z.1, q) * -(fderiv ℝ d q).inverse * R (q, z.2)) := by
  have hp := cConv_id.prodMk hb
  have h := cc (right_conv hd) hp
  have hm := (cc (fixed hi.contDiffAt_map_inverse) h).neg
  have pl := (fixed contDiffAt_fst).prodMk hb
  have pr := hb.prodMk (fixed contDiffAt_snd)
  refine (((cc hl pl).mul hm).mul (cc hr pr)).congr ?_ EventuallyEq.rfl
  filter_upwards [pl.tendsto_nhds.eventually hf,
    hp.tendsto_nhds.eventually hd.eventually_contDiffAt, hb.eventually_contDiffAt,
    germ_event he, h.tendsto.eventually (open_inv hi)] with z a c e w u
  rw [formula (b := b z.1) a (adiff c) (adiff e) w u, smul_mul_assoc,
    smul_mul_assoc, mul_smul_comm, ← mul_smul]
  rfl

end Schur

/-! ## Matching at the connector -/

variable {C : Connector P Z}

structure Route (S : Saddle P Z) (A : Station P Z) (x : Z)
    (C : Connector P Z) (B : Station P Z) (y : Z) : Prop where
  left : LinkInfo S A x C.un C.q
  right : LinkInfo S C.st C.q B y
  connector : Transverse S C

lemma Chart.route [FiniteDimensional ℝ P] [FiniteDimensional ℝ Z] (H : Chart S)
    (ha : StableAt S A x) (hc : Transverse S C) (hb : UnstableAt S B y) :
    Route S A x C B y :=
  ⟨H.link_info ha hc.unstable, H.link_info hc.stable hb, hc⟩

namespace Route

def middle (S : Saddle P Z) (A : Station P Z) (C : Connector P Z) (B : Station P Z)
    (n : ℕ) (w : P × Z × Z) :=
  bridge S A C B n w.1 w.2

def port (C : Connector P Z) (p : P) :=
  rootNear (C.gap p) C.q

def residual (S : Saddle P Z) (A : Station P Z) (C : Connector P Z) (B : Station P Z)
    (n : ℕ) (w : (P × Z × Z) × Z) :=
  mismatch S A C B n w.1.1 w.1.2 w.2

def west {P Z : Type} (w : (P × Z × Z) × Z) := (w.1.1, w.1.2.1, w.2)
def east {P Z : Type} (w : (P × Z × Z) × Z) := (w.1.1, w.2, w.1.2.2)

section
omit [CompleteSpace Z]
variable {w : (P × Z × Z) × Z}
lemma smooth_w : ContDiffAt ℝ ω west w :=
  contDiffAt_fst.fst.prodMk (contDiffAt_fst.snd.fst.prodMk contDiffAt_snd)
lemma smooth_e : ContDiffAt ℝ ω east w :=
  contDiffAt_fst.fst.prodMk (contDiffAt_snd.prodMk contDiffAt_fst.snd.snd)
end

variable [FiniteDimensional ℝ P] [FiniteDimensional ℝ Z] (h : Route S A x C B y)
include h

lemma gap_conv :
    CConv ω atTop ((S.p0, x, y), C.q) (residual S A C B)
      (fun w => C.gap w.1.1 w.2) := by
  let t := ((S.p0, x, y), C.q)
  have a := cc h.left.conv (fixed (smooth_w (w := t)))
  have b := cc h.right.conv (fixed (smooth_e (w := t)))
  exact (b.fst.sub a.snd : _)

lemma solution :
    ImplicitConv ω atTop (S.p0, x, y) C.q (residual S A C B)
      (fun w => C.gap w.1.1 w.2) (middle S A C B) (fun w => port C w.1) :=
  (h.gap_conv.implicit le_top h.connector.zero h.connector.invertible : _)

lemma port_eq : port C S.p0 = C.q := h.solution.center

lemma tends :
    Tendsto (fun i => middle S A C B i.1 i.2)
      (atTop ×ˢ 𝓝 (S.p0, x, y)) (𝓝 C.q) :=
  retarget h.solution.conv.tendsto h.port_eq

lemma west_tends :
    Tendsto (fun i => (i.1, west (i.2, middle S A C B i.1 i.2)))
      (atTop ×ˢ 𝓝 (S.p0, x, y)) (atTop ×ˢ 𝓝 (S.p0, x, C.q)) :=
  tendsto_fst.prodMk
    (smooth_w.continuousAt.tendsto.comp (tendsto_snd.prodMk_nhds h.tends) : _)

lemma east_tends :
    Tendsto (fun i => (i.1, east (i.2, middle S A C B i.1 i.2)))
      (atTop ×ˢ 𝓝 (S.p0, x, y)) (atTop ×ˢ 𝓝 (S.p0, C.q, y)) :=
  tendsto_fst.prodMk
    (smooth_e.continuousAt.tendsto.comp (tendsto_snd.prodMk_nhds h.tends) : _)

lemma spans : ∀ᶠ i in atTop ×ˢ 𝓝 (S.p0, x, y),
    Spans (passage S A B (2 * i.1) i.2.1) i.2.2 (double S A C B i.1 i.2.1 i.2.2) := by
  filter_upwards [h.west_tends.eventually h.left.gen,
    h.east_tends.eventually h.right.gen, h.solution.solves] with i a b e
  rw [double, spans_iff, two_mul, Function.iterate_add_apply]
  have eq := (sub_eq_zero.mp e).symm
  let F := (S.f i.2.1)^[i.1]
  exact ((congrArg F (spans_iff.mp a.spans)).trans
    ((congrArg (fun w => F (C.g i.2.1 (middle S A C B i.1 i.2, w))) eq).trans
      (spans_iff.mp b.spans)) : _)

lemma decay (c : ℝ) (hc : S.r < c) (hc' : c < 1) :
    Tiny c (S.p0, x, y) (fun k z => double S A C B k z.1 z.2 - ends A B z) := by
  have t := cConv_id.prodMk h.solution.conv
  have a := cc (h.left.rate hc hc') (t.post (fixed smooth_w))
    (congrArg (fun v => west ((S.p0, x, y), v)) h.port_eq)
  have b := cc (h.right.rate hc hc') (t.post (fixed smooth_e))
    (congrArg (fun v => east ((S.p0, x, y), v)) h.port_eq)
  simp only [double]
  exact (a.fst.prodMk b.snd : _)

open Schur

lemma through (hn : Tendsto n l atTop) (hp : Tendsto p l (𝓝 S.p0))
    {t : ι → ℝ} {L R : Z × Z → Op Z}
    (hl : CConv ω l (x, C.q)
      (fun i z => t i • cross (link S A C.un (n i) (p i)) z) L)
    (hr : CConv ω l (C.q, y)
      (fun i z => t i • cross (link S C.st B (n i) (p i)) z) R) :
    CConv ω l (x, y)
      (fun i z => (t i * t i) • cross (double S A C B (n i) (p i)) z)
      (fun z => L (z.1, C.q) * -(fderiv ℝ (C.gap S.p0) C.q).inverse * R (C.q, z.2)) := by
  let f i := link S A C.un (n i) (p i)
  let g i := link S C.st B (n i) (p i)
  let b i := bridge S A C B (n i) (p i)
  have dbl (i) : double S A C B (n i) (p i) = patch (f i) (g i) (b i) :=
    funext fun _ => by rw [double]; rfl
  simp only [dbl]
  refine patch_conv ?_ ?_ ?_ ?_ h.connector.invertible hl hr
  · exact (specialize_conv h.left.conv hn hp).eventually_contDiffAt.mono fun _ => adiff
  · let w := ((x, y), C.q)
    have a := ((cConv_const (k := ω) hp).prodMk (fixed (contDiffAt_fst (p := w)))).prodMk
      (fixed contDiffAt_snd)
    exact (cc (h.gap_conv.reindex hn) a : _)
  · exact (specialize_conv h.solution.conv hn hp).congr
      (.of_forall fun _ => rfl) (.of_forall fun _ => h.port_eq.symm)
  · have u : Tendsto (fun z => (n z.1, p z.1, z.2)) (l ×ˢ 𝓝 (x, y))
        (atTop ×ˢ 𝓝 (S.p0, x, y)) :=
      ((hn.comp tendsto_fst).prodMk ((hp.comp tendsto_fst).prodMk_nhds tendsto_snd) : _)
    exact (u.eventually h.solution.solves : _)

end Route

private lemma regroup {R : Type} [Ring R] (a b c d k : R) :
    a * (-(b * (k * c)) * d) = a * b * -k * (c * d) := by
  simp only [neg_mul, mul_neg, mul_assoc]

lemma Chart.double_info [FiniteDimensional ℝ P] [FiniteDimensional ℝ Z] (H : Chart S)
    (ha : StableAt S A x) (hc : Transverse S C) (hb : UnstableAt S B y) :
    DoubleInfo S A x C B y := by
  have h := H.route ha hc hb
  refine ⟨H.passage_limit ha hb h.spans h.decay, ?_⟩
  intro scalar ι l n p hn hp hr
  have sh : Sharp S l n p := ⟨scalar, hn, hp, hr⟩
  refine (h.through hn hp (t := fun i => (S.r ^ n i)⁻¹)
    (H.sharp ha hc.unstable sh) (H.sharp hc.stable hb sh)).congr
    (.of_forall fun i => ?_) (.of_forall fun z => ?_)
  · rw [two_mul, pow_add, mul_inv]
  · exact (regroup (adj (ampD S false A S.p0 z.1)) (ampD S true C.un S.p0 C.q)
      (adj (ampD S false C.st S.p0 C.q)) (ampD S true B S.p0 z.2)
      (fderiv ℝ (C.gap S.p0) C.q).inverse : _)

end OAI.MathematicalPhysics.NewtonianGravity.Two.U.Transmit.Construction

/-!
# Symmetries and assembly

For covariance under mirrors (e.g., a reversing involution), we don't need
equivariance of a local chart: tracking and uniqueness characterize the links.
-/

namespace OAI.MathematicalPhysics.NewtonianGravity.Two.U.Transmit
namespace Construction

open Filter Set
open scoped Topology OAI.MathematicalPhysics.NewtonianGravity.FastNormed

variable {P Z : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup Z] [InnerProductSpace ℝ Z]
  {S : Saddle P Z} {R : Mirror P Z} {r b b' : Bool}
  {A A' B B' : Station P Z} {x y : Z}

/-! ## Half passages in the mirror

A semiconjugacy or reversing symmetry maps station orbits accordingly.
Applying continuity at the saddle to an infinite orbit, it must fix
the saddle (at the reference parameter). This lets us recognize the
transported finite passages individually at each end: deep inside,
their orbits are in any specified saddle neighborhood, so the tracking
criterion of `Arm` applies.
-/

private lemma semiconj_either {Z : Type} {f : M Z} {g : Z × Z → Z × Z}
    (h : Function.Semiconj g f (either r f)) (b : Bool) :
    Function.Semiconj g (either b f) (either (r ^^ b) f) := by
  cases b
  · cases r <;> exact h
  intro z
  have e : (either r f) (g (f.symm z)) = g z := by rw [← h, f.apply_symm_apply]
  have t := (either r f).eq_symm_apply.mpr e
  cases r <;> exact t

section
variable (h : Acts S r R) (ha : Mirrors S R b b' A x A') (e : (r ^^ b) = b')
include h ha e

private lemma walk :
    ∀ᶠ p in 𝓝 S.p0, ∀ n t u,
      (ofBranch ha.tgt).walk n p (R.pos t, R.mom u) =
        R.h p ((ofBranch ha.src).walk n p (t, u)) := by
  filter_upwards [h.intertwine, ha.station] with p hp hs n t u
  subst b'
  exact ((semiconj_either hp b).iterate_right n (A.g p (t, u))).trans
    (congrArg _ (hs (t, u))) |>.symm

private lemma center_tends :
    Tendsto (Function.uncurry R.h) (𝓝 (S.p0, S.o S.p0)) (𝓝 (S.o S.p0)) := by
  have a := h.continuous.tendsto.comp
    (tendsto_const_nhds.prodMk_nhds (ofBranch ha.src).tends_pin)
  refine retarget h.continuous (tendsto_nhds_unique a ?_)
  refine (ofBranch ha.tgt).tends_pin.congr (fun n => ?_)
  have q := (walk h ha e).self_of_nhds n x (A.v S.p0 x)
  rw [ha.center] at q
  exact q

variable [FiniteDimensional ℝ P] [FiniteDimensional ℝ Z]

private lemma track {ι : Type} {l : Filter ι} {p : ι → P} {q w : ι → Z} {J : ι → Set ℕ}
    (hf : Family S.p0 S.f)
    (hp : Tendsto p l (𝓝 S.p0)) (hq : Tendsto q l (𝓝 x))
    (ht : (ofBranch ha.src).Tracks l p q J w) :
    (ofBranch ha.tgt).Tracks l p (R.pos ∘ q) J (R.mom ∘ w) := by
  have hw := h.mom.continuousAt.tendsto.comp (ht.tendsto hq)
  refine Tip.tracks_of hf hp (h.pos.continuousAt.tendsto.comp hq)
    (retarget hw ha.center) ?_
  intro V hV
  have g := (center_tends h ha e) hV
  rw [nhds_prod_eq, mem_map, mem_prod_iff] at g
  obtain ⟨_, hs, U, hu, g⟩ := g
  obtain ⟨a, ha'⟩ := ht.inside hq U hu
  refine ⟨a, ?_⟩
  filter_upwards [ha', hp hs, hp.eventually (walk h ha e)] with i hi hpi eq j hj hj'
  rw [Function.comp_apply, Function.comp_apply, eq]
  exact g (show (p i, _) ∈ _ from ⟨hpi, hi j hj hj'⟩)

end

namespace Chart

variable [FiniteDimensional ℝ P] [FiniteDimensional ℝ Z] [CompleteSpace Z] (H : Chart S)
include H

lemma mirror_branch (h : Acts S r R) (ha : Mirrors S R b (r ^^ b) A x A') :
    ∀ᶠ z : P × Z in 𝓝 (S.p0, x), A'.v z.1 (R.pos z.2) = R.mom (A.v z.1 z.2) := by
  have hw := h.mom.continuousAt.tendsto.comp ha.src.smooth.continuousAt.tendsto
  have i := tendsto_id (x := 𝓝 (S.p0, x))
  refine (H.unique ha.tgt i.fst_nhds
    (h.pos.continuousAt.tendsto.comp i.snd_nhds)
    (retarget hw ha.center) ?_).mono fun _ he => he.symm
  refine ((center_tends h ha rfl).comp (tendsto_snd.fst_nhds.prodMk_nhds ha.src.tendsto)).congr' ?_
  filter_upwards [tendsto_snd.fst_nhds.eventually (walk h ha rfl)] with z hz
  exact (hz z.1 z.2.2 (A.v z.2.1 z.2.2)).symm

end Chart

/-! ## Oriented links

To handle commuting and reversing symmetries uniformly, read the momentum
pairs in traversal order (for reverse traversal: swap the two momenta;
for a double link, also swap the sublinks and switch connector sides).
-/

def one (S : Saddle P Z) (b : Bool) (A B : Station P Z)
    (n : ℕ) (p : P) (x y : Z) : Z × Z :=
  match b with
  | false => link S A B n p (x, y)
  | true => (link S B A n p (y, x)).swap

namespace Chart

variable [FiniteDimensional ℝ P] [FiniteDimensional ℝ Z] [CompleteSpace Z] (H : Chart S)
include H

section
variable {ι : Type} {l : Filter ι} {n : ι → ℕ} {p : ι → P} {s t u v : ι → Z}

private lemma identify (ha : StableAt S A x) (hb : UnstableAt S B y)
    (hn : Tendsto n l atTop) (hp : Tendsto p l (𝓝 S.p0))
    (hs : Tendsto s l (𝓝 x)) (ht : Tendsto t l (𝓝 y))
    (hu : (ofBranch ha).Tracks l p s (fun i => Iic (n i / 2)) u)
    (hv : (ofBranch hb).Tracks l p t (fun i => Iic (n i / 2)) v)
    (he : ∀ᶠ i in l,
      (ofBranch ha).walk (n i) (p i) (s i, u i) = (ofBranch hb).walk 0 (p i) (t i, v i)) :
    ∀ᶠ i in l, link S A B (n i) (p i) (s i, t i) = (u i, v i) := by
  have r : Tracking (ofBranch ha) (ofBranch hb) := H.tracking ha hb
  refine (r.forced (x := fun i => (u i, v i))
    (hn.prodMk (hp.prodMk_nhds (hs.prodMk_nhds ht))) ?_).mono fun _ e => e.symm
  intro ε hε
  filter_upwards [hu ε hε, hv ε hε, he] with i a b e
  exact ⟨spans_iff.mpr e, a, b⟩

private lemma identify_one (ha : Branch S b A x) (hb : Branch S (!b) B y)
    (hn : Tendsto n l atTop) (hp : Tendsto p l (𝓝 S.p0))
    (hs : Tendsto s l (𝓝 x)) (ht : Tendsto t l (𝓝 y))
    (hu : (ofBranch ha).Tracks l p s (fun i => Iic (n i / 2)) u)
    (hv : (ofBranch hb).Tracks l p t (fun i => Iic (n i / 2)) v)
    (he : ∀ᶠ i in l,
      (ofBranch ha).walk (n i) (p i) (s i, u i) = (ofBranch hb).walk 0 (p i) (t i, v i)) :
    ∀ᶠ i in l, one S b A B (n i) (p i) (s i) (t i) = (u i, v i) := by
  cases b
  · exact H.identify ha hb hn hp hs ht hu hv he
  · refine (H.identify hb ha hn hp ht hs hv hu ?_).mono fun _ e => congrArg Prod.swap e
    exact he.mono fun i e =>
      (iter (S.f (p i)) (n i)).eq_symm_apply.mp e.symm

end

lemma mirror_one (h : Acts S r R)
    (ha : Mirrors S R false r A x A')
    (hb : Mirrors S R true (!r) B y B') :
    ∀ᶠ i : Idx P Z in atTop ×ˢ 𝓝 (S.p0, x, y),
      one S r A' B' i.1 i.p (R.pos i.left) (R.pos i.right) =
        Prod.map R.mom R.mom (link S A B i.1 i.p i.2.2) := by
  have t : Tracking (ofBranch ha.src) (ofBranch hb.src) := H.tracking ha.src hb.src
  have p := germ_p (ofBranch ha.src) (ofBranch hb.src)
  have s := germ_left (ofBranch ha.src) (ofBranch hb.src)
  have u := germ_right (ofBranch ha.src) (ofBranch hb.src)
  have ea : (r ^^ false) = r := by cases r <;> rfl
  have eb : (r ^^ true) = !r := by cases r <;> rfl
  refine (H.identify_one ha.tgt hb.tgt tendsto_fst p
    (h.pos.continuousAt.tendsto.comp s) (h.pos.continuousAt.tendsto.comp u)
    (track h ha ea H.valid.family p s t.left)
    (track h hb eb H.valid.family p u t.right) ?_ : _)
  filter_upwards [t.spans, p.eventually (walk h ha ea), p.eventually (walk h hb eb)]
    with i span wa wb
  simp only [Function.comp_apply, wa, wb]
  exact (congrArg _ (spans_iff.mp span) : _)

end Chart

/-! ## Two links

A stitch is a double passage with momentum matching at the connector.
Uniqueness of stitches uses uniqueness in the implicit function theorem
for the connector position (the root `bridge`). In transporting the two
links we get a stitch, so it is identified with the double link on the
target side.
-/

variable {C C' : Connector P Z}

def two (S : Saddle P Z) (b : Bool) (A : Station P Z) (C : Connector P Z)
    (B : Station P Z) (n : ℕ) (p : P) (x y : Z) : Z × Z :=
  match b with
  | false => double S A C B n p (x, y)
  | true => (double S B C A n p (y, x)).swap

def side {P Z : Type} (C : Connector P Z) (b : Bool) :=
  match b with
  | false => C.st
  | true => C.un

private lemma on_side (h : Transverse S C) (b : Bool) :
    Branch S b (side C b) C.q ∧
      (side C b).v S.p0 C.q = C.stable S.p0 C.q := by
  cases b
  · exact ⟨h.stable, rfl⟩
  · exact ⟨h.unstable, (sub_eq_zero.mp h.zero).symm⟩

private lemma mirror_side (hc : MirrorsConnector S R C C') (b b' : Bool) :
    Mirrors S R b b' (side C b) C.q (side C' b') := by
  obtain ⟨s, e⟩ := on_side hc.src b
  obtain ⟨t, e'⟩ := on_side hc.tgt b'
  refine ⟨s, by rwa [hc.position], ?_, ?_⟩
  · cases b <;> cases b' <;> exact hc.station
  · rw [e, hc.center, hc.position, e']

def Stitch (S : Saddle P Z) (b : Bool) (A : Station P Z) (C : Connector P Z)
    (B : Station P Z) (n : ℕ) (p : P) (x y q : Z) (v : Z × Z) : Prop :=
  ∃ w, one S b A (side C (!b)) n p x q = (v.1, w) ∧
    one S b (side C b) B n p q y = (w, v.2)

omit [NormedAddCommGroup P] [NormedSpace ℝ P] in
private lemma flip {n : ℕ} {p : P} {q : Z} {v : Z × Z}
    (h : Stitch S true A C B n p x y q v) :
    Stitch S false B C A n p y x q v.swap := by
  obtain ⟨w, hw, hw'⟩ := h
  exact ⟨w, congrArg Prod.swap hw', congrArg Prod.swap hw⟩

variable [FiniteDimensional ℝ P] [FiniteDimensional ℝ Z] [CompleteSpace Z]

namespace Route

lemma stitched (h : Route S A x C B y) :
    ∀ᶠ i : Idx P Z in atTop ×ˢ 𝓝 (S.p0, x, y),
      Stitch S false A C B i.1 i.p i.left i.right (middle S A C B i.1 i.2)
        (double S A C B i.1 i.p i.2.2) := by
  filter_upwards [h.solution.solves] with i e
  rw [double]
  exact ⟨_, rfl, Prod.ext (sub_eq_zero.mp e) rfl⟩

lemma stitched_unique (h : Route S A x C B y) :
    ∀ᶠ i in atTop ×ˢ 𝓝 ((S.p0, x, y), C.q), ∀ v,
      Stitch S false A C B i.1 i.2.1.1 i.2.1.2.1 i.2.1.2.2 i.2.2 v →
        double S A C B i.1 i.2.1.1 i.2.1.2 = v := by
  filter_upwards [h.solution.unique] with i un
  obtain ⟨n, ⟨p, s, t⟩, q⟩ := i
  dsimp only at *
  rintro v ⟨w, a, d⟩
  change link S A C.un n p (s, q) = _ at a
  change link S C.st B n p (q, t) = _ at d
  have e : q = Choice.bridge S A C B n p (s, t) := un (sub_eq_zero.mpr
    ((congrArg Prod.fst d).trans (congrArg Prod.snd a).symm))
  subst q
  rw [double]
  exact Prod.ext (congrArg Prod.fst a : _) (congrArg Prod.snd d : _)

end Route

namespace Chart

variable (H : Chart S)
include H

private lemma identify_two
    (ha : Branch S b A x) (hc : Transverse S C) (hb : Branch S (!b) B y)
    {ι : Type} {l : Filter ι} {n : ι → ℕ} {p : ι → P} {s t q : ι → Z} {v : ι → Z × Z}
    (hn : Tendsto n l atTop) (hp : Tendsto p l (𝓝 S.p0))
    (hs : Tendsto s l (𝓝 x)) (ht : Tendsto t l (𝓝 y)) (hq : Tendsto q l (𝓝 C.q))
    (e : ∀ᶠ i in l, Stitch S b A C B (n i) (p i) (s i) (t i) (q i) (v i)) :
    ∀ᶠ i in l, two S b A C B (n i) (p i) (s i) (t i) = v i := by
  cases b
  · have g := hn.prodMk ((hp.prodMk_nhds (hs.prodMk_nhds ht)).prodMk_nhds hq)
    filter_upwards [g.eventually (H.route ha hc hb).stitched_unique, e] with i u s
    exact u _ s
  · have g := hn.prodMk ((hp.prodMk_nhds (ht.prodMk_nhds hs)).prodMk_nhds hq)
    filter_upwards [g.eventually (H.route hb hc ha).stitched_unique, e] with i u s
    exact (congrArg Prod.swap (u _ (flip s)) : _)

lemma mirror_two (h : Acts S r R)
    (ha : Mirrors S R false r A x A')
    (hc : MirrorsConnector S R C C')
    (hb : Mirrors S R true (!r) B y B') :
    ∀ᶠ i : Idx P Z in atTop ×ˢ 𝓝 (S.p0, x, y),
      two S r A' C' B' i.1 i.p (R.pos i.left) (R.pos i.right) =
        Prod.map R.mom R.mom (double S A C B i.1 i.p i.2.2) := by
  have t := H.route ha.src hc.src hb.src
  let a := ofBranch ha.src
  let d := ofBranch hb.src
  have q := retarget (h.pos.continuousAt.tendsto.comp t.tends) hc.position
  refine H.identify_two ha.tgt hc.tgt hb.tgt tendsto_fst (germ_p a d)
    (h.pos.continuousAt.tendsto.comp (germ_left a d))
    (h.pos.continuousAt.tendsto.comp (germ_right a d)) q ?_
  filter_upwards [t.stitched,
    t.west_tends.eventually (H.mirror_one h ha (mirror_side hc ..)),
    t.east_tends.eventually (H.mirror_one h (mirror_side hc ..) hb)]
    with i s west east
  obtain ⟨w, l, k⟩ := s
  exact ⟨R.mom w, west.trans (congrArg (Prod.map R.mom R.mom) l : _),
    east.trans (congrArg (Prod.map R.mom R.mom) k : _)⟩

lemma result : TransmissionAt S where
  branch ha := H.branch_info ha
  continue_branch hg hl ht := H.continue_branch hg hl ht
  amp_transport ha hb n e := ((H.flight ha).transport (H.flight hb) n e : _)
  single ha hb := H.link_info ha hb
  via ha hc hb := H.double_info ha hc hb
  mirror_branch h ha := H.mirror_branch h ha
  link_comm h ha hb := (H.mirror_one h ha hb : _)
  link_rev h ha hb := (H.mirror_one h ha hb).mono fun _ e => (congrArg Prod.swap e : _)
  double_comm h ha hc hb := (H.mirror_two h ha hc hb : _)
  double_rev h ha hc hb := (H.mirror_two h ha hc hb).mono fun _ e => (congrArg Prod.swap e : _)

end Chart
end Construction

public theorem transmission : Transmission := by
  refine ⟨localDwell.toFrameExtension, ?_⟩
  intro P Z _ _ _ _ _ _ _ S hs
  obtain ⟨w, u, g⟩ := localDwell.chart hs
  exact Construction.Chart.result ⟨hs, w, u, g⟩

open Filter
open scoped Topology

/-- In particular, a branch tends to the saddle, even on a neighborhood
(in both parameters and graph position). -/
public theorem Branch.converges
    {P Z : Type} [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P]
    [NormedAddCommGroup Z] [InnerProductSpace ℝ Z] [FiniteDimensional ℝ Z] [CompleteSpace Z]
    {S : Saddle P Z} {b : Bool} {A : Station P Z} {x : Z}
    (ha : Branch S b A x) (hs : Valid S) :
    ∀ᶠ z : P × Z in 𝓝 (S.p0, x), Tendsto (saddleOrbit S b A z.1 z.2) atTop (𝓝 (S.o z.1)) :=
  ((transmission.forSaddle hs).branch ha).orbit.eventually.mono
    fun _ h => h.tendsto_center

end OAI.MathematicalPhysics.NewtonianGravity.Two.U.Transmit
