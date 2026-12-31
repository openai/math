module
public import OAI.MathematicalPhysics.NavierStokes.ReturningProfiles.Locking.HorizonStage
public import OAI.MathematicalPhysics.NavierStokes.StableCascade.FrameRegistration.Raw.Circuit
public import OAI.MathematicalPhysics.NavierStokes.Singularities.Assembly.Notation
import OAI.MathematicalPhysics.NavierStokes.StableCascade.FrameRegistration.Strings.TransportOnSealStrip
import OAI.MathematicalPhysics.NavierStokes.ReturningProfiles.Locking.Sec.Stencil
import OAI.Analysis.Harmonic.SolidHarmonic.HarmProof.ColOperators
import OAI.Analysis.AsymptoticField.Tropical.LargeParameterEstimates
import OAI.Analysis.AsymptoticField.Tropical.NormRules


open OAI.Analysis.AsymptoticField.Hyperfinite OAI.Analysis.AsymptoticField.SeparatedParameters
open OAI.Analysis.AsymptoticField.Tropical OAI.Analysis.AsymptoticField.ValuationHistory
open OAI.Analysis.Harmonic.SolidHarmonic OAI.Analysis.VectorCalculus
open OAI.MathematicalPhysics.NavierStokes.StableCascade
open scoped OAI.Analysis.NormEstimates

noncomputable section

/-!
## The registration wires as linear maps

At a time, read the beat and motion data from registration
(`audition`). Uniformly in time these are linear and cost [800]
in operator norm.

* Linearity: right through the integrals. This uses choosing
  linear representatives for beacon and start reads and
  timestamp-wise linear ones for pre/post.
* Cost: now simply by comparison of these data (not intermediate
  pre/post prices) to their modeled counterparts.
-/

namespace OAI.MathematicalPhysics.NavierStokes.ReturningProfiles.Locking.Horizon

open Analysis.AsymptoticField StableCascade.FrameRegistration Raw Mask
open scoped FastCol Analysis.NormEstimates.FastNormed Analysis.Harmonic.SolidHarmonic.FastRealJet

variable [Scale] [pr : Params] [Registry] {i : ℕ}

def audition (s : Radio i) (t : ℝ) (k : Raw.Jet) :=
  (s.θ k,
   (cut 0.102 (Age.R.last i) t (s.place k t),
    cut 0.102 (Age.R.last i) t (s.slide k t)),
   (s.σ k • cut 0.102 (Age.R.last i) t (walk i t),
    s.σ k • cut 0.102 (Age.R.last i) t (walkRate i t)))

def integrated {E : Type} [AddCommGroup E] [Module ℝ E]
    (L : ℝ → E →ₗ[ℝ] Triple ℝ)
    (hc : ∀ k, IsCad (fun t => L t k)) (a b : ℝ) : E →ₗ[ℝ] Triple ℝ :=
  (Cad.ii a b).toLinearMap.comp
    ({ toFun := fun k => .mk _ (hc k)
       map_add' := fun _ _ => Cad.ext fun t => map_add (L t) ..
       map_smul' := fun _ _ => Cad.ext fun t => map_smul (L t) .. } : E →ₗ[ℝ] Cad (Triple ℝ))

def gated (t last : ℝ) : Triple ℝ →ₗ[ℝ] Triple ℝ where
  toFun := cut 0.102 last t
  map_add' := by unfold cut; split <;> simp
  map_smul' := by unfold cut; split <;> simp

open LinearMap in
theorem audition_linear (s : Radio i) (t : ℝ) : IsLinearMap ℝ (audition s t) :=
  let θ := (fst _ _ _).comp s.receive.toLinearMap
  let σ : Raw.Jet →ₗ[ℝ] ℝ :=
    (fst _ _ _).comp ((fst _ _ _).comp ((snd _ _ _).comp θ))
  let launch := (snd _ _ _).comp s.receive.toLinearMap
  let panel u := (Cad.eval u).toLinearMap.prod θ
  let read u := ((s.pre_lin (dial i u)).mk' _).comp (panel u)
  let pen1 u := launch + integrated read (fun k => s.flick_read.cad (k, 0)) 0.102 (dial i u)
  let speed u := ((s.post_lin (dial i u)).mk' _).comp ((panel u).prod (pen1 u))
  let slide u := speed u - σ.smulRight (walkRate i u)
  let place := launch - σ.smulRight (walkStart i) +
    integrated slide s.slide_cad 0.102 (dial i t)
  let c := gated t (Age.R.last i)
  let motion := (c.comp place).prod (c.comp (slide t))
  let z := (σ.smulRight (c (walk i t))).prod (σ.smulRight (c (walkRate i t)))
  (θ.prod (motion.prod z)).isLinear

variable [Beacon]
open Beacon Registry

def listen (t : Tm) (k : Fields) :=
  (beat k,
   (cut 0.102 Age.last t (TF k t),
    cut 0.102 Age.last t (TF' k t)),
   ((beat k).sigma • cut 0.102 Age.last t (Z t),
    (beat k).sigma • cut 0.102 Age.last t (Z' t)))

variable [Score] [Anchor] [Law] {s : ∀ i, Radio i}

lemma faithful (hs : Tunable s)
    (t : RepresentativeSequence ℝ) {k₀} {k : Fields} (hk : Represents k₀ k) :
    Represents (fun i => audition (s i) (t i) (k₀ i)) (listen (Hyper.mk t) k) := by
  obtain ⟨h, mv, mx⟩ := hs.faithful hk
  have ht : Represents t (Hyper.mk t) := rfl
  have hσ := h.snd.fst.fst
  exact h.prod
    (((represents_on ht mark mark_last (mx ht)).prod (represents_on ht mark mark_last (mv ht))).prod
      ((hσ.smul (represents_on ht mark mark_last (matches_walk ht))).prod
        (hσ.smul (represents_on ht mark mark_last (matches_walkRate ht)))))

variable [HarmonicTransfer.FarApart] [Price]

lemma cost (t : Tm) {k : Fields} (hk : ‖k‖ ≤ 1) :
    ‖listen t k‖ < stepFee 800 := by
  unfold listen cut
  split
  · rw [TF, TF', MCad.sub_apply, MCad.sub_apply, MCad.smul_apply, MCad.smul_apply]
    trop [hk, Strings.beat_norm k, Law.T_norm, Law.T'_norm, Law.Z_norm, Law.Z'_norm,
      MCad.norm_apply_le Z t, MCad.norm_apply_le Z' t, MCad.norm_apply_le (T k) t,
      MCad.norm_apply_le (T' k) t]
  · rw [smul_zero]
    trop [hk, Strings.beat_norm k]

lemma unit (hs : Tunable s) :
    Ev i, ∀ (t) (k : Raw.Jet), ‖k‖ ≤ 1 → ‖audition (s i) t k‖ ≤ PhysicalCascade.big 800 i := by
  rw [holds_all]
  intro t
  rw [holds_all]
  intro k₀
  rw [holds_imp]
  intro h
  obtain ⟨k, hk⟩ := (poly_iff_represents (X := Fields)).mp (PolyGrowth.of_le_const 1 h)
  have hc : ‖k‖ ≤ 1 := by
    rw [← Real.exp_zero, hk.norm_le_exp_iff, scalePower_zero]
    exact Growth.of_le' h
  exact ((faithful hs t hk).eventually_lt (cost _ hc)).mono fun _ h => h.le

omit [Scale] pr [Registry] [Beacon] [Score] [Anchor] [Law] [HarmonicTransfer.FarApart] [Price] in
lemma rescale {E F : Type} [NormedAddCommGroup E] [NormedAddCommGroup F]
    [NormedSpace ℝ E] [NormedSpace ℝ F] {f : E → F} {C : ℝ}
    (hf : IsLinearMap ℝ f) (h : ∀ x, ‖x‖ ≤ 1 → ‖f x‖ ≤ C) (x : E) :
    ‖f x‖ ≤ C * ‖x‖ := by
  by_cases z : x = 0
  · rw [z, hf.map_zero, norm_zero, norm_zero, mul_zero]
  have p := norm_pos_iff.mpr z
  have q := h (‖x‖⁻¹ • x) (by
    rw [norm_smul, Real.norm_of_nonneg (by positivity), inv_mul_cancel₀ p.ne'])
  rw [hf.map_smul, norm_smul, Real.norm_of_nonneg (by positivity), inv_mul_le_iff₀ p,
    mul_comm] at q
  exact q

theorem audition_price (hs : Tunable s) :
    Ev i, ∀ t k, ‖audition (s i) t k‖ ≤ PhysicalCascade.big 800 i * ‖k‖ :=
  (unit hs).mono fun _ h t => rescale (audition_linear _ _) (h t)

end OAI.MathematicalPhysics.NavierStokes.ReturningProfiles.Locking.Horizon

/-!
## Secant bills within constant factors

When working with sequences of forks along the ultrafilter,
`Tally P A x` prices both the values and the secants at constant
times A.

For instance, `Tally P 1` has all closure properties under smooth
(non-indexed) finite-dimensional operations. It also acts on
`Tally P A` (scalar and linear actions).
-/

namespace OAI.MathematicalPhysics.NavierStokes.ReturningProfiles.Locking.Horizon

open Analysis.AsymptoticField Filter

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

def Tally (P : RepresentativeSequence Sec) (A : RepresentativeSequence ℝ) (x : RepresentativeSequence (Fork → E)) : Prop :=
  ∃ C : ℝ, 0 ≤ C ∧ Ev i, 0 ≤ A i ∧ (P i).Load (C * A i) (C * A i) (x i)

namespace Tally

variable {P : RepresentativeSequence Sec} {A B : RepresentativeSequence ℝ} {x y : RepresentativeSequence (Fork → E)}

theorem mono (h : Tally P A x) (w : Ev i, A i ≤ B i) : Tally P B x := by
  obtain ⟨C, hc, ev⟩ := h
  refine ⟨C, hc, ?_⟩
  filter_upwards [ev, w] with i e a
  have m := mul_le_mul_of_nonneg_left a hc
  exact ⟨e.1.trans a, e.2.weaken m m⟩

theorem congr (h : Tally P A x) (w : Ev i, ∀ b, y i b = x i b) : Tally P A y := by
  obtain ⟨C, hc, ev⟩ := h
  refine ⟨C, hc, ?_⟩
  filter_upwards [ev, w] with i e a
  rw [funext a]
  exact e

theorem of_exact (ev : Ev i, (P i).Load (A i) (A i) (x i)) :
    Tally P A x :=
  ⟨1, zero_le_one, ev.mono fun i h => by rw [one_mul]; exact ⟨h.nonneg.2, h⟩⟩

theorem static {z : RepresentativeSequence E} (h : Ev i, ‖z i‖ ≤ A i) : Tally P A (fun i _ => z i) :=
  of_exact (h.mono fun _ a =>
    ⟨fun _ => a, (Sec.Bill.const _).weaken ((norm_nonneg _).trans a)⟩)

theorem bounded {z : RepresentativeSequence E} {C : ℝ} (h : Ev i, ‖z i‖ ≤ C) :
    Tally P 1 (fun i _ => z i) := by
  obtain ⟨_, a⟩ := h.exists
  have c := (norm_nonneg _).trans a
  exact ⟨C, c, h.mono fun _ g => by
    rw [Pi.one_apply, mul_one]
    exact ⟨zero_le_one, fun _ => g, (Sec.Bill.const _).weaken c⟩⟩

theorem const (x : E) : Tally P 1 (fun _ _ => x) :=
  bounded (.of_forall fun _ => le_rfl)

theorem cond (hx : Tally P A x) (hy : Tally P A y) (p : ℕ → Prop) [DecidablePred p] :
    Tally P A (fun i b => if p i then x i b else y i b) := by
  by_cases h : Ev i, p i
  · exact hx.congr (h.mono fun _ a _ => ite_eq_left a)
  · exact hy.congr ((holds_not.mpr h).mono fun _ a _ => ite_eq_right a)

theorem pair {y : RepresentativeSequence (Fork → F)} (hx : Tally P A x) (hy : Tally P A y) :
    Tally P A (fun i b => (x i b, y i b)) := by
  obtain ⟨C, hc, x'⟩ := hx
  obtain ⟨D, hd, y'⟩ := hy
  refine ⟨max C D, le_max_of_le_left hc, ?_⟩
  filter_upwards [x', y'] with i a b
  have u := mul_le_mul_of_nonneg_right (le_max_left C D) a.1
  have v := mul_le_mul_of_nonneg_right (le_max_right C D) a.1
  exact ⟨a.1, (a.2.weaken u u).prod (b.2.weaken v v)⟩

theorem map (hx : Tally P A x) (L : E →L[ℝ] F) :
    Tally P A (fun i b => L (x i b)) := by
  obtain ⟨C, hc, ev⟩ := hx
  exact ⟨‖L‖ * C, by positivity, ev.mono fun _ a => by
    rw [mul_assoc]
    exact ⟨a.1, a.2.linear L.toLinearMap (norm_nonneg _) L.le_opNorm⟩⟩

variable {p : RepresentativeSequence (Fork → E × F)}

theorem fst (h : Tally P A p) : Tally P A (fun i b => (p i b).1) :=
  h.map (ContinuousLinearMap.fst ..)

theorem snd (h : Tally P A p) : Tally P A (fun i b => (p i b).2) :=
  h.map (ContinuousLinearMap.snd ..)

theorem add (hx : Tally P A x) (hy : Tally P A y) :
    Tally P A (fun i b => x i b + y i b) :=
  (hx.pair hy).map (ContinuousLinearMap.fst .. + ContinuousLinearMap.snd ..)

theorem sub (hx : Tally P A x) (hy : Tally P A y) :
    Tally P A (fun i b => x i b - y i b) :=
  (hx.pair hy).map (ContinuousLinearMap.fst .. - ContinuousLinearMap.snd ..)

theorem apply {f : RepresentativeSequence (Fork → E →L[ℝ] F)} (hf : Tally P 1 f) (hx : Tally P A x) :
    Tally P A (fun i b => f i b (x i b)) := by
  obtain ⟨C, hc, f'⟩ := hf
  obtain ⟨D, hd, x'⟩ := hx
  refine ⟨4 * C * D, by positivity, ?_⟩
  filter_upwards [f', x'] with i a b
  rw [Pi.one_apply, mul_one] at a
  refine ⟨b.1, (a.2.clm_apply b.2).weaken ?_ (by unfold Sec.prodFee; apply le_of_eq; ring)⟩
  have := b.1
  rw [← mul_assoc]
  gcongr
  exact le_mul_of_one_le_left hc (by norm_num)

variable {r s : RepresentativeSequence (Fork → ℝ)}

theorem smul (hr : Tally P 1 r) (hx : Tally P A x) :
    Tally P A (fun i b => r i b • x i b) :=
  (hr.map (ContinuousLinearMap.lsmul ℝ ℝ)).apply hx

theorem mul (hr : Tally P 1 r) (hs : Tally P A s) :
    Tally P A (fun i b => r i b * s i b) :=
  hr.smul hs

variable [ProperSpace E] [CompleteSpace F]

theorem smoothOn (hx : Tally P 1 x) {S : Set E}
    (hs : IsClosed S) (cv : Convex ℝ S) (hxs : Ev i, ∀ b, x i b ∈ S)
    {f : E → F} (hf : ∀ y ∈ S, ContDiffAt ℝ 2 f y) :
    Tally P 1 (fun i b => f (x i b)) := by
  obtain ⟨C, _, x'⟩ := hx
  let K := Metric.closedBall 0 C ∩ S
  have hk : IsCompact K := (isCompact_closedBall ..).inter_right hs
  obtain ⟨L, hl, g⟩ := Sec.smooth_load ((convex_closedBall ..).inter cv) hk (fun y hy => hf _ hy.2) C
  refine ⟨L, hl, ?_⟩
  filter_upwards [x', hxs] with i a b
  rw [Pi.one_apply, mul_one] at a ⊢
  have e k : x i k ∈ K := ⟨by simpa using a.2.1 k, b k⟩
  exact ⟨zero_le_one, g a.2.bill e⟩

theorem smooth (hx : Tally P 1 x) {f : E → F} (hf : ContDiff ℝ 2 f) :
    Tally P 1 (fun i b => f (x i b)) :=
  hx.smoothOn isClosed_univ convex_univ (.of_forall fun _ _ => trivial)
    (fun _ _ => hf.contDiffAt)

end Tally
end OAI.MathematicalPhysics.NavierStokes.ReturningProfiles.Locking.Horizon

namespace OAI.MathematicalPhysics.NavierStokes.ReturningProfiles.Locking.Horizon

open Analysis.AsymptoticField Set StableCascade.FrameRegistration Raw
open StableCascade.PhysicalCascade (high big)
open scoped FastCol Analysis.VectorCalculus.FastVector
  Analysis.NormEstimates.FastNormed Analysis.Harmonic.SolidHarmonic.FastRealJet
open scoped Matrix Matrix.Norms.Elementwise

/-! ## Tally through clock, Cayley rotation and masks -/

variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
variable {p : RepresentativeSequence Sec}

namespace Tally

variable {r : RepresentativeSequence (Fork → ℝ)} {X Y : RepresentativeSequence (Fork → E)} {A a b t : RepresentativeSequence ℝ}

lemma patching (x : Tally p A X) (y : Tally p A Y) :
    Tally p A (fun i k => patch (a i) (b i) (t i) (X i k) (Y i k)) :=
  x.cond y _

lemma clip (x : Tally p A X) :
    Tally p A (fun i k => Mask.cut (a i) (b i) (t i) (X i k)) :=
  x.patching (x.map 0)

lemma sq (h : Tally p 1 r) :
    Tally p 1 (fun i k => r i k ^ 2) := by
  simp only [pow_two]
  exact h.mul h

lemma len (h : Tally p 1 r) :
    Tally p 1 (fun i k => length (r i k)) :=
  ((const 1).add h).add h.sq

lemma len_inv (h : Tally p 1 r) :
    Tally p 1 (fun i k => (length (r i k))⁻¹) :=
  h.smooth ((show ContDiff ℝ 2 (length (K := ℝ)) from by unfold length; fun_prop).inv
    (fun x => ne_of_gt (lt_of_lt_of_le (by norm_num) (length_ge _))))

lemma timing (h : Tally p 1 r) (e : Ev i, ∀ k, 1 / 2 ≤ 1 + r i k) :
    Tally p 1 (fun i k => period (r i k)) :=
  (((const 1).add h).smoothOn isClosed_Ici (convex_Ici (1 / 2)) e
    (fun x hx => contDiffAt_id.inv (ne_of_gt (lt_of_lt_of_le (by norm_num) (mem_Ici.mp hx))))).congr
    (e.mono fun _ g k => by rw [period, max_eq_left (g k)]; rfl)

lemma ramp (h : Tally p 1 r) (a w : ℝ) :
    Tally p 1 (fun i k => (cramp.raw a w (r i k), rise' a w (r i k))) :=
  (h.smooth ((cramp.raw_smooth ..).of_le (by decide))).pair
    (h.smooth (((cramp.raw_smooth ..).of_le (by decide)).deriv'))

lemma turn {w z : RepresentativeSequence (Fork → Triple ℝ)} (h : Tally p 1 w) (g : Tally p 1 z) :
    Tally p 1 (fun i k => cay (w i k) *ᵥ z i k) :=
  ((h.smooth contDiff_rot).apply (g.map vec)).map (EuclideanSpace.equiv _ ℝ).toContinuousLinearMap

lemma blending {r' : RepresentativeSequence (Fork → ℝ)} {g : RepresentativeSequence (Fork → Sim ℝ)} {v : RepresentativeSequence (Fork → Triple ℝ)}
    (h : Tally p 1 r) (h' : Tally p 1 r') (x : Tally p 1 g) (y : Tally p 1 v) :
    Tally p 1 (fun i k => blend (r i k) (r' i k) (g i k) (v i k)) := by
  have d := x.sub (.const origin)
  exact ((const origin).add (h.smul d)).pair
    ((h'.smul d).add ((const 0).pair ((const 0).pair (h.smul y))))

set_option synthInstance.maxSize 2000 in
lemma mask [Params] {g : RepresentativeSequence (Fork → GearAt ℝ HighJet)} (h : Tally p A g) :
    Tally p A (fun i k => Mask.bundle (t i) (g i k)) := by
  have j := h.fst.fst.fst
  have jd := j.pair h.fst.fst.snd.fst
  have pre := h.fst.snd.snd.fst.snd.fst
  have c := h.snd.snd
  exact h.pair ((j.clip.pair j.clip).pair
    ((jd.clip.pair (c.fst.clip.pair pre)).pair (jd.pair c.snd).clip))

end Tally

/-! ## Prices for a snapshot

Reprice the Sec by R before starting. Smooth arguments
(e.g. current frame parameters, clocks) fit Tally 1
*even though* linear registration probes may be expensive.
The high jets and drift fit Tally R. We keep them out of smooth
arguments.
-/

variable [Scale] [pr : Params] [HarmonicTransfer.FarApart]

abbrev R := high 1
abbrev Q (p : RepresentativeSequence Sec) := fun i => (p i).scale (R i) (scalePower_pos ..)

lemma Tally.flat {X : RepresentativeSequence (Fork → E)} (h : Tally p 1 X) : Tally p R X := by
  refine h.mono ?_
  filter_upwards [eventually_funded] with i _
  change 1 ≤ R i
  bank

lemma Tally.pay {X : RepresentativeSequence (Fork → E)} (h : Tally (Q p) R X) :
    Ev i, (p i).Load (high 800 i) (high 800 i) (X i) := by
  obtain ⟨C, hc, b⟩ := h
  have e : Ev i, C ≤ big 1 i := holds_le_scalePower (pr.B_pos _) C
  filter_upwards [b, e, eventually_funded] with i a c _
  exact a.2.relax (by bank [hc, c]) (.out (by bank [hc, c]) (by bank [hc, c]))

/-! Smooth operators in jet reorientation. -/
omit [Scale] pr [HarmonicTransfer.FarApart] in
lemma ctwo {f : E → F} {d} (h : HarmProof.PolyJet d f) : ContDiff ℝ 2 f := by
  obtain ⟨_, _, g⟩ := h 2
  exact contDiff_iff_contDiffAt.mpr fun _ => (g _ _ le_rfl).smooth

variable {j : RepresentativeSequence (Fork → HighJet)}

lemma Tally.face [HarmTheory] {f : RepresentativeSequence (Fork → FrameAt ℝ)}
    (fr : Tally p 1 f) (jet : Tally p R j) :
    Tally p R (fun i k => Raw.reorient (rc i)⁻¹ (f i k) (j i k)) := by
  have r : Tally p 1 (fun i _ => (rc i)⁻¹) := by
    apply Tally.bounded (C := 1)
    filter_upwards [eventually_funded] with i _
    bank
  have y := (r.smul fr.snd.snd.fst).map vec
  have T := (y.smooth ((VJet.contDiff_translate _).of_le le_top)).apply jet
  have S := (fr.snd.fst.smooth (ctwo (HarmProof.poly_scale _))).apply T
  have b := (fr.snd.snd.snd.map (VJet.constantVec (pr.K 1070))).flat
  have M := (fr.fst.smooth contDiff_rot).map
    ((matEquiv.symm.trans (Matrix.transposeLinearEquiv ..)).toLinearMap.toContinuousLinearMap)
  exact ((M.congr (.of_forall fun _ _ =>
    congrArg Matrix.transpose (matEquiv.symm_apply_apply _).symm)).smooth
    (ctwo (HarmProof.poly_rotate _))).apply (S.sub b)

lemma Tally.resize (jet : Tally p R j) :
    Tally p R (fun i k => Raw.resize i (j i k)) := by
  have a : Tally p 1 (fun i _ => Raw.rm i / rc i) := by
    apply Tally.bounded (C := 1)
    filter_upwards [eventually_funded] with i _
    bank
  exact (a.smooth (ctwo (HarmProof.poly_scale _))).apply jet

/-! ## Linear inputs -/

variable {t : RepresentativeSequence ℝ}

omit pr [HarmonicTransfer.FarApart] in
lemma dial_price (t : RepresentativeSequence ℝ) :
    Tally p 1 (fun i _ => dial i (t i)) := by
  refine Tally.bounded (C := 2) (.of_forall fun i => ?_)
  unfold dial Mask.cut
  split
  · rename_i h
    exact (Real.norm_of_nonneg h.1).trans_le (h.2.trans (Age.R.good i).last_lt_two).le
  · norm_num

lemma drift_price : Tally p R (fun i _ => -boost i) := by
  refine Tally.static ?_
  have h : ‖-HarmonicTransfer.Slot.boost‖ < Real.exp (Budget.vp 1) := by trop [Rest.boost_cost]
  exact (represents_boost.neg.eventually_lt h).mono fun _ h => h.le

lemma nominal {g : Fields} (c : ‖g‖ ≤ stepFee 540) :
    Tally p R (fun i _ => reprSeq g i (t i)) := by
  refine Tally.static ?_
  have h : ‖g‖ < Real.exp (Budget.vp 1) := by trop [c]
  exact ((represents_reprSeq _).eventually_lt h).mono fun _ a => (Cad.norm_apply_le ..).trans a.le

abbrev thin (i) := (high 935 i)⁻¹

lemma probe {X : RepresentativeSequence (Fork → E)} (x : Ev i, (p i).Load (thin i) 1 (X i))
    (L : RepresentativeSequence (E →ₗ[ℝ] F))
    (cost : Ev i, ∀ z, ‖L i z‖ ≤ big 800 i * ‖z‖) :
    Tally (Q p) 1 (fun i k => L i (X i k)) := by
  apply Tally.of_exact
  filter_upwards [x, cost, eventually_funded] with i h c _
  rw [Pi.one_apply]
  exact (h.linear _ (by bank) c).relax (by bank) (.into (by bank) (by bank))

lemma point {X : RepresentativeSequence (Fork → Cad E)} (x : Ev i, (p i).Load (thin i) 1 (X i)) :
    Tally (Q p) 1 (fun i k => X i k (t i)) := by
  refine probe x (fun i => (Cad.eval (t i)).toLinearMap) ?_
  filter_upwards [eventually_funded] with i _
  intro z
  exact (z.norm_apply_le _).trans (by bank)

variable {d : RepresentativeSequence (Fork → Raw.Rate)}

lemma lag_price (c : Ev i, (p i).Load (thin i) 1 (d i)) :
    Tally (Q p) 1 (fun i k => delay i (d i k) (t i)) := by
  by_cases e : Ev i, t i ∈ cavity i
  · let up i : Raw.Rate →ₗ[ℝ] Raw.Rate :=
      { toFun := fun z => Cad.mk _ (cad_up i z.isCad)
        map_add' := fun _ _ => Cad.ext fun _ => rfl
        map_smul' := fun _ _ => Cad.ext fun _ => rfl }
    refine (probe c (fun i => (Cad.ii 1 (t i)).toLinearMap.comp (up i)) ?_).congr
      (e.mono fun _ h _ => delay_eq h)
    filter_upwards [e, eventually_funded] with i h _
    intro z
    refine ((up i z).norm_intervalIntegral_le ..).trans (mul_le_mul ?_ ?_ (norm_nonneg _) (by bank))
    · have : |t i - 1| ≤ 1 := by
        rw [abs_of_nonneg (sub_nonneg.mpr h.1)]
        linarith only [h.2.trans (Age.R.good i).last_lt_two]
      exact this.trans (by bank)
    · exact Cad.norm_le fun _ => z.norm_apply_le _
  · exact (Tally.const 0).congr ((holds_not.mpr e).mono fun _ h _ => ite_eq_right h)

lemma rush_small (c : Ev i, (p i).Load (thin i) 1 (d i)) :
    Ev i, ∀ k, 1 / 2 ≤ 1 + surge i (d i k) (t i) := by
  filter_upwards [c, eventually_funded] with i h _
  intro k
  unfold surge Mask.cut
  split
  · have a := ((d i k).norm_apply_le (Age.R.up i (t i))).trans
      ((h.bound _).trans (show thin i ≤ 1 / 2 by bank))
    linarith only [(abs_le.mp a).1]
  · norm_num

/-! ## Snapshot calculation -/

abbrev currentAxes (s : BundleAt ℝ HighJet) : FrameAt ℝ := s.1.2.1.1.2
abbrev mainAxes (s : BundleAt ℝ HighJet) : Sim ℝ := s.1.2.2.2.2

set_option synthInstance.maxSize 2000

section

variable [Score] [Registry] {s : ∀ i, Radio i} {x : RepresentativeSequence (Fork → Raw.Input)}

open Tally Sample Score

local notation "shot " i:max b:max => snap (s i) (x i b) (t i)
local notation "fixed! " f:max => Tally (Q p) 1 (fun i b => f (shot i b))
local notation "flat! " f:max => Tally (Q p) R (fun i b => f (shot i b))
local notation "out " i:max b:max => transmit (s i) (x i b) (t i)

variable [Anchor] [Beacon] [Beacon.Price] [Registry.Law] [Valid] [HarmTheory]

lemma prices (radio : Tunable s) (h : Ev i, (p i).Load (thin i) 1 (x i))
    (zero : Ev i, ∀ b, (x i b).2.2.2 = 0) :
    Tally (Q p) R (fun i b => out i b) ∧
    Tally (Q p) 1 (fun i b => mainAxes (out i b)) := by
  have hk : Ev i, (p i).Load (thin i) 1 (fun b => (x i b).1) := h.mono fun _ a => a.fst
  have hd : Ev i, (p i).Load (thin i) 1 (fun b => (x i b).2.1) := h.mono fun _ a => a.snd.fst
  have hj : Ev i, (p i).Load (thin i) 1 (fun b => (x i b).2.2.1) := h.mono fun _ a => a.snd.snd.fst

  have e₀ : Ev i, ∀ b, (shot i b).e = 0 :=
    zero.mono fun _ a b => congrArg Prod.fst (a b)
  have late : Ev i, ∀ b, (shot i b).after = 0 := e₀.mono fun _ a b => by
    rw [after, a, ite_self]
  have sim : Ev i, ∀ b, (shot i b).similarity = (shot i b).sigma :=
    late.mono fun _ a b => by rw [similarity, a, add_zero]
  have extra : flat! offset := (const 0).flat.congr (zero.mono fun i a b => by
    change (x i b).2.2.2.2 _ = _
    rw [a]
    rfl)

  have listen := probe hk (fun i => (audition_linear (s i) (t i)).mk' _)
    ((audition_price radio).mono fun _ a => a _)
  have beat : fixed! θ := listen.fst
  have stage : fixed! age := dial_price t
  have pace : fixed! Sample.rush := (point hd).clip
  have slow : fixed! Sample.lag := lag_price hd

  -- clock and slotting
  have lam := beat.fst.fst
  have l : fixed! Sample.l := lam.len
  have r := stage.ramp 0.126 0.002
  have gain := l.sq.sub (const 1)
  have q : fixed! Sample.q := (gain.mul stage).add beat.fst.snd
  have span : fixed! Sample.warp := (r.fst.mul q).add (l.sq.mul slow)
  have rate : fixed! Sample.excess :=
    ((r.fst.mul gain).add (r.snd.mul q)).add (l.sq.mul pace)

  have reg : flat! Sample.regular :=
    ((nominal Valid.H_norm).add (point hk).flat).add (span.smul (nominal Valid.H'_norm))
  have slot : flat! slotting := (reg.pair (rate.pair span).flat).clip

  -- translations and frames
  have u : fixed! TF := listen.snd.fst.fst
  have u' : fixed! TF' := listen.snd.fst.snd
  have z : fixed! Sample.z :=
    listen.snd.snd.fst.congr (sim.mono fun _ a b => by rw [Sample.z, a]; rfl)
  have z' : fixed! Sample.z' :=
    listen.snd.snd.snd.congr (sim.mono fun _ a b => by rw [Sample.z', a]; rfl)
  have spin := beat.snd.fst.snd
  have σ := beat.snd.fst.fst
  have jump : fixed! similarity := σ.congr sim
  have period := pace.timing (rush_small hd)
  have F : fixed! Sample.F :=
    spin.pair (l.pair (u.pair ((lam.len_inv.sq.mul period).smul u')))
  have M : fixed! Sample.M := jump.len.pair (z.pair (period.smul z'))
  have drift : flat! Sample.drift := drift_price
  have C : flat! Cpos := ((stage.sub (const 1)).add slow).smul drift

  -- field feeds
  have vel : flat! Sample.current := l.smul (F.face reg)
  have wide : flat! Sample.wide :=
    (jump.len_inv.smul (((const 0).pair M).face vel)).congr (late.mono fun _ a b => by
      rw [Sample.wide, a, mul_zero, zero_smul, add_zero]
      rfl)
  have narrow : flat! Sample.narrow := wide.resize.add extra.clip
  have ship : Tally (Q p) R (fun i b => cargo i (x i b) (t i)) :=
    ((nominal Valid.J_norm).add (point hj).flat).clip
  have post := σ.add ((const 0).congr e₀)

  -- notes
  have one : fixed! Sample.one := (const 1).clip
  have record : flat! Sample.note :=
    ((vel.pair F.flat).patching
      ((const 0).pair ((const 0).pair (one.pair (const 0)))).flat).pair
      ((M.patching (one.pair (const 0))).flat.pair (C.pair drift).clip)

  -- travel
  have P : fixed! Sample.P :=
    spin.pair ((l.mul jump.len).pair (u.add (l.smul (spin.turn z))))
  have P' : fixed! Pvel := u'.add (l.smul (spin.turn z'))
  have a := stage.ramp 0.129 0.001
  have b := stage.ramp 0.35 0.05
  have land : fixed! landing := a.fst.blending a.snd P P'
  have pass : fixed! Sample.side := b.fst.blending b.snd (spin.pair (l.pair u)) u'
  have start : fixed! Sample.home := (const 0).pair (one.pair (const 0))
  have trip : fixed! Sample.travel :=
    (land.patching (start.pair (const 0))).pair
      ((pass.patching (start.pair (const 0))).pair (P.patching start))

  refine ⟨((slot.pair ?_).pair (record.pair trip.flat)).mask, trip.snd.snd⟩
  exact (narrow.clip.pair wide.clip).pair
    ((pace.clip.pair (σ.len_inv.sq.pair post.len_inv.sq)).flat.pair
      ((C.sub z.flat).clip.pair (ship.clip.pair post.len.flat)))

end

abbrev fare := high 800
abbrev carriage := high 850
abbrev final := high 880

variable {i : ℕ}

/-- Axes can be read without length clamps, and use common spin. -/
structure Legal (s : BundleAt ℝ HighJet) : Prop where
  current : 1/4 ≤ (currentAxes s).2.1
  main : 1/4 ≤ (mainAxes s).2.1
  spin : (currentAxes s).1 = (mainAxes s).1

omit [Scale] [HarmonicTransfer.FarApart] in
lemma legal (s : Sample ℝ ℝ HighJet) (t : 0 ≤ s.t ∧ s.t < s.last) (j) :
    Legal (s.print j) := by
  have one : s.one = 1 := ite_eq_left t
  constructor
  · change 1/4 ≤ s.note.1.2.2.1
    simp only [Sample.note, one, patch]
    split
    · exact le_trans (by norm_num : (1:ℝ)/4 ≤ 3/4) (length_ge s.lam)
    · norm_num
  · change 1/4 ≤ s.travel.2.2.2.1
    simp only [Sample.travel, Sample.home, one, patch]
    split
    · have l := length_ge s.lam
      have m := length_ge s.similarity
      exact le_trans (by norm_num)
        (mul_le_mul l m (by norm_num) ((by norm_num : (0:ℝ) ≤ 3/4).trans l))
    · norm_num
  · change s.note.1.2.1 = s.travel.2.2.1
    simp only [Sample.note, Sample.travel, patch]
    split <;> rfl

structure Ticket (i : ℕ) (P : Sec) (t : ℝ) (s : Fork → BundleAt ℝ HighJet) : Prop where
  load : P.Load (fare i) (fare i) s
  rotation : P.Bill (fare i) (fun b => rot (mainAxes (s b)).1)
  axes : t ∈ Age.R.life i → ∀ b, Legal (s b)

lemma motor [Score] [Registry] [Anchor] [Beacon] [Beacon.Price] [Registry.Law]
    [Score.Valid] [HarmTheory] [Motor] [Motor.Transmits] :
    Ev i, ∀ (P : Sec) (x : Fork → Raw.Input), P.Load (thin i) 1 x → (∀ b, (x b).2.2.2 = 0) →
      ∀ t, Ticket i P t (fun b => Raw.look (Motor.run i (x b)) t) := by
  rw [holds_all]; intro p
  rw [holds_all]; intro x
  rw [holds_imp]; intro h
  rw [holds_imp]; intro zero
  rw [holds_all]; intro t
  obtain ⟨s, radio, out⟩ := Motor.Transmits.circuit
  obtain ⟨all, axes⟩ := prices (t := t) radio h zero
  filter_upwards [all.pay, (axes.fst.smooth contDiff_rot).flat.pay] with i a r
  simp only [out]
  exact ⟨a, r.bill, fun ht b => legal (snap (s i) (x i b) (t i)) ht _⟩

/-! ## Charging frames -/

variable {P : Sec}

section

variable [Funded i]

open Sec

lemma vector {w} (h : P.Load (fare i) (fare i) w) :
    P.Load (carriage i) (carriage i) (fun b => vec (w b)) :=
  (h.linear vec.toLinearMap (by norm_num) (vec.le_of_opNorm_le norm_vec)).weaken
    (by bank) (by bank)

lemma boarding {g : Fork → Sim ℝ} (h : P.Load (fare i) (fare i) g)
    (r : P.Bill (fare i) (fun b => rot (g b).1)) (l : ∀ b, 1/4 ≤ (g b).2.1)
    {v : Fork → R3} (u : P.Load (carriage i) (carriage i) v) :
    P.Frames (carriage i) (carriage i) (fun b => frame (g b) (v b)) := by
  refine Frames.mk ?_ (fun b => ?_) (r.weaken (by bank)) (vector h.snd.snd) u
  · simp only [frame_l (l _)]
    exact h.snd.fst.weaken (by bank) (by bank)
  · rw [frame_l (l b)]
    bank [l b]

lemma Ticket.frames {t} {x : Fork → Raw.Bundle}
    (h : Ticket i P t (fun b => Raw.look (x b) t)) (ht : t ∈ Age.R.life i) :
    P.Frames (final i) (final i) (fun b => Raw.F (x b) t) ∧
    P.Frames (final i) (final i) (fun b => Raw.P (x b) t) ∧
    P.Frames (final i) (final i) (fun b => arm i (x b) t) := by
  have axes := h.axes ht
  have notes := h.load.fst.snd.fst
  have f := notes.fst.snd
  have current : P.Frames (carriage i) (carriage i) (fun b => Raw.F (x b) t) :=
    boarding (f.fst.prod (f.snd.fst.prod f.snd.snd.fst))
      (h.rotation.congr fun b => congrArg rot (axes b).spin)
      (fun b => (axes b).current) (vector f.snd.snd.snd)
  have main := boarding h.load.fst.snd.snd.snd.snd h.rotation (fun b => (axes b).main)
    (v := fun _ => 0) ⟨fun _ => by bank, (Bill.const _).weaken (by bank)⟩
  have child : P.Frames (carriage i) (carriage i) (fun b => C i (x b) t) :=
    Frames.mk (show P.Load _ _ (fun _ => (Age.R.n i)⁻¹) from
        ⟨fun _ => by bank, (Bill.const _).weaken (by bank)⟩)
      (fun _ => by change (Age.R.n i)⁻¹⁻¹ ≤ _; bank)
      ((Bill.const 1).weaken (by bank)) (vector notes.snd.snd.fst) (vector notes.snd.snd.snd)
  have c : carriage i ≤ final i := by bank
  exact ⟨current.weaken c c, main.weaken c c,
    (current.comp child).weaken (by bank) (by bank)⟩

end

/-! ## Snapshot bills pay for the whole bundle -/

section
omit [Scale] [HarmonicTransfer.FarApart]

-- Step through the product layout as in Pose.reads; there collecting
-- from snapshots into model payloads, here collecting raw secant bills.
def Collect (g : E → ℝ → F) : Prop :=
  ∀ ⦃P : Sec⦄ ⦃A⦄ ⦃x⦄, (∀ t, P.Bill A (fun b => g (x b) t)) → P.Bill A x

section
omit pr

lemma Collect.cad : Collect (fun x : Cad E => (⇑x)) := fun _ _ _ h => Sec.Bill.cad h

lemma Collect.val : Collect (fun x : E => fun _ => x) := fun _ _ _ h => h 0

lemma Collect.pair {G H : Type} [NormedAddCommGroup G] [NormedSpace ℝ G]
    [NormedAddCommGroup H] [NormedSpace ℝ H]
    {f : E → ℝ → F} {g : G → ℝ → H} (a : Collect f) (b : Collect g) :
    Collect (fun x : E × G => fun t => (f x.1 t, g x.2 t)) :=
  fun _ _ _ h => (a (fun t => (h t).fst)).prod (b (fun t => (h t).snd))

end

open Collect in
lemma collect : Collect Raw.look := by
  have jet := cad (E := HighJet)
  have rate := cad (E := ℝ)
  have vec := cad (E := Triple ℝ)
  have scalar := val (E := ℝ)
  have chart := vec.pair (rate.pair vec)
  have charts := chart.pair chart
  have slot := jet.pair (rate.pair rate)
  have feed := (jet.pair jet).pair ((rate.pair (scalar.pair scalar)).pair
    (vec.pair (jet.pair scalar)))
  have note := (jet.pair (vec.pair (rate.pair (vec.pair vec)))).pair
    ((rate.pair (vec.pair vec)).pair (vec.pair vec))
  have travel := charts.pair (charts.pair chart)
  have gear := (slot.pair feed).pair (note.pair travel)
  have feed1 := (jet.pair rate).pair (charts.pair scalar)
  have feed2 := (jet.pair rate).pair (charts.pair chart)
  exact gear.pair ((jet.pair jet).pair (feed1.pair feed2))

end

end OAI.MathematicalPhysics.NavierStokes.ReturningProfiles.Locking.Horizon

/-! ## On the mesh -/

namespace OAI.MathematicalPhysics.NavierStokes.ReturningProfiles.Locking.Horizon

open Analysis.AsymptoticField Set StableCascade.PhysicalCascade
  StableCascade.Mesh StableCascade.Calendar StableCascade.FrameRegistration Raw
open scoped FastCol Analysis.VectorCalculus.FastVector
  Analysis.NormEstimates.FastNormed Analysis.Harmonic.SolidHarmonic.FastRealJet

set_option synthInstance.maxSize 2000 in
public theorem stage_step [HarmTheory] :
    WStep (HarmonicTransfer.FarApart Score.Valid Beacon.Price Registry.Law Motor.Transmits
      PoseLine.Installed Cabled Width Swept Markers) (: StageReady) := by
  filter_upwards
  intros
  constructor
  filter_upwards [eventually_funded, motor, PoseLine.Installed.size] with i _ run size
  intro c
  let x b := PoseLine.bundle (c.s b)
  have h (t) : Ticket i c.P t (fun b => Raw.look (x b) t) := by
    simp only [x, PoseLine.Installed.run]
    exact run c.P _ ⟨fun _ => size _, c.k.prod
      (c.d.prod (c.j.prod ((Sec.Bill.const 0).weaken zero_le_one)))⟩ (fun _ => rfl) t
  have e : fare i ≤ final i := by bank
  have snap t := (h t).load.weaken e e
  have bill t := (snap t).bill
  have slot t := (bill t).fst.fst.fst
  have foreign t := (bill t).fst.fst.snd.snd.snd.snd
  refine ⟨collect bill, (foreign 0).snd, fun t => (slot t).snd.fst.const_add 1,
    fun t => (slot t).snd.snd, fun t => (slot t).fst, fun t => (foreign t).fst,
    snap, fun ht => ((h _).frames ht).1, fun ht => ((h _).frames ht).2.1,
    fun ht => ((h _).frames ht).2.2, ?_, ?_⟩
  · intro t
    by_cases h : ∃ a ≤ maxAge, ∃ j, Positive i j ∧ t ∈ slice i a j
    · obtain ⟨a, ha, j, hj, ht⟩ := h
      simp_rw [Cabled.apply _ ha ht]
      exact (c.ctrl _ ha _).gust hj
    · simp_rw [(Cabled.covered _ t).resolve_right h]
      exact Sec.Jets.zero.weaken (by bank) (by bank)
  · intro b t
    rcases Cabled.covered (c.s b) t with z | ⟨a, ha, j, _, ht⟩
    · simp [z]
    · rw [Cabled.apply _ ha ht]
      exact fun hx => (admits_vent ..).support hx

end OAI.MathematicalPhysics.NavierStokes.ReturningProfiles.Locking.Horizon
