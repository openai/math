module

import OAI.Analysis.NormEstimates.ProductBound.FiniteProduct
public import OAI.MathematicalPhysics.NavierStokes.VorticityPreparation.VortexLayer.Roadmap
import OAI.MathematicalPhysics.NavierStokes.VorticityPreparation.VortexLayer.BasicEstimates
import OAI.MathematicalPhysics.NavierStokes.VorticityPreparation.VortexLayer.Spec.Band.Extraction
import OAI.MathematicalPhysics.NavierStokes.VorticityPreparation.VortexLayer.Spec.BandData
import OAI.MathematicalPhysics.NavierStokes.VorticityPreparation.VortexLayer.Spec.Vertical
import OAI.MathematicalPhysics.NavierStokes.VorticityPreparation.VortexLayer.Spec.Soft
import OAI.Analysis.AsymptoticField.Symbol.Comp
import OAI.Analysis.AsymptoticField.Tropical.Trop.Tactic
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Prod


open OAI.Analysis.AsymptoticField.Symbol OAI.Analysis.Calculus.JetBounds
open OAI.Analysis.NormEstimates OAI.Analysis.VectorCalculus

namespace OAI.MathematicalPhysics.NavierStokes

noncomputable section

/-! ## Reading variations pointwise

Evaluate the observation and its variation. An elementary
rational map on the finite-dimensional graph state. Crucially we don't
lose a spatial derivative in this map.

It preserves local jets, comparisons, and gauges with sub-power losses.
-/

namespace VorticityPreparation.VortexLayer

open Analysis.AsymptoticField Filter Set Spec
open scoped Topology FastVector

namespace Endpoint

/-- Space of state and tangent; used for inputs to the observation formula. -/
abbrev U := GS × GS

/-- Last entry of the gradient state. -/
def z : GS →L[ℝ] ℝ := (EuclideanSpace.proj 2).comp GS.j

/-- Observation and variation: inputs `u` state and `v` its variation. -/
def resp (c : ℝ) (uv : U) : Obs × Obs :=
  let u := uv.1; let v := uv.2
  (toObs c u, -GS.s v,
    (-invJ c u) • GS.j v + (c * z v * invJ c u * invJ c u) • GS.j u, GS.w v)

lemma resp_deriv {c : ℝ} {g : ℝ → GS} {v} (hg : HasDerivAt g v 0)
    (hn : 1 + c * z (g 0) ≠ 0) :
    HasDerivAt (fun a => toObs c (g a)) (resp c (g 0, v)).2 0 := by
  have hd := (((z.hasFDerivAt.comp_hasDerivAt 0 hg).const_mul c).const_add 1).inv hn
  replace hd := hd.neg
  rw [neg_div, neg_neg, div_eq_mul_inv, ← inv_pow, sq, ← mul_assoc (c * z v)] at hd
  exact (GS.s.hasFDerivAt.comp_hasDerivAt 0 hg).neg.prodMk
    ((hd.smul (GS.j.hasFDerivAt.comp_hasDerivAt 0 hg)).prodMk
      (GS.w.hasFDerivAt.comp_hasDerivAt 0 hg))

section

variable [Scale] {c : RepresentativeSequence ℝ}

lemma lower {x : RepresentativeSequence ℝ} (h : x ≺ 1) :
    (1 : RepresentativeSequence ℝ) ≼ (fun i => ‖1 + x i‖) := by
  rcases Growth.total x (1 + x) with hy | hy
  · have hz := (Growth.refl _).sub hy
    rw [add_sub_cancel_right] at hz
    exact hz.trans (Growth.of_le (holds_of_all fun _ => le_abs_self _))
  · exact (h.not_growth (by simpa using hy.sub (Growth.refl x))).elim

/-- The response map has symbol estimates at soft arguments.
Used for comparisons via the usual calculus of symbols. -/
lemma response (hc : c ≺ 1) {x : RepresentativeSequence U} (hx : x ≼ 1) :
    GJetAt .all 1 1 (fun i => resp (c i)) x 1 ∧
    Ev i, 1 + c i * z (x i).1 ≠ 0 := by
  have h := GJetAt.id (σ := 1) (d := .all) hx (Growth.refl _)
  have hu := h.fst
  have hv := h.snd
  have hz := (GJetAt.const (Growth.refl c)).mul (hu.map_const z)
  rw [mul_one] at hz
  have hs := hz.value.trans_smaller hc
  constructor
  · have hi := (GJetAt.one.add (hz.weaken hc.growth)).toHAt.inv
      (holds_of_all fun _ => one_ne_zero) (lower hs)
    rw [inv_one] at hi
    have hj := hu.map_const GS.j
    have hvz := (((GJetAt.const hc.growth).mul (hv.map_const z)).mul hi).mul hi
    have hg := hi.neg.smul hj
    have hg' := hi.neg.smul (hv.map_const GS.j)
    have hg'' := hvz.smul hj
    simp only [one_mul] at hg hg' hg''
    exact ((hu.map_const GS.s).neg.prodMk (hg.prodMk (hu.map_const GS.w))).prodMk
      ((hv.map_const GS.s).neg.prodMk ((hg'.add hg'').prodMk (hv.map_const GS.w)))
  · filter_upwards [hs.lt] with i hi
    rw [Real.norm_eq_abs, Pi.one_apply, abs_one, abs_lt] at hi
    exact (neg_lt_iff_pos_add'.mp hi.1).ne'

variable {g : RepresentativeSequence (Gauge R3)} [Cheap g]

lemma smul_one {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {a : RepresentativeSequence (R3 → ℝ)} {b : RepresentativeSequence (R3 → E)}
    (ha : Soft g a 1) (hb : Soft g b 1) :
    Soft g (fun i x => a i x • b i x) 1 := by
  simpa only [one_mul] using ha.smul hb

/-- Composing the response map with proxy states preserves spectral bounds.
Here `Soft` is with respect to an abstract gauge; thus only uses the algebra
and closed-ball structure. -/
lemma resp_gauge (k : ℕ) (hc : c ≺ 1) {p : RepresentativeSequence (R3 → U)} (hp : Soft g p 1)
    (hs : Ev i, ContDiff ℝ k (p i)) :
    Soft g (fun i x => resp (c i) (p i x)) 1 ∧
    Ev i, ContDiff ℝ k (resp (c i) ∘ p i) := by
  let u := fun i x => (p i x).1
  have hu : Soft g u 1 := hp.map (ContinuousLinearMap.fst ..)
  have hv := hp.map (ContinuousLinearMap.snd ..)
  have hz : Soft g (fun i x => c i * z (u i x)) c := by
    simpa only [mul_one, smul_eq_mul] using (Soft.const g (Growth.refl c)).smul (hu.map z)
  constructor
  · have hi : Soft g (fun i x => invJ (c i) (u i x)) 1 := hz.invOne hc
    have hju := hu.map GS.j
    have hbase := (hu.map GS.s).neg.prod ((smul_one hi.neg hju).prod (hu.map GS.w))
    have hvz := smul_one (smul_one (Soft.const g hc.growth) (hv.map z)) hi
    have hgrad := (smul_one hi.neg (hv.map GS.j)).add (smul_one (smul_one hvz hi) hju)
    exact hbase.prod ((hv.map GS.s).neg.prod (hgrad.prod (hv.map GS.w)))
  · simp only [contDiff_iff_contDiffAt]
    refine holds_all.mpr fun x => ?_
    have h := (response hc (hp.norm_le x)).1.smooth (fun _ => k) trivial
    internal i
    exact h.comp (x i) hs.contDiffAt

end
end Endpoint

/-! ## Transferring external-parameter estimates to the observations -/

lemma Run.Graphed.Q_eq {r : Run} {f : Fluid} {h : ℕ}
    (hg : r.Graphed f h) {K prec : ℝ} (hs : r.s.OK r.p K prec) {x : R3} (hx : x ∈ r.p.strip 4) :
    Dr.Q r f x = toObs (r.p.Rf ^ (0.05 : ℝ))⁻¹ (r.g f 1 x) := by
  have he := (hg.readout hs (r.p.one_mem_I f)).observe_eq x hx
  change observe (r.s.c.R 1) _ _ _ _ = toObs (r.s.c.R 1 ^ (0.05 : ℝ))⁻¹ _ at he
  rw [hs.depth, r.p.R_one] at he
  exact he

namespace Endpoint

lemma slope_bound (k : ℕ) (p : Param) {N : ℝ} [Rich p N]
    (hw : p.eps 6 ≤ p.eps 5 ^ k)
    {S : Set R3} {g : ℝ → R3 → GS}
    (h : Slopes k g S (p.eps 4)⁻¹)
    (hb : ∀ a : ℝ, |a| ≤ 1 → ∀ x ∈ S, ‖g a x‖ ≤ N) :
    Slopes k (fun a x => toObs (p.Rf ^ (0.05 : ℝ))⁻¹ (g a x)) S (p.eps 10)⁻¹ := by
  have hz : ‖z‖ ≤ 1 := le_trans (ContinuousLinearMap.opNorm_comp_le _ _)
    (ProductBound.le_one (norm_euc_proj_le _) (norm_nonneg _) GS.norm_j_le)
  let c := (p.Rf ^ (0.05 : ℝ))⁻¹
  let A := (p.eps 5)⁻¹ / 4
  let B := (p.eps 6)⁻¹ * 4
  have hd : Slopes k (fun a x => 1 + c * z (g a x)) S A :=
    ((Slopes.const (1 : ℝ)).add ((Slopes.const c).smul (h.map z))).weaken
      (by unfold A c; pay [hz])
  have hn (a : ℝ) (ha : |a| ≤ 1) (x : R3) (hx : x ∈ S) :
      1 / 2 ≤ ‖1 + c * z (g a x)‖ := by
    have hx' : ‖c * z (g a x)‖ ≤ 1 / 2 := by
      unfold c
      pay [z.le_opNorm (g a x), hz, hb a ha x hx]
    rw [Real.norm_eq_abs] at hx' ⊢
    apply le_trans _ (le_abs_self _)
    linarith only [(abs_le.mp hx').1]
  have hB : (4 * A) ^ k * 4 ≤ B := by
    dsimp [A, B]
    rw [mul_comm 4, div_mul_cancel₀ _ (by norm_num : (4 : ℝ) ≠ 0), inv_pow]
    gcongr
  have hi := hd.inv_half (by unfold A; pay []) hn hB
  have hv := hi.neg.smul (h.map GS.j)
  exact ((h.map GS.s).neg.prodMk (hv.prodMk (h.map GS.w))).weaken
    (by unfold A B; pay [GS.norm_s_le, GS.norm_j_le, GS.norm_w_le])

theorem slopes_q [Scale] {l : RepresentativeSequence Line}
    {h : ℕ} {σ : ℝ} {K : RepresentativeSequence ℝ}
    (good : GoodSeq l h σ)
    (hK : K ≼ 1)
    (regular : Ev i, (l i).Regular h (K i)) :
    Ev i, ∀ f, Slopes (h + 3) (fun a => Dr.Q ((l i).atPar a) f)
      ((l i).p.strip 3.9) ((l i).p.eps 10)⁻¹ := by
  obtain ⟨_, _, hok⟩ := good.ok
  have hb := SoftCost.le hK one_pos
  have hr := good.scales.rich
  have hw := good.scales.eps_pow (by norm_num : (5 : ℝ) < 6) ↑(h + 3 : ℕ)
  internal i
  intro f
  have ht := (l i).p.one_mem_I f
  have hsub : (l i).p.strip 3.9 ⊆ (l i).p.strip 10 := (l i).p.strip_mono (by norm_num)
  have hg := (regular.g_slopes f _ ht).subset hsub
  rw [scalePower_one] at hb
  rw [Real.rpow_natCast] at hw
  refine (slope_bound (h + 3) (l i).p hw (hg.order (by omega)) ?_).congr ?_
  · intro a ha x hx
    exact ((regular.regular a (abs_le.mp ha) f).g_size 1 ht x (hsub hx)).trans hb
  · intro a ha x hx
    filter_upwards [(l i).p.strip_mem_nhds (by norm_num : (3.9 : ℝ) < 4) hx] with y hy
    exact (regular.regular a (abs_le.mp ha) f).toGraphed.Q_eq hok.schedule hy

/-! ## The comparison estimates -/

/-- Package a pair of states as a base and a secant. -/
def pack (a : ℝ) (v : Bool → R3 → GS) (x : R3) : U :=
  (v false x, a • (v true x - v false x))

lemma pack_sub (a : ℝ) (u v : Bool → R3 → GS) :
    pack a (u - v) = pack a u - pack a v := by
  funext x
  refine Prod.ext rfl ?_
  dsimp only [pack, Pi.sub_apply, Prod.snd_sub]
  rw [← smul_sub, sub_sub_sub_comm]

lemma pack_jet {k : ℕ} {a d A : ℝ} {v : Bool → R3 → GS} {S : Set R3}
    (h : DJets k d a v S A) :
    DJetOn k d (pack a v) S (A + A) :=
  fun x hx => JetBoundAt.prodMk (h.1 false x hx) (h.2 x hx)

/-- Inputs to the `Readings` result: we already have physical regularity
and cost for each fluid (`regular`), more precise shifted jet and spectral
estimates by propagation on the graph (`resolved`), and the two-fluid
comparison in values (`close`). -/
structure Setup [Scale] where
  l : RepresentativeSequence Line
  h : ℕ
  σ : ℝ
  Λ : RepresentativeSequence Carriers
  silent : RepresentativeSequence (R2 → Prop)
  Kr : RepresentativeSequence ℝ
  K : RepresentativeSequence ℝ
  good : GoodSeq l h σ
  regular : Ev i, (l i).Regular h (Kr i)
  hK : K ≼ 1
  resolved : Ev i, (l i).Resolved h (Λ i) (silent i) (K i)
  close : Ev i, (l i).Close ((l i).p.S ^ (-1e-10 : ℝ))

namespace Setup

variable [Scale] (s : Setup)

abbrev p (i : ℕ) := (s.l i).p

def domain (i : ℕ) := interior ((s.p i).strip 4)
/-- Vertical jet scale, smaller choice (viscous). -/
def d (i : ℕ) := (s.p i).d .visc 1
def c (i : ℕ) := ((s.p i).Rf ^ (0.05 : ℝ))⁻¹

def g (f : Fluid) (i : ℕ) (a : ℝ) := ((s.l i).atPar a).g f 1
def q (f : Fluid) (i : ℕ) (a : ℝ) := Dr.Q ((s.l i).atPar a) f

/-- Inputs to the response: state and true variation on the graph. -/
def input (f : Fluid) (i : ℕ) (x : R3) : U := (s.g f i 0 x, var0 (s.g f i) x)

/-- Same but using secant through state at `eps 5` in place of variation. -/
def sec (f : Fluid) (i : ℕ) := pack (s.p i).factor ((s.l i).states f 1)

/-- Observations and their variations. -/
def out (f : Fluid) (i : ℕ) := Dr.output (s.l i) f

/-- State comparison budget at order zero. -/
def delta (i : ℕ) := (s.p i).S ^ (-1e-10 : ℝ)

/-- Error budget for actual derivative vs chosen secant. -/
def err (i : ℕ) := (s.p i).eps 4 ^ 2

section scales

lemma rich : Ev i, Rich (s.p i) (Scale.n i) := s.good.scales.rich

lemma tiny {x y : RepresentativeSequence ℝ}
    (h : ∀ i, Rich (s.p i) (Scale.n i) → ‖x i‖ < (Scale.n i ^ (-1 : ℝ)) * |y i|) : x ≺ y := by
  refine ⟨1, one_pos, ?_⟩
  exact s.rich.mono h

lemma d_le (f : Fluid) : Ev i, |s.d i| ≤ (s.p i).d f 1 :=
  s.rich.mono fun _ _ => by unfold d; cases f <;> pay []

lemma hc : s.c ≺ 1 :=
  s.tiny fun _ _ => by rw [Pi.one_apply]; unfold c; pay []

lemma err_eps : s.err ≺ (fun i => (s.p i).eps 4) :=
  s.tiny fun _ _ => by unfold err; pay []

lemma eps8_err : (fun i => (s.p i).eps 8) ≼ s.err :=
  Growth.of_le (s.rich.mono fun _ _ => by unfold err; pay [])

lemma err_delta : s.err ≼ s.delta :=
  Growth.of_le (s.rich.mono fun _ _ => by unfold err delta; pay [])

lemma delta_gain : s.delta ≺ (fun i => (s.p i).S ^ (-1e-12 : ℝ)) :=
  s.tiny fun _ _ => by unfold delta; pay []

lemma err_one : s.err ≼ 1 :=
  s.err_eps.growth.trans (Growth.of_le (holds_of_all fun i => by
    rw [Pi.one_apply, abs_one, Real.norm_of_nonneg ((s.p i).eps_pos _).le]
    exact ((s.p i).eps_lt_one _).le))

end scales

lemma domain_sub (i : ℕ) {a : ℝ} (ha : 4 ≤ a) :
    s.domain i ⊆ (s.p i).strip a :=
  interior_subset.trans ((s.p i).strip_mono ha)

section

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Soft local jet through order `h+1` at graph scale.
`GJetAt` allows soft losses also in the jet radius; at this fixed
order they only entail soft cost by simple scaling (`Local.jet`). -/
abbrev Local (x : RepresentativeSequence R3)
    (u : RepresentativeSequence (R3 → E)) (A : RepresentativeSequence ℝ) :=
  GJetAt (.upto (fun _ => s.h + 1)) 1 1
    (fun i y => u i (x i + vertScale (s.d i) y)) 0 A

variable {s} {x : RepresentativeSequence R3}
  {u : RepresentativeSequence (R3 → E)} {A B : RepresentativeSequence ℝ}

lemma local_of_jet (h : Ev i, DJetAt (s.h + 1) (s.d i) (u i) (x i) (A i)) :
    s.Local x u A := by
  refine gJetAt_upto.mpr ⟨_, _, Growth.refl _, Growth.refl _, ?_⟩
  internal i
  rw [Pi.one_apply, abs_one]
  exact h

lemma Local.jet (h : s.Local x u A) (ha : A ≺ B) (hb : Ev i, 0 ≤ B i) :
    Ev i, DJetAt (s.h + 1) (s.d i) (u i) (x i) (B i) := by
  obtain ⟨_, _, hr, hv, hj⟩ := gJetAt_upto.mp h
  obtain ⟨_, hc, hd⟩ := hr.slack
  have hm := (hc.pow (s.h + 1)).growth.mul hv
  rw [one_mul] at hm
  have hlt := (hm.trans_smaller ha).lt
  internal i [hb, hj, hd, hlt]
  rw [abs_of_nonneg hb] at hlt
  rw [Pi.one_apply, norm_one] at hd
  exact ((hj.scale (hc.one_le _)).shrink hd).weaken ((le_abs_self _).trans hlt.le)

lemma Local.eval (h : s.Local x u A) : (fun i => u i (x i)) ≼ A := by
  simpa only [Pi.zero_apply, map_zero, add_zero] using h.value

end

lemma slopes (f : Fluid) :
    Ev i, Slopes (s.h + 2) (s.g f i) (s.domain i) ((s.p i).eps 4)⁻¹ := by
  have hr := s.regular
  internal i
  exact ((hr.g_slopes f _ ((s.p i).one_mem_I f)).subset
    (s.domain_sub i (by norm_num))).order (by omega)

variable {x : RepresentativeSequence R3} (hx : Ev i, x i ∈ s.domain i)

section
include hx

/-- Derivative vs secant at the precise jet scale. Uses only the
cheaper-to-prove, less precise slope estimates with costly bounds. -/
lemma sec_error (f : Fluid) : s.Local x (s.sec f - s.input f) s.err := by
  have hs := s.slopes f
  have hr := s.rich
  apply local_of_jet
  internal i
  have hd : |s.d i| ≤ 1 := by unfold d; pay []
  have ha := (s.p i).eps_pos 5
  have hle : |(s.p i).eps 5| ≤ 1 := by
    rw [abs_of_pos ha]
    exact ((s.p i).eps_lt_one _).le
  have hj := DJetOn.of_jet (hs.error isOpen_interior ha.ne' hle) hd _ hx
  rw [Pi.sub_apply]
  change DJetAt _ _ (fun x => (s.g f i 0 x - s.g f i 0 x, _)) _ _
  simp only [sub_self]
  refine JetBoundAt.weaken (JetBoundAt.prodMk (JetBoundAt.const _) hj) ?_
  rw [norm_zero, zero_add]
  unfold err
  pay []

lemma local_input (f : Fluid) : s.Local x (s.input f) 1 := by
  have hsec : s.Local x (s.sec f) (s.K + s.K) := by
    have hd := s.d_le f
    have hr := s.resolved
    apply local_of_jet
    internal i
    exact pack_jet ((hr.jet f _ ((s.p i).one_mem_I f)).resize hd)
      _ (s.domain_sub i (by norm_num) hx)
  rw [← sub_sub_cancel (s.sec f) (s.input f)]
  exact (hsec.weaken (s.hK.add s.hK)).sub ((s.sec_error hx f).weaken s.err_one)

end

lemma q_eq (f : Fluid) :
    Ev i, ∀ a : ℝ, |a| ≤ 1 → ∀ x ∈ s.domain i,
      s.q f i a x = toObs (s.c i) (s.g f i a x) := by
  obtain ⟨K, _, h⟩ := s.good.ok
  have hr := s.regular
  internal i
  intro a ha x hx
  exact (hr.regular a (abs_le.mp ha) f).toGraphed.Q_eq h.schedule (s.domain_sub i le_rfl hx)

lemma q_zero (f : Fluid) (i : ℕ) : s.q f i 0 = Dr.Q (s.l i).toRun f := by
  rw [q, Line.atPar_zero]

/-- Read our outputs exactly using the response map. -/
lemma out_eq (f : Fluid) :
    Ev i, ∀ y ∈ s.domain i, s.out f i y = resp (s.c i) (s.input f i y) := by
  have hn : Ev i, ∀ y ∈ s.domain i, 1 + s.c i * z (s.g f i 0 y) ≠ 0 :=
    holds_all.mpr fun _ => holds_imp.mpr fun hy =>
      (response s.hc (s.local_input hy f).eval).2
  have hl := s.slopes f
  have hq := s.q_eq f
  internal i
  intro y hy
  apply Prod.ext
  · change Dr.Q (s.l i).toRun f y = _
    rw [← s.q_zero]
    exact hq _ (by simp) y hy
  · change deriv (fun a => s.q f i a y) 0 = _
    have hd := resp_deriv (hl.deriv hy) (hn _ hy)
    refine (hd.congr_of_eventuallyEq ?_).deriv
    filter_upwards [Metric.closedBall_mem_nhds (0 : ℝ) one_pos] with a ha
    exact hq a (mem_closedBall_zero_iff.mp ha) y hy

section
include hx

lemma out_local_eq (f : Fluid) :
    Ev i, (fun y => s.out f i (x i + vertScale (s.d i) y)) =ᶠ[𝓝 (0 : R3)]
      fun y => resp (s.c i) (s.input f i (x i + vertScale (s.d i) y)) := by
  have he := s.out_eq f
  internal i
  have ha := Tendsto.const_add (x i) ((vertScale (s.d i)).continuous.tendsto 0)
  rw [map_zero, add_zero] at ha
  exact (ha.eventually (isOpen_interior.mem_nhds hx)).mono (fun _ h => he _ h)

lemma out_local (f : Fluid) : s.Local x (s.out f) 1 := by
  have h := s.local_input hx f
  have hg := ((response s.hc h.value).1.order (Depth.le_all _)).comp
    (f := fun i y => s.input f i (x i + vertScale (s.d i) y))
    (x := (0 : RepresentativeSequence R3)) h.toHAt
  exact hg.congr (s.out_local_eq hx f)

lemma input_compare :
    (fun i => s.input .visc i (x i) - s.input .euler i (x i)) ≼ s.delta := by
  have hc : (fun i => s.sec .visc i (x i) - s.sec .euler i (x i)) ≼ s.delta := by
    have h := s.close
    apply Growth.of_le
    internal i
    have hd := h _ ((s.p i).one_mem_I _) _ (s.domain_sub i (by norm_num) hx)
    rw [sec, sec, ← Pi.sub_apply, ← pack_sub]
    exact le_trans (max_le (hd.1 false) hd.2) (le_abs_self _)
  have he := ((s.sec_error hx .visc).eval.sub (s.sec_error hx .euler).eval).trans s.err_delta
  refine (hc.sub he).congr (holds_of_all fun _ => ?_)
  simp only [Pi.sub_apply]
  rw [sub_sub_sub_comm _ (s.input _ _ _), sub_sub_cancel]

/-- Transfer comparison of values from input to output by
local Lipschitz of the response function. -/
lemma out_compare :
    (fun i => s.out .visc i (x i) - s.out .euler i (x i)) ≼ s.delta := by
  have he := (s.local_input hx .euler).eval
  have hv := (s.local_input hx .visc).eval
  have h := HAt.lipschitz_segment (fun _ hy =>
    (response s.hc (Growth.segment he hv hy)).1.toHAt) trivial (holds_of_all fun _ => one_ne_zero)
  rw [div_one, one_mul] at h
  refine (h.trans (s.input_compare hx).mag).congr ?_
  have heq := s.out_eq .visc
  have heq' := s.out_eq .euler
  internal i [hx, heq, heq']
  rw [heq _ hx, heq' _ hx]

/-- Transfer error estimate, including jets, through the response.
We will use with the inputs obtained from proxies (below). -/
lemma proxy_diff (f : Fluid) {v : RepresentativeSequence (R3 → U)}
    (hv : s.Local x (v - s.input f) s.err) :
    s.Local x (fun i => s.out f i - resp (s.c i) ∘ v i) s.err := by
  have h := s.local_input hx f
  have hc := h.toHAt.comp_diff (f := fun i => resp (s.c i)) (C := 1) hv s.err_one
    (holds_of_all fun _ => one_ne_zero) (d' := .all) (fun _ _ => trivial)
    (fun t ht => by
      -- All points along the segment are still soft, so we can use `response`.
      refine (response s.hc (h.value.add ((hv.value.trans s.err_one).mono ?_))).1.toHAt
      internal i
      rw [uIcc_of_le zero_le_one] at ht
      rw [norm_smul, Real.norm_of_nonneg ht.1]
      exact mul_le_of_le_one_left (norm_nonneg _) ht.2)
  rw [div_one, one_mul] at hc
  refine hc.neg.congr ?_
  have he := s.out_local_eq hx f
  internal i
  filter_upwards [he] with y hy
  rw [Pi.sub_apply, hy, neg_sub, Pi.sub_apply, Pi.sub_apply, add_sub_cancel]
  rfl

end

/-! ## Reading off bands on output cylinders

Choose the pair gauge approximation at each height. Use the base and
secant of that pair in the response formula; the resulting output
approximation still has good gauge and is close on that slice (including
the derivatives through our target order plus one). This sets us up
to apply the band comparison result.
-/

private def layer (X : R2) (z : ℝ) : Set R3 :=
  {x ∈ cylinder X (3 / 2) | x 2 = z}

omit [Scale] in
lemma layer_sub (X : R2) (z : ℝ) :
    layer X z ⊆ box (put X z) 1 1.75 := by
  intro x hx
  have h : ‖x - put X z‖ ^ 2 = ‖hor x - X‖ ^ 2 := by
    rw [← norm_hor_add, map_sub, hor_put, add_eq_left]
    change (x 2 - put X z 2) ^ 2 = 0
    rw [hx.2, put_2, sub_self, sq, zero_mul]
  rw [mem_box, inv_one, vertScale_one, one_apply_eq_self,
    (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp h]
  exact (show _ ≤ _ from hx.1).trans (by norm_num)

lemma cylinder_sub {i} {X} (hX : ‖X‖ ≤ 2 * Real.sqrt (s.p i).κ) :
    cylinder X (3 / 2) ⊆ s.domain i := by
  intro x hx
  apply mem_interior_iff_mem_nhds.mpr
  apply (s.p i).strip_mem_nhds (show (3 / 2 : ℝ) + 2 < 4 by norm_num)
  change ‖hor x‖ ≤ _
  rw [add_mul]
  exact (norm_le_norm_sub_add (hor x) X).trans (add_le_add
    ((show _ ≤ _ from hx).trans (le_mul_of_one_le_right (by norm_num)
      (s.p i).one_le_sqrtκ)) hX)

variable {X : RepresentativeSequence R2}
  {quiet : RepresentativeSequence Bool} {w : RepresentativeSequence Weight}

/-- Inputs for the response on one slice: genuine states vs their proxies. -/
lemma proxies (f : Fluid) (z : RepresentativeSequence ℝ)
    (hX : Ev i, ‖X i‖ ≤ 2 * Real.sqrt (s.p i).κ)
    (hq : Ev i, quiet i = true → s.silent i (X i))
    (hw : Ev i, Matches (s.p i) (s.Λ i) (quiet i) (w i)) :
    ∃ u : RepresentativeSequence (R3 → U),
      (Ev i, HPer 16 (u i)) ∧
      (Ev i, ContDiff ℝ (s.h + 1 : ℕ) (u i)) ∧
      Soft (fun i => Vert (w i) (s.d i) (s.h + 1)) u 1 ∧
      ∀ x : RepresentativeSequence R3, (Ev i, x i ∈ layer (X i) (z i)) →
        (Ev i, x i ∈ s.domain i) → s.Local x (u - s.input f) s.err := by
  let D := fun i => (s.p i).d f 1
  let gauge := fun i => Vert (w i) (D i) (s.h + 2)
  let face := fun i => layer (X i) (z i)
  have hd := s.d_le f
  let e := fun i => (s.p i).eps 8
  -- On this layer use just one of the local approximations.
  have he : Ev i, ∃ u : R3 → U, HPer 16 u ∧ ContDiff ℝ (s.h + 1 : ℕ) u ∧
      (gauge i).Bounds u (s.K i + s.K i) ∧
      DJetOn (s.h + 1) (s.d i) (s.sec f i - u) (face i) (e i + e i) := by
    have hr := s.resolved
    internal i [hr, hX, hq, hw, hd]
    have hcent : put (X i) (z i) ∈ (s.p i).strip 8 := by
      apply (s.p i).strip_mono (by norm_num : (2 : ℝ) ≤ 8)
      rw [Param.strip, mem_ofPred, hor_put]
      exact hX
    obtain ⟨g, hl, hc, hg, he⟩ := hr.local_spec f 1 ((s.p i).one_mem_I f)
      _ hcent _ (by rwa [hor_put]) _ hw
    let a := (s.p i).factor
    have hlow := ((hl true).sub (hl false)).smul a
    refine ⟨pack a g, ?_, ?_, (hg.face false).prod hg.delta, ?_⟩
    · exact fun y j x => Prod.ext ((hl false).hPer (fun _ => hw.lattice) y j x)
        (hlow.hPer (fun _ => hw.lattice) y j x)
    · exact ((hc false).prodMk ((contDiff_const (c := a)).smul ((hc true).sub (hc false)))).of_le
        (WithTop.coe_le_coe.mpr le_top)
    · rw [sec, ← pack_sub]
      exact pack_jet ((he.resize hd).subset (layer_sub _ _))
  simp only [holds_exists, holds_and] at he
  obtain ⟨u, hu, hcu, hg, he⟩ := he
  -- Shrink jet radius in both fluids; still good spectral bounds.
  have hd' : Ev i, 0 < D i := holds_of_all fun i => (s.p i).d_pos f 1
  have hd'' : s.d ≼ D := Growth.of_le (hd.mono fun i h => h.trans (le_abs_self _))
  have hs := ((Soft.of_bounds hg).mono (s.hK.add s.hK)).vert_rescale hd' hd''
  refine ⟨u, hu, hcu, hs.vert_le (by omega), ?_⟩
  -- Close to secant, itself close to true derivative.
  intro x hx hdom
  have herr : s.Local x (s.sec f - u) (e + e) :=
    local_of_jet (by internal i [hx, he]; exact he _ hx)
  rw [← sub_sub_sub_cancel_left _ _ (s.sec f)]
  exact (s.sec_error hdom f).sub (herr.weaken (s.eps8_err.add s.eps8_err))

lemma hh_pow (f : Fluid)
    (hX : Ev i, ‖X i‖ ≤ 2 * Real.sqrt (s.p i).κ)
    (hq : Ev i, quiet i = true → s.silent i (X i))
    (hw : Ev i, Matches (s.p i) (s.Λ i) (quiet i) (w i))
    (ε : ℝ) (he : 0 < ε) :
    Ev i, HH (s.p i) (w i) (X i) (s.h + 1) (s.d i) (scalePower ε i) (s.out f i) := by
  have hcost : (1 : RepresentativeSequence ℝ) ≺ scalePower ε :=
    scalePower_zero ▸ smaller_scalePower he
  have hnn : Ev i, 0 ≤ scalePower ε i := holds_of_all fun i => (scalePower_pos _ i).le
  have happrox : Ev i, ∀ z : ℝ, ∃ g : R3 → Obs × Obs,
      HPer 16 g ∧ ContDiff ℝ (s.h + 1 : ℕ) g ∧
      (Vert (w i) (s.d i) (s.h + 1)).Bounds g (scalePower ε i) ∧
      DJetOn (s.h + 1) (s.d i) (s.out f i - g) (layer (X i) z) ((s.p i).eps 4) := by
    refine holds_all.mpr fun z => ?_
    obtain ⟨u, hp, hd, hg, herr⟩ := s.proxies f z hX hq hw
    obtain ⟨hb, hd⟩ := resp_gauge _ s.hc hg hd
    have hb := hb.bounds hcost hnn
    let g := fun i => resp (s.c i) ∘ u i
    have hj : Ev i, DJetOn (s.h + 1) (s.d i) (s.out f i - g i)
        (layer (X i) (z i)) ((s.p i).eps 4) := by
      unfold DJetOn
      refine holds_all.mpr fun x => holds_imp.mpr fun hx => ?_
      have hdom : Ev i, x i ∈ s.domain i := by
        internal i [hx, hX]
        exact s.cylinder_sub hX hx.1
      exact (s.proxy_diff hdom f (herr x hx hdom)).jet s.err_eps
        (holds_of_all fun i => ((s.p i).eps_pos _).le)
    internal i [hp, hd, hb, hj]
    exact ⟨g i, hp.post _, hd, hb, hj⟩
  have hj : Ev i, DJetOn (s.h + 1) (s.d i) (s.out f i) (s.domain i) (scalePower ε i) := by
    unfold DJetOn
    exact holds_all.mpr fun _ => holds_imp.mpr fun hx => (s.out_local hx f).jet hcost hnn
  internal i [hX, hj, happrox]
  refine ⟨hj.subset (s.cylinder_sub hX), fun z ε hε => ?_⟩
  obtain ⟨g, hp, hd, hb, herr⟩ := happrox z
  exact ⟨g, hp, hd, hb, fun x hx hz => (herr.weaken hε.le) x ⟨hx, hz⟩⟩

/-! ## Assembly -/

lemma readings (ε : ℝ) (he : 0 < ε) :
    Ev i, Dr.Readings (s.l i) s.h (scalePower ε i) (s.Λ i) (s.silent i) := by
  unfold Dynamics.Readings
  refine holds_all.mpr fun X => holds_imp.mpr fun hX =>
    holds_all.mpr fun quiet => holds_imp.mpr fun hq =>
    holds_all.mpr fun w => holds_imp.mpr fun hw => ?_
  have hc : Ev i, ∀ x ∈ s.domain i,
      ‖s.out .visc i x - s.out .euler i x‖ ≤ (s.p i).S ^ (-1e-12 : ℝ) := by
    refine holds_all.mpr fun x => holds_imp.mpr fun hx => ?_
    have h := ((s.out_compare hx).trans_smaller s.delta_gain).lt
    internal i [h]
    rw [abs_of_pos (Real.rpow_pos_of_pos (s.p i).S_pos _)] at h
    exact h.le
  filter_upwards [s.hh_pow .euler hX hq hw ε he, s.hh_pow .visc hX hq hw ε he, hc, hX]
    with i h1 h2 hi hc'
  refine ⟨?_, fun x hx => hi x (s.cylinder_sub hc' hx)⟩
  rintro (_ | _)
  · exact h1
  · exact h2

end Setup

end Endpoint

/-! ## Upgrading readings to final estimates

Use the horizontal band theorem `Spec.Band.compare`. It comes with
a sub-power cost (and an interpolation-share gain for the comparison);
we relax its conclusions to the costs we need here.
-/

section monotone

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {Λ : Carriers} {quiet : Bool} {κ d : ℝ} {l h : ℕ} {A P P' ε δ δ' : ℝ}

lemma WaveTable.Bounds.mono {ks probe} {c : WaveTable E} (hc : c.Bounds ks probe d h A P)
    (hA : 0 ≤ A) (hle : P ≤ P') : c.Bounds ks probe d h A P' :=
  fun k hk => (hc k hk).weaken
    (div_le_div_of_nonneg_right (div_le_div_of_nonneg_right hle (by positivity))
      (by positivity))

lemma BandComparison.mono {s : R2} {f g : R3 → E}
    (hc : BandComparison Λ quiet κ l d h A P ε δ s f g)
    (hA : 0 ≤ A) (hδ : 0 ≤ δ) (hP : P ≤ P') (hδ' : δ ≤ δ') :
    BandComparison Λ quiet κ l d h A P' ε δ' s f g := by
  obtain ⟨ks, center, a, hcard, hq, hcent, hbounds, hbounds', hdiff, he⟩ := hc
  exact ⟨ks, center, a, hcard.trans hP, hq, hcent, hbounds.mono hA hP,
    hbounds'.mono hA hP, hdiff.mono (Real.rpow_nonneg hA _)
      (mul_le_mul hδ' hP ((Nat.cast_nonneg _).trans hcard) (hδ.trans hδ')), he⟩

end monotone

namespace Endpoint

lemma budget [Scale] {p : RepresentativeSequence Param} (hp : Scales p) (h : ℕ)
    {M : RepresentativeSequence ℝ} (hM : Slack M) :
    Ev i, tradeCost h * (M i + M i) *
      ((p i).S ^ (-1e-12 : ℝ)) ^ interpShare h ≤ (p i).endpointGain h := by
  have hg := SoftCost.mul (Growth.const (tradeCost h)) (hM.growth.add hM.growth)
  let e : ℝ := -1e-15 * interpShare h - (-1e-12 * interpShare h)
  have he : 0 < e := by unfold e; linarith [interpShare_pos h]
  filter_upwards [SoftCost.le hg zero_lt_one, hp.n_Rf e he] with i hg hn
  rw [scalePower_one] at hg
  rw [Param.endpointGain, ← Real.rpow_mul (p i).S_pos.le,
    ← le_div_iff₀ (by positivity), ← Real.rpow_sub (p i).S_pos]
  exact hg.trans <| hn.trans <|
    Real.rpow_le_rpow (p i).Rf_pos.le (p i).Rf_S.le he.le

lemma compare_cylinder (h : ℕ) {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {d M ε η : ℝ} {u v : R3 → E} {X : R2}
    (hu : DJetOn (h + 1) d u (cylinder X (3 / 2)) M)
    (hv : DJetOn (h + 1) d v (cylinder X (3 / 2)) M)
    (hM : 1 ≤ M) (he : 0 ≤ ε)
    (hc : ∀ x ∈ cylinder X (3 / 2), ‖u x - v x‖ ≤ ε)
    (hb : tradeCost h * (M + M) * ε ^ interpShare h ≤ η) :
    DJetOn h d (u - v) (cylinder X 1) η := by
  intro x hx
  refine ((hu.sub hv).trade he ?_ ?_).weaken hb
  · exact fun x hx => (hc x hx).trans (le_mul_of_one_le_right he (by linarith only [hM]))
  · intro y hy
    change ‖hor _ - X‖ ≤ _
    rw [map_add, hor_vertScale, add_sub_right_comm]
    refine (norm_add_le _ _).trans ?_
    exact (add_le_add (show ‖hor x - X‖ ≤ 1 from hx) ((norm_hor_le _).trans hy)).trans (by norm_num)

lemma upgrade [Scale] {p : RepresentativeSequence Param} (hp : Scales p)
    (h : ℕ) {M K : RepresentativeSequence ℝ} (hM : Slack M)
    (hpos : Ev i, 0 < K i) (hout : (1 : RepresentativeSequence ℝ) ≺ K) :
    Ev i, Upgrade (p i) h (M i) (K i) := by
  obtain ⟨P, hP, hband⟩ := Band.compare hp h 1e-12
    (Obs × Obs) hM.growth
  have hP' := (hP.trans_smaller hout).lt
  have hM' := (hM.growth.trans_smaller hout).lt
  have hb := budget hp h hM
  have hr := hp.rich
  internal i [hpos, hband, hP', hM', hb, hr]
  rw [abs_of_pos hpos] at hP' hM'
  intro D l heq Λ hΛ silent read X hX quiet hq
  rw [← heq] at hr hband hb hΛ
  obtain ⟨w, hw⟩ := exists_matches (by pay []) hΛ quiet
  obtain ⟨hm, hsup⟩ := read X hX quiet hq w hw
  have hsub : cylinder X 1 ⊆ cylinder X (3 / 2) :=
    fun x hx => le_trans (show ‖hor x - X‖ ≤ 1 from hx) (by norm_num : (1 : ℝ) ≤ 3 / 2)
  have hle : h ≤ h + 1 := by omega
  have hS : 1 ≤ l.p.S := one_le_two.trans l.p.two_S
  refine ⟨?_, ?_, ?_⟩
  · exact fun f => (((hm f).jet.subset hsub).order hle).weaken
      ((le_abs_self _).trans hM'.le)
  · exact compare_cylinder h (hm _).jet (hm _).jet (hM.one_le i) (by positivity) hsup hb
  · have hb := hband.2 (l.p.d_pos .visc 1) hw (hm .visc) (hm .euler) hsup
    exact hb.mono l.p.A_pos.le (Real.rpow_nonneg l.p.S_pos.le _)
      ((le_abs_self _).trans hP'.le)
      (Real.rpow_le_rpow_of_exponent_le hS
        (mul_le_mul_of_nonneg_right (by norm_num) (interpShare_pos h).le))

public theorem api : EndpointAPI where
  readings good regular hK resolved close :=
    Setup.readings ⟨_, _, _, _, _, _, _, good, regular, hK, resolved, close⟩
  gives_slopes := slopes_q
  upgrade := upgrade

end Endpoint
end VorticityPreparation.VortexLayer

end

end OAI.MathematicalPhysics.NavierStokes
