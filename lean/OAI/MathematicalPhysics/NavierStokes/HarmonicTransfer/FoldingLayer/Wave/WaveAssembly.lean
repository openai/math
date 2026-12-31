module

import OAI.MathematicalPhysics.NavierStokes.VorticityPreparation.AsymptoticSynthesis.Assemble
public import OAI.Analysis.AsymptoticField.Tropical.NormRules
public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.FoldingLayer.Wave.Axial.Descent
public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.FoldingLayer.Wave.RevolvingWithOneDerivativeCharged
public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.FoldingLayer.LabelRotationAndNodeGeometry
public import OAI.Analysis.AsymptoticField.Hyperfinite.Hyper.Closed
public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.FoldingLayer.DynamicsStatement
public import OAI.Analysis.AsymptoticField.Signature.Sig.Slots
public import OAI.Analysis.AsymptoticField.PlanarIsometry.Symmetry

/-!
# Assembling motions that play the folds
-/

open OAI.Analysis AsymptoticField.Hyperfinite
open AsymptoticField.PlanarIsometry
open AsymptoticField.SeparatedParameters AsymptoticField.Signature
open Harmonic.SolidHarmonic
open OAI.MathematicalPhysics.NavierStokes.VorticityPreparation
open scoped AsymptoticField.StandardScale NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section
namespace HarmonicTransfer.FoldingLayer

open AsymptoticField Set Filter Topology
open scoped Matrix.Norms.Elementwise FastCol

namespace Wave

variable [Scale]

section

/-!
## Synthesize a batch

Here we play one prescribed endpoint with a program, on the
whole workspace. We also need `Ready` -- the trajectory
doesn't run out of some much smaller region, and on sites
it and its spatial derivatives are really cheap.
Crucial here that `AsymptoticSynthesis` keeps sharp radial control
even during motion; also that it gives spatial widths
with no exponent loss in the reference frame.

The reference frame can be dilated according to
the piece of the shuttle.
-/

open AsymptoticSynthesis TwoRegionControl
open Function (uncurry)
open Harmonic.SolidHarmonic.VJet (cscale)
open Real (exp)

/-- Scalar dilatation conjugacy. -/
def dil (z : 𝓡) (f : AsymptoticVector3 → AsymptoticVector3) (x : AsymptoticVector3) := z • f (z⁻¹ • x)

namespace Dil

variable {z : 𝓡} {f b : AsymptoticVector3 → AsymptoticVector3}

lemma left (hz : z ≠ 0) (h : ∀ x, b (f x) = x) (x) : dil z b (dil z f x) = x := by
  rw [dil, dil, inv_smul_smul₀ hz, h, smul_inv_smul₀ hz]

lemma id (hz : z ≠ 0) : dil z id = id := funext fun _ => smul_inv_smul₀ hz _

lemma one : dil 1 f = f := by funext x; simp [dil]

lemma unit (hz : 1 ≤ ‖z‖) {x}
    (hj : CJetOffset {v | ‖v‖ ≤ 1} f (z⁻¹ • x) 1) :
    CJetOffset {v | ‖v‖ ≤ 1} (dil z f) x 1 := by
  have pos := one_pos.trans_le hz
  have kp := inv_pos.mpr pos
  have mid := hj.narrow kp (inv_le_one_of_one_le₀ hz) (B := ‖z‖⁻¹) (by simp)
  have i := (varJet x).const_smul z⁻¹
  rw [norm_inv, mul_one] at i
  exact ((mid.comp_ball i).const_smul z).mono (mul_inv_cancel₀ pos.ne').le

end Dil

/-! ### The raw clip -/

abbrev Motion := 𝓡 → AsymptoticVector3 → AsymptoticVector3

def film (z : 𝓡) (g : AsymptoticSynthesis.Piece) : Clip :=
  fun t => ⟨dil z (g.f t), dil z (g.b t), z • VJet.cscale z⁻¹ (g.cmd t)⟩

variable [p : Params]

/-- Dilatation, norm budget and site input. -/
structure Order (r z : 𝓡) (f b : Motion) (R : ℝ) (S : Set AsymptoticVector3) : Prop where
  draft : Draft r f b
  expand : 1 ≤ ‖z‖
  radius : ‖z‖ ≤ R
  budget : ‖z‖ ≤ arena
  site {x} : x ∈ S → ‖x‖ ≤ 1
  rests {x} : 1 < ‖z‖ → x ∈ S → ∀ t, dil z (f t) x = x

/-- Such an order played in budget. -/
abbrev Ongoing (r : 𝓡) (f b : Motion) (g : AsymptoticSynthesis.Piece) :=
  Success cost 0 (p.S 216) r (power 217) (plan f b) g

namespace Order

variable {r z : 𝓡} {f b : Motion} {g : AsymptoticSynthesis.Piece} {R : ℝ} {S : Set AsymptoticVector3}
  (o : Order r z f b R S) (s : Ongoing r f b g)
include o

lemma ne : z ≠ 0 := norm_pos_iff.mp (one_pos.trans_le o.expand)

lemma small : ‖z⁻¹‖ ≤ 1 := by trop [o.expand]

lemma requested (t x) :
    max R ‖dil z (f t) x‖ = max R ‖x‖ := by
  rw [dil]
  rcases lt_or_ge 1 ‖z⁻¹ • x‖ with h|h
  · rw [o.draft.outside t h, smul_inv_smul₀ o.ne]
  · trop [o.draft.unit t h, h, o.radius, o.expand]

lemma stays (t) {x} (hx : x ∈ S) : ‖dil z (f t) x‖ ≤ 1 := by
  have hh := o.site hx
  rcases lt_or_ge 1 ‖z‖ with h|h
  · rwa [o.rests h hx]
  · rw [dil]
    have e : ‖z⁻¹ • x‖ ≤ 1 := by trop [o.small, hh]
    trop [o.draft.unit t e, h]

variable [FarApart]
include s

/-- Same radius as request (or both within unit). -/
lemma reach_radius {a : ℝ} (ha : 1 ≤ a) (t x) :
    max a ‖dil z (g.f t) x‖ = max a ‖dil z (f t) x‖ := by
  let y := z⁻¹ • x
  have h : ‖clen (g.f t y) - clen (f t y)‖ ≤ exp (-(p.S 216)) :=
    s.radial_sharp t y
  rw [dil, dil, norm_smul, norm_smul]
  change max a (‖z‖ * ‖g.f t y‖) = max a (‖z‖ * ‖f t y‖)
  rw [← norm_clen (g.f t y), ← norm_clen (f t y)]
  trop [h, o.budget, ha]

lemma quiet_site (t) {x} (hx : x ∈ S) :
    JetBound {v | ‖v‖ ≤ 1} (dil z (g.f t)) x 1 := by
  have h := s.space_f le_rfl t (x := z⁻¹ • x) (by trop [o.small, o.site hx])
  simp only [Rate, mul_zero, neg_zero, Real.exp_zero] at h
  refine (Dil.unit o.expand h.toOffset).cjet ?_
  exact max_le_iff.mp ((o.reach_radius s le_rfl t x).trans_le
    (max_le le_rfl (o.stays t hx))) |>.2

lemma plays [HarmCol] [HarmColShift] {t x}
    (hx : ‖dil z (g.f t) x‖ ≤ arena) :
    HasDerivAt (fun s => dil z (g.f s) x)
      (VJet.ceval (film z g t).p (dil z (g.f t) x)) t := by
  have room : clen (g.f t (z⁻¹ • x)) ≤ power 217 := by
    apply le_of_lt
    apply col_lt (cpowN_pos _).le
    rw [norm_clen]
    rw [dil] at hx
    trop [hx, o.expand]
  simp only [film, Harmonic.SolidHarmonic.VJet.ceval_smul,
    Harmonic.SolidHarmonic.VJet.ceval_cscale, dil,
    inv_smul_smul₀ o.ne, s.wave t room]
  exact (s.ode t (z⁻¹ • x)).const_smul z

omit o s in
private lemma reach_rate {X Y : Type} {X₀ Y₀ : ℕ → Type}
    [Model X X₀] [NormedAddCommGroup X] [NormedSpace 𝓡 X]
    [Model Y Y₀] [NormedAddCommGroup Y] [NormedSpace 𝓡 Y] [ModelVectorSpace Y Y₀]
    {c : ℝ} (hc : c ≤ p.S 215)
    {a : X → Y} (hr : Regular a) (hj : ∀ x, Rate c a x) :
    Reach (e 215 * e 215) a :=
  Reach.from_cost hr (by trop []) (by trop []) fun x =>
    ((hj x).toOffset.mono (Real.exp_le_exp.mpr hc)).mono_set fun _ hv =>
      (show _ ≤ exp (-c) from (show _ ≤ (e 215)⁻¹ from hv).trans (by trop [lin%hc]))

omit s in
private lemma stretch {c : ℝ} (hc : c ≤ p.S 215) {a : Motion}
    (hr : Regular (uncurry a))
    (hj : ∀ x, Rate c (fun u => uncurry a u - u.2) x) :
    Reach (e 214) (fun u : 𝓡 × AsymptoticVector3 => dil z (a u.1) u.2) := by
  have i := Reach.id (X := 𝓡 × AsymptoticVector3)
  have start : Reach (e 215 * e 215) (uncurry a) := by
    simpa only [sub_add_cancel] using
      (reach_rate hc (hr.sub i.snd.reg) hj).add (i.snd.mono (by trop []))
  have arg := i.fst.prod ((i.snd.smul le_rfl o.small).mono (one_mul _).le)
  exact ((start.pre arg).smul (by trop []) o.budget).mono (by trop [])

variable [HarmColShift]

lemma ready [HarmCol] (h : cost ≤ p.B 1) : Ready R S (e 214) (film z g) := by
  have hc : cost * p.S 216 ≤ p.S 215 :=
    (mul_le_mul_of_nonneg_right h (by separate)).trans (by separate)
  have small : ‖VJet.cscale (d := 2) z⁻¹‖ ≤ 1 :=
    (Harmonic.SolidHarmonic.VJet.norm_cscale_le _ _).trans (by rw [max_eq_left o.small, one_pow])
  refine ⟨?_, ?_, fun t => Dil.left o.ne (s.left_inv t),
    fun t => Dil.left o.ne (s.right_inv t), ?_, ?_, o.quiet_site s, o.plays s⟩
  · have v := (reach_rate hc s.regular_cmd s.rate_cmd).clm _ small
    exact (((v.pre Reach.id.fst).smul (by trop []) o.budget).mono (by trop [])).prod
      ((o.stretch hc s.regular_f s.joint_f).prod (o.stretch hc s.regular_b s.joint_b))

  · intro t
    change ‖z • VJet.cscale z⁻¹ (g.cmd t)‖ ≤ e 214
    have m := (s.rate_cmd t).norm.trans (Real.exp_le_exp.mpr hc)
    trop [m, small, (VJet.cscale z⁻¹).le_opNorm (g.cmd t), o.budget]
  · intro t x
    exact (o.reach_radius s (o.expand.trans o.radius) t x).trans (o.requested t x)
  · intro t x
    change (jacobianWithin univ (fun y => z • g.f t (z⁻¹ • y)) x).det = 1
    rw [jacobianWithin_smul_left (fun y => g.f t (z⁻¹ • y)),
      jacobianWithin_comp_smul, smul_inv_smul₀ o.ne, s.det]

lemma take [HarmCol] (h : cost ≤ p.B 1) :
    Take R S (e 214) id (dil z (f 1)) (film z g) := by
  have q {t} (ht : t ≤ 0 ∨ 1 ≤ t) : (film z g t).p = 0 := by
    have a : t ∉ Ioo (0 : 𝓡) 1 := fun b => ht.elim b.1.not_ge b.2.not_ge
    simp [film, s.quiet a]
  exact ⟨o.ready s h, fun l => ⟨by simp only [film, s.before l, Dil.id o.ne], q (.inl l)⟩,
    fun l => ⟨congrArg (dil z) ((s.after l).trans s.endpoint), q (.inr l)⟩⟩

end Order

variable [FarApart] [HarmCol] [HarmColShift]

/-- Synthesize a whole batch (only jointly near-internal; no estimates
across the index set needed). -/
lemma batch [HarmColAlgebra]
    {X : Type} {X₀ : ℕ → Type} [Model X X₀]
    {d : Set X} {r : 𝓡} {z : X → 𝓡} {f b : X → Motion}
    {R : X → ℝ} {S : X → Set AsymptoticVector3}
    (h : cost ≤ p.B 1) (hd : KSet d) (hr : 1 ≤ r) (hm : ‖r‖ ≤ 1)
    (o : ∀ i ∈ d, Order r (z i) (f i) (b i) (R i) (S i))
    (nz : NearlyInternalOn z d)
    (nf : NearlyInternalOn (fun p => uncurry (f p.1) p.2) (d ×ˢ univ))
    (nb : NearlyInternalOn (fun p => uncurry (b p.1) p.2) (d ×ˢ univ)) :
    ∃ u : X → Clip, Film u d ∧
      ∀ i ∈ d, Take (R i) (S i) (e 214) id (dil (z i) (f i 1)) (u i) := by
  have a : Family 0 (p.S 216) r (power 217) d (fun i => plan (f i) (b i)) :=
    ⟨le_rfl, by separate, hr, (col_lt (cpowN_pos _).le (by trop [hm])).le,
      by simpa, by trop [], .inl hd, fun i hi => (o i hi).draft.request,
      Draft.family_ni_v (fun i hi => (o i hi).draft) nf nb⟩
  obtain ⟨g, w⟩ := synthesize a
  refine ⟨fun i => film (z i) (g i), ?_, fun i hi => (o i hi).take (w.success i hi) h⟩
  have n : NearlyInternalOn (fun p => p) (d ×ˢ (univ : Set (𝓡 × AsymptoticVector3))) := .id
  have v := nz.comp n.fst (fun _ hp => hp.1)
  have l := v.inv (fun _ hp => (o _ hp.1).ne)
  have i := n.fst.prod (n.snd.fst.prod (l.smul n.snd.snd))
  have x := w.ni_f.comp i (fun _ hp => ⟨hp.1, trivial⟩)
  have y := w.ni_b.comp i (fun _ hp => ⟨hp.1, trivial⟩)
  have t := w.ni_cmd.comp (n.fst.prod n.snd.fst) (fun _ hp => ⟨hp.1, trivial⟩)
  have cmd := (Harmonic.SolidHarmonic.VJet.regular_cscale _).ni.after (l.prod t)
  exact (v.smul cmd).prod ((v.smul x).prod (v.smul y))

end

section

/-!
## Assemble the strokes

Synthesize batches, then stitch the exceptional first step,
where we want both the shuttle and a fold.

Strokes thus achieved are cheap on their *sites*, with the
first step allowed expensive motions near the axis itself or
above the deck. We are only concerned with the endpoints
for the moment; symmetric replay schedules come later.
-/

open Axial (wideC deck Lift fee)
open TwoRegionControl

/-- The sites on step i. -/
def sites (i : 𝓡) : Set AsymptoticVector3 :=
  {x | ‖x‖ ≤ 1 ∧ (i = 0 → ∃ y, ‖x - y‖ < 1 ∧ 1 / 2 < area y ∧ y 2 ≤ 5)}

lemma window {x y : AsymptoticVector3} (h : ‖x - y‖ < 1) :
    wideC y ≤ wideC x + 1 / 4 ∧ x 2 - y 2 < 1 := by
  have b i := (norm_le_pi_norm (x - y) i).trans_lt h
  refine ⟨?_, col_lt zero_le_one ((b 2).trans_le norm_one.ge)⟩
  have s i : |y i| ≤ |x i| + 1 / 4 := by
    rw [← sub_sub_cancel (x i) (y i)]
    refine (abs_sub ..).trans (add_le_add le_rfl (col_lt (by positivity) ?_).le)
    rw [norm_abs_eq_norm, norm_div, norm_one, norm_ofNat_col, div_one]; exact b i
  rw [wideC, wideC, ← max_add_add_right]
  exact max_le_max (s 0) (s 1)

lemma on_deck {x} (hx : x ∈ sites 0) : x ∈ deck := by
  obtain ⟨y, h, w, z⟩ := hx.2 rfl
  obtain ⟨a, b⟩ := window h
  constructor
  · contrapose! w
    have m : wideC y ≤ 1 / 2 := (a.trans (add_le_add_left w _)).trans (by norm_num)
    rw [wideC, max_le_iff] at m
    exact (div_le_div_of_nonneg_right
      (add_le_add (sq_le_sq.mpr (m.1.trans (le_abs_self _)))
        (sq_le_sq.mpr (m.2.trans (le_abs_self _)))) zero_le_two).trans (by norm_num)
  · exact (sub_lt_iff_lt_add.mp b).trans_le ((add_le_add_right z _).trans (by norm_num))

lemma deck_open : IsOpen deck :=
  (isOpen_lt continuous_const (by unfold wideC; fun_prop)).inter
    (isOpen_lt (continuous_apply _) continuous_const)

variable {r : Route}

lemma near_place (g : r.Good) {i} (hi : i ∈ r.steps) {x y}
    (hy : ‖y - r.place i x‖ < 1) : y ∈ sites i := by
  have a := g.node (Route.src hi)
  have small := (Mirror.site_limited a x).norm
  refine ⟨by trop [small, hy], ?_⟩
  rintro rfl
  exact ⟨_, hy,
    (a.Y_right (foot x)).trans_eq (congrArg Prod.fst (Mirror.site_project a x)).symm,
    g.low _⟩

lemma site (g : r.Good) {i} (hi : i ∈ r.steps) (x) :
    r.place i x ∈ sites i :=
  near_place g hi (x := x) (by simp)

/-! ### Discrete helpers -/

lemma Film.exception {v : 𝓡 → Clip} (h : Film v r.steps)
    {u : Clip} (f : Film (fun _ => u) r.steps) :
    Film (fun i => if i = 0 then u else v i) r.steps := by
  unfold Film at *
  refine (NearlyInternalOn.ite_int_eq NearlyInternalOn.id.fst (.const 0) (fun _ hp => hp.1.1)
    (fun _ _ => zero_mem _) (f.mono fun _ hp => hp.1) (h.mono fun _ hp => hp.1)).congr ?_
  intro x _
  beta_reduce
  split <;> rfl

/-! ### The target of assembly -/

variable [p : Params]

def price (i : 𝓡) := if i = 0 then ‖rSide‖ else 1

def boost (L : Lift) (i : 𝓡) : AsymptoticVector3 → AsymptoticVector3 :=
  if i = 0 then L.c L.n else id

abbrev Stroke (r : Route) (L : Lift) (i : 𝓡) (k : ℝ) :=
  Take (price i) (sites i) k id (Mirror.road r i 1 ∘ boost L i)

variable [FarApart]

lemma price_low (i) : 1 ≤ price i := by
  rw [price]; split
  · exact Assembly.norm_rSide.le
  · exact le_rfl

lemma price_high (i) : price i ≤ ‖rSide‖ := by
  rw [price]; split
  · exact le_rfl
  · exact Assembly.norm_rSide.le

omit [FarApart] in
lemma price_zero : price 0 = ‖rSide‖ := ite_eq_left rfl

/-! ### The previous frames -/

variable {L : Lift}

lemma ascent_rate (hd : (fee : ℝ) ≤ p.B 1) :
    ‖rSide‖ ^ fee ≤ e 215 := by
  have a : ‖rSide‖ ≤ e 218 := by trop []
  have hp := pow_le_pow_left₀ (norm_nonneg _) a fee
  rw [TwoRegionControl.e, ← Real.exp_nat_mul] at hp
  have l := mul_le_mul_of_nonneg_right hd (show 0 ≤ p.S 218 by separate)
  trop [hp, lin%l]

/-! ### Batches -/

abbrev Reflection (r : Route) (i) := Take (price i) (sites i) (e 214) id (Mirror.road r i 1)
abbrev Epoch (L : Lift) (j) := Take (price 0) (sites 0) (e 214) id (L.step j 1)

section
variable [HarmCol] [HarmColShift] [HarmColAlgebra]

lemma reflect (g : r.Good) (h : AsymptoticSynthesis.cost ≤ p.B 1) :
    ∃ v, Film v r.steps ∧ ∀ i ∈ r.steps, Reflection r i (v i) := by
  have o (i) (hi : i ∈ r.steps) :
      Order Mirror.cap 1 (Mirror.road r i) (Mirror.rear r i) (price i) (sites i) :=
    ⟨Mirror.draft (g.step hi), by simp, by simpa using price_low i, by trop [],
      fun hx => hx.1, by simp⟩
  obtain ⟨v, n, a⟩ := batch h kSet_irange Mirror.one_cap (o 0 g.zero_step).draft.small o
    (.const _) (Mirror.ni g).1 (Mirror.ni g).2
  exact ⟨v, n, fun i hi => by simpa only [Dil.one] using a i hi⟩

lemma epochs (l : L.Good rSide) (h : AsymptoticSynthesis.cost ≤ p.B 1) :
    ∃ v, Film v (Iio L.n) ∧ ∀ j, j < L.n → Epoch L j (v j) := by
  have o (j) (hj : j ∈ Iio L.n) :
      Order 20000 (L.size j) (L.f j) (L.b j) (price 0) (sites 0) := by
    obtain ⟨a, b⟩ := l.height j
    have k := AsymptoticField.norm_mono (zero_le_one.trans a) b
    exact ⟨l.draft j, by simpa using AsymptoticField.norm_mono zero_le_one a,
      by rwa [price_zero], by trop [k], fun hx => hx.1,
      fun _ hx t => l.idle hj t (on_deck hx)⟩
  exact batch h (Hyper.kSet_Iio L.n) (by norm_num) (l.draft 0).small o
    (l.niSize.mono (subset_univ _)) (l.niF.mono (subset_univ _))
    (l.niB.mono (subset_univ _))

end

/-! ### The exceptional step -/

namespace Encore

lemma grid (l : L.Good rSide) :
    ∃ T : Timeline, T.start = 0 ∧ T.stop = 1 ∧ T.n = L.n + 1 ∧
      T.Fits (‖rSide‖⁻¹) := by
  have pos : 0 < L.n + 1 := by transfer k; omega
  let g : Timeline.Grid := ⟨L.n + 1, l.poly.add Hyper.small_one.poly, pos, 0, 1, zero_lt_one⟩
  refine ⟨g.line, g.start, g.stop, rfl, by trop [], fun i hi => ?_⟩
  rw [g.duration hi]
  have e : g.dur = g.n.colNat⁻¹ := by
    change (1 - 0) / _ = _
    rw [sub_zero, one_div]
  rw [e, norm_inv]
  apply inv_anti₀ (norm_pos_iff.mpr g.count_pos.ne')
  change ‖(L.n + 1).colNat‖ ≤ _
  rw [l.poly.colNat_succ]
  trop [l.count]

def target (r : Route) (L : Lift) (j : Hyper ℕ) : AsymptoticVector3 → AsymptoticVector3 :=
  if j < L.n then L.step j 1 else Mirror.road r 0 1

/-- Precompose each already-synthesized epoch with a cumulative map.
Then we can play in sequence. -/
lemma play [HarmCol] (l : L.Good rSide) (hd : (fee : ℝ) ≤ p.B 1)
    {v} (n : Film v (Iio (L.n + 1)))
    (h : ∀ j, j < L.n + 1 → Take (price 0) (sites 0) (e 214) id (target r L j) (v j)) :
    ∃ u, Stroke r L 0 (e 212) u := by
  obtain ⟨T, start, stop, count, fits⟩ := grid l
  let w j := after (L.c j) (L.d j) (v j)
  rw [← count] at n h
  have nw : Film w (Iio T.n) :=
    n.after (l.niC.mono (subset_univ _)) (l.niD.mono (subset_univ _))
  unfold Stroke
  rw [price_zero] at h ⊢
  have s : Sequence T ‖rSide‖⁻¹ ‖rSide‖ (sites 0) (e 213)
      L.c (fun j => target r L j ∘ L.c j) w := {
    fits := fits
    size := by trop []
    start := start
    stop := stop
    piece {j} hj := ((h j hj).after (l.span j) (fun _ hx =>
      (l.anchored j).eventuallyEq_of_mem (deck_open.mem_nhds (on_deck hx)))).mono (by
        trop [ascent_rate hd, pow_nonneg (norm_nonneg rSide) fee])
    seam {j} hj := by
      have jn : j < L.n := by transfer k [count, hj]; omega
      rw [target, ite_eq_left jn, l.succ jn]
  }
  have end_eq : T.last = L.n := by
    unfold Timeline.last
    rw [count]
    transfer k; omega
  exact ⟨stitch T w, by
    simpa only [l.zero, boost, ite_true, end_eq, target, ite_eq_right (lt_irrefl _)] using
      (s.take nw).mono (l := e 212) (by trop [])⟩

end Encore

lemma assemble [HarmCol] [HarmColShift] [HarmColAlgebra]
    (g : r.Good) (l : L.Good rSide)
    (hd : (fee : ℝ) ≤ p.B 1) (hc : AsymptoticSynthesis.cost ≤ p.B 1) :
    ∃ v, Film v r.steps ∧ ∀ i ∈ r.steps, Stroke r L i (e 212) (v i) := by
  obtain ⟨a, na, ha⟩ := reflect g hc
  obtain ⟨b, nb, hb⟩ := epochs l hc
  let v j := if j < L.n then b j else a 0
  have h0 := ha 0 g.zero_step
  have n : Film v (Iio (L.n + 1)) :=
    Film.ite (NearlyInternalOn.cut_lt NearlyInternalOn.id (.const _))
      (nb.mono fun _ h => h.2) (h0.ready.film _)
  have hv (j) (_ : j < L.n + 1) :
      Take (price 0) (sites 0) (e 214) id (Encore.target r L j) (v j) := by
    dsimp only [Encore.target, v]
    split
    · exact hb j ‹_›
    · exact h0
  obtain ⟨u, hu⟩ := Encore.play l hd n hv
  refine ⟨_, na.exception (hu.ready.film _), fun i hi => ?_⟩
  split
  · subst i
    exact hu
  · rename_i hin
    rw [Stroke, boost, ite_eq_right hin, Function.comp_id]
    exact (ha i hi).mono (by trop [])

end

/-!
## Replays and retraces

Give each stroke a symmetrizing schedule from signature theory.
Labels may reflect as well as rotate. As pieces start at the identity
and are paired with their retraces, stitching is straightforward.
-/

open TwoRegionControl
open Harmonic.SolidHarmonic.VJet (ceval crotate)

def gesture (u : Clip) : Gesture where
  f t := (u t).f
  cmd t := VJet.ceval (u t).p

def turn (g : O2) (u : Clip) : Clip := fun t =>
  ⟨g.act ∘ (u t).f ∘ g⁻¹.act,
   g.act ∘ (u t).b ∘ g⁻¹.act,
   VJet.crotate g.mat (u t).p⟩

lemma sites_turn {i} (g : O2) : MapsTo g.act (sites i) (sites i) := by
  have a (y) : area y = (hor y ⬝ᵥ hor y) / 2 := by
    rw [area, dotProduct, Fin.sum_univ_two, sq, sq]
    rfl
  rintro x ⟨h, k⟩
  refine ⟨by simpa, fun e => ?_⟩
  obtain ⟨y, hy, w, z⟩ := k e
  exact ⟨g.act y, by rwa [← map_sub, O2.norm_act], by simpa [a] using w, z⟩

variable {X : Type} {X₀ : ℕ → Type} [Model X X₀]
variable {d : Set X} {v : X → Clip}

lemma Film.turn [HarmColAlgebra] (h : Film v d) {g : X → O2} (hg : NearlyInternalOn g d) :
    Film (fun x => turn (g x) (v x)) d := by
  have i : NearlyInternalOn (fun p => p) (d ×ˢ (univ : Set (𝓡 × AsymptoticVector3))) := .id
  have m := hg.comp i.fst (fun _ hp => hp.1)
  have z := h.eval i.fst (fun _ hp => hp.1) i.snd.fst
    (NearlyInternalOn.actO2 (NearlyInternalOn.inv_o2 m) i.snd.snd)
  have q := (Harmonic.SolidHarmonic.VJet.regular_crotate _).ni.after ((O2.ni_mat.after m).prod z.fst)
  exact q.prod ((NearlyInternalOn.actO2 m z.snd.fst).prod (NearlyInternalOn.actO2 m z.snd.snd))

variable {R k δ : ℝ} {i : 𝓡} {u : Clip}

lemma Ready.rotate [Params] [HarmColAlgebra]
    (h : Ready R (sites i) k u) (g : O2) :
    Ready R (sites i) k (turn g u) := by
  have n := Harmonic.SolidHarmonic.VJet.norm_crotate 2 g.transpose_mat_mul
  have a := g.opNorm_act_le
  have b := g⁻¹.opNorm_act_le
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · have q := h.reach.pre (Reach.id.fst.prod (Reach.id.snd.clm _ b))
    exact (q.fst.clm _ n).prod ((q.snd.fst.clm _ a).prod (q.snd.snd.clm _ a))
  · intro t
    exact ((VJet.crotate g.mat).le_opNorm (u t).p).trans
      ((mul_le_of_le_one_left (norm_nonneg _) n).trans (h.cost t))
  · simp [turn, h.left]
  · simp [turn, h.right]
  · simp [turn, h.radial]
  · intro t x
    rw [← g.act_inv_cancel x, g.jacobianWithin_cov (f := (u t).f), O2.conjugate_det, h.det]
    simp [turn]
  · intro t x hx
    exact CJet.act ((h.site t (sites_turn _ hx)).comp_linear g⁻¹.act
      (fun y hy => le_trans (O2.norm_act ..).le hy)) g
  · intro t x hx
    simp only [turn, Function.comp_apply, O2.norm_act] at hx
    simp only [turn, Function.comp_apply,
      Harmonic.SolidHarmonic.VJet.ceval_crotate g.transpose_mat_mul,
      O2.transpose_mat, O2.mulVec_mat, O2.inv_act_cancel]
    exact g.act.hasFDerivAt.comp_hasDerivAt t (h.ode hx)

def retrace (u : Clip) : Clip := run (-1) (fun t => 1 - t) u

lemma Film.retrace (h : Film v d) : Film (fun x => retrace (v x)) d :=
  h.run (.const _) (by unfold Function.uncurry; fun_prop)

lemma Take.rotate [Params] [HarmColAlgebra] {b}
    (h : Take R (sites i) k id b u) (g : O2) :
    Take R (sites i) k id (g.act ∘ b ∘ g⁻¹.act) (turn g u) where
  ready := h.ready.rotate g
  first ht := ⟨by funext x; simp [turn, (h.first ht).map], by simp [turn, (h.first ht).mute]⟩
  last ht := ⟨by simp [turn, (h.last ht).map], by simp [turn, (h.last ht).mute]⟩

lemma Take.retrace [Params] [HarmCol] {S a b}
    (h : Take R S k a b u) : Take R S k b a (retrace u) where
  ready := (h.ready.run (by intro; ring) le_rfl (by simp)).mono (by simp)
  first ht := (h.last (by simpa using ht)).tempo _
  last ht := (h.first (sub_nonpos.mpr ht)).tempo _

/-! ### Signature schedule -/

namespace Play

variable {s : Sig.Schedule} (l : Sig.Slots s)

def legs (u : Clip) (j : Hyper ℕ) :=
  if l.side j then retrace (turn (s.g (l.pair j)) u) else turn (s.g (l.pair j)) u

def play (u : Clip) := stitch l.T (legs l u)

def goal (b : Map) (j : Hyper ℕ) :=
  (s.g (l.pair j)).act ∘ b ∘ (s.g (l.pair j))⁻¹.act

variable [HarmColAlgebra]

lemma film {j : X → Hyper ℕ} (nj : NearlyInternalOn j d) (hj : MapsTo j d (Iio l.T.n))
    (f : Film v d) : Film (fun x => legs l (v x) (j x)) d := by
  have g := f.turn (s.ni_g.comp (l.ni_pair.comp nj hj) (fun _ hx => l.mem (hj hx)))
  exact Film.ite ((ni_discrete (.discrete _) (· = true)).after (l.ni_side.comp nj hj))
    (g.retrace.mono fun _ hx => hx.1) (g.mono fun _ hx => hx.1)

variable [p : Params] [HarmCol] {b} (h : Take R (sites i) k id b u)
include h

lemma sequence :
    Sequence l.T ‖s.n‖⁻¹ R (sites i) k
      (fun j => if l.side j then goal l b j else id)
      (fun j => if l.side j then id else goal l b j)
      (legs l u) where
  fits := ⟨inv_pos.mpr (one_pos.trans_le s.norm_n.le), fun _ hj => (l.norm hj).symm.le⟩
  size := inv_le_one_of_one_le₀ s.norm_n.le
  start := l.start
  stop := l.stop
  piece _ := by
    rw [legs]
    split
    · exact (h.rotate _).retrace
    · exact h.rotate _
  seam {j} hj := by
    rcases l.follows hj with ⟨p, q, r⟩|⟨p, q, _⟩
    · simp [p, q, r, goal]
    · simp [p, q]

lemma take : Take R (sites i) (k * ‖s.n‖ ^ 2) id b (play l u) := by
  have f := film l NearlyInternalOn.id (fun _ hx => hx) (h.ready.film _)
  have e := l.last l.T.last_add
  have end_eq : goal l b l.T.last = b := by funext x; simp [goal, e, s.g_last]
  simpa [play, l.first, e.2, end_eq] using (sequence l h).take f

lemma replays : (gesture (play l u)).Replays s := by
  refine ⟨fun t => (u t).f, fun b hb t ht x => ?_⟩
  simp only [gesture, play]
  constructor
  · obtain ⟨j, hj, rfl, sj⟩ := l.has1 b hb
    rw [← l.leg1 hj sj, (sequence l h).at_stamp hj ht, legs, ite_eq_right (by simp [sj])]
    simp [Frame.tempo, turn]
  · intro ne
    obtain ⟨j, hj, rfl, sj⟩ := l.has2 b hb ne
    rw [← (l.leg2 hj sj).2, (sequence l h).at_stamp hj ht, legs, ite_eq_left sj]
    simp [Frame.tempo, retrace, run, turn]

end Play

variable [p : Params]

/-- A stroke playing with signature symmetry. -/
structure MotionScore (r : Route) (L : Axial.Lift) (i : 𝓡) (u : Clip) : Prop
    extends Stroke r L i (e 210) u where
  replays : ∃ s : Sig.Schedule, s.symm ∧ ‖s.n‖ ≤ minError⁻¹ ∧ (gesture u).Replays s

lemma scores [FarApart] [HarmCol] [HarmColShift] [HarmColAlgebra]
    [Sig.SymTheory]
    {r : Route} {L : Axial.Lift}
    (g : r.Good) (a : L.Good rSide)
    (hd : (Axial.fee : ℝ) ≤ p.B 1) (hc : AsymptoticSynthesis.cost ≤ p.B 1) :
    ∃ w, Film w r.steps ∧ ∀ i ∈ r.steps, MotionScore r L i (w i) := by
  obtain ⟨z, m, h⟩ := assemble g a hd hc
  obtain ⟨s, n, sy⟩ := Sig.exists_schedule (R := e 212) (by trop [])
  obtain ⟨l⟩ := Sig.slots s
  exact ⟨fun i => Play.play l (z i),
    Film.stitch
      (Play.film l NearlyInternalOn.id.snd (fun _ hp => hp.2)
        (m.reindex NearlyInternalOn.id.fst (fun _ hp => hp.1)))
      (fun i hi => (Play.sequence l (h i hi)).synch),
    fun i hi => ⟨(Play.take l (h i hi)).mono (by trop [n]),
      s, sy, by trop [n], Play.replays l (h i hi)⟩⟩

end Wave
end HarmonicTransfer.FoldingLayer

end

end OAI.MathematicalPhysics.NavierStokes
