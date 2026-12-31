module

public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.Relay.Vessel
public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.Relay.LeafOps
public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.Voyage
public import OAI.Analysis.AsymptoticField.FrequencyBand
public import OAI.Analysis.AsymptoticField.MatrixJet
public import OAI.Analysis.AsymptoticField.DirectionalDerivative
public import OAI.Analysis.AsymptoticField.SeparatedParameters.Separated
public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.Vertical.CertificateAndEstimatesOfRR
public import OAI.Analysis.AsymptoticField.Tropical.NormRules
import OAI.Analysis.AsymptoticField.CIWidth
import OAI.Analysis.AsymptoticField.Piola
import OAI.Analysis.AsymptoticField.Chain
import OAI.Analysis.AsymptoticField.Integral


open OAI.Analysis.AsymptoticField SeparatedParameters
open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section

namespace PressureFeedback

open Analysis.AsymptoticField PressureFeedback Set Filter
open Real (exp)
open scoped Topology FastCol Matrix Matrix.Norms.Elementwise

variable [Scale]

namespace Relay

section
/-! ## Calculus on sections -/
variable {g : Deck} {b h : ℝ}

namespace Deck

lemma here_labels (g : Deck) (b : ℝ) : g.here ⊆ g.labels b :=
  prod_mono (g.span_subset_sea b) subset_rfl

variable [Params] {f a : Pt → AsymptoticVector3}

lemma Symbol.weft (hf : g.Symbol b h f) : g.Weft h f where
  ni := hf.reg.ni.mono (g.here_labels b)
  reg _ ht := hf.reg.holdLeft (g.span_subset_sea b ht)
  jet := by
    obtain ⟨C, j⟩ := hf.jet
    refine ⟨C, fun t ht x hx =>
      (j (t, x) ⟨g.span_subset_sea b ht, hx⟩).comp (f := fun y => (t, y)) ?_⟩
    let Q := {d | (0, d) ∈ cap 0 h}
    have : 0 ∈ Q := zero_mem_cap
    apply ((PositiveOrderJetBound.const t (mem_singleton 0)).prod
      (PositiveOrderJetBound.id this subset_rfl)).mono
    rintro ⟨u, v⟩ ⟨rfl, hv⟩
    exact ⟨⟨norm_zero.trans_le (Real.exp_pos _).le, hv.1.2⟩, hv.2⟩
  periodic i z hz := hf.periodic i z (g.here_labels b hz)

lemma Vector.add (hf : g.Vector b h f) (ha : g.Vector b h a) :
    g.Vector b h (fun z => f z + a z) where
  toSymbol := hf.toSymbol.add ha.toSymbol
  tame z hz i := StdBandR.add (hf.tame z hz i) (ha.tame z hz i)

lemma Vector.sub (hf : g.Vector b h f) (ha : g.Vector b h a) :
    g.Vector b h (fun z => f z - a z) where
  toSymbol := hf.toSymbol.sub ha.toSymbol
  tame z hz i := StdBandR.sub (hf.tame z hz i) (ha.tame z hz i)

variable {M : Pt → AsymptoticMatrix3}

lemma Symbol.mulVec (hM : g.Symbol b h M) (hf : g.Symbol b h f) :
    g.Symbol b h (fun z => M z *ᵥ f z) := by
  obtain ⟨_, j⟩ := hM.jet
  obtain ⟨_, j'⟩ := hf.jet
  exact (hM.prod hf).post (fun p => p.1 *ᵥ p.2) (hM.reg.mulVec hf.reg)
    ⟨_, fun z hz => (j z hz).mulVec (j' z hz)⟩

lemma Vector.mulVec (hf : g.Vector b h f) (hM : g.Symbol b h M)
    (ht : ∀ z ∈ g.labels b, ∀ i j, StdBandR (fun x => cycle M z x i j)) :
    g.Vector b h (fun z => M z *ᵥ f z) where
  toSymbol := hM.mulVec hf.toSymbol
  tame z hz i := StdBandR.sum_terms
    (fun j => StdBandR.mul (ht z hz i j) (hf.tame z hz j)) Finset.univ

lemma Vector.gram (hf : g.Vector b h f) (hM : g.Symbol b h M)
    (ht : ∀ z ∈ g.labels b, ∀ i j, StdBandR (fun x => cycle M z x i j)) :
    g.Vector b h (fun z => (M z)ᵀ *ᵥ (M z *ᵥ f z)) :=
  (hf.mulVec hM ht).mulVec hM.transpose fun z hz i j => ht z hz j i

end Deck

variable [param : Params] {e : Ship}

lemma Candidate.grad {p l} (c : Candidate g b h p l)
    (hF : g.Symbol b h g.F)
    (ht : ∀ z ∈ g.labels b, ∀ i j, StdBandR (fun x => Deck.cycle g.F z x i j)) :
    g.Vector b h (l.grad g) :=
  c.k.sub (c.a.gram hF ht)

lemma Ship.Clearance.skim (s : e.Clearance g b) {t} (ht : t ≤ g.stop) :
    e.Clearance (g.skim t) b where
  toPose := s.toPose.skim ht
  volume u hu := s.volume u (Deck.skim_sea ht b hu)
  image u hu := s.image u (Deck.skim_sea ht b hu)

namespace Ship

section Wide

lemma Yard.openW (y : e.Yard g) : IsOpen g.W := y.space.isOpen

variable [Separated param]

lemma Yard.wide (y : e.Yard g) : Wide g.W :=
  fun x hx v hv => y.rim x hx v (dirs_mono le_rfl (by separate) hv)

lemma Wide.ball {S} (w : Wide S) {x} (hx : x ∈ S) {v} (hv : ‖v‖ ≤ exp (-boom)) :
    x + v ∈ S :=
  w x hx v (dirs_space hv le_rfl (by separate))

lemma Wide.shift {S} (w : Wide S) {x} (hx : x ∈ S) (i) {s : 𝓡}
    (hs : ‖s‖ ≤ exp (-boom)) : x + s • asymptoticUnitVec i ∈ S := by
  apply w.ball hx
  rwa [norm_smul, norm_asymptoticUnitVec, mul_one]

end Wide

/-- Columns of the phase Jacobian. -/
def sail (e : Ship) (i : Fin 3) (x : AsymptoticVector3) : Ang :=
  fun j => e.reed.grad j x i

/-- Total derivative in space-angle variables. -/
def D (e : Ship) (i : Fin 3) (f : Pt → AsymptoticVector3) (p : Pt) : AsymptoticVector3 :=
  dirDerivWithin univ (asymptoticUnitVec i, e.sail i p.2.1) (MovingDomain.freeze f p.1) p.2

lemma D_joint (e : Ship) {f : Pt → AsymptoticVector3} {p} (hf : RegularAt f p) (i) :
    e.D i f p = dirDerivWithin univ (0, asymptoticUnitVec i, e.sail i p.2.1) f p :=
  hf.dirDerivWithin_right _

variable [FinalInsertion.Master.Law]

namespace Yard

lemma works (y : e.Yard g) : e.reed.Works := FinalInsertion.Master.Law.works _ y.reed

lemma regular_phase (y : e.Yard g) : Regular g.phase :=
  y.phase.symm ▸ y.works.reg

lemma cd_phase (y : e.Yard g) (x i) :
    HasRegularDerivAlongAt x (asymptoticUnitVec i) g.phase (e.sail i x) := by
  rw [y.phase]
  have r := y.works.reg.regAt (x := x) univ_mem
  refine ⟨r, funext fun j => ?_⟩
  rw [← r.cdr.dirDerivWithin_apply, y.works.dirDerivWithin_phase]
  simp [sail, asymptoticUnitVec]

open Analysis.AsymptoticField.MovingDomain (freeze)
variable {f : Pt → AsymptoticVector3} {t : 𝓡} {x : AsymptoticVector3}

lemma dirDerivWithin_sect (y : e.Yard g) (hf : RegularOn (MovingDomain.freeze f t) (g.W ×ˢ univ))
    (hx : x ∈ g.W) (θ i) :
    dirDerivWithin univ (asymptoticUnitVec i)
      (MovingDomain.freeze (g.sect θ f) t) x = e.D i f (t, x, g.phase x + θ) := by
  refine (Deck.dirDerivWithin_sect_slice y.regular_phase θ (hf.regAt
    ((y.openW.prod isOpen_univ).mem_nhds ⟨hx, trivial⟩)) i).trans ?_
  rw [(y.cd_phase x i).eqn]
  rfl

lemma div_iff (y : e.Yard g) (hf : RegularOn (MovingDomain.freeze f t) (g.W ×ˢ univ)) (hx : x ∈ g.W) :
    (∀ θ, cdiv univ (MovingDomain.freeze (g.sect θ f) t) x = 0) ↔
    (∀ θ, ∑ i, e.D i f (t, x, θ) i = 0) := by
  simp only [cdiv, y.dirDerivWithin_sect hf hx]
  conv_rhs => rw [← (Equiv.addLeft (g.phase x)).forall_congr_right]
  rfl

lemma curl_iff (y : e.Yard g)
    (hf : RegularOn (MovingDomain.freeze f t) (g.W ×ˢ univ)) (hx : x ∈ g.W) :
    (∀ θ, ccurl univ (MovingDomain.freeze (g.sect θ f) t) x = 0) ↔
    (∀ θ i j, e.D i f (t, x, θ) j = e.D j f (t, x, θ) i) := by
  conv_rhs => rw [← (Equiv.addLeft (g.phase x)).forall_congr_right]
  refine forall_congr' fun θ => ?_
  rw [ccurl_eq_axial, axial_eq_zero, Matrix.IsSymm, ← Matrix.ext_iff]
  simp only [Matrix.transpose_apply, jacobianWithin_apply, y.dirDerivWithin_sect hf hx]
  rfl

end Yard
end Ship
end

/-! ## Prices -/

/-- Costs along a probe circle (oscillation tested just at its origin). -/
structure Rate (δ : ℝ) (f : 𝓡 → AsymptoticVector3) (d : ℝ) : Prop where
  ok : 0 ≤ δ
  ni : NearlyInternal f
  mean : ‖intervalIntegral 0 1 f‖ ≤ d
  osc : ‖f 0 - intervalIntegral 0 1 f‖ ≤ δ * d

variable {δ d d' : ℝ}

namespace Rate

variable {f k : 𝓡 → AsymptoticVector3}

lemma nonneg (h : Rate δ f d) : 0 ≤ d := (norm_nonneg _).trans h.mean
lemma mono (h : Rate δ f d) (hd : d ≤ d') : Rate δ f d' :=
  ⟨h.ok, h.ni, h.mean.trans hd, h.osc.trans (mul_le_mul_of_nonneg_left hd h.ok)⟩

lemma rise (h : Rate δ f d) {δ'} (hδ : δ ≤ δ') : Rate δ' f d :=
  ⟨h.ok.trans hδ, h.ni, h.mean, h.osc.trans (mul_le_mul_of_nonneg_right hδ h.nonneg)⟩

lemma bound (h : Rate δ f d) : ‖f 0‖ ≤ max d (δ * d) := by
  exact um_pass (h.osc.trans (le_max_right ..)) (h.mean.trans (le_max_left ..))

lemma of_bound (ok : 0 ≤ δ) (ni : NearlyInternal f)
    (h : ∀ x, ‖f x‖ ≤ min d (δ * d)) : Rate δ f d := by
  have mean := norm_intervalIntegral_le_unit ni.onSet (fun x _ => h x)
  refine ⟨ok, ni, le_min_iff.mp mean |>.1, ?_⟩
  trop [h 0, mean]

lemma add (hf : Rate δ f d) (hk : Rate δ k d) : Rate δ (fun x => f x + k x) d := by
  refine ⟨hf.ok, hf.ni.add hk.ni, ?_, ?_⟩ <;> rw [intervalIntegral_add hf.ni.onSet hk.ni.onSet]
  · exact um_add hf.mean hk.mean
  · rw [add_sub_add_comm]
    exact um_add hf.osc hk.osc

lemma mulVec (h : Rate δ f d) (M : AsymptoticMatrix3) : Rate δ (fun x => M *ᵥ f x) (‖M‖ * d) := by
  refine ⟨h.ok, (NearlyInternalOn.const _).mulVec h.ni, ?_, ?_⟩ <;> rw
    [intervalIntegral_const_mulVec h.ni.onSet]
  · exact (norm_mulVec_le ..).trans (mul_le_mul_of_nonneg_left h.mean (norm_nonneg _))
  · rw [← Matrix.mulVec_sub, mul_left_comm δ]
    exact (norm_mulVec_le ..).trans (mul_le_mul_of_nonneg_left h.osc (norm_nonneg _))

lemma smul (h : Rate δ f d) (c : 𝓡) : Rate δ (fun x => c • f x) (‖c‖ * d) := by
  simpa [norm_smul, Matrix.smul_mulVec] using h.mulVec (c • 1)

lemma neg (h : Rate δ f d) : Rate δ (fun x => -f x) d := by simpa using h.smul (-1)

lemma integral {F : 𝓡 → 𝓡 → AsymptoticVector3} {l r}
    (ni : NearlyInternalOn (fun z : 𝓡 × 𝓡 => F z.1 z.2) (uIcc l r ×ˢ univ))
    (h : ∀ x ∈ uIcc l r, Rate δ (F x) d) :
    Rate δ (fun y => intervalIntegral l r (fun x => F x y)) (‖r - l‖ * d) := by
  let m (x) := intervalIntegral 0 1 (F x)
  have ni0 := ni.mono (prod_mono (subset_refl _) (subset_univ (uIcc 0 1)))
  have nm : NearlyInternalOn m (uIcc l r) := ni0.intervalIntegral_const
  have n := ni.holdRight (mem_univ 0)
  refine ⟨(h _ left_mem_uIcc).ok, ni.swapPair.intervalIntegral_const, ?_, ?_⟩
  · rw [← intervalIntegral_swap ni0]
    exact norm_intervalIntegral_le nm fun x hx => (h x hx).mean
  · rw [← intervalIntegral_swap ni0, ← intervalIntegral_sub n nm, mul_left_comm]
    exact norm_intervalIntegral_le (n.sub nm) fun x hx => (h x hx).osc

end Rate

/-- Cost through the deck, including NI along each probe circle. -/
def Deck.Debt (g : Deck) (f : Pt → AsymptoticVector3) (d : ℝ) : Prop :=
  ∀ p ∈ g.here, Rate (g.delta (p.1, p.2.1)) (cycle f p) d

def Deck.OK (g : Deck) : Prop := ∀ t ∈ g.span, ∀ x ∈ g.W, 0 ≤ g.delta (t, x)

namespace Deck

variable {g : Deck} {f k : Pt → AsymptoticVector3}

lemma cycle_ni {E : Type} {E₀ : ℕ → Type} [Model E E₀] {M : Pt → E}
    (n : NearlyInternalOn M g.here) {p} (hp : p ∈ g.here) : NearlyInternal (cycle M p) :=
  n.comp (regular_roll.ni.after ((NearlyInternalOn.const p).prod NearlyInternalOn.id))
    (fun _ _ => ⟨hp.1, hp.2.1, trivial⟩)

lemma Costs.debt (h : g.Costs f d) (ok : g.OK) (n : NearlyInternalOn f g.here) : g.Debt f d := by
  intro p hp
  refine ⟨ok _ hp.1 _ hp.2.1, cycle_ni n hp, (h _ hp.1 _ hp.2.1 p.2.2).1, ?_⟩
  change ‖f (roll p 0) - _‖ ≤ _
  rw [roll_zero]
  exact (h _ hp.1 _ hp.2.1 p.2.2).2

namespace Debt

lemma costs (h : g.Debt f d) : g.Costs f d := by
  intro t ht x hx θ
  let r := h (t, x, θ) ⟨ht, hx, trivial⟩
  refine ⟨r.mean, ?_⟩
  simpa [cycle] using r.osc

lemma bound (h : g.Debt f d) {p} (hp : p ∈ g.here) :
    ‖f p‖ ≤ max d (g.delta (p.1, p.2.1) * d) := by
  simpa [cycle] using (h p hp).bound

lemma mono (h : g.Debt f d) (hd : d ≤ d') : g.Debt f d' :=
  fun p hp => (h p hp).mono hd

lemma congr (h : g.Debt f d) (e : EqOn k f g.here) : g.Debt k d := by
  intro p hp
  rw [show cycle k p = cycle f p from funext fun _ => e ⟨hp.1, hp.2.1, trivial⟩]
  exact h p hp

lemma add (hf : g.Debt f d) (hk : g.Debt k d) : g.Debt (fun p => f p + k p) d :=
  fun p hp => (hf p hp).add (hk p hp)

lemma neg (h : g.Debt f d) : g.Debt (fun p => -f p) d :=
  fun p hp => (h p hp).neg

lemma sub (hf : g.Debt f d) (hk : g.Debt k d) : g.Debt (fun p => f p - k p) d := by
  simpa only [sub_eq_add_neg] using hf.add hk.neg

lemma integral {F : 𝓡 → Pt → AsymptoticVector3} {l r}
    (ni : NearlyInternalOn (fun z : 𝓡 × Pt => F z.1 z.2) (uIcc l r ×ˢ g.here))
    (h : ∀ x ∈ uIcc l r, g.Debt (F x) d) :
    g.Debt (fun p => intervalIntegral l r (fun x => F x p)) (‖r - l‖ * d) := by
  intro p hp
  apply Rate.integral (F := fun x => cycle (F x) p) _ (fun x hx => h x hx p hp)
  exact ni.comp (NearlyInternalOn.id.fst.prod
    (regular_roll.ni.after ((NearlyInternalOn.const p).prod NearlyInternalOn.id.snd)))
    (fun _ hz => ⟨hz.1, hp.1, hp.2.1, trivial⟩)

end Debt
end Deck
end Relay

namespace Vertical
open Relay

variable [param : Params] {e : Ship} {g : Deck} {b : ℝ}

lemma Paint.bound {w : NonlinearStack.World Index} {f : NonlinearStack.Flight w 16}
    (paint : Paint g b f) {turn} (r : Round e g turn f) [Separated param] :
    ∀ z ∈ g.here, ‖g.F z‖ ≤ ShearAmplifier.cap 811.8 ∧ ‖g.B z‖ ≤ ShearAmplifier.cap 811.8 := by
  rintro ⟨t, x, θ⟩ ⟨ht, hx, _⟩
  by_cases h : x ∈ g.lanes
  · obtain ⟨pf, pb⟩ := paint.near t ht x h θ
    obtain ⟨rf, rb⟩ := (r x h).cost 17 θ t ht
    have sep : exp (-param.B 813) ≤ ShearAmplifier.cap 811.8 := Real.exp_le_exp.mpr (by separate)
    exact ⟨um_transfer rf pf sep, um_transfer rb pb sep⟩
  · obtain ⟨pf, pb, _⟩ := paint.off t ht x ⟨hx, h⟩ θ
    exact ⟨pf, pb⟩

/-- Matrix with small probe oscillation `matte`. -/
structure Coat (g : Deck) (M : Pt → AsymptoticMatrix3) : Prop where
  ni : NearlyInternalOn M g.here
  bound (z) : z ∈ g.here → ‖M z‖ ≤ ShearAmplifier.cap 811.8
  osc (z) : z ∈ g.here → ∀ x, ‖Deck.cycle M z x - M z‖ ≤ matte

/-- Uniform context for the synthesis, also in the skim setting. -/
structure Range (e : Ship) (g : Deck) (b : ℝ) : Prop extends e.Yard g, e.Clearance g b where
  short : ‖g.stop - g.start‖ ≤ 1
  coatF : Coat g g.F
  coatB : Coat g g.B
  tame : ∀ z ∈ g.labels b, ∀ i j, StdBandR (fun x => Deck.cycle g.F z x i j)
  spread (t x) : g.delta (t, x) ∈ Icc
    (exp (-(Expo.gain / 2))) (exp (Expo.gain / 2))
  mono (x) : Monotone (fun t => g.delta (t, x))
  locality (x y : AsymptoticVector3) : ‖y 2 - x 2‖ ≤ exp (-param.B 811.99) →
    ∀ t, g.delta (t, y) = g.delta (t, x)

namespace Range

lemma ok (r : Range e g b) : g.OK :=
  fun t _ x _ => (Real.exp_pos _).le.trans (r.spread t x).1

lemma short_span (r : Range e g b) {t} (ht : t ∈ g.span) : ‖t - g.start‖ ≤ 1 :=
  (norm_mono (sub_nonneg.mpr ht.1) (sub_le_sub_right ht.2 _)).trans r.short

variable [Separated param]

lemma make {w : NonlinearStack.World Index} {f : NonlinearStack.Flight w 16} {turn}
    (r : e.Ready g) (s : Round e g turn f) (c : e.Clearance g b)
    (p : Paint g b f) : Range e g b where
  toYard := r.toYard
  toClearance := c
  short := r.short
  coatF := ⟨c.F.reg.ni.mono (g.here_labels _), fun z hz => (p.bound s z hz).1, p.oscF⟩
  coatB := ⟨c.B.reg.ni.mono (g.here_labels _), fun z hz => (p.bound s z hz).2, p.oscB⟩
  tame := p.saneF
  spread t x := by
    obtain ⟨lo, hi⟩ := e.rise_range x t
    rw [r.delta, mem_Icc, Real.exp_le_exp, Real.exp_le_exp]
    constructor <;> linarith
  mono x t u h := by
    dsimp only
    rw [r.delta, r.delta, Real.exp_le_exp]
    exact sub_le_sub_right (e.rise_mono x h) _
  locality x y h t := by
    rw [r.delta, r.delta, r.locality x y h t]

lemma skim (r : Range e g b) {t} (ht : t ∈ g.span) : Range e (g.skim t) b := by
  have sub : (g.skim t).here ⊆ g.here := prod_mono (Deck.skim_span ht.2) subset_rfl
  have coat {M} (c : Coat g M) : Coat (g.skim t) M :=
    ⟨c.ni.mono sub, fun z hz => c.bound z (sub hz), fun z hz => c.osc z (sub hz)⟩
  exact {
    toYard := r.toYard.skim t
    toClearance := r.toClearance.skim ht.2
    short := r.short_span ht
    coatF := coat r.coatF
    coatB := coat r.coatB
    tame := fun z hz => r.tame z (Deck.skim_labels ht.2 b hz)
    spread := fun _ _ => show (1 : ℝ) ∈ _ from
      ⟨Real.exp_le_one_iff.mpr (by separate), Real.one_le_exp (by separate)⟩
    mono := fun _ _ _ _ => le_rfl
    locality := fun _ _ _ _ => rfl }

end Range

namespace Coat

variable {M : Pt → AsymptoticMatrix3}

lemma transpose (c : Coat g M) : Coat g (fun z => (M z)ᵀ) where
  ni := c.ni.transpose
  bound z hz := (Matrix.norm_transpose _).trans_le (c.bound z hz)
  osc z hz x := by
    simpa [Deck.cycle, ← Matrix.transpose_sub] using c.osc z hz x

/-- Pay to multiply by a nominal coefficient matrix. -/
lemma mulVec [Separated param] (c : Coat g M) (r : Range e g b)
    {f : Pt → AsymptoticVector3} {d} (hf : g.Debt f d) :
    g.Debt (fun z => M z *ᵥ f z) (ShearAmplifier.cap 849 * d) := by
  intro z hz
  let δ := g.delta (z.1, z.2.1)
  let a := Deck.cycle f z
  let m := Deck.cycle M z
  have h : Rate δ a d := hf z hz
  have lo : exp (-(Expo.gain / 2)) ≤ δ := (r.spread _ _).1
  have hi : δ ≤ exp (Expo.gain / 2) := (r.spread _ _).2
  have err : Rate δ (fun x => (m x - M z) *ᵥ a x) (ShearAmplifier.cap 849 * d) := by
    refine .of_bound h.ok (((Deck.cycle_ni c.ni hz).sub (.const _)).mulVec h.ni) fun x => ?_
    have va : ‖a x‖ ≤ max d (δ * d) :=
      hf.bound (p := Deck.roll z x) ⟨hz.1, hz.2.1, trivial⟩
    refine (norm_mulVec_le ..).trans ((mul_le_mul (c.osc z hz x) va
      (norm_nonneg _) (Real.exp_pos _).le).trans ?_)
    unfold matte
    trop [lo, hi, h.nonneg]
  have main := (h.mulVec (M z)).mono (mul_le_mul_of_nonneg_right
    ((c.bound z hz).trans (show ShearAmplifier.cap 811.8 ≤ ShearAmplifier.cap 849 from
      Real.exp_le_exp.mpr (by separate))) h.nonneg)
  change Rate δ (fun x => m x *ᵥ a x) _
  simpa only [Matrix.sub_mulVec, sub_add_cancel] using err.add main

end Coat

end Vertical
end PressureFeedback

end

end OAI.MathematicalPhysics.NavierStokes
