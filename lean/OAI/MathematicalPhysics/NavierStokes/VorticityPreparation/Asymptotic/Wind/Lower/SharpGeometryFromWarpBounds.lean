module

public import OAI.MathematicalPhysics.NavierStokes.VorticityPreparation.Models
public import OAI.MathematicalPhysics.NavierStokes.VorticityPreparation.PotentialSynthesis.Statement
public import OAI.MathematicalPhysics.NavierStokes.VorticityPreparation.Asymptotic.Wind.Ambient
public import OAI.Analysis.AsymptoticField.DescendJet
public import OAI.Analysis.AsymptoticField.VecDescent
import OAI.Analysis.IncompressibleFlow.VolumePreserving.Gevrey
import OAI.Analysis.IncompressibleFlow.VolumePreserving.CompositionDistortion
import OAI.MathematicalPhysics.NavierStokes.VorticityPreparation.AsymptoticSynthesis.Descend
import OAI.Analysis.AsymptoticField.Saturation
import OAI.MathematicalPhysics.NavierStokes.VorticityPreparation.Asymptotic.Wind.CircularChartInSharpNorm
import OAI.Analysis.AsymptoticField.ElemBasic

/-!
# Bridge from real motions and warp bounds to sharp geometry

Two descent routes:

* `Paid.exists_plays` and `Plays.warp`: for a whole block, only
  spatial warp estimates required; really need to descend only its
  endpoint. The rates needn't be slow; they can also depend on
  the point. We get exact sharp warp bounds: all-order jets at
  **point-dependent** widths and amplitudes, with the sharp tradeoff
  between forward and inverse stretching inherited from real estimates.
  As a byproduct we get NI also in a block parameter (`Reel`).
* `board`: for one step, descend the entire path under the spacetime
  jet bound with slow budget. Then it is also a synthesis request.

Also: representatives of points in rooms, rotations, etc.;
the diagonal lemma for extracting improving, slowly worsening models.
-/

open OAI.Analysis.AsymptoticField Hyperfinite
open PlanarIsometry
open SmoothRepresentative OAI.Analysis.Calculus.JetBounds
open OAI.Analysis.IncompressibleFlow.VolumePreserving OAI.Analysis.VectorCalculus
open OAI.Combinatorics.Fin
open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section
namespace VorticityPreparation.Asymptotic.Wind.Lower

open Set Filter
open scoped FastCol Topology
variable [Scale]

open scoped FastVector Hyper

/-! ## Warp descent -/

section

open scoped Matrix.Norms.Elementwise
open Real (exp log)

/-- Hypotheses for descending the estimates. -/
structure Suit (G : Motion) (R P M : ℝ) : Prop where
  supp : G.SupportedIn (Metric.closedBall 0 R)
  rates (x : R3) : ∃ l r : ℝ, l ≤ M ∧ r ≤ M ∧ (l * r) ^ 2 ≤ M ^ 3 ∧ G.Warp 1 x P l r

/-- Smooth representation of an endpoint and its inverse. -/
structure Plays (G : RepresentativeSequence Motion)
    (e : AsymptoticVector3 ≃ AsymptoticVector3) : Prop where
  f : SMVOn (fun i => G i 1) e univ
  b : SMVOn (fun i => (G i).symm 1) e.symm univ

variable {G : RepresentativeSequence Motion} {R P M : RepresentativeSequence ℝ}
  {e : AsymptoticVector3 ≃ AsymptoticVector3}
  {x : AsymptoticVector3} {y : RepresentativeSequence R3}

section Descent
variable {X Y : Type} {E F : ℕ → Type} [Model X E] [Model Y F]
  [∀ i, NormedAddCommGroup (E i)] [∀ i, NormedSpace ℝ (E i)]
  [∀ i, NormedAddCommGroup (F i)] [∀ i, NormedSpace ℝ (F i)]
  [NormedAddCommGroup X] [NormedSpace 𝓡 X] [ModelNorm X E]
  [NormedAddCommGroup Y] [NormedSpace 𝓡 Y] [ModelNorm Y F]
  {g : ∀ i, E i → F i} {z : ∀ i, E i}
  {A B : RepresentativeSequence ℝ}

/-- Spending budget `A` on inverse width, `B` on amplitude. -/
def Envelope (g : ∀ i, E i → F i) (z : ∀ i, E i) (A B : RepresentativeSequence ℝ) :=
  Ev i, 0 < A i ∧ ∀ k, JetBoundAt k 2 (A i)⁻¹ (g i) (z i) (B i)

theorem Envelope.funded {a b : ℝ} (h : Envelope g z A B)
    (ha : A ≼ scalePower a) (hb : B ≼ scalePower b) :
    FundedJet g z (-a) b :=
  FundedJet.of_budget (R := A⁻¹) (by simpa) hb fun k =>
    h.mono fun _ hi => ⟨inv_pos.mpr hi.1, hi.2 k⟩

theorem Envelope.tame (h : Envelope g z A B)
    (ha : PolyGrowth A) (hb : PolyGrowth B) : TameAt g z :=
  let ⟨_, la⟩ := ha
  let ⟨_, lb⟩ := hb
  (h.funded la lb).tame

/-- One budget for inverse width and amplitude; all slow. -/
theorem descend (ha : A ≼ 1) (hpos : ∀ i, 0 < A i)
    (h : ∀ i k x, JetBoundAt k 2 (1 / A i) (g i) x (A i)) :
    ∃ f : X → Y, SMRep g f ∧ ∀ x, JetBound {v | ‖v‖ ≤ 1} f x 1 := by
  have env z : Envelope g z A A :=
    holds_of_all fun i => ⟨hpos i, fun k => by simpa only [one_div] using h i k (z i)⟩
  rw [← scalePower_zero] at ha
  simpa using FundedJet.descend X Y (fun z => (env z).funded ha ha)

end Descent

/-- Admissible spatial warp estimates, sent to the sharp scale. -/
structure Paid (G : RepresentativeSequence Motion)
    (R P M : RepresentativeSequence ℝ) (m : 𝓡) : Prop where
  suit : Ev i, Suit (G i) (R i) (P i) (M i)
  localize : R ≼ 1
  fee : P ≼ 1
  scale : Represents M m

variable {m : 𝓡}

omit [Scale] in
private theorem Suit.symm {g R P M} (s : Suit g R P M) : Suit g.symm R P M where
  supp := s.supp.symm
  rates x := by
    obtain ⟨l, r, a, b, c, d⟩ := s.rates (g.symm 1 x)
    exact ⟨r, l, b, a, by rwa [mul_comm], by simpa using d.symm⟩

namespace Paid
variable (h : Paid G R P M m)
include h

private theorem symm : Paid (fun i => (G i).symm) R P M m :=
  ⟨h.suit.mono (fun _ => Suit.symm), h.localize, h.fee, h.scale⟩

private theorem witnesses (y : RepresentativeSequence R3) :
    ∃ l r : RepresentativeSequence ℝ, ∃ a b : 𝓡, Represents l a ∧ Represents r b ∧
      ‖a‖ ∈ Icc (1 : ℝ) ‖m‖ ∧ ‖b‖ ∈ Icc (1 : ℝ) ‖m‖ ∧
      (Ev i, (l i * r i) ^ 2 ≤ M i ^ 3) ∧
      Ev i, (G i).Warp 1 (y i) (P i) (l i) (r i) := by
  have e := h.suit.mono fun i s => s.rates (y i)
  simp only [holds_exists] at e
  obtain ⟨l, r, g⟩ := e
  obtain ⟨a, ia, ha⟩ := Represents.one.capture_Icc h.scale (x := l)
    (g.mono fun _ d => ⟨d.2.2.2.one_le_l, d.1⟩)
  obtain ⟨b, ib, hb⟩ := Represents.one.capture_Icc h.scale (x := r)
    (g.mono fun _ d => ⟨d.2.2.2.one_le_n, d.2.1⟩)
  have iv {x} (hx : x ∈ Icc 1 m) : ‖x‖ ∈ Icc 1 ‖m‖ :=
    ⟨by simpa using norm_mono zero_le_one hx.1, norm_mono (zero_le_one.trans hx.1) hx.2⟩
  exact ⟨_, _, _, _, ha, hb, iv ia, iv ib, g.mono fun _ d => d.2.2.1, g.mono fun _ d => d.2.2.2⟩

private theorem support (y : RepresentativeSequence R3) :
    (Ev i, G i 1 (y i) = y i) ∨ y ≼ scalePower 0 ∧ (fun i => G i 1 (y i)) ≼ scalePower 0 := by
  have sm {z : RepresentativeSequence R3}
    (hz : Ev i, z i ∈ Metric.closedBall 0 (R i)) : z ≼ scalePower 0 := by
    rw [scalePower_zero]
    exact h.localize.mono' (hz.mono fun _ => mem_closedBall_zero_iff.mp)
  by_cases u : Ev i, y i ∉ Metric.closedBall 0 (R i)
  · exact Or.inl ((h.suit.and u).mono fun _ ⟨s, h⟩ => s.supp _ _ h)
  push Not at u
  exact Or.inr ⟨sm u, sm ((h.suit.and u).mono fun _ ⟨s, h⟩ => s.supp.mapsTo _ h)⟩

private theorem tame : TameOn (fun i => G i 1) (univ : Set (CEu 3)) := by
  intro y x _ hy
  have val : PolyGrowth (fun i => G i 1 (y i)) := by
    rcases h.support y with f | g
    · exact hy.poly.congr (f.mono fun _ => Eq.symm)
    · exact g.2.polyGrowth
  refine ⟨fun k => holds_of_all fun i => (G i).finiteAt 1 k _, ?_⟩
  rintro (_ | k)
  · exact val.mono (holds_of_all fun i => by simp)
  obtain ⟨l, _, _, _, ha, -, -, -, -, e⟩ := h.witnesses y
  have cost := (h.fee.trans_polyGrowth PolyGrowth.one).mul ha.poly
  have env : Envelope (fun i => fderiv ℝ (G i 1)) y (P * l) (P * l) :=
    e.mono fun _ k => ⟨k.pos_mul, k.jetNorm_D⟩
  exact ((env.tame cost cost).poly k).mono (holds_of_all fun _ => norm_iteratedFDeriv_fderiv.ge)

theorem exists_plays : ∃ e, Plays G e := by
  obtain ⟨f, a⟩ := h.tame.exists_sMRepOn (CEu 3)
  obtain ⟨b, c⟩ := h.symm.tame.exists_sMRepOn (CEu 3)
  have left : Function.LeftInverse b f := by
    intro x
    have r := represents_reprSeq x
    exact (c.repOn trivial (a.repOn trivial r)).eq_of_eq r (holds_of_all fun _ => by simp)
  have right : Function.RightInverse b f := by
    intro x
    have r := represents_reprSeq x
    exact (a.repOn trivial (c.repOn trivial r)).eq_of_eq r (holds_of_all fun _ => by simp)
  exact ⟨⟨f, b, left, right⟩, a, c⟩

end Paid

namespace Plays
variable (w : Plays G e)
include w

theorem symm : Plays (fun i => (G i).symm) e.symm := ⟨w.b, w.f⟩

theorem endpoint (hy : VRep y x) : VRep (fun i => G i 1 (y i)) (e x) :=
  w.f.rep trivial hy

theorem jac (hy : VRep y x) :
    MRep (fun i => (G i).D 1 (y i)) (jacobianWithin univ e x) :=
  w.f.fderiv isOpen_univ trivial hy

theorem reg : Regular e :=
  w.f.regMax

private theorem col (j : Fin 3) :
    SMVOn (fun i x => (G i).D 1 x (unitVec j)) (dirDerivWithin univ (asymptoticUnitVec j) e) univ :=
  w.f.partialDeriv isOpen_univ j

omit w in
-- Descend bounds on an operator field column by column.
private theorem by_columns {l s : RepresentativeSequence ℝ} {a b : 𝓡}
    {f : Fin 3 → AsymptoticVector3 → AsymptoticVector3} {g : RepresentativeSequence (R3 → Mat 3 3)}
    (hy : VRep y x)
    (hp : P ≼ 1) (ha : Represents l a) (hb : Represents s b) (pa : 0 < ‖a‖) (pb : 0 < ‖b‖)
    (en : Envelope g y (P * l) (P * s))
    (sm : ∀ j, SMVOn (fun i x => g i x (unitVec j)) (f j) univ) :
    JetBound {v | ‖v‖ ≤ ‖a‖⁻¹} (fun x => Matrix.of fun i j => f j x i) x ‖b‖ := by
  refine JetBound.of_entry pb.le fun i j => (JetBound.apply ?_ i : JetBound _ (fun x => f j x i) _ _)
  specialize sm j
  have u : Envelope (fun i x => g i x (unitVec j)) y (P * l) (P * s) :=
    en.mono fun _ k => ⟨k.1, fun m =>
      ((k.2 m).clm_apply (.const _)).weaken (by rw [norm_unitVec, mul_one])⟩
  have cost {l} {z : 𝓡} (h : Represents l z) (p : 0 < ‖z‖) : P * l ≼ scalePower (log ‖z‖) := by
    have k := h.norm_le_exp_iff.mp (Real.exp_log p).ge
    simpa only [one_mul] using hp.mul k
  have jet := (u.funded (cost ha pa) (cost hb pb)).univ sm (show Represents y (CEu.ofVc x) from hy)
  rw [Real.exp_neg, Real.exp_log pa, Real.exp_log pb] at jet
  exact ⟨sm.regMax.regAt univ_mem, jet.bound⟩

omit w in
private theorem pos {l} {a : 𝓡} (ha : Represents l a) (h : Ev i, 1 ≤ l i) :
    1 ≤ ‖a‖ := by
  simpa using norm_mono zero_le_one (Represents.one.le ha h)

theorem rates {l s : RepresentativeSequence ℝ} {a b : 𝓡}
    (hy : VRep y x)
    (hp : P ≼ 1) (ha : Represents l a) (hb : Represents s b)
    (warp : Ev i, (G i).Warp 1 (y i) (P i) (l i) (s i)) :
    Rates e x ‖a‖ ‖b‖ := by
  have pa := one_pos.trans_le (pos ha (warp.mono fun _ k => k.one_le_l))
  have pb := one_pos.trans_le (pos hb (warp.mono fun _ k => k.one_le_n))
  constructor
  · have en : Envelope (fun i => (G i).D 1) y (P * l) (P * l) :=
      warp.mono fun _ k => ⟨k.pos_mul, k.jetNorm_D⟩
    exact by_columns hy hp ha ha pa pa en w.col
  · have en : Envelope (fun i => (G i).B 1) y (P * l) (P * s) :=
      warp.mono fun _ k => ⟨k.pos_mul, k.jetNorm_B⟩
    exact by_columns (f := fun j x => dirDerivWithin univ
      (asymptoticUnitVec j) e.symm (e x)) hy hp ha hb pa pb en fun j =>
      (w.symm.col j).comp_univ w.f

theorem warp (h : Paid G R P M m) : Warp e ‖m‖ where
  reg := w.reg
  regular_symm := w.symm.reg
  det x := by
    obtain ⟨y, hy⟩ := VRep.exists_rep x
    exact (w.jac hy).det.eq_of_eq Represents.one (holds_of_all fun i => (G i).det ..)
  fixes x hx := by
    obtain ⟨y, hy⟩ := VRep.exists_rep x
    rcases h.support y with f | g
    · exact (w.endpoint hy).eq_of_eq hy f
    · exact (hx.not_ge (by simpa using hy.norm_le_exp_iff.mpr g.1)).elim
  rates x := by
    obtain ⟨y, hy⟩ := VRep.exists_rep x
    obtain ⟨l, r, a, b, ha, hb, ia, ib, pair, f⟩ := h.witnesses y
    refine ⟨_, ia, _, ib, ?_, w.rates hy h.fee ha hb f,
      w.symm.rates (w.endpoint hy) h.fee hb ha (f.mono fun _ k => k.symm)⟩
    have d := norm_mono (sq_nonneg _) (((ha.mul hb).pow 2).le (h.scale.pow 3) pair)
    rw [norm_pow, norm_mul, norm_pow] at d
    refine le_of_sq_le_sq ?_ (by positivity)
    rw [mul_pow ‖m‖, Real.sq_sqrt (norm_nonneg _), ← pow_succ]
    exact d

end Plays

end

/-! ## Families of endpoints -/

section Reel
variable {ι : Type}

/-- Play a family of endpoints. -/
def Reel (G : RepresentativeSequence (ι → Motion)) (S : Set (Hyper ι))
    (e : Hyper ι → AsymptoticVector3 ≃ AsymptoticVector3) : Prop :=
  ∀ ⦃l l'⦄, l ∈ S → Hyper.mk l' = l → Plays (fun i => G i (l' i)) (e l)

variable {G : RepresentativeSequence (ι → Motion)} {S : Set (Hyper ι)}
  {e : Hyper ι → AsymptoticVector3 ≃ AsymptoticVector3}

theorem exists_reel (h : ∀ l', Hyper.mk l' ∈ S → ∃ e, Plays (fun i => G i (l' i)) e) :
    ∃ e, Reel G S e := by
  choose! e w using h
  refine ⟨fun l => e l.seq, ?_⟩
  intro l l' hl h'
  have eq := Hyper.mk_eq.mp (h'.trans l.mk_seq.symm)
  have u := w l.seq (by rwa [l.mk_seq])
  constructor
  · exact u.f.congr_represents fun _ _ _ _ => eq.mono fun i hi => by rw [hi]
  · exact u.b.congr_represents fun _ _ _ _ => eq.mono fun i hi => by rw [hi]

theorem Reel.symm (r : Reel G S e) :
    Reel (fun i x => (G i x).symm) S (fun l => (e l).symm) :=
  fun _ _ h e => (r h e).symm

theorem Reel.ni (r : Reel G S e) :
    NearlyInternalOn (fun p : Hyper ι × AsymptoticVector3 => e p.1 p.2) {p | p.1 ∈ S} := by
  refine ⟨fun i p => (G i p.1 1 (WithLp.toLp _ p.2)).ofLp, ?_⟩
  exact fun _ _ h k => (r h k.fst).endpoint k.snd

end Reel

/-! ## The circle -/

theorem circum {y : RepresentativeSequence R3}
    {p : AsymptoticVector3} (hy : VRep y p) (hp : p ∈ rim) :
    VRep (fun i => VortexWinding.circZ (y i)) (ring p) := by
  have r := (Represents.one.add ((hy.comp 1).div represents_cpi cpi_ne_zero)).csqrt
  have z := ((Represents.natCast 2).mul represents_cpi).mul (hy.comp 2)
  rw [ring_rim hp]
  exact cases_fin_three (r.mul z.ccos) (r.mul z.csin) (hy 0)

theorem axis {a : RepresentativeSequence ℝ} {b}
    (ha : Represents a b) : VRep (fun i => !₂[0, 0, a i]) (mk3 0 b) :=
  cases_fin_three Represents.zero Represents.zero ha

theorem chamber {y : RepresentativeSequence R3}
    {p : AsymptoticVector3} (hy : VRep y p) (hp : p ∈ rim) (b : Bool) :
    VRep (fun i => cyc3 (VortexWinding.Twin.chart b (y i))) (room b p) := by
  cases b
  · simpa [VortexWinding.Twin.chart, VortexWinding.Twin.location,
      room, VortexWinding.circZ] using circum hy hp
  · simp_rw [VortexWinding.Twin.chart, add_comm (VortexWinding.Twin.location _), map_add]
    refine (circum hy hp).add (show VRep _ (mk3 0 4) from ?_)
    exact cases_fin_three Represents.zero Represents.zero (Represents.natCast 4)

theorem spin {z : RepresentativeSequence ℝ} {a} (hz : Represents z a)
    {y : RepresentativeSequence R3} {p} (hy : VRep y p) :
    VRep (fun i => Coil.spinZ (z i) (y i)) (O2.rotate a p) := by
  have t := ((Represents.natCast 2).mul represents_cpi).mul hz
  have sign : (O2.proper a).sign = 1 := rfl
  simp_rw [Coil.spinZ_apply, O2.rotate, O2.act_apply]
  apply cases_fin_three
  · change Represents _ ((O2.proper a).act2 (hor p) 0)
    rw [O2.act2_zero, sign, mul_one]
    exact (t.ccos.mul (hy.comp 0)).sub (t.csin.mul (hy.comp 1))
  · change Represents _ ((O2.proper a).act2 (hor p) 1)
    rw [O2.act2_one, sign, mul_one]
    exact (t.csin.mul (hy.comp 0)).add (t.ccos.mul (hy.comp 1))
  · exact hy.comp 2

/-- Periodic charts stay periodic, including at sharp integer shifts. -/
theorem periodic {X : Type} {E : ℕ → Type} [Model X E] {g : ∀ i, ℝ → E i} {f : 𝓡 → X}
    (hf : RepOn g f univ) (h : ∀ i, Function.Periodic (g i) 1)
    {n} (hn : n ∈ cInt) : Function.Periodic f n := by
  obtain ⟨k, hk⟩ := hn
  intro z
  obtain ⟨Z, hz⟩ := exists_represents z
  apply (hf trivial (hz.add hk)).eq
  convert hf trivial hz using 1
  funext i
  simpa using (h i).zsmul (k i) (Z i)

theorem witness {a : 𝓡} {b : ℝ} (hb : 0 ≤ b)
    (r : Represents (fun _ => b) a) {x : 𝓡} (hx : |x| ≤ a) :
    ∃ z, Represents z x ∧ ∀ i, |z i| ≤ b := by
  obtain ⟨l, u⟩ := abs_le.mp hx
  have h := ((represents_reprSeq x).max r.neg).min r
  rw [max_eq_left l, min_eq_left u] at h
  exact ⟨_, h, fun _ => abs_le.mpr ⟨le_min (le_max_right ..) (neg_le_self hb), min_le_right ..⟩⟩

/-- Even a boundary input has some representatives in the tube. -/
theorem visit {a : 𝓡} {b : ℝ} (hb : 0 ≤ b)
    (r : Represents (fun _ => b) a) {p : AsymptoticVector3} (hp : p ∈ strip a) :
    ∃ y : RepresentativeSequence R3, VRep y p ∧ ∀ i, y i ∈ VortexWinding.ctube b b := by
  obtain ⟨x, hx, bx⟩ := witness hb r hp.1
  obtain ⟨y, hy, by'⟩ := witness hb r hp.2
  exact ⟨fun i => !₂[x i, y i, reprSeq (p 2) i], cases_fin_three hx hy
    (represents_reprSeq _), fun i => ⟨bx i, by' i⟩⟩

theorem occupant {p : AsymptoticVector3} (hp : p ∈ strip 1) :
    ∃ y : RepresentativeSequence R3, VRep y p ∧ ∀ i, y i ∈ VortexWinding.ctube 1 1 :=
  visit zero_le_one Represents.one hp

theorem strip_of {a : 𝓡} {b : ℝ} (r : Represents (fun _ => b) a)
    {y : RepresentativeSequence R3} {p} (hy : VRep y p) (h : Ev i, y i ∈ VortexWinding.ctube b b) :
    p ∈ strip a :=
  ⟨(hy.comp 0).abs.le r (h.mono fun _ => And.left),
   (hy.comp 1).abs.le r (h.mono fun _ => And.right)⟩

/-! ## Slow numbers / budgets -/

section Growth

variable {x y : RepresentativeSequence ℝ} {x' : 𝓡}

theorem slow_mul (a : x ≼ 1) (b : y ≼ 1) : (fun i => x i * y i) ≼ 1 := by
  simpa using! a.mul b

theorem slow_mono (b : y ≼ 1) (h : Ev i, 0 ≤ x i ∧ x i ≤ y i) : x ≼ 1 :=
  b.mono' (h.mono fun _ k => (Real.norm_of_nonneg k.1).le.trans k.2)

theorem represents_small (h : Represents x x') : x ≼ 1 ↔ ‖x'‖ ≤ 1 := by
  simpa [scalePower_zero] using (h.norm_le_exp_iff (r := 0)).symm

theorem small_represents (h : x ≼ 1) : ∃ z : 𝓡, Represents x z ∧ ‖z‖ ≤ 1 := by
  obtain ⟨z, a⟩ := (poly_iff_represents (X := 𝓡)).mp (h.trans_polyGrowth PolyGrowth.one)
  exact ⟨z, a, (represents_small a).mp h⟩

end Growth

def Funds (P x : ℝ) := 0 < x ∧ x ≤ P ∧ x⁻¹ ≤ P

omit [Scale] in
theorem funds {x : ℝ} (p : 0 < x) :
    ∀ᶠ P in atTop, Funds P x := by
  filter_upwards [eventually_ge_atTop x, eventually_ge_atTop x⁻¹] with P a b
  exact ⟨p, a, b⟩

/-- Affording both a number and its inverse, so it gets unit sharp size. -/
theorem afford {x P : RepresentativeSequence ℝ} (hP : P ≼ 1) (h : ∀ i, Funds (P i) (x i)) :
    ∃ z : 𝓡, Represents x z ∧ 0 < z ∧ ‖z‖ = 1 := by
  obtain ⟨z, a, b⟩ := small_represents (slow_mono hP (holds_of_all fun i => ⟨(h i).1.le, (h i).2.1⟩))
  obtain ⟨w, u, v⟩ := small_represents (slow_mono hP (holds_of_all fun i =>
    ⟨(inv_pos.mpr (h i).1).le, (h i).2.2⟩))
  have e : z * w = 1 :=
    (a.mul u).eq_of_eq Represents.one (holds_of_all fun i => mul_inv_cancel₀ (h i).1.ne')
  have l := mul_le_of_le_one_right (norm_nonneg z) v
  rw [← norm_mul, e, norm_one] at l
  exact ⟨_, a, (Represents.zero.le a (holds_of_all fun i => (h i).1.le)).lt_of_ne
    (norm_pos_iff.mp (one_pos.trans_le l)).symm, b.antisymm l⟩

/-! ## Boarding a step -/

/-- Asymptotic synthesis request pinned to representative motions. -/
structure Boards (G : RepresentativeSequence Motion) (R : RepresentativeSequence ℝ)
    (m : AsymptoticSynthesis.Travel) (r : 𝓡) : Prop where
  request : AsymptoticSynthesis.Request 0 r m
  radius : Represents R r
  ge : 1 ≤ r
  unit : ‖r‖ = 1
  f ⦃u s y x⦄ : Represents u s → VRep y x →
    VRep (fun i => G i (u i) (y i)) (m.f s x)
  v ⦃u s y x⦄ : Represents u s → VRep y x →
    VRep (fun i => (G i).velocity (u i) (y i)) (m.v s x)

theorem unitRep {R : RepresentativeSequence ℝ} (h : R ≼ 1) (ge : Ev i, 1 ≤ R i) :
    ∃ r : 𝓡, Represents R r ∧ 1 ≤ r ∧ ‖r‖ = 1 := by
  obtain ⟨r, hr, n⟩ := small_represents h
  have a := Represents.one.le hr ge
  exact ⟨r, hr, a, n.antisymm (by simpa using norm_mono zero_le_one a)⟩

theorem board {G : RepresentativeSequence Motion} {P : RepresentativeSequence ℝ} (h : P ≼ 1)
    (inp : Ev i, PotentialSynthesis.Device.Input (P i) (P i) (G i)) :
    ∃ m r, Boards G P m r := by
  obtain ⟨r, hr, a, n⟩ := unitRep h (inp.mono fun _ k => k.bound.one_le)
  rw [← scalePower_zero] at h
  obtain ⟨m, d, q, -⟩ := AsymptoticSynthesis.descend h le_rfl (b := 0) (by simp) hr le_rfl inp
  exact ⟨m, r, q, hr, a, n,
    fun _ _ _ _ ht hx => d.f.represents ht hx,
    fun _ _ _ _ ht hx => d.v.represents ht hx⟩

section Cheap

omit [Scale]

theorem cheap {T : Motion} (m : T.IsMove) (g : T.IsGevrey)
    (s : ∃ S, IsCompact S ∧ T.SupportedIn S) :
    ∀ᶠ P in atTop, PotentialSynthesis.Device.Input P P T :=
  (m.eventually_bounded g s).mono fun _ h => ⟨m, h.2.ball_of_closedBall, h.1⟩

theorem input_cycle {T : Motion} {P R} (h : PotentialSynthesis.Device.Input R P T) :
    PotentialSynthesis.Device.Input R P (T.conjOrtho cyc3) :=
  ⟨h.move.conjOrtho _,
   ((h.supp.mono Metric.ball_subset_closedBall).conjOrtho_closedBall _).ball_of_closedBall,
   h.bound.conjOrtho _⟩

end Cheap

/-! ## Selecting increasing degrees -/

/-- Choose improving but slowly deteriorating models. -/
theorem slow_diagonal (P : ℕ → ℝ) :
    ∃ k : RepresentativeSequence ℕ, (Hyper.mk k).Big ∧ (fun i => P (k i)) ≼ 1 := by
  have hc (n : ℕ) : NClosed (fun k : RepresentativeSequence ℕ =>
      (Ev i, n ≤ k i) ∧ (fun i => P (k i)) ≼ 1) :=
    (LocalSeq.of (fun _ j => n ≤ j)).closed_holds.and
      ((LocalSeq.of (fun _ j => P j)).closed_growth (LocalSeq.of (fun _ _ => 1)))
  obtain ⟨k, hk⟩ := saturation hc (fun n => ⟨fun _ => n, fun _ hj =>
    ⟨holds_of_all (fun _ => hj), Growth.const _⟩⟩)
  exact ⟨k, fun n => (hk n).1, (hk 0).2⟩

end VorticityPreparation.Asymptotic.Wind.Lower

end

end OAI.MathematicalPhysics.NavierStokes
