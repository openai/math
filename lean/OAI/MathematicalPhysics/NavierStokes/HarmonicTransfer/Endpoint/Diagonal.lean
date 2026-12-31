module

public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.EndpointDefinition
public import OAI.Analysis.AsymptoticField.SmoothRepresentative.Lift
public import OAI.Analysis.AsymptoticField.SmoothRepresentative.Euclid
public import OAI.Analysis.AsymptoticField.DescendJet
import OAI.Analysis.AsymptoticField.Matrix


open OAI.Analysis.AsymptoticField SmoothRepresentative
open OAI.Analysis.VectorCalculus
open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section

namespace HarmonicTransfer.Endpoint

open Analysis.AsymptoticField Function Set Filter Topology
open scoped ContDiff FastCol

/-! ## Stage diagonal: conditions on representatives -/

variable [Scale]

section

/-- Col sup-norm vectors with Euclidean reps, to use ordinary vector calculus
directly. Throughout these proofs we exploit that `E` and `AsymptoticVector3` are definitionally
the same. Their Model instances are different; thus `Represents` and regularity
distinguish these types while e.g. differentiation does not. -/
abbrev E := CEu 3

/-- Ordinary stage fields. -/
structure Data where
  U : R3
  W : ℝ → R3 → R3
  q : ℝ → R3 → ℝ
  φ : ℝ → R3 → ℝ
  X : ℝ
  Y : ℝ → R3 → R3

/-- Tentative velocity. -/
def Data.w (d : Data) (t : ℝ) (x : R3) :=
  d.U + d.W t x + grad (d.φ t) x

/-- Momentum residual, ready for changing velocity by a gradient
with compensating pressure change. -/
def Data.residual (d : Data) (b : ℝ → R3 → R3) (t : ℝ) (x : R3) :=
  deriv (d.W · x) t + cross (curl (d.W t) x) (b t x) + grad (d.q t) x

/-- Closed time interval in which all the Euler and trajectory
controls will hold. Interior in Col: `slab`. -/
def lane (T : ℝ) := Icc (-(1 / 4)) (T + 1 / 4)

/-- For support control and growth of chart. Interior in Col: `spanTime`. -/
def wide (T : ℝ) := Icc (-(1 / 2)) (T + 1 / 2)

def radius (a : R3) := a 0 ^ 2 + a 1 ^ 2 - 1

def rect (x r : ℝ) : Set R3 :=
  {a | |a 2| ≤ x ∧ radius a ∈ Icc r (1 - r)}

def box (x r : ℝ) : Set R3 :=
  {a | |a 2| < x ∧ radius a ∈ Ioo r (1 - r)}

/-- Rectangle of guaranteed chart quality. -/
def deck (X e : ℝ) := rect (X / 2) (e / 16)

def bulk (X e : ℝ) := rect (X / 50) (e / 2)

/-- Support enclosure (up to Rapid errors), strictly inside the chart in label space. -/
def tube (T X e : ℝ) (Y : ℝ → R3 → R3) : Set (ℝ × R3) :=
  {p | p.1 ∈ wide T ∧ p.2 ∈ Y p.1 '' bulk X e}

/-- The coarse bounds of `Stage` in representative terms:
all spacetime derivatives at a point, cost `C` per derivative. -/
def GrowthAt {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] (C : ℝ)
    (g : ℕ → ℝ → R3 → F) (t : RepresentativeSequence ℝ) (x : RepresentativeSequence R3) : Prop :=
  ∀ k : ℕ, (fun i => iteratedFDeriv ℝ k (uncurry (g i)) (t i, x i)) ≼ scalePower (C - -C * k)

/-- Ordinary quality conditions. Retain the exact geometric margins
and injectivity at launch (to be able to embed the layer). -/
structure Proper (T n e : ℝ) (d : Data) : Prop where
  W : ContDiff ℝ ∞ (uncurry d.W)
  q : ContDiff ℝ ∞ (uncurry d.q)
  φ : ContDiff ℝ ∞ (uncurry d.φ)
  length : 1 / 2 ≤ d.X
  Y : ContDiff ℝ ∞ (uncurry d.Y)
  inj : InjOn (d.Y 0) (deck d.X e)
  good : ∀ t ∈ lane T, ∀ a ∈ deck d.X e,
    n ≤ |(fderiv ℝ (d.Y t) a).det| ∧ 2 / 3 ≤ ‖d.Y t a‖

abbrev Tube (T : RepresentativeSequence ℝ) (C : ℝ) (d : RepresentativeSequence Data) :=
  fun i => tube (T i) (d i).X (scalePower (-C) i) (d i).Y

abbrev OnDeck (C : ℝ) (d : RepresentativeSequence Data) (a : RepresentativeSequence R3) : Prop :=
  Ev i, a i ∈ deck (d i).X (scalePower (-C) i)

/-- Conditions not depending on size of the truncation. -/
@[mk_iff]
structure Fixed (T : RepresentativeSequence ℝ) (C : ℝ) (d : RepresentativeSequence Data) : Prop where
  proper : Ev i, Proper (T i) (scalePower (-2 * C) i) (scalePower (-C) i) (d i)
  length : (fun i => (d i).X) ≼ scalePower C
  U : (fun i => (d i).U) ≼ scalePower C
  W : NearSupport (fun i => uncurry (d i).W) (Tube T C d)
  q : NearSupport (fun i => uncurry (d i).q) (Tube T C d)
  Y (t : RepresentativeSequence ℝ) (a : RepresentativeSequence R3)
    (ht : Ev i, t i ∈ wide (T i)) (ha : OnDeck C d a) :
    GrowthAt C (fun i => (d i).Y) t a
  path (t : RepresentativeSequence ℝ) (a : RepresentativeSequence R3)
    (ht : Ev i, t i ∈ lane (T i)) (ha : OnDeck C d a) :
    Rapid (fun i => deriv ((d i).Y · (a i)) (t i) - (d i).w (t i) ((d i).Y (t i) (a i)))

variable {ι : Type}

/-- Readings at the origin agree (to rapid errors) with prescribed
values; these will be given by a model stage. -/
def Observed (T : RepresentativeSequence ℝ) (index : ι → Fin 3)
    (word : ι → List (Fin 3)) (target : ι → ℕ → ℝ → ℝ)
    (d : RepresentativeSequence Data) : Prop :=
  ∀ j, ∀ t : RepresentativeSequence ℝ, (Ev i, t i ∈ Icc 0 (T i)) →
    Rapid (fun i => iteratedPartialDeriv (word j) ((d i).w (t i)) 0 (index j) - target j i (t i))

/-- Remaining conditions, at each point inside truncation. -/
@[mk_iff]
structure Law (C : ℝ) (d : RepresentativeSequence Data)
    (t : RepresentativeSequence ℝ) (x : RepresentativeSequence R3) : Prop where
  W : GrowthAt C (fun i => (d i).W) t x
  q : GrowthAt C (fun i => (d i).q) t x
  φ : GrowthAt C (fun i => (d i).φ) t x
  sol : Rapid (fun i => coordDivergence ((d i).w (t i)) (x i))
  euler : Rapid (fun i => (d i).residual (d i).w (t i) (x i))

def Local (T : RepresentativeSequence ℝ) (C R : ℝ) (d : RepresentativeSequence Data) : Prop :=
  ∀ t x, (Ev i, t i ∈ lane (T i)) → (Ev i, ‖x i‖ ≤ scalePower R i) → Law C d t x

/-- Post-diagonal hypotheses. -/
structure Global (T : RepresentativeSequence ℝ) (τ : 𝓡) (C : ℝ)
    (d : RepresentativeSequence Data) : Prop extends Fixed T C d where
  pos : 0 < C
  time : Represents T τ
  duration : 0 < τ
  law (t x) (ht : Ev i, t i ∈ lane (T i)) (hx : PolyGrowth x) : Law C d t x

variable {T : RepresentativeSequence ℝ} {τ : 𝓡} {C : ℝ} {index : ι → Fin 3} {word : ι → List (Fin 3)}
  {target : ι → ℕ → ℝ → ℝ}

private theorem closed_fixed : NClosed (Fixed T C) := by
  change NClosed (fun d => Fixed T C d)
  simp_rw [fixed_iff]
  unfold OnDeck GrowthAt NearSupport Tube
  ns_closed
  all_goals apply LocalSeq.closed_rapid; ns_closed

private theorem closed_observed [Countable ι] : NClosed (Observed T index word target) := by
  unfold Observed
  ns_closed

private theorem closed_local (R : ℝ) : NClosed (Local T C R) := by
  unfold Local
  simp_rw [law_iff]
  unfold GrowthAt
  ns_closed

private theorem saturate [Countable ι] (hT : Represents T τ) (hτ : 0 < τ) (hC : 0 < C)
    (h : ∀ R, ∃ d, Fixed T C d ∧ Observed T index word target d ∧ Local T C R d) :
    ∃ d, Global T τ C d ∧ Observed T index word target d := by
  obtain ⟨d, hd⟩ := saturation_antitone
    (P := fun n d => Fixed T C d ∧ Observed T index word target d ∧ Local T C n d)
    (fun n => closed_fixed.and (closed_observed.and (closed_local n)))
    (fun n m e _ hl => ⟨hl.1, hl.2.1, fun t x ht hx => hl.2.2 t x ht
      (hx.mono fun i hi => hi.trans (scalePower_mono (Nat.cast_le.mpr e) i))⟩)
    (fun n => h n)
  refine ⟨d, ⟨(hd 0).1, hC, hT, hτ, ?_⟩, (hd 0).2.1⟩
  intro t x ht hx
  obtain ⟨a, ha⟩ := polyGrowth_iff_le_scalePower.mp hx
  obtain ⟨n, hn⟩ := exists_nat_gt a
  exact (hd n).2.2 t x ht (ha.mono fun i hi => hi.trans (scalePower_mono hn.le i))

/-! ## Tools, used also after saturation -/

section
variable {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {g : ℕ → ℝ → R3 → F} {t : RepresentativeSequence ℝ} {x : RepresentativeSequence R3}

theorem GrowthAt.value (h : GrowthAt C g t x) : (fun i => g i (t i) (x i)) ≼ scalePower C := by
  simpa [Growth] using h 0

theorem GrowthAt.tame (h : GrowthAt C g t x) (hs : Ev i, ContDiff ℝ ∞ (uncurry (g i))) :
    TameAt (fun i => uncurry (g i)) (fun i => (t i, x i)) where
  contDiffAt _ := hs.mono fun _ hi => (hi.of_le (by exact_mod_cast le_top)).contDiffAt
  poly k := (h k).polyGrowth

end

abbrev Lift {Y F : Type} [Model Y (fun _ => F)] [NormedAddCommGroup F] [NormedSpace ℝ F]
    (g : ℕ → ℝ → R3 → F) (f : 𝓡 → E → Y) (S : Set (𝓡 × E)) :=
  SMRepOn (fun i => uncurry (g i)) (uncurry f) S

section
variable {d : RepresentativeSequence Data} {W u : 𝓡 → E → E} {q : 𝓡 → E → 𝓡} {b : ℕ → ℝ → R3 → R3}
  {S : Set (𝓡 × E)}

def eulerOp (W : 𝓡 → E → E) (q : 𝓡 → E → 𝓡) (u : 𝓡 → E → E) (t : 𝓡) (x : E) : E :=
  dirDerivWithin univ 1 (W · x) t + CEu.ofVc (crossProduct (ccurl univ (W t) x) (u t x)) +
    CEu.ofVc (cgrad univ (q t) x)

theorem residual_lift (hS : IsOpen S) (hW : Lift (fun i => (d i).W) W S)
    (hq : Lift (fun i => (d i).q) q S) (hb : Lift b u S) :
    Lift (fun i => (d i).residual (b i)) (eulerOp W q u) S :=
  ((hW.deriv_fst hS).add ((hW.curl_snd (slice_open hS)).cross hb)).add (hq.grad_snd (slice_open hS))

def readout (u : 𝓡 → E → E) (j : Fin 3) (js : List (Fin 3)) (t : 𝓡) : 𝓡 :=
  cds univ (js.map asymptoticUnitVec) (fun x => (u t (CEu.ofVc x)).toVc) 0 j

theorem represents_readout (hS : IsOpen S) (hb : Lift b u S) {s : 𝓡} {t : RepresentativeSequence ℝ}
    (hs : (s, 0) ∈ S) (ht : Represents t s) (j : Fin 3) (js : List (Fin 3)) :
    Represents (fun i => iteratedPartialDeriv js (b i (t i)) 0 j) (readout u j js s) :=
  Rep.ofEuclid ((hb.iteratedPartialDeriv_snd (slice_open hS) js).repOn hs (ht.prod Represents.zero)) j

end

end

/-! ## Representatives of time and label rectangles -/

section

theorem divN {A : RepresentativeSequence ℝ} {a : 𝓡} (ha : Represents A a) (n : ℕ) [n.AtLeastTwo] :
    Represents (fun i => A i / ofNat(n)) (a / ofNat(n)) :=
  ha.div (Represents.ofNat n) (NeZero.ne _)

variable {t T : RepresentativeSequence ℝ} {τ s : 𝓡} {C : ℝ}

def slab (τ : 𝓡) := Ioo (-(1 / 4)) (τ + 1 / 4)
def spanTime (τ : 𝓡) := Ioo (-(1 / 2)) (τ + 1 / 2)

/-- Transfer between neighboring time slabs. Inner (open, Col) →
middle (closed, ordinary) → outer (open, Col). -/
structure Buffer (inner : 𝓡 → Set 𝓡) (middle : ℝ → Set ℝ) (outer : 𝓡 → Set 𝓡) : Prop where
  sub (τ : 𝓡) : inner τ ⊆ outer τ
  capture {T t : RepresentativeSequence ℝ} {τ : 𝓡}
    (hT : Represents T τ) (ht : Ev i, t i ∈ middle (T i)) :
    ∃ s ∈ outer τ, Represents t s
  mem {T t : RepresentativeSequence ℝ} {τ s : 𝓡}
    (hT : Represents T τ) (ht : Represents t s) (hs : s ∈ inner τ) :
    Ev i, t i ∈ middle (T i)

private theorem buffer {d : ℝ} {r R : 𝓡} (hr : Represents (fun _ => d) r) (lt : r < R) :
    Buffer (fun τ => Ioo (-r) (τ + r)) (fun T => Icc (-d) (T + d))
      (fun τ => Ioo (-R) (τ + R)) := by
  have sub (τ : 𝓡) : Icc (-r) (τ + r) ⊆ Ioo (-R) (τ + R) :=
    Icc_subset_Ioo (neg_lt_neg lt) (by gcongr)
  exact {
    sub τ := Ioo_subset_Icc_self.trans (sub τ)
    capture hT ht := by
      obtain ⟨s, hs, rt⟩ := hr.neg.capture_Icc (hT.add hr) ht
      exact ⟨s, sub _ hs, rt⟩
    mem hT ht hs := ((hr.neg.lt ht hs.1).and (ht.lt (hT.add hr) hs.2)).mono
      fun _ h => ⟨h.1.le, h.2.le⟩ }

theorem wider : Buffer spanTime wide times := buffer (divN Represents.one 2) (by norm_num)
theorem narrower : Buffer slab lane spanTime := buffer (divN Represents.one 4) (by norm_num)

theorem slab_contains (τ : 𝓡) : Icc 0 τ ⊆ slab τ :=
  Icc_subset_Ioo (by norm_num) (lt_add_of_pos_right _ (by norm_num))

variable {x r : 𝓡} {a : RepresentativeSequence R3} {z : E} {A R : RepresentativeSequence ℝ}

def crect (x r : 𝓡) : Set E :=
  {z | |z.toVc 2| ≤ x ∧ rad z.toVc ∈ Icc r (1 - r)}

def cbox (x r : 𝓡) : Set E :=
  {z | |z.toVc 2| < x ∧ rad z.toVc ∈ Ioo r (1 - r)}

theorem cbox_sub {x' r' : 𝓡} (hx : x < x') (hr : r' < r) : crect x r ⊆ cbox x' r' :=
  fun _ h => ⟨h.1.trans_lt hx, Icc_subset_Ioo hr (by gcongr) h.2⟩

theorem represents_rad (ha : Represents a z) : Represents (fun i => radius (a i)) (rad z.toVc) :=
  (((Rep.ofEuclid ha 0).pow 2).add ((Rep.ofEuclid ha 1).pow 2)).sub Represents.one

omit [Scale] in
theorem norm_sq (v : R3) : ‖v‖ ^ 2 = v 0 ^ 2 + v 1 ^ 2 + v 2 ^ 2 := by
  simp [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three]

theorem capture_rect (hA : Represents A x) (hR : Represents R r)
    (ha : Ev i, a i ∈ rect (A i) (R i)) : ∃ z ∈ crect x r, Represents a z := by
  have hp : PolyGrowth a := by
    refine (((Represents.ofNat 3).sub hR).add (hA.pow 2)).poly.mono (ha.mono fun i hi => ?_)
    apply le_trans _ (le_abs_self _)
    have hb := hi.2.2
    unfold radius at hb
    linarith only [hb, norm_sq (a i), sq_nonneg (‖a i‖ - 1 / 2), sq_le_sq' (abs_le.mp hi.1).1
      (abs_le.mp hi.1).2]
  obtain ⟨z, hz⟩ := (poly_iff_represents (X := E)).mp hp
  exact ⟨z, ⟨(Rep.ofEuclid hz 2).abs.le hA (ha.mono fun _ h => h.1),
    hR.le (represents_rad hz) (ha.mono fun _ h => h.2.1),
    (represents_rad hz).le (Represents.one.sub hR) (ha.mono fun _ h => h.2.2)⟩, hz⟩

theorem in_box (hA : Represents A x) (hR : Represents R r) (hz : Represents a z) (ha : z ∈ cbox x r) :
    Ev i, a i ∈ box (A i) (R i) :=
  ((Rep.ofEuclid hz 2).abs.lt hA ha.1).and
    ((hR.lt (represents_rad hz) ha.2.1).and ((represents_rad hz).lt (Represents.one.sub hR) ha.2.2))

omit [Scale] in
theorem box_rect (x r : ℝ) : box x r ⊆ rect x r :=
  fun _ h => ⟨h.1.le, Ioo_subset_Icc_self h.2⟩

theorem open_cbox (x r : 𝓡) : OpenRep (cbox x r) := by
  have hc : NearlyInternal (fun z : E => |z.toVc 2|) :=
    ⟨fun _ a => |a 2|, fun _ _ _ hz => (Rep.ofEuclid hz 2).abs⟩
  have hr : NearlyInternal (fun z : E => rad z.toVc) :=
    ⟨fun _ => radius, fun _ _ _ => represents_rad⟩
  exact ((OpenRep.Iio x).preimage hc).inter ((OpenRep.Ioo r (1 - r)).preimage hr)

def chart (X : 𝓡) (C : ℝ) := cbox (X / 2) (cpowN (-C) / 16)

theorem open_chart (X : 𝓡) (C : ℝ) : IsOpen (chart X C) := (open_cbox ..).isOpen

theorem in_deck {d : RepresentativeSequence Data} (hX : Represents (fun i => (d i).X) x)
    (hz : Represents a z) (ha : z ∈ chart x C) : OnDeck C d a :=
  (in_box (divN hX 2) (divN (represents_cpowN (-C)) 16) hz ha).mono
    fun _ h => box_rect _ _ h

variable {I : Set 𝓡} {S : Set E} {g : ℕ → ℝ → R3 → R3} {f : 𝓡 → E → E}

theorem Lift.slice (h : Lift g f (I ×ˢ S)) (hs : s ∈ I) (ht : Represents t s) :
    SMRepOn (fun i => g i (t i)) (f s) S :=
  (h.slice_snd ht).mono fun _ ha => ⟨hs, ha⟩

theorem Lift.det (h : Lift g f (I ×ˢ S)) (hI : IsOpen I) (hS : IsOpen S)
    (hs : s ∈ I) (hz : z ∈ S) (ht : Represents t s) (ha : Represents a z) :
    Represents (fun i => (fderiv ℝ (g i (t i)) (a i)).det) (jacobianWithin univ (f s) z).det := by
  have hl := h.det_snd
    (fun _ => (slice_open (hI.prod hS) _).uniqueDiffOn)
    (fun _ hp => (h.slice hp.1 (represents_reprSeq _)).regOn.diff.differentiableAt
      (hS.mem_nhds hp.2))
  have hp := hl.repOn (show (s, z) ∈ I ×ˢ S from ⟨hs, hz⟩) (ht.prod ha)
  exact hp

end

/-! ## Diagonal: lift each stage and saturate -/

section

namespace Diagonal

abbrev dom (τ : 𝓡) (R : ℝ) : Set (𝓡 × E) :=
  spanTime τ ×ˢ {z : E | ‖z‖ < Real.exp R}
abbrev lab (X : 𝓡) : Set E := labels X
abbrev sheet (τ X : 𝓡) := times τ ×ˢ lab X

abbrev vec (f : 𝓡 → AsymptoticVector3 → AsymptoticVector3) (s : 𝓡) (z : E) := CEu.ofVc (f s z.toVc)
abbrev scalar (f : 𝓡 → AsymptoticVector3 → 𝓡) (s : 𝓡) (z : E) := f s z.toVc

variable {T : RepresentativeSequence ℝ} {τ : 𝓡} {C R : ℝ} {d : RepresentativeSequence Data}

private structure Lifted (T : RepresentativeSequence ℝ)
    (S : Stage τ C R) (d : RepresentativeSequence Data) : Prop where
  U : Represents (fun i => (d i).U) (CEu.ofVc S.U)
  W : Lift (fun i => (d i).W) (vec S.W) (dom τ R)
  q : Lift (fun i => (d i).q) (scalar S.q) (dom τ R)
  φ : Lift (fun i => (d i).φ) (scalar S.φ) (dom τ R)
  X : Represents (fun i => (d i).X) S.X
  Y : Lift (fun i => (d i).Y) (vec S.Y) (sheet τ S.X)
  near_W : NearSupport (fun i => uncurry (d i).W) (Tube T C d)
  near_q : NearSupport (fun i => uncurry (d i).q) (Tube T C d)
  smooth_W : ∀ i, ContDiff ℝ ∞ (uncurry (d i).W)
  smooth_q : ∀ i, ContDiff ℝ ∞ (uncurry (d i).q)
  smooth_φ : ∀ i, ContDiff ℝ ∞ (uncurry (d i).φ)
  smooth_Y : ∀ i, ContDiff ℝ ∞ (uncurry (d i).Y)

private theorem open_dom : OpenRep (dom τ R) := by
  apply (OpenRep.Ioo _ _).prod
  simpa only [Metric.ball, dist_zero_right] using OpenRep.ball (0 : E) (Real.exp R)

private theorem open_lab (X : 𝓡) : OpenRep (lab X) := by
  simpa only [cbox, sub_zero] using! open_cbox X 0

private theorem open_sheet (X : 𝓡) : OpenRep (sheet τ X) :=
  (OpenRep.Ioo _ _).prod (open_lab X)

private theorem into_lab {X x r : 𝓡} (hx : x < X) (hr : 0 < r) :
    crect x r ⊆ lab X := by
  simpa only [cbox, sub_zero] using! cbox_sub hx hr

/-- For the support requirement: lift a chart point (from the core)
to the tube by lifting its label first. -/
private theorem tube_shadow (S : Stage τ C R) (hT : Represents T τ) {X : RepresentativeSequence ℝ}
    (hX : Represents X S.X) {Y : ℕ → ℝ → R3 → R3} (hY : Lift Y (vec S.Y) (sheet τ S.X))
    {s : 𝓡} {z : E} (hs : s ∈ spanTime τ) (hz : z.toVc ∈ S.Y s '' core S.X S.ε) :
    (s, z) ∈ shadow (fun i => tube (T i) (X i) (scalePower (-C) i) (Y i)) := by
  obtain ⟨a, ha, he⟩ := hz
  have hX₀ := S.length.1
  have he₀ := cpowN_pos (-C)
  have hb : CEu.ofVc a ∈ cbox (S.X / 50) (cpowN (-C) / 2) :=
    cbox_sub (x := S.X / 100) (r := S.ε) (by linarith) (by linarith [S.buffer.1]) ha
  obtain ⟨t, ht⟩ := exists_represents s
  obtain ⟨l, hl⟩ := exists_represents (CEu.ofVc a)
  have hpt : (s, CEu.ofVc a) ∈ sheet τ S.X :=
    ⟨wider.sub τ hs, into_lab (by linarith) (by linarith [S.buffer.1]) ha⟩
  have hy := hY.repOn hpt (ht.prod hl)
  have he' : z = vec S.Y s (CEu.ofVc a) := he.symm
  rw [he']
  refine ⟨_, ?_, ht.prod hy⟩
  have ht' := wider.mem hT ht hs
  have hl' := in_box (divN hX 50) (divN (represents_cpowN (-C)) 2) hl hb
  exact (ht'.and hl').mono fun i h => ⟨h.1, l i, box_rect _ _ h.2, rfl⟩

/-- Pick global smooth lifts on our open domains. For the two
compactly supported variables, the tube from `tube_shadow` lets us
require `NearSupport`. -/
private theorem lift_stage (S : Stage τ C R) (hT : Represents T τ) : ∃ d, Lifted T S d := by
  obtain ⟨X, hX⟩ := exists_represents S.X
  obtain ⟨U, hU⟩ := exists_represents (CEu.ofVc S.U)
  have hm : MapsTo (fun p : 𝓡 × E => (p.1, p.2.toVc)) (dom τ R)
      (times τ ×ˢ region R) :=
    fun _ hp => ⟨wider.sub τ hp.1, hp.2⟩
  have ry : RegularOn (uncurry (vec S.Y)) (sheet τ S.X) :=
    CEu.ofVc_smooth.regOn.after (S.particles.reg.comp (CEu.adapter _) (fun _ hp => hp))
  have rw' : RegularOn (uncurry (vec S.W)) (dom τ R) :=
    CEu.ofVc_smooth.regOn.after (S.impulse.reg.comp (CEu.adapter _) hm)
  have rq : RegularOn (uncurry (scalar S.q)) (dom τ R) :=
    S.bern.reg.comp (CEu.adapter _) hm
  have rf : RegularOn (uncurry (scalar S.φ)) (dom τ R) :=
    S.potential.reg.comp (CEu.adapter _) hm
  obtain ⟨Y, hY, sY⟩ := RegOn.exists_sMRepOn ry (open_sheet _)
  obtain ⟨φ, hφ, sφ⟩ := RegOn.exists_sMRepOn rf open_dom
  let K i := tube (T i) (X i) (scalePower (-C) i) (curry (Y i))
  have supp (p : 𝓡 × E) (hp : p ∈ dom τ R) (hn : p ∉ shadow K) :=
    S.support p.1 (wider.sub τ hp.1) p.2.toVc hp.2
      (fun h => hn (tube_shadow S hT hX (Y := fun i => curry (Y i)) hY hp.1 h))
  obtain ⟨W, hW, sW, nW⟩ := RegOn.exists_sMRepOn_support rw' open_dom K
    (fun p hp hx => by_contra fun hn => hx (supp p hp hn).1)
  obtain ⟨q, hq, sq, nq⟩ := RegOn.exists_sMRepOn_support rq open_dom K
    (fun p hp hx => by_contra fun hn => hx (supp p hp hn).2)
  exact ⟨fun i => ⟨U i, curry (W i), curry (q i), curry (φ i), X i, curry (Y i)⟩,
    hU, hW, hq, hφ, hX, hY, nW, nq, sW, sq, sφ, sY⟩

variable {S : Stage τ C R}

private theorem Lifted.w (h : Lifted T S d) :
    Lift (fun i => (d i).w) (vec S.u) (dom τ R) :=
  (((SMRepOn.const h.U).add h.W).add (h.φ.grad_snd (slice_open open_dom.isOpen))).congr
    fun _ hp => S.decomp _ (wider.sub τ hp.1) _ hp.2

/-- Every test point represents a point strictly inside the domain.
There, growth comes from jet bounds; residuals from Col equations. -/
private theorem Lifted.localLaw (h : Lifted T S d) (hT : Represents T τ)
    (D : ℝ) (hD : D < R) : Local T C D d := by
  intro t x ht hx
  obtain ⟨s, hs, rt⟩ := narrower.capture hT ht
  have gx : x ≼ scalePower D := Growth.of_le_scalePower hx
  obtain ⟨z, rz⟩ := (poly_iff_represents (X := E)).mp gx.polyGrowth
  have hz : z.toVc ∈ region R :=
    (rz.norm_le_exp_iff.mpr gx).trans_lt (Real.exp_lt_exp.mpr hD)
  have hp : (s, z) ∈ dom τ R := ⟨hs, hz⟩
  have rp := rt.prod rz
  have hs' := wider.sub τ hs
  have ho : IsOpen (dom τ R) := open_dom.isOpen
  constructor
  -- For growth use Euclidean representative regularity; jet bounds themselves
  -- don't depend on the representative model, so come directly from the cap.
  · exact (SMRepOn.cjet_iff_growth h.W ho hp rp).mp
      ⟨⟨_, ho, hp, h.W.regOn⟩, (S.impulse.jet (s, z.toVc) ⟨hs', hz⟩).bound⟩
  · exact (SMRepOn.cjet_iff_growth h.q ho hp rp).mp
      ⟨⟨_, ho, hp, h.q.regOn⟩, (S.bern.jet (s, z.toVc) ⟨hs', hz⟩).bound⟩
  · exact (SMRepOn.cjet_iff_growth h.φ ho hp rp).mp
      ⟨⟨_, ho, hp, h.φ.regOn⟩, (S.potential.jet (s, z.toVc) ⟨hs', hz⟩).bound⟩
  · exact ((h.w.coordDivergence_snd (slice_open ho)).repOn hp rp).zero_iff.mp (S.sol _ hs' _ hz)
  · exact ((residual_lift ho h.W h.q h.w).repOn hp rp).zero_iff.mp (S.euler _ hs' _ hz)

/-- Every tested label represents one strictly inside the label domain. -/
private theorem Lifted.label (h : Lifted T S d) {a : RepresentativeSequence R3} (ha : OnDeck C d a) :
    ∃ z ∈ lab S.X, Represents a z := by
  obtain ⟨z, hz, rz⟩ := capture_rect (divN h.X 2)
    (divN (represents_cpowN (-C)) 16) ha
  have he := cpowN_pos (-C)
  exact ⟨z, into_lab (by linarith only [S.length.1]) (by positivity) hz, rz⟩

private theorem Lifted.inj (h : Lifted T S d) (hτ : 0 < τ) :
    Ev i, InjOn ((d i).Y 0) (deck (d i).X (scalePower (-C) i)) := by
  have ht : (0 : 𝓡) ∈ times τ := ⟨by norm_num, by positivity⟩
  refine (h.Y.slice ht Represents.zero).eventually_injOn (open_lab _).isOpen (S.injective 0 ht)
    ?_ (fun _ => h.label)
  intro z hz
  exact (bijective_fderiv_of_det
    (norm_pos_iff.mp ((Real.exp_pos _).trans_le (S.jac _ ht _ hz)))).1

private theorem Lifted.proper (h : Lifted T S d) (hT : Represents T τ) (hτ : 0 < τ) (hC : 0 < C) :
    Ev i, Proper (T i) (scalePower (-2 * C) i) (scalePower (-C) i) (d i) := by
  have good : Ev i, ∀ t ∈ lane (T i), ∀ a ∈ deck (d i).X (scalePower (-C) i),
      scalePower (-2 * C) i ≤ |(fderiv ℝ ((d i).Y t) a).det| ∧ 2 / 3 ≤ ‖(d i).Y t a‖ := by
    nonstandard
    intro t ht a ha
    obtain ⟨s, hs, rt⟩ := narrower.capture hT ht
    have hs' := wider.sub τ hs
    obtain ⟨z, hz, rz⟩ := h.label ha
    constructor
    · by_contra hn
      have hb := (h.Y.det isOpen_Ioo (open_lab _).isOpen hs' hz rt rz).norm_le_of_ev
        (represents_cpowN _) ((holds_not.mpr hn).mono fun _ hi => le_of_not_ge hi)
      rw [norm_cpowN] at hb
      exact not_le_of_gt (Real.exp_lt_exp.mpr (by linarith : -2 * C < -C))
        ((S.jac _ hs' _ hz).trans hb)
    · have ry := VRep.norm_sq ((h.Y.slice hs' rt).repOn hz rz)
      refine (((divN (Represents.ofNat 2) 3).pow 2).lt ry ?_).mono ?_
      · exact lt_of_lt_of_le (by norm_num) (S.outside _ hs' _ hz)
      · exact fun i hi => le_of_sq_le_sq hi.le (norm_nonneg _)
  filter_upwards [good, h.inj hτ, (divN Represents.one 2).lt h.X
    (by linarith [S.length.1])] with i g hi hx
  exact ⟨h.smooth_W i, h.smooth_q i, h.smooth_φ i, hx.le, h.smooth_Y i, hi, g⟩

private theorem Lifted.fixed (h : Lifted T S d) (hT : Represents T τ) (hτ : 0 < τ) (hC : 0 < C)
    (hR : C < R) : Fixed T C d where
  proper := h.proper hT hτ hC
  length := h.X.norm_le_exp_iff.mp ((norm_mono (zero_le_one.trans S.length.1) S.length.2).trans
    (norm_cpowN _).le)
  U := h.U.norm_le_exp_iff.mp S.norm_U
  W := h.near_W
  q := h.near_q
  Y t a ht ha := by
    obtain ⟨s, hs, rt⟩ := wider.capture hT ht
    obtain ⟨z, hz, rz⟩ := h.label ha
    have ho := (open_sheet (τ := τ) S.X).isOpen
    have hp : (s, z) ∈ sheet τ S.X := ⟨hs, hz⟩
    exact (SMRepOn.cjet_iff_growth h.Y ho hp (rt.prod rz)).mp
      ⟨⟨_, ho, hp, h.Y.regOn⟩, (S.particles.jet (s, z.toVc) ⟨hs, hz⟩).bound⟩
  path t a ht ha := by
    obtain ⟨s, hs, rt⟩ := narrower.capture hT ht
    obtain ⟨z, hz, rz⟩ := h.label ha
    have hp : (s, z) ∈ sheet τ S.X := ⟨wider.sub _ hs, hz⟩
    have hm : (s, vec S.Y s z) ∈ dom τ R := by
      have hy := (S.particles.jet (s, z.toVc) ⟨hp.1, hz⟩).bound [] (by simp)
      exact ⟨hs, hy.trans_lt (Real.exp_lt_exp.mpr hR)⟩
    exact (((h.Y.deriv_fst (open_sheet _).isOpen).repOn hp (rt.prod rz)).eq_iff
      (h.w.repOn hm (rt.prod (h.Y.repOn hp (rt.prod rz))))).mp (S.path _ hp.1 _ hz)

variable {ι : Type} {index : ι → Fin 3} {word : ι → List (Fin 3)} {p : ι → 𝓡 → 𝓡}

private theorem Lifted.reads (h : Lifted T S d) (hr : Reads τ S.u index word p)
    {s : 𝓡} {t : RepresentativeSequence ℝ} (hs : s ∈ Icc 0 τ) (ht : Represents t s) (j : ι) :
    Represents (fun i => iteratedPartialDeriv (word j) ((d i).w (t i)) 0 (index j)) (p j s) := by
  rw [← hr s hs j]
  exact represents_readout open_dom.isOpen h.w ⟨narrower.sub _ (slab_contains _ hs), by
    simpa using Real.exp_pos R⟩ ht _ _

/-- Whole-space data and preservation of the readings at the origin. -/
theorem diagonal [Countable ι] (hT : Represents T τ) (hτ : 0 < τ) (hC : 0 < C)
    (freq : ∃ᶠ R in atTop, ∃ S : Stage τ C R, Reads τ S.u index word p) :
    ∃ d, Global T τ C d ∧ ∀ u : 𝓡 → E → E, Lift (fun i => (d i).w) u (slab τ ×ˢ univ) →
      Reads τ (fun s z => (u s (CEu.ofVc z)).toVc) index word p := by
  -- Establish the target for the prescribed readings from any one stage.
  obtain ⟨_, S₀, hr₀⟩ := freq.exists
  obtain ⟨d₀, h₀⟩ := lift_stage S₀ hT
  let target j i t := iteratedPartialDeriv (word j) ((d₀ i).w t) 0 (index j)
  have build (D : ℝ) : ∃ d, Fixed T C d ∧ Observed T index word target d ∧ Local T C D d := by
    obtain ⟨R, ⟨S, hr⟩, hC', hD⟩ := (freq.and_eventually
      ((eventually_gt_atTop C).and (eventually_gt_atTop D))).exists
    obtain ⟨d, h⟩ := lift_stage S hT
    refine ⟨d, h.fixed hT hτ hC hC', ?_, h.localLaw hT D hD⟩
    intro j t ht
    obtain ⟨s, hs, rt⟩ := Represents.zero.capture_Icc hT ht
    exact (h.reads hr hs rt j).rapid_sub (h₀.reads hr₀ hs rt j)
  obtain ⟨d, h, ho⟩ := saturate hT hτ hC build
  refine ⟨d, h, ?_⟩
  intro u hu s hs j
  -- Need an interval-valued representative (the test only applied to these).
  obtain ⟨t, ht, rt⟩ := Represents.zero.hit_Icc hT
    ((Represents.zero.lt hT hτ).mono fun _ hi => hi.le) hs
  have hread := represents_readout (isOpen_Ioo.prod isOpen_univ) hu
    ⟨slab_contains _ hs, trivial⟩ rt (index j) (word j)
  exact (hread.eq_iff (h₀.reads hr₀ hs rt j)).mpr (ho j t ht)

end Diagonal

end

end HarmonicTransfer.Endpoint

end

end OAI.MathematicalPhysics.NavierStokes
