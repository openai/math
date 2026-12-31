module

public import OAI.MathematicalPhysics.NavierStokes.StableCascade.ChronologicalExpansion.Mild
import OAI.MathematicalPhysics.NavierStokes.StableCascade.ParabolicEvolution.Decay
import OAI.MathematicalPhysics.NavierStokes.StableCascade.ChronologicalExpansion.Stove.Visits
import OAI.MathematicalPhysics.NavierStokes.StableCascade.ChronologicalExpansion.Baffle

/-!
# Adapter to raw shooting

Proof of adapter to raw shooting: for Mild drift the sharp-field
flue admits trajectories from all Wick inputs, and indeed on
trimmed shots it is the through-trim evolution.

0. MVT witness inequality for raw reports.
1. Through trim: Wick at the observation time implies negligible
   cost on the annulus by tight support there.
2. Choose nice-priced representatives of weather and launch
   packet; interpolation beats the drift threshold for every
   fixed derivative count, giving nice prices through each
   intermediate shot.
3. Existence and identification (`obtain_path`) via
   `visits_raw`, then use Wick issuance for general inputs;
   use flue uniqueness for the stamped output.
-/

open OAI.Analysis.AsymptoticField.Hyperfinite OAI.Analysis.AsymptoticField.SeparatedParameters
open OAI.Analysis.AsymptoticField.SmoothRepresentative
open OAI.Analysis.AsymptoticField.ValuationHistory OAI.Analysis.Calculus.RightDerivative
open OAI.Analysis.HeatKernel OAI.Analysis.VectorCalculus
open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

noncomputable section

namespace StableCascade.ChronologicalExpansion.Stove
open Analysis.AsymptoticField Set Function CascadeTransport CapsuleExposure RegularStages
open ParabolicEvolution Galley
open scoped FastVector ContDiff
open scoped FastCol Matrix Matrix.Norms.Elementwise

variable [Scale]

/-!
## MVT witness inequality

Given actual reports whose right derivatives read as the instantaneous rate,
we can test increments against frozen rates by integrating a frozen history.
Needs no choice of raw time primitive of the weather lane as a smooth vector field.
-/

section

section
omit [Scale]
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {s t : ℝ} {f g : ℝ → E}

lemma thermometer (h : s < t) (hc : HasDerivR f g (Icc s t)) :
    ∃ r ∈ Ico s t, ‖f t - f s‖ ≤ ‖(2 * (t - s)) • g r‖ := by
  have hd : 0 < 2 * (t - s) := mul_pos (by norm_num) (sub_pos.mpr h)
  by_cases hz : ‖f t - f s‖ ≤ 0
  · exact ⟨s, left_mem_Ico.mpr h, hz.trans (norm_nonneg _)⟩
  by_contra! hn
  have hb := hc.norm_sub_left
    (C := ‖f t - f s‖ / (2 * (t - s))) (fun r hr => by
      specialize hn r hr
      rw [norm_smul, Real.norm_of_nonneg hd.le] at hn
      exact (le_div_iff₀' hd).mpr hn.le) (right_mem_Icc.mpr h.le)
  rw [← div_div, div_mul_cancel₀ _ (sub_pos.mpr h).ne'] at hb
  exact (half_lt_self (not_le.mp hz)).not_ge hb

lemma against [CompleteSpace E] (h : s < t) (hc : HasDerivR f g (Icc s t)) (X : Cad E) :
    ∃ r ∈ Ico s t,
      ‖f t - f s - ∫ v in s..t, X v‖ ≤ ‖(2 * (t - s)) • (g r - X r)‖ := by
  obtain ⟨r, hr, he⟩ := thermometer h
    (hc.sub (X.continuousOnR.hasDerivR_integral (X.intervalIntegrable ..)))
  refine ⟨r, hr, ?_⟩
  rw [sub_right_comm]
  simpa using he

end

abbrev Coord := Fin 3 → ℝ

/-- Underlying right derivative witness throughout a band. -/
def Current (a b : Time) (y g : Time → AsymptoticVector3) : Prop :=
  ∃ Y G : RepresentativeSequence (ℝ → Coord), RepOn Y y univ ∧ RepOn G g univ ∧
    (Ev i, HasDerivR (Y i) (G i) (Icc (a.seq i) (b.seq i)))

variable {a b s t : Time} {y g : Time → AsymptoticVector3}

/-- MVT for discrepancy, against integral of an MCad history.
Obtain one intermediate time raw (losing harmless factor two). -/
lemma Current.compare (h : Current a b y g)
    (hs : s.Moderate) (ht : t.Moderate) (ha : a ≤ s) (hb : t ≤ b) (he : s ≤ t)
    {f z} (hz : HasBill s.col t.col f z)
    {δ} (hd : ∀ r ∈ Ico s t, ‖g r - f r‖ ≤ δ) :
    ‖y t - y s - z‖ ≤ δ * ‖t.col - s.col‖ := by
  obtain ⟨x, hx, rfl⟩ := hz
  rcases he.eq_or_lt with rfl | hlt
  · simp
  obtain ⟨Y, G, hy, hg, hc⟩ := h
  obtain ⟨X, hX⟩ := exists_represents x
  have hw : Ev i, ∃ r ∈ Ico (s.seq i) (t.seq i),
      ‖Y i (t.seq i) - Y i (s.seq i) - ∫ v in s.seq i..t.seq i, X i v‖ ≤
      ‖(2 * (t.seq i - s.seq i)) • (G i r - X i r)‖ := by
    transfer i [ha, hb, hlt, hc]
    exact against hlt (hc.mono (Icc_subset_Icc ha hb)) _
  obtain ⟨R, hR⟩ := holds_exists.mp hw
  have hr : Represents R (Hyper.mk R) := rfl
  have hr' : Hyper.mk R ∈ Ico s t := by
    transfer i [hR]
    exact hR.1
  have hr2 : Represents (fun _ => (2 : ℝ)) (2 : 𝓡) := Represents.natCast 2
  have e := (((hy trivial t.mk_seq).sub (hy trivial s.mk_seq)).sub
    (MCad.represents_ii hs.rep ht.rep hX)).norm_le_norm_of_ev
      ((hr2.mul (ht.rep.sub hs.rep)).smul
        ((hg trivial hr).sub (Rep.atCad hX hr)))
      (hR.mono fun _ h => h.2)
  rw [norm_smul, norm_mul, hx] at e
  refine e.trans ?_
  rw [mul_comm δ]
  simpa using mul_le_mul_of_nonneg_left (hd _ hr') (norm_nonneg (t.col - s.col))

section
variable [Params]

lemma rateTest {l w d e} (hm : Mild l w d e) (hs : Span l a b)
    {Y : Time → Flame}
    (h : ∀ u, Current a b (fun t => (Y t u).1) (fun t => (rate w t (Y t) u).1) ∧
      Current a b (fun t => (Y t u).2) (fun t => (rate w t (Y t) u).2)) :
    RateTest a b w d Y := by
  intro s t Z δ h1 h2 hst hz u hd
  simp only [dm_le_iff hm.weight, Prod.fst_sub, Prod.snd_sub, mul_div_right_comm δ] at hd ⊢
  obtain ⟨hf, hg⟩ := bills hm hz s.col t.col u
  exact ⟨(h u).1.compare (hs.mod h1) (hs.mod h2) h1.1 h2.2 hst hf
      (fun _ hr => (hd _ hr).1),
    (h u).2.compare (hs.mod h1) (hs.mod h2) h1.1 h2.2 hst hg
      (fun _ hr => (hd _ hr).2)⟩

end

/-! ## Reading the generator -/

lemma vrep_sum {x : Fin 3 → AsymptoticVector3} {X : RepresentativeSequence (Fin 3 → R3)}
    (h : ∀ j, VRep (fun i => X i j) (x j)) :
    VRep (fun i => ∑ j, X i j) (∑ j, x j) :=
  Represents.sum (x := fun j i => X i j) (a := fun j => CEu.ofVc (x j)) h Finset.univ

section
variable {v z : Plume} {V Z : RepresentativeSequence VF}
  {u : AsymptoticVector3} {U : RepresentativeSequence R3}

lemma diffuse_rep (hz : Paper Z z) {A : RepresentativeSequence Mat3} {m}
    (hm : MRep A m) (hu : VRep U u) :
    VRep (fun i => matrixLap (A i) (Z i) (U i)) (diffuse m z u) := by
  simp only [matrixLap, diffuse, Finset.sum_apply, Pi.smul_apply]
  refine vrep_sum fun j => vrep_sum fun k =>
    VRep.smul (((hz.partialDeriv isOpen_univ k).partialDeriv isOpen_univ j).repOn
      (mem_univ (CEu.ofVc u)) hu) ?_
  simpa only [matEquiv_symm_apply] using hm j k

lemma lie_rep (hv : Paper V v) (hz : Paper Z z) (hu : VRep U u) :
    VRep (fun i => curl (fun x => cross (V i x) (Z i x)) (U i)) (-lie v z u) := by
  rw [lie, ← neg_one_smul 𝓡, ← ccurl_smul_post,
      show (fun x => (-1 : 𝓡) • (z x ⨯₃ v x)) = (fun x => v x ⨯₃ z x) from funext fun x => by
        rw [neg_one_smul, cross_anticomm]]
  exact ((hv.cross hz).curl isOpen_univ).repOn (mem_univ (CEu.ofVc u)) hu

end

/-! ## Actual reports -/

structure HoldsWire (W : RepresentativeSequence Wire) (w : Motor) : Prop where
  rep : Represents W w
  lane : HoldsLane (fun i => (W i).1) w.1

def single (w : Motor) (t : Time) (x : Rail) : Plume :=
  diffuse (CascadeTransport.matrix w t) (gustAt x t) - lie (gustAt w.1 t) (gustAt x t)

section
variable {w : Motor} {W : RepresentativeSequence Wire} {x : Rail}
  {X : RepresentativeSequence Lane} {u : AsymptoticVector3} {U : RepresentativeSequence R3}

/-- Generator on each slice. Exact descent by jet correspondence. -/
lemma gen_represents (hw : HoldsWire W w) (hx : HoldsLane X x) {T}
    (ht : Represents T t) (hu : VRep U u) :
    VRep (fun i => gen (T i) (W i) (X i (T i)) (U i)) (single w t x u) := by
  rw [single, Pi.sub_apply, sub_eq_add_neg]
  have hz := (hx.slice ht).1
  exact (diffuse_rep hz (matrix_represents hw.rep ht) hu).add
    (lie_rep (hw.lane.slice ht).1 hz hu)

variable {D : RepresentativeSequence (ℝ → Sheet)} {Z : RepresentativeSequence Sheet}

lemma current_report (hx : HoldsLane X x)
    (hr : Ev i, Report (a.seq i) (b.seq i) (Z i) (X i) (D i))
    (hu : VRep U u)
    (hd : ∀ ⦃T⦄ {t : Time}, Represents T t → VRep (fun i => D i (T i) (U i)) (g t)) :
    Current a b (fun t => gustAt x t u) g :=
  ⟨(fun i r => (X i r (U i)).ofLp), (fun i r => (D i r (U i)).ofLp),
   (fun _ _ _ ht => gust_represents hx.1 hu ht),
   (fun _ _ _ ht => hd ht), hr.mono fun _ hi => (hi.motion.eval _).map
      (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 3 => ℝ)).toContinuousLinearMap⟩

lemma closed_report (hx : HoldsLane X x)
    (hr : Ev i, Report (a.seq i) (b.seq i) (Z i) (X i) (D i)) (t u) :
    cdiv univ (gustAt x t) u = 0 :=
  (hx.slice t.mk_seq).1.closed (hr.mono fun _ hi => hi.closed _) u

lemma start_report (hx : HoldsLane X x)
    (hr : Ev i, Report (a.seq i) (b.seq i) (Z i) (X i) (D i))
    {f} (hz : Reads (fun i => Z i) f) :
    gustAt x a = f := by
  funext u
  obtain ⟨_, hu⟩ := VRep.exists_rep u
  exact (gust_represents hx.1 hu a.mk_seq).eq ((hz hu).congr
    (hr.mono fun _ hi => by rw [hi.start]))

end

def showPath (x y : Rail) (t : Time) : Flame :=
  light (gustAt x t) (gustAt y t)

lemma showPath_ni (x y) : NearlyInternal (uncurry (showPath x y)) :=
  (NearlyInternalOn.atCad (gust_ni.comp ((NearlyInternalOn.const x).prod NearlyInternalOn.id.snd)
    (mapsTo_univ ..)) NearlyInternalOn.id.fst).prod
    (NearlyInternalOn.atCad (gust_ni.comp ((NearlyInternalOn.const y).prod NearlyInternalOn.id.snd)
      (mapsTo_univ ..)) NearlyInternalOn.id.fst)

lemma rate_tip (w : Dot Motor) (x y t u) :
    (rate w t (showPath x y t) u).2 = single w.1 t y u + single w.2 t x u :=
  add_sub_add_comm ..

variable [Params]

/-- Given reports with through-all-orders price, the Hyper-time argument applies. -/
lemma visits_raw {l w d e} (hm : Mild l w d e) (hs : Span l a b)
    {W V} (hw : HoldsWire W w.1) (hv : HoldsWire V w.2)
    {Z A : RepresentativeSequence Sheet} {f} (hf : Lit f)
    (hz : Reads (fun i => Z i) (stem f)) (ha : Reads (fun i => A i) (tip f))
    {X Y x y} (hx : HoldsLane X x) (hy : HoldsLane Y y)
    (hr : Ev i, Solves (a.seq i) (b.seq i) (W i) (Z i) (X i))
    (ht : Ev i, Report (a.seq i) (b.seq i) (A i) (Y i)
      (fun r => gen r (W i) (Y i r) + gen r (V i) (X i r))) :
    Visits l a b w d e (dm d (x, y)) (showPath x y) ∧ showPath x y a = f := by
  have hstart : showPath x y a = f := by
    rw [showPath, start_report hx hr hz, start_report hy ht ha]
  refine ⟨{
    span := hs
    mild := hm
    ni := showPath_ni ..
    stem := soft_gustAt hx.fine
    tip := soft_gustAt hy.fine
    closed t u := ⟨closed_report hx hr t u, closed_report hy ht t u⟩
    bound _ _ := max_le_max (gustAt_le ..)
      (mul_le_mul_of_nonneg_left (gustAt_le ..) hm.weight.le)
    start := hstart.symm ▸ hf
    test := rateTest hm hs ?_
  }, hstart⟩
  intro u
  obtain ⟨_, hu⟩ := VRep.exists_rep u
  refine ⟨current_report hx hr hu fun _ _ hT => gen_represents hw hx hT hu,
    current_report hy ht hu fun _ _ hT => ?_⟩
  rw [rate_tip]
  exact (gen_represents hw hy hT hu).add (gen_represents hv hx hT hu)

end

variable [Params]

/-! ## Reading through trim -/

section
open Metric

-- Negligible on trim annulus
lemma tail {x : Rail} {X} (hx : Represents X x)
    {t : Time} {T} (ht : Represents T t) (h : Wick (gustAt x t))
    (d : Dock) (a : ℝ) :
    Ev i, ∀ u, radius d i / 2 ≤ ‖u‖ → ‖u‖ ≤ radius d i →
      ‖X i (T i) u‖ ≤ scalePower a i := by
  refine holds_all.mpr fun U => holds_imp.mpr fun hU => holds_imp.mpr fun hU' => ?_
  obtain ⟨u, hu⟩ := VRep.of_poly ((dock_radius_poly d).mono
    (hU'.mono fun _ hi => hi.trans (le_abs_self _)))
  have ho : u ∉ tight := fun he => holds_not.mp (hU.mono fun _ hi => hi.not_gt)
    (inner_half d hu he)
  exact rapid_iff_le_scalePower.mp ((gust_represents hx hu ht).rep.zero_iff.mp
    (by rw [show gust x u t = 0 from h.out ho, map_zero])) a

variable {x : Rail} {X : RepresentativeSequence Lane} {d : Dock} {T : RepresentativeSequence ℝ}

lemma cut_paid (hx : HoldsLane X x) (hs : Ev i, ∀ r, ParabolicEvolution.Sol (X i r)) :
    ∃ a, Paid (d := d) a (fun i => (ParabolicEvolution.cut (radius d i) (X i)).pkt (T i)) := by
  obtain ⟨-, a, ha⟩ := hx
  refine ⟨a, fun k => ?_⟩
  have hw := radius_high d 2
  refine (scaled (ha k).mag (Trim.factor k)).mono ?_
  internal i
  exact (((ParabolicEvolution.cut _ _).atOrder k).norm_apply_le (T i)).trans
    ((Trim.cut_bound hw k hs).trans (le_abs_self _))

/-- Trimming is transparent at the observation time when the sharp field is a Wick then. -/
lemma cut_payload (hx : HoldsLane X x) (hs : Ev i, ∀ r, ParabolicEvolution.Sol (X i r))
    {t : Time} (hwk : Wick (gustAt x t)) {p : CStream grade (radius d)}
    (hp : Represents (fun i => ParabolicEvolution.cut (radius d i) (X i)) p) :
    Gazette (PktStream.trace t p) ∧ printField (PktStream.trace t p) = gustAt x t := by
  obtain ⟨_, hpay⟩ := cut_paid (d := d) (T := t.seq) hx hs
  have hw := radius_high d 2
  refine hpay.payload (PktStream.trace_represents hp t.mk_seq) hwk.out fun u U hu => ?_
  by_cases hin : Ev i, ‖U i‖ < radius d i / 2
  · refine (gust_represents hx.1 hu t.mk_seq).congr ?_
    internal i
    dsimp only
    rw [PktStream.coe_pkt, Trim.cut_at hw hs, Trim.core hw _ (mem_closedBall_zero_iff.mpr hin.le)]
  rw [hwk.out (fun ht => hin (inner_half d hu ht)), VRep.iff_represents, map_zero]
  refine Represents.zero.congr_rapid ?_
  intro a
  have hout := holds_not.mpr hin
  have ht := tail hx.1 t.mk_seq hwk d a
  refine (scaled (Growth.refl _) (Trim.factor 0)).mono ?_
  internal i
  dsimp only [Pi.sub_apply]
  rw [sub_zero, PktStream.coe_pkt, Trim.cut_at hw hs]
  exact (Trim.exterior_norm hw ht (not_lt.mp hout)).trans (le_abs_self _)

end

/-! ## Prices of actual raw solutions -/

omit [Params] in
lemma holds_wire {m : Motor} (h : Fine m.1) : ∃ W, HoldsWire W m := by
  obtain ⟨X, hx, ha⟩ := h
  obtain ⟨A, hA⟩ := exists_represents m.2
  exact ⟨_, hx.prod hA, hx, ha⟩

variable {l : Leg} {a b : Time} {W V : RepresentativeSequence Wire} {m m' : Motor}

abbrev discount := -0.35 * Expo.visc

lemma elliptic (h : Span l a b) (hr : Roomy l m) (hw : HoldsWire W m) :
    Ev i, Elliptic (a.seq i) (b.seq i) (W i) (scalePower discount i) := by
  have hl := h.left.1
  have hs := h.order
  have ht := h.right.2
  have he := hr W hw.rep
  transfer i [hl, hs, ht, he]
  exact he.1.shorter hl hs ht

/-- Promote drift-oscillation room through any fixed grade,
thus enabling Sm's good price estimates. -/
lemma ready (hs : Span l a b) (hr : Roomy l m) (hw : HoldsWire W m) (k : ℕ) :
    Ev i, Ready k (a.seq i) (b.seq i) (scalePower discount i) (W i) := by
  have he := elliptic hs hr hw
  have h : (fun i => (W i).1.gusts) ≼ scalePower (-0.5 * Expo.visc) :=
    Growth.of_le_scalePower ((hr W hw.rep).mono fun _ hi => (Breeze.norm_le_iff _).mpr hi.2)
  have hd : -0.5 * Expo.visc < discount :=
    mul_lt_mul_of_pos_right (by norm_num) (Params.B_pos ..)
  obtain ⟨_, hg⟩ := hw.lane.2
  have hp := (scaled (Breeze.sharpen_osc h hg k).mag (4 * driftFactor k)).lt_scalePower hd
  internal i
  refine he.ready ((le_abs_self _).trans hp.le) ?_
  intro t _
  have := ((W i).1.gusts.atOrder k).norm_apply_le t
  rwa [Breeze.gusts_atOrder, Breeze.gusts_apply] at this

lemma fee_price (hw : HoldsWire W m) :
    ∃ c, ∀ k, (fun i => fee k (scalePower discount i) (W i)) ≼ scalePower c := by
  obtain ⟨g, hg⟩ := hw.lane.2
  obtain ⟨q, hq⟩ := hw.rep.snd.poly
  have hi : (fun i => (scalePower discount i)⁻¹) ≼ scalePower (-discount) := by
    rw [scalePower_neg]; exact Growth.refl _
  simp only [fee, div_eq_mul_inv, ← inv_pow]
  exact ⟨_, fun k => (((hg k).mag.mul_scalePower hi).mono_scalePower (le_max_left ..)).add
    ((hq.mag.mul_scalePower (hi.pow_scalePower 2)).mono_scalePower (le_max_right ..))⟩

omit [Params] in
lemma holds_lane {X : RepresentativeSequence Lane} {r : ℝ}
    (h : ∀ k, (fun i => (X i).atOrder k) ≼ scalePower r) :
    ∃ x, HoldsLane X x := by
  obtain ⟨x, hx⟩ : ∃ x : Rail, Represents X x := poly_iff_represents.mp (h grade).polyGrowth
  exact ⟨x, hx, r, h⟩

abbrev Letters (l : Leg) := ∀ i, Raw.Parcel (embarks l) i

def first (a b : Time) (W : RepresentativeSequence Wire)
    (Z : Letters l) : RepresentativeSequence Lane :=
  fun i => flow (a.seq i) (b.seq i) (W i) (Z i).toSm

def second (a b : Time) (W : RepresentativeSequence Wire)
    (Z : Letters l) (V : RepresentativeSequence Wire)
    (A : Letters l) : RepresentativeSequence Lane :=
  fun i => tangent (a.seq i) (b.seq i) (W i) (Z i).toSm (V i) (A i).toSm

variable {Z A : Letters l} {r s : ℝ}

/-- Thus solutions through first variation have flat prices too. -/
lemma holds_solution (h : Span l a b) (hr : Roomy l m)
    (hw : HoldsWire W m) (hv : HoldsWire V m')
    (hz : Paid r Z) (ha : Paid s A) :
    (∃ x, HoldsLane (first a b W Z) x) ∧
    (∃ y, HoldsLane (second a b W Z V A) y) := by
  obtain ⟨c, hf⟩ := fee_price hv
  constructor
  · refine holds_lane (r := r) (fun k => ?_)
    have hq := ready h hr hw k
    refine (scaled (hz k).mag 2).mono ?_
    internal i
    exact (hq.bound (Z i).divg_eq_zero).trans (le_abs_self _)
  · refine holds_lane (r := max s (c + r)) (fun k => ?_)
    have hq := ready h hr hw k
    have hp := scaled (scaled (hf k) (overhead k)) 12
    refine (((scaled (ha k).mag 2).mono_scalePower (le_max_left ..)).add
      ((hp.mul_scalePower (hz k).mag).mono_scalePower (le_max_right ..))).mono ?_
    internal i
    exact (hq.variation (Z i).divg_eq_zero (V i) (A i).divg_eq_zero).trans (le_abs_self _)

/-! ## Identification -/

variable {w : Dot Motor} {z : Dot (Parcel (embarks l))} {p : Dot (Stream l)}

def snip (l : Leg) (X : RepresentativeSequence Lane) (i) : Raw.Stream l i :=
  ParabolicEvolution.cut (radius (lands l) i) (X i)

-- Whole leg with stamp: no extra choice needed for trimmed identification,
-- since stamp works for *any* representatives.
lemma stamp_solution (hp : Stamp l w z p)
    (hl : a = Hyper.std l.start) (hr : b = Hyper.std l.stop)
    (hw : Represents W w.1) (hv : Represents V w.2) (hz : Represents Z z.1) (ha : Represents A z.2) :
    Represents (fun i => (snip l (first a b W Z) i, snip l (second a b W Z V A) i)) p := by
  refine (hp (hw.prod hv) (hz.prod ha)).congr ?_
  transfer i [hl, hr]
  unfold snip first second
  rw [hl, hr]
  rfl

-- thus on these good lifts we can read off even trimmed values
lemma payload_solution {X Y : RepresentativeSequence Lane} {x y}
    (hx : HoldsLane X x) (hy : HoldsLane Y y)
    (fx : Ev i, ∀ t, ParabolicEvolution.Sol (X i t)) (fy : Ev i, ∀ t, ParabolicEvolution.Sol (Y i t))
    (hp : Represents (fun i => (snip l X i, snip l Y i)) p)
    {t} (ht : Lit (showPath x y t)) :
    Journal (see t p) ∧ publish (see t p) = showPath x y t := by
  obtain ⟨ha, ea⟩ := cut_payload hx fx ht.stem hp.1
  obtain ⟨hb, eb⟩ := cut_payload hy fy ht.tip hp.2
  exact ⟨⟨ha, hb⟩, congrArg₂ light ea eb⟩

variable {d e : ℝ}

/-- Existence on any segment; agreement with stamp on the whole leg. -/
lemma obtain_path (hm : Mild l w d e) (hs : Span l a b) (hj : Journal z) :
    ∃ F, (flue w).Carries F (Icc a.col b.col) ∧ F a.col = publish z ∧
    (a = Hyper.std l.start → b = Hyper.std l.stop → ∀ p, Stamp l w z p →
      ∀ t ∈ Icc a b, Journal (see t p) ∧ publish (see t p) = F t.col) := by
  obtain ⟨W, hw⟩ := holds_wire hm.fine
  obtain ⟨V, hv⟩ := holds_wire hm.fine_vel
  obtain ⟨Z, hz, _, pz⟩ := hj.1.fine
  obtain ⟨A, ha, _, pa⟩ := hj.2.fine
  obtain ⟨⟨x, hx⟩, ⟨y, hy⟩⟩ := holds_solution hs hm.roomy hw hv pz pa
  have he := elliptic hs hm.roomy hw
  have hr : Ev i, Solves (a.seq i) (b.seq i) (W i) (Z i).toSm (first a b W Z i) :=
    he.mono fun i hi => hi.solve (Z i).divg_eq_zero
  have hs' : Ev i, Linearized (a.seq i) (b.seq i) (W i) (Z i).toSm
      (V i) (A i).toSm (second a b W Z V A i) :=
    he.mono fun i hi => hi.linearized (Z i).divg_eq_zero (V i) (A i).divg_eq_zero
  obtain ⟨hg, hstart⟩ := visits_raw hm hs hw hv hj.lit
    (Paid.paper pz hz).reads (Paid.paper pa ha).reads hx hy hr hs'
  obtain ⟨F, hf, eq⟩ := hg.descent
  refine ⟨F, hf, (eq a hs.lo).trans hstart, fun hl hu p hp t ht => ?_⟩
  rw [eq t ht]
  exact payload_solution hx hy (hr.mono fun _ h => h.closed) (hs'.mono fun _ h => h.closed)
    (stamp_solution hp hl hu hw.rep hv.rep hz ha) (hg.lit ht)

lemma steady (hm : Mild l w d e) :
    (flue w).Steady d e (leg l) where
  toSoftly := softly hm
  paths _ hs _ ht h _ hx := by
    obtain ⟨_, _, hspan, rfl, rfl⟩ := span_of_leg hs ht h
    obtain ⟨F, hf, ha, -⟩ := obtain_path hm hspan (hx.journal_issue _)
    exact ⟨F, hf, ha.trans (hx.publish_issue _)⟩

lemma delivery (hm : Mild l w d e)
    (hp : Stamp l w z p) (hj : Journal z) {t} (ht : t ∈ watch l) :
    Journal (see t p) ∧ publish (see t p) = (flue w).run (fixed l.start) t.col (publish z) := by
  obtain ⟨F, hf, ha, he⟩ := obtain_path hm (fullSpan l) hj
  rw [Hyper.col_std] at ha hf
  rw [Hyper.col_std] at hf
  have h := watch_leg ht
  rw [← ha, (steady hm).agree leg_start h h.1 (hf.mono (Icc_subset_Icc le_rfl h.2))]
  exact he rfl rfl p hp t ht

end StableCascade.ChronologicalExpansion.Stove

namespace StableCascade.ChronologicalExpansion

public theorem adapter : Adapter where
  steady := Stove.steady
  delivery := Stove.delivery

end StableCascade.ChronologicalExpansion

end

end OAI.MathematicalPhysics.NavierStokes
