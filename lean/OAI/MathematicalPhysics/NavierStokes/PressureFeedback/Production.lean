module

public import OAI.MathematicalPhysics.NavierStokes.Singularities.Assembly.Notation
public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.ChamberPackets.Oculus
import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.VR.Stock
import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.VR.RealVariableRealization
import Mathlib.Algebra.BigOperators.Group.Finset.Interval

/-!
# Production

Combines all the films *before* diagonalization. The pitch estimates
and thus the Print assertions hold eventually for each requested
standard probe cutoff; we pass to a common infinite cutoff.

## Projection to finitely many modes

Any infinite but polynomially growing probe cutoff gives another
smooth representative of the **same** Col field:

* at order zero, the real low pass descends to a symmetric Fourier
  sum in Col. Our fields only have standard probe frequencies, so
  this sum is exact;
* at the level of any fixed finite jet, taking the low pass costs
  at most the trivial linear-in-cutoff factor.

For cutoff zero we similarly represent the mean.
-/

open OAI.Analysis.AsymptoticField.SeparatedParameters
open OAI.Analysis.AsymptoticField.SmoothRepresentative OAI.Analysis.AsymptoticField.Tropical
open OAI.Analysis.Calculus.JetBounds OAI.Analysis.VectorCalculus
open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

noncomputable section

namespace PressureFeedback.VR

open Analysis.AsymptoticField Set Filter ChamberPackets Reel Stencil
open scoped FastVector FastPacket FastCol Cache Tariff ContDiff

section

def pass (n : ℕ) (u : Reel) : Reel := fun x => lowPass n (atTime u x.1) x.2

def rawCycle (s : ℝ) (x : Cellulose) : Cellulose :=
  (x.1, x.2.1, x.2.2 + Pi.single VR.probe s)

lemma smooth_cycle : ContDiff ℝ ∞ (Function.uncurry rawCycle) := by
  have h : ContDiff ℝ ∞ (fun s : ℝ => (Pi.single VR.probe s : ChamberPackets.Ang)) :=
    (ContinuousLinearMap.single ℝ (fun _ => ℝ) VR.probe).contDiff
  exact contDiff_snd.fst.prodMk
    (contDiff_snd.snd.fst.prodMk (contDiff_snd.snd.snd.add (h.comp contDiff_fst)))

/-- Tameness estimate: pay for the low pass using input jets
at a point along the probe orbit of the argument. -/
lemma pass_jet {u : Reel} (su : ContDiff ℝ ∞ u) (k x n) :
    ∃ s ∈ Icc (0 : ℝ) 1,
      JetBoundAt k 1 1 (pass n u).scan x
        ((n + 1 : ℝ) * (2 * jetNorm k 1 1 u.scan (rawCycle s x))) := by
  have sc : ContDiff ℝ ∞ u.scan := su.comp wheel.contDiff
  have ak y : ContDiffAt ℝ k u.scan y := (sc.of_le (nat_le_infty _)).contDiffAt
  have ca : Continuous (fun y => jetNorm k 1 1 u.scan y) :=
    continuous_iff_continuousAt.mpr fun y => continuousAt_jetNorm_of_contDiffAt (ak y)
  obtain ⟨s, hs, h⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr zero_le_one)
    ((ca.comp (smooth_cycle.continuous.comp
      (continuous_id.prodMk (continuous_const (y := x))))).continuousOn)
  have shift t y : rawCycle t y = (0, 0, Pi.single VR.probe t) + y := by
    rw [add_comm]
    rcases y with ⟨_, _, _⟩
    simp [rawCycle]
  refine ⟨s, hs, ?_⟩
  let A := jetNorm k 1 1 u.scan (rawCycle s x)
  have j (t) (ht : t ∈ Icc (0 : ℝ) 1) : JetBoundAt k 1 1 (fun y => u.scan (rawCycle t y)) x A := by
    have v : JetBoundAt k 1 1 u.scan (rawCycle t x) A := ⟨ak _, h ht⟩
    simp only [shift] at v ⊢
    exact v.shift
  refine (JetBoundAt.sum (s := Finset.range (n + 1)) (fun m _ =>
    kernel_jet (g := fun t y => u.scan (rawCycle t y)) m (sc.comp smooth_cycle) j)).weaken ?_
  simp [A]

def pitch (u : Reel) (x : Cellulose) (m : ℕ) := mode m (atTime u x.1) (wheel x).2

/-- Split the real mode at nonzero frequency into two
equal parts (real parts in the Fourier sum). -/
def half (F : ℕ → ℝ) (j : ℤ) := if j = 0 then F 0 else F j.natAbs / 2

variable [Scale]

lemma represents_cycle {x₀ x} (hx : Represents x₀ x) {s₀ s} (hs : Represents s₀ s) :
    Represents (fun i => rawCycle (s₀ i) (x₀ i)) (cycle x s) := by
  refine hx.1.prod (hx.2.1.prod (hx.2.2.add ?_))
  intro j
  simp only [Pi.single_apply]
  split
  · exact hs
  · exact Represents.zero

namespace Stock
variable [Params] {d : RepresentativeSequence Stencil} {f : Pt → 𝓡} {u : RepresentativeSequence Reel}
  (h : Stock d f u) {x₀} {x : Pt} (hx : Represents x₀ x)
include h hx

lemma pass_tame {n : RepresentativeSequence ℕ} (poly : PolyGrowth (fun i => (n i : ℝ))) :
    TameAt (fun i => (pass (n i) (u i)).scan) x₀ := by
  refine tameAt_iff_jetAt.mpr fun k => ?_
  obtain ⟨s, hs⟩ := holds_exists.mp (h.smooth.mono fun i sm => pass_jet sm k (x₀ i) (n i))
  obtain ⟨t, _, r⟩ := Represents.capture_Icc Represents.zero Represents.one (hs.mono fun _ e => e.1)
  have tame := (h.rep.tameOn trivial (represents_cycle hx r)).jetNorm k
  exact ⟨_, (poly.add (.const _)).mul ((PolyGrowth.const _).mul tame), hs.mono fun _ e => e.2⟩

lemma pass_plays :
    RepOn (fun i ξ => atTime (u i) (x₀ i).1 (probeShift ξ (wheel (x₀ i)).2))
      (fun ξ => f (cycle x ξ)) univ :=
  fun _ _ _ hz => h.rep.repOn trivial (represents_cycle hx hz)

omit hx in
lemma time_cont (t : RepresentativeSequence ℝ) : Ev i, Continuous (atTime (u i) (t i)) :=
  h.smooth.mono fun _ s => s.continuous.comp (continuous_const.prodMk continuous_id)

lemma pitch_zero : Represents (fun i => pitch (u i) (x₀ i) 0) (cre (song 0 f x)) :=
  represents_coeff_zero _ _ _ (h.pass_plays hx) (h.time_cont _)

lemma pitch_pos {n : RepresentativeSequence ℕ} {m : 𝓡} (hn : Ev i, 0 < n i)
    (r : Represents (fun i => (n i : ℝ)) |m|) :
    Represents (fun i => pitch (u i) (x₀ i) (n i)) (2 * cre (song m f x)) :=
  represents_coeff _ _ _ (h.pass_plays hx) (h.time_cont _) r hn

lemma pitch_half {J : RepresentativeSequence ℤ} {m} (r : RepInt J m) :
    Represents (fun i => half (pitch (u i) (x₀ i)) (J i)) (cre (song m f x)) := by
  by_cases e : m = 0
  · subst m
    exact (h.pitch_zero hx).congr (((r.eq_iff .zero).mp rfl).mono fun _ eq => (ite_eq_left eq).symm)
  have ne : Ev i, J i ≠ 0 := holds_not.mpr (mt (r.eq_iff .zero).mpr e)
  have b : Represents (fun i => ((J i).natAbs : ℝ)) |m| :=
    (show Represents (fun i => (J i : ℝ)) m from r).abs.congr (holds_of_all fun i => by simp)
  have pos : Ev i, 0 < (J i).natAbs := ne.mono fun _ q => Int.natAbs_pos.mpr q
  have r := (h.pitch_pos hx pos b).div
    (show Represents (fun _ => 2) (2 : 𝓡) from Represents.natCast 2) two_ne_zero
  rw [mul_div_cancel_left₀ _ two_ne_zero] at r
  exact r.congr (ne.mono fun _ q => (ite_eq_right q).symm)

end Stock

omit [Scale] in
lemma sum_half (F : ℕ → ℝ) (n : ℕ) :
    ∑ j ∈ Finset.Icc (-(n : ℤ)) n, half F j = ∑ m ∈ Finset.range (n + 1), F m := by
  have e : Function.Even (half F) := fun _ => by simp [half]
  have k (j : ℕ) : half F (↑(j + 1 : ℕ)) = F (j + 1) / 2 := ite_eq_right (by omega)
  rw [Finset.sum_Icc_of_even_eq_range e, Finset.sum_range_succ', Finset.sum_range_succ' F]
  simp_rw [k, ← Finset.sum_div]
  simp only [Nat.cast_zero, half, ite_true, nsmul_eq_mul, Nat.cast_ofNat]
  ring

/-- An admissible probe cutoff sequence. -/
structure ApertureNumber (n : RepresentativeSequence ℕ) : Prop where
  high (m : ℕ) : Ev i, m ≤ n i
  poly : PolyGrowth (fun i => (n i : ℝ))

lemma inversion_zero {w : 𝓡 → 𝓡} (hw : StdBandR w)
    {τ : 𝓡} (high : ∀ m : ℕ, (m : 𝓡) ≤ τ) :
    isum (-τ) τ (fun j => cre (pcf 1 (fun ξ => (w ξ : 𝓒)) j)) = w 0 := by
  have hv (k : 𝓡) (hk : k ∈ cInt) (out : k ∉ irange (-τ) τ) :
      pcf 1 (fun ξ => (w ξ : 𝓒)) k = 0 := by
    refine hw.tail hk ?_
    rintro ⟨m, rfl⟩
    have b : |(m : 𝓡)| ≤ τ := by simpa using high m.natAbs
    exact out ⟨hk, abs_le.mp b⟩
  have inv := pcf_inversion hw.ni hw.periodic zero_lt_one hv 0
  simp at inv
  exact (isum_linear ((ni_pcf (hw.ni.mono (subset_univ _))).mono
    (subset_univ _)) cre.toLinearMap).trans
    ((congrArg cre inv).trans (cre_ofReal _))

namespace Stock

variable [Params] {d : RepresentativeSequence Stencil} {f : Pt → 𝓡} {u : RepresentativeSequence Reel}
  (h : Stock d f u) (v : Voice univ univ f)
include h v

lemma pass {n} (hn : ApertureNumber n) :
    SMRep (fun i => (VR.pass (n i) (u i)).scan) f where
  tameOn _ _ _ hx := h.pass_tame hx hn.poly
  repOn x₀ x _ hx := by
    obtain ⟨τ, r⟩ := poly_iff_represents (X := 𝓡) |>.mp hn.poly
    have ri : RepInt (fun i => n i) τ :=
      r.congr (holds_of_all fun _ => (Int.cast_natCast _).symm)
    have high (m : ℕ) : (m : 𝓡) ≤ τ :=
      (Represents.natCast m).le r ((hn.high m).mono fun _ => Nat.cast_le.mpr)
    have inv := inversion_zero (v.band x (by simp)) high
    have q : RepOnInt (fun i => half (pitch (u i) (x₀ i)))
        (fun m => cre (song m f x)) (irange (-τ) τ) :=
      fun _ _ _ r => h.pitch_half hx r
    have rr := q.isum (by rw [cceil_eq_self ri.neg.mem]; exact ri.neg)
      (by rw [cfloor_eq_self ri.mem]; exact ri)
    unfold song at rr
    rw [inv, cycle_zero] at rr
    exact rr.congr (holds_of_all fun i => sum_half _ _)

lemma pass_zero : SMRep (fun i => (VR.pass 0 (u i)).scan) (mean f) where
  tameOn _ _ _ hx := h.pass_tame (n := fun _ => 0) hx (.const _)
  repOn _ x _ hx := by
    have a := h.pitch_zero hx
    rw [v.song_zero (by simp), cre_ofReal] at a
    exact a.congr (holds_of_all fun _ => (Finset.sum_range_one _).symm)

end Stock

end

/-!
## Transferring value receipts

The backend interpolation only needs sharp bounds on **values**.
These come through the Col estimate on each standard probe mode,
then diagonalization. Here we do the single-mode transfer, using
the qualitative border claims to absorb any raw point.
-/

section
open scoped Real

lemma time_tail (T t : ℝ) :
    ∃ r, |r| ≤ |T| + 1 ∧ (r = t ∨ Tail T r t) := by
  by_cases h : |t| ≤ |T| + 1
  · exact ⟨t, h, .inl rfl⟩
  rw [not_le, lt_abs] at h
  have pos : 0 < |T| + 1 := by positivity
  have p : T < |T| + 1 := (le_abs_self T).trans_lt (lt_add_one _)
  rcases h with ht|ht
  · exact ⟨_, (abs_of_pos pos).le, .inr (.inl ⟨p, p.trans ht⟩)⟩
  · refine ⟨-(|T| + 1), by rw [abs_neg, abs_of_pos pos], .inr (.inr ⟨neg_lt_neg p, ?_⟩)⟩
    simpa using neg_lt_neg (p.trans ht)

lemma pitch_eq (u x m) :
    pitch u x m = ∫ s in (0 : ℝ)..1, probeKernel m s • Reel.scan u (rawCycle s x) := rfl

lemma Border.replay {d : Stencil} {b T R} {u : Reel}
    (h : Border d b T R u.scan) {x m} (hx : pitch u x m ≠ 0) :
    ∃ r, |r| ≤ |T| + 1 ∧ ‖x.2.1‖ ≤ R ∧
      pitch u (r, x.2.1, residue x.2.2) m = pitch u x m := by
  obtain ⟨r, rr, t⟩ := time_tail T x.1
  refine ⟨r, rr, ?_, ?_⟩
  · by_contra n
    have z (s) : u.scan (rawCycle s x) = 0 :=
      of_not_not fun ne => n (h.cut ne : _)
    exact hx (by simp [pitch_eq, z])
  · have e p : u.scan (r, p) = u.scan (x.1, p) :=
      t.elim (fun eq => by rw [eq]) (fun ht => h.tail ht p)
    rw [pitch_eq, pitch_eq]
    refine intervalIntegral.integral_congr fun s _ => congrArg (probeKernel m s • ·) ?_
    exact (e _).trans (h.loop _ _ ((residue_mod x.2.2).add _)).symm

variable [Scale] [k : Params]

/-- Any nonzero mode value (at standard frequency) is usable
for pricing: it descends to Col and we can even keep track of
which zone the test was in. -/
lemma Stock.lift {d : RepresentativeSequence Stencil} {f : Pt → 𝓡}
    {u : RepresentativeSequence Reel} (h : Stock d f u)
    {x₀ : RepresentativeSequence Cellulose} {m} (nz : Ev i, pitch (u i) (x₀ i) m ≠ 0) :
    ∃ (x : Pt) (v : 𝓡), Represents (fun i => (x₀ i).2.1) x.2.1 ∧
      Represents (fun i => pitch (u i) (x₀ i) m) v ∧ ‖v‖ ≤ ‖song m f x‖ := by
  obtain ⟨T, poly, bd⟩ := h.border
  obtain ⟨r, e⟩ := holds_exists.mp ((bd.and nz).mono fun _ e => e.1.replay e.2)
  let y i := (r i, (x₀ i).2.1, residue (x₀ i).2.2)
  have pr : PolyGrowth r :=
    (poly.mag.add (.const _)).mono (e.mono fun _ a => a.1.trans (le_abs_self _))
  have pp : PolyGrowth (fun i => (x₀ i).2.1) :=
    polyGrowth_iff_le_scalePower.mpr ⟨_, e.mono fun _ a => a.2.1⟩
  obtain ⟨x, r⟩ : ∃ x : Pt, Represents y x := by
    obtain ⟨_, rt⟩ := poly_iff_represents (X := 𝓡) |>.mp pr
    obtain ⟨_, rp⟩ := poly_iff_represents (X := AsymptoticVector3) |>.mp pp
    obtain ⟨_, ra⟩ := poly_iff_represents (X := Ang) |>.mp (residue_poly fun i => (x₀ i).2.2)
    exact ⟨_, rt.prod (rp.prod ra)⟩
  have q : Ev i, pitch (u i) (y i) m = pitch (u i) (x₀ i) m := e.mono fun _ a => a.2.2
  -- Nonzero modes use twice the real part; the factor two is free in Col.
  by_cases z : m = 0
  · subst m
    exact ⟨x, _, r.2.1, (h.pitch_zero r).congr q, by rw [Nat.cast_zero]; exact norm_cre_le _⟩
  have p := h.pitch_pos r (holds_of_all fun _ => Nat.pos_of_ne_zero z) (m := m)
    (by rw [abs_of_nonneg (Nat.cast_nonneg _)]; exact Represents.natCast _)
  exact ⟨x, _, r.2.1, p.congr q, by simpa [norm_mul] using norm_cre_le (song m f x)⟩

/-- Adequate input tariff. The output will be bought at
[878] (and tol for frequency decay), leaving room. -/
def PriceTag (Ω : Set AsymptoticVector3) (f : Pt → 𝓡) := Paid univ Ω f (bill 877)

open Backstage (Quote)

lemma tariff (m : ℕ) : Quote
    (fun i => fee 878 i * (fee 878 i / √((bills i).G)) ^ m)
    (bill 878 * tol ^ m) := by
  have base : Quote (fun i => fee 878 i / √((bills i).G)) tol := by
    rw [tol, Real.exp_sub]
    refine (Quote.cost _).div ⟨_, ?_, rfl⟩
    funext i
    rw [Real.sqrt_eq_rpow, show k.B 900 / 2 = k.B 900 * (1/2) from div_eq_mul_one_div ..,
      scalePower, Real.rpow_mul (Scale.pos i).le]
    rfl
  induction m with
  | zero => simpa using Quote.cost 878
  | succ m ih =>
    simpa only [pow_succ, mul_assoc] using ih.mul base

variable [Separated k]

lemma PriceTag.fits {Ω} {f : Pt → 𝓡} (p : PriceTag Ω f) {x : Pt} (hx : x.2.1 ∈ Ω) (m : ℕ) :
    ‖song m f x‖ < bill 878 * tol ^ m := by
  have h := p x ⟨trivial, hx, trivial⟩ m
  rw [Int.cast_natCast, Int.natAbs_natCast] at h
  refine h.trans_lt ?_
  unfold tol
  exact mul_lt_mul_of_lt_of_le_of_nonneg_of_pos
    (by trop []) (pow_le_pow_left₀ (by trop []) (by trop []) _)
    (by trop []) (pow_pos (Real.exp_pos _) _)

namespace Stock

variable {d : RepresentativeSequence Stencil} {f : Pt → 𝓡} {u : RepresentativeSequence Reel}
  (h : Stock d f u)
include h

omit [Separated k] in
/-- Pass a strict mode price down to representatives. -/
lemma transfer (D : RepresentativeSequence (Set Grid)) (m : ℕ) {C a} (q : Quote C a)
    (pay : ∀ x : Pt, ∀ p₀, Represents p₀ x.2.1 → (Ev i, p₀ i ∈ D i) →
      ‖song m f x‖ < a) :
    Ev i, ∀ t x, x.1.ofLp ∈ D i →
      ‖mode m (atTime (u i) t) x‖ ≤ C i := by
  refine holds_all.mpr fun t => holds_all.mpr fun x => holds_imp.mpr fun hx => ?_
  let y i := wheel.symm (t i, x i)
  change Ev i, ‖pitch (u i) (y i) m‖ ≤ _
  by_cases z : Ev i, pitch (u i) (y i) m = 0
  · filter_upwards [z] with i e
    simpa [e] using (q.pos i).le
  obtain ⟨x, v, r, s, b⟩ := h.lift (holds_not.mpr z)
  exact q.scalar s (b.trans_lt (pay x _ r hx))

omit [Separated k] in
lemma global (m : ℕ) {C a} (q : Quote C a)
    (pay : ∀ x, ‖song m f x‖ < a) :
    Ev i, ∀ t x, ‖mode m (atTime (u i) t) x‖ ≤ C i :=
  (h.transfer (fun _ => univ) m q (fun _ _ _ _ => pay _)).mono fun _ b t x => b t x trivial

lemma light (p : PriceTag univ f) (n) : Ev i, Light (bills i) n (u i) := by
  refine (eventually_all_finite (finite_Iic n)).mpr fun m _ => ?_
  exact h.global m (tariff m) (fun _ => p.fits trivial m)

/-- Same transfer with a gate: only pay if the camera
cabin is active, which implies we're in the center zone
when we lift to Col. -/
lemma gated {s : Screen} (cal : Calibration s d)
    (p : PriceTag (center s) f) (n) :
    -- Gate is independent of camera extension data.
    Ev i, Light (bills i) n
      (fun x => ((d i).viewer i).cabinCut 900 x.2.1 * u i x) := by
  refine (eventually_all_finite (finite_Iic n)).mpr fun m _ => ?_
  let D i := {x | (d i).A x ≤ 0.3 ∨ (d i).B x ≤ 0.3}
  have pay (x : Pt) (p₀) (r : Represents p₀ x.2.1) (hd : Ev i, p₀ i ∈ D i) :
      ‖song m f x‖ < bill 878 * tol ^ m := by
    apply p.fits
    rcases holds_or.mp hd with a | b
    · exact .inl (((cal.A.repOn trivial r).le (Represents.ofScientific ..) a).trans (by norm_num))
    · exact .inr (((cal.B.repOn trivial r).le (Represents.ofScientific ..) b).trans (by norm_num))
  filter_upwards [h.transfer D m (tariff m) pay, cal.crisp, eventually_funded, cal.ready]
    with i b cr hi ready
  intro t x
  let g := ((d i).viewer i).cabinCut 900
  have e : mode m (atTime (fun y => g y.2.1 * u i y) t) x =
      g x.1 * mode m (atTime (u i) t) x := by
    rw [mode, mode, ← intervalIntegral.integral_const_mul]
    exact intervalIntegral.integral_congr fun _ _ => mul_left_comm ..
  rw [e, norm_mul]
  by_cases z : g x.1 = 0
  · simpa [z] using ((tariff m).pos i).le
  exact (mul_le_of_le_one_left (norm_nonneg _)
    ((cr.window_ok.flat ..).cabinCut_norm Crisp.cabin_level _)).trans
    (b t x (cr.gate_active z))

lemma small_mode (v : Voice univ univ f) (small : ∀ x, ‖f x‖ ≤ (bill 865)⁻¹) :
    Ev i, ∀ x : Scene, ‖mode 0 (atTime (u i) x.1) x.2‖ ≤ (fee 864 i)⁻¹ := by
  refine (h.global 0 (Quote.cost 864).inv ?_).mono fun _ hi _ => hi _ _
  intro x
  refine (norm_pcf_le one_ne_zero ((v.band x (by simp)).ni.mono (subset_univ _))
    (A := (bill 865)⁻¹) ?_ _).trans_lt (by trop [])
  exact fun _ _ => by rw [norm_algebraMap']; exact small _

end Stock

lemma Film.expose {d : RepresentativeSequence Stencil} {f} {u : RepresentativeSequence Reel}
    (h : Film d f u) (p : PriceTag univ f) (n) :
    Ev i, ∀ e j b r w, Exposed ((d i).cam i e j b r w) n (u i) :=
  h.exposed n (h.light p n)

lemma Film.coarse {d : RepresentativeSequence Stencil} {f} {u : RepresentativeSequence Reel}
    (h : Film d f u) (p : PriceTag univ f)
    (dx : ∀ j, PriceTag univ (side j f)) (n) :
    Ev i, ∀ e j b r w, Coarse ((d i).cam i e j b r w) n (u i) := by
  filter_upwards [h.expose p n, holds_all_fin.mpr (fun j => (h.dx j).light (dx j) n)]
    with i e slope
  exact fun _ _ _ _ _ => ⟨e .., slope⟩

end

/-! ## Combining and overspill -/

variable [Scale] [k : Params]

/-- A stencil, lens glass, and master reels for making negatives.
All before probe projection. -/
structure Lot where
  d : RepresentativeSequence Stencil
  glass : RepresentativeSequence Glass
  pos : Fin 3 → RepresentativeSequence Reel
  u : Fin 3 → RepresentativeSequence Reel
  stream : RepresentativeSequence Reel
  residual : Fin 2 → RepresentativeSequence Reel

def Lot.neg (b : Lot) (i : ℕ) : Negative where
  toWindow := (b.d i).window i
  pos j := b.pos j i
  u j := b.u j i
  eta := curlReel (b.stream i)
  residual j := b.residual j i
  offset := (b.glass i).off
  L := (b.glass i).L
  bias := (b.glass i).bias

variable {s : Screen} {I : Set 𝓡} {Ω : Set AsymptoticVector3} {R : 𝓡 → ℝ} {y : Footage} {l : Stage}

/-- A lot produced using ready geometry and a smooth time hold. -/
structure Production (g : Ready s I Ω R y l) (v : Hold I) (b : Lot) : Prop where
  cal : Calibration s b.d
  cut : Glass.Cut s l b.d b.glass
  pos (j) : Master s b.d (extend s v fun x => y.Y x j) (b.pos j)
  u (j) : Master s b.d (extend s v fun x => y.u x j) (b.u j)
  stream : Master s b.d (still l.stream) b.stream
  residual (j) : Master s b.d (extend s v fun x => still l.residual x j) (b.residual j)

variable [Separated k]

lemma Ready.produce (g : Ready s I Ω R y l) (v : Hold I)
    (hr : Ev i, (bills i).Ready) :
    ∃ b, Production g v b := by
  have s := g.patch.screen
  obtain ⟨d, cal⟩ := calibrate s hr
  obtain ⟨glass, cut⟩ := Glass.cut cal g.patch g.focus
  choose pos yp using fun j => (g.global_pose v j).master cal (extend_boxed s v _) (by trop [])
  choose u up using fun j => (g.u_track v j).master cal (extend_boxed s v _) (by trop [])
  obtain ⟨stream, sp⟩ := g.launch.stream_track.master cal g.stream_boxed (by trop [])
  choose residual rp using fun j =>
    (g.residual_track v j).master cal (extend_boxed s v _) (by trop [])
  exact ⟨⟨d, glass, pos, u, stream, residual⟩, cal, cut, yp, up, sp, rp⟩

omit [Separated k] in
lemma Track.tag {B f} (h : Track s univ univ f B) (c : B ≤ bill 877) :
    PriceTag univ f :=
  (h.mono c).paid

lemma Pose.tag₂ {f B} (hs : s.Ok) (h : Pose s univ univ f B)
    (c : B * bill 875 * bill 875 ≤ bill 877) (j n) :
    PriceTag (center s) (side j (side n f)) := by
  intro x hx m
  exact ((h.spatial hs.global_patch n).side_center hs.global_patch
    (h.bright.derive hs (Real.exp_pos _) _) (by simp) hx.2.1 _ _).trans
    (mul_le_mul_of_nonneg_right c (pow_nonneg (Real.exp_pos _).le _))

lemma minor_world (n : ℕ) : Ev i, n ≤ (bills i).minor := by
  filter_upwards [holds_le_scalePower (k.B_pos 600) (n : ℝ), eventually_funded] with i hn hi
  unfold CostBounds.minor
  exact Nat.cast_le (α := ℝ) |>.mp ((hn.trans (by bank [])).trans (Nat.le_ceil _))

namespace Production

variable {g : Ready s I Ω R y l} {v : Hold I} {b : Lot}
  (p : Production g v b)
include p

/-- Print credentials at every finite probe cutoff. The
track estimates pay for the modes of these fields; in
particular, for the second derivative, we use sharper
control in the bright zone. -/
lemma good (n : ℕ) : Ev i, (b.neg i).Good (bills i) n := by
  have hs := g.patch.screen
  have Y := g.global_pose v
  have V := g.global_vel v
  have pos j := (p.pos j).film.coarse ((Y j).tag (by trop []))
    (fun k => ((Y j).spatial hs.global_patch k).tag (by trop [])) n
  have vel j := (p.pos j).velocity.coarse ((V j).tag (by trop []))
    (fun k => ((V j).spatial hs.global_patch k).tag (by trop [])) n
  have gated j k s :=
    (((p.pos j).dx s).dx k).gated p.cal ((Y j).tag₂ hs (by trop []) k s) n
  have u j := g.u_track v j
  have shift j := (p.u j).film.coarse ((u j).tag (by trop []))
    (fun k => ((u j).side_all hs (g.u_sharp v j) k).tag (by trop [])) n
  have lives j := (p.u j).lives (fun _ b => g.u_out v j (.inr b.le))
  have horizontal := (p.u 2).blank (funext fun _ => g.u_out v 2 (.inl rfl))
  have eta j := (p.stream.curl g.launch j).coarse ((g.launch.η_track hs _).tag (by trop []))
    (fun k => (g.launch.η_side hs _ k).tag (by trop [])) n
  have elives := p.stream.curl_lives p.cal (g.launch.level hs)
  have res j := (p.residual j).film.expose ((g.residual_track v j).tag (by trop [])) n
  have small j := (p.residual j).small_mode (g.residual_track v j).toVoice (g.residual_size v j)
  filter_upwards [
    minor_world n, p.cal.crisp, p.cal.ready, eventually_funded, p.cut.frame,
    holds_all_fin.mpr pos, holds_all_fin.mpr vel,
    holds_all_fin.mpr (fun j => holds_all_fin.mpr (fun k => holds_all_fin.mpr (gated j k))),
    holds_all_fin.mpr shift, holds_all_fin.mpr lives, horizontal,
    holds_all_fin.mpr eta, elives, p.stream.smooth,
    holds_all_fin.mpr res, holds_all_fin.mpr small] with
    i minor cr ready hi frame pos vel gated shift lives hz eta elives sm res small
  refine ⟨cr.window_ok, minor, fun e j t r w => ?_⟩
  exact {
    mask := (cr.C.nest _).2 _
    gate := cr.gate ..
    pos := fun _ => pos ..
    vel := fun _ => vel ..
    pos_fine := gated
    eta := fun _ => eta ..
    eta_closed := curl_closed sm
    eta_lives := elives
    eta_horizontal := curl_horizontal _
    u := fun _ => shift ..
    u_lives := lives
    u_horizontal := hz
    residual := fun _ => res ..
    residual_small := small
    frame := fun _ => frame ..
  }

lemma diagonal :
    ∃ n, ApertureNumber n ∧ (Ev i, (b.neg i).Good (bills i) (n i)) := by
  obtain ⟨n, high, e⟩ := overspill (NClosed.ev (fun i n =>
    (b.neg i).Good (bills i) n ∧ ‖(n : ℝ)‖ ≤ scalePower (k.B 600) i))
    (fun n => (p.good n).and (holds_le_scalePower (k.B_pos 600) _))
  obtain ⟨good, bound⟩ := holds_and.mp e
  exact ⟨n, ⟨high, polyGrowth_iff_le_scalePower.mpr ⟨_, bound⟩⟩, good⟩

end Production

/-!
## Portrayal

At this point we can develop (project) via Lab for the
raw `Asset.Ok`. It remains to check that these fields are
representatives as intended. This is now an application
of the projection results (beginning of this file).

In particular:

* Check positions against their holds. For speeds use the
  roll/feed identity; for the mute also use commutation
  with averaging.
* For the vorticity we only need the slice at time zero.
* For the shift field we only need to check the mute.
* For the residual we only need values (lens fit).
-/

section
omit [Separated k]

/-- Collect projected representatives, through an identification
domain on which the global extension hasn't changed the field. -/
lemma projections {d : RepresentativeSequence Stencil}
    {u : Fin 3 → RepresentativeSequence Reel} {f : Fin 3 → Pt → 𝓡}
    (h : ∀ j, Stock d (f j) (u j)) (vf : ∀ j, Voice univ univ (f j))
    {n} (hn : ApertureNumber n)
    {F G : Pt → AsymptoticVector3} {I' Ω'}
    (on : ∀ j, EqOn (fun x => F x j) (f j) (scope I' Ω'))
    (mute : ∀ x ∈ scope I' Ω', ∀ j, G x j = mean (fun x => F x j) x) :
    SMRepOn (fun i => fromSpaceTime (showFrame (fun j => u j i) (n i))) F (scope I' Ω') ∧
    SMRepOn (fun i => fromSpaceTime (showFrame (fun j => u j i) 0)) G (scope I' Ω') := by
  constructor
  · exact (SMRepOn.pi (fun j =>
      (((h j).pass (vf j) hn).mono (subset_univ _)).congr (on j)) : _)
  · have eq (j) : EqOn (fun x => G x j) (mean (f j)) (scope I' Ω') := fun x hx =>
      (mute x hx j).trans (congrArg (Analysis.AsymptoticField.intervalIntegral 0 1)
        (funext fun z => on j (cycle_mem hx z)))
    exact (SMRepOn.pi (fun j =>
      (((h j).pass_zero (vf j)).mono (subset_univ _)).congr (eq j)) : _)

omit k in
/-- Extract the vorticity fields at time zero. -/
lemma still_projection {g : RepresentativeSequence (Scene → R3)}
    {η : AsymptoticVector3 × Ang → AsymptoticVector3}
    (h : SMRepOn (fun i => fromSpaceTime (g i)) (still η) (scope univ univ)) :
    SMRep (fun i => fromArray (fun x => g i (0, x))) η :=
  (h.comp ((SMRepOn.const Represents.zero).prodMk SMRepOn.id)
    (fun _ _ => ⟨trivial, trivial, trivial⟩) : _)

end

lemma Production.plays {g : Ready s I Ω R y l} {v : Hold I} {b : Lot}
    (p : Production g v b) :
    ∃ w, Plays s v.live y l w := by
  obtain ⟨n, hn, good⟩ := p.diagonal
  let D := scope v.live (lit s)
  have hs := g.patch.screen
  have goes : D ⊆ scope I Ω := fun _ hx =>
    ⟨v.live_sub hx.1, g.patch.on (le_trans hx.2.1 (by norm_num)), trivial⟩
  have images := projections (F := y.Y) (G := y.mute.Y)
    (fun j => (p.pos j).toStock) (fun j => (g.global_pose v j).toVoice) hn
    (fun _ _ hx => by symm; exact feed_on hx rfl)
    (fun _ hx => mean_apply g.look.Y.reg (goes hx))
  have motion := projections (F := y.dot) (G := y.mute.dot)
    (fun j => (p.pos j).velocity.toStock) (fun j => (g.global_vel v j).toVoice) hn
    (fun j _ hx => by rw [g.play, feed_on hx (v.speed_on hx.1)])
    (fun _ hx => by
      rw [dot_mute g.look.Y.reg g.op (goes hx)]
      exact mean_apply (g.look.pose_t hs g.op).resolve.reg (goes hx))
  have eta := projections (F := still l.η) (G := still l.muted)
    (fun j => (p.stream.curl g.launch j).toStock)
    (fun j => (g.launch.η_track hs j).toVoice) hn
    (fun _ _ _ => rfl) (fun x hx => mean_apply (x := x) (g.launch.band hs).resolve.reg hx)
  have move := projections (F := y.u) (G := y.u)
    (fun j => (p.u j).toStock) (fun j => (g.u_track v j).toVoice) hn
    (fun _ _ hx => by symm; exact feed_on hx rfl)
    (fun _ hx j => (g.u_mean j (goes hx)).symm)
  refine ⟨fun i => (b.neg i).develop (n i), {
    ok := by
      filter_upwards [p.cal.ready, good] with i ready good using Lab.develop _ _ good
    window := p.cal.shows
    full := ⟨images.1, motion.1, (still_projection eta.1 : _)⟩
    mute := ⟨images.2, motion.2, (still_projection eta.2 : _)⟩
    u := move.2
    lens := ?_
    }⟩
  refine p.cut.fit
    (δ := fun i x => showFrame (fun j => b.residual j i) (n i) (0, x)) ?_
  intro X x hx r j
  have rep := (p.residual j).pass (g.residual_track v j).toVoice hn
  have input : Represents (fun i => (0, (X i).ofLp, 0)) ((0, x, 0) : Pt) := ⟨.zero, r, .zero⟩
  have out := rep.repOn trivial input
  rw [extend, feed, Screen.glaze_one hx, one_mul, one_mul] at out
  exact out

end PressureFeedback.VR

namespace PressureFeedback.ChamberPackets

open Set Filter Analysis.AsymptoticField VR
open Inventory ReelClock

/-! ## Releasing nominal inventory through the usable time span -/

public theorem release :
    WStep (Inventory.OK ReelClock.OK) (RawSet : Inventory.Released) := by
  filter_upwards [eventually_isSeparated, provided_ready] with k hk ready
  intros
  have r := OK.ready
  obtain ⟨u, covers⟩ := Hold.get r.isOpen OK.lt OK.inside
  obtain ⟨_, p⟩ := r.produce u ready
  obtain ⟨data, law⟩ := p.plays
  let _ : RawSet := ⟨data⟩
  rw [covers] at law
  exact ⟨‹RawSet›, law, r.mute⟩

end PressureFeedback.ChamberPackets

end

end OAI.MathematicalPhysics.NavierStokes
