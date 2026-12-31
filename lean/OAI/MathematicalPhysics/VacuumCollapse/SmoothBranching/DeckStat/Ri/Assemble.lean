module

import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.StatCNice
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Micro.FourierOperator
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.MicroFourierUltra
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.DeckStat.Ri.Cut
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.DeckStat.Ri.Tilt.API
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stat.Rf.PairNoiseAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stat.WickMaskAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stat.WickWickAPI

/-!
# Program assembly

At one offset promising good traces of the remainders, fix the disk programs
on both sides. The tilted price estimates produce all the stored fields.
Here we verify the pairing and realization conditions for the successful members.

In particular, one needs a pairing from the *single-slot column of H*.
This is a first variation of A evaluated on a low quadratic field. We get
the estimate by differentiating the pairing condition itself. It suffices
to have estimates for A at ordinary insertion amounts, thanks to
polynomiality. Compare Ri4 and (PI) in Ri6.1.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.DeckStat.Ri

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

noncomputable section

section
open scoped VacuumCollapse.Extensions.Matrix Ultra.Grow

open Ultra Stat Stat.D Render Micro Stat.Rf
open scoped Matrix.Norms.Elementwise
open scoped FastInstances FastInstances.Elementwise Matrix
sb_fix_matrix

local notation "N" => Freq.N

namespace Assembly

/-! ## The price at the unperturbed wave

An operator estimate for the covariance gives an operator estimate
for synthesis. Note that Rf pairings use *unconjugated* Fourier coefficients,
so we have to use reality here.
-/

section
variable {I K : Type} [Fintype K]

theorem fin (x : Arr K) : FinSupp x := Set.toFinite _

theorem sqrt_bd {w : Wt I} {T : Op K I} {a b : ℝ} (ha : 0 < a)
    (h : TestBd w⁻¹ w ((a : ℂ) • (T ∘ₗ adj T)) b) :
    Bd 1 w T (Real.sqrt (b / a)) := by
  suffices g : TestBd 1 w T (Real.sqrt (b / a)) from
    Bd.of_unit_ball fun x => g x (fin _)
  rw [← testBd_adj_iff, inv_one]
  intro x hx ux
  have e : pair x (T (adj T x)) = pair (adj T x) (adj T x) := by
    rw [← conj_pair, ← (fin _).pair_adj, conj_pair]
  have fits := (fin (adj T x)).fits 1
  have k := h.pair_le hx ux ux
  rw [LinearMap.smul_apply, pair_smul_right, LinearMap.comp_apply, e, fits.pair_self,
    ← Complex.ofReal_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity)] at k
  exact fits.ball_iff.mpr (Real.le_sqrt_of_sq_le ((le_div_iff₀' ha).mpr k))

theorem finite_apply (T : Op K I) (x : Arr K) (i) :
    T x i = ∑ k, mat T i k * x k := by
  rw [(fin x).apply_eq_sum]
  exact Finset.sum_subset (Finset.subset_univ _) fun k _ h => by
    rw [(fin x).zero_off k h, mul_zero]

theorem cov_bd {A : K → FSeq 3 I} {p s b : ℝ}
    (hp : 0 < p) (hA : ∀ k, vflipConj (A k) = A k)
    (h : Bd (vsob s)⁻¹ (vsob s) (asOp (cov p A)) b) :
    Bd 1 (vsob s) (cols A) (Real.sqrt (b / p^3)) := by
  apply sqrt_bd (pow_pos hp _)
  let f : Port I → Port I := fun j => (-j.1, j.2)
  have him : Function.Involutive f := fun x => by simp [f]
  have hr := bd_adj_reindex (vsob s)⁻¹ him.injective
  have hw : ((vsob s)⁻¹).pull f = (vsob s)⁻¹ := by
    ext; simp [f, Wt.pull_apply]
  rw [hw] at hr
  have hc := h.comp hr
  rw [mul_one] at hc
  refine hc.test.congr fun i j => ?_
  rw [mat_smul, mat, LinearMap.comp_apply, adj_reindex_unit, ← mat, mat_asOp,
    mat, LinearMap.comp_apply, finite_apply, cov, pairing_def, Pi.smul_apply,
    Finset.sum_apply, smul_eq_mul]
  refine congrArg _ (Finset.sum_congr rfl fun k _ => ?_)
  rw [← mat, mat_cols, mat_adj, mat_cols, outer_apply]
  refine congrArg (A k i * ·) ?_
  simpa only [vflipConj_apply, f, neg_neg] using congrFun (hA k).symm (f j)

end

section
variable [Freq] [Later]
variable {K P : Hy Type} [∀ [UIdx], Fintype K]
variable {I : Type} {A : Family (K → FSeq 3 I)}

theorem col_price (hA : Ev (∀ k, vflipConj (A k) = A k))
    (h : PairOpCost sharp (cov N A) 1) :
    ColOpCost sharp A 1 := by
  intro d
  obtain ⟨b, he, hb⟩ := h d d
  refine ⟨Real.sqrt (b / N ^ 3), ?_, ?_⟩
  · filter_upwards [Later.huge.pos, hA, he] with _ hp hA he
    exact cov_bd hp hA he
  · unfold bern
    ugrow [Later.huge.pos, hb]

variable [MaskTheory] [TargetAPI] [SmoothFastAPI] [PairingAPI]

theorem price [Fintype I] [Testable K]
    {q : Hy (MSym 3 I I)} (hA : Ev (∀ k, vflipConj (A k) = A k))
    (hq : RapidSym 0 q) (h : Match q A) :
    SharpProfile (fun _ : P => A) := by
  have hc : PairOpCost sharp (cov N A - target N q) 1 := by
    intro d e
    obtain ⟨a, ha, he⟩ := h.close d e
    exact ⟨a, ha, by ugrow [he]⟩
  have hc' := hc.add (by simpa only [Real.rpow_zero] using hq.fast.pairOpCost)
  simp only [sub_add_cancel] at hc'
  intro p hp x j
  have hl := (col_price hA hc').lpOp hp j
  have hb := hl.trans (d := baseFee N / wt N p ^ j) (by
    unfold baseFee bern
    ugrow [Later.huge.pos])
  have hv := (MaskOBd.vec hb).swap
  simp only [vecOp_apply, mat_cols] at hv
  cases x
  · exact hv.flip.const
  · exact hv.const

end

/-! ## The single-slot pairing -/

theorem interpolated {I : Type} {n : ℕ} {f : Hy (ℝ → Arr I)}
    {b : Budget} {w : Hy (Wt I)} {r : Hy ℝ}
    (hf : Ev (Curve n f)) (h : ∀ t : ℝ, OBall b w (f t) r) :
    OBall b w (Curve.coeff 1 f) r := by
  refine RBall.congr ?_ (hf.mono fun hf => (hf.interp (Curve.grid_injective n) 1).symm)
  refine RBall.sum fun i _ => ?_
  simpa only [one_mul] using (h _).rsmul
    (show Curve.weights (Curve.grid n) 1 i ≲[b] 1 by ugrow [])

theorem cross {I K : Type} [Fintype K] {n : ℕ} {A : ℝ → K → FSeq 3 I}
    (h : Curve n A) (p : ℝ) (T : FPair I I) :
    Curve (n+n) (fun t => cov p (A t) - T) ∧
    Curve.coeff 1 (fun t => cov p (A t) - T) =
      crossCov p (A 0) (Curve.coeff 1 A) := by
  let L : (K → FSeq 3 I) →ₗ[ℝ] (K → FSeq 3 I) →ₗ[ℝ] FPair I I :=
    { toFun := fun x => (pairing p x).restrictScalars ℝ
      map_add' := fun _ _ => by rw [map_add]; rfl
      map_smul' := fun _ _ => by rw [LinearMap.map_smul_of_tower]; rfl }
  simp only [sub_eq_add_neg]
  refine ⟨(h.map₂ h L).add (.const _), ?_⟩
  rw [Curve.coeff_add, Curve.coeff_one_const, add_zero, crossCov, add_comm]
  exact h.coeff_one_map₂ h L

theorem insert [Freq] {I : Type} [Fintype I] {K : Hy Type} [∀ [UIdx], Fintype K]
    {n : ℕ} {A : Family (ℝ → K → FSeq 3 I)} {q : Hy (MSym 3 I I)}
    (hp : Ev (Curve n A)) (h : ∀ t : ℝ, Match q (A t)) :
    InsertOK (A 0) (Curve.coeff 1 A) := by
  have e := hp.mono fun hp => cross hp N (target N q)
  intro d r
  exact (interpolated (e.mono fun k => k.1) (fun t => (h t).cost d r)).congr
    (e.mono fun k => k.2)

/-! ## The actual curve

The `Pieces` package coming from the quiet master specifies all
realization identities exactly; here we also use its line polynomiality
source for A, supplied from the local analysis.
-/

section

variable {K : Type} [Fintype K]

/-- Perturb the input by a low Z block. -/
def drift (p : Pieces K) (L : ℝ) (u : Parts) (g : K → ℝ) (t : ℝ) : Render.Seed :=
  briefing L u + t • (p.lowZ L g, 0)

structure Plays (n : ℕ) (p : Pieces K) (g : K → ℝ) (a : ℝ → K → Tensor) : Prop where
  curve (k : K) : Curve n (fun t => a t k)
  start : a 0 = p.A
  one (k : K) : Curve.coeff 1 (fun t => a t k) = p.singleton g k
  read : p.readH g = ∑ s, g s • p.singleton g s

variable {p : Pieces K} {n : ℕ}

theorem plays {wave : Render.Seed → K → Tensor} (hp : LinePoly n wave)
    {L : ℝ} {u : Parts} (h : Origin L wave u p) (g : K → ℝ) :
    Plays n p g (fun t => wave (drift p L u g t)) where
  curve k := (hp.line _ _).map (LinearMap.proj k)
  start := by rw [drift, zero_smul, add_zero, h.A]; rfl
  one k := (h.singleton _ _).symm
  read := h.readH g

variable {g : K → ℝ} {a : ℝ → K → Tensor} (h : Plays n p g a) (L : Tensor →ₗ[ℝ] Report)
include h

theorem Plays.one_map (k : K) :
    Curve.coeff 1 (fun t => L (a t k)) = L (p.singleton g k) := by
  rw [(h.curve k).coeff_map, h.one]

theorem Plays.read_map [WickTheory] :
    L (p.readA g + p.readH g) =
      ∑ s, g s • (L (a 0 s) + Curve.coeff 1 (fun t => L (a t s))) := by
  simp only [Pieces.readA, wick1_apply, h.read, map_add, map_sum, map_smul, h.one_map,
    h.start, smul_add, Finset.sum_add_distrib]

theorem Plays.as_curve :
    Curve n (fun t s => L (a t s)) :=
  Curve.pi fun s => (h.curve s).map L

theorem Plays.as_slots {F : Blocks RawIx K}
    (hA : F .a = L ∘ p.A)
    (h1 : F .h1 = 0)
    (h3 : F .h3 = L ∘ p.H3) :
    F .a = (fun s => L (a 0 s)) ∧
    hSingle g F = Curve.coeff 1 (fun t s => L (a t s)) := by
  refine ⟨by rw [hA, h.start]; rfl, ?_⟩
  funext s
  refine Eq.trans ?_ ((h.as_curve L).coeff_map (LinearMap.proj s) 1)
  rw [show (fun t => LinearMap.proj s (fun j => L (a t j))) = (fun t => L (a t s)) from rfl,
      h.one_map, hSingle, h1, h3]
  simp only [Pieces.singleton, wick2, wickEval_apply, Pi.zero_apply, Function.comp_apply, zero_add,
    map_sum, map_smul]

theorem Plays.silent (s : K) (hs : ∀ t, a t s = 0) :
    L (a 0 s) = 0 ∧ Curve.coeff 1 (fun t j => L (a t j)) s = 0 := by
  refine ⟨by rw [hs, map_zero], ?_⟩
  refine ((h.as_curve L).coeff_map (LinearMap.proj s) 1).symm.trans ?_
  simp only [LinearMap.proj_apply, hs, map_zero, Curve.coeff_one_const]

end

/-! ## Reading the actual fields -/

public theorem raw_real (P : Plan) (ℓ : ℝ) (i : Side) (u : Tensor) :
    vflipConj (traceRaw P ℓ i u) = traceRaw P ℓ i u := by
  have h : star (traceSlots P ℓ i u) = traceSlots P ℓ i u := by
    funext x k
    rw [Pi.star_apply, Pi.star_apply, traceSlots_apply]
    rcases k with (⟨b,j,l⟩|y)
    · rw [rawSlots_left, Complex.star_def, Complex.conj_ofReal]
    · rw [rawSlots_right, star_zero]
  rw [traceRaw_apply, liftRaw, vflipConj_diagOp, vflipConj_vanalyze, h]
  congr 2
  funext k
  simp [vflipConj_apply]

public theorem crop_real (P : Plan) (ℓ : ℝ) (i : Side) (c : Chart) (p : ℝ) (u : Tensor) :
    vflipConj (crop P ℓ i c p u) = crop P ℓ i c p u := by
  rw [crop_apply, buf, vflipConj_diagOp, raw_real]
  congr 2
  funext k
  simp [vflipConj_apply, bufSym, lpLowSym_neg]

variable [Freq]

def lost (P : Plan) (ℓ : ℝ) (i : Side) (c : Chart) (p : ℝ) : Tensor →ₗ[ℝ] Report :=
  limited P ℓ i p - crop P ℓ i c p

theorem recover {z : Hy Report}
    (h : OBall subpow 1 z (N^30)⁻¹)
    (hs : Ev (Supported (fball (N^2)) z)) :
    RBall subpow.Little (vsob 0.505) z N⁻¹ := by
  have hN := Freq.huge
  refine RBall.trans_rel (h.dom_mul (c := N^2) fun k => ?_) ?_
  · simp only [vsob_apply, Wt.one_apply, sob_apply, one_mul]
    by_cases hk : Ev (brk (freq k.1) ≤ N^2)
    · have hp : Ev (0 < brk (freq k.1)) := .of_forall (brk_pos _)
      ugrow [hp, hk, hN.pos, hN.one_lt]
    · have he : Ev (z k = 0) := (hs.and (ev_not.mpr hk)).mono fun ⟨h, g⟩ => h _ g
      exact .of_ev_eq (he.mono fun he => by rw [he, norm_zero, mul_zero, mul_zero])
  · ugrow [hN.pos, Freq.large]

def Typical (g : Family Dice) : Prop :=
  ∀ s : Family NoiseSlot, g s ≲ₛ N^6

theorem typical [MaskTheory] [WickTheory] : ∀ᶠ g in odds, Typical g := by
  filter_upwards [gauss_ball (b := subpow)] with g hg s
  have h := hg.coord s
  simp only [Wt.one_apply, one_mul, Complex.norm_real, Real.norm_eq_abs, max_self] at h
  have h0 : Ev (0 ≤ (Fintype.card NoiseSlot : ℝ)) := .of_forall (Nat.cast_nonneg _)
  ugrow [h, h0, noise_card, Freq.huge.pos]

variable {P : Hy Plan} {ℓ : Hy ℝ} {i : Side} {c : Hy Chart}

theorem lost_supp [Later] (hc : Chart.Valid c) (X : Hy Tensor) :
    Ev (Supported (fball (N^2)) (lost P ℓ i c N X)) := by
  have hl : Ev (1 ≤ N^2 / 8) := by ugrow [Freq.large, Freq.huge.pos]
  have hb : Ev (4 * c.buffer * N ≤ N^2) := by
    ugrow [Freq.large, Freq.huge.pos, hc.buffer_sub]
  filter_upwards [hl, hb, Freq.huge.one_lt, hc.buffer_huge.one_lt] with _ hl hb hp hm
  rw [lost, LinearMap.sub_apply, limited_apply, crop_apply]
  refine ((supported_lpLow hl _).mono ?_).sub
    ((supported_buf hm.le hp.le _).mono ?_)
  · intro k hk
    change brk _ ≤ _ at hk ⊢
    exact hk.trans (by linarith only [hl])
  · intro k hk
    exact hk.2.trans hb

/-- Information to be provided by the spatial matching argument.
We use just one line (one insertion) at a time. -/
structure SceneLine (P : Hy Plan) (ℓ : Hy ℝ) (i : Side) (c : Hy Chart) (π : Plate)
    (p : Family (Pieces NoiseSlot)) (g : Family Dice)
    (a : Family (ℝ → NoiseSlot → Tensor)) : Prop where
  plays : ∃ n : ℕ, Ev (Plays n p g a)
  reserve : Ev (∀ (s : NoiseSlot), s.1 = true → ∀ t, a t s = 0)
  matched (t : ℝ) : Spatial.Matched P ℓ i c π (a t)

namespace SceneLine

variable {π : Plate} {p : Family (Pieces NoiseSlot)} {g : Family Dice}
variable {a : Family (ℝ → NoiseSlot → Tensor)}
variable (h : SceneLine P ℓ i c π p g a)
include h

theorem tail [WickTheory] [Later] (hc : Chart.Valid c) (hg : Typical g) :
    RBall subpow.Little (vsob 0.505) (lost P ℓ i c N (p.readA g + p.readH g)) N⁻¹ := by
  let L : Hy (Tensor →ₗ[ℝ] Report) := lost P ℓ i c N
  obtain ⟨n, hp⟩ := h.plays
  refine recover (RBall.congr ?_ (hp.mono fun e => (e.read_map L).symm)) (lost_supp hc _)
  refine (RBall.hsum_const (r := N^6 * (N^60)⁻¹) ?_).trans ?_
  · intro s _
    have sc (t : ℝ) : OBall subpow 1 (L (a t s)) (N^60)⁻¹ :=
      ((h.matched t).tight s).neg.congr (.of_forall fun [_] => neg_sub _ _)
    exact ((sc 0).add (interpolated (hp.mono fun e => (e.curve s).map L) sc)).rsmul (hg s)
  · simp only [Finset.card_univ]
    have h0 : Ev (0 ≤ (Fintype.card NoiseSlot : ℝ)) := .of_forall (Nat.cast_nonneg _)
    ugrow [noise_card, h0, Freq.large, Freq.huge.pos]

theorem passed {F : Family (Blocks RawIx NoiseSlot)}
    (hA : Ev (F .a = crop P ℓ i c N ∘ p.A))
    (h1 : Ev (F .h1 = 0)) (h3 : Ev (F .h3 = crop P ℓ i c N ∘ p.H3))
    (hs : OBall sharp 1 (Function.uncurry (F .v1)) N⁻¹) :
    Passed π.spec g F ∧ Reserves g F := by
  let f : Family (ℝ → NoiseSlot → Report) := fun t s => crop P ℓ i c N (a t s)
  obtain ⟨n, hp⟩ := h.plays
  have hm (t : ℝ) : Match π.spec (f t) := (h.matched t).cov
  have e : Ev (F .a = f 0 ∧ hSingle g F = Curve.coeff 1 f) := by
    filter_upwards [hp, hA, h1, h3] with _ k ha hj ht using k.as_slots _ ha hj ht
  refine ⟨⟨?_, ?_, hs⟩, ?_⟩
  · have eq := (e.mono fun h => congrArg (fun x => cov N x - target N π.spec) h.1.symm)
    exact ⟨PairBd.congr (hm 0).close eq, PairBall.congr (hm 0).cost eq⟩
  · refine PairBall.congr (insert (hp.mono fun h => h.as_curve _) hm) ?_
    exact e.mono fun ⟨e, e'⟩ => congrArg₂ _ e.symm e'.symm
  · filter_upwards [e, hp, h.reserve] with _ e hp r s hs
    rw [e.1, e.2]
    exact hp.silent _ s (r s hs)

end SceneLine

/-! ## One side -/

variable {π : Plate} {d : Hy Core}

def Pierced (d : Hy Core) (P : Hy Plan) (ℓ : Hy ℝ) (i : Side) (c : Hy Chart)
    (π : Plate) : Prop :=
  ∀ {bs : Family (Backstage NoiseSlot)} {u : Hy Render.Seed},
    Temporal.ReadsAll c d bs u →
    Spatial.Matched P ℓ i c π ((bs.toTroupe N c).wave u)

/-- The line needed after seeing the noise. -/
theorem cast_line (hp : Pierced d P ℓ i c π)
    {δ : ℝ} {wave : Family Synth} (hr : Reads c d δ wave)
    {p : Hy Parts} {ω : Family Dice} {v : Family (Pieces NoiseSlot)}
    (hu : CanUse d δ p) (hz : ZRead v ω) (ho : Ev (Origin N wave p v)) :
    ∃ a : Family (ℝ → NoiseSlot → Tensor), SceneLine P ℓ i c π v ω a := by
  obtain ⟨bs, e, hb⟩ := hr.slices
  refine ⟨(bs.toTroupe N c).wave ∘ drift v N p ω, ?_, ?_, fun t => hp (hb.inserted hu hz t)⟩
  · obtain ⟨n, hn⟩ := hr.poly
    refine ⟨n, ?_⟩
    filter_upwards [e, hn, ho] with _ e poly ori
    rw [← e]
    exact plays poly ori ω
  · filter_upwards [e, hr.reserve] with _ e r
    rw [← e]
    exact fun s hs _ => r _ s hs

theorem sharpBase [Later] [TargetAPI] [SmoothFastAPI] [PairingAPI] [MaskTheory]
    (hp : Pierced d P ℓ i c π)
    (hg : Plate.Good π P ℓ (Cyl.met d.g) (glow d) i)
    {δ : ℝ} {wave : Family Synth} (hr : Reads c d δ wave) (T : Hy Type) :
    SharpProfile (fun _ : T => crop P ℓ i c N ∘ wave 0) := by
  obtain ⟨bs, e, hb⟩ := hr.slices
  have h := price (P := T) (.of_forall fun [_] _ => crop_real ..) hg.rapid (hp hb.base).cov
  intro p hd x j
  refine (h p hd x j).congr ?_
  filter_upwards [e] with _ e
  rw [e]
  rfl

variable [Later]

theorem setup_table [WickTheory] [MaskTheory] (hc : Chart.Valid c)
    (hg : Plate.Good π P ℓ (Cyl.met d.g) (glow d) i)
    {bkg : Side → Fields} (he : π.toFields = bkg i)
    {T : Hy Type} [Testable T] {p : Family (T → Pieces NoiseSlot)}
    (ht : Tilt.Prepared P ℓ i c p)
    (hl : ∀ (t : Family T) {ω : Family Dice}, ZRead (p t) ω →
      ∃ a : Family (ℝ → NoiseSlot → Tensor), SceneLine P ℓ i c π (p t) ω a) :
    ∃ tab : Table, tab.toPlate = π ∧ tab.Good P ℓ (Cyl.met d.g) (glow d) i ∧
      ∀ᶠ (ω : Family Dice) in odds, ∀ (t : Family T) {h : Hy Tensor}, ZRead (p t) ω →
        Recording.Result P ℓ bkg ((p t).X N ω) h → tab.Hit P ℓ i ω (Cyl.met h) := by
  obtain ⟨F, hp, hprob⟩ := ht
  refine ⟨⟨π, T, inferInstance, F⟩, rfl, ⟨hg, hp.seed⟩, ?_⟩
  filter_upwards [hprob, typical] with ω hfit hω t h hz hr
  obtain ⟨y, hy, hre, hb, htr⟩ := hr.records i
  obtain ⟨a, ha⟩ := hl t hz
  obtain ⟨pass, res⟩ := ha.passed (hp.a.mono fun eq => eq t)
    (hp.h1.mono fun eq => eq t) (hp.h3.mono fun eq => eq t) (hp.hs t)
  rw [← he] at htr
  refine ⟨t, y, pass, res, hy, hre, ?_, htr⟩
  change RBall _ _ (y - value ω (F t)) _
  refine ((hb.add (ha.tail hc hω)).add (hfit t hz)).congr (.of_forall ?_)
  intro
  rw [lost, LinearMap.sub_apply, ← limited_apply, map_sub]
  abel

end Assembly
open Ri.Assembly

/-! ## Both sides, frequently -/

public theorem makeCut [WickTheory] [MaskTheory] [TargetAPI] [SmoothFastAPI] [PairingAPI]
    [Spatial.API] [Tilt.API] [Recording.API] :
    Cut := by
  constructor
  intro _ _ K p ag δ c d wave M h reg ha hδ hd ctx day sc read quiet anchor
    P τ hP hτ τpos huge hr
  obtain ⟨T, hT, U, u, s, batch, good⟩ := anchor
  obtain ⟨ℓ, bkg, hl, stage, freq⟩ :=
    Recording.API.find ctx hP hτ τpos huge hr hδ.1
      (u := u) (c := s) (good.mono fun _ h => by
        obtain ⟨_, _, h⟩ := h
        exact ⟨_, _, h⟩)
  obtain ⟨π, profiles, hp⟩ := Spatial.API.plate ctx day sc stage
  let pce : Family (T → Pieces NoiseSlot) := fun t => M d (U t)
  have ht (i : Side) : Tilt.Prepared P ℓ i c pce :=
    Tilt.API.patch i reg hd (fun {_} h => ctx.halo h) day.valid stage.toRoom ha hδ quiet batch
      (sharpBase (hp i) (profiles.good i) read T)
  have tables := fun i => setup_table day.valid (profiles.good i) (profiles.fields i)
    (ht i) (fun t _ hz => cast_line (hp i) read (batch t) hz
      ((quiet.origin.and hd).mono fun ⟨f,h⟩ => f _ h _))
  choose tab exactPlate tableGood hit using tables
  refine ⟨ℓ, tab, hl, ⟨stage.clean, tableGood, ?_⟩, ?_⟩
  · rw [funext exactPlate]
    exact profiles.common
  refine (freq.and_eventually (good.and ((hit .past).and (hit .future)))).mono ?_
  rintro ω ⟨r, ⟨t, rd, hd⟩, past, future⟩ zone vac
  have y := rd.yield (SlotCut.top hδ.1.le) (batch t)
  have ok := r hd (((y.rest.mono (by ugrow [Freq.large, Freq.huge.pos])).add y.amplitude).congr
    (.of_forall (sub_add_cancel ..)))
  exact ⟨ok.clean, vac, fun
    | .past => past t rd.zread ok
    | .future => future t rd.zread ok⟩

end

public section
scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.DeckStat.Ri.makeCut

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.DeckStat.Ri
