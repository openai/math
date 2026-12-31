module

public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.BroadInversion.Ray.Window
public import OAI.Analysis.AsymptoticField.Param
public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.BroadInversion.InterpolationForBroadEnergies
import OAI.Analysis.AsymptoticField.Integral
import OAI.Analysis.AsymptoticField.Step
import OAI.Analysis.AsymptoticField.Tropical.NormRules
import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.TFast

/-!
# Partitioning into ray windows

We reduce the moment estimate to a desired estimate `Single`
for a window. We split lag and spin into geometric shells, and
phase smoothly to a fixed window of a few periods.

We also set up integration over lag, speed and phase,
and the output budget.
-/

open OAI.Analysis.AsymptoticField.NearlyInternalMeasure
open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

noncomputable section
namespace HarmonicTransfer.BroadInversion.Ray

open Analysis.AsymptoticField Set Filter Topology
open scoped FastCol

variable [Scale]

@[expose] public section Receiving

section Measure

variable {X Y : Type} {X₀ Y₀ : ℕ → Type} [Model X X₀] [Model Y Y₀]
  [NormedAddCommGroup X] [NormedSpace 𝓡 X] [NormedAddCommGroup Y] [NormedSpace 𝓡 Y]

/-- Convenient for integrating jets against a fixed product of intervals.
Keep an open collar for the regularity argument. -/
structure Smooth (μ : CMeasure X) (U : Set X) : Prop where
  isOpen : IsOpen U
  sub : μ.base ⊆ U
  param {Z : Type} {Z₀ : ℕ → Type} [Model Z Z₀] [NormedAddCommGroup Z] [NormedSpace 𝓡 Z]
    [ModelVectorSpace Z Z₀] [FiniteDimensional 𝓡 Z] {S : Set Z} {f : Z × X → 𝓒} (hs : IsOpen S)
    (hf : RegularOn f (S ×ˢ U)) :
    RegularOn (fun z => μ.intC fun x => f (z, x)) S ∧
    ∀ {z}, z ∈ S → ∀ {P A}, (∀ x ∈ μ.base, JetBound P (fun z => f (z, x)) z A) →
      JetBound P (fun z => μ.intC fun x => f (z, x)) z (‖μ.mass‖ * A)

theorem smooth (I : CIvl) {U} (hu : IsOpen U) (h : I.set ⊆ U) : Smooth I.vol U := by
  refine ⟨hu, h, ?_⟩
  intro Z _ _ _ _ _ _ S f hs hf
  let g z x := f (z, x)
  have hr : RegularOn (fun p : Z × 𝓡 => g p.1 p.2) (S ×ˢ uIcc I.lo I.hi) :=
    I.uIcc_eq ▸ hf.mono (prod_mono Subset.rfl h)
  have he {z} (hz : z ∈ S) : I.vol.intC (g z) = intervalIntegral I.lo I.hi (g z) :=
    I.intC_eq ((hf.ni.holdLeft hz).mono h)
  refine ⟨(hr.intervalIntegral_const_open hs).congr (fun _ => he), ?_⟩
  intro z hz P A hj
  rw [I.mass_vol]
  exact (JetBound.ci hr hs hz (I.uIcc_eq ▸ hj)).congr
    (mem_of_superset (hs.mem_nhds hz) (fun _ => he))

theorem Smooth.prod [ModelVectorSpace X X₀] [FiniteDimensional 𝓡 X] {μ : CMeasure X} {ν : CMeasure Y}
    {U V} (hm : Smooth μ U) (hn : Smooth ν V) : Smooth (μ.prod ν) (U ×ˢ V) := by
  refine ⟨hm.isOpen.prod hn.isOpen, prod_mono hm.sub hn.sub, ?_⟩
  intro Z _ _ _ _ _ _ S f hs hf
  have hr : RegularOn (fun p : (Z × X) × Y => f (p.1.1, p.1.2, p.2)) ((S ×ˢ U) ×ˢ V) :=
    hf.comp (RegularOn.id.fst.fst.prod (RegularOn.id.fst.snd.prod RegularOn.id.snd))
      fun _ h => ⟨h.1.1, h.1.2, h.2⟩
  obtain ⟨h, h'⟩ := hm.param hs (hn.param (hs.prod hm.isOpen) hr).1
  simp only [CMeasure.intC_prod]
  refine ⟨h, ?_⟩
  intro z hz P A hj
  rw [CMeasure.mass_prod, norm_mul, mul_assoc]
  refine h' hz fun x hx => ?_
  have ht : RegularOn (fun p : Z × Y => f (p.1, x, p.2)) (S ×ˢ V) :=
    hf.comp (RegularOn.id.fst.prod ((RegularOn.const x).prod RegularOn.id.snd))
      fun _ h => ⟨h.1, hm.sub hx, h.2⟩
  exact (hn.param hs ht).2 hz fun y hy => hj (x, y) ⟨hx, hy⟩

end Measure

/-! ### Raw integrals -/

abbrev speedPhase := speedI.vol.prod phaseI.vol
abbrev rawVol (D : CIvl) := D.vol.prod speedPhase

/-- Drive a fixed profile by an integrand, possibly on a shorter lag interval. -/
def receive (D : CIvl) (F : Pt → 𝓒) (s : Surf) :=
  (rawVol D).intC (fun v => F (((s, v.2.1), v.2.2), v.1))

variable {F G : Pt → 𝓒} {s : Surf}

theorem receive_add (D : CIvl) (F G : Pt → 𝓒) :
    receive D (fun p => F p + G p) = fun s => receive D F s + receive D G s :=
  funext fun _ => (rawVol D).intC_add _ _

theorem in_rect (hs : s ∈ ySlab.dom) {d q : 𝓡} (hd : d ∈ lag) (hq : q ∈ speedI.set) (φ) :
    (((s, q), φ), d) ∈ rect :=
  ⟨hs.1.1, hs.2, qBand.Icc_dom hq, hd⟩

theorem receive_congr (h : EqOn F G rect) :
    EqOn (receive lagI F) (receive lagI G) ySlab.dom :=
  fun _ hs => (rawVol _).intC_congr fun _ hv =>
    h (in_rect hs (Icc_lag hv.1) hv.2.1 _)

def bundle (F : Pt → 𝓒) (s : Surf) (d : 𝓡) :=
  speedPhase.intC fun v => F (((s, v.1), v.2), d)

theorem ni_raw (hf : NearlyInternalOn F rect) (hs : s ∈ ySlab.dom) :
    NearlyInternalOn (fun v : 𝓡 × 𝓡 × 𝓡 => F (((s, v.2.1), v.2.2), v.1)) (lag ×ˢ speedPhase.base) :=
  hf.comp ((((NearlyInternalOn.const _).prod NearlyInternalOn.id.snd.fst).prod
    NearlyInternalOn.id.snd.snd).prod NearlyInternalOn.id.fst)
    fun _ hv => in_rect hs hv.1 hv.2.1 _

theorem ni_bundle (hf : NearlyInternalOn F rect) (hs : s ∈ ySlab.dom) :
    NearlyInternalOn (bundle F s) lag :=
  NearlyInternalOn.intC (ni_raw hf hs)

variable {D : CIvl} {M : ℝ}

theorem receive_eq (hf : NearlyInternalOn F rect) (hs : s ∈ ySlab.dom) (hd : D.set ⊆ lag) :
    receive D F s = intervalIntegral D.lo D.hi (bundle F s) :=
  ((D.vol.intC_prod speedPhase) _).trans (D.intC_eq ((ni_bundle hf hs).mono hd))

theorem receive_shorten (hf : NearlyInternalOn F rect) (h0 : D.lo = 0) (h1 : D.hi ≤ dMax)
    (h : ∀ p ∈ rect, D.hi ≤ p.d → F p = 0) :
    EqOn (receive lagI F) (receive D F) ySlab.dom := by
  intro s hs
  have h0' : 0 ≤ D.hi := h0 ▸ D.le
  have hD : D.set ⊆ lag := (Icc_subset_Icc h0.ge h1).trans Icc_lag
  rw [receive_eq hf hs (D := lagI) Icc_lag, receive_eq hf hs hD, h0]
  symm
  refine (ni_bundle hf hs).intervalIntegral_extend ordConnected_Ioo
    (Icc_lag ⟨le_rfl, dMax_pos.le⟩) (Icc_lag ⟨h0', h1⟩) (Icc_lag ⟨dMax_pos.le, le_rfl⟩) ?_
  rw [uIcc_of_le (show _ ≤ lagI.hi from h1)]
  intro d hd
  have hd' := Icc_lag ⟨h0'.trans hd.1, hd.2⟩
  exact (speedPhase.intC_congr
    (fun _ hv => h _ (in_rect hs hd' hv.1 _) hd.1)).trans speedPhase.intC_zero

theorem receive_field (hf : RegularOn F rect) (hj : ∀ p ∈ rect, JetBound horizontal F p M)
    (hd : D.set ⊆ lag) :
    FieldOn (receive D F) ∧
    ∀ s ∈ ySlab.dom, JetBound bandCap (receive D F) s (‖(rawVol D).mass‖ * M) := by
  have hv : Smooth (rawVol D) (lag ×ˢ qBand.dom ×ˢ univ) :=
    (smooth D isOpen_Ioo hd).prod <|
      (smooth speedI qBand.isOpen_dom qBand.Icc_dom).prod
        (smooth phaseI isOpen_univ (subset_univ _))
  let f (p : Surf × 𝓡 × 𝓡 × 𝓡) := F (((p.1, p.2.2.1), p.2.2.2), p.2.1)
  obtain ⟨hr, h⟩ := hv.param ySlab.isOpen (f := f)
    (hf.comp (((RegularOn.id.fst.prod RegularOn.id.snd.snd.fst).prod
      RegularOn.id.snd.snd.snd).prod RegularOn.id.snd.fst)
      fun _ hp => ⟨hp.1.1.1, hp.1.2, hp.2.2.1, hp.2.1⟩)
  suffices ∀ s ∈ ySlab.dom, JetBound bandCap (receive D F) s (‖(rawVol D).mass‖ * M) from
    ⟨⟨hr, _, this⟩, this⟩
  intro s hs
  refine h hs fun x hx => ?_
  change JetBound bandCap (fun z => F (((z, x.2.1), x.2.2), x.1)) s M
  refine JetBound.comp (f := fun z => (((z, x.2.1), x.2.2), x.1))
    (hj _ (in_rect hs (hd hx.1) hx.2.1 x.2.2)) ?_
  have h0 : 0 ∈ bandCap := ⟨norm_zero.trans_le zero_le_one, rfl⟩
  have hc (c : 𝓡) : PositiveOrderJetBound bandCap (fun _ => c) s {0} := .const _ rfl
  exact (((PositiveOrderJetBound.id h0 Subset.rfl).prod (hc _)).prod (hc _)).prod (hc _)

theorem Window.Piece.field {w : Window} {k : Data} {j} (hk : w.Piece k j)
    {f : Surf → 𝓒} (hf : FieldOn f) (hv : Vanishes f) :
    FieldOn (receive lagI (k.integrand f)) := by
  obtain ⟨M, hM⟩ := hk.raw hf hv
  exact (receive_field (Data.reg_integrand hk.geom hk.reg hf hv) hM Icc_lag).1

/-! ### Output budget -/

def Gain (j : ℕ) (f : Surf → 𝓒) (M : ℝ) : Prop :=
  FieldOn f ∧
    ∀ vs : List Surf, vs.length = j → (∀ v ∈ vs, v ∈ bandCap) →
      Minus (cds univ vs f) M

/-- Desired estimate for all single windows. -/
def Single : Prop :=
  ∀ {w : Window} {k : Data} {j} {f} {M}, w.Piece k j → Plus f M → Vanishes f →
    Gain j (receive lagI (k.integrand f)) (Real.exp (-0.02) * M)

variable {j : ℕ} {f g : Surf → 𝓒}

theorem Gain.congr (hf : Gain j f M) (h : EqOn f g ySlab.dom) : Gain j g M := by
  refine ⟨hf.1.congr h, fun vs hl hv => (hf.2 vs hl hv).congr fun x hx => ?_⟩
  simpa only [cds_of_mem_nhds (ySlab.isOpen.mem_nhds hx)] using cds_congr h hx vs

theorem Gain.add (hf : Gain j f M) (hg : Gain j g M) :
    Gain j (fun x => f x + g x) M := by
  refine ⟨hf.1.add hg.1, fun vs hl hv =>
    ((hf.2 vs hl hv).add (hg.2 vs hl hv)).congr fun x hx => ?_⟩
  have hn := ySlab.isOpen.mem_nhds hx
  exact ((hf.1.reg.regAt hn).cdr.cds_add (hg.1.reg.regAt hn).cdr vs).symm

theorem Gain.crude (hf : FieldOn f) {N : ℝ}
    (h : ∀ x ∈ ySlab.dom, JetBound bandCap f x N) (hm : ‖emissionTimescale‖ * N ≤ M) :
    Gain j f M :=
  ⟨hf, fun _ _ hv =>
    ((hf.cds hv).minus fun y hy =>
      ((hf.cds hv).eval hy).energy fun x hx => (h (x, y) ⟨hx, hy⟩).bound _ hv).mono hm⟩

theorem Gain.zero (hm : 0 ≤ M) : Gain j (fun _ => 0) M := by
  refine ⟨FieldOn.zero, fun vs _ _ => (Minus.zero.mono hm).congr fun x _ => ?_⟩
  by_cases h : vs = []
  · subst vs; rfl
  exact (cds_const _ h).symm

end Receiving

/-! ### Smooth cutoffs -/

namespace Shells

/-- A smooth cutoff away from small arguments. -/
def high (a : 𝓡) := cramp a a

variable {a b x : 𝓡}

theorem regular_high (a) : Regular (high a) := cramp.reg _ _

theorem off (ha : 0 < a) (h : x ≤ a) : high a x = 0 :=
  cramp.left ha h

theorem on_high (ha : 0 < a) (h : 2 * a ≤ x) : high a x = 1 :=
  cramp.right ha ((two_mul a) ▸ h)

theorem support (ha : 0 < a) (hab : a ≤ b) (h : high a x - high b x ≠ 0) :
    a < x ∧ x < 2 * b :=
  ⟨lt_of_not_ge fun h' => h (by rw [off ha h', off (ha.trans_le hab) (h'.trans hab), sub_self]),
   lt_of_not_ge fun h' => h (by
    rw [on_high (ha.trans_le hab) h',
      on_high ha ((mul_le_mul_of_nonneg_left hab zero_le_two).trans h'), sub_self])⟩

variable {P : Set Pt} {p : Pt}

theorem jet_high {f : Pt → 𝓡} (hf : CJetOffset P f p ‖a‖) :
    JetBound P (fun p => high a (f p)) p 1 :=
  (cramp.jetNorm le_rfl).comp hf.toMap

theorem jet_rel {f : Pt → 𝓡} (hf : JetBound P f p ‖f p‖) (ha : 0 < a) (hp : 0 ≤ f p) :
    JetBound P (fun p => high a (f p)) p 1 := by
  rcases le_or_gt (f p) (2 * a) with h | h
  · exact jet_high (hf.toOffset.mono ((norm_mono hp h).trans (by trop)))
  refine ((JetBound.const 1).mono norm_one.le).congr ?_
  filter_upwards [hf.reg.diff.continuousAt.eventually (lt_mem_nhds h)]
    with _ h using on_high ha h.le

/-! ### Phase window -/

/-- Smooth windowing and normalization. -/
def phase (φ : 𝓡) := period⁻¹ * (high period φ - high period (φ - period))

theorem regular_phase : Regular phase :=
  (RegularOn.const _).mul
    ((regular_high _).sub ((regular_high _).after (RegularOn.id.sub (.const _))))

theorem phase_mem {φ : 𝓡} (h : phase φ ≠ 0) : φ ∈ Icc period (3 * period) := by
  have pp := period_pos
  constructor
  · by_contra! h'
    rw [phase, off pp h'.le, off pp ((sub_le_self _ pp.le).trans h'.le), sub_self,
      mul_zero] at h
    exact h rfl
  · by_contra! h'
    have hf : 2 * period ≤ φ - period := by
      rw [le_sub_iff_add_le, ← add_one_mul, show (2 : 𝓡) + 1 = 3 by norm_num]
      exact h'.le
    rw [phase, on_high pp hf, on_high pp (hf.trans (sub_le_self _ pp.le)), sub_self,
      mul_zero] at h
    exact h rfl

theorem jet_phase (p : Pt) : JetBound (crop p.d) (fun p : Pt => phase p.φ) p 1 := by
  have ho := (axes_crop p.d p).φ.mono (show _ ≤ ‖period‖ by rw [norm_period]; tfast)
  refine ((JetBound.const _).mul
    ((jet_high ho).sub (jet_high (ho.sub_const _)))).mono ?_
  rw [norm_inv, norm_period, inv_one, max_self, mul_one]

theorem reg_phase_pull {S : Set Pt} : RegularOn (fun p : Pt => phase p.φ) S :=
  regular_phase.after RegularOn.id.fst.snd

theorem intervalIntegral_phase {f : 𝓡 → 𝓒} (hf : NearlyInternal f) (hp : Function.Periodic f period) :
    intervalIntegral phaseI.lo phaseI.hi (fun φ => phase φ • f φ) =
      period⁻¹ • intervalIntegral 0 period f := by
  change intervalIntegral 0 (4 * period) _ = _
  let g x := (1 - high period (x - period)) • f x
  have hg : NearlyInternal g :=
    ((NearlyInternalOn.const _).sub
      ((regular_high _).ni.after (NearlyInternalOn.id.sub (.const _)))).smul hf
  have hg' : NearlyInternal (fun x => g (period + x)) := hg.after ((NearlyInternalOn.const _).add .id)
  have cut (x) : phase x • f x = period⁻¹ • (g x - g (period + x)) := by
    dsimp [g]
    rw [add_comm period, add_sub_cancel_right, hp x, ← sub_smul, sub_sub_sub_cancel_left,
      smul_smul]
    rfl
  simp_rw [cut]
  have h {a b} : NearlyInternalOn g (uIcc a b) := hg.mono (subset_univ _)
  have h' := hg'.mono (subset_univ (uIcc 0 (4 * period)))
  have extend : intervalIntegral period (4 * period) g =
    intervalIntegral period (period + 4 * period) g := by
    refine hg.intervalIntegral_extend ordConnected_univ trivial trivial trivial ?_
    rw [uIcc_of_le (le_add_of_nonneg_left period_pos.le)]
    intro x hx
    have hx' : 2 * period ≤ x - period := by
      rw [le_sub_iff_add_le, ← add_one_mul]
      exact (mul_le_mul_of_nonneg_right (by norm_num) period_pos.le).trans hx.1
    dsimp [g]
    rw [on_high period_pos hx', sub_self, zero_smul]
  rw [intervalIntegral_smul (h.sub h'), intervalIntegral_sub h h',
    intervalIntegral_comp_add_left h, add_zero, ← extend,
    ← intervalIntegral_add_adjacent (b := period) h h, add_sub_cancel_right]
  refine congrArg _ (intervalIntegral_congr ?_)
  rw [uIcc_of_le period_pos.le]
  intro x hx
  dsimp [g]
  rw [off period_pos ((sub_le_self x period_pos.le).trans hx.2), sub_zero, one_smul]

/-- Integrand including phase cutoff. -/
def full (k : Data) (f : Surf → 𝓒) (p : Pt) :=
  phase p.φ • k.integrand f p

theorem full_eq {k : Data} {f : Surf → 𝓒}
    (h : NearlyInternalOn (k.integrand f) rect) (hp : k.periodic f) :
    EqOn (receive lagI (full k f)) (k.moment f) ySlab.dom := by
  intro s hs
  let F (v : 𝓡 × 𝓡) d := k.integrand f (((s, v.1), v.2), d)
  let g v := intervalIntegral 0 dMax (F v)
  have hf : NearlyInternalOn (fun p => F p.1 p.2) ((speedI.set ×ˢ univ) ×ˢ uIcc 0 dMax) :=
    h.comp ((((NearlyInternalOn.const _).prod NearlyInternalOn.id.fst.fst).prod
      NearlyInternalOn.id.fst.snd).prod NearlyInternalOn.id.snd)
      fun _ hv => in_rect hs (uIcc_lag hv.2) hv.1.1 _
  have hg : NearlyInternalOn g (speedI.set ×ˢ univ) := NearlyInternalOn.intervalIntegral_const hf

  -- Put lag on the inside; all that remains is periodization.
  have h' : NearlyInternalOn (full k f) rect := reg_phase_pull.ni.smul h
  trans speedPhase.intC (fun v => phase v.2 • g v)
  · refine (lagI.vol.intC_prod_symm speedPhase
      ((ni_raw h' hs).mono (prod_mono Icc_lag Subset.rfl))).trans ?_
    refine speedPhase.intC_congr fun v hv => ?_
    have hF : NearlyInternalOn (F v) (uIcc 0 dMax) := hf.holdLeft ⟨hv.1, trivial⟩
    have hh := (NearlyInternalOn.const (phase v.2)).smul hF
    refine (lagI.intC_eq (hh.mono lagI.uIcc_eq.symm.subset)).trans ?_
    exact intervalIntegral_smul hF _

  have mid : NearlyInternalOn (fun v => phase v.2 • g v) (speedI.set ×ˢ phaseI.set) :=
    (regular_phase.ni.after NearlyInternalOn.id.snd).smul
      (hg.mono (prod_mono Subset.rfl (subset_univ _)))
  have circ : NearlyInternalOn (fun q => intervalIntegral 0 period (fun φ => g (q, φ)))
    (uIcc qBand.lo qBand.hi) :=
    NearlyInternalOn.intervalIntegral_const
      (hg.mono (prod_mono speedI.uIcc_eq.subset (subset_univ _)))
  rw [CMeasure.intC_prod, speedI.intC_eq (NearlyInternalOn.intC mid (μ := phaseI.vol))]
  refine Eq.trans ?_ (intervalIntegral_smul circ period⁻¹)
  refine intervalIntegral_congr fun q hq => ?_
  have hq' := speedI.uIcc_eq.subset hq
  refine (phaseI.intC_eq (mid.holdLeft hq')).trans (intervalIntegral_phase (hg.holdLeft hq') ?_)
  exact fun φ => intervalIntegral_congr fun d hd => hp s q d (in_rect hs (uIcc_lag hd) hq' 0) φ

/-! ### Geometric scales -/

def radius (a : 𝓡) (n : ℕ) := a / ratio ^ n

theorem radius_pos (ha : 0 < a) (n) : 0 < radius a n :=
  div_pos ha (pow_pos (cpowN_pos _) _)

theorem radius_succ (ha : 0 < a) (n : ℕ) :
    radius a (n + 1) ≤ radius a n ∧ ‖radius a n‖ ≤ slack * ‖radius a (n + 1)‖ := by
  have e : radius a (n + 1) = radius a n / ratio := by
    rw [radius, radius, pow_succ, div_mul_eq_div_div]
  rw [e]
  exact ⟨div_le_self (radius_pos ha n).le (by tfast), by trop⟩

theorem radius_le (ha : 0 < a) (n) : radius a n ≤ a :=
  div_le_self ha.le (one_le_pow₀ (by tfast))

theorem radius_small (a : 𝓡) {ε : ℝ} (h : 0 < ε) : ∃ n, ‖radius a n‖ < ε := by
  obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt (‖a‖ / ε) (show 1 < ‖ratio‖ by tfast)
  refine ⟨n, ?_⟩
  rw [radius, norm_div, norm_pow]
  exact (div_lt_iff₀' (pow_pos (by tfast) _)).mpr ((div_lt_iff₀ h).mp hn)

/-! ### Lag and spin cutoffs -/

abbrev lagR := radius (dMax / 2)
abbrev spinTop := ratio ^ 3 * hM
abbrev spinR := radius spinTop

theorem lag_pos (n) : 0 < lagR n := radius_pos (half_pos dMax_pos) _

theorem lag_le (n) : 2 * lagR n ≤ dMax :=
  (le_div_iff₀' zero_lt_two).mp (radius_le (half_pos dMax_pos) n)

theorem spin_pos (n) : 0 < spinR n := radius_pos (by tfast) _

def window (n m : ℕ) : Window where
  gap := lagR (n + 1)
  mass := ‖spinR (m + 1)‖
  gpos := lag_pos _
  short := (radius_le (half_pos dMax_pos) _).trans_lt (half_lt_self dMax_pos)
  mpos := norm_pos_iff.mpr (spin_pos _).ne'
  light := (norm_mono (spin_pos _).le (radius_le (by tfast) _)).trans (by tfast)

/-- Lag cutoff. -/
def L (n : ℕ) (p : Pt) := high (lagR n) p.d

/-- Spin cutoff via the gauge. -/
def S (k : Geometry) (m : ℕ) (p : Pt) := high (spinR m ^ 2) (k.gauge p)

/-- A window weight. -/
def wt (k : Geometry) (n m : ℕ) (p : Pt) :=
  (S k (m + 1) p - S k m p) * (L (n + 1) p - L n p) * phase p.φ

theorem regular_L (n) : Regular (L n) := (regular_high _).after RegularOn.id.snd

theorem jet_L_raw (n) (p : Pt) : JetBound horizontal (L n) p 1 := by
  have h := (axes_rawCap p.z p).d.mono_set (horizontal_raw _)
  exact jet_high (h.mono (norm_nonneg _))

theorem jet_L (n) (hd : 0 ≤ p.d) : JetBound (crop p.d) (L n) p 1 :=
  jet_rel (((axes_crop p.d p).d.mono (show _ ≤ ‖p.d‖ by trop)).cjet le_rfl) (lag_pos n) hd

variable {k : Geometry} {R : ℝ}

theorem reg_S (hk : k.Regular) (m) : RegularOn (S k m) domain :=
  (regular_high _).after hk.reg_gauge

theorem jet_S (hk : k.Regular) (hp : p ∈ domain) (hl : k.Local p R) (m) :
    JetBound (crop p.d) (S k m) p 1 :=
  jet_rel (hk.jet_crop_gauge hp hl) (pow_pos (spin_pos m) _)
    ((sq_nonneg _).trans (k.sig_le_gauge p))

theorem S_zero (hl : k.Local p R) : S k 0 p = 0 := by
  refine off (pow_pos (spin_pos _) _) ((col_lt (sq_nonneg _) ?_).le)
  simp only [spinR, radius, pow_zero, div_one]
  trop [hl.jet_gauge.norm, hl.pos, hl.hi]

theorem S_one (k : Geometry) : ∃ N, ∀ p, S k N p = 1 := by
  obtain ⟨N, hN⟩ := radius_small spinTop (show 0 < ‖sig‖ by tfast)
  refine ⟨N, fun p => on_high (pow_pos (spin_pos _) _)
    ((col_lt (sq_nonneg sig) ?_).le.trans (k.sig_le_gauge p))⟩
  trop [hN]

-- Together the cutoffs place us in the window's active region.
theorem active (hk : k.Regular) (hp : p ∈ domain) (hl : k.Local p R)
    {n m} (hw : wt k n m p ≠ 0) : (window n m).Active k p R := by
  obtain ⟨h, hφ⟩ := mul_ne_zero_iff.mp hw
  obtain ⟨hs, hd⟩ := mul_ne_zero_iff.mp h
  obtain ⟨h, hn⟩ := radius_succ (half_pos dMax_pos) n
  obtain ⟨lo, hi⟩ := support (lag_pos _) h hd
  have hd0 := (lag_pos _).le.trans lo.le
  obtain ⟨h, hm⟩ := radius_succ (show 0 < spinTop by tfast) m
  obtain ⟨low, high⟩ := support (pow_pos (spin_pos _) _)
    (pow_le_pow_left₀ (spin_pos _).le h _) hs
  refine ⟨hl, ⟨lo, hi.trans_le (lag_le n)⟩, ?_, ?_, ?_, phase_mem hφ⟩
  · change _ ≤ slack * ‖lagR (n + 1)‖
    trop [hn, norm_mono hd0 hi.le]
  · change _ ≤ slack ^ 4 * ‖spinR (m + 1)‖
    trop [hm, norm_mono ((sq_nonneg _).trans low.le) high.le, hk.gauge hp hl, hl.pos]
  · change ‖spinR (m + 1)‖ ≤ _
    trop [norm_mono (sq_nonneg _) low.le, hl.jet_gauge.norm, hl.pos]

theorem reg_wt (hk : k.Regular) (n m) : RegularOn (wt k n m) domain :=
  (((reg_S hk _).sub (reg_S hk _)).mul
    (((regular_L _).sub (regular_L _)).mono (subset_univ _))).mul reg_phase_pull

theorem jet_wt (hk : k.Regular) (hp : p ∈ domain) (hl : k.Local p R)
    (hd : 0 ≤ p.d) (n m) : JetBound (crop p.d) (wt k n m) p 1 :=
  ((((jet_S hk hp hl _).sub (jet_S hk hp hl _)).mul ((jet_L _ hd).sub (jet_L _ hd))).mul
    (jet_phase p)).mono (by simp)

/-- One shell as ray data again. -/
def summand (k : Data) (n m : ℕ) : Data :=
  ⟨k.toGeometry, fun p => wt k.toGeometry n m p • k.amp p⟩

theorem integrand (k : Data) (n m f p) :
    (summand k n m).integrand f p = wt k.toGeometry n m p • k.integrand f p := by
  rw [Data.integrand, Data.integrand, ← smul_mul_assoc, ← smul_mul_assoc]
  rfl

theorem piece {k : Data} {j} (hk : k.Good j) (n m) :
    (window n m).Piece (summand k n m) j := by
  refine ⟨hk.le, hk.geom, (reg_wt hk.geom n m).smul hk.reg, ?_⟩
  intro p hp hne
  obtain ⟨hw, ha⟩ := smul_ne_zero_iff.mp hne
  obtain ⟨R, hl, hj⟩ := hk.bound p hp ha
  have h := active hk.geom hp hl hw
  have hd : 0 ≤ p.d := (window n m).gpos.le.trans h.lag.1.le
  refine ⟨⟨R, h⟩, ((jet_wt hk.geom hp hl hd n m).smul (hj.mono_set crop_sub)).mono ?_⟩
  rw [one_mul]
  exact h.size_le_budget _

end Shells

namespace Shells

/-! ### Reassembly -/

variable {j : ℕ} {F G : Pt → 𝓒} {M : ℝ}

def Accept (j : ℕ) (F : Pt → 𝓒) (M : ℝ) : Prop :=
  Gain j (receive lagI F) M

theorem Accept.congr (hf : Accept j F M) (h : EqOn F G rect) : Accept j G M :=
  Gain.congr hf (receive_congr h)

theorem Accept.add (hf : Accept j F M) (hg : Accept j G M) :
    Accept j (fun p => F p + G p) M := by
  rw [Accept, receive_add]
  exact Gain.add hf hg

theorem Accept.zero (hm : 0 ≤ M) (h : EqOn F (fun _ => 0) rect) :
    Accept j F M := by
  refine Gain.congr (Gain.zero hm) (fun x hx => ?_)
  rw [receive_congr h hx, receive, CMeasure.intC_zero]

theorem telescope {w : ℕ → Pt → 𝓡} (hm : 0 ≤ M)
    (h0 : ∀ p ∈ rect, F p ≠ 0 → w 0 p = 0)
    (h : ∀ n, Accept j (fun p => (w (n + 1) p - w n p) • F p) M)
    (n) : Accept j (fun p => w n p • F p) M := by
  induction n with
  | zero =>
    refine Accept.zero hm (fun p hp => ?_)
    by_cases e : F p = 0
    · rw [e, smul_zero]
    rw [h0 p hp e, zero_smul]
  | succ n ih =>
    exact ((h n).add ih).congr fun p _ => by simp only [sub_smul, sub_add_cancel]

variable {k : Data} {f : Surf → 𝓒}

/-- Telescope spin shells within each lag shell, and lag shells
 up to an arbitrary depth. -/
theorem phase_gain (single : Single) (hk : k.Good j) (hf : Plus f M) (hv : Vanishes f) (n) :
    Accept j (fun p => L n p • full k f p) (Real.exp (-0.02) * M) := by
  have hm := mul_nonneg (Real.exp_pos (-0.02)).le hf.nonneg
  refine telescope hm ?_ (fun i => ?_) n
  · intro p hp h
    have hne := (smul_ne_zero_iff.mp h).2
    obtain ⟨hr, -⟩ := Data.support_integrand hv hp hne
    refine off (lag_pos _) ?_
    simp only [lagR, radius, pow_zero, div_one]
    by_contra! hd
    have ht := retarded_start hr.1 hd.le (hk.geom.vel hr).1
    rw [Data.integrand, hv (k.input p) hr.2.1 (.inl ht.le), mul_zero] at hne
    exact hne rfl
  · let g p := (L (i + 1) p - L i p) • full k f p
    obtain ⟨N, hN⟩ := S_one k.toGeometry
    refine (telescope (F := g) (w := S k.toGeometry) hm ?_ ?_ N).congr
      (fun p _ => by simp only [g, hN, one_smul])
    · intro p hp h
      obtain ⟨hr, ha, -⟩ := Data.support_integrand hv hp
        (smul_ne_zero_iff.mp (smul_ne_zero_iff.mp h).2).2
      obtain ⟨_, hl, -⟩ := hk.bound p hr ha
      exact S_zero hl
    · intro m
      refine Accept.congr (F := (summand k i m).integrand f) (single (piece hk i m) hf hv) ?_
      intro p hp
      simp only [integrand, wt, mul_smul, g, full]

/-- The final tiny lag interval: we can afford estimating absolutely. -/
theorem lag_complete (hm : 0 < M)
    (h : ∀ n, Accept j (fun p => L n p • F p) M)
    (hr : RegularOn F rect) {N : ℝ} (hj : ∀ p ∈ rect, JetBound horizontal F p N) :
    Accept j F M := by
  let cost := ‖emissionTimescale‖ * (‖speedPhase.mass‖ * N)
  obtain ⟨n, hn⟩ := radius_small (dMax / 2)
    (show 0 < M / max cost 1 from div_pos hm (lt_max_of_lt_right zero_lt_one))
  let g p := (1 - L n p) • F p
  suffices hg : Accept j g M from
    (hg.add (h n)).congr fun p _ => by simp only [g, sub_smul, one_smul, sub_add_cancel]
  let D : CIvl := ⟨0, 2 * lagR n, mul_nonneg zero_le_two (lag_pos n).le⟩
  have hd : D.hi ≤ dMax := lag_le n
  have r : RegularOn g rect :=
    ((RegularOn.const _).sub ((regular_L n).mono (subset_univ _))).smul hr
  have e : EqOn (receive lagI g) (receive D g) ySlab.dom :=
    receive_shorten r.ni rfl hd (fun p _ hp => by
      simp only [g, L, on_high (lag_pos n) hp, sub_self, zero_smul])
  have jg (p) (hp : p ∈ rect) : JetBound horizontal g p N :=
    (((JetBound.const _).sub (jet_L_raw n p)).smul (hj p hp)).mono (by simp)
  obtain ⟨hf, hjet⟩ := receive_field (D := D) r jg ((Icc_subset_Icc le_rfl hd).trans Icc_lag)
  refine (Gain.crude hf hjet ?_).congr e.symm
  have hl : ‖D.len‖ = ‖lagR n‖ := by
    change ‖2 * lagR n - 0‖ = _
    rw [sub_zero, norm_mul, norm_ofNat_col, one_mul]
  rw [rawVol, CMeasure.mass_prod, D.mass_vol, norm_mul, hl, mul_assoc, mul_left_comm]
  exact (mul_le_mul_of_nonneg_left (le_max_left cost 1) (norm_nonneg _)).trans
    ((le_div_iff₀ (lt_max_of_lt_right zero_lt_one)).mp hn.le)

theorem full_gain (single : Single)
    (hk : k.Good j) (hf : Plus f M) (hv : Vanishes f) :
    Accept j (full k f) (Real.exp (-0.02) * M) := by
  rcases hf.nonneg.eq_or_lt with hm | hm
  · subst M
    refine Accept.zero (by simp) (fun p hp => ?_)
    by_contra h
    have hne := (smul_ne_zero_iff.mp h).2
    obtain ⟨hr, -⟩ := Data.support_integrand hv hp hne
    have inp := Data.input_mem hk.geom hr
    have e : f (k.input p) = 0 := inp.1.elim
      (fun ht => norm_le_zero_iff.mp (hf.value ⟨⟨ht, trivial⟩, inp.2⟩))
      (fun ht => hv _ inp.2 (.inl ht.le))
    rw [Data.integrand, e, mul_zero] at hne
    exact hne rfl
  · obtain ⟨N, hN⟩ := hk.jet_raw hf.toFieldOn hv
    have r := Data.reg_integrand hk.geom hk.reg hf.toFieldOn hv
    exact lag_complete (mul_pos (Real.exp_pos _) hm) (phase_gain single hk hf hv)
      (reg_phase_pull.smul r) (fun p hp =>
        ((jet_phase p).mono_set (horizontal_crop _)).smul
          ((hN p hp).mono_set (horizontal_raw _)))

end Shells

/-- Reduction of the moment estimate to one window. -/
public theorem estimate (single : Single)
    {k : Data} {j} {f : Surf → 𝓒} {M} (hk : k.Good j) (hf : Plus f M)
    (hv : Vanishes f) (hp : k.periodic f) :
    Gain j (k.moment f) (Real.exp (-0.02) * M) :=
  Gain.congr (Shells.full_gain single hk hf hv)
    (Shells.full_eq (Data.reg_integrand hk.geom hk.reg hf.toFieldOn hv).ni hp)

end HarmonicTransfer.BroadInversion.Ray

end

end OAI.MathematicalPhysics.NavierStokes
