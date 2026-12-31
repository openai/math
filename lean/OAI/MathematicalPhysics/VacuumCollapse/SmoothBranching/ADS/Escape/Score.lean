module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.CommonEmptySlab
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Action.Fiber
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Years.PastRate

/-!
# Classical bootstrap

For the discrepancy fields on the actual slab (including the artificial past).
Compare ADS.

The Sobolev part of our bootstrap allows a larger bound, and we test that bound
with the same formula until the end. We also bootstrap pointwise control.
Both bounds are packaged as a single `score`, for use in degree arguments.
`score_le_iff` expresses the individual tests; `continuous_score` gives
continuity in a parameter, from joint continuity of derivatives (in spacetime only)
on the moving slab.

The discrepancy `v` here is physical, before taper or other changes,
given as a function of ESU coordinates which we think of as smooth on the closed
physical slab.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Escape

set_option autoImplicit false
@[expose] public section
noncomputable section
open Set MeasureTheory

section Auxiliary

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]

theorem continuous_sSup {f : X → Y → ℝ} {K : Set Y}
    (hK : IsCompact K) (hf : ContinuousOn (fun p : X × Y => f p.1 p.2) (univ ×ˢ K)) :
    Continuous fun x => sSup (f x '' K) := by
  have hc : Continuous (fun p : X × K => f p.1 p.2) :=
    hf.comp_continuous (continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd))
      fun p => ⟨trivial, p.2.2⟩
  have := isCompact_iff_compactSpace.mp hK
  simp_rw [image_eq_range, ← image_univ]
  exact isCompact_univ.continuous_sSup hc

variable [MeasurableSpace Y] [OpensMeasurableSpace Y] [SecondCountableTopology Y]
variable {F : Type*} [NormedAddCommGroup F]

theorem continuous_lpNorm {f : X → Y → F} {μ : Measure Y}
    [IsFiniteMeasureOnCompacts μ] {K : Set Y}
    (hc : IsCompact K) (hm : MeasurableSet K)
    (hf : ContinuousOn (fun p : X × Y => f p.1 p.2) (univ ×ˢ K)) :
    Continuous fun x => lpNorm (f x) 2 (μ.restrict K) := by
  have : IsFiniteMeasure (μ.restrict K) := ⟨by rw [Measure.restrict_apply_univ]; exact hc.measure_lt_top⟩
  have hfix (x) : ContinuousOn (f x) K := hf.comp
    (continuous_const.prodMk continuous_id).continuousOn (fun _ h => ⟨trivial, h⟩)
  have hp (x) : MemLp (f x) 2 (μ.restrict K) := by
    obtain ⟨C, hC⟩ := hc.bddAbove_image (hfix x).norm
    exact .of_bound ((hfix x).aestronglyMeasurable hm) C
      ((ae_restrict_mem hm).mono fun y hy => hC ⟨y, hy, rfl⟩)
  apply continuous_iff_continuousAt.mpr
  intro x
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  let d t := sSup ((fun y => ‖f t y - f x y‖) '' K)
  have hd : Continuous d :=
    continuous_sSup hc (hf.sub ((hfix x).comp continuous_snd.continuousOn fun _ h => h.2)).norm
  have hx : d x = 0 := by
    rcases eq_empty_or_nonempty K with rfl | hK
    · simp [d]
    · simp [d, hK]
  apply squeeze_zero (fun _ => norm_nonneg _) (g := fun t => lpNorm (fun _ => d t) 2 (μ.restrict K))
  · intro t
    apply le_trans (b := lpNorm (f t - f x) 2 (μ.restrict K))
    · exact Real.norm_eq_abs _ ▸ abs_sub_le_iff.mpr
        ⟨sub_le_iff_le_add'.mpr (lpNorm_le_lpNorm_add_lpNorm_sub' (hp x) (by norm_num)),
          sub_le_iff_le_add'.mpr (lpNorm_le_lpNorm_add_lpNorm_sub (hp t) (by norm_num))⟩
    rw [← toReal_eLpNorm, ← toReal_eLpNorm]
    apply ENNReal.toReal_mono (memLp_const _).eLpNorm_ne_top
    exact eLpNorm_mono_ae_real ((hp t).sub (hp x)).aestronglyMeasurable ((ae_restrict_mem hm).mono fun y hy =>
      le_csSup (hc.bddAbove_image ((hfix t).sub (hfix x)).norm) ⟨y, hy, rfl⟩)
  · simp_rw [lpNorm_const' (by norm_num : (2 : ENNReal) ≠ 0) (by simp)]
    exact (hd.norm.tendsto x).mul_const _ |>.mono_right (by rw [hx, norm_zero, zero_mul])

end Auxiliary

/-- A window centered at `t`. -/
def box (t : ℝ) := Icc (t - 1/2) (t + 1/2)

/-- Admissible centers in the interval `[l, r]`. -/
def centers (l r : ℝ) := Icc (l + 1/2) (r - 1/2)

lemma box_sub {l r t : ℝ} (ht : t ∈ centers l r) : box t ⊆ Icc l r := by
  intro s hs
  rcases ht with ⟨_, _⟩
  rcases hs with ⟨_, _⟩
  constructor <;> linarith

private lemma compact_half : IsCompact {q : S3 | 0 ≤ S3.z q} :=
  (isClosed_le continuous_const (show Continuous S3.z from
    (continuous_apply _).comp continuous_subtype_val)).isCompact

private lemma compact (a b : ℝ) : IsCompact (iSlab (Icc a b)) :=
  isCompact_Icc.prod compact_half

private lemma inhabitedSlab {a b : ℝ} (hab : a ≤ b) : (iSlab (Icc a b)).Nonempty :=
  ⟨(a, 1), ⟨le_rfl, hab⟩, show (0:ℝ) ≤ 1 from zero_le_one⟩

private lemma shift_preimage (t) :
    ESU.shift t ⁻¹' iSlab (box t) = iSlab (box 0) := by
  ext p
  refine and_congr ?_ Iff.rfl
  change t - 1/2 ≤ p.1 + t ∧ p.1 + t ≤ t + 1/2 ↔ 0 - 1/2 ≤ p.1 ∧ p.1 ≤ 0 + 1/2
  constructor <;> rintro ⟨a, b⟩ <;> constructor <;> linarith

private lemma shift_preserves (t) :
    MeasurePreserving (ESU.shift t) (iSlabVol (box 0)) (iSlabVol (box t)) := by
  unfold iSlabVol
  rw [← shift_preimage t]
  have m : MeasurePreserving (ESU.shift t) volESU volESU :=
    (measurePreserving_add_right _ _).prod (.id _)
  exact m.restrict_preimage (compact _ _).isClosed.measurableSet

section Moving

variable {X F : Type*} [TopologicalSpace X] [NormedAddCommGroup F]

theorem continuous_lpNorm_iSlabVol {f : X → ESU → F} {t : X → ℝ}
    (ht : Continuous t)
    (hf : ContinuousOn (fun p : X × ESU => f p.1 p.2)
      {p | p.2 ∈ iSlab (box (t p.1))}) :
    Continuous fun x => lpNorm (f x) 2 (iSlabVol (box (t x))) := by
  let c x := ESU.shift (t x)
  have hc : Continuous fun p : X × ESU => c p.1 p.2 :=
    (continuous_snd.fst.add (ht.comp continuous_fst)).prodMk continuous_snd.snd
  have hm (s) : MeasurableSet (iSlab (box s)) := (compact _ _).isClosed.measurableSet
  have hfc : ContinuousOn (fun p : X × ESU => f p.1 (c p.1 p.2))
      (univ ×ˢ iSlab (box 0)) :=
    hf.comp (continuous_fst.prodMk hc).continuousOn fun p hp =>
      show p.2 ∈ ESU.shift (t p.1) ⁻¹' _ by rw [shift_preimage]; exact hp.2
  have h : Continuous fun x => lpNorm (f x ∘ c x) 2 (iSlabVol (box 0)) :=
    continuous_lpNorm (compact _ _) (hm _) hfc
  refine h.congr fun x => ?_
  have hf' : AEStronglyMeasurable (f x) (iSlabVol (box (t x))) :=
    (hf.comp (continuous_const.prodMk continuous_id).continuousOn (fun _ hy => hy))
      |>.aestronglyMeasurable (hm (t x))
  have hp : MeasurePreserving (c x) _ _ := shift_preserves (t x)
  rw [← toReal_eLpNorm, ← toReal_eLpNorm,
    eLpNorm_comp_measurePreserving hf' hp]

variable [NormedSpace ℝ F]

theorem continuous_dNorm_iSlabVol {f : X → ESU → F} {t : X → ℝ} {k : ℕ}
    (ht : Continuous t)
    (hf : ∀ w : List (Fin 4), w.length ≤ k →
      ContinuousOn (fun p : X × ESU => Ederivs w (f p.1) p.2)
        {p | p.2 ∈ iSlab (box (t p.1))}) :
    Continuous fun x => dNorm k (iSlabVol (box (t x))) (f x) :=
  continuous_finsetSum _ fun w hw => continuous_lpNorm_iSlabVol ht (hf w (mem_frameWords.mp hw))

end Moving

section Max

variable {X Y Z : Type*} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]

private lemma continuous_max {s : X → Set Y} {f : X → Y → ℝ}
    {g : X → Z → Y} {K : Set Z} (hK : IsCompact K)
    (hg : Continuous (fun p : X × Z => g p.1 p.2))
    (him : ∀ x, g x '' K = s x)
    (hf : ContinuousOn (fun p : X × Y => f p.1 p.2) {p | p.2 ∈ s p.1}) :
    Continuous fun x => sSup (f x '' s x) := by
  simp_rw [← him, image_image]
  refine continuous_sSup hK (hf.comp' ((continuous_fst.prodMk hg).continuousOn) ?_)
  exact fun p hp => show g p.1 p.2 ∈ s p.1 from him p.1 ▸ mem_image_of_mem (g p.1) hp.2

theorem continuous_max_Icc {a b : X → ℝ} {f : X → ℝ → ℝ}
    (ha : Continuous a) (hb : Continuous b) (hab : ∀ x, a x ≤ b x)
    (hf : ContinuousOn (fun p : X × ℝ => f p.1 p.2)
      {p | p.2 ∈ Icc (a p.1) (b p.1)}) :
    Continuous fun x => sSup (f x '' Icc (a x) (b x)) := by
  refine continuous_max (g := fun x z => AffineMap.lineMap (a x) (b x) z)
    (K := Icc (0:ℝ) 1) isCompact_Icc ?_ (fun x => ?_) hf
  · simp_rw [AffineMap.lineMap_apply_module]
    exact ((continuous_const.sub continuous_snd).smul (ha.comp continuous_fst)).add <|
      continuous_snd.smul (hb.comp continuous_fst)
  · rw [← segment_eq_image_lineMap, segment_eq_Icc (hab x)]

theorem continuous_max_iSlab {a b : X → ℝ} {f : X → ESU → ℝ}
    (ha : Continuous a) (hb : Continuous b) (hab : ∀ x, a x ≤ b x)
    (hf : ContinuousOn (fun p : X × ESU => f p.1 p.2)
      {p | p.2 ∈ iSlab (Icc (a p.1) (b p.1))}) :
    Continuous fun x => sSup (f x '' iSlab (Icc (a x) (b x))) := by
  refine continuous_max (g := fun x (p : ESU) => (AffineMap.lineMap (a x) (b x) p.1, p.2))
    (compact 0 1) ?_ (fun x => ?_) hf
  · refine Continuous.prodMk ?_ continuous_snd.snd
    simp_rw [AffineMap.lineMap_apply_module]
    exact ((continuous_const.sub continuous_snd.fst).smul (ha.comp continuous_fst)).add <|
      continuous_snd.fst.smul (hb.comp continuous_fst)
  · rw [← segment_eq_Icc (hab x), segment_eq_image_lineMap]
    ext ⟨t, q⟩
    constructor
    · rintro ⟨p, ⟨ht, hq⟩, he⟩
      rw [← he]
      exact ⟨⟨p.1, ht, rfl⟩, hq⟩
    · rintro ⟨⟨u, hu, rfl⟩, hq⟩
      exact ⟨(u, q), ⟨hu, hq⟩, rfl⟩

end Max

/-! ## Bootstrap test -/

open Years
open scoped FastInstances FastInstances.Normed
variable [Request] [Design] [Moment]

def times [Horizon] := centers (-L) (tT + 2*L)

def priceD [Tempo] [Horizon] (t : ℝ) := mu t * P t ^ (D + 100)

lemma priceD_pos [Tempo] [Horizon] (t : ℝ) : 0 < priceD t :=
  mul_pos (mu_pos _) (pow_pos (P_pos _) _)

private lemma long_enough {t : ℝ} (ht : 0 < t) : -L + 1/2 ≤ t + 2*L - 1/2 := by
  have : 1 ≤ L := Real.one_le_rpow_of_pos_of_le_one_of_nonpos d_pos d_lt_one.le (by norm_num)
  linarith

def sobTest [Tempo] [Horizon] (v : ESU → Action.State) (t : ℝ) :=
  dNorm D (iSlabVol (box t)) v / priceD t

def pointTest [Tempo] [Horizon] (v : ESU → Action.State) (p : ESU) :=
  (‖(v p).vals.a‖ + ‖v p‖ / P p.1) / (N ^ (-kap))

def score [Tempo] [Horizon] (v : ESU → Action.State) :=
  max (sSup (sobTest v '' times)) (sSup (pointTest v '' iSlab history))

variable [Tempo]

section Param

variable {X : Type*} [TopologicalSpace X] {v : X → ESU → Action.State} {horizon : X → Horizon}
variable (hc : Continuous fun x => (horizon x).tT)
variable (hr : ∀ x, letI := horizon x; Room)
variable (hv : ∀ w : List (Fin 4), w.length ≤ D →
  ContinuousOn (fun p : X × ESU => Ederivs w (v p.1) p.2)
    {p | letI := horizon p.1; p.2 ∈ iSlab history})

include hc hr hv

theorem continuousOn_sobTest :
    ContinuousOn (fun p : X × ℝ => letI := horizon p.1; sobTest (v p.1) p.2)
       {p | letI := horizon p.1; p.2 ∈ times} := by
  apply ContinuousOn.div _ _ (fun p _ => (by let := horizon p.1; exact (priceD_pos _).ne'))
  · rw [continuousOn_iff_continuous_domRestrict]
    refine continuous_dNorm_iSlabVol continuous_subtype_val.snd ?_
    intro w hw
    refine (hv w hw).comp' ((continuous_fst.subtype_val.fst.prodMk continuous_snd).continuousOn) ?_
    intro p hp
    exact ⟨box_sub p.1.2 hp.1, hp.2⟩
  · intro p _
    let := horizon p.1
    have c : Continuous (fun q : X × ℝ => ((horizon q.1).tT, q.2)) :=
      (hc.comp continuous_fst).prodMk continuous_snd
    have r := hr p.1
    exact (((Room.mu_cd r p.2).continuousAt.mul
      ((Room.P_cd r p.2).continuousAt.pow (D + 100))).comp (x := p) c.continuousAt).continuousWithinAt

theorem continuousOn_pointTest :
    ContinuousOn (fun p : X × ESU => letI := horizon p.1; pointTest (v p.1) p.2)
       {p | letI := horizon p.1; p.2 ∈ iSlab history} := by
  have h := hv [] (Nat.zero_le _)
  have pr : Continuous fun s : Action.State => s.vals.a :=
    continuous_fst.comp continuous_fst
  refine ContinuousOn.div_const (ContinuousOn.add
    ((pr.comp_continuousOn h).norm)
    (ContinuousOn.div h.norm ?_ fun p _ => ?_)) _
  · intro p _
    let := horizon p.1
    have c : Continuous (fun q : X × ESU => ((horizon q.1).tT, q.2.1)) :=
      (hc.comp continuous_fst).prodMk continuous_snd.fst
    exact ((Room.P_cd (hr p.1) p.2.1).continuousAt.comp (x := p) c.continuousAt).continuousWithinAt
  · let := horizon p.1
    exact (P_pos _).ne'

theorem continuous_score : Continuous fun x => letI := horizon x; score (v x) := by
  refine Continuous.max ?_ ?_
  · exact continuous_max_Icc continuous_const
      ((hc.add continuous_const).sub continuous_const)
      (fun x => long_enough (hr x).1) (continuousOn_sobTest hc hr hv)
  · exact continuous_max_iSlab continuous_const (hc.add continuous_const)
      (fun x => by linarith only [long_enough (hr x).1]) (continuousOn_pointTest hc hr hv)

end Param

omit [Request] [Design] [Moment] [Tempo] in
private theorem curryLeft {X : Type*} [TopologicalSpace X] {s : Set X} {g : X → ℝ}
    (h : ContinuousOn (fun p : Unit × X => g p.2) {p | p.2 ∈ s}) : ContinuousOn g s :=
  h.comp' ((continuous_const (y := ())).prodMk continuous_id).continuousOn fun _ hp => hp

variable [hz : Horizon]

theorem score_le_iff (r : ℝ) {v : ESU → Action.State}
    (room : Room)
    (hv : ∀ w : List (Fin 4), w.length ≤ D → ContinuousOn (Ederivs w v) (iSlab history)) :
    score v ≤ r ↔
      (∀ t ∈ times, dNorm D (iSlabVol (box t)) v ≤ r * priceD t) ∧
      (∀ p ∈ iSlab history, ‖(v p).vals.a‖ + ‖v p‖/P p.1 ≤ r * N^(-kap)) := by
  have hv' : ∀ w : List (Fin 4), w.length ≤ D →
      ContinuousOn (fun p : Unit × ESU => Ederivs w v p.2)
        {p | p.2 ∈ iSlab history} :=
    fun w hw => (hv w hw).comp' continuous_snd.continuousOn fun _ h => h
  have cs : ContinuousOn (sobTest v) times :=
    curryLeft (continuousOn_sobTest (v := fun _ => v) (horizon := fun _ => hz)
      continuous_const (fun _ => room) hv')
  have cp : ContinuousOn (pointTest v) (iSlab history) :=
    curryLeft (continuousOn_pointTest (v := fun _ => v) (horizon := fun _ => hz)
      continuous_const (fun _ => room) hv')
  have ht : times.Nonempty := nonempty_Icc.mpr (long_enough room.1)
  have hi : (iSlab history).Nonempty := inhabitedSlab (by linarith only [long_enough room.1])
  rw [score, max_le_iff]
  apply and_congr
  · refine (csSup_le_iff (isCompact_Icc.bddAbove_image cs) (ht.image _)).trans ?_
    exact ⟨fun h t ht => (div_le_iff₀ (priceD_pos _)).mp (h (sobTest v t) ⟨t, ht, rfl⟩),
      fun h _ ⟨t, ht, eq⟩ => eq ▸ ((div_le_iff₀ (priceD_pos _)).mpr (h t ht))⟩
  · have e := Real.rpow_pos_of_pos N_pos (-kap)
    refine (csSup_le_iff ((compact ..).bddAbove_image cp) (hi.image _)).trans ?_
    exact ⟨fun h p hp => (div_le_iff₀ e).mp (h (pointTest v p) ⟨p, hp, rfl⟩),
      fun h _ ⟨p, hp, eq⟩ => eq ▸ ((div_le_iff₀ e).mpr (h p hp))⟩

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Escape
