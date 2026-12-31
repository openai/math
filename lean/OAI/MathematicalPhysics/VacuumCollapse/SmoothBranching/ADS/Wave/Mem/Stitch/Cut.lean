module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.Mem.AFWeave
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Pack.APIAF
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.Mem.Stitch.Zipper

/-!
# Cutting into patches

ADS hmem interaction calculus ("small mixing", collinear bound,
and exclusion rules). Global reduction to local patches.

* `thread` is a narrow taper and `tent` a broad taper.
* `Window`, obtained by `Spool.window`, expands
  a packet by center angle using these tapers (`stripN`, `stripB`).
* `one_patch`, `two_patch`: expansion when an interaction enforces
  localization. Uses `BoxCore`; we also build these laws here for
  kernels of interest, using upstream contracts.
* For the small-mixing sector (and through) (`fine`), two-center
  formula `fine_cell`: narrow ket and broad bra at each center.
  Localization also requires frequencies to nearly agree.
* For large (`coarse`), on at most two lines, `coarse_same`
  requires all on one line; one-center formula `coarse_cell`.
* As an easy first consequence, `Spool.split`: when first-pair
  frequencies have a gap and not all on the same line, zero.

`Rack` is for carrying along common hypotheses in the patch
calculation; instance projections are `Stitch` scope only.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.Mem.Stitch

set_option autoImplicit false

@[expose] public section

noncomputable section

section

open ZoomCalc Pack
open scoped ComplexConjugate

variable [Zoom]

/-! ## Tapers -/

def thread : Taper := coeff (cap 0)

/-- A broader cutoff, at valuation `-w`. -/
def tent (w : ℝ) : Taper := broaden (mon (-w)) thread

variable {p r m w : ℝ} {ℓ : K}

private theorem cardK : Nat.card (Cart.Index K) = 1 :=
  (Nat.card_unique : Nat.card Unit = 1)

private theorem cap_zero_band [ElemTheory] : Band 0 (cap 0) := by
  simpa only [neg_zero] using cap_band 0

theorem thread_price [FourierTheory] (ξ : K) : Price 0 (thread ξ) := by
  have h := price_fourierZ (cap_lifts 0) (fun _ h => cap_support h) (cap_price 0) ξ
  rw [mul_zero, add_zero] at h
  unfold thread coeff fourierScale
  rw [cardK, pow_one]
  zprice +sign [h, K.pi_pos]

section

variable [ElemTheory] [FourierTheory]

theorem thread_band : Band 0 thread :=
  cap_zero_band.fourierZ.const_smul (fourierScale K : KC)

theorem thread_support {ξ : K} (h : thread ξ ≠ 0) : Price 0 ξ := by
  simpa only [neg_zero] using thread_band.support ξ h

theorem thread_test {x : K} (hx : High 0 x) :
    (∫ᶻ t, thread t * KC.phase (x*t)) = 1 := by
  have h := congrFun cap_zero_band.softZ.fourierInvZ_fourierZ x
  rw [fourierInvZ_apply, cap_one hx, KC.smul_def, ← integralZ_const_mul_c] at h
  refine (integralZ_congr' ?_).trans h
  intro t _
  rw [pairZ_k, smul_eq_mul, thread, coeff]
  ac_rfl

theorem thread_mass : integralZ volumeZ thread = 1 := by
  simpa only [zero_mul, KC.phase_zero, mul_one] using thread_test (x := 0) (by zprice [])

variable [IntegrationTheory]

theorem tent_one (hw : 0 < w) {t : K} (ht : High (-w) t) : tent w t = 1 := by
  have hh : IntegrableZ (fun u => thread (u+t)) volumeZ :=
    ((thread_band.mono hw.le hw.le).translate ht.price).softZ.integrableZ
  calc
    _ = ∫ᶻ u, thread (t-u) := by
      exact (volume_tin (p := -w) ((LiftsOn.sub (.const _) .id).post thread_band.lifts)
        (fun u h => tin_mem (by zprice [thread_support h, ht, hw]))).symm
    _ = ∫ᶻ u, thread (u+t) := by
      simpa only [neg_one_smul, abs_neg, abs_one, one_pow, one_smul,
        sub_eq_add_neg, add_comm t] using volumeZ_scale hh (c := -1) (by simp)
    _ = _ := (volumeZ_translate _ thread_band.softZ.integrableZ).trans thread_mass

variable [GenericTheory]

theorem tent_band (hw : 0 ≤ w) : Band w (tent w) := by
  change Band w (fun t => ∫ᶻ u, thread (t-u) ∂(tin (-w)))
  apply phaseBand_integralZ
  · intro u hu
    simpa only [sub_eq_add_neg] using
      (thread_band.mono hw hw).translate (tin_price hu).neg
  · exact (LiftsOn.sub (.snd .id) (.fst .id)).post thread_band.lifts
  · exact ⟨_, MeasureZ.Finite.compact_set, subset_rfl, fun _ _ _ hx _ => hx⟩

theorem tent_price (w : ℝ) (t : K) : Price (-w) (tent w t) := by
  rw [← add_zero (-w)]
  exact price_integralZ_finite (μ := tin (-w)) (by rw [tin, boxZ_mass_k]; zprice [])
    ((LiftsOn.sub (.const _) .id).post thread_band.lifts) (fun _ _ => thread_price _)

end

/-! ## Circle reduction -/

def fan (ℓ : K) : K := 2*K.pi/ℓ

section
variable [IntegrationTheory] {f : Taper}

theorem box_narrow {b B : K} (hb : 0 < b) (hB : b ≤ B)
    (hf : Lifts f) (hp : ∀ x, |x| ≤ B → f x ≠ 0 → |x| < b) :
    integralZ (boxZ (-B) B) f = integralZ (boxZ (-b) b) f := by
  rw [← boxZ_add_k (b := -b) (hf.restrict _), ← boxZ_add_k (a := -b) (b := b) (hf.restrict _)]
  have h : integralZ (boxZ (-B) (-b)) f = 0 := by
    refine (integralZ_congr' ?_).trans (integralZ_zero _)
    rw [boxZ_set_k, Set.uIcc_of_le (neg_le_neg hB)]
    rintro x ⟨hx,hy⟩
    by_contra h
    exact not_lt.mpr hy (abs_lt.mp (hp x
      (abs_le.mpr ⟨hx,hy.trans (((neg_neg_of_pos hb).trans hb).le.trans hB)⟩) h)).1
  rw [h, zero_add, add_eq_left]
  refine (integralZ_congr' ?_).trans (integralZ_zero _)
  rw [boxZ_set_k, Set.uIcc_of_le hB]
  rintro x ⟨hx,hy⟩
  by_contra h
  exact not_lt.mpr hx (abs_lt.mp (hp x (by rwa [abs_of_pos (hb.trans_le hx)]) h)).2

theorem circle_mid (hf : Lifts f) (hp : PeriodicAngle f) (α : K) :
    (2*K.pi) • integralZ circleZ f = ∫ᶻ x in (-K.pi)..K.pi, f (α+x) := by
  rw [← circleZ_translate' α hp hf, ← boxZ_turn (-K.pi) (hp.translate' α)
    ((LiftsOn.add (.const α) .id).post hf)]
  rw [two_mul, neg_add_cancel_left]

theorem circle_patch (hℓ : 0 < ℓ) {b : K} (hb : 0 < b) (hB : ℓ*b ≤ K.pi)
    (hf : Lifts f) (hp : PeriodicAngle f) (α : K)
    (hs : ∀ ψ, f ψ ≠ 0 → |wrapAngle (ψ-α)| < ℓ*b) :
    fan ℓ • integralZ circleZ f = ∫ᶻ x in (-b)..b, f (α+ℓ*x) := by
  rw [fan, div_eq_inv_mul, mul_smul, inv_smul_eq_iff₀ hℓ.ne', circle_mid hf hp α]
  have hl := (LiftsOn.add (U := Set.univ) (.const α) .id).post hf
  rw [box_narrow (mul_pos hℓ hb) hB hl]
  · simpa only [cardK, pow_one, smul_eq_mul, mul_neg] using
      (boxZ_scale (a := -b) (b := b) (c := ℓ) (hl.restrict _)).symm
  · intro x hx hn
    simpa only [add_sub_cancel_left, abs_wrapAngle_eq hx] using hs _ hn

end

/-! ## Real-linear probes -/

variable {X R : Type} [Reps X R] {U : Set X}
    {a b c d : Rad} {u : X → Rad} {A : Form}

theorem rband_smul (ha : RadBand p a) (c : KC) : RadBand p (c • a) where
  band := ha.band.const_smul c
  helic θ z j := by
    simp only [Pi.smul_apply, smul_eq_mul, ha.helic θ z j]
    exact mul_left_comm ..
  annular z h := ha.annular z (by
    intro e
    exact h (by rw [Pi.smul_apply, e, smul_zero]))

theorem nice_smul (ha : RadNice a) (c : KC) : RadNice (c • a) :=
  (rband_smul ha.choose_spec c).nice

theorem Gang.smul (hu : Gang u U) {f : X → KC} (hf : LiftsOn f U) :
    Gang (fun x => f x • u x) U where
  lifts := (hf.comp (.fst .id) (fun _ hx => hx.1)).csmul hu.lifts
  band := ⟨_, fun _ hx => rband_smul (hu.band.choose_spec _ hx) _⟩

theorem Gang.comp {Y S : Type} [Reps Y S] {V : Set Y}
    (hu : Gang u U) {f : Y → X} (hf : LiftsOn f V) (hm : Set.MapsTo f V U) :
    Gang (fun y => u (f y)) V where
  lifts := hu.lifts.comp
    ((hf.comp (.fst .id) (fun _ hy => hy.1)).pair (.snd .id))
    (fun _ hy => ⟨hm hy.1, trivial⟩)
  band := ⟨_, fun _ hy => hu.band.choose_spec _ (hm hy)⟩

theorem Gang.spray [IntegrationTheory] [GenericTheory] {μ : MeasureZ X} [μ.Finite]
    (h : Gang u μ.set) (e : ∀ z, a z = ∫ᶻ x, u x z ∂μ) : Spray μ u a := by
  refine ⟨h, ?_, e⟩
  rw [funext e]
  obtain ⟨p, hp⟩ := h.band
  exact ⟨p, {
    band := phaseBand_integralZ (fun x hx => (hp x hx).band) h.lifts
      (.of_compact MeasureZ.Finite.compact_set _ _)
    helic := fun θ z j => by
      dsimp only
      rw [integralZ_apply, integralZ_apply, ← integralZ_const_mul_c]
      exact integralZ_congr' fun x hx => (hp x hx).helic ..
    annular := fun z hz => by
      by_contra h
      apply hz
      refine (integralZ_congr' ?_).trans (integralZ_zero _)
      intro x hx
      by_contra hn
      exact h ((hp x hx).annular z hn)
  }⟩

/-- A scalar test on radiation, with regularity and real-linearity
properties needed here. -/
structure Probe (q : Rad → KC) : Prop where
  smul {a : Rad} : RadNice a → ∀ c : K, q (c • a) = c • q a
  read {X R : Type} [Reps X R] {μ : MeasureZ X} [μ.Finite] {u : X → Rad} {a : Rad} :
    Spray μ u a → q a = ∫ᶻ x, q (u x) ∂μ
  lifts {X R : Type} [Reps X R] {U : Set X} {u : X → Rad} :
    Gang u U → LiftsOn (fun x => q (u x)) U

section

variable [IntegrationTheory] [GenericTheory] [KIPTheory] (g : BoxCore A)
include g

theorem probe1 (hb : RadNice b) (hc : RadNice c) (hd : RadNice d) :
    Probe (fun x => A x b c d) where
  smul := (g.fst hb hc hd).smulK
  read h := h.one g hb hc hd
  lifts h := lifts_form g h (.const hb) (.const hc) (.const hd)

theorem probe2 (ha : RadNice a) (hc : RadNice c) (hd : RadNice d) :
    Probe (fun x => A a x c d) where
  smul := (g.snd ha hc hd).smulK
  read h := h.two g ha hc hd
  lifts h := lifts_form g (.const ha) h (.const hc) (.const hd)

theorem probe3 (ha : RadNice a) (hb : RadNice b) (hd : RadNice d) :
    Probe (fun x => A a b x d) where
  smul := (g.third ha hb hd).smulK
  read h := h.three g ha hb hd
  lifts h := lifts_form g (.const ha) (.const hb) h (.const hd)

theorem probe4 (ha : RadNice a) (hb : RadNice b) (hc : RadNice c) :
    Probe (fun x => A a b c x) where
  smul := (g.fourth ha hb hc).smulK
  read h := h.four g ha hb hc
  lifts h := lifts_form g (.const ha) (.const hb) (.const hc) h

end

/-! ## Widths and windows

For a positive basic cost `m` (ultimately we can let this go to
zero), `tick m i` denotes a cost enlarged by `i` decades. Throughout
the proof we allow very generous slack in all such factors.
Typical hierarchy:

* base `m`, controlling the input,
* tent width cost 22,
* edge width cost 30, for patches including tiles with that taper,
* slide analyticity and frequency variations with costs above 60,
* ample room up to 120 (the loss `floss m` in our final statements).
-/

abbrev tick (m : ℝ) (i : ℕ) : ℝ := 10^i*m

/-- Basic room hypothesis for the weaving proof. -/
structure Spool (r m : ℝ) (ℓ : K) : Prop extends Pitch r m ℓ where
  room : tick m 115 < r
  active : 0 < m

abbrev awning (m : ℝ) := tick m 22

/-- Slot as full radiation. -/
def strip (ℓ : K) (x : Leaf) (k : Taper) (α : K) : Rad :=
  stamp ℓ x.g α • (x.post α).vector ℓ x.hel (x.tile ℓ α k)

/-- Narrow slot -/
abbrev stripN (ℓ : K) (x : Leaf) := strip ℓ x thread

/-- Broad slot -/
abbrev stripB (m : ℝ) (ℓ : K) (x : Leaf) := strip ℓ x (tent (awning m))

variable {x : Leaf} {k : Taper}

theorem strip_single (ℓ : K) (x : Leaf) (k : Taper) (α : K) (z : Sp) :
    strip ℓ x k α z = Pi.single x.hel (x.slot ℓ α k z) := by
  simp only [strip, Post.vector, Leaf.slot, Pi.smul_apply, Pi.single_smul]

theorem strip_periodic (hx : x.Mild r m ℓ) (hℓ : ℓ ≠ 0) (k : Taper) :
    PeriodicAngle (strip ℓ x k) := by
  intro α j hj
  funext z
  rw [strip_single, strip_single, hx.periodic_slot hℓ α hj]

namespace Spool
variable (l : Spool r m ℓ)
include l

theorem enlarge (hp : 0 ≤ p) (hu : p ≤ tick m 100) : Pitch r p ℓ :=
  l.toPitch.move hp (by price [hu,l.room,l.active])

theorem stage [WarpTheory] [DispatchTheory] (hp : 0 ≤ p) (hu : p ≤ tick m 100) :
    Stage r p ℓ :=
  Stage.get (l.enlarge hp hu) (by price [hu,l.room,l.active])

theorem slot [WarpTheory] (hx : x.Mild r m ℓ) (hk : Band p k)
    (hp : m ≤ p) (hu : p ≤ tick m 100) :
    Leaf.SlotLaw p ℓ x k :=
  WarpTheory.slot (l.enlarge (l.nonneg.trans hp) hu)
    (by price [hu,l.room,l.active]) (hx.mono hp) hk

theorem gang [WarpTheory] [DispatchTheory] (hx : x.Mild r m ℓ)
    (hk : Band (awning m) k) (S : Set K) :
    Gang (strip ℓ x k) S := by
  have law := l.slot hx hk (by price [l.active]) (by price [l.active])
  let L := l.stage (p := 100*awning m) (by price [l.active]) (by price [l.active])
  refine ⟨?_, ⟨_, fun α _ =>
    rband_smul (L.band ((hx.post α).mono (by price [l.active])) (law.band_tile α)) _⟩⟩
  refine (lifts_single (law.lifts_slot.restrict _) x.hel).congr (fun v _ => ?_)
  exact (strip_single ..).symm

end Spool

def sweep (ℓ : K) (f : Taper) : KC := fan ℓ • integralZ circleZ f

theorem sweep_congr {f g : Taper} (h : ∀ α, f α = g α) : sweep ℓ f = sweep ℓ g := by
  rw [funext h]

abbrev rangeBox (m : ℝ) := tin (-(awning m))

/-- Localization to patch longitude at cost safely inside the broad taper. -/
def LocalTo (r m : ℝ) (α β : K) : Prop :=
  Price (r - tick m 21) (wrapAngle (β-α))

/-- Window expansion. For fixed `x` one can freely use its narrow
slots (with `stripN`); they integrate to recover either the full
radiation (via `sweep`) or a broad slot at a given center (via
`rangeBox`). -/
structure Window (r m : ℝ) (ℓ : K) (x : Leaf) : Prop where
  narrow (S : Set K) : Gang (stripN ℓ x) S
  broad (S : Set K) : Gang (stripB m ℓ x) S
  packet : RadNice (x.packet ℓ)
  expand {q : Rad → KC} : Probe q →
    q (x.packet ℓ) = sweep ℓ (fun α => q (stripN ℓ x α))
  crop {q : Rad → KC} : Probe q → ∀ α,
    q (stripB m ℓ x α) = ∫ᶻ t, q (stripN ℓ x (α+ℓ*t)) ∂(rangeBox m)
  fill {q : Rad → KC} {α} : Probe q →
    (∀ β, q (stripN ℓ x β) ≠ 0 → LocalTo r m α β) →
    q (x.packet ℓ) = q (stripB m ℓ x α)

section

variable [IntegrationTheory] [GenericTheory] [ElemTheory] [FourierTheory]
    [WarpTheory] [DispatchTheory]

theorem Spool.window (l : Spool r m ℓ) (hx : x.Mild r m ℓ) : Window r m ℓ x := by
  have ha : 0 ≤ awning m := by price [l.active]
  have hk := thread_band.mono ha ha
  have law := l.slot hx hk (by price [l.active]) (by price [l.active])
  have hn := l.gang hx hk
  have full : Spray circleZ (fun α => fan ℓ • stripN ℓ x α) (x.packet ℓ) := by
    have h : Gang (fun α => fan ℓ • stripN ℓ x α) circleZ.set := by
      simpa only [IsScalarTower.algebraMap_smul] using
        (hn circleZ.set).smul (.const (algebraMap K KC (fan ℓ)))
    refine h.spray fun z => ?_
    funext i
    rw [integralZ_apply, x.packet_eq_single]
    simp only [Pi.smul_apply, integralZ_smul, stripN, strip_single]
    obtain rfl | e := eq_or_ne i x.hel
    · simp only [Pi.single_eq_same]
      rw [law.avg, thread_mass, one_mul, smul_smul]
      have : fan ℓ * (ℓ/(2*K.pi)) = 1 :=
        (div_mul_div_cancel₀ l.pos.ne').trans (div_self K.two_pi_pos.ne')
      rw [this, one_smul]
    · simp only [Pi.single_eq_of_ne e, integralZ_zero, smul_zero]
  have expand {q} (hq : Probe q) :
      q (x.packet ℓ) = sweep ℓ (fun α => q (stripN ℓ x α)) := by
    rw [hq.read full, sweep, ← integralZ_smul]
    exact integralZ_congr' fun _ ha => hq.smul ((hn _).nice ha) _
  have crop {q} (hq : Probe q) (α : K) :
      q (stripB m ℓ x α) = ∫ᶻ t, q (stripN ℓ x (α+ℓ*t)) ∂(rangeBox m) := by
    refine hq.read (((hn Set.univ).comp (.add (.const α) (.mul (.const ℓ) .id))
      (Set.mapsTo_univ ..)).spray fun z => ?_)
    funext i
    simp only [integralZ_apply, stripB, strip_single]
    obtain rfl | e := eq_or_ne i x.hel
    · simp only [Pi.single_eq_same]
      exact (law.blur (by zprice []) _ _).symm
    · simp only [Pi.single_eq_of_ne e, integralZ_zero]
  refine ⟨hn, l.gang hx (tent_band ha), full.result, expand, crop, ?_⟩
  intro q α hq hp
  rw [expand hq, crop hq]
  let b := mon (-(awning m))
  have hb : ExactPrice (r - awning m) (ℓ*b) := by unfold b; zprice [l.price]
  refine circle_patch l.pos (mon_pos _) ?_ (hq.lifts (hn _))
    ((strip_periodic hx l.pos.ne' thread).post _) α (fun ψ h => ?_)
  · change ℓ*b ≤ _
    zprice +sign [K.pi_pos, hb, l.active, l.room]
  · have h' : High (r - awning m) (wrapAngle (ψ-α)) :=
      Price.high (hp ψ h) (by price [l.active])
    simpa only [b, abs_of_pos (mul_pos l.pos (mon_pos _))] using h'.abs_lt hb.low

end

/-! ## One- and two-center formulas -/

namespace Window

theorem niceN (h : Window r m ℓ x) (α : K) : RadNice (stripN ℓ x α) :=
  (h.narrow Set.univ).nice trivial

theorem niceB (h : Window r m ℓ x) (α : K) : RadNice (stripB m ℓ x α) :=
  (h.broad Set.univ).nice trivial

variable {q : Rad → KC}

theorem find_full (h : Window r m ℓ x) (hq : Probe q) (hn : q (x.packet ℓ) ≠ 0) :
    ∃ α, q (stripN ℓ x α) ≠ 0 := by
  by_contra! he
  apply hn
  simp only [h.expand hq, sweep, he, integralZ_zero, smul_zero]

theorem find_crop (h : Window r m ℓ x) (hq : Probe q) {α}
    (hn : q (stripB m ℓ x α) ≠ 0) : ∃ β, q (stripN ℓ x β) ≠ 0 := by
  by_contra! he
  apply hn
  simp only [h.crop hq, he, integralZ_zero]

end Window

def cell (A : Form) (ℓ : K) (x y z u : Leaf) : KC :=
  A (x.packet ℓ) (y.packet ℓ) (z.packet ℓ) (u.packet ℓ)

def node (A : Form) (ℓ : K) (x y z u : Leaf) (α β γ δ : K) : KC :=
  A (stripN ℓ x α) (stripN ℓ y β) (stripN ℓ z γ) (stripN ℓ u δ)

section

variable [IntegrationTheory] [GenericTheory] [KIPTheory]
variable {y z h : Leaf}

private theorem find34 (g : BoxCore A) (ha : RadNice a) (hb : RadNice b)
    (hz : Window r m ℓ z) (hh : Window r m ℓ h)
    (hne : A a b (z.packet ℓ) (h.packet ℓ) ≠ 0) :
    ∃ γ δ, A a b (stripN ℓ z γ) (stripN ℓ h δ) ≠ 0 := by
  obtain ⟨γ, hγ⟩ := hz.find_full (probe3 g ha hb hh.packet) hne
  exact ⟨γ, hh.find_full (probe4 g ha hb (hz.niceN γ)) hγ⟩

private theorem fill34 (g : BoxCore A) (ha : RadNice a) (hb : RadNice b)
    (hz : Window r m ℓ z) (hh : Window r m ℓ h) (α β : K)
    (loc : ∀ γ δ, A a b (stripN ℓ z γ) (stripN ℓ h δ) ≠ 0 →
      LocalTo r m α γ ∧ LocalTo r m β δ) :
    A a b (z.packet ℓ) (h.packet ℓ) =
      A a b (stripB m ℓ z α) (stripB m ℓ h β) := by
  refine (hz.fill (probe3 g ha hb hh.packet) ?left).trans
    (hh.fill (probe4 g ha hb (hz.niceB α)) ?right)
  case left =>
    intro γ hγ
    obtain ⟨δ,hδ⟩ := hh.find_full (probe4 g ha hb (hz.niceN γ)) hγ
    exact (loc γ δ hδ).1
  case right =>
    intro δ hδ
    obtain ⟨γ,hγ⟩ := hz.find_crop (probe3 g ha hb (hh.niceN δ)) hδ
    exact (loc γ δ hγ).2

variable (g : BoxCore A)
variable (hx : Window r m ℓ x) (hy : Window r m ℓ y)
    (hz : Window r m ℓ z) (hh : Window r m ℓ h)
include g hx hy hz hh

theorem exists_node (hne : cell A ℓ x y z h ≠ 0) :
    ∃ α β γ δ, node A ℓ x y z h α β γ δ ≠ 0 := by
  obtain ⟨α,hα⟩ := hx.find_full (probe1 g hy.packet hz.packet hh.packet) hne
  obtain ⟨β,hβ⟩ := hy.find_full (probe2 g (hx.niceN α) hz.packet hh.packet) hα
  exact ⟨α,β,find34 g (hx.niceN α) (hy.niceN β) hz hh hβ⟩

theorem two_patch
    (loc : ∀ α β γ δ, node A ℓ x y z h α β γ δ ≠ 0 →
      LocalTo r m α γ ∧ LocalTo r m β δ) :
    cell A ℓ x y z h = sweep ℓ (fun α => sweep ℓ (fun β =>
      A (stripN ℓ x α) (stripN ℓ y β) (stripB m ℓ z α) (stripB m ℓ h β))) :=
  (hx.expand (probe1 g hy.packet hz.packet hh.packet)).trans (sweep_congr fun α =>
    (hy.expand (probe2 g (hx.niceN α) hz.packet hh.packet)).trans (sweep_congr fun β =>
      fill34 g (hx.niceN α) (hy.niceN β) hz hh α β (loc α β)))

theorem one_patch
    (loc : ∀ α β γ δ, node A ℓ x y z h α β γ δ ≠ 0 →
      LocalTo r m α β ∧ LocalTo r m α γ ∧ LocalTo r m α δ) :
    cell A ℓ x y z h = sweep ℓ (fun α =>
      A (stripN ℓ x α) (stripB m ℓ y α) (stripB m ℓ z α) (stripB m ℓ h α)) := by
  refine (hx.expand (probe1 g hy.packet hz.packet hh.packet)).trans (sweep_congr fun α => ?_)
  have ha := hx.niceN α
  refine (hy.fill (probe2 g ha hz.packet hh.packet) ?left).trans
    (fill34 g ha (hy.niceB α) hz hh α α ?right)
  case left =>
    intro β hβ
    obtain ⟨γ,δ,hw⟩ := find34 g ha (hy.niceN β) hz hh hβ
    exact (loc _ _ _ _ hw).1
  case right =>
    intro γ δ hγδ
    obtain ⟨β,hw⟩ := hy.find_crop (probe2 g ha (hz.niceN γ) (hh.niceN δ)) hγδ
    exact (loc _ _ _ _ hw).2

end

/-! ## Form algebra -/

theorem rband_add (ha : RadBand p a) (hb : RadBand p b) : RadBand p (a+b) where
  band := ha.band.add hb.band
  helic θ z j := by
    simp only [Pi.add_apply, ha.helic θ z j, hb.helic θ z j, mul_add]
  annular z h := by
    by_cases e : a z = 0
    · exact hb.annular z (by simpa only [Pi.add_apply, e, zero_add] using h)
    · exact ha.annular z e

theorem nice_add (ha : RadNice a) (hb : RadNice b) : RadNice (a+b) := by
  obtain ⟨p,ha⟩ := ha; obtain ⟨q,hb⟩ := hb
  exact (rband_add (ha.mono (le_max_left p q)) (hb.mono (le_max_right p q))).nice

theorem nice_zero : RadNice 0 :=
  ⟨0, .mk (.zero ..) (fun _ _ _ => (mul_zero _).symm) (fun _ h => (h rfl).elim)⟩

private theorem lin_kip {f : Rad → KC} (a : Rad)
    (he : ∀ x, RadNice x → f x = kip2 a x) : CLinOn RadNice f where
  zero := by rw [he _ nice_zero, kip2_zero_right]
  combo hx hy c d := by
    rw [he _ (nice_add (nice_smul hx _) (nice_smul hy _)), he _ hx, he _ hy,
      kip2_add_right, kip2_smul_right, kip2_smul_right]
    rfl

private theorem anti_kip {f : Rad → KC} (a : Rad)
    (he : ∀ x, RadNice x → f x = kip2 x a) : CAntiOn RadNice f where
  zero := by rw [he _ nice_zero, kip2_zero_left]
  combo hx hy c d := by
    rw [he _ (nice_add (nice_smul hx _) (nice_smul hy _)), he _ hx, he _ hy,
      kip2_add_left, kip2_smul_left, kip2_smul_left]
    rfl

section
variable [KIPTheory] [IntegrationTheory]

/-- Core laws for a matrix element obtained by testing a vector output. -/
private theorem box_order (T : Rad → Rad → Rad → Rad)
    (eqn : ∀ a b c d, A a b c d = kip2 c (T a b d))
    (hs : ∀ {a b c d : Rad}, SoftZ a → SoftZ b → SoftZ c → SoftZ d →
      A a b c d = A b a d c)
    (he : ∀ {a b c d : Rad}, SoftZ a → SoftZ b → SoftZ c → SoftZ d →
      conj (A a b c d) = A c d a b)
    (band : ∀ {p : ℝ}, 0 ≤ p → ∀ {a b d : Rad},
      RadBand p a → RadBand p b → RadBand p d → SoftZ (T a b d))
    (lift : ∀ {X R : Type} [Reps X R] {U : Set X} {a b d : X → Rad} {p : ℝ},
      (∀ x ∈ U, Band p (a x)) → (∀ x ∈ U, Band p (b x)) → (∀ x ∈ U, Band p (d x)) →
      LiftPacket a U → LiftPacket b U → LiftPacket d U →
      LiftPacket (fun x => T (a x) (b x) (d x)) U)
    (arc : ∀ {a b d : K → Rad} {p : ℝ},
      (∀ x ∈ delta, Band p (a x)) → (∀ x ∈ delta, Band p (b x)) →
      (∀ x ∈ delta, Band p (d x)) →
      Arc a → Arc b → Arc d → Arc (fun x => T (a x) (b x) (d x))) :
    BoxCore A := by
  have soft {a b d} (ha : RadNice a) (hb : RadNice b) (hd : RadNice d) :
      SoftZ (T a b d) := by
    obtain ⟨p,ha⟩ := ha; obtain ⟨q,hb⟩ := hb; obtain ⟨s,hd⟩ := hd
    apply band (p := max (max p q) (max s 0))
    · exact le_max_of_le_right (le_max_right _ _)
    · exact ha.mono (le_max_of_le_left (le_max_left _ _))
    · exact hb.mono (le_max_of_le_left (le_max_right _ _))
    · exact hd.mono (le_max_of_le_right (le_max_left _ _))
  have swap {a b c d} (ha : RadNice a) (hb : RadNice b) (hc : RadNice c) (hd : RadNice d) :
      A a b c d = A b a d c :=
    hs ha.ess.softZ hb.ess.softZ hc.ess.softZ hd.ess.softZ
  have adj {a b c d} (ha : RadNice a) (hb : RadNice b) (hc : RadNice c) (hd : RadNice d) :
      conj (A a b c d) = A c d a b :=
    he ha.ess.softZ hb.ess.softZ hc.ess.softZ hd.ess.softZ
  have eq' {a b c d} (ha : RadNice a) (hb : RadNice b) (hc : RadNice c) (hd : RadNice d) :
      A a b c d = kip2 (T c d b) a := by
    rw [← adj hc hd ha hb, eqn, kip2_conj_symm]
  exact {
    swap := swap
    herm := adj
    dual ha hb hd := ⟨_, (soft ha hb hd).lifts, fun _ _ => eqn ..⟩
    fst hb hc hd := lin_kip _ fun _ ha => eq' ha hb hc hd
    snd ha hc hd := lin_kip _ fun _ hb => (swap ha hb hc hd).trans (eq' hb ha hd hc)
    third _ _ _ := anti_kip _ fun _ _ => eqn ..
    fourth ha hb hc := anti_kip _ fun _ hd => (swap ha hb hc hd).trans (eqn ..)
    lifts ha hb hc hd la lb lc ld := by
      simp only [eqn]
      exact liftsOn_kip2
        (lc.mono fun _ h => h.1)
        ((lift (fun x hx => (ha x hx).band) (fun x hx => (hb x hx).band)
          (fun x hx => (hd x hx).band) la lb ld).mono fun _ h => h.1)
        (fun x hx _ ne _ => (hc x hx).band.support _ ne)
    arc ha hb hc hd aa ab ac ad := by
      simp only [eqn]
      exact arc_kip2 ac (arc (fun x hx => (ha x hx).band) (fun x hx => (hb x hx).band)
        (fun x hx => (hd x hx).band) aa ab ad)
        (fun x hx => (hc x hx).band.softZ.integrableZ)
        (fun x hx => (soft (ha x hx).nice (hb x hx).nice (hd x hx).nice).integrableZ)
  }

theorem boxCore_afO [Pack.AFTheory] (L : K) : BoxCore (afO L) :=
  box_order (afOrder L) (fun _ _ _ _ => rfl)
    (fun h j k l => afO_swap h j k l L)
    (fun h j k l => afO_conj h j k l L)
    (fun hp _ _ _ ha hb hd => (afOrder_laws.band hp ha hb hd.band L).softZ)
    (fun ha hb hd => afOrder_laws.lifts ha hb hd (.const L))
    (fun ha hb hd => afOrder_laws.arc ha hb hd (.const L))

theorem boxCore_wide [DispatchTheory] {s : K} (hs : 0 < s) : BoxCore (wide_box s) :=
  let h := DispatchTheory.wideLaws hs
  box_order (wide_order s) (fun _ _ _ _ => rfl)
    (fun a b c d => h.swap a b c d)
    (fun a b c d => h.adj a b c d)
    (fun hp _ _ _ ha hb hd => (h.band hp ha.band hb.band hd.band).softZ)
    (fun _ _ hd a b d => h.lifts a b d hd)
    (fun ha hb hd a b d => h.arc a b d
      (fun x hx => (ha x hx).softZ) (fun x hx => (hb x hx).softZ)
      (fun x hx => (hd x hx).softZ))

end

private theorem sub_CLinOn {f g : Rad → KC} (hf : CLinOn RadNice f) (hg : CLinOn RadNice g) :
    CLinOn RadNice (fun x => f x - g x) where
  zero := by simp only [hf.zero, hg.zero, sub_self]
  combo hx hy c d := by
    simp only [hf.combo hx hy, hg.combo hx hy, smul_sub]
    exact add_sub_add_comm ..

private theorem sub_CAntiOn {f g : Rad → KC} (hf : CAntiOn RadNice f) (hg : CAntiOn RadNice g) :
    CAntiOn RadNice (fun x => f x - g x) where
  zero := by simp only [hf.zero, hg.zero, sub_self]
  combo hx hy c d := by
    simp only [hf.combo hx hy, hg.combo hx hy, smul_sub]
    exact add_sub_add_comm ..

theorem boxCore_sub {B : Form} (g : BoxCore A) (j : BoxCore B) :
    BoxCore (fun a b c d => A a b c d - B a b c d) where
  fst hb hc hd := sub_CLinOn (g.fst hb hc hd) (j.fst hb hc hd)
  snd ha hc hd := sub_CLinOn (g.snd ha hc hd) (j.snd ha hc hd)
  third ha hb hd := sub_CAntiOn (g.third ha hb hd) (j.third ha hb hd)
  fourth ha hb hc := sub_CAntiOn (g.fourth ha hb hc) (j.fourth ha hb hc)
  swap ha hb hc hd := congrArg₂ _ (g.swap ha hb hc hd) (j.swap ha hb hc hd)
  herm ha hb hc hd := by simp only [map_sub, g.herm ha hb hc hd, j.herm ha hb hc hd]
  dual ha hb hd := by
    obtain ⟨v,hv,ev⟩ := g.dual ha hb hd
    obtain ⟨w,hw,ew⟩ := j.dual ha hb hd
    refine ⟨v-w, hv.sub hw, ?_⟩
    intro c hc
    rw [kip2_sub_right, ev _ hc, ew _ hc]
  lifts ha hb hc hd la lb lc ld :=
    (g.lifts ha hb hc hd la lb lc ld).sub (j.lifts ha hb hc hd la lb lc ld)
  arc ha hb hc hd aa ab ac ad :=
    (g.arc ha hb hc hd aa ab ac ad).sub (j.arc ha hb hc hd aa ab ac ad)

theorem boxCore_small [KIPTheory] [IntegrationTheory] [Pack.AFTheory] [DispatchTheory]
    (L : K) {s : K} (hs : 0 < s) : BoxCore (small_box L s) :=
  boxCore_sub (boxCore_afO L) (boxCore_wide hs)

theorem pull_four (g : BoxCore A) (ha : RadNice a) (hb : RadNice b)
    (hc : RadNice c) (hd : RadNice d) (x y z w : KC) :
    A (x • a) (y • b) (z • c) (w • d) =
      (x*conj z) * (y*conj w) * A a b c d := by
  have by' := nice_smul hb y
  have cz := nice_smul hc z
  have dw := nice_smul hd w
  rw [(g.fst by' cz dw).smul ha, (g.snd ha cz dw).smul hb, (g.third ha hb dw).smul hc,
      (g.fourth ha hb hc).smul hd]
  simp only [smul_eq_mul]
  ac_rfl

/-! ## Patch geometry -/

open Hunt

/-- The exponent of the mixer split, chosen so it is safely below
`r` for application of `RayLaws.wide_near` at narrow width.
-/
abbrev cutIndex (r m : ℝ) : ℝ := r - tick m 20

def knife (r m : ℝ) : K := mon (cutIndex r m)

def fine (f : Fabric) (r m : ℝ) : Form :=
  match f with
  | .flat => small_box 0 (knife r m)
  | .through => throughBox

def coarse (r m : ℝ) : Form := wide_box (knife r m)

theorem boxCore_coarse [KIPTheory] [IntegrationTheory] [DispatchTheory]
    (r m : ℝ) : BoxCore (coarse r m) :=
  boxCore_wide (mon_pos _)

theorem boxCore_fine [KIPTheory] [IntegrationTheory] [DispatchTheory]
    [Pack.AFTheory] [ThroughBoxTheory] (f : Fabric) (r m : ℝ) :
    BoxCore (fine f r m) := by
  cases f with
  | flat => exact boxCore_small 0 (mon_pos _)
  | through => exact through_laws.core

theorem entry_split (ℓ : K) (r m : ℝ) (x y z u : Leaf) :
    Fabric.flat.entry ℓ x y z u =
      cell (fine .flat r m) ℓ x y z u + cell (coarse r m) ℓ x y z u :=
  (sub_add_cancel ..).symm

/-- Common inputs for the patch calculation. -/
class Rack : Prop where
  toArcTheory : ArcTheory
  toElemTheory : ElemTheory
  toFourierTheory : FourierTheory
  toIntegrationTheory : IntegrationTheory
  toGenericTheory : GenericTheory
  toKIPTheory : KIPTheory
  toAFTheory : Pack.AFTheory
  toThroughBoxTheory : ThroughBoxTheory
  toWarpTheory : WarpTheory
  toDispatchTheory : DispatchTheory

attribute [scoped instance]
  Rack.toArcTheory
  Rack.toElemTheory
  Rack.toFourierTheory
  Rack.toIntegrationTheory
  Rack.toGenericTheory
  Rack.toKIPTheory
  Rack.toAFTheory
  Rack.toThroughBoxTheory
  Rack.toWarpTheory
  Rack.toDispatchTheory

/-- Width for narrow patch tests. -/
abbrev smallW (m : ℝ) := tick m 6

abbrev closeW (r m : ℝ) := r - tick m 21

def dart (ℓ : K) (x : Leaf) (k : Taper) (α : K) : Arrow :=
  ⟨x.post α,x.hel,x.tile ℓ α k⟩

abbrev dartN (ℓ : K) (x : Leaf) := dart ℓ x thread

def dotFour (A : Form) (ℓ : K) (X Y Z W : Arrow) : KC :=
  A (X.signal ℓ) (Y.signal ℓ) (Z.signal ℓ) (W.signal ℓ)

namespace Spool

variable [Rack]
variable (l : Spool r m ℓ)
include l

theorem rays (hp : 0 ≤ p) (hu : p ≤ tick m 100) :
    RayLaws r p (cutIndex r m) ℓ (knife r m) :=
  DispatchTheory.rayLaws (l.enlarge hp hu) (by price [hu,l.room,l.active])
    (by price [l.room,l.active]) (by price [l.active]) (mon_pos _)
    (by unfold knife; zprice [])

theorem small_rays : RayLaws r (smallW m) (cutIndex r m) ℓ (knife r m) :=
  l.rays (by price [l.active]) (by price [l.active])

theorem small_stage : Stage r (smallW m) ℓ :=
  l.stage (by price [l.active]) (by price [l.active])

variable {P Q S T : Arrow} {f : Fabric}

theorem arrow (h : P.Mild (smallW m)) : RadNice (P.signal ℓ) :=
  (l.small_stage.posts.band h).nice

theorem dart_n (hx : x.Mild r m ℓ) (α : K) : (dartN ℓ x α).Mild (smallW m) := by
  have h := l.slot hx (thread_band.mono l.nonneg l.nonneg) le_rfl (by price [l.active])
  have e : 100*m ≤ smallW m := by price [l.active]
  exact ⟨(hx.post α).mono (by price [l.active]),(h.band_tile α).mono e e⟩

theorem dart_ne (g : BoxCore A) {y z h : Leaf} {α β γ δ : K}
    (hx : x.Mild r m ℓ) (hy : y.Mild r m ℓ) (hz : z.Mild r m ℓ) (hh : h.Mild r m ℓ)
    (hne : node A ℓ x y z h α β γ δ ≠ 0) :
    dotFour A ℓ (dartN ℓ x α) (dartN ℓ y β) (dartN ℓ z γ) (dartN ℓ h δ) ≠ 0 := by
  intro e
  apply hne
  exact (pull_four g (l.arrow (l.dart_n hx α)) (l.arrow (l.dart_n hy β))
    (l.arrow (l.dart_n hz γ)) (l.arrow (l.dart_n hh δ)) _ _ _ _).trans
    (mul_eq_zero_of_right _ e)

section
variable (hP : P.Mild (smallW m)) (hQ : Q.Mild (smallW m))
    (hS : S.Mild (smallW m)) (hT : T.Mild (smallW m))
include hP hQ hS hT

theorem ne_flip (g : BoxCore A) (hne : dotFour A ℓ P Q S T ≠ 0) :
    dotFour A ℓ Q P T S ≠ 0 :=
  fun e => hne ((g.swap (l.arrow hP) (l.arrow hQ) (l.arrow hS) (l.arrow hT)).trans e)

/-- Pair test; also usable for mixed and sideband interactions. -/
theorem fine_near
    (fr : P.post.L.frm = S.post.L.frm)
    (hne : dotFour (fine f r m) ℓ P Q S T ≠ 0) :
    Near (closeW r m) P.post S.post := by
  cases f with
  | flat =>
    have h := l.small_rays.small_near 0 hQ hP hS fr (fun e =>
      l.ne_flip hP hQ hS hT (boxCore_fine ..) hne (by
        show small_box .. = _
        rw [← kip2_small_order, e, kip2_zero_right]))
    exact ⟨h.1.mono (by price [l.active]), h.2.mono (by price [l.active])⟩
  | through =>
    obtain ⟨z,i,hp,hs⟩ := through_laws.overlap
      (l.arrow hP) (l.arrow hQ) (l.arrow hS) (l.arrow hT) hne
    have h := l.small_stage.posts.overlap hP hS fr (z := z)
      (fun e => hp (congrFun e i)) (fun e => hs (congrFun e i))
    exact ⟨h.1.mono (by price [l.active]), h.2.mono (by price [l.active])⟩

end

end Spool

/-- Configurations using only two lines. -/
structure TwinZone (s : Set Line) : Prop where
  frame {x y} : x ∈ s → y ∈ s → x.frm = y.frm
  split {x y} : x ∈ s → y ∈ s → ∀ {p}, 0 ≤ p → Split p x y
  two {x y z} : x ∈ s → y ∈ s → z ∈ s → x = y ∨ x = z ∨ y = z

theorem twin_of_pair {a b : Line} (h : a.With b) (ha : a.Valid) :
    TwinZone {a,b} := by
  have hs (p : ℝ) (hp : 0 ≤ p) : Split p a b ∧ Split p b a := by
    by_cases e : a = b
    · exact ⟨.inl e,.inl e.symm⟩
    have h' : Low p (a.τ-b.τ,a.β-b.β) := by
      rcases h.cases_geom.resolve_left e with ⟨_,he⟩|ht
      · have eq : a.β-b.β = 2*a.β := by rw [he]; ring
        rw [eq]
        zprice [ha.radius,hp]
      · zprice [ht,hp]
    refine ⟨.inr h',.inr ?_⟩
    unfold Apart
    rw [← neg_sub a.τ b.τ, ← neg_sub a.β b.β]
    exact h'.neg
  constructor
  · simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
    rintro x y (rfl|rfl) (rfl|rfl)
    exacts [rfl,h.frame,h.frame.symm,rfl]
  · simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
    rintro x y (rfl|rfl) (rfl|rfl) p hp
    exacts [.inl rfl,(hs p hp).1,(hs p hp).2,.inl rfl]
  · simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
    rintro x y z (rfl|rfl) (rfl|rfl) (rfl|rfl) <;>
      first | exact .inl rfl | exact .inr (.inl rfl) | exact .inr (.inr rfl)

theorem localTo_of {α β : K} (h : Price (closeW r m) (wrapAngle (α-β))) :
    LocalTo r m α β :=
  h.of_abs_le (abs_wrapAngle_sub_comm _ _).le

namespace Spool

variable [Rack] (l : Spool r m ℓ)
include l

variable {s : Set Line} {f : Fabric}

theorem coarse_near {P Q S T : Arrow}
    (hP : P.Mild (smallW m)) (hQ : Q.Mild (smallW m))
    (hT : T.Mild (smallW m))
    (zone : TwinZone s)
    (zP : P.post.L ∈ s) (zQ : Q.post.L ∈ s) (zT : T.post.L ∈ s)
    (hne : dotFour (coarse r m) ℓ P Q S T ≠ 0) :
    P.post.L = T.post.L ∧ Q.post.L = T.post.L ∧
    Price (closeW r m) (wrapAngle (P.post.α - T.post.α)) ∧
    Price (closeW r m) (wrapAngle (Q.post.α - T.post.α)) := by
  have e := l.small_stage.nonneg
  obtain ⟨ab,bb,ac,bc⟩ := l.small_rays.wide_near (by price [l.active]) hP hQ hT
    (zone.frame zP zT) (zone.frame zQ zT) (zone.two zP zQ zT)
    (zone.split zP zT e) (zone.split zQ zT e)
    (fun h => hne (by rw [dotFour, coarse, wide_box, h, kip2_zero_right]))
  exact ⟨ab,bb,ac.mono (by price [l.active]),bc.mono (by price [l.active])⟩

variable {y z h : Leaf}
variable (hx : x.Mild r m ℓ) (hy : y.Mild r m ℓ)
    (hz : z.Mild r m ℓ) (hh : h.Mild r m ℓ)
include hx hy hz hh

variable {α β γ δ : K}

theorem any_node (g : BoxCore A) (hne : cell A ℓ x y z h ≠ 0) :
    ∃ α β γ δ, node A ℓ x y z h α β γ δ ≠ 0 :=
  exists_node g (l.window hx) (l.window hy) (l.window hz) (l.window hh) hne

theorem fine_node (fr : x.L.frm = z.L.frm) (gr : y.L.frm = h.L.frm)
    (hne : node (fine f r m) ℓ x y z h α β γ δ ≠ 0) :
    Near (closeW r m) (x.post α) (z.post γ) ∧ Near (closeW r m) (y.post β) (h.post δ) :=
  let g := boxCore_fine f r m
  have h' := l.dart_ne g hx hy hz hh hne
  have hx' := l.dart_n hx α
  have hy' := l.dart_n hy β
  have hz' := l.dart_n hz γ
  have hh' := l.dart_n hh δ
  ⟨l.fine_near hx' hy' hz' hh' fr h',
    l.fine_near hy' hx' hh' hz' gr (l.ne_flip hx' hy' hz' hh' g h')⟩

/-- Global cell as a two-center patch integral for the small mixer (or through). -/
theorem fine_cell (fr : x.L.frm = z.L.frm) (gr : y.L.frm = h.L.frm)
    (f : Fabric) :
    cell (fine f r m) ℓ x y z h = sweep ℓ (fun α => sweep ℓ (fun β =>
      fine f r m (stripN ℓ x α) (stripN ℓ y β) (stripB m ℓ z α) (stripB m ℓ h β))) :=
  two_patch (boxCore_fine ..) (l.window hx) (l.window hy) (l.window hz) (l.window hh)
    (fun _ _ _ _ ne =>
      have h := l.fine_node hx hy hz hh fr gr ne
      ⟨localTo_of h.1.1,localTo_of h.2.1⟩)

variable (zone : TwinZone s) (zx : x.L ∈ s) (zy : y.L ∈ s)
    (zz : z.L ∈ s) (zh : h.L ∈ s)
include zone zx zy zz zh

theorem coarse_node (hne : node (coarse r m) ℓ x y z h α β γ δ ≠ 0) :
    (y.L = x.L ∧ z.L = x.L ∧ h.L = x.L) ∧
      LocalTo r m α β ∧ LocalTo r m α γ ∧ LocalTo r m α δ := by
  have g := boxCore_coarse r m
  have h' := l.dart_ne g hx hy hz hh hne
  have hx' := l.dart_n hx α
  have hy' := l.dart_n hy β
  have hz' := l.dart_n hz γ
  have hh' := l.dart_n hh δ
  obtain ⟨a,b,c,d⟩ := l.coarse_near hx' hy' hh' zone zx zy zh h'
  have s := l.coarse_near hy' hx' hz' zone zy zx zz (l.ne_flip hx' hy' hz' hh' g h')
  refine ⟨⟨b.trans a.symm,s.2.1.symm,a.symm⟩,?_,localTo_of s.2.2.2,localTo_of c⟩
  unfold LocalTo
  rw [← sub_sub_sub_cancel_right β α δ]
  exact d.wrapAngle_sub c

theorem coarse_same (hne : cell (coarse r m) ℓ x y z h ≠ 0) :
    y.L = x.L ∧ z.L = x.L ∧ h.L = x.L := by
  obtain ⟨_,_,_,_,ne⟩ := l.any_node hx hy hz hh (boxCore_coarse ..) hne
  exact (l.coarse_node hx hy hz hh zone zx zy zz zh ne).1

/-- For the large mixer, a one-center formula (when at
most two lines are in play). -/
theorem coarse_cell :
    cell (coarse r m) ℓ x y z h = sweep ℓ (fun α =>
      coarse r m (stripN ℓ x α) (stripB m ℓ y α) (stripB m ℓ z α) (stripB m ℓ h α)) :=
  one_patch (boxCore_coarse ..) (l.window hx) (l.window hy) (l.window hz) (l.window hh)
    (fun _ _ _ _ ne => (l.coarse_node hx hy hz hh zone zx zy zz zh ne).2)

end Spool

/-! ## First exclusion rule -/

section
variable [ArcTheory] [IntegrationTheory]

omit [ArcTheory] in
theorem slope_witness {f f' : K → K} (h : Lifts f) (d : ∀ x, HasDifZ f x 1 (f' x))
    (a b : K) : ∃ x ∈ Set.uIcc a b, f a - f b = f' x * (a-b) := by
  rcases lt_trichotomy a b with g | rfl | g
  · obtain ⟨x,hx,e⟩ := mean_valueZ g (h.restrict _) (fun x _ => d x)
    refine ⟨x, Set.Icc_subset_uIcc ⟨hx.1.le,hx.2.le⟩, ?_⟩
    rw [← neg_sub (f b), e, ← mul_neg, neg_sub]
  · exact ⟨a,Set.left_mem_uIcc,by simp⟩
  · rw [Set.uIcc_comm]
    obtain ⟨x,hx,e⟩ := mean_valueZ g (h.restrict _) (fun x _ => d x)
    exact ⟨x, Set.Icc_subset_uIcc ⟨hx.1.le,hx.2.le⟩, e⟩

theorem stamp_lip {L : Line} {g : K → K} (hg : MildStamp r m ℓ L g)
    {α β : K} (h : Price p (α-β)) : Price (p-m) (g α - g β) := by
  obtain ⟨t,_,e⟩ := slope_witness (f' := fun t => difZ g t 1) hg.ribbon.lifts
    (fun t => ((hg.ribbon.hol t).atZ (.disc ..)).hasDifZ 1) α β
  rw [e]
  zprice [h, hg.lip t]

theorem freq_lip (hx : x.Mild r m ℓ) {α β : K}
    (h : Price p (wrapAngle (α-β))) : Price (p-m) (x.f α - x.f β) := by
  have e : x.g (wrapAngle (α-β)+β) = x.g α := by
    simpa only [sub_add_cancel] using (hx.carrier.ribbon.periodic.translate β).wrapAngle_eq (α-β)
  unfold Leaf.f
  rw [← sub_div, ← e]
  have h' : Price p (wrapAngle (α-β)+β-β) := by rwa [add_sub_cancel_right]
  zprice [stamp_lip hx.carrier h', hx.carrier.valid.radius]

end

namespace Spool

variable [Rack] (l : Spool r m ℓ)
include l
variable {y z h : Leaf}

theorem no_fine (hx : x.Mild r m ℓ) (hy : y.Mild r m ℓ)
    (hz : z.Mild r m ℓ) (hh : h.Mild r m ℓ)
    (fr : x.L.frm = z.L.frm) (gr : y.L.frm = h.L.frm)
    (gap : ∀ ψ, Low m (x.f ψ - z.f ψ)) (f : Fabric) :
    cell (fine f r m) ℓ x y z h = 0 := by
  by_contra ne
  obtain ⟨α,β,γ,δ,n⟩ := l.any_node hx hy hz hh (boxCore_fine ..) ne
  obtain ⟨ha,hb⟩ := (l.fine_node hx hy hz hh fr gr n).1
  change Price (closeW r m) (wrapAngle (α-γ)) at ha
  change Price (closeW r m) (x.f α - z.f γ) at hb
  zprice [sub_sub_sub_cancel_right (x.f α) (z.f α) (z.f γ),
    freq_lip hz ha, hb, gap α, l.room, l.active]

theorem split (t : Unequal r m ℓ x y z h) {L : Line} (g : x.L.With L)
    (ty : y.L ∈ ({x.L,L} : Set Line)) (tz : z.L ∈ ({x.L,L} : Set Line))
    (th : h.L ∈ ({x.L,L} : Set Line))
    (ne : y.L ≠ x.L ∨ z.L ≠ x.L ∨ h.L ≠ x.L) (f : Fabric) :
    f.entry ℓ x y z h = 0 := by
  have tx : x.L ∈ ({x.L,L} : Set Line) := .inl rfl
  have zone := twin_of_pair g t.xEasy.carrier.valid
  have hx := t.xEasy.toMild
  have hy := t.yEasy.toMild
  have hz := t.zEasy.toMild
  have hh := t.wEasy.toMild
  have fine_zero := l.no_fine hx hy hz hh (zone.frame tx tz) (zone.frame ty th) t.gap f
  cases f with
  | through => exact fine_zero
  | flat =>
    rw [entry_split ℓ r m, fine_zero, zero_add]
    by_contra nz
    obtain ⟨a,b,c⟩ := l.coarse_same hx hy hz hh zone tx ty tz th nz
    exact ne.elim (· a) (fun e => e.elim (· b) (· c))

end Spool

omit [Zoom] in
theorem rack [ArcTheory] [ElemTheory] [FourierTheory] [IntegrationTheory]
    [GenericTheory] [KIPTheory] [Pack.AFTheory] [ThroughBoxTheory]
    [WarpTheory] [DispatchTheory] : Rack := by
  constructor <;> assumption

end

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.ADS.Wave.Mem.Stitch.rack

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.Mem.Stitch
