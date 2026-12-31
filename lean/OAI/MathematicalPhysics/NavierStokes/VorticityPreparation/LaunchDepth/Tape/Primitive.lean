module

public import OAI.MathematicalPhysics.NavierStokes.VorticityPreparation.LaunchDepth.Basic

/-!
# Integration along a tape

The primitive has a telescoping formula. In particular, everything
works parametrically, including near-internality in the time slot
and a parameter varying tape length.
-/

open OAI.Analysis.AsymptoticField.AnalyticDisc OAI.Analysis.AsymptoticField.Hyperfinite
open OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section

namespace VorticityPreparation.LaunchDepth

open Analysis.AsymptoticField Set Filter
open scoped FastCol FastMatrix FastNormed Topology Matrix Matrix.Norms.Elementwise

variable [Scale]

section Primitive

open IsUltrametricDist
open scoped Asymptotic.Hyper

namespace Tape

section

variable {Y : Type} {Y₀ : ℕ → Type} [Model Y Y₀]
  [NormedAddCommGroup Y] [NormedSpace 𝓡 Y]
variable {T : Tape} {f g : Slot → Y}

attribute [local instance low] ModelVectorSpace.ultraDist

variable [ModelVectorSpace Y Y₀]
variable {ι : Type} {ι₀ : ℕ → Type} [Model ι ι₀] {s : Set ι}

theorem ni_integral {T : ι → Tape} {f : ι → Slot → Y} {q : ι → Slot}
    (hs : ∀ x ∈ s, (T x).n.Small) (hn : NearlyInternalOn (fun x => (T x).n) s)
    (hf : NearlyInternalOn (fun p : ι × Slot => f p.1 p.2) {p | p.1 ∈ s ∧ p.2 ∈ (T p.1).slots})
    (hq : NearlyInternalOn q s) (ht : ∀ x ∈ s, q x ∈ (T x).times) :
    NearlyInternalOn (fun x => (T x).integral (f x) (q x)) s := by
  have hr : NearlyInternalOn (fun x => (q x).1.range) s := by ni_hyper; exact hq.fst
  simp only [integral_def, sumAt]
  apply NearlyInternalOn.add
  · refine NearlyInternalOn.hyperSum_var hr
      (fun x hx => ((hs x hx).mono (mem_times.mp (ht x hx)).1).poly.card_range) ?_
    refine NearlyInternalOn.ci ?_ (NearlyInternalOn.const _) (NearlyInternalOn.const _)
    refine hf.comp (NearlyInternalOn.id.fst.fst.prod
      (NearlyInternalOn.id.fst.snd.prod NearlyInternalOn.id.snd)) ?_
    intro p hp
    exact ⟨hp.1.1, mem_slots.mpr
      ⟨(Hyper.mem_range.mp hp.1.2).trans_le (mem_times.mp (ht _ hp.1.1)).1,
        uIcc_collar zero_collar one_collar hp.2⟩⟩
  · refine (NearlyInternalOn.cut_lt hq.fst hn).ni_ite .mv ?_ (NearlyInternalOn.const _)
    refine NearlyInternalOn.ci ?_ (NearlyInternalOn.const _) (hq.snd.mono fun _ hx => hx.1)
    refine hf.comp (NearlyInternalOn.id.fst.prod
      ((hq.fst.comp NearlyInternalOn.id.fst (fun _ hp => hp.1.1)).prod NearlyInternalOn.id.snd)) ?_
    intro p hp
    exact ⟨hp.1.1, mem_slots.mpr
      ⟨hp.1.2, uIcc_collar zero_collar (ht _ hp.1.1).2 hp.2⟩⟩

theorem ni_full (hf : NearlyInternalOn f T.slots) {i} (hi : i ≤ T.n) :
    NearlyInternalOn (fun j => intervalIntegral 0 1 (fun t => f (j, t))) i.range.carrier :=
  NearlyInternalOn.ci (hf.mono fun _ hp => mem_slots.mpr
    ⟨(Hyper.mem_range.mp hp.1).trans_le hi, uIcc_collar zero_collar one_collar hp.2⟩)
    (NearlyInternalOn.const _) (NearlyInternalOn.const _)

/-! ## ODE characterization

A version with values in a Col vector model, not limited to the state
equations of interest. -/

/-- Slot-wise derivative and continuity at junctions. -/
structure RunsWith (T : Tape) (g f : Slot → Y) : Prop where
  ni : NearlyInternalOn g T.times
  join {i} : i < T.n → g (i, 1) = g (i + 1, 0)
  terminal {t} : t ∈ collar → g (T.n, t) = g (T.n, 0)
  deriv {i t} : i < T.n → t ∈ collar →
    HasDerivAt (fun s => g (i, s)) (f (i, t)) t

namespace RunsWith

theorem increment (h : T.RunsWith g f) {i} (hi : i < T.n)
    {a b} (ha : a ∈ collar) (hb : b ∈ collar) :
    intervalIntegral a b (fun s => f (i, s)) = g (i, b) - g (i, a) :=
  intervalIntegral_eq_sub
    ((h.ni.holdLeft hi.le).mono (uIcc_collar ha hb))
    (fun _ ht => (h.deriv hi (uIcc_collar ha hb ht)).hasDerivWithinAt)

omit [ModelVectorSpace Y Y₀] in
theorem const (c : Y) : T.RunsWith (fun _ => c) (fun _ => 0) :=
  ⟨.const _, fun _ => rfl, fun _ => rfl, fun _ _ => hasDerivAt_const ..⟩

variable {f' g' : Slot → Y}

omit [ModelVectorSpace Y Y₀] in
theorem congr (h : T.RunsWith g f) (hg : EqOn g' g T.times)
    (hf : EqOn f' f T.slots) : T.RunsWith g' f' where
  ni := h.ni.congr hg
  join {i} hi := by
    have hi' := Hyper.hsucc_le hi
    rw [hg (mem_times.mpr ⟨hi.le, one_collar⟩),
      hg (mem_times.mpr ⟨hi', zero_collar⟩), h.join hi]
  terminal ht := by
    rw [hg (mem_times.mpr ⟨le_rfl, ht⟩), hg (end_mem T), h.terminal ht]
  deriv hi ht := by
    rw [hf (mem_slots.mpr ⟨hi, ht⟩)]
    exact (h.deriv hi ht).congr_of_eventuallyEq
      ((eventually_mem_set.mpr (collar_open.mem_nhds ht)).mono fun _ hs =>
        hg (mem_times.mpr ⟨hi.le, hs⟩))

theorem add (h : T.RunsWith g f) (h' : T.RunsWith g' f') :
    T.RunsWith (fun q => g q + g' q) (fun q => f q + f' q) where
  ni := h.ni.add h'.ni
  join hi := by rw [h.join hi, h'.join hi]
  terminal ht := by rw [h.terminal ht, h'.terminal ht]
  deriv hi ht := (h.deriv hi ht).add (h'.deriv hi ht)

theorem smul (h : T.RunsWith g f) (a : 𝓡) :
    T.RunsWith (fun q => a • g q) (fun q => a • f q) where
  ni := (NearlyInternalOn.const _).smul h.ni
  join hi := by rw [h.join hi]
  terminal ht := by rw [h.terminal ht]
  deriv hi ht := (h.deriv hi ht).const_smul a

theorem value (h : T.RunsWith g f) (hs : T.n.Small) {q} (hq : q ∈ T.times) :
    g q = g (0, 0) + T.integral f q := by
  obtain ⟨i, t⟩ := q
  obtain ⟨hi, ht⟩ : i ≤ T.n ∧ t ∈ collar := hq
  have hn : NearlyInternalOn (fun j => g (j, 0)) {j | j ≤ i} :=
    (h.ni.holdRight zero_collar).mono (fun _ hj => le_trans hj hi)
  have he : i.range.sum (fun j => intervalIntegral 0 1 (fun s => f (j, s))) =
    g (i, 0) - g (0, 0) := by
    refine Eq.trans (Hyper.sum_congr (hs.mono hi).poly.card_range ?_)
      (Hyper.sum_range_sub (hs.mono hi).poly hn)
    intro j hj
    have hj' := (Hyper.mem_range.mp hj).trans_le hi
    rw [h.increment hj' zero_collar one_collar, h.join hj']
  rw [integral_def, sumAt, he, ← add_assoc, add_sub_cancel]
  rcases hi.lt_or_eq with hi | rfl
  · rw [ite_eq_left hi, h.increment hi zero_collar ht, add_sub_cancel]
  · rw [ite_eq_right (lt_irrefl T.n), add_zero]
    exact h.terminal ht

theorem integral_eq (h : T.RunsWith g f) (hs : T.n.Small) (hz : g (0, 0) = 0)
    {q} (hq : q ∈ T.times) : T.integral f q = g q := by
  rw [h.value hs hq, hz, zero_add]

end RunsWith

theorem integral_start : T.integral f (0, 0) = 0 := by
  simp [integral_def, sumAt, Hyper.sum_range_zero]

theorem runsWith_integral (hs : T.n.Small) (hf : NearlyInternalOn f T.slots) :
    T.RunsWith (T.integral f) f where
  ni := ni_integral (T := fun _ => T) (f := fun _ => f) (fun _ _ => hs) (NearlyInternalOn.const _)
    (hf.comp NearlyInternalOn.id.snd (fun _ hp => hp.2)) NearlyInternalOn.id (fun _ h => h)
  join {i} hi := by
    simpa [integral_def, sumAt, hi] using
      (Hyper.sum_range_succ (hs.mono hi.le).poly (ni_full hf (Hyper.hsucc_le hi))).symm
  terminal _ := by simp [integral_def, sumAt]
  deriv hi ht := by
    simp only [integral_def, sumAt, ite_eq_left hi]
    exact ((hasDerivWithinAt_intervalIntegral collar_ord (hf.holdLeft hi) zero_collar ht).hasDerivAt
      (collar_open.mem_nhds ht)).const_add _

variable {Z : Type} {Z₀ : ℕ → Type} [Model Z Z₀]
  [NormedAddCommGroup Z] [NormedSpace 𝓡 Z] [ModelVectorSpace Z Z₀]

theorem RunsWith.map [FiniteDimensional 𝓡 Y] (h : T.RunsWith g f) (L : Y →L[𝓡] Z) :
    T.RunsWith (fun q => L (g q)) (fun q => L (f q)) where
  ni := h.ni.clm L
  join hi := by rw [h.join hi]
  terminal ht := by rw [h.terminal ht]
  deriv hi ht := L.hasFDerivAt.comp_hasDerivAt _ (h.deriv hi ht)

/-! ## Algebra and bounds -/

section

variable (hs : T.n.Small)
include hs

/-- Tape integration is itself an NI functional. -/
theorem functional {q} (hq : q ∈ T.times) :
    IsNIFunctional T.slots (fun f : Slot → Y => T.integral f q) where
  congr {f g} he := by
    have hc {i t} (hi : i < T.n) (ht : t ∈ collar) :
        intervalIntegral 0 t (fun s => f (i, s)) = intervalIntegral 0 t (fun s => g (i, s)) :=
      intervalIntegral_congr (fun _ hr => he (mem_slots.mpr ⟨hi, uIcc_collar zero_collar ht hr⟩))
    simp only [integral_def, sumAt]
    refine congrArg₂ (· + ·) (Hyper.sum_congr (hs.mono hq.1).poly.card_range (fun j hj =>
      hc ((Hyper.mem_range.mp hj).trans_le hq.1) one_collar)) ?_
    split
    · exact hc (by assumption) hq.2
    · rfl
  add hf hg := ((runsWith_integral hs hf).add (runsWith_integral hs hg)).integral_eq hs
    (by rw [integral_start, integral_start, add_zero]) hq
  smul hf c := ((runsWith_integral hs hf).smul c).integral_eq hs
    (by rw [integral_start, smul_zero]) hq
  ni hf := ni_integral (T := fun _ => T) (fun _ _ => hs) (.const _) hf (.const _) (fun _ _ => hq)

theorem integral_zero {q} (hq : q ∈ T.times) : T.integral (fun _ => (0 : Y)) q = 0 :=
  (functional hs hq).zero

variable (hf : NearlyInternalOn f T.slots)
include hf

theorem integral_map [FiniteDimensional 𝓡 Y] (L : Y →L[𝓡] Z) {q} (hq : q ∈ T.times) :
    T.integral (fun x => L (f x)) q = L (T.integral f q) :=
  ((runsWith_integral hs hf).map L).integral_eq hs
    (by rw [integral_start, map_zero]) hq

theorem norm_integral_le {M : ℝ} (hn : 0 ≤ M) (hb : ∀ x ∈ T.slots, ‖f x‖ ≤ M)
    {q} (hq : q ∈ T.times) : ‖T.integral f q‖ ≤ M := by
  have hc {i t} (hi : i < T.n) (ht : t ∈ collar) :
      ‖intervalIntegral 0 t (fun s => f (i, s))‖ ≤ M := by
    have h := uIcc_collar zero_collar ht
    refine (norm_intervalIntegral_le ((hf.holdLeft hi).mono h) (fun _ hu => hb _ (mem_slots.mpr
      ⟨hi, h hu⟩))).trans (mul_le_of_le_one_left hn ?_)
    simpa using collar_norm ht
  obtain ⟨hi, ht⟩ := mem_times.mp hq
  rw [integral_def, sumAt]
  refine um_add ?_ ?_
  · exact Hyper.Small.norm_sum_le (by rw [Hyper.card_range]; exact hs.mono hi)
      (ni_full hf hi) hn (fun _ hj => hc ((Hyper.mem_range.mp hj).trans_le hi) one_collar)
  · split
    · exact hc (by assumption) ht
    · simpa

end

end

/-! ## State-valued traces -/

/-- Slot-wise ODE data. -/
structure Trace (T : Tape) (w : State) (f v : Slot → State) : Prop where
  zero : f (0, 0) = w
  join {i} : i < T.n → f (i, 1) = f (i + 1, 0)
  terminal {t} : t ∈ collar → f (T.n, t) = f (T.n, 0)
  deriv {i t} : i < T.n → t ∈ collar → ∀ b p,
    HasDerivAt (fun s => f (i, s) b p) (v (i, t) b p) t

variable {T : Tape} {f v : Slot → State} {w : State}

lemma Trace.cell (h : T.Trace w f v) (hf : State.NIFam f T.times) (b p) :
    T.RunsWith (fun q => f q b p) (fun q => v q b p) where
  ni := hf.at_point b p
  join hi := by rw [h.join hi]
  terminal ht := by rw [h.terminal ht]
  deriv hi ht := h.deriv hi ht b p

lemma trace_iff (hs : T.n.Small) (hf : State.NIFam f T.times)
    (hv : State.NIFam v T.slots) :
    T.Trace w f v ↔ EqOn f (fun q => w + T.rise v q) T.times := by
  constructor
  · exact fun h q hq => funext fun b => funext fun p =>
      ((h.cell hf b p).value hs hq).trans (by rw [h.zero]; rfl)
  · intro h
    have r (b p) : T.RunsWith (fun q => f q b p) (fun q => v q b p) :=
      ((RunsWith.const (w b p)).add (runsWith_integral hs (hv.at_point b p))).congr
        (fun q hq => by rw [h hq]; rfl) (fun _ _ => (zero_add _).symm)
    exact {
      zero := by rw [h T.start_mem]; funext b p; simp [rise, integral_start]
      join := fun hi => funext fun b => funext fun p => (r b p).join hi
      terminal := fun ht => funext fun b => funext fun p => (r b p).terminal ht
      deriv := fun hi ht b p => (r b p).deriv hi ht
    }

end Tape

end Primitive

/-!
## Band and disc calculus along tapes

The tape integral preserves bounded discs and bandwidth, and
commutes with derivatives in label coordinates.
-/

open IsUltrametricDist

namespace Tape

variable {Y : Type} {Y₀ : ℕ → Type} [Model Y Y₀]
  [NormedAddCommGroup Y] [NormedSpace 𝓡 Y]
variable {T : Tape} {A : ℝ}

attribute [local instance low] ModelVectorSpace.complete ModelVectorSpace.ultraDist

/-- For applying disc arguments at fixed length even if other
parts of the tape vary. -/
theorem integral_congr_length {T' : Tape} (h : T.n = T'.n) (f : Slot → Y) :
    T.integral f = T'.integral f := by
  rw [integral_def, integral_def, h]

variable [ModelVectorSpace Y Y₀]

theorem bdisc_integral (hs : T.n.Small) (ha : 0 ≤ A) {f : 𝓡 → Slot → Y}
    (hf : ∀ x ∈ T.slots, BDisc (fun z => f z x) A)
    (hn : ∀ z, ‖z‖ < 1 → NearlyInternalOn (f z) T.slots)
    {q} (hq : q ∈ T.times) :
    BDisc (fun z => T.integral (f z) q) A := by
  rw [← one_mul A]
  refine BDisc.dominated (fun i : T.slots => hf _ i.2) zero_le_one ?_
  intro n y hy c r hr h
  rw [min_eq_left ha] at hr
  have l := functional (Y := Y) hs hq
  have ni (i) (_ : i ∈ Finset.univ) := (NearlyInternalOn.const (c i)).smul (hn _ (hy i))
  simp_rw [← l.smul (hn _ (hy _))]
  rw [← l.sum ni, one_mul]
  exact norm_integral_le hs (NearlyInternalOn.sum ni) hr (fun x hx => h ⟨x, hx⟩) hq

section

variable (hs : T.n.Small) {r : ℝ} (hr : 0 < r) (ha : 0 ≤ A) {f : Slot → AsymptoticVector3 → Y}
    (hf : ∀ x ∈ T.slots, Band r (f x) A)
    (hn : NearlyInternalOn (fun p : Slot × AsymptoticVector3 => f p.1 p.2) (T.slots ×ˢ univ))

include hs hn

theorem ni_space_integral :
    NearlyInternalOn (fun p : Slot × AsymptoticVector3 => T.integral (fun x => f x p.2) p.1)
      (T.times ×ˢ univ) :=
  ni_integral (T := fun _ => T) (f := fun p x => f x p.2)
    (fun _ _ => hs) (NearlyInternalOn.const _)
    (hn.comp (NearlyInternalOn.id.snd.prod NearlyInternalOn.id.fst.snd)
      (fun _ hp => ⟨hp.2, mem_univ _⟩))
    NearlyInternalOn.id.fst (fun _ hp => hp.1)

omit hn in
theorem supp_integral {s} (hsupp : ∀ x ∈ T.slots, InTube (f x) s) {q} (hq : q ∈ T.times) :
    InTube (fun p => T.integral (fun x => f x p) q) s :=
  .of_zero fun _ hp =>
    ((functional hs hq).congr (fun _ hx => (hsupp _ hx).eq_zero hp)).trans (integral_zero hs hq)

include hr ha hf

theorem band_integral {q} (hq : q ∈ T.times) :
    Band r (fun p => T.integral (fun x => f x p) q) A where
  pos := hr
  periodic p := (functional hs hq).congr (fun _ hx => (hf _ hx).periodic p)
  ni := (ni_space_integral hs hn).holdLeft hq
  line p _ hv := (bdisc_integral hs ha (fun _ hx => (hf _ hx).bdisc p hv)
    (fun _ _ => hn.holdRight (mem_univ _)) hq).disc
  bound p := norm_integral_le hs (hn.holdRight (mem_univ _)) ha (fun _ hx => (hf _ hx).bound p) hq

omit hr ha in
theorem dirDerivWithin_integral {q} (hq : q ∈ T.times) (d p : AsymptoticVector3) :
    dirDerivWithin univ d (fun p => T.integral (fun x => f x p) q) p =
      T.integral (fun x => dirDerivWithin univ d (f x) p) q := by
  exact ((functional hs hq).diff (f := fun p x => f x p)
    (.of_isOpen isOpen_univ) uniqueDiffOn_univ hn.swapPair
    (fun _ hx => (hf _ hx).reg.diff)
    (fun v => (Band.ni_dirDerivWithin hf hn v).swapPair)).2 p (mem_univ _) d

end
end Tape

end VorticityPreparation.LaunchDepth

end

end OAI.MathematicalPhysics.NavierStokes
