module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.J.Recovery.Totals
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ExteriorJSysRollCall
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseIntegrationProduct
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.J.FieldTransform
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.XPay

/-!
# Dispatch over all degrees and frequencies

Count, bound and differentiate physical fields. This supports the
physical realization and recovery arguments in ADS jbelt.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.J.Recovery

set_option autoImplicit false

@[expose] public section
noncomputable section

open scoped XPay
open ZoomCalc
open scoped ZoomCalc.Tablet FastAdd

/-! ## Degree counting -/

section

variable {σ : Type} [Finite σ]

/-- The degree parameter is standard, so that joint lifts over it
are automatic. -/
theorem lifts_reel {cap : ℕ} {A B R S : Type} [Reps A R] [Reps B S]
    {f : MI σ → A → B} {U : Set A}
    (hf : ∀ d, d.size ≤ cap → LiftsOn (f d) U) :
    LiftsOn (Function.uncurry f) ({d : MI σ | d.size ≤ cap} ×ˢ U) := by
  let r (d : MI σ) := if d.size ≤ cap then d else 0
  have g (d) : LiftsOn (f (r d)) U := hf _ (by
    unfold r
    split
    · assumption
    · simp)
  refine ⟨fun x => (g x.1).model x.2, ?_⟩
  rintro ⟨d,a⟩ ⟨hd,ha⟩ y hy
  have z : r d = d := ite_eq_left hd
  have hy₁ := DiscreteZ.ev_eq hy.fst (show Reads d d from fun i => .standard _)
  have hy₂ := ((g d).models ha hy.snd).congr (y := (g y.1).model y.2)
    (hy₁.mono fun e => by dsimp only at *; rw [e])
  rw [z] at hy₂
  exact hy₂

theorem liftsOn_reel {cap : ℕ} {A B R S : Type} [Reps A R] [Reps B S]
    {f : MI σ → A → B} {U : Set A} {d : A → MI σ}
    (hd : LiftsOn d U) (hc : ∀ a ∈ U, (d a).size ≤ cap)
    (hf : ∀ i, i.size ≤ cap → LiftsOn (f i) U) :
    LiftsOn (fun a => f (d a) a) U :=
  (lifts_reel hf).comp (hd.pair .id) fun a ha => ⟨hc a ha,ha⟩

variable (σ) (cap : ℕ)

abbrev Reel := ↥(MI.cap cap : Finset (MI σ))

variable [Zoom]

instance : Tabular (Reel σ cap) := .finite

theorem degree_bij : Set.BijOn (Subtype.val : Reel σ cap → MI σ)
    (tabZ _).set {d | d.size ≤ cap} :=
  ⟨fun d _ => MI.mem_cap.mp d.property, Subtype.val_injective.injOn,
    fun d h => ⟨⟨d, MI.mem_cap.mpr h⟩, trivial, rfl⟩⟩

def degreeZ : MeasureZ (MI σ) :=
  (tabZ (Reel σ cap)).map _ _ (degree_bij σ cap).mapsTo

theorem degreeZ_set : (degreeZ σ cap).set = {d | d.size ≤ cap} := rfl

variable [GenericTheory]

instance : (degreeZ σ cap).Finite :=
  MeasureZ.finite_image _ (degree_bij σ cap).mapsTo (.val .id) (degree_bij σ cap).surjOn

instance : (degreeZ σ cap).Pos :=
  pos_of_mass_nonneg (tabZ_mass_nonneg (A := Reel σ cap))

theorem counts_degreeZ : (degreeZ σ cap).Counts :=
  counts_tabZ.map (degree_bij σ cap)

variable {σ} {V : Type} [AddCommGroup V] [Module K V] [Prices V] [Arcs V] [Cart V]

theorem integral_degreeZ (f : MI σ → V) : integralZ (degreeZ σ cap) f =
    ∑ d ∈ MI.cap cap, f d := by
  rw [degreeZ, MeasureZ.integralZ_map, tabInt_fintype]
  exact Finset.sum_attach _ f

end

/-! ## Product counts -/

variable [Zoom]

theorem prod_counts {A B : Type} {μ : MeasureZ A} {ν : MeasureZ B}
    (hm : μ.Counts) (hn : ν.Counts) : (μ.prod ν).Counts := by
  rintro ⟨a,b⟩ ⟨ha,hb⟩
  rw [integralZ_prod, hm.single ha]
  · rw [hn.single hb, ite_eq_left rfl]
    exact fun y _ h => ite_eq_right fun e => h (congrArg Prod.snd e)
  · intro x _ h
    exact Eq.trans (integralZ_congr (fun y _ => ite_eq_right fun e => h (congrArg Prod.fst e)))
      (integralZ_zero ν)

variable [Request] [Design] [Forecast] (s : Stage) (b : Book) (cap : ℕ)
  (σ : Type) [Finite σ]

def pageZ : MeasureZ (Ink b.Wave × Beat) :=
  (Ink.countZ b.Wave cap).prod s.beats

def reelZ : MeasureZ (MI σ × Ink b.Wave × Beat) :=
  (degreeZ σ cap).prod (pageZ s b cap)

theorem pageZ_set : (pageZ s b cap).set =
    (Ink.countZ b.Wave cap).set ×ˢ s.beats.set :=
  rfl

theorem reelZ_set : (reelZ s b cap σ).set =
    (degreeZ σ cap).set ×ˢ (pageZ s b cap).set :=
  rfl

section
variable [GenericTheory]

instance : (pageZ s b cap).Finite := by
  unfold pageZ; infer_instance

instance : (pageZ s b cap).Pos := by
  unfold pageZ; infer_instance

instance : (reelZ s b cap σ).Finite := by
  unfold reelZ; infer_instance

instance : (reelZ s b cap σ).Pos := by
  unfold reelZ; infer_instance

theorem counts_pageZ : (pageZ s b cap).Counts :=
  prod_counts Ink.counts_countZ s.counts_beats

theorem counts_reelZ : (reelZ s b cap σ).Counts :=
  prod_counts (counts_degreeZ σ cap) (counts_pageZ s b cap)

end

variable {σ} {V R : Type} [AddCommGroup V] [Module K V] [Prices V] [Arcs V] [Cart V]

theorem total_eq_integral (f : Ink b.Wave → Beat → V) :
    total s b cap f = ∫ᶻ a, f a.1 a.2 ∂pageZ s b cap :=
  (integralZ_prod _ _ (Function.uncurry f)).symm

theorem sweep_eq_integral [GenericTheory] (f : MI σ → Ink b.Wave → Beat → V) :
    sweep s b cap f = ∫ᶻ a, f a.1 a.2.1 a.2.2 ∂reelZ s b cap σ := by
  rw [reelZ, integralZ_prod, integral_degreeZ]
  exact Finset.sum_congr rfl fun d _ => total_eq_integral s b cap (f d)

/-! ## Volume allowance -/

section
variable [GenericTheory] {s b cap} [Reps V R] [AddCommGroup R] [Module ℝ R] [RepsCart V R]

/-- Summation only loses the two-dimensional beat count when we
can pay for the letters. -/
theorem price_total (hb : b.Valid s) {f : Ink b.Wave → Beat → V}
    (hf : LiftsOn (Function.uncurry f) (pageZ s b cap).set)
    {p : ℝ} (hp : ∀ m : Ink b.Wave, m.card ≤ cap → ∀ i ∈ s.beats.set,
      Price (p + m.card * s.volume) (f m i)) :
    Price (p - s.fy (70*s.b')) (total s b cap f) := by
  have vol : 0 ≤ s.volume := by xpay s.weight_pos []
  refine Ink.price_countZ vol hb.wave_card (.integralZ_finite hf) fun m hm => ?_
  rw [sub_add_eq_add_sub]
  exact Stage.price_beats (hf.comp (.pair (.const m) .id) (fun _ hi => ⟨hm,hi⟩)) (hp m hm)

theorem price_sweep (hb : b.Valid s) {f : MI σ → Ink b.Wave → Beat → V}
    (hf : LiftsOn (fun a => f a.1 a.2.1 a.2.2) (reelZ s b cap σ).set)
    {p : ℝ} (hp : ∀ d : MI σ, d.size ≤ cap → ∀ m : Ink b.Wave, m.card ≤ cap →
      ∀ i ∈ s.beats.set, Price (p + m.card * s.volume) (f d m i)) :
    Price (p - s.fy (70*s.b')) (sweep s b cap f) := by
  refine Price.sum fun d hd => ?_
  rw [MI.mem_cap] at hd
  exact price_total hb (f := f d)
    (hf.comp (.pair (.const d) .id) (fun _ ha => ⟨hd,ha⟩)) (hp d hd)

end

/-! ## Motion applied to the physical multiplier -/

variable {s b cap} {v : Speed b} {l : ℝ}

theorem price_plume (s) (v : Speed b) (m X) : Price 0 (plume s v m X) :=
  .phase _

theorem liftsOn_plume (hv : v.Motion s l)
    {A T : Type} [Reps A T] {U : Set A} {m : A → Ink b.Wave} {X : A → K4}
    (hm : LiftsOn m U) (hX : LiftsOn X U) :
    LiftsOn (fun a => plume s v (m a) (X a)) U :=
  ((hm.ink_word.pair (hX.linear s.frame.tLin)).post hv.lifts_phase).phase

theorem lifts_plume (hv : v.Motion s l) : Lifts (Function.uncurry (plume s v)) :=
  liftsOn_plume hv (.fst .id) (.snd .id)

theorem uniform_plume (hs : s.Valid) (hv : v.Motion s l) {w}
    (hw : -s.fy 50 ≤ w) (m) : UniformZ w (plume s v m) := by
  refine (hv.uniform_exp m.word).comp (f := s.frame.tLin)
    ⟨LiftsOn.id.linear _, fun _ => Hol.id.linear _⟩ ?_
  intro X Y h
  rw [mem_disc, ← map_sub]
  have a : Price (s.fy ((1-s.β)/2)) s.frame.α := .mon _
  have h := High.mono h hw
  exact (((a.mul hs.frame.drift.ct_price).mul_high (High.apply h 0)).mono
    (by xpay s.weight_pos [])).add
      ((hs.frame.drift.τ_price.mul_high (High.apply h 3)).mono (by xpay s.weight_pos []))

theorem plume_clear (hv : v.Valid s l) {m} (hm : b.Clear m) (X) :
    plume s v m X = 1 := by
  rw [plume, hv.phase_clear hm, KC.phase_zero]

theorem plume_zero (s) (v : Speed b) (X) : plume s v 0 X = 1 := by
  simp [plume]

theorem plume_add (s) (v : Speed b) (m n X) :
    plume s v (m+n) X = plume s v m X * plume s v n X := by
  rw [plume, Ink.word_add, Speed.phase_add, KC.phase_add]; rfl

theorem plume_flip (s) (v : Speed b) (m : Ink b.Wave) (X) :
    plume s v m.flip X = starRingEnd KC (plume s v m X) := by
  rw [plume, plume, Ink.word_flip, Speed.phase_neg, KC.conj_phase]

variable [GenericTheory] [Reps V R] [AddCommGroup R] [Module ℝ R] [RepsCart V R]

omit [Request] [Design] [Forecast] in
theorem uniform_integralZ [IntegrationTheory] {A T X S : Type} [Reps A T]
    [Sub X] [Prices X] [Arcs X] [Reps X S] {w}
    {μ : MeasureZ A} [μ.Finite] {f : X → A → V}
    (hf : LiftsOn (Function.uncurry f) (Set.univ ×ˢ μ.set))
    (hu : ∀ a ∈ μ.set, UniformZ w (fun x => f x a)) :
    UniformZ w (fun x => integralZ μ (f x)) :=
  ⟨hf.integralZ_finite, fun x => hol_integralZ (fun a ha => (hu a ha).hol x)
    (fun y _ => (hf.comp (.pair (.const y) .id) (fun _ ha => ⟨trivial,ha⟩)).integrableZ)⟩

variable [Module KC V] [SMul ℂ R] [RepsSMul KC ℂ V R]

section
variable [PriceSMul KC V]

theorem price_hoist (hb : b.Valid s) (hv : v.Motion s l)
    {f : Ink b.Wave → Beat → K4 → V} {X}
    (hf : LiftsOn (fun a => f a.1 a.2 X) (pageZ s b cap).set)
    {p} (hp : ∀ m : Ink b.Wave, m.card ≤ cap → ∀ i ∈ s.beats.set,
      Price (p + m.card * s.volume) (f m i X)) :
    Price (p - s.fy (70*s.b')) (hoist s cap v f X) := by
  apply price_total hb
  · exact (liftsOn_plume hv (.fst .id) (.const X)).smul hf
  · intro m hm i hi
    simpa only [zero_add] using (price_plume s v m X).smul (hp m hm i hi)

theorem price_send (hb : b.Valid s) (hv : v.Motion s l)
    {f : MI σ → Ink b.Wave → Beat → K4 → V} {X}
    (hf : LiftsOn (fun a => f a.1 a.2.1 a.2.2 X) (reelZ s b cap σ).set)
    {p} (hp : ∀ d : MI σ, d.size ≤ cap → ∀ m : Ink b.Wave, m.card ≤ cap →
      ∀ i ∈ s.beats.set, Price (p + m.card * s.volume) (f d m i X)) :
    Price (p - s.fy (70*s.b')) (send s cap v f X) := by
  refine Price.sum fun d hd => ?_
  rw [MI.mem_cap] at hd
  refine price_hoist hb hv ?_ (hp d hd)
  exact hf.comp (.pair (.const d) .id) (fun _ ha => ⟨hd,ha⟩)

end

variable [IsScalarTower K KC V] [IntegrationTheory]

theorem uniform_hoist (hs : s.Valid) (hv : v.Motion s l)
    {w} (hw : -s.fy 50 ≤ w) {f : Ink b.Wave → Beat → K4 → V}
    (hf : LiftsOn (fun a => f a.2.1 a.2.2 a.1)
      (Set.univ ×ˢ (pageZ s b cap).set))
    (hu : ∀ m : Ink b.Wave, m.card ≤ cap → ∀ i ∈ s.beats.set, UniformZ w (f m i)) :
    UniformZ w (hoist s cap v f) := by
  unfold hoist
  simp only [total_eq_integral]
  apply uniform_integralZ
  · exact (liftsOn_plume hv (.fst (.snd .id)) (.fst .id)).smul hf
  · exact fun a ha => (uniform_plume hs hv hw _).smul (hu _ ha.1 _ ha.2)

theorem uniform_send (hs : s.Valid) (hv : v.Motion s l)
    {w} (hw : -s.fy 50 ≤ w) {f : MI σ → Ink b.Wave → Beat → K4 → V}
    (hf : LiftsOn (fun a => f a.2.1 a.2.2.1 a.2.2.2 a.1)
      (Set.univ ×ˢ (reelZ s b cap σ).set))
    (hu : ∀ d : MI σ, d.size ≤ cap → ∀ m : Ink b.Wave, m.card ≤ cap →
      ∀ i ∈ s.beats.set, UniformZ w (f d m i)) :
    UniformZ w (send s cap v f) := by
  rw [funext (send_eq_sweep s cap v f)]
  simp only [sweep_eq_integral]
  apply uniform_integralZ
  · exact (liftsOn_plume hv (.fst (.snd (.snd .id))) (.fst .id)).smul hf
  · exact fun a ha => (uniform_plume hs hv hw _).smul (hu _ ha.1 _ ha.2.1 _ ha.2.2)

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.J.Recovery
