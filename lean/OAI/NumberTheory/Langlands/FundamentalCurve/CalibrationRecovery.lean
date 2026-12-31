module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Readback
public import OAI.NumberTheory.Langlands.FundamentalCurve.Calibration.Scale

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve

open Sites Display Filter TimeGroup Calibration
open scoped ENNReal

namespace Readback

variable {k l : Type} [CommRing k] [CommRing l]
variable {G H : Ground} [G.Places] [H.Places]
variable {D : Display k} {E : Display l}
variable {M : Marks G.Pt D} {N : Marks H.Pt E}
variable {T : G.Z → DisplayMap D D} {S : H.Z → DisplayMap E E}
variable {w : UnaryWitness T S} {e : G.Pt ≃ₜ H.Pt}
variable [G.OrbitRules]
variable (r : Readback w M N)
include r

theorem lower_eq (I x) :
    N.lower (w.eqn I) (r.pt x) =
      ENNReal.ofReal (r.factor (G.place x)) * M.lower I x := by
  let t := Ground.ptPush r.pt r.factor r.pos
  have i (a) : MatchOrder r.pt (r.factor ∘ G.place) a (a.twist t) :=
    Ground.ptPush_match ..
  have j (a : Pattern G.Pt) : ENNReal.ofReal (r.factor (G.place x)) * ENNReal.ofReal (a x) =
      ENNReal.ofReal ((a.twist t) (r.pt x)) := by
    rw [(i a).height, Function.comp_apply, ENNReal.ofReal_mul (r.pos _).le]
  apply le_antisymm
  · apply N.lower_le_iff.mpr
    intro b cb le
    have ca : Continuous (b.twist t.symm) :=
      t.symm.continuous.mul (cb.comp t.symm.base.continuous)
    rw [← Pattern.symm_twist t b, ← j]
    apply mul_le_mul' le_rfl
    apply M.le_lower ca
    rw [← w.eqn.le_iff_le, r.ord (i _), Pattern.symm_twist]
    exact le

  · rw [Marks.lower]
    simp only [ENNReal.mul_iSup, iSup_le_iff]
    intro a ca le
    rw [j]
    apply N.le_lower (t.continuous.mul (ca.comp t.base.continuous))
    rw [← r.ord (i a)]
    exact w.eqn.monotone le

omit [G.OrbitRules] in
theorem time_eq (z) : (w.motion z).1.toAdd = z.1.toAdd :=
  Real.exp_injective (r.scale_eq z)

omit [G.OrbitRules] in
/-- The map on far probes. -/
def far (f : G.Far) : H.Far where
  prime := f.prime
  pt := r.pt f.pt
  jump := w.motion f.jump
  label := (r.place _).trans f.label
  time := (r.time_eq _).trans f.time
  fixes := by rw [← r.equivariant, f.fixes]


omit [G.OrbitRules] in
theorem far_surjective : Function.Surjective r.far := by
  rintro ⟨p,x,z,l,t,i⟩
  obtain ⟨x,rfl⟩ := r.pt.surjective x
  obtain ⟨z,rfl⟩ := w.motion.surjective z
  have l' := (r.place _).symm.trans l
  have t' := (r.time_eq _).symm.trans t
  have i' := r.pt.injective ((r.equivariant z x).trans i)
  exact ⟨⟨p,x,z,l',t',i'⟩,rfl⟩

omit [G.OrbitRules] in
theorem far_iff {P : H.Far → Prop} {l : Filter Nat.Primes} :
    (∀ᶠ f in comap Ground.Far.prime l, P f) ↔
    (∀ᶠ f in comap Ground.Far.prime l, P (r.far f)) := by
  constructor
  · rintro ⟨s,sl,i⟩
    exact ⟨s,sl,fun f h => i (show r.far f ∈ _ from h)⟩
  · rintro ⟨s,sl,i⟩
    refine ⟨s,sl,?_⟩
    intro f h
    obtain ⟨f,rfl⟩ := r.far_surjective f
    exact i (show f ∈ _ from h)

end Readback


namespace CalibrationWitness

variable {k l : Type} [CommRing k] [CommRing l]
variable {G H : Ground} [G.Places] [H.Places]
variable {F : Frame k G.Z} {F' : Frame l H.Z} {sep sep' : Bool}
variable {M : Marks G.Pt (F.oneStage sep)} {M' : Marks H.Pt (F'.oneStage sep')}
variable {N : Marks G.Z (F.twoStage sep)} {N' : Marks H.Z (F'.twoStage sep')}
variable (w : CalibrationWitness F F' sep sep') (r : Readback w.toUnaryWitness M M')
variable [G.OrbitRules] {β : Ultrafilter Nat.Primes}

theorem read_eq (I u v x) :
    read M' 1 (w.eqn₂ I) (w.motion u) (w.motion v) (r.pt x) =
      read M r.factor I u v x := by
  rw [read_one, ← w.diag, r.lower_eq]
  rfl

theorem passes_iff {b : G.Z → ℝ} {b' : H.Z → ℝ} (e : ∀ z, b' (w.motion z) = b z) (I) :
    Passes M' β 1 (w.eqn₂ I) b' ↔ Passes M β r.factor I b := by
  unfold Passes
  rw [w.motion.surjective.forall]
  apply forall₂_congr
  intro z t
  rw [e, r.far_iff]
  apply imp_congr_right
  intro _
  apply eventually_congr
  filter_upwards with f
  rw [← w.read_eq, map_div, map_one, Ground.Far.duration, r.scale_eq]
  rfl


theorem low_eq {b : G.Z → ℝ} {b' : H.Z → ℝ} (e : ∀ z, b' (w.motion z) = b z) (x) :
    low M' β 1 b' (r.pt x) = low M β r.factor b x := by
  apply eq_of_forall_le_iff
  intro t
  rw [le_low_iff, le_low_iff, w.eqn₂.surjective.forall]
  simp only [w.passes_iff r e, ← w.read_eq, map_one]

variable [ContinuousConstSMul G.Z G.Pt] [ContinuousConstSMul H.Z H.Pt]
variable (h : Valid M N) (h' : Valid M' N')

section
variable [G.IntersectionRules] [G.CalibrationRules] [H.IntersectionRules] [H.CalibrationRules]
include h h'

theorem common (g : GoodBeta β) {φ} (f : Ballast φ) :
    ∃ a, 0 < a ∧ ∀ v, r.factor v = a := by
  apply (h.criterion g f r.pos).mp
  intro x
  refine (h'.normalized g f (r.pt x)).congr' (.of_forall fun t => ?_)
  exact w.low_eq r (fun z => by simp [pulse,r.scale_eq]) x

end


variable {a : ℝ} (pos : 0 < a) (c : ∀ v, r.factor v = a)

omit [ContinuousConstSMul G.Z G.Pt] [ContinuousConstSMul H.Z H.Pt] [G.OrbitRules] in
/-- Twist moving binary orders forward. -/
def push (w : CalibrationWitness F F' sep sep') (r : Readback w.toUnaryWitness M M')
    {a : ℝ} (pos : 0 < a) : Pattern.Twist H.Z G.Z where
  base := ⟨w.motion.symm.toEquiv,r.continuous_symm,r.continuous⟩
  factor _ := a
  continuous := continuous_const
  pos _ := pos

omit [ContinuousConstSMul G.Z G.Pt] [ContinuousConstSMul H.Z H.Pt] [G.OrbitRules] in
theorem push_match (b) :
    MatchOrder w.motion (fun _ => a) b (b.twist (w.push r pos)) where
  carrier z := by
    change w.motion.symm (w.motion z) ∈ b.carrier ↔ _
    rw [w.motion.symm_apply_apply]
  height z := by
    change a * b (w.motion.symm (w.motion z)) = _
    rw [w.motion.symm_apply_apply]

include c

omit [ContinuousConstSMul G.Z G.Pt] [ContinuousConstSMul H.Z H.Pt] in
theorem passes_push {b : Pattern G.Z} {I} :
    Passes M' β 1 (w.eqn₂ I) (b.twist (w.push r pos)) ↔ Passes M β 1 I b := by
  rw [w.passes_iff r (b := fun z => a * b z) (w.push_match r pos b).height]
  refine ⟨fun p => p.scale (inv_pos.mpr pos) ?_ ?_,fun p => p.scale pos ?_ (fun _ => le_rfl)⟩
  · simp [c,pos.ne']
  · intro z; rw [inv_mul_cancel_left₀ pos.ne']
  · simp [c]


include h h'

theorem ord₂ (g : GoodBeta β) (b : Pattern G.Z) :
    w.eqn₂ (N.ord b) = N'.ord (b.twist (w.push r pos)) := by
  let t := w.push r pos
  suffices ∀ J, w.eqn₂ (N.ord b) ≤ J ↔ N'.ord (b.twist t) ≤ J from
    le_antisymm ((this _).mpr le_rfl) ((this _).mp le_rfl)
  intro J
  obtain ⟨J,rfl⟩ := w.eqn₂.surjective J
  rw [w.eqn₂.le_iff_le,h.ord_le_iff g,h'.ord_le_iff g]
  constructor
  · intro le d e I' p
    obtain ⟨I,rfl⟩ := w.eqn₂.surjective I'
    have e' := e.twist t.symm
    rw [Pattern.twist_symm] at e'
    apply w.eqn₂.monotone (le _ e' I _)
    rw [← w.passes_push r pos c, Pattern.symm_twist]
    exact p
  · intro le d e I p
    apply w.eqn₂.le_iff_le.mp
    exact le _ (e.twist t) _ ((w.passes_push r pos c).mpr p)

end CalibrationWitness
end OAI.NumberTheory.Langlands.FundamentalCurve


namespace OAI.NumberTheory.Langlands.FundamentalCurve

open Sites Display _root_.MeasureTheory Set Calibration
open scoped ENNReal

private theorem ext_punctured {X : Type} [TopologicalSpace X] [MeasurableSpace X] [BorelSpace X]
    [SecondCountableTopology X] [T2Space X] [LocallyCompactSpace X] {μ ν : Measure X}
    {x : X} (hμ : μ {x} = 0) (hν : ν {x} = 0)
    (h : ∀ s, IsCompact s → x ∉ s → μ s ≠ ∞ ∧ μ s = ν s) :
    μ = ν := by
  have o : IsOpen ({x}ᶜ : Set X) := isOpen_compl_singleton
  have := o.locallyCompactSpace
  have sc : IsSigmaCompact ({x}ᶜ : Set X) :=
    isSigmaCompact_iff_isSigmaCompact_univ.mpr isSigmaCompact_univ
  obtain ⟨K,k,u⟩ := sc
  have off n : x ∉ K n := fun i => (show x ∈ ({x}ᶜ : Set X) from
      u ▸ (mem_iUnion.mpr ⟨n,i⟩ : x ∈ ⋃ n,K n)) rfl
  refine Measure.ext_of_generateFrom_of_cover
    (BorelSpace.measurable_eq.trans borel_eq_generateFrom_isClosed)
    ((countable_range K).insert {x}) isPiSystem_isClosed ?_ ?_ ?_ ?_
  · simp [u]
  · rintro t (rfl|⟨n,rfl⟩)
    · simp [hμ]
    · exact (h _ (k n) (off n)).1
  · rintro t (rfl|⟨n,rfl⟩) s cs
    · rw [measure_mono_null inter_subset_right hμ, measure_mono_null inter_subset_right hν]
    · exact (h _ ((k n).inter_left cs) (fun i => off n i.2)).2

  · rintro t (rfl|⟨n,rfl⟩)
    · rw [hμ,hν]
    · exact (h _ (k n) (off n)).2

private theorem D_indicator (G : Ground) {b : Pattern G.Z} {s : Set G.Z}
    (hs : MeasurableSet s) {r : ℝ} (hb : b.height = s.indicator (fun _ => r)) (x) :
    G.D b 1 1 x = ENNReal.ofReal r * G.contact x s := by
  unfold Ground.D
  have i : (fun d => ENNReal.ofReal (b (1 * d / 1))) =
      s.indicator (fun _ => ENNReal.ofReal r) := by
    ext1 d
    by_cases e : d ∈ s <;> simp [hb,e]
  rw [i, lintegral_indicator hs]
  simp


namespace CalibrationWitness

variable {k l : Type} [CommRing k] [CommRing l]
variable {G H : Ground} [G.Places] [H.Places]
variable {F : Frame k G.Z} {F' : Frame l H.Z} {sep sep' : Bool}
variable {M : Marks G.Pt (F.oneStage sep)} {M' : Marks H.Pt (F'.oneStage sep')}
variable {N : Marks G.Z (F.twoStage sep)} {N' : Marks H.Z (F'.twoStage sep')}
variable (w : CalibrationWitness F F' sep sep') (r : Readback w.toUnaryWitness M M')
variable [G.OrbitRules] [G.IntersectionRules] [H.IntersectionRules]
variable [ContinuousConstSMul G.Z G.Pt] [ContinuousConstSMul H.Z H.Pt]
variable (h : Valid M N) (h' : Valid M' N')
variable {β : Ultrafilter Nat.Primes} (g : GoodBeta β)
variable {a : ℝ} (pos : 0 < a) (c : ∀ v, r.factor v = a)
include h h' g c

theorem D_push {b : Pattern G.Z} (off : 1 ∉ b.carrier) (x) :
    H.D (b.twist (w.push r pos)) 1 1 (r.pt x) =
      ENNReal.ofReal a * G.D b 1 1 x := by
  let b' := b.twist (w.push r pos)
  have e : 1 / 1 ∉ b.carrier := by simpa
  have e' : 1 / 1 ∉ b'.carrier := by
    simpa only [map_one, div_one] using ((w.push_match r pos b).carrier 1).not.mpr off
  obtain ⟨p,i⟩ := Ground.IntersectionRules.restrict e
  obtain ⟨p',i'⟩ := Ground.IntersectionRules.restrict e'
  have j : w.eqn (M.ord p) = M'.ord p' := by
    rw [← h.transverse e i]
    erw [w.diag, map_one, w.ord₂ r h h' pos c g]
    exact h'.transverse e' i'
  obtain ⟨q,k,l⟩ := r.unary p
  have pq : p' = q := h'.unary_inj (j.symm.trans l)
  rw [← i.height, ← i'.height, pq, k.height, Function.comp_apply, c, ENNReal.ofReal_mul pos.le]


include pos

theorem contact (zero : ∀ x, G.contact x {1} = 0) (zero' : ∀ x, H.contact x {1} = 0) (x) :
    (G.contact x).map w.motion = H.contact (r.pt x) := by
  have p : w.motion ⁻¹' {1} = {1} := Set.ext fun _ => map_eq_one_iff _ w.motion.injective
  have meas := r.continuous.measurable
  refine ext_punctured ?_ (zero' _) ?_
  · rw [Measure.map_apply meas (measurableSet_singleton _), p, zero]
  intro s ks off
  have ms := ks.isClosed.measurableSet
  let t := w.motion ⁻¹' s
  have kt : IsCompact t :=
    (w.push r pos).base.symm.isCompact_preimage.mpr ks
  let b := Pattern.const t kt 1
  have e : 1 ∉ b.carrier := by simpa [b,t] using off
  have i : G.D b 1 1 x = G.contact x t := by
    rw [D_indicator G kt.isClosed.measurableSet (r := (1 : NNReal)) rfl]
    simp
  rw [Measure.map_apply meas ms, ← i]
  refine ⟨Ground.IntersectionRules.finite (by simpa using e) _,?_⟩
  have j : (b.twist (w.push r pos)).height = s.indicator (fun _ => a) := by
    ext1 y
    obtain ⟨y,rfl⟩ := w.motion.surjective y
    rw [(w.push_match r pos b).height]
    by_cases u : w.motion y ∈ s <;> simp [b,t,Pattern.const_apply,u]
  apply ENNReal.mul_right_inj (ENNReal.ofReal_pos.mpr pos).ne' ENNReal.ofReal_ne_top |>.mp
  rw [← w.D_push r h h' g pos c e, D_indicator H ms j]

end CalibrationWitness


theorem Calibration.exists_ballast : ∃ φ, Ballast φ := by
  let f : ℝ → ℝ := fun x => max (1/4 - |x - 3/2|) 0
  let s := Icc (5/4 : ℝ) (7/4)
  have c : Continuous f := by fun_prop
  have p : ∀ x, 0 ≤ f x := fun _ => le_max_right ..
  have i : Function.support f ⊆ s := by
    intro x hx
    have z := p x
    have h : 0 < 1/4 - |x - 3/2| := by
      by_contra! bad
      exact hx (max_eq_right bad)
    obtain ⟨l,r⟩ := abs_lt.mp (sub_pos.mp h)
    constructor <;> linarith
  let r := ∫ x, f x
  have pos : 0 < r := integral_pos_of_integrable_nonneg_nonzero c
    (c.integrable_of_hasCompactSupport (isCompact_Icc.of_isClosed_subset isClosed_closure
      (closure_minimal i isClosed_Icc))) p (show f (3/2) ≠ 0 by norm_num [f])
  refine ⟨fun x => r⁻¹ * f x, continuous_const.mul c,
      fun x => mul_nonneg (by positivity) (p x), ?_, ?_⟩
  · have j : Function.support (fun x => r⁻¹ * f x) ⊆ s :=
      fun _ hx => i (right_ne_zero_of_mul hx)
    exact (closure_minimal j isClosed_Icc).trans (Icc_subset_Ioo (by norm_num) (by norm_num))
  · rw [integral_const_mul]
    exact inv_mul_cancel₀ pos.ne'


/-- Recovery and calibration from the unary and prime-test inputs, assuming
existence of a prime germ. -/
theorem calibration_of_exists (ex : ∃ β, GoodBeta β) : HaveCalibration where
  toHaveReadback := haveReadback
  exists_germ := ex
  calibrated := by
    intro k l _ _ G H _ _ _ _ F F' sep sep' M M' N N' h h' w
    obtain ⟨β,g⟩ := ex
    obtain ⟨φ,f⟩ := Calibration.exists_ballast
    let := h.orbit
    let := h.intersection
    let := h.calibration
    let := h'.orbit
    let := h'.intersection
    let := h'.calibration
    let := haveReadback
    obtain ⟨r⟩ := HaveReadback.readback h.line h'.line w.toUnaryWitness
    obtain ⟨a,pos,c⟩ := w.common r h.toValid h'.toValid g f
    exact ⟨{
      toReadback := r
      common := a
      factor_eq := c
      binary b := ⟨_,w.push_match r pos b,w.ord₂ r h.toValid h'.toValid pos c g b⟩
      contact := w.contact r h.toValid h'.toValid g pos c h.zero h'.zero }⟩

end OAI.NumberTheory.Langlands.FundamentalCurve
