module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Screen.Pulse.RadiationBox
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Screen.Pulse.JointAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseZPrice
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Screen.Pulse.Xfer
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Screen.CollarTheory
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Screen.CollarWidthTheory

/-!
# Dispatching the iteration

## Shelving

ADS qpre: projecting boxed packets into new bands. A shelf uses
LP or a difference, and we project all components at once: the
lab field along stamp lines, the knobs in cabin time.

If the bands touch, and we've allowed enough room in the new
packet settings, we can use the literal projection and stay boxed.
Otherwise the projection is zero on the shell, though not necessarily
in some halos.

We use this below to set up and run the high iteration (given
compatibility; limit passage later). This starts our implementation of `Telegram`.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Screen.Pulse.Telegraph

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

section

open ZoomCalc Wave Wave.Lab Kin
open scoped Matrix FastAdd

/-- Expressions in temporal filters. -/
inductive Comb
  | lp (r : ℝ)
  | all
  | sub (a b : Comb)

namespace Comb

variable [Zoom]
  {A B : Type}
  [AddCommGroup A] [Module K A] [Prices A] [Arcs A] [Cart A]
  [AddCommGroup B] [Module K B] [Prices B] [Arcs B] [Cart B]

def run : Comb → ((K → A) →ₗ[K] K → A)
  | .lp r => LPLinear r
  | .all => LinearMap.id
  | .sub a b => a.run - b.run

lemma run_lp (r) (f : K → A) : (lp r).run f = LP r f := rfl
lemma run_all (f : K → A) : all.run f = f := rfl
lemma run_sub (a b) (f : K → A) : (sub a b).run f = a.run f - b.run f := rfl

/-- Adjust for a change of time units, e.g. going to the cabin. -/
def offset : Comb → ℝ → Comb
  | .lp r, p => lp (r - p)
  | .all, _ => all
  | .sub a b, p => sub (a.offset p) (b.offset p)

/-- All convolutions are within mon q. -/
def Thin : Comb → ℝ → Prop
  | .lp r, q => q ≤ r
  | .all, _ => True
  | .sub a b, q => a.Thin q ∧ b.Thin q

omit [Zoom] in
lemma offset_zero (a : Comb) : a.offset 0 = a := by
  induction a <;> simp [offset, *]

omit [Zoom] in
lemma Thin.offset {a : Comb} {q : ℝ} (h : a.Thin q) (p : ℝ) :
    (a.offset p).Thin (q - p) := by
  induction a with
  | lp => exact sub_le_sub h le_rfl
  | all => trivial
  | sub _ _ ih jh => exact ⟨ih h.1, jh h.2⟩

variable (a : Comb)

lemma add (f g : K → A) :
    a.run (fun t => f t + g t) = fun t => a.run f t + a.run g t := map_add a.run f g

lemma map (e : A →ₗ[K] B) (f : K → A) :
    a.run (fun t => e (f t)) = fun t => e (a.run f t) := by
  induction a with
  | lp => exact LP_map ..
  | all => rfl
  | sub _ _ ih jh => simp only [run_sub, ih, jh, Pi.sub_apply, map_sub]; rfl

lemma zero : a.run (fun _ => (0:A)) = 0 := map_zero _

lemma smul (c : K) (f : K → A) :
    a.run (fun t => c • f t) = fun t => c • a.run f t := map_smul a.run c f

lemma shift (f : K → A) (x) :
    a.run (fun t => f (t + x)) = fun t => a.run f (t + x) := by
  induction a with
  | lp => exact LP_shift ..
  | all => rfl
  | sub _ _ ih jh => rw [run_sub, run_sub, ih, jh]; rfl

lemma at_zero (f : K → A) (x) :
    a.run (fun t => f (t + x)) 0 = a.run f x := by simp only [a.shift, zero_add]

lemma rebase (p : ℝ) (f : K → A) :
    (a.offset p).run (fun t => f (mon p * t)) = fun t => a.run f (mon p * t) := by
  induction a with
  | lp => rw [offset, run_lp, run_lp, LP_rebase, add_sub_cancel]
  | all => rfl
  | sub _ _ ih jh => rw [offset, run_sub, run_sub, ih, jh]; rfl

variable {p q : ℝ} {f : K → A} {t : K}

lemma Thin.zero {a} (h : Thin a q)
    (hf : ∀ u, |u - t| ≤ mon q → f u = 0) : a.run f t = 0 := by
  induction a with
  | lp x =>
    apply Eq.trans _ (congrFun (LP_zero x) t)
    exact LP_congr (fun u d => hf _ (d.trans (mon_strictAnti.antitone h)))
  | all => apply hf; simpa using (mon_pos q).le
  | sub _ _ ih jh => rw [run_sub, Pi.sub_apply, ih h.1, jh h.2, sub_self]

variable {R : Type} [Reps A R] [AddCommGroup R] [Module ℝ R] [RepsCart A R]
  [IntegrationTheory] [TimeTheory]

lemma arc {D : K → K → A}
    (lf : ∀ x ∈ delta, Lifts (D x)) (ha : ∀ t, Arc (fun x => D x t)) (u : K) :
    Arc (fun x => a.run (D x) u) := by
  induction a with
  | lp => exact LP_arc _ lf ha u
  | all => exact ha u
  | sub _ _ ih jh => exact ih.sub jh

lemma param [ArcTheory] {D : K → K → A} {z : K}
    (lf : ∀ x ∈ kBall p z, Lifts (D x)) (ha : ∀ t, Hol (fun x => D x t) (kBall p z))
    (v u : K) :
    HasDifZ (fun x => a.run (D x) u) z v (a.run (fun t => difZ (fun x => D x t) z v) u) := by
  induction a with
  | lp => exact LP_param_hol _ lf ha v u
  | all => exact HolAt.hasDifZ ⟨_, ha u⟩ v
  | sub _ _ ih jh => exact ih.sub jh

lemma hol (lf : Lifts f) (hf : TimeHol p f) : TimeHol p (a.run f) := by
  induction a with
  | lp => exact hf.via_LP lf _
  | all => exact hf
  | sub _ _ ih jh => exact ih.sub jh

lemma dif [ArcTheory] (lf : Lifts f) (hf : TimeHol p f) (t v : K) :
    difZ (a.run f) t v = a.run (fun u => difZ f u v) t := by
  suffices HasDifZ (a.run f) t v (a.run (fun u => difZ f u v) t) from this.difZ
  induction a with
  | lp r =>
    rw [run_lp, run_lp, ← difZ_LP _ hf lf]
    exact HolAt.hasDifZ ⟨_, timeHol_LP lf t⟩ v
  | all => exact HolAt.hasDifZ ⟨_, hf t⟩ v
  | sub _ _ ih jh => exact ih.sub jh

variable [GenericTheory]

lemma Thin.price {a} (h : Thin a q) (lf : Lifts f)
    (hf : ∀ u, |u - t| ≤ mon q → Price p (f u)) : Price p (a.run f t) := by
  induction a with
  | lp => exact LP_price lf (fun u d => hf _ (d.trans (mon_strictAnti.antitone h)))
  | all => apply hf; simpa using (mon_pos q).le
  | sub _ _ ih jh => exact (ih h.1).sub (jh h.2)

variable {X Y : Type} [Reps X Y] {D : X → K → A}

lemma lifts {u : X → K} (lf : Lifts (Function.uncurry D)) (lu : Lifts u) :
    Lifts (fun x => a.run (D x) (u x)) := by
  induction a with
  | lp => exact LP_liftsOn _ (lf.restrict _) lu
  | all => exact lf.comp (.pair .id lu) fun _ _ => trivial
  | sub _ _ ih jh => exact ih.sub jh

lemma through {μ : MeasureZ X} [μ.Finite] (lf : LiftsOn (Function.uncurry D) (μ.set ×ˢ Set.univ)) :
    a.run (fun t => ∫ᶻ x, D x t ∂μ) = fun t => ∫ᶻ x, a.run (D x) t ∂μ := by
  induction a with
  | lp => exact LP_through _ lf
  | all => rfl
  | sub _ _ ih jh => simp only [run_sub, ih, jh, Pi.sub_apply, integralZ_sub]; rfl

end Comb

/-! ### Slices -/

variable [Request] [Design] [Block]

/-- The last shelf ends in an identity instead of LP. -/
def cap (q : ℝ) : Comb :=
  if q = pitchExp then .all else .lp q

/-- Filter selecting one shelf. -/
def slice (U : BandSpec) : Comb :=
  if U.lower then .sub (cap U.h) (.lp U.l) else .lp U.h

variable {T U : BandSpec}

/-- Could a high T contribute to shelf U? -/
def Touch (T U : BandSpec) : Prop :=
  T.l ≤ U.h ∧ (U.lower → U.l ≤ T.h)

lemma slice_thin (hu : U.OK) : (slice U).Thin U.l := by
  unfold slice cap
  split
  · refine ⟨?_, le_refl _⟩
    split
    · trivial
    · exact hu.span
  · exact hu.span

section
variable {A R : Type} [AddCommGroup A] [Module K A] [Prices A] [Arcs A] [Cart A]
  [Reps A R] [AddCommGroup R] [Module ℝ R] [RepsCart A R]
  [TimeTheory]
  {p q : ℝ} {f : K → A}

/-- Slow sources are invisible on high shelves. -/
lemma slice_slow (hu : U.OK) (hi : U.lower) (lf : Lifts f)
    (hf : TimeHol q f) (e : q < U.l - p) :
    ((slice U).offset p).run f = 0 := by
  rw [slice, ite_eq_left hi, Comb.offset, Comb.run_sub, Comb.offset, Comb.run_lp, hf.LP_id lf e, cap]
  apply sub_eq_zero.mpr
  split
  · rfl
  · exact hf.LP_id lf (e.trans_le (sub_le_sub hu.span le_rfl))

lemma slice_miss (ht : T.OK) (high : T.lower) (hu : U.OK) (miss : ¬ Touch T U)
    (lf : Lifts f) (hf : TimeBand T.lower (T.l - p) (T.h - p) f) :
    ((slice U).offset p).run f = 0 := by
  by_cases e : T.l ≤ U.h
  · have h : ¬ (U.lower → U.l ≤ T.h) := fun h => miss ⟨e, h⟩
    push Not at h
    exact slice_slow hu h.1 lf hf.hol (sub_lt_sub_right h.2 p)
  have e := lt_of_not_ge e
  have z := hf.gap high _ (sub_lt_sub_right e p)
  unfold slice
  split
  · rw [cap, ite_eq_right (e.trans_le (ht.span.trans ht.top)).ne]
    simp only [Comb.offset, Comb.run_sub, Comb.run_lp]
    rw [z, hf.gap high _ (sub_lt_sub_right (hu.span.trans_lt e) p), sub_zero]
  · exact z

lemma slice_band [GenericTheory] [IntegrationTheory]
    (hu : U.OK) (lf : Lifts f) (hf : TimeHol (pitchExp - p) f) :
    TimeBand U.lower (U.l - p) (U.h - p) (((slice U).offset p).run f) := by
  unfold slice cap
  split
  next h =>
    rw [h]
    have e := sub_le_sub hu.span (le_refl p)
    split
    next top =>
      rw [← top] at hf
      exact ⟨fun _ => gap_sub_LP _ lf, hf.sub ((timeHol_LP lf).mono e)⟩
    · exact timeBand_LP_sub e lf
  next h => exact ⟨fun g => (h g).elim, timeHol_LP lf⟩

end

/-! ### Stamped line and bulk -/

abbrev Pad (y : KV 3) : Prop := krad y ∈ Set.Icc gate 1

lemma Pad.mem {y} (hy : Pad y) (t : K) : ktx t y ∈ shell gate 1 := by
  change Pad (ksp _)
  rwa [ksp_ktx]

lemma weight_line (U : BandSpec) (y t) :
    U.weight (ktx t y) = U.weight (ktx 0 y) := by
  have e (t : K) : space (ktx t y) = y := ksp_ktx ..
  simp only [BandSpec.weight, rhoDisk, kZ, e]

variable [Loom]

section
variable {A : Type} (ν : Phase)

def line (f : TField A) (θ : Phase) (y : KV 3) : K → A :=
  fun t => stamp ν f θ (ktx t y)

lemma line_back (f : TField A) (θ x) :
    line ν f (θ - x 0 • ν) (ksp x) (x 0) = f θ x := by
  rw [line, ktx_ksp, stamp_apply, sub_add_cancel]

namespace Comb
variable [AddCommGroup A] [Module K A] [Prices A] [Arcs A] [Cart A]
def bulk (a : Comb) (ν : Phase) : TField A → TField A := passTime ν a.run

variable (f g : TField A) (a b : Comb)

lemma bulk_at (θ t y) :
    a.bulk ν f θ (ktx t y) = a.run (line ν f (θ - t • ν) y) t := by
  have e : space (ktx t y) = y := ksp_ktx ..
  simp only [bulk, passTime, stamped_apply, ktx_zero, e]
  rfl

lemma bulk_line (θ y) :
    line ν (a.bulk ν f) θ y = a.run (line ν f θ y) := by
  funext t
  rw [line, stamp_apply, bulk_at, ktx_zero, add_sub_cancel_right]

lemma bulk_lp (q) : (lp q).bulk ν f = passLP ν q f := rfl

lemma bulk_all : all.bulk ν f = f := by
  funext θ x
  exact line_back ν f θ x

lemma bulk_sub : (a.sub b).bulk ν f = a.bulk ν f - b.bulk ν f := rfl

lemma bulk_add : a.bulk ν (f + g) = a.bulk ν f + a.bulk ν g := by
  funext θ x
  exact congrFun (a.add (line ν f (θ - x 0 • ν) (ksp x)) (line ν g _ _)) _

abbrev SymBulk (f : LabTen) :=
  ∀ θ x, x ∈ shell gate 1 → (f θ x).IsSymm

lemma sym {f : LabTen} (hf : SymBulk f) : SymBulk (a.bulk ν f) := by
  intro θ x hx
  have hx : Pad (ksp x) := hx
  let l := line ν f (θ - x 0 • ν) (ksp x)
  let e := (Matrix.transposeLinearEquiv (Fin 4) (Fin 4) K K).toLinearMap
  have h : (fun t => e (l t)) = l := funext fun t => hf _ _ (hx.mem t)
  exact congrFun ((a.map e l).symm.trans (congrArg a.run h)) (x 0)

lemma invt {f : LabTen} (hf : InvtT f (shell gate 1)) :
    InvtT (a.bulk ν f) (shell gate 1) := by
  intro θ t y hy
  have h : Pad y := (ksp_ktx t y) ▸ (show Pad (ksp _) from hy)
  let e := (LinearMap.mulRight K mirDisk).comp (LinearMap.mulLeft K mirDisk)
  have id φ : line ν f φ (-y) = fun t => e (line ν f φ y t) := by
    funext u; simp only [line, stamp_apply, ktx_zero]; exact hf _ _ _ (h.mem u)
  rw [bulk_at, bulk_at, id, a.map]
  rfl

end Comb
end

lemma parcel_slice [ParcelTheory] {S : Stage} {f : LabTen}
    (hs : S.OK) (ht : T.OK) (hu : U.OK) (e : T.Allows U) (hf : Parcel S T f) :
    Parcel S U ((slice U).bulk S.ν f) := by
  unfold slice cap
  split
  · split
    next top =>
      rw [Comb.bulk_sub, Comb.bulk_all]
      exact hf.high hs ht hu e (ht.top.trans_eq top.symm)
    · exact hf.gap hs ht hu e
  next h => exact hf.low hs ht hu e (fun g => (h g).elim)

/-! ### Dials -/

section
omit [Loom]
variable {P : K} {w : ℝ} {f : Dials}

lemma knob_ext {x y : Knob} (h : ∀ n, Knob.point n x = Knob.point n y) : x = y :=
  Prod.ext (funext fun n => congrArg Prod.fst (h n))
    (congrArg (fun p : K × K × K => p.2) (h (KSph.toSph 0)))

def stepper (f : Dials) (n : KS2) : K → K × K × K :=
  fun t => readK f (t, n)

lemma read_lifts (hf : Kiosk.WideK P w f) : Lifts (readK f) :=
  hf.reg.lifts.mono (subset_kThick ..)

lemma stepper_lifts (hf : Kiosk.WideK P w f) (n) : Lifts (stepper f n) :=
  (read_lifts hf).comp (.pair .id (.const n)) fun _ _ => trivial

namespace Comb

variable (a : Comb)

/-- Directly at cabin time. -/
def dials (f : Dials) : Dials :=
  fun t => ((fun n => a.run (fun u => (f u).1 n) t), a.run (fun u => (f u).2) t)

lemma dials_read (f : Dials) (n t) :
    readK (a.dials f) (t, n) = a.run (stepper f n) t :=
  Prod.ext
    (congrFun (a.map (LinearMap.fst K K (K × K)) (stepper f n)) t)
    (congrFun (a.map (LinearMap.snd K K (K × K)) (stepper f n)) t)

lemma stepper_dials (f : Dials) (n) :
    stepper (a.dials f) n = a.run (stepper f n) := funext (a.dials_read f n)

lemma dials_even (hf : EvenK f) : EvenK (a.dials f) := by
  intro t n
  exact congrFun (congrArg a.run (funext fun u => hf u n)) t

variable [IntegrationTheory] [TimeTheory]

lemma dials_yaw {q} (hf : Kiosk.WideK P w f) (hg : Kiosk.YawK q f) :
    Kiosk.YawK q (a.dials f) := by
  intro t n φ ha hm
  refine a.arc ?_ (fun u => hg u n ha hm) t
  intro x hx
  exact (stepper_lifts hf _).fst

variable [GenericTheory]

lemma dials_wide (hf : Kiosk.WideK P w f) : Kiosk.WideK P w (a.dials f) := by
  have id : readK (a.dials f) = fun p => a.run (stepper f p.2) p.1 := funext fun _ => a.dials_read ..
  refine ⟨⟨?_, ?_⟩, ?_, ?_⟩
  · rw [id]
    exact (a.lifts (D := fun p : K × KS2 => stepper f p.2)
      ((read_lifts hf).comp (.pair (.snd .id) (.snd (.fst .id))) (fun _ _ => trivial)) (.fst .id)).restrict _
  · rintro ⟨t, n⟩ _ φ ha hm
    let D := fun x u => stepper f (φ x).2 (u + (φ x).1)
    rw [id]
    have e x : a.run (D x) 0 = a.run (stepper f (φ x).2) (φ x).1 := a.at_zero ..
    simp_rw [← e]
    refine a.arc (fun x _ => (stepper_lifts hf _).comp (.add .id (.const _)) (fun _ _ => trivial)) ?_ 0
    intro u
    refine hf.reg.hol (u+t, n) trivial ((Arc.add (.const u) ha.fst).pair ha.snd) ?_
    intro x hx
    obtain ⟨ht, hn⟩ := mem_kBall_prod.mp (hm hx)
    refine mem_kBall_prod.mpr ⟨?_, hn⟩
    change High _ (u + (φ x).1 - (u+t))
    rwa [add_sub_add_left_eq_sub]
  · intro t j hj
    apply knob_ext; intro n
    change readK (a.dials f) (t+_, n) = readK (a.dials f) (t, n)
    rw [dials_read, dials_read]
    have h : (fun t => stepper f n (t + P * j)) = stepper f n :=
      funext fun u => congrArg (Knob.point n) (hf.per u j hj)
    exact congrFun ((a.shift (stepper f n) (P*j)).symm.trans (congrArg a.run h)) t
  · intro t n
    change Hol (stepper (a.dials f) n) _
    rw [stepper_dials]
    exact a.hol (stepper_lifts hf _) (fun u => hf.scan u n) t

end Comb
end

variable {S : Stage}

lemma flash_iff (t : K) :
    flash S T t ↔ ∃ j : K, IntK j ∧
      Price (T.r - T.β) (ftn*t - S.G.vertex - K.pi*j) := by
  unfold flash BandSpec.N
  refine exists_congr fun _ => and_congr_right fun _ => ⟨fun h => ?_, fun h => ?_⟩
  · zprice [h]
  · zprice [h]

lemma flash_move (hu : U.OK) (e : T.Allows U)
    {t u : K} (d : Price (U.l - life) (u - t))
    (h : flash S T u) : flash S U t := by
  rw [flash_iff] at h ⊢
  obtain ⟨j, hj, h⟩ := h
  refine ⟨j, hj, ?_⟩
  rw [show ftn*t - S.G.vertex - K.pi*j = ftn*u - S.G.vertex - K.pi*j - ftn*(u-t)
    by rw [mul_sub]; abel]
  zprice [d, h, e.buffer, hu.buffer.1, hu.narrow]

lemma compact_slice [GenericTheory] [IntegrationTheory] [TimeTheory]
    {f : Dials} (ht : T.OK) (hu : U.OK) (e : T.Allows U) (hf : CompactK S T f) :
    CompactK S U (((slice U).offset life).dials f) := by
  refine ⟨Comb.dials_wide _ hf.wide, Comb.dials_yaw _ hf.wide hf.yaw, fun n => ?_⟩
  change Flick _ _ (stepper _ n)
  rw [Comb.stepper_dials]
  refine ⟨slice_band hu (stepper_lifts hf.wide _) ((hf.flick n).band.hol.mono
    (sub_le_sub ht.top le_rfl)), fun t h => ?_⟩
  apply ((slice_thin hu).offset _).zero
  intro u d
  apply (hf.flick n).support
  exact fun g => h (flash_move hu e ((Price.mon _).of_abs_le (d.trans (le_abs_self _))) g)

/-! ### Projecting burdens -/

namespace Comb
variable (a b : Comb) (ν : Phase) (f g : Burden)

def project : Burden := (a.bulk ν f.1, (a.offset life).dials f.2)

lemma project_sub : (a.sub b).project ν f = a.project ν f - b.project ν f := rfl

lemma project_all : all.project ν f = f :=
  Prod.ext (bulk_all ν f.1) rfl

lemma project_add : a.project ν (f + g) = a.project ν f + a.project ν g := by
  refine Prod.ext (a.bulk_add ν f.1 g.1) (funext fun t => Prod.ext
    (funext fun n => congrFun ((a.offset life).add (fun u => (f.2 u).1 n) (fun u => (g.2 u).1 n)) t)
    (congrFun ((a.offset life).add (fun u => (f.2 u).2) (fun u => (g.2 u).2)) t))

lemma project_zero : a.project ν 0 = 0 :=
  by simpa using a.project_add ν 0 0

end Comb

section
variable {A R : Type} [Arcs A] [Reps A R]

lemma line_lifts {f : TField A} (hf : SmoothT f (shell gate 1))
    (ν θ) {y} (hy : Pad y) : Lifts (line ν f θ y) := by
  obtain ⟨_, h⟩ := hf.smooth
  unfold line
  simp only [stamp_apply, ktx_zero]
  exact (h.lifts.mono (subset_kThick ..)).comp
    (f := fun t => (θ + t • ν, ktx t y))
    (.pair (.add (.const _) (.smul .id (.const _))) (.post (.pair .id (.const _)) (lifts_ktx _)))
    (fun t _ => ⟨trivial, hy.mem t⟩)
end

variable {f : Burden}

/-- Both temporal bandwidths in their respective time frames. -/
structure Rates (ν : Phase) (q : ℝ) (f : Burden) : Prop where
  bulk (θ) {y} : Pad y → TimeHol q (line ν f.1 θ y)
  knobs (n) : TimeHol (q - life) (stepper f.2 n)

lemma stepper_neat (hf : NeatB ftn f) (n) : Lifts (stepper f.2 n) :=
  let ⟨_, h⟩ := hf.screen.smooth
  (h.lifts.mono (subset_kThick ..)).comp (.pair .id (.const _)) (fun _ _ => trivial)

lemma project_quiet {a : Comb} {ν : Phase}
    (h : ∀ θ, ∀ {y}, Pad y → a.run (line ν f.1 θ y) = 0)
    (g : ∀ n, (a.offset life).run (stepper f.2 n) = 0) :
    SameB ftn (a.project ν f) 0 :=
  ⟨fun _ _ hx => congrFun (h _ hx) _, funext fun t =>
    knob_ext (fun n => (Comb.dials_read ..).trans (congrFun (g n) t))⟩

lemma Rates.zero {ν : Phase} {q} : Rates ν q 0 :=
  ⟨fun _ _ _ => .zero, fun _ => .zero⟩

lemma Rates.add {ν : Phase} {q} {g : Burden} (hf : Rates ν q f) (hg : Rates ν q g) :
    Rates ν q (f + g) :=
  ⟨fun θ _ hy => (hf.bulk θ hy).add (hg.bulk θ hy), fun n => (hf.knobs n).add (hg.knobs n)⟩

lemma Rates.neg {ν : Phase} {q} (hf : Rates ν q f) : Rates ν q (-f) :=
  ⟨fun θ _ hy => (hf.bulk θ hy).neg, fun n => (hf.knobs n).neg⟩

lemma Rates.mono {ν : Phase} {q r} (hf : Rates ν q f) (e : q ≤ r) : Rates ν r f :=
  ⟨fun θ _ hy => (hf.bulk θ hy).mono e, fun n => (hf.knobs n).mono (sub_le_sub e le_rfl)⟩

lemma Rates.quiet [TimeTheory] {ν : Phase} {q} (hf : Rates ν q f) (nf : NeatB ftn f)
    (hu : U.OK) (high : U.lower) (e : q < U.l) :
    SameB ftn ((slice U).project ν f) 0 := by
  apply project_quiet
  · intro θ y hy
    rw [← Comb.offset_zero (slice U)]
    exact slice_slow hu high (line_lifts nf.smooth ν θ hy) (hf.bulk θ hy) (by simpa)
  · exact fun n => slice_slow hu high (stepper_neat nf n) (hf.knobs n) (sub_lt_sub_right e _)

lemma size_iff (ν : Phase) {v} :
    Size T v f ↔
      (∀ θ, ∀ {y}, Pad y → ∀ t, Price v (T.weight (ktx 0 y) • line ν f.1 θ y t)) ∧
      (∀ n t, Price v (T.N⁻¹ • stepper f.2 n t)) := by
  constructor
  · intro h
    refine ⟨?_, fun n t => h.screen (t, n)⟩
    intro θ y hy t
    rw [← weight_line T y t]
    exact h.bulk _ _ (hy.mem t)
  · rintro ⟨hb, hk⟩
    refine ⟨?_, fun p => hk p.2 p.1⟩
    intro θ x hx
    have w := weight_line T (ksp x) (x 0)
    rw [ktx_ksp] at w
    rw [w, ← line_back ν f.1 θ x]
    exact hb _ hx _

lemma Comb.Thin.size [GenericTheory] [IntegrationTheory] [TimeTheory]
    {a : Comb} {p v} (ha : a.Thin p)
    (ν : Phase) (nf : NeatB ftn f) (hf : Size T v f) : Size T v (a.project ν f) := by
  rw [size_iff ν] at hf ⊢
  unfold Comb.project
  constructor
  · intro θ y hy t
    simp only [Comb.bulk_line]
    rw [← congrFun (a.smul _ _) t]
    exact ha.price (LiftsOn.smul (.const _) (line_lifts nf.smooth _ _ hy)) (fun u _ => hf.1 θ hy u)
  · intro n t
    simp only [Comb.stepper_dials]
    rw [← congrFun ((a.offset life).smul _ _) t]
    exact (ha.offset _).price (LiftsOn.smul (.const _) (stepper_neat nf n)) (fun u _ => hf.2 n u)

/-! ### Couriers -/

variable [Tidy]

/-- A single packet at price v in source-size units. -/
structure Courier (R : Radio) (T : BandSpec) (v : ℝ) (f : Burden) : Prop where
  radio : R.OK
  ok : T.OK
  box : Boxed R.stage T f
  size : Size T v f

namespace Courier
variable {R : Radio} {v v' : ℝ} {g : Burden}

lemma neat (hf : Courier R T v f) : NeatB ftn f := hf.box.neat

lemma mono (hf : Courier R T v f) (e : v' ≤ v) : Courier R T v' f :=
  ⟨hf.radio, hf.ok, hf.box, hf.size.mono e⟩

variable [Solo] [Kiosk.Feedback] [BoxTheory]

lemma stage (hf : Courier R T v f) : R.stage.OK := hf.radio.tested.stage

lemma handle (hf : Courier R T v f) : Handling R.stage T := hf.radio.handling hf.ok

lemma weak (hf : Courier R T v f) : Weak (v - 10*life) f := hf.ok.weighing.weak hf.size

lemma zero (hr : R.OK) (ht : T.OK) : Courier R T v 0 :=
  ⟨hr, ht, (hr.handling ht).zero, SizeOn.zero⟩

lemma add (hf : Courier R T v f) (hg : Courier R T v g) : Courier R T v (f + g) :=
  ⟨hf.radio, hf.ok, hf.handle.add hf.box hg.box, hf.size.add hg.size⟩

lemma neg (hf : Courier R T v f) : Courier R T v (-f) := by
  refine ⟨hf.radio, hf.ok, ?_, hf.size.neg⟩
  simpa using hf.handle.smul hf.box (-1)

variable [ParcelTheory]

lemma band (hf : Courier R T v f) (θ) {y} (hy : Pad y) :
    TimeBand T.lower T.l T.h (line R.σ.ν f.1 θ y) :=
  hf.box.parcel.band hf.stage hf.ok θ 0 y (gate_sub_sea (hy.mem 0))

lemma rates (hf : Courier R T v f) : Rates R.σ.ν T.h f :=
  ⟨fun θ _ hy => (hf.band θ hy).hol, fun n => (hf.box.compact.flick n).band.hol⟩

variable [TimeTheory]

lemma miss (hf : Courier R T v f) (high : T.lower) (hu : U.OK)
    (miss : ¬ Touch T U) :
    SameB ftn ((slice U).project R.σ.ν f) 0 := by
  apply project_quiet
  · intro θ y hy
    rw [← Comb.offset_zero (slice U)]
    exact slice_miss hf.ok high hu miss (line_lifts hf.neat.smooth _ _ hy)
      (by simpa using hf.band θ hy)
  · exact fun n => slice_miss hf.ok high hu miss (stepper_neat hf.neat n)
      (hf.box.compact.flick n).band

lemma project [IntegrationTheory] [GenericTheory]
    (hf : Courier R T v f) (hu : U.OK) (e : T.Allows U) :
    Courier R U v ((slice U).project R.σ.ν f) :=
  ⟨hf.radio, hu, (hf.radio.handling hu).make
      (parcel_slice hf.stage hf.ok hu e hf.box.parcel)
      (compact_slice hf.ok hu e hf.box.compact)
      (Comb.sym _ _ hf.neat.symm) (Comb.invt _ _ hf.neat.invt)
      (Comb.dials_even _ hf.neat.evenK),
    hf.ok.weighing.relax hu e.freq ((slice_thin hu).size _ hf.neat hf.size)⟩

end Courier

end

section

open ZoomCalc Wave Wave.Lab Kin

/-! ## Iteration setup

### Shelving schedule

We shelf and re-shelf with lengths ε halving. On each move:
raise the frequency-scale margin, raise the low cutoff,
and expend both types of buffer. -/

variable {n : ℕ} {T U : BandSpec}

def mesh (n : ℕ) : ℝ := (1/2)^n
def neck (n : ℕ) : ℝ := 14 - mesh n

lemma mesh_pos (n) : 0 < mesh n := pow_pos (by norm_num) _
lemma mesh_le (n) : mesh n ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
lemma mesh_step (n) : mesh (n+1) = mesh n * (1/2) := pow_succ ..

variable [Request] [Design] [Block]

def base (n : ℕ) : ℝ := s 460 + 1 - mesh n
def width (n : ℕ) : ℝ := s 445 + 22 - 20 * mesh n

lemma base_step (n) : base n < base (n+1) := by
  unfold base; rw [mesh_step]; linarith [mesh_pos n]
lemma base_min (n) : s 460 ≤ base n := by unfold base; linarith [mesh_le n]
lemma base_lt (n) : base n < pitchExp := by unfold base pitchExp; zprice [mesh_pos n]

/-- Buffer bounds in round n. -/
structure Reserve (n : ℕ) (T : BandSpec) : Prop where
  ok : T.OK
  low : base n ≤ T.l
  narrow : T.h ≤ T.l + mesh n
  offset : T.r = T.h + 4 * (1 - mesh n)
  buffer : T.β ≤ width n
  gap : T.j ≤ neck n

/-- Settings used right after shelving (before a solve step). -/
structure Shelf (n : ℕ) (U : BandSpec) : Prop extends Reserve n U where
  shelf_buffer : U.β = width n - mesh n
  shelf_gap : U.j = neck n - mesh n
  bottom : U.lower = false → U.h = base n

lemma shelf (n) (b : Bool) {l h : ℝ} (lo : base n ≤ l) (lh : l ≤ h)
    (hi : h ≤ pitchExp) (dist : h ≤ l + mesh n)
    (bt : b = false → h = base n) :
    Shelf n ⟨l, h, neck n - mesh n, width n - mesh n, h + 4 * (1 - mesh n), b⟩ := by
  have m := mesh_pos n
  have M := mesh_le n
  refine ⟨⟨?_, lo, dist, rfl, sub_le_self _ m.le, sub_le_self _ m.le⟩, rfl, rfl, bt⟩
  refine ⟨?_, lh, ?_, ?_, hi, ⟨?_, ?_⟩, ?_⟩
  · dsimp; linarith
  · dsimp; linarith
  · dsimp; linarith [base_min n]
  · dsimp [width]; linarith
  · dsimp [width]; zprice [m]
  · constructor <;> dsimp [neck] <;> linarith

namespace Shelf

lemma allows (hu : Shelf (n+1) U) (ht : Reserve n T) (meet : Touch T U) :
    T.Allows U := by
  have m := mesh_pos n
  have h : U.h ≤ T.h + mesh n := by
    by_cases high : U.lower
    · linarith only [meet.2 high, hu.narrow, mesh_step n, m]
    rw [hu.bottom (Bool.eq_false_iff.mpr high)]
    have e := ht.low.trans ht.ok.span
    unfold base at e ⊢
    linarith [mesh_step n]
  constructor
  · linarith only [meet.1, ht.offset, ht.narrow, hu.offset, mesh_step n, m]
  · apply ht.gap.trans
    rw [hu.shelf_gap]
    unfold neck; linarith [mesh_step n]
  · have hb := ht.buffer
    rw [hu.shelf_buffer]
    unfold width at hb ⊢
    linarith only [hb, m, h, ht.offset, hu.offset, mesh_step n]

lemma widen (hu : Shelf n U) : Reserve n (U.widen (neck n) (width n)) := by
  refine ⟨?_, hu.low, hu.narrow, hu.offset, le_refl _, le_refl _⟩
  have k := hu.ok
  refine ⟨k.narrow, k.span, k.freq, k.high, k.top, ⟨k.buffer.1.trans hu.buffer, ?_⟩,
    k.neck.1.trans hu.gap, ?_⟩
  · change width n ≤ s 446
    unfold width; zprice [mesh_pos n]
  · change neck n ≤ 15
    unfold neck; linarith [mesh_pos n]

lemma gap_lt (hu : Shelf n U) : U.j < neck n := by rw [hu.shelf_gap]; exact sub_lt_self _ (mesh_pos n)
lemma buffer_lt (hu : Shelf n U) : U.β < width n := by
  rw [hu.shelf_buffer]; exact sub_lt_self _ (mesh_pos n)

lemma low_bound (hu : Shelf n U) (h : U.lower = false) : U.r ≤ s 461 := by
  rw [hu.offset, hu.bottom h]
  unfold base; zprice [mesh_pos n]

end Shelf

/-- Split into shelves and recombine by additivity. -/
lemma split_shelves (n : ℕ) {A : Type} [AddGroup A] (f : Comb → A) (P : A → Prop)
    (sub : ∀ a b, f (a.sub b) = f a - f b)
    (add : ∀ {x y}, P x → P y → P (x+y))
    (step : ∀ U, Shelf n U → P (f (slice U))) :
    P (f .all) := by
  have m := mesh_pos n
  have endpt := base_lt n
  have start : P (f (cap (base n))) := by
    rw [cap, ite_eq_right endpt.ne]
    exact step _ (shelf n false le_rfl le_rfl endpt.le (by linarith) (fun _ => rfl))
  have next (k : ℕ) : ∀ x, base n ≤ x → x ≤ pitchExp →
      x ≤ base n + k * mesh n → P (f (cap x)) := by
    induction k with
    | zero =>
      intro x lo _ e
      rw [le_antisymm (by simpa using e) lo]
      exact start
    | succ k ih =>
      intro x lo hi e
      let y := base n + k * mesh n
      by_cases xy : x ≤ y
      · exact ih _ lo hi xy
      have yx := lt_of_not_ge xy
      have by' : base n ≤ y := le_add_of_nonneg_right (mul_nonneg (Nat.cast_nonneg _) m.le)
      have a := ih y by' (yx.le.trans hi) le_rfl
      have dist : x ≤ y + mesh n := by simpa only [Nat.cast_succ, add_mul, one_mul,
        ← add_assoc] using e
      have b : P (f ((cap x).sub (.lp y))) :=
        step _ (shelf n true by' yx.le hi dist (by simp))
      rw [sub] at b
      rw [cap, ite_eq_right (yx.trans_le hi).ne] at a
      simpa only [sub_add_cancel] using add b a
  obtain ⟨k, hk⟩ := exists_nat_gt ((pitchExp - base n) / mesh n)
  have h := next k _ endpt.le le_rfl (by linarith [(div_lt_iff₀ m).mp hk])
  simpa only [cap, ite_eq_left] using h

end

/-!
### Dispatch

Two formats for our iteration in ADS qpre. `Hash` allows any finite sums
of high couriers with a reserve. `Hush` indicates low frequencies, in
the format of the screen servo, with an auxiliary temporal width test.
We can re-shelve a hash, converting the bottom to hush. Relations to
the literal projections need hold just on the working shell.
-/

open ZoomCalc Wave Wave.Lab Kin
open scoped Matrix FastAdd
open Echo

variable [Request] [Design] [Block] [Loom] [Tidy]
variable {R : Radio} {X : Plan} {T U : BandSpec} {f g : Burden} {n : ℕ} {v v' : ℝ}

abbrev desk (R : Radio) (X : Plan) := R.stage.refinery X
abbrev scope (R : Radio) (X : Plan) := (desk R X).single 0

/-- Setup for a pulse. -/
structure Setup (R : Radio) (X : Plan) : Prop where
  radio : R.OK
  enable : Enabled R.q (s 486) R.P R.σ R.p (some R.marks) R.χ
  valid : (desk R X).Valid 14
  refines : X.Refines R.P
  deep (t) : Price (s 450) (K.sin t) → Price (s 480) (X.s.L t)

structure Hush (R : Radio) (X : Plan) (n : ℕ) (v : ℝ) (f : Burden) : Prop where
  setup : Setup R X
  scope_bulk : (scope R X).Full 14 v (fun _ => f.1)
  scope_knobs : (scope R X).Knows v (fun _ => f.2)
  neat : NeatB ftn f
  rates : Rates R.σ.ν (base n) f

inductive Hash (R : Radio) (n : ℕ) (v : ℝ) : Burden → Prop
  | packet {T : BandSpec} {f : Burden} : Courier R T v f → Reserve n T → T.lower → Hash R n v f
  | zero : Hash R n v 0
  | add {f g : Burden} : Hash R n v f → Hash R n v g → Hash R n v (f + g)

lemma Hash.mono (hf : Hash R n v f) (e : v' ≤ v) : Hash R n v' f := by
  induction hf with
  | packet c r h => exact .packet (c.mono e) r h
  | zero => exact .zero
  | add _ _ ih jh => exact .add ih jh

omit [Loom] [Tidy] in
lemma mass : Hear.Mass ftn := .inl rfl

omit [Loom] [Tidy] in
lemma room : 2*ftn < 1 := by zprice +sign []

omit [Tidy] in
lemma ops [BridgeTheory] : BurdenOps ftn := burden_ops (mon_pos _) room

lemma Hash.neat [BridgeTheory] (hf : Hash R n v f) : NeatB ftn f := by
  induction hf with
  | packet c => exact c.neat
  | zero => exact ops.neat_zero
  | add _ _ ih jh => exact ops.neat_add ih jh

lemma Setup.s_valid [HearTheory] (s : Setup R X) : (scope R X).Valid 14 :=
  s.valid.valid_single .zero

namespace Hush

lemma knows (hf : Hush R X n v f) : (desk R X).Knows v f.2 :=
  hf.scope_knobs.knows () trivial

lemma next (hf : Hush R X n v f) : Hush R X (n+1) v f :=
  ⟨hf.setup, hf.scope_bulk, hf.scope_knobs, hf.neat, hf.rates.mono (base_step n).le⟩

variable [HearTheory]

lemma full (hf : Hush R X n v f) : (desk R X).Full 14 v f.1 :=
  hf.scope_bulk.eval hf.setup.s_valid mass () trivial

lemma make (s : Setup R X) (nf : NeatB ftn f) (rate : Rates R.σ.ν (base n) f)
    (bulk : (desk R X).Full 14 v f.1) (knobs : (desk R X).Knows v f.2) : Hush R X n v f :=
  ⟨s, bulk.field_single s.valid mass _, knobs.knows_single _, nf, rate⟩

lemma mono (hf : Hush R X n v f) (e : v' ≤ v) : Hush R X n v' f :=
  ⟨hf.setup, hf.scope_bulk.mono e, hf.scope_knobs.mono e, hf.neat, hf.rates⟩

variable [BridgeTheory]

lemma zero (s : Setup R X) : Hush R X n v 0 :=
  ⟨s, .zero s.s_valid mass, .zero s.s_valid, ops.neat_zero, .zero⟩

lemma add (hf : Hush R X n v f) (hg : Hush R X n v g) : Hush R X n v (f + g) :=
  ⟨hf.setup, hf.scope_bulk.add hg.scope_bulk hf.setup.s_valid mass,
    hf.scope_knobs.add hg.scope_knobs hf.setup.s_valid,
    ops.neat_add hf.neat hg.neat, hf.rates.add hg.rates⟩

lemma neg (hf : Hush R X n v f) : Hush R X n v (-f) :=
  ⟨hf.setup, hf.scope_bulk.neg hf.setup.s_valid mass, hf.scope_knobs.neg hf.setup.s_valid,
    ops.neat_neg hf.neat, hf.rates.neg⟩

end Hush

lemma Setup.seating (s : Setup R X) : Seating ftn R.Q :=
  ⟨mon_pos _, s.valid.axes⟩

lemma Setup.transfer [BridgeTheory] (s : Setup R X) : Transfer ftn R.Q :=
  Kin.transfer s.seating

lemma Setup.cabin [BridgeTheory] (s : Setup R X) : CabinOps ftn R.Q :=
  cabin_ops s.seating room

lemma Hush.wide [BridgeTheory] [HearTheory] [HearReelTheory] (hf : Hush R X n v f) :
    Kiosk.Wide Kiosk.cycle R.q.width (innerB ftn R.Q f) :=
  ⟨(hf.full.mantle.innerF hf.setup.valid).wide,
    (hf.setup.valid.knows_cabin_iff.mp hf.knows).1,
    (hf.setup.cabin.inward hf.neat).1.sym⟩

section
omit [Tidy]
variable (m : K) (Q : KMat 3 3)

lemma innerB_zero : innerB m Q 0 = 0 := by
  refine Prod.ext (funext fun y => ?_) rfl
  simp [innerB, innerF]

lemma innerF_add (f g) : innerF m Q (f+g) = innerF m Q f + innerF m Q g := by
  funext y
  simp [innerF, mul_add, add_mul, smul_add]

lemma innerB_add (f g) : innerB m Q (f+g) = innerB m Q f + innerB m Q g :=
  Prod.ext (innerF_add ..) rfl

lemma outerB_add (f g) : outerB m Q (f+g) = outerB m Q f + outerB m Q g := by
  refine Prod.ext ?_ rfl
  funext θ x
  simp only [outerB, Prod.fst_add, Pi.add_apply, outerF]
  split <;> simp [mul_add, add_mul, smul_add]

end

/-! ### Entering the refined range -/

namespace Setup
variable (cfg : Setup R X)
include cfg

lemma validX : X.Valid (s 486) := cfg.valid.plan

lemma scanWidth_mono (t : K) : Hear.scanWidth R.P t ≤ Hear.scanWidth X t := by
  obtain ⟨p, hp⟩ := cfg.enable.valid.strip.width.exactAt (ftn*t)
  obtain ⟨q, hq⟩ := cfg.validX.strip.width.exactAt (ftn*t)
  unfold Hear.scanWidth
  rw [exactPrice_iff_valZ.mp hp, exactPrice_iff_valZ.mp hq,
    EReal.toReal_coe, EReal.toReal_coe, cfg.refines.tier]
  zprice [cfg.refines.strip (ftn*t), hp, hq]

end Setup

variable [Solo]

lemma clear_mono {t p q} (h : R.Clear t p) (e : p ≤ q) : R.Clear t q := by
  have i := disc_anti (x := ftn*t) (add_le_add_right e life)
  exact ⟨h.scan.mono e, h.sig.1.mono i, fun M g j => (h.sig.2 M g j).mono i⟩

variable [Kiosk.Feedback] [BoxTheory]

namespace Setup
variable (cfg : Setup R X)
include cfg

lemma tested : R.Tested := cfg.radio.tested

lemma clear (t) : R.Clear t (Hear.scanWidth X t) :=
  clear_mono (cfg.tested.clear' t) (cfg.scanWidth_mono t)

lemma scan_lb (t) : -life ≤ Hear.scanWidth X t :=
  (cfg.tested.lower t).trans (cfg.scanWidth_mono t)

variable [HearReelTheory]

lemma scan_of_flick {A : Type} [AddCommGroup A] [Module K A] [Prices A] [Arcs A] [Cart A]
    {f : K → A} (ht : T.OK) (bottom : T.r ≤ s 461) (hf : Flick R.stage T f) (t) :
    Hol f (disc (Hear.scanWidth X t) t) := by
  by_cases w : T.h - life ≤ Hear.scanWidth X t
  · exact hf.band.hol.mono w t
  -- If this disc sees the pulse, the selected width is narrow enough.
  refine (Hol.const 0).congr (fun u d => (hf.support u ?_).symm)
  rintro ⟨j, hj, flash⟩
  have hd := near_disc cfg.tested.stage ht cfg.validX cfg.deep hj flash
    ((cfg.valid.scan_disc t u).mp d)
  apply w
  obtain ⟨q, hq⟩ := cfg.validX.strip.width.exactAt (ftn*t)
  unfold Hear.scanWidth
  rw [exactPrice_iff_valZ.mp hq, EReal.toReal_coe]
  zprice [hd.le hq.low, cfg.validX.tier.1, ht.freq, bottom]

lemma hush [XferTheory] [HearTheory] [ParcelTheory]
    (sh : Shelf n T) (lo : T.lower = false)
    (hf : Boxed R.stage T f) (wf : Weak v f) :
    Hush R X n v f := by
  have c : Courier R T v f := ⟨cfg.radio, sh.ok, hf, sh.ok.weighing.size wf⟩
  refine Hush.make cfg hf.neat (c.rates.mono (sh.bottom lo).le)
    (hf.parcel.full cfg.tested.stage sh.ok (sh.low_bound lo) cfg.valid cfg.refines cfg.deep wf.bulk)
    (cfg.valid.knows_cabin_iff.mpr ⟨hf.compact.wide, wf.screen, ?_, ?_⟩)
  · change Kiosk.YawK X.p _
    rw [cfg.refines.tier]; exact hf.compact.yaw
  · exact fun t n => cfg.scan_of_flick sh.ok (sh.low_bound lo) (hf.compact.flick n) t

end Setup

/-! ### Shelving a hash -/

namespace Hash

lemma neg (hf : Hash R n v f) : Hash R n v (-f) := by
  induction hf with
  | packet c r h => exact .packet c.neg r h
  | zero => rw [neg_zero]; exact .zero
  | add _ _ ih jh => rw [neg_add]; exact .add ih jh

lemma weak (hf : Hash R n v f) : Weak (v - 10*life) f := by
  induction hf with
  | packet c => exact c.weak
  | zero => exact .zero
  | add _ _ ih jh => exact ih.add jh

lemma wide (hf : Hash R n v f) :
    Kiosk.Wide Kiosk.cycle R.q.width (innerB ftn R.Q f) := by
  induction hf with
  | packet c => exact c.handle.wideF c.box
  | zero => rw [innerB_zero]; exact .zero
  | add _ _ ih jh => rw [innerB_add]; exact ih.add jh

lemma shelf [ParcelTheory] [GenericTheory] [IntegrationTheory] [TimeTheory]
    (hf : Hash R n v f) (hr : R.OK) (hu : Shelf (n+1) U) :
    ∃ g, Courier R U v g ∧ SameB ftn g ((slice U).project R.σ.ν f) := by
  induction hf with
  | @packet T _ c r h =>
    by_cases meet : Touch T U
    · exact ⟨_, c.project hu.ok (hu.allows r meet), .refl ..⟩
    · exact ⟨0, .zero hr hu.ok, (c.miss h hu.ok meet).symm⟩
  | zero =>
    rw [Comb.project_zero]
    exact ⟨0, .zero hr hu.ok, .refl ..⟩
  | add _ _ ih jh =>
    obtain ⟨x, c, e⟩ := ih
    obtain ⟨y, d, e'⟩ := jh
    rw [Comb.project_add]
    exact ⟨x+y, c.add d, e.add e'⟩

end Hash

/-! ## Iteration

Algebraic heart of the pulse solve, taking as input compatibility
of shelves. We price a split at `v` if its hash has size price v
and the hush has (ordinary) price v − 10 life.
-/

def Split (R : Radio) (X : Plan) (n : ℕ) (v : ℝ) (f : Burden) : Prop :=
  ∃ l d, Hush R X n (v - 10*life) l ∧ Hash R n v d ∧ SameB ftn (l + d) f

/-- Exact conservation conditions. -/
structure Warrant (R : Radio) (f : Burden) : Prop where
  neat : NeatB ftn f
  aligned : Kiosk.Compatible R.σ R.Q R.state f

/-- The compatibility estimate we need. Projecting a compatible
residual onto a new high shelf gives compatibility up to high price. -/
def ReliablePost (R : Radio) (X : Plan) : Prop :=
  ∀ {n v v' l d U g},
    Hush R X n v' l → Hash R n v d → Warrant R (l+d) →
    Shelf (n+1) U → U.lower → Courier R U v g →
    SameB ftn g ((slice U).project R.σ.ν (l+d)) →
    R.Compat U (v + s 451) g

omit [BoxTheory] [Kiosk.Feedback] [Solo] in
lemma Split.replace (p : Split R X n v f) (e : SameB ftn f g) : Split R X n v g :=
  let ⟨_, _, h, k, b⟩ := p
  ⟨_, _, h, k, b.trans e⟩

variable [BridgeTheory]

namespace Setup

variable (cfg : Setup R X)
include cfg

lemma negate (w : Warrant R f) : Warrant R (-f) := by
  have h := cfg.cabin.aligned_smul cfg.tested.quiet.neat w.neat w.aligned (-1)
  rw [neg_one_smul] at h
  exact ⟨ops.neat_neg w.neat, h⟩

variable [CollarTheory]

omit [BridgeTheory] in
lemma ledger : Kiosk.Ledger R.panel R.σ R.Q R.state :=
  CollarTheory.ledger cfg.tested.quiet.toInside

omit [BridgeTheory] in
lemma residual : Kiosk.Residual R.panel R.σ R.Q R.state R.χ :=
  cfg.ledger.residual cfg.tested.quiet.tone

omit [BridgeTheory] in
lemma op_zero : SameB ftn (R.op 0) 0 := cfg.residual.dLoad_zero

omit [BridgeTheory] in
lemma op_add {h j} (th : R.Tangent h) (tj : R.Tangent j) :
    SameB ftn (R.op (h+j)) (R.op h + R.op j) :=
  cfg.residual.dLoad_add th tj

/-- What remains is still exactly compatible. -/
lemma remainder (w : Warrant R f) {h} (th : R.Tangent h)
    (e : SameB ftn (R.op h + g) f) (ng : NeatB ftn g) : Warrant R g := by
  have nh := cfg.residual.dLoad_neat th
  have eq := e.symm.sub (.refl _ (R.op h))
  rw [add_sub_cancel_left] at eq
  exact ⟨ng, cfg.cabin.aligned_congr cfg.tested.quiet.neat (ops.neat_sub w.neat nh) ng
    (cfg.cabin.aligned_sub cfg.tested.quiet.neat w.neat nh w.aligned
      (CollarTheory.aligned_dLoad cfg.tested.quiet th)) eq⟩

end Setup

variable [HearTheory]

omit [BoxTheory] [Kiosk.Feedback] [Solo] in
lemma Split.add (p : Split R X n v f) (q : Split R X n v g) : Split R X n v (f+g) := by
  obtain ⟨_, _, h, k, e⟩ := p
  obtain ⟨_, _, h', k', e'⟩ := q
  refine ⟨_, _, h.add h', k.add k', ?_⟩
  rw [add_add_add_comm]
  exact e.add e'

lemma Split.neg (p : Split R X n v f) : Split R X n v (-f) := by
  obtain ⟨_, _, h, k, e⟩ := p
  exact ⟨_, _, h.neg, k.neg, by rw [← neg_add]; exact e.neg⟩

omit [BridgeTheory] [HearTheory] in
/-- One improvement step on an individual high shelf. -/
lemma high_step [Shuttle]
    (sh : Shelf n T) (high : T.lower) (c : Courier R T v f)
    (compat : R.Compat T (v+s 451) f) :
    ∃ h, R.Fixed h ∧ Hash R n (v-10*life) h ∧ Hash R n (v+s 440) (f - R.op h) := by
  let U := T.widen (neck n) (width n)
  have ru : Reserve n U := sh.widen
  obtain ⟨h, hfix, hbox, cost, res⟩ :=
    Shuttle.solve c.radio sh.ok high c.box c.size compat _ _ sh.gap_lt sh.buffer_lt ru.ok
  have service := c.radio.service ru.ok high
  refine ⟨h, hfix, .packet ⟨c.radio, ru.ok, hbox, ru.ok.weighing.size cost⟩ ru high, ?_⟩
  have box := (c.radio.handling ru.ok).sub (c.handle.widen sh.gap sh.buffer ru.ok c.box)
    (service.boxed_op hbox hfix.tangent)
  refine .packet ⟨c.radio, ru.ok, box, ?_⟩ ru high
  rw [show f - R.op h = -(R.bare h - f) - (R.op h - R.bare h) by abel]
  exact (sh.ok.weighing.relax ru.ok le_rfl res.neg).sub
    (ru.ok.weighing.size ((service.tiny hbox cost).mono (by zprice [])))

/-- Solve increment, low increment, and new hash. -/
def Step (R : Radio) (X : Plan) (n : ℕ) (v : ℝ) (f : Burden) :=
  ∃ h l d, R.Fixed h ∧ Hash R (n+1) (v-10*life) h ∧
    Hush R X (n+1) (v-10*life) l ∧ Hash R (n+1) (v+s 440) d ∧
    SameB ftn (R.op h + (l + d)) f

variable [CollarTheory]

lemma Step.add (p : Step R X n v f) (q : Step R X n v g) : Step R X n v (f+g) := by
  obtain ⟨_, _, _, a, b, c, d, e⟩ := p
  obtain ⟨_, _, _, a', b', c', d', e'⟩ := q
  have cfg := c.setup
  refine ⟨_, _, _, cfg.tested.fixed_add a a', b.add b', c.add c', d.add d', ?_⟩
  apply ((cfg.op_add a.tangent a'.tangent).add (.refl ..)).trans
  conv_lhs => arg 2; rw [add_add_add_comm]
  rw [add_add_add_comm]
  exact e.add e'

variable [Shuttle] [HearReelTheory] [ParcelTheory] [XferTheory]
  [TimeTheory] [GenericTheory] [IntegrationTheory]

lemma improve (compat : ReliablePost R X) {l}
    (hl : Hush R X n v' l) (hd : Hash R n v f) (w : Warrant R (l+f)) :
    Step R X n v f := by
  have cfg := hl.setup
  rw [← Comb.project_all R.σ.ν f]
  refine split_shelves (n+1) (fun a => a.project R.σ.ν f) _ (fun _ _ => rfl) Step.add ?_
  intro U sh
  obtain ⟨g, c, e⟩ := hd.shelf cfg.radio sh
  by_cases high : U.lower
  · have quiet := hl.rates.quiet hl.neat sh.ok high ((base_step n).trans_le sh.low)
    have fee := compat hl hd w sh high c (by
      rw [Comb.project_add]; simpa using quiet.symm.add e)
    obtain ⟨h, a, b, d⟩ := high_step sh high c fee
    exact ⟨_, _, _, a, b, .zero cfg, d, by simpa using e⟩
  · exact ⟨_, _, _, cfg.tested.fixed_zero, .zero, cfg.hush sh (by simpa using high) c.box c.weak,
      .zero, by simpa using cfg.op_zero.add e⟩

def budget (v : ℝ) (n : ℕ) := v + n * (s 440 : ℝ)

/-- The solution so far, with accumulated low leak and remaining error. -/
structure Message (R : Radio) (X : Plan) (v : ℝ) (f : Burden) (n : ℕ) where
  high : Burden
  low : Burden
  error : Burden
  fixed : R.Fixed high
  hush : Hush R X n (v-10*life) low
  hash : Hash R n (budget v n) error
  eqn : SameB ftn (R.op high + (low + error)) f

def Message.Next (x : Message R X v f n) (y : Message R X v f (n+1)) : Prop :=
  Hash R (n+1) (budget v n - 10*life) (y.high - x.high) ∧
    Hush R X (n+1) (budget v n - 10*life) (y.low - x.low)

lemma Message.step (x : Message R X v f n)
    (compat : ReliablePost R X) (w : Warrant R f) : ∃ y, x.Next y := by
  have cfg := x.hush.setup
  have w' := cfg.remainder w x.fixed.tangent x.eqn (ops.neat_add x.hush.neat x.hash.neat)
  obtain ⟨h, l, d, a, b, c, e, g⟩ := improve compat x.hush x.hash w'
  have min : v ≤ budget v n := by
    unfold budget; exact le_add_of_nonneg_right (mul_nonneg (Nat.cast_nonneg _) (by zprice []))
  rw [show budget v n + s 440 = budget v (n+1) by
    unfold budget; rw [Nat.cast_add, Nat.cast_one, add_mul, one_mul, add_assoc]] at e
  have eqn : SameB ftn (R.op (x.high+h) + (x.low+l + d)) f := by
    apply ((cfg.op_add x.fixed.tangent a.tangent).add (.refl ..)).trans
    rw [add_assoc x.low, add_add_add_comm, add_assoc]
    exact ((SameB.refl ..).add ((SameB.refl ..).add g)).trans x.eqn
  refine ⟨⟨_, _, _, cfg.tested.fixed_add x.fixed a,
    x.hush.next.add (c.mono (sub_le_sub min le_rfl)), e, eqn⟩, ?_⟩
  simp only [Next, add_sub_cancel_left]; exact ⟨b, c⟩

structure Series (R : Radio) (X : Plan) (v : ℝ) (f : Burden) where
  seq : ∀ n, Message R X v f n
  init : (seq 0).high = 0
  step : ∀ n, (seq n).Next (seq (n+1))

theorem iterate (compat : ReliablePost R X) (w : Warrant R f)
    (p : Split R X 0 v f) : Nonempty (Series R X v f) := by
  obtain ⟨l, d, c, e, g⟩ := p
  have cfg := c.setup
  let seq : ∀ n, Message R X v f n :=
    Nat.rec ⟨_, _, d, cfg.tested.fixed_zero, c, by simpa [budget] using e, by simpa using cfg.op_zero.add g⟩
      (fun _ x => (x.step compat w).choose)
  exact ⟨⟨seq, rfl, fun n => ((seq n).step compat w).choose_spec⟩⟩

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Screen.Pulse.Telegraph
