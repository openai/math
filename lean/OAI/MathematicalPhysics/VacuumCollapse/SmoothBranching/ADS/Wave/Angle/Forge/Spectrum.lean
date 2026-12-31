module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.Angle.API
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.Angle.Forge.Cloud
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.Angle.Kernel
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.KS2.CommonEmptyPeterKLap
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ZMerge
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseZPrice
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ZMove
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.KArith
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.WaveTrig
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.KTropic

/-!
# Spectral infrastructure and inverse Funk packets

Internal proof for angular synthesis (ADS `isynth`).
We use spectral multipliers in a generous fixed range. All
reconstructions in our argument also fit within this cutoff. The
second half of the file is devoted specifically to the Funk packets.
It makes the link between cloud assays, band filters on the spectrum,
the estimates in `Kernel`, and the classes of profile we test.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.Angle.Forge

set_option autoImplicit false

@[expose] public section
noncomputable section
open scoped ZoomCalc.ZMerge ZoomCalc.ZMove.Side ZoomCalc.ZRead KArith

section
open ZoomCalc KS2

attribute [local zread] ZMerge.reads_sum

variable [Request] [Design] [Block]

def cutoff := K.floor (mon (-2))

abbrev rack := ticks cutoff

def filterBy (a : K → K) (f : KS2 → K) (x : KS2) :=
  ∫ᶻ b, a b * project b f x ∂rack

def Has (f : KS2 → K) (b : K) := project b f ≠ 0

/-- Spectral restriction. -/
structure Thin (P : K → Prop) (f : KS2 → K) : Prop where
  lifts : Lifts f
  support {b} : b ∈ labels → Has f b → P b

abbrev Stock := Thin (· ∈ rack.set)

abbrev Leg (b : K) := IntK (b/2)

variable {P Q : K → Prop} {f g : KS2 → K} {a : K → K}
variable {b : K}

theorem cutoff_exact : ExactPrice (-2) cutoff :=
  floor_exact (by zprice []) (by norm_num)

theorem cutoff_int : IntK cutoff := .floor _

theorem cutoff_pos : 0 < cutoff :=
  lt_of_le_of_ne' (IntK.zero.le_floor_iff.mpr (mon_pos _).le) cutoff_exact.ne_zero

theorem cutoff_big {p : ℝ} (h : Price p b) (hp : -2 < p) : b ≤ cutoff := by
  zprice +sign [cutoff_pos, cutoff_exact, h, hp]

theorem rack_price (hb : b ∈ rack.set) : Price (-2) b := by
  obtain ⟨-, u, v⟩ := mem_ticks.mp hb
  zprice +sign [u, v, cutoff_exact]

theorem label (hb : b ∈ rack.set) : b ∈ labels :=
  ⟨(mem_ticks.mp hb).2.1, (mem_ticks.mp hb).1⟩

theorem rack_mass [IntegrationTheory] : Price (-2) rack.mass := by
  rw [rack, ticks, grid_mass IntK.zero cutoff_int (add_nonneg cutoff_pos.le zero_le_one)]
  zprice [cutoff_exact]

theorem leg_iff : Leg b ↔ K.cos (K.pi*b) = 1 := by
  rw [K.cos_eq_one_iff]
  refine ⟨fun h => ⟨_, h, by karith⟩, ?_⟩
  rintro ⟨n, h, e⟩
  have g : b/2 = n :=
    mul_left_cancel₀ K.pi_pos.ne' (by karith [e])
  rwa [Leg, g]

theorem proj_add (b : K) (f g : KS2 → K) :
    project b (f+g) = project b f + project b g := by
  funext x
  simp only [project, Pi.add_apply, smul_add, integralZ_add]

theorem proj_sub (b : K) (f g : KS2 → K) :
    project b (f-g) = project b f - project b g := by
  funext x
  simp only [project, Pi.sub_apply, smul_sub, integralZ_sub]

theorem proj_mul (b z : K) (f : KS2 → K) :
    project b (z • f) = z • project b f := by
  funext x
  simp only [Pi.smul_apply, project, smul_eq_mul]
  zmerge kProb2
  exact fun _ _ => mul_left_comm ..

namespace Thin

theorem off (hf : Thin P f) (hb : b ∈ labels) (h : ¬ P b) :
    project b f = 0 :=
  not_ne_iff.mp (mt (hf.support hb) h)

theorem mono (hf : Thin P f) (h : ∀ b ∈ labels, P b → Q b) :
    Thin Q f :=
  ⟨hf.lifts, fun {_} hb a => h _ hb (hf.support hb a)⟩

theorem mk' (l : Lifts f) (h : ∀ b ∈ labels, ¬ P b → project b f = 0) :
    Thin P f :=
  ⟨l, fun {_} hb a => of_not_not (mt (h _ hb) a)⟩

theorem add (hf : Thin P f) (hg : Thin P g) : Thin P (f+g) :=
  mk' (hf.lifts.add hg.lifts) fun _ hb h => by
    rw [proj_add, hf.off hb h, hg.off hb h, add_zero]

theorem sub (hf : Thin P f) (hg : Thin P g) : Thin P (f-g) :=
  mk' (hf.lifts.sub hg.lifts) fun _ hb h => by
    rw [proj_sub, hf.off hb h, hg.off hb h, sub_self]

theorem smul (hf : Thin P f) (z : K) : Thin P (z • f) :=
  mk' ((LiftsOn.const z).smul hf.lifts) fun _ hb h => by
    rw [proj_mul, hf.off hb h, smul_zero]

end Thin

theorem filter_add (a : K → K) (f g : KS2 → K) :
    filterBy a (f+g) = filterBy a f + filterBy a g := by
  funext x; simp only [filterBy, proj_add, Pi.add_apply, mul_add, integralZ_add]

theorem filter_mul (a : K → K) (f : KS2 → K) (z : K) :
    filterBy a (z • f) = z • filterBy a f := by
  funext x; simp only [filterBy, proj_mul, Pi.smul_apply, smul_eq_mul]
  zmerge rack; exact fun _ _ => mul_left_comm ..

variable [KS2.Peter]

private theorem peter : PeterOn K := Peter.forTarget _

theorem lifts_kernel (b : K) (x : KS2) : Lifts (kernel b x) :=
  (Peter.kernel_deg b x).1

theorem proj_twice (l : Lifts f) {b c : K} :
    project b (project c f) = if b = c then project c f else 0 :=
  peter.project_of_deg (peter.project_deg l c) b

theorem proj_ext (l : Lifts f) (m : Lifts g)
    (h : ∀ b ∈ labels, project b f = project b g) : f = g := by
  apply sub_eq_zero.mp
  refine peter.complete (l.sub m) ?_
  intro b hb; change project b (f-g) = 0
  rw [proj_sub, h b hb, sub_self]

theorem thin_const (h : P 0) (z : K) : Thin P (fun _ => z) := by
  refine .mk' (.const _) fun b _ g => ?_
  rw [peter.project_of_deg (peter.deg_zero.mpr ⟨_, rfl⟩)]
  exact ite_eq_right (fun e : b = 0 => g (e ▸ h))

theorem Thin.rotate (hf : Thin P f) (p : KS3) :
    Thin P (f ∘ rotate p) := by
  refine .mk' ?_ fun b hb h => ?_
  · unfold Function.comp
    zread [hf.lifts, @Reads.ks2_rotate]
  · rw [peter.project_rotate hf.lifts, hf.off hb h]; rfl

theorem thin_reg {r : ℝ} (hr : 0 ≤ r) (hf : RegularZ r f Set.univ) :
    Thin (Price (-r)) f :=
  .mk' ((peter.regular_iff hr).mp hf).1 ((peter.regular_iff hr).mp hf).2

private theorem proj_flip (l : Lifts f) (b : K) :
    project b (fun x => f (-x)) = fun x => project b f (-x) :=
  peter.project_orthogonal (-1) (-·) l (by simp) (fun x => by
    rw [Matrix.neg_mulVec, Matrix.one_mulVec]; rfl) _

theorem thin_even (l : Lifts f) (h : ∀ x, f (-x) = f x) : Thin Leg f := by
  refine .mk' l fun b _ u => ?_
  have e := proj_flip l b
  rw [funext h] at e
  funext x
  by_contra nz
  change project b f x ≠ 0 at nz
  apply u; rw [leg_iff]
  apply mul_right_cancel₀ nz
  rw [one_mul]
  exact (peter.parity (peter.project_deg l b) x).symm.trans (congrFun e.symm x)

theorem Thin.even (t : Thin Leg f) (x : KS2) : f (-x) = f x := by
  suffices (fun x => f (-x)) = f from congrFun this _
  refine proj_ext ?_ t.lifts ?_
  · zread [t.lifts, @Reads.ksph_neg]
  · intro b hb; rw [proj_flip t.lifts]
    by_cases h : Leg b
    · funext y
      rw [peter.parity (peter.project_deg t.lifts b), leg_iff.mp h, one_smul]
    · rw [t.off hb h]; rfl

theorem lifts_project (l : Lifts f) :
    LiftsOn (fun p : K × KS2 => project p.1 f p.2) (rack.set ×ˢ Set.univ) :=
  (peter.liftsOn_project l).mono fun _ h => ⟨(label h.1).2, h.2⟩

variable {A R : Type} [Reps A R]

theorem lifts_project_arg {s : Set A} {f : A → KS2 → K}
    (l : LiftsOn (fun p => f p.1 p.2) (s ×ˢ Set.univ)) :
    LiftsOn (fun p : A × K × KS2 => project p.2.1 (f p.1) p.2.2)
      (s ×ˢ rack.set ×ˢ Set.univ) :=
  (peter.liftsOn_project_param l).mono fun _ h => ⟨h.1, (label h.2.1).2, h.2.2⟩

variable [GenericTheory] [KBridgeTheory]

theorem proj_sum {μ : MeasureZ A} [μ.Finite] {f : A → KS2 → K}
    (l : LiftsOn (fun p => f p.1 p.2) (μ.set ×ˢ Set.univ)) (b : K) (x : KS2) :
    project b (fun y => ∫ᶻ t, f t y ∂μ) x = ∫ᶻ t, project b (f t) x ∂μ := by
  simp only [project, smul_eq_mul, ← integralZ_const_mul]
  exact swap (by zread [l, lifts_kernel b x]; exact fun _ h => ⟨h.2, trivial⟩)

theorem thin_sum {μ : MeasureZ A} [μ.Finite] {f : A → KS2 → K}
    (l : LiftsOn (fun p => f p.1 p.2) (μ.set ×ˢ Set.univ))
    (hf : ∀ t ∈ μ.set, Thin P (f t)) :
    Thin P (fun x => ∫ᶻ t, f t x ∂μ) := by
  refine .mk' ?_ fun b hb g => ?_
  · zread [l]; zside
  funext x; rw [proj_sum l, Pi.zero_apply]
  zmerge μ
  intro t h; rw [(hf t h).off hb g]; rfl

variable [IntegrationTheory]

omit [KBridgeTheory] in
theorem lifts_filter (ha : LiftsOn a rack.set) (l : Lifts f) :
    Lifts (filterBy a f) := by
  unfold filterBy; zread [ha, lifts_project l]; zside

omit [KBridgeTheory] in
theorem lifts_filter_arg {s : Set A} {f : A → KS2 → K} {a : A → K → K}
    (ha : LiftsOn (fun p => a p.1 p.2) (s ×ˢ rack.set))
    (l : LiftsOn (fun p => f p.1 p.2) (s ×ˢ Set.univ)) :
    LiftsOn (fun p => filterBy (a p.1) (f p.1) p.2) (s ×ˢ Set.univ) := by
  unfold filterBy; zread [ha, lifts_project_arg l] <;> zside

-- The projection of a filtered function.

private theorem filter_aux (ha : LiftsOn a rack.set) (l : Lifts f) (b : K) (x : KS2) :
    project b (filterBy a f) x =
      ∫ᶻ t, a t * project b (project t f) x ∂rack := by
  unfold filterBy
  rewrite [proj_sum (by zread [ha, lifts_project l]; zside)]
  zmerge rack; intro t _
  exact congrFun (proj_mul ..) _

theorem proj_filter (ha : LiftsOn a rack.set) (l : Lifts f) (hb : b ∈ rack.set) :
    project b (filterBy a f) = a b • project b f := by
  funext x; rewrite [filter_aux ha l]
  refine (gridBoxZ_eq_single hb ?_).trans ?_
  · intro t _ n
    rw [proj_twice l, ite_eq_right n.symm, Pi.zero_apply, mul_zero]
  · rw [proj_twice l, ite_eq_left rfl]; rfl

theorem stock_filter (ha : LiftsOn a rack.set) (l : Lifts f) : Stock (filterBy a f) := by
  refine .mk' (lifts_filter ha l) (fun b _ nb => ?_)
  funext x; rewrite [filter_aux ha l, Pi.zero_apply]
  zmerge rack; intro t ht
  rw [proj_twice l, ite_eq_right (ne_of_mem_of_not_mem ht nb).symm, Pi.zero_apply, mul_zero]

theorem filter_has (ha : LiftsOn a rack.set) (l : Lifts f) (hb : b ∈ labels)
    (h : Has (filterBy a f) b) : b ∈ rack.set ∧ a b ≠ 0 ∧ Has f b := by
  have p := (stock_filter ha l).support hb h
  refine ⟨p, ?_⟩
  rw [Has, proj_filter ha l p] at h
  exact ⟨fun e => h (by rw [e, zero_smul]), fun e => h (by rw [e, smul_zero])⟩

theorem thin_filter (ha : LiftsOn a rack.set) (l : Lifts f)
    (r : ∀ b ∈ rack.set, a b ≠ 0 → Has f b → P b) :
    Thin P (filterBy a f) := by
  refine ⟨lifts_filter ha l, fun {b} hb h => ?_⟩
  obtain ⟨p, u, v⟩ := filter_has ha l hb h
  exact r b p u v

omit [GenericTheory] [KBridgeTheory] [IntegrationTheory] in
theorem Thin.rack_ext (hf : Stock f) (hg : Stock g)
    (h : ∀ b ∈ rack.set, project b f = project b g) : f = g := by
  refine proj_ext hf.lifts hg.lifts fun b hb => ?_
  by_cases hr : b ∈ rack.set
  · exact h b hr
  · rw [hf.off hb hr, hg.off hb hr]

omit [Peter] [GenericTheory] [KBridgeTheory] [IntegrationTheory] in
theorem filter_zero
    (z : ∀ b ∈ rack.set, a b ≠ 0 → Has f b → False) :
    filterBy a f = 0 := by
  funext x; rw [filterBy, Pi.zero_apply]
  zmerge rack; intro b hb
  by_cases u : a b = 0
  · rw [u, zero_mul]
  · rw [not_ne_iff.mp (z b hb u), Pi.zero_apply, mul_zero]

theorem filter_fixed (ha : LiftsOn a rack.set) (hf : Stock f)
    (h : ∀ b ∈ rack.set, Has f b → a b = 1) : filterBy a f = f := by
  refine Thin.rack_ext (stock_filter ha hf.lifts) hf fun b hb => ?_
  rewrite [proj_filter ha hf.lifts hb]
  by_cases z : project b f = 0
  · rw [z, smul_zero]
  · rw [h b hb z, one_smul]

theorem Thin.resum (hf : Stock f) (x : KS2) :
    f x = ∫ᶻ b, project b f x ∂rack := by
  have h := filter_fixed (a := fun _ => 1) (.const _) hf (fun _ _ _ => rfl)
  refine (congrFun h x).symm.trans ?_
  simp only [filterBy, one_mul]

theorem filter_sum {μ : MeasureZ A} [μ.Finite] {f : A → KS2 → K}
    (ha : LiftsOn a rack.set) (l : LiftsOn (fun p => f p.1 p.2) (μ.set ×ˢ Set.univ)) (x : KS2) :
    filterBy a (fun y => ∫ᶻ t, f t y ∂μ) x = ∫ᶻ t, filterBy a (f t) x ∂μ := by
  simp only [filterBy, proj_sum l, ← integralZ_const_mul]
  apply swap; zread [ha, lifts_project_arg l] <;> zside

omit [GenericTheory] [KBridgeTheory] [IntegrationTheory] in
theorem filter_push (l : Lifts f) (a : K → K) (k t : K) :
    filterBy a (push k t f) = push k t (filterBy a f) := by
  funext x; unfold push filterBy
  zmerge rack
  exact fun b _ => congrArg _ (congrFun (peter.project_rotate l b _) x)

/-! ## Crude bounds -/

section
omit [GenericTheory] [KBridgeTheory] [IntegrationTheory]

theorem proj_price (hb : b ∈ rack.set) (l : Lifts f) {p : ℝ} (v : Price p f) :
    Price (p-2) (project b f) :=
  peter.price_project (by norm_num) (rack_price hb) l v

theorem legendre_price (b : K) {t : K} (h : |t| ≤ 1) : Price 0 (legendre b t) := by
  zprice +sign [Peter.legendre_bound b t h]

theorem legendre_osc (hb : b ∈ rack.set) {s t : K} (hs : |s| ≤ 1) (ht : |t| ≤ 1)
    {p : ℝ} (d : Price p (s-t)) :
    Price (p-4) (legendre b s - legendre b t) := by
  zprice +sign [Peter.legendre_lip b s t hs ht, rack_price hb, d]

theorem kernel_osc (hb : b ∈ rack.set) {x y : KS2} {p : ℝ} (d : Price p (x.1-y.1))
    (z : KS2) : Price (p-6) (kernel b x z - kernel b y z) := by
  rw [Peter.kernel_symm _ x, Peter.kernel_symm _ y]
  rw [kernel, kernel, ← mul_sub]
  change Price _ ((2*b+1) * (legendre b (dp z x) - legendre b (dp z y)))
  zprice [rack_price hb, legendre_osc hb (dp_abs ..) (dp_abs ..) (price_dp_sub z d)]

end

variable {p q : ℝ}

omit [IntegrationTheory] in
theorem proj_osc (hb : b ∈ rack.set) (l : Lifts f) (v : Price q f)
    {x y : KS2} (d : Price p (x.1-y.1)) :
    Price (p-6+q) (project b f x - project b f y) := by
  simp only [project, smul_eq_mul]; zmerge kProb2
  refine price_avg (kProb_mass _) (by zread [l, lifts_kernel b x, lifts_kernel b y]) ?_
  intro z _
  rw [← sub_mul]
  exact (kernel_osc hb d z).mul (v z)

omit [Peter] [KBridgeTheory] in
theorem price_rack (h : q ≤ -2 + p) {F : K → K} (l : LiftsOn F rack.set)
    (v : ∀ b ∈ rack.set, Price p (F b)) : Price q (integralZ rack F) :=
  (price_integralZ_finite rack_mass l v).mono h

omit [KBridgeTheory] in
theorem filter_price (ha : LiftsOn a rack.set) (l : Lifts f)
    (w : ∀ b ∈ rack.set, Price q (a b)) (v : Price p f) :
    Price (p+q-4) (filterBy a f) :=
  fun _ => price_rack (by price []) (by zread [ha, lifts_project l]; zside)
    (fun _ hb => (w _ hb).mul (proj_price hb l v _))

theorem Thin.osc (s : Stock f) (v : Price q f) {x y : KS2} (d : Price p (x.1-y.1)) :
    Price (p+q-8) (f x - f y) := by
  rw [s.resum x, s.resum y]; zmerge rack
  exact price_rack (by price []) (by zread [lifts_project s.lifts] <;> zside)
    (fun _ hb => proj_osc hb s.lifts v d)

/-! ## Kernel of a multiplier -/

/-- Evaluate on the natural interval. -/
def impulse (a : K → K) (t : K) :=
  ∫ᶻ b, (2*b+1)*a b * legendre b t ∂rack

def tap (b : K) := (legendre b 0)⁻¹

section
omit [GenericTheory] [KBridgeTheory] [IntegrationTheory]

theorem lifts_legendre :
    LiftsOn (fun p => legendre p.1 p.2) (rack.set ×ˢ Set.Icc (-1) 1) :=
  Peter.liftsOn_legendre.mono fun _ h => ⟨(label h.1).2, h.2⟩

theorem legendre_off (o : ¬ Leg b) : legendre b 0 = 0 := by
  by_contra h
  apply o; rw [leg_iff]; apply mul_right_cancel₀ h
  rw [one_mul, ← Peter.legendre_neg, neg_zero]; simp

theorem legendre_on (hb : b ∈ rack.set) (e : Leg b) : legendre b 0 ≠ 0 :=
  abs_pos.mp ((one_div_pos.mpr (add_pos_of_nonneg_of_pos (label hb).1 one_pos)).trans_le
    (Peter.legendre_lower (label hb) e))

theorem tap_leg (h : tap b ≠ 0) : Leg b := by
  by_contra o; exact h (by rw [tap, legendre_off o, inv_zero])

theorem tap_price (hb : b ∈ rack.set) : Price (-2) (tap b) := by
  by_cases h : tap b = 0
  · rw [h]; exact .zero
  unfold tap
  zprice +sign [(label hb).1, rack_price hb, Peter.legendre_lower (label hb) (tap_leg h)]

private theorem tap_eq (hb : b ∈ rack.set) :
    let d := legendre b 0 ^ 2 + (K.cos (K.pi*b)-1)^2
    d ≠ 0 ∧ tap b = legendre b 0 / d := by
  dsimp only; unfold tap
  by_cases e : Leg b
  · rw [leg_iff.mp e, sub_self, zero_pow (by decide), add_zero]
    refine ⟨pow_ne_zero _ (legendre_on hb e), ?_⟩
    rw [sq, ← div_div, div_self (legendre_on hb e), one_div]
  · rw [legendre_off e, zero_pow (by decide), zero_add]
    exact ⟨pow_ne_zero _ (sub_ne_zero.mpr (mt leg_iff.mpr e)), by rw [inv_zero, zero_div]⟩

theorem lifts_tap : LiftsOn tap rack.set := by
  refine LiftsOn.congr ?_ (fun _ h => (tap_eq h).2.symm)
  zread [lifts_legendre]
  · exact fun _ h => ⟨h, abs_le.mp (by simp)⟩
  · exact fun _ h => (tap_eq h).1

end

omit [KBridgeTheory] in
theorem lifts_impulse (ha : LiftsOn a rack.set) :
    LiftsOn (impulse a) (Set.Icc (-1) 1) := by
  unfold impulse; zread [ha, lifts_legendre]; zside

omit [GenericTheory] [IntegrationTheory] [KBridgeTheory] in
theorem impulse_even (he : ∀ b ∈ rack.set, a b ≠ 0 → Leg b)
    {t : K} (h : |t| ≤ 1) : impulse a (-t) = impulse a t := by
  unfold impulse; zmerge rack
  intro b hb
  by_cases p : a b = 0
  · rw [p, mul_zero, zero_mul, zero_mul]
  rw [Peter.legendre_neg _ _ h, leg_iff.mp (he _ hb p), one_mul]

theorem filter_eq (ha : LiftsOn a rack.set) (l : Lifts f) (x : KS2) :
    filterBy a f x = ∫ᶻ y, impulse a (dp x y) * f y ∂kProb2 := by
  unfold filterBy impulse project
  simp only [smul_eq_mul, kernel, ← integralZ_const_mul, ← integralZ_mul_const]
  change (∫ᶻ b, (∫ᶻ y, a b * ((2*b+1)*legendre b (dp x y)*f y) ∂kProb2) ∂rack) = _
  rewrite [swap (by
    zread [ha, lifts_legendre, lifts_dp, l]
    · zside
    · exact fun _ h => ⟨h.1, abs_le.mp (dp_abs ..)⟩)]
  zmerge kProb2; intro y _
  zmerge rack; intro b _
  karith

omit [GenericTheory] [IntegrationTheory] [KBridgeTheory] in
theorem filter_const (z : K) (ha : a 0 = 0) :
    filterBy a (fun _ => z) = 0 := by
  have t : Thin (· = 0) (fun _ => z) := thin_const (P := (· = 0)) rfl z
  refine filter_zero fun b hb u e => ?_
  rw [t.support (label hb) e] at u; exact u ha

theorem impulse_mean (ha : LiftsOn a rack.set) (h : a 0 = 0) :
    integralZ (boxZ (-1) 1) (impulse a) = 0 := by
  have g := filter_eq ha (.const (1:K)) north
  simp only [filter_const 1 h, Pi.zero_apply, mul_one, spherical_slice (lifts_impulse ha)] at g
  exact (div_eq_zero_iff.mp g.symm).resolve_right two_ne_zero

/-! ## Zonal kernels -/

omit [GenericTheory] [IntegrationTheory] [KBridgeTheory] in
theorem legendre_lon (b : K) (x : KS2) {z : K} (hz : |z| ≤ 1) :
    (∫ᶻ φ, legendre b (dp x (KS2.longitude φ z)) ∂circle) =
      legendre b (height x) * legendre b z := by
  rw [int_circle, mul_comm, ← div_eq_mul_inv]
  exact Peter.zonal b x hz

attribute [local zread] Reads.longitude

omit [KBridgeTheory] in
theorem impulse_lon (ha : LiftsOn a rack.set) (x : KS2) {z : K} (hz : |z| ≤ 1) :
    (∫ᶻ φ, impulse a (dp x (longitude φ z)) ∂circle) =
      impulse (fun b => a b * legendre b z) (height x) := by
  unfold impulse
  rewrite [swap (by
    zread [ha, lifts_legendre, lifts_dp]
    · zside
    · exact fun _ h => ⟨h.2, abs_le.mp (dp_abs ..)⟩)]
  zmerge rack; intro b _
  rw [integralZ_const_mul, legendre_lon _ _ hz]; karith

/-- Coefficient of a zonal profile. -/
def zoneCoeff (f : KS2 → K) (b : K) :=
  ∫ᶻ y, legendre b (dp north y) * f y ∂kProb2

omit [IntegrationTheory] in
theorem lifts_zoneCoeff (l : Lifts f) : LiftsOn (zoneCoeff f) rack.set := by
  unfold zoneCoeff; zread [lifts_legendre, lifts_dp, l]
  exact fun _ h _ _ => ⟨h, abs_le.mp (dp_abs ..)⟩

omit [IntegrationTheory] in
theorem zoneCoeff_price (l : Lifts f) (w : Price 0 (∫ᶻ y, |f y| ∂kProb2)) (hb : b ∈ rack.set) :
    Price 0 (zoneCoeff f b) := by
  refine w.of_abs_le (le_trans ?_ (le_abs_self _))
  unfold zoneCoeff; zmerge kProb2
  · intro y _
    rw [abs_mul]
    exact mul_le_of_le_one_left (abs_nonneg _) (Peter.legendre_bound _ _ (dp_abs ..))
  · zread [lifts_legendre, lifts_dp, l]
    exact fun _ _ => ⟨hb, abs_le.mp (dp_abs ..)⟩
  · zread [l]

section
omit [GenericTheory] [IntegrationTheory]

theorem zonal_project (hb : b ∈ rack.set) (l : Lifts f)
    (w : ∀ z φ, f (longitude φ z) = f (longitude 0 z)) (x : KS2) :
    project b f x = (2*b+1)*legendre b (height x)*zoneCoeff f b := by
  have L : ∀ a : KS2, Lifts (fun y => legendre b (dp a y)) := by
    intro; zread [lifts_legendre, lifts_dp]
    exact fun _ _ => ⟨hb, abs_le.mp (dp_abs ..)⟩
  change (∫ᶻ y, (2*b+1)*legendre b (dp x y)*f y ∂kProb2) = _
  unfold zoneCoeff
  rewrite [sphere_lon (by zread [L x, l]), sphere_lon (by zread [L north, l])]
  zmerge (boxZ (-1:K) 1)
  intro z hz
  rw [boxZ_set_k, Set.uIcc_of_le (by karith)] at hz
  have e (φ) : dp north (longitude φ z) = z := by
    rw [dp_comm, dp_north, height_lon (abs_le.mpr hz)]
  conv => lhs; rhs; arg 2; ext φ; rw [w]
  conv => rhs; rhs; rhs; arg 2; ext φ; rw [w, e]
  rw [integralZ_mul_const, integralZ_const_mul, legendre_lon _ _ (abs_le.mpr hz),
    integralZ_const, circle_mass, one_smul]
  karith

theorem zonal_filter (l : Lifts f) (w : ∀ z φ, f (longitude φ z) = f (longitude 0 z))
    (a : K → K) (x : KS2) :
    filterBy a f x = impulse (fun b => a b * zoneCoeff f b) (height x) := by
  unfold filterBy impulse
  zmerge rack; intro b hb
  rw [zonal_project hb l w]; karith

end

/-- Cheap symbol supported on even modes in reduced frequency range. -/
structure Modest (a : K → K) : Prop where
  lifts : LiftsOn a rack.set
  price (b : K) : b ∈ rack.set → Price (-1.25) (a b)
  supp (b : K) : b ∈ rack.set → a b ≠ 0 → Leg b ∧ Price (-1.25) b

namespace Modest

section
omit [KBridgeTheory]

omit [GenericTheory] [IntegrationTheory] [Peter] in
theorem mul (h : Modest a) {v : K → K}
    (l : LiftsOn v rack.set) (w : ∀ b ∈ rack.set, Price 0 (v b)) :
    Modest (fun b => a b * v b) where
  lifts := h.lifts.mul l
  price b hb := by zprice [h.price b hb, w b hb]
  supp b hb o := h.supp b hb (left_ne_zero_of_mul o)

omit [GenericTheory] [IntegrationTheory] [Peter] in
private theorem coeff (h : Modest a) (hb : b ∈ rack.set) :
    Price (-2.5) ((2*b+1)*a b) := by
  by_cases o : a b = 0
  · rw [o, mul_zero]; exact .zero
  zprice [h.price _ hb, (h.supp _ hb o).2]

theorem val (h : Modest a) {t : K} (ht : |t| ≤ 1) :
    Price (-4.5) (impulse a t) := by
  refine price_rack (p := -2.5) (by price []) ?_ (fun b hb => ?_)
  · zread [h.lifts, lifts_legendre]; exact fun _ hb => ⟨hb, abs_le.mp ht⟩
  · zprice [h.coeff hb, legendre_price b ht]

theorem osc (h : Modest a) {s t : K} (hs : |s| ≤ 1) (ht : |t| ≤ 1)
    (d : Price p (s-t)) :
    Price (p-9) (impulse a s - impulse a t) := by
  unfold impulse; zmerge rack
  refine price_rack (p := p-7) (by price []) ?_ (fun b hb => ?_)
  · zread [h.lifts, lifts_legendre]
    · exact fun _ hb => ⟨hb, abs_le.mp hs⟩
    · exact fun _ hb => ⟨hb, abs_le.mp ht⟩
  · rw [← mul_sub]
    zprice [h.coeff hb, legendre_osc hb hs ht d]

end

theorem quad (h : Modest a) (s : Stock f) (v : Price 0 f)
    (w : ∀ y, f (-y) = f y) (x : KS2) :
    Price 0.5 (nodeAvg (fun k t => f (normal k t) * impulse a (dp x (normal k t)))
      - filterBy a f x) := by
  rewrite [filter_eq h.lifts s.lifts, show
    (fun y => impulse a (dp x y)*f y) = (fun y => f y*impulse a (dp x y)) from
    funext fun _ => mul_comm ..]
  rw [show (0.5:ℝ) = 5 + -4.5 by norm_num]
  apply node_quad (H := fun y => f y*impulse a (dp x y))
  · zread [s.lifts, lifts_impulse h.lifts, lifts_dp]
    exact fun _ _ => abs_le.mp (dp_abs ..)
  · intro y
    rw [w, dp_neg, impulse_even (fun _ hb z => (h.supp _ hb z).1) (dp_abs ..)]
  · intro y; zprice [v y, h.val (dp_abs x y)]
  · intro y z d
    rw [← sub_add_sub_cancel _ (f z * impulse a (dp x y)), ← sub_mul, ← mul_sub]
    zprice [s.osc v d, h.val (dp_abs x y), v z, h.osc (dp_abs ..) (dp_abs ..) (price_dp_sub x d)]

end Modest

/-! ## Spectral bandwidth as a pricing condition -/

section
omit [GenericTheory] [IntegrationTheory] [KBridgeTheory]

def reach (ℓ b : K) := Price 0 (ℓ*b)

theorem thin_band {ℓ : K} (hp : 0 < ℓ) (w : Price 0 ℓ) (h : Band ℓ f) :
    Thin (reach ℓ) f := by
  obtain ⟨r, e⟩ := exists_exact hp.ne'
  refine (thin_reg (by zprice [e, w]) (h r e.low)).mono fun b _ g => ?_
  unfold reach
  zprice [e, g]

theorem thin_one {ℓ : K} (w : Price 1 ℓ) (h : RegularZ 1 f Set.univ) :
    Thin (reach ℓ) f :=
  (thin_reg zero_le_one h).mono fun _ _ g => by unfold reach; zprice [w, g]

omit [Peter] in
theorem Thin.to_stock {ℓ : K} (t : Thin (reach ℓ) f) (w : Low 1.25 ℓ) :
    Stock f :=
  t.mono fun _ hb e => mem_ticks.mpr
    ⟨hb.2, hb.1, cutoff_big (p := -1.25) (by unfold reach at e; zprice [e, w]) (by price [])⟩

end

end

/-!
# Inverse Funk packets

Internal proof for angular synthesis (ADS `isynth`). Bandpass
multipliers, packet localization in K and its use in applying
the cloud estimate.
-/

open scoped ZoomCalc.KTropic
open ZoomCalc

attribute [local zread] ZMerge.reads_sum

variable [Request] [Design] [Block]

def cut (x : K) := K.smoothTransition (2-x)

def pass (x : K) := cut x - cut (2*x)

/-- Laplacian inverse symbol in rescaled coordinates. Used on support
of the bandpass. -/
def dip (n x : K) :=
  let y := max x (1/2);
  -1 * y⁻¹ * (y + 1/n)⁻¹

/-- Pass with inverse Funk factor and optionally some additional inverse
Laplacian factors. -/
def reed (n : K) (j : ℕ) (b : K) :=
  pass (b/n) * dip n (b/n) ^ j * tap b

/-- Corresponding ordinary bandpass, even frequencies only. -/
def key (n b : K) := reed n 0 b * KS2.legendre b 0

variable {x n b : K}

theorem cut_low (h : x ≤ 1) : cut x = 1 :=
  K.smoothTransition.one_of_one_le (by karith [h])

theorem cut_high (h : 2 ≤ x) : cut x = 0 :=
  K.smoothTransition.zero_of_nonpos (sub_nonpos.mpr h)

theorem cut_price (x : K) : Price 0 (cut x) := .smoothTransition _

theorem pass_price (x : K) : Price 0 (pass x) := (cut_price x).sub (cut_price _)

theorem pass_nonzero (h : pass x ≠ 0) : 1/2 < x ∧ x < 2 := by
  constructor <;> apply lt_of_not_ge <;> intro e <;> apply h
  · rw [pass, cut_low (by karith [e]), cut_low (by karith [e]), sub_self]
  · rw [pass, cut_high e, cut_high (by karith [e]), sub_self]

theorem pass_support (p : 0 < n) (h : pass (b/n) ≠ 0) : n/2 < b ∧ b < 2*n := by
  obtain ⟨l, r⟩ := pass_nonzero h
  exact ⟨by karith [(lt_div_iff₀ p).mp l], (div_lt_iff₀ p).mp r⟩

theorem lifts_cut : Lifts cut := by unfold cut; zread

theorem lifts_pass : Lifts pass := by unfold pass; zread [lifts_cut]

theorem dip_price (p : 0 < n) (x : K) : Price 0 (dip n x) := by
  have m : 1/2 ≤ max x (1/2) := le_max_right ..
  simp only [dip]
  zprice +sign [p, m]

variable {j : ℕ}

theorem lifts_dip : LiftsOn (fun p => dip p.1 p.2) (Set.Ioi 0 ×ˢ Set.univ) := by
  have m (x : K) : 0 < max x (1/2) := by positivity
  simp only [dip]; zread
  · exact fun _ _ => (m _).ne'
  · exact fun _ h => ne_of_gt h.1
  · exact fun _ h => (add_pos (m _) (one_div_pos.mpr h.1)).ne'

theorem reed_zero (n b : K) : reed n 0 b = pass (b/n) * tap b := by
  rw [reed, pow_zero, mul_one]

theorem reed_pass (h : reed n j b ≠ 0) : pass (b/n) ≠ 0 :=
  left_ne_zero_of_mul (left_ne_zero_of_mul h)

theorem reed_support (p : 0 < n) (h : reed n j b ≠ 0) :
    n/2 < b ∧ b < 2*n :=
  pass_support p (reed_pass h)

theorem reed_dc (p : 0 < n) (j : ℕ) : reed n j 0 = 0 := by
  by_contra h
  karith [p, (reed_support p h).1]

theorem reed_succ (p : 0 < n) (j : ℕ) (b : K) :
    reed n (j+1) b * (-b*(b+1)) = n^2 * reed n j b := by
  rw [reed, pow_succ, reed]
  by_cases z : pass (b/n) = 0
  · simp [z]
  have u : dip n (b/n) * (-b*(b+1)) = n^2 := by
    simp only [dip, max_eq_left (pass_nonzero z).1.le, ← add_div]
    have b₀ : 0 < b := by karith [p, (pass_support p z).1]
    field_simp
  rw [← u]
  karith

section
variable [KS2.Peter]

theorem reed_leg (h : reed n j b ≠ 0) : Leg b :=
  tap_leg (right_ne_zero_of_mul h)

theorem key_even (hb : b ∈ rack.set) (e : Leg b) (n : K) :
    key n b = pass (b/n) := by
  rw [key, reed_zero, tap, mul_assoc, inv_mul_cancel₀ (legendre_on hb e), mul_one]

theorem lifts_reeds (j : ℕ) :
    LiftsOn (fun p => reed p.1 j p.2) (Set.Ioi 0 ×ˢ rack.set) := by
  unfold reed; zread [lifts_pass, lifts_dip, lifts_tap]
  · exact fun _ h => ne_of_gt h.1
  all_goals zside

theorem lifts_keys :
    LiftsOn (fun p => key p.1 p.2) (Set.Ioi 0 ×ˢ rack.set) := by
  unfold key; zread [lifts_reeds 0, lifts_legendre]
  exact fun _ h => ⟨h.2, abs_le.mp (by simp)⟩

theorem lifts_reed (p : 0 < n) (j : ℕ) : LiftsOn (reed n j) rack.set := by
  zread [lifts_reeds j]
  exact fun _ h => ⟨p, h⟩

theorem lifts_key (p : 0 < n) : LiftsOn (key n) rack.set := by
  zread [lifts_keys]
  exact fun _ h => ⟨p, h⟩

omit [KS2.Peter] in
theorem pass_freq (hn : Scale n) (h : pass (b/n) ≠ 0) : Price (-1.25) b := by
  obtain ⟨l, r⟩ := pass_support hn.pos h
  zprice +sign [l, r, hn.pos, hn.price]

theorem modest_reed (hn : Scale n) (j : ℕ) : Modest (reed n j) where
  lifts := lifts_reed hn.pos j
  price b hb := by
    by_cases z : reed n j b = 0
    · rw [z]; exact .zero
    have p : Price (-1.25) (tap b) := by
      unfold tap
      zprice +sign [(label hb).1, pass_freq hn (reed_pass z),
        KS2.Peter.legendre_lower (label hb) (reed_leg z)]
    unfold reed
    have d : Price 0 (dip n (b/n) ^ j) := by
      simpa using (dip_price hn.pos (b/n)).pow j
    zprice [p, d, pass_price (b/n)]
  supp _ _ z := ⟨reed_leg z, pass_freq hn (reed_pass z)⟩

theorem modest_key (hn : Scale n) : Modest (key n) := by
  have o : |(0:K)| ≤ 1 := by simp
  apply (modest_reed hn 0).mul
  · zread [lifts_legendre]; exact fun _ h => ⟨h, abs_le.mp o⟩
  · exact fun _ _ => legendre_price _ o

end

/-! ## Transferring the packet estimates -/

section
open Ultra

private theorem reads_cutoff : ∃ N : Hy ℕ, Reads cutoff (↑N) := by
  obtain ⟨z, h⟩ := cutoff_int
  refine ⟨z.toNat, h.congr ?_⟩
  apply (Reads.zero.ev_lt h cutoff_pos).mono
  intro _ e
  have hz : (0 : ℤ) < z := by exact_mod_cast e
  exact_mod_cast (Int.toNat_of_nonneg hz.le).symm

variable [KS2.Peter] [S2.Peter]

private theorem reads_tap {l : Hy ℕ} (h : Reads b (↑l)) :
    Reads (tap b) ((S2.legendre l 0)⁻¹) := by
  by_cases e : Leg b
  · have u : b ∈ KS2.labels :=
      ⟨h.nonneg (.of_forall (Nat.cast_nonneg _)),
        by simpa only [add_halves] using e.add e⟩
    refine (KS2.Peter.reads_legendre h (by simp) .zero).inv ?_
    exact abs_pos.mp ((one_div_pos.mpr (add_pos_of_nonneg_of_pos u.1 one_pos)).trans_le
      (KS2.Peter.legendre_lower u e))
  have ev : Ev (Real.cos (Real.pi*l) ≠ 1) :=
    ev_not.mpr (fun v => e (leg_iff.mpr ((Reads.pi_const.mul h).cos.eq .one v)))
  rw [tap, legendre_off e, inv_zero]
  refine Reads.zero.congr (ev.mono ?_)
  intro _ g
  rw [mul_comm, Real.cos_nat_mul_pi] at g
  by_cases v : S2.legendre l 0 = 0
  · rw [v, inv_zero]
  apply (g _).elim
  apply mul_right_cancel₀ v
  rw [one_mul, ← S2.Peter.legendre_neg, neg_zero]

variable {N t : Hy ℝ}

private theorem reads_reed (hp : 0 < n) (j : ℕ) {l : Hy ℕ}
    (hn : Reads n N) (h : Reads b (↑l)) :
    Reads (reed n j b) (Kernel.shape j N (l/N) * (S2.legendre l 0)⁻¹) := by
  let y : Hy ℝ := max (l/N) (1/2)
  have d : Reads (dip n (b/n)) (-1 * y⁻¹ * (y+1/N)⁻¹) := by
    simp only [dip, y]
    zread [hn, h] <;> positivity
  have p : Reads (pass (b/n)) (Kernel.pass (l/N)) := by
    unfold pass cut Kernel.pass Kernel.cut
    zread [hn, h]; exact hp.ne'
  refine Reads.mul ((p.mul (d.pow j)).congr (.of_forall ?_)) (reads_tap h)
  intro _; rw [Kernel.shape]
  by_cases o : Kernel.pass (l/N) = 0
  · rw [o, zero_mul, zero_mul]
  unfold y; rw [max_eq_left (Kernel.pass_support o).1.le]

variable [IntegrationTheory]

private theorem reads_packet (hp : 0 < n) (hn : Reads n N) {L : Hy ℕ}
    (hc : Reads cutoff (↑L)) (h : Reads x t) (u : |x| ≤ 1) (j : ℕ) :
    Reads (impulse (reed n j) x) (Kernel.packet j N L t) :=
  reads_gridBoxZ_nat (g := fun i =>
    (2*(i:ℝ)+1) * (Kernel.shape j N (i/N) * (S2.legendre i 0)⁻¹) * S2.legendre i t) hc
      (fun i b _ g =>
        ((by zread [g] : Reads (2*b+1) (2*(i:ℝ)+1)).mul (reads_reed hp j hn g)).mul
          (KS2.Peter.reads_legendre g u h))

omit [KS2.Peter] [S2.Peter] [IntegrationTheory] in
private theorem unit_rep (u : |x| ≤ 1) :
    ∃ t : Hy ℝ, Reads x t ∧ Ev (|t| ≤ 1) := by
  refine ⟨max (-1) (min (rep x) 1), ?_, .of_forall (abs_le.mpr
    ⟨le_max_left .., max_le (by norm_num) (min_le_right ..)⟩)⟩
  have h : Reads (max (-1) (min x 1)) (max (-1) (min (rep x) 1)) := by zread [Reads.rep x]
  rwa [min_eq_left (abs_le.mp u).2, max_eq_right (abs_le.mp u).1] at h

theorem impulse_local {D : ℝ} (d : Kernel.Localized j D) (hn : Scale n)
    {x y : K} (u : |x| ≤ 1) (v : |y| ≤ 1) (δ : n * |y-x| ≤ 2) :
    (1 + |n*x|)^8 * |impulse (reed n j) x| ≤ K.real D * n^2 ∧
    (1 + |n*x|)^8 * |impulse (reed n j) y - impulse (reed n j) x| ≤
      K.real D * n^3 * |y-x| := by
  let N : Hy ℝ := max 1 (rep n)
  have h : Reads n N := by
    have g : Reads (max 1 n) N := by unfold N; zread [Reads.rep n]
    rwa [max_eq_right hn.one] at g
  obtain ⟨L, hL⟩ := reads_cutoff
  obtain ⟨s, a, U⟩ := unit_rep u
  obtain ⟨t, b, V⟩ := unit_rep v
  have c : Ev (3*N < L) :=
    Reads.ev_lt (a := 3*n) (by zread [h]) hL
      (by zprice +sign [hn.price, cutoff_exact, cutoff_pos])
  have e : Ev (N * |t-s| < 16) :=
    Reads.ev_lt (h.mul ((b.sub a).abs)) (a := n * |y-x|) (b := 16) (by zread) (by karith [δ])
  have A := reads_packet hn.pos h hL a u j
  have B := reads_packet hn.pos h hL b v j
  have w := (Reads.one.add (h.mul a).abs).pow 8
  constructor
  · refine (w.mul A.abs).le ((Reads.real D).mul (h.pow 2)) ?_
    exact (c.and U).mono fun k => (d.2 N (le_max_left ..) L k.1.le s k.2).1
  · refine (w.mul (B.sub A).abs).le (((Reads.real D).mul (h.pow 3)).mul (b.sub a).abs) ?_
    exact ((c.and U).and (V.and e)).mono fun k =>
      (d.2 N (le_max_left ..) L k.1.1.le s k.1.2).2 t k.2.1 k.2.2.le

end

/-! ## Packet and assay -/

section

def hole (n : K) (j : ℕ) (x : K) := impulse (reed n j) (min 1 |x/n|) / n^2

variable [KS2.Peter]

theorem hole_eq (h : 0 < n) (u : |x| ≤ 1) (j : ℕ) :
    n^2 * hole n j (n*x) = impulse (reed n j) x := by
  rw [hole, mul_div_cancel₀ _ (pow_ne_zero _ h.ne'), mul_div_cancel_left₀ _ h.ne',
    min_eq_right u]
  rcases le_total x 0 with p|p
  · rw [abs_of_nonpos p]
    exact impulse_even (fun _ _ g => reed_leg g) u
  · rw [abs_of_nonneg p]

variable [GenericTheory] [IntegrationTheory]

theorem lifts_hole (h : 0 < n) (j : ℕ) : Lifts (hole n j) := by
  unfold hole
  zread [lifts_impulse (lifts_reed h j)]
  · exact h.ne'
  · exact fun _ _ => ⟨le_trans (by karith : (-1:K) ≤ 0) (le_min zero_le_one (abs_nonneg _)),
      min_le_left ..⟩
  · exact pow_ne_zero _ h.ne'

variable [KBridgeTheory]

theorem hole_assay (h : 0 < n) (j : ℕ) {f : KS2 → K} (l : Lifts f) :
    assay n (hole n j) f = filterBy (reed n j) f := by
  funext y; rewrite [filter_eq (lifts_reed h j) l]
  unfold assay
  zmerge kProb2
  intro z _; rw [hole_eq h (dp_abs y z)]

omit [KBridgeTheory] in
theorem probe_one (h : 0 < n) (y : KS2) :
    probe n (hole n 0) 0 (fun _ => 1) y = impulse (key n) (height y) := by
  refine Eq.trans ?_ (impulse_lon (lifts_reed h 0) y (by simp : |(0:K)| ≤ 1))
  unfold probe reading
  zmerge circle
  intro φ _; rw [mul_one]
  exact hole_eq h (dp_abs ..) _

private theorem hole_mean (h : 0 < n) (j : ℕ) :
    prim (-n) (hole n j) n = 0 := by
  have e := box_aff (lifts_hole h j) n 0 (-1) 1
  simp only [zero_add, mul_neg_one, mul_one] at e
  rw [prim, ← e]
  apply (mul_eq_zero.mp _).resolve_left h.ne'
  rewrite [← mul_assoc, ← sq]
  refine Eq.trans ?_ (impulse_mean (lifts_reed h j) (reed_dc h j))
  zmerge (boxZ (-1:K) 1)
  intro t ht; rw [boxZ_set_k, Set.uIcc_of_le (by karith)] at ht
  exact hole_eq h (abs_le.mpr ht) _

variable [S2.Peter]

omit [KBridgeTheory] [GenericTheory] in
private theorem hole_local {D : ℝ} (d : Kernel.Localized j D) (hn : Scale n)
    {x y : K} (u : |x| ≤ n) (v : |y| ≤ n) (δ : |x-y| ≤ 2) :
    |hole n j x| ≤ K.real D * E x ^ 4 ∧
    |hole n j x - hole n j y| ≤ K.real D * E x ^ 4 * |x-y| := by
  have p := hn.pos
  have unit {z} (hz : |z| ≤ n) : |z/n| ≤ 1 := by
    rw [abs_div, abs_of_pos p]
    exact (div_le_one p).mpr hz
  have dist : |y/n-x/n| = |x-y|/n := by
    rw [abs_sub_comm, ← sub_div, abs_div, abs_of_pos p]
  have g := impulse_local d hn (unit u) (unit v)
    (by rwa [dist, mul_div_cancel₀ _ p.ne'])
  rw [← hole_eq p (unit u), ← hole_eq p (unit v), mul_div_cancel₀ _ p.ne',
    mul_div_cancel₀ y p.ne', ← mul_sub, abs_mul, abs_mul, abs_of_nonneg (sq_nonneg n),
    dist, abs_sub_comm (hole n j y)] at g
  unfold E
  constructor <;> ktropic [g, p, d.1]

theorem packet_of_local {D : ℝ} (d : Kernel.Localized j D) (hn : Scale n) :
    Packet n (K.real D) (hole n j) where
  toScale := hn
  lifts := lifts_hole hn.pos j
  even _ := by rw [hole, hole, neg_div, abs_neg]
  mean := hole_mean hn.pos j
  nn := by ktropic [d.1]
  val h := (hole_local d hn h h (by simp)).1
  diff u v δ := (hole_local d hn u v δ).2

theorem packet_zero [Threshold] (hn : Scale n) :
    Packet n (c 10) (hole n 0) := by
  simpa only [map_natCast] using packet_of_local Threshold.localized hn

end

/-! ## Laplacian scaling and testing profiles -/

structure Satin (f : KS2 → K) : Prop where
  smooth : SmoothZ f Set.univ
  support (x : KS2) : f x ≠ 0 → |height x| ≤ 1/2

variable {f : KS2 → K} {ℓ : K}

theorem Satin.ribbon (s : Satin f) : Ribbon f :=
  ⟨by obtain ⟨_, h⟩ := s.smooth; exact h.lifts.mono subset_kThick, s.support⟩

section
variable [KmanTheory]

theorem Satin.scaled (s : Satin f) (ℓ : K) : Satin (scaledLap ℓ f) where
  smooth := (SmoothZ.const (ℓ^2)).smul (KS2.smooth_lap s.smooth)
  support x ne := by
    by_contra! h
    have gap := sub_pos.mpr h
    obtain ⟨p, g⟩ := exists_exact gap.ne'
    have zero : Set.EqOn f 0 (kBall (p+1) x) := by
      intro y hy
      by_contra ny
      have v := s.support y ny
      have u : Price (p+1) (height y - height x) :=
        (mem_disc.mp (KSph.mem_kBall_iff.mp hy)).price 2
      have w : |height y-height x| < |height x|-1/2 := by
        zprice +sign [gap, g, u]
      have e := abs_sub (height y) (height y-height x)
      rw [sub_sub_cancel] at e
      karith [v, w, e]
    have e : x ∈ kBall (p+1) x :=
      KSph.mem_kBall_iff.mpr (mem_disc.mpr (by rw [sub_self]; exact .zero))
    exact ne (by rw [scaledLap, Pi.smul_apply, KS2.lap_congr zero e,
      KS2.lap_zero, Pi.zero_apply, smul_zero])

theorem Satin.iter (s : Satin f) (ℓ : K) (j : ℕ) :
    Satin ((scaledLap ℓ)^[j] f) := by
  induction j with
  | zero => exact s
  | succ j ih =>
    rw [Function.iterate_succ_apply']
    exact ih.scaled ℓ

end

variable [KS2.Peter]

theorem filter_scaled (h : 0 < n) (sf : SmoothZ f Set.univ) (ℓ : K) (j : ℕ) :
    filterBy (reed n (j+1)) (scaledLap ℓ f) =
      (n*ℓ)^2 • filterBy (reed n j) f := by
  funext x
  simp only [filterBy, scaledLap, proj_mul,
    (KS2.Peter.forTarget K).project_eigen sf, Pi.smul_apply, smul_eq_mul]
  zmerge rack
  intro b _
  calc
    _ = ℓ^2 * KS2.project b f x * (reed n (j+1) b * (-b*(b+1))) := by karith
    _ = _ := by rw [reed_succ h]; karith

theorem filter_iter [KmanTheory] (h : 0 < n) (s : Satin f) (ℓ : K) (j : ℕ) :
    filterBy (reed n j) ((scaledLap ℓ)^[j] f) =
      (n*ℓ)^(2*j) • filterBy (reed n 0) f := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [Function.iterate_succ_apply', filter_scaled h (s.iter ℓ j).smooth, ih,
      smul_smul, Nat.mul_succ, pow_add, mul_comm]

section
omit [KS2.Peter]

theorem logPower_ok (a : ℝ) : ExpOK (K.real a * K.logSize.log) := by
  have g : 0 ≤ K.logSize.log := by simpa using K.log_le_log one_pos one_lt_log.le
  rcases le_total (K.real a) 0 with v | v
  · exact .of_nonpos (mul_nonpos_of_nonpos_of_nonneg v g)
  apply (ExpOK.log (mon (-a))).of_le
  rw [K.log_mon, map_neg, neg_neg]
  apply mul_le_mul_of_nonneg_left _ v
  exact (le_add_of_nonneg_right zero_le_one).trans
    ((K.add_one_le_exp (.log _)).trans (K.exp_log K.logSize_pos).le)

theorem logPower_pos (a : ℝ) : 0 < logPower a :=
  (K.exp_pos_iff (logPower_ok _)).mpr (by simpa using logPower_ok (-a))

theorem ground_band {B : KS2 → K} (h : Ground ℓ B) (p : 0 < ℓ)
    (z φ : K) : B (KS2.longitude φ z) = B (KS2.longitude 0 z) := by
  have e := h.zonal (z/ℓ) φ
  unfold band at e; rw [mul_div_cancel₀ _ p.ne'] at e
  exact mul_left_cancel₀ (half_pos p).ne' e

theorem ground_pattern (h : Ground ℓ f) (k : K) {ε : ℝ} (e : 0 < ε) :
    Pattern f ℓ k (logPower ε) where
  pos := logPower_pos _
  lifts := h.lifts
  support := h.support
  polar _ := h.zonal
  zyg y := by
    refine ⟨fun φ => by rw [h.zonal]; exact h.soft _ _ e, ?_⟩
    intro t tp _
    suffices (∫ᶻ φ in 0..2*K.pi, (band f ℓ y (φ+t) - 2*band f ℓ y φ +
        band f ℓ y (φ-t))^2) = 0 from this.trans_le (by positivity)
    zmerge (boxZ 0 (2*K.pi))
    intro φ _
    rw [h.zonal, h.zonal y φ, h.zonal y (φ-t)]; karith

theorem ground_marginal (h : Ground ℓ f) : marginal f ℓ = fun _ => 1 := by
  funext φ
  exact Eq.trans (integralZ_congr (fun _ _ => h.zonal ..)) h.mass

variable {k : K} {sat : Bool}

theorem veilSatin (h : Veil sat ℓ (vert k) f) : Satin f :=
  ⟨h.smooth, h.support⟩

theorem veil_pattern [KmanTheory] (h : Veil sat ℓ (vert k) f) (j : ℕ) :
    Pattern ((scaledLap ℓ)^[j] f) ℓ k (logPower (-1/5)) where
  toRibbon := ((veilSatin h).iter ℓ j).ribbon
  pos := logPower_pos _
  zyg := h.zyg j
  polar v := h.zonal v j

/-- Marginal budget. -/
def hair : K := 1/(c 10.9 * K.logSize)

theorem hair_pos : 0 < hair := by unfold hair; ktropic [one_lt_log]

end

variable [S2.Peter] [GenericTheory] [IntegrationTheory] [KBridgeTheory] [ElemTheory]
variable {x y : KS2} {Y : K → KS2} {k a : K}

theorem lint_bound [Threshold] (hn : Scale n)
    (p : 0 < ℓ) (h : Lint ℓ f) (small : Price 0 (n*ℓ))
    {b : K} (bp : 0 < b) (fee : Low 0 b)
    (he : height y = dp x (normal k a)) :
    |filterBy (reed n 0) f y| ≤ b * veilNode n x k a := by
  obtain ⟨T, t, lip⟩ := h.lip
  rewrite [← hole_assay hn.pos _ h.lifts]
  refine ((packet_zero hn).assay_lip p ⟨h.lifts, h.support⟩ lip he).trans ?_
  refine mul_le_mul_of_nonneg_right ?_ (veilNode_nn hn x k a)
  have pow := (bonus_bounds hn ℓ).2
  rw [abs_of_pos p] at pow
  zprice +sign [pow, small, t, bp, fee]

variable [KmanTheory]

theorem wide_high (hn : Scale n)
    (p : 0 < ℓ) (h : Wide ℓ f) (big : ¬ Price 0 (n*ℓ))
    {b : K} (bp : 0 < b) (fee : Low 0 b)
    (he : height y = dp x (normal k a)) :
    |filterBy (reed n 0) f y| ≤ b * veilNode n x k a := by
  obtain ⟨T, t, lip⟩ := h.lip
  have r := ((⟨h.smooth, h.support⟩ : Satin f).scaled ℓ).ribbon
  obtain ⟨D, d⟩ := Kernel.localization 1
  have g := (packet_of_local (d D le_rfl) hn).assay_lip p r (fun y => (lip y).2) he
  rw [hole_assay hn.pos _ r.lifts, filter_scaled hn.pos h.smooth ℓ 0,
    Pi.smul_apply, smul_eq_mul, abs_mul, abs_of_nonneg (sq_nonneg _)] at g
  refine le_of_mul_le_mul_left (g.trans ?_) (sq_pos_of_pos (mul_pos hn.pos p))
  rw [← mul_assoc _ b]
  refine mul_le_mul_of_nonneg_right ?_ (veilNode_nn hn x k a)
  have pow := (bonus_bounds hn ℓ).2
  rw [abs_of_pos p] at pow
  zprice +sign [pow, big, t, bp, fee, hn.pos, p]

theorem veil_depth {sat : Bool} (hn : Scale n) (p : 0 < ℓ)
    (h : Veil sat ℓ (vert k) f) (r : Round x k Y)
    {D : ℝ} (d : Kernel.Localized j D) :
    Cost Y (filterBy (reed n 0) f)
      ((c 10.07 * K.real D * logPower (-1/5) * bonus n ℓ ^ 15 / (n*ℓ)^(2*j)) *
        veilPitch n x k) := by
  have m := veil_pattern h j
  have g := (packet_of_local d hn).assay_trace p m r
  rw [hole_assay hn.pos _ m.lifts, filter_iter hn.pos (veilSatin h)] at g
  have s := pow_pos (mul_pos hn.pos p) (2*j)
  have v := g.mul ((n*ℓ)^(2*j))⁻¹
  simp only [Pi.smul_apply, smul_eq_mul, inv_mul_cancel_left₀ s.ne',
    abs_of_pos (inv_pos.mpr s)] at v
  rewrite [div_eq_inv_mul, mul_assoc]
  exact v

variable [Threshold]

theorem veil_low (hn : Scale n) (p : 0 < ℓ) (small : n*ℓ ≤ 1)
    (h : Veil false ℓ (vert k) f) (r : Round x k Y) :
    Cost Y (filterBy (reed n 0) f)
      (c 10.08 * (hair + logPower (-1/5) * (n*ℓ)) * veilPitch n x k) := by
  have m : Pattern f ℓ k (logPower (-1/5)) := veil_pattern h 0
  have t := m.marginal p hair_pos (h.ordinary rfl)
  have a := packet_zero hn
  have g := (a.assay_diff p m r).add (a.probe_bound t r (z := 0) (by norm_num))
  rw [sub_add_cancel, hole_assay hn.pos _ m.lifts] at g
  apply g.mono
  have b := bonus_bounds hn ℓ
  rw [abs_of_pos p] at b
  ktropic [hair_pos, logPower_pos (-1/5), p, hn.pos, b, small, bonus_zero n,
    veilPitch_nn hn x k]

omit [KmanTheory] in
theorem ground_shift (hn : Scale n) (p : 0 < ℓ) (small : n*ℓ ≤ 1)
    (h : Ground ℓ f) (r : Round x k Y) {ε : ℝ} (e : 0 < ε) :
    Cost Y (filterBy (reed n 0) f - fun y => impulse (key n) (height y))
      (c 10.08 * logPower ε * (n*ℓ) * veilPitch n x k) := by
  have g := (packet_zero hn).assay_diff p (ground_pattern h k e) r
  rw [hole_assay hn.pos _ h.lifts, ground_marginal h, funext (probe_one hn.pos)] at g
  apply g.mono
  have b := bonus_bounds hn ℓ
  rw [abs_of_pos p] at b
  ktropic [p, hn.pos, b, small, logPower_pos ε, veilPitch_nn hn x k]

omit [Threshold] [KS2.Peter] [S2.Peter] [KmanTheory] [ElemTheory] in
theorem ground_l1 (p : 0 < ℓ) (h : Ground ℓ f) : Price 0 (∫ᶻ y, |f y| ∂kProb2) := by
  have m := ground_pattern h 0 one_pos
  rw [logPower_one] at m
  have l : Lifts (fun y => |f y|) := by zread [h.lifts]
  have bound : |∫ᶻ y, |f y| ∂kProb2| ≤ K.logSize * 2 := by
    rw [sphere_lat p l]
    refine lat_bound p (by zread [band_lifts (ℓ := ℓ) l]) m.pos.le fun t =>
      avg_abs circle_mass (by zread [band_lifts (ℓ := ℓ) l]) (fun φ _ => ?_)
    rw [band, abs_mul, abs_abs, ← abs_mul]
    refine ((m.zyg t).value φ).trans ?_
    rw [weight, E]
    ktropic [m.pos]
  zprice +sign [ExactPrice.logSize, bound]

omit [S2.Peter] [KmanTheory] [ElemTheory] [Threshold] in
theorem ground_kernel (hn : Scale n) (p : 0 < ℓ) (h : Ground ℓ f) :
    ∃ a, Modest a ∧ (∀ b, reed n 0 b = 0 → a b = 0) ∧
      filterBy (reed n 0) f = fun y => impulse a (height y) :=
  ⟨_, (modest_reed hn 0).mul (lifts_zoneCoeff h.lifts)
      (fun _ => zoneCoeff_price h.lifts (ground_l1 p h)),
    (fun _ e => by rw [e, zero_mul]), funext (zonal_filter h.lifts (ground_band h p) _)⟩

/-! ## Also record crude pointwise bounds -/

omit [Threshold] [KS2.Peter] [S2.Peter] [KmanTheory] [ElemTheory]
  [GenericTheory] [IntegrationTheory] [KBridgeTheory]

theorem band_bound (w : Low 1.25 ℓ) {T : K} (p : Price 0 T)
    (h : ∀ t φ, |band f ℓ t φ| ≤ T / weight t) :
    Price (-1.25) f := by
  intro y
  obtain ⟨φ, e⟩ := KS2.exists_longitude y
  have g := h (y.val 2/ℓ) φ
  rw [band, mul_div_cancel₀ _ w.ne_zero, e, weight] at g
  zprice +sign [g, w, p]

theorem lint_price (w : Low 1.25 ℓ) (h : Lint ℓ f) : Price (-1.25) f := by
  obtain ⟨_, p, g⟩ := h.lip
  exact band_bound w p.price (fun t => (g t).value)

theorem wide_price (w : Low 1.25 ℓ) (h : Wide ℓ f) : Price (-1.25) f := by
  obtain ⟨_, p, g⟩ := h.lip
  exact band_bound w p (fun t => (g t).1.value)

theorem logPower_mono : Monotone logPower := by
  intro a b h
  have v : 0 ≤ K.logSize.log := by simpa using K.log_le_log one_pos one_lt_log.le
  apply K.exp_le_exp (logPower_ok _)
  exact mul_le_mul_of_nonneg_right ((Reads.real a).le (.real b) (.of_forall h)) v

theorem veil_price {sat : Bool} (w : Low 1.25 ℓ) (h : Veil sat ℓ (vert k) f) :
    Price (-1.25) f := by
  have p : Price 0 (logPower (-1/5)) := by
    have g := logPower_mono (show (-1/5:ℝ) ≤ 1 by norm_num)
    rw [logPower_one] at g
    zprice +sign [logPower_pos (-1/5), g, ExactPrice.logSize]
  exact band_bound w p (fun t => (h.zyg 0 t).value)

theorem ground_price (w : Low 1.25 ℓ) (h : Ground ℓ f) : Price (-1.25) f := by
  have m := ground_pattern h 0 one_pos
  rw [logPower_one] at m
  exact band_bound w ExactPrice.logSize.price (fun t => (m.zyg t).value)

theorem clean_price {sat : Bool} {B : KS2 → K} (w : Low 1.25 ℓ)
    (h : Ground ℓ B) (c : Clean sat ℓ (vert k) B f) : Price (-1.25) f := by
  obtain ⟨_, _, v, l, rfl⟩ := c
  exact ((ground_price w h).add (veil_price w v)).add (lint_price w l)

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.Angle.Forge
