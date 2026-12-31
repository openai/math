module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Tone.Quake
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.OpticK.Calculus
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseIntegrationAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseLift

/-!
# Price and first-jet bookkeeping for the flux calculations

We develop some tools for the aiming proofs. Our crude regularity
condition (`Budget`) goes together with a price. We use it to
differentiate at fixed cost, to pass through a clock mean, etc.
A `Jet` condition, in contrast, simply prices a function through
first derivatives at a point. It can express a high accuracy of an
equation even if the data have large costs or the accuracy statement
is localized to a cone.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Tone

set_option autoImplicit false

public section
noncomputable section

open ZoomCalc
open OpticK
open Filter Set
open scoped Matrix

variable [Zoom]

/-! ## Budgets -/

/-- Points lying over a set (as in `Avg.over`). -/
abbrev over {X Y : Type} (U : Set X) : Set (Y × X) := Prod.snd ⁻¹' U

namespace Budget

section
variable {X A R S : Type}
  [Sub X] [Prices X] [Arcs X] [Reps X R]
  [Prices A] [Arcs A] [Reps A S]
  {w w' p q : ℝ} {U V : Set X} {f g : X → A}

theorem hol (h : Budget w p U f) {x} (hx : x ∈ U) : Hol f (disc w x) :=
  h.well.hol x hx

theorem holAt (h : Budget w p U f) {x} (hx : x ∈ U) : HolAt f x :=
  (h.hol hx).atZ (.disc ..)

theorem lifts (h : Budget w p U f) : LiftsOn f U := h.well.lifts

theorem value (h : Budget w p U f) {x} (hx : x ∈ U) : Price p (f x) := h.price x hx

theorem mono (h : Budget w p U f) (hV : V ⊆ U) : Budget w p V f :=
  ⟨⟨h.lifts.mono hV, fun _ hx => h.hol (hV hx)⟩, fun _ hx => h.value (hV hx)⟩

theorem widen (h : Budget w p U f) (hw : w ≤ w') : Budget w' p U f :=
  ⟨⟨h.lifts, fun _ hx => (h.hol hx).mono (disc_anti hw)⟩, h.price⟩

theorem lower (h : Budget w p U f) (hq : q ≤ p) : Budget w q U f :=
  ⟨h.well, fun _ hx => (h.value hx).mono hq⟩

theorem congr (h : Budget w p U f) (hw : Avg.Wide w U) (he : EqOn f g U) : Budget w p U g :=
  ⟨⟨h.lifts.congr he, fun _ hx => (h.hol hx).congr (he.mono (hw _ hx))⟩,
    fun _ hx => he hx ▸ h.value hx⟩

theorem const {a : A} (ha : Price p a) : Budget w p U (fun _ => a) :=
  ⟨⟨.const _, fun _ _ => .const _⟩, fun _ _ => ha⟩

theorem comp {Y T : Type} [Sub Y] [Prices Y] [Arcs Y] [Reps Y T]
    {j : Y → X} {V : Set Y}
    (h : Budget w p U f) (jl : LiftsOn j V)
    (jh : ∀ y ∈ V, Hol j (disc w' y))
    (jm : MapsTo j V U)
    (jd : ∀ y ∈ V, MapsTo j (disc w' y) (disc w (j y))) :
    Budget w' p V (fun y => f (j y)) :=
  ⟨⟨h.lifts.comp jl jm, fun _ hy => (h.hol (jm hy)).comp (jh _ hy) (jd _ hy)⟩,
    fun _ hy => h.value (jm hy)⟩

section
variable [AddCommGroup A] [Module K A] [Cart A]
  [AddCommGroup S] [Module ℝ S] [RepsCart A S]

theorem add (hf : Budget w p U f) (hg : Budget w p U g) :
    Budget w p U (fun x => f x + g x) :=
  ⟨⟨hf.lifts.add hg.lifts, fun _ hx => (hf.hol hx).add (hg.hol hx)⟩,
    fun _ hx => (hf.value hx).add (hg.value hx)⟩

theorem neg (hf : Budget w p U f) : Budget w p U (fun x => -f x) :=
  ⟨⟨hf.lifts.neg, fun _ hx => (hf.hol hx).neg⟩, fun _ hx => (hf.value hx).neg⟩

theorem sub (hf : Budget w p U f) (hg : Budget w p U g) :
    Budget w p U (fun x => f x - g x) := by
  simp only [sub_eq_add_neg]
  exact hf.add hg.neg

theorem sum {ι : Type} {s : Finset ι} {h : ι → X → A}
    (H : ∀ i ∈ s, Budget w p U (h i)) :
    Budget w p U (fun x => ∑ i ∈ s, h i x) :=
  ⟨⟨.sum fun i hi => (H i hi).lifts, fun _ hx => .sum fun i hi => (H i hi).hol hx⟩,
    fun _ hx => .sum fun i hi => (H i hi).value hx⟩

theorem smul {r : X → K} (hr : Budget w q U r) (hf : Budget w p U f) :
    Budget w (q + p) U (fun x => r x • f x) :=
  ⟨⟨hr.lifts.smul hf.lifts, fun _ hx => (hr.hol hx).smul (hf.hol hx)⟩,
    fun _ hx => (hr.value hx).smul (hf.value hx)⟩

end

theorem mul [Ring A] [Algebra K A] [Cart A] [Mul S] [RepsMul A S] [PriceMul A]
    (hf : Budget w p U f) (hg : Budget w q U g) :
    Budget w (p + q) U (fun x => f x * g x) :=
  ⟨⟨hf.lifts.mul hg.lifts, fun _ hx => (hf.hol hx).mul (hg.hol hx)⟩,
    fun _ hx => (hf.value hx).mul (hg.value hx)⟩

theorem ofK {f : X → K} (hf : Budget w p U f) : Budget w p U (fun x => (f x : KC)) :=
  ⟨⟨hf.lifts.ofK, fun _ hx => (hf.hol hx).linear (Algebra.linearMap K KC)⟩,
    fun _ hx => (hf.value hx).ofK⟩

section
variable {ι : Type} {F : X → ι → A}

theorem apply (h : Budget w p U F) (i : ι) : Budget w p U (fun x => F x i) :=
  ⟨⟨h.lifts.apply i, fun _ hx => (h.hol hx).apply i⟩, fun _ hx => (h.value hx).apply i⟩

theorem pi (h : ∀ i, Budget w p U (fun x => F x i)) : Budget w p U F :=
  ⟨⟨.pi fun i => (h i).lifts, fun _ hx => hol_pi_iff.mpr fun i => (h i).hol hx⟩,
    fun _ hx => price_pi_iff.mpr fun i => (h i).value hx⟩

end

theorem dot {ι : Type} [Fintype ι] {f g : X → ι → K}
    (hf : Budget w p U f) (hg : Budget w q U g) :
    Budget w (p + q) U (fun x => f x ⬝ᵥ g x) :=
  sum fun i _ => (hf.apply i).mul (hg.apply i)

theorem mulVec {m n : Type} [Fintype n] {M : X → Matrix m n K} {v : X → n → K}
    (hM : Budget w p U M) (hv : Budget w q U v) :
    Budget w (p + q) U (fun x => M x *ᵥ v x) :=
  pi fun i => dot (apply hM i) hv

/-! ### Products and slices -/

variable {Y T : Type} [AddCommGroup Y] [Prices Y] [PriceGroup Y] [Arcs Y] [Reps Y T]

omit [PriceGroup Y] in
theorem inflate (h : Budget w p U f) :
    Budget w p (over U : Set (Y × X)) (inert f) :=
  h.comp (.snd .id) (fun _ _ => .snd .id) (fun _ hx => hx) (by simp [disc_prod, MapsTo])

theorem frozen {F : Y × X → A} (h : Budget w p (over U) F) (y : Y) :
    Budget w p U (freeze F y) :=
  h.comp (.pair (.const y) .id) (fun _ _ => .pair (.const y) .id) (fun _ hx => hx)
    fun x _ x' hx' => by rw [disc_prod]; exact ⟨mem_disc_self, hx'⟩

end

/-! ### Differentiation -/

section
variable {X R A S : Type}
  [AddCommGroup X] [Module K X] [Prices X] [Arcs X] [Cart X]
  [Reps X R] [AddCommGroup R] [Module ℝ R] [RepsCart X R]
  [AddCommGroup A] [Module K A] [Prices A] [Arcs A] [Cart A]
  [Reps A S] [AddCommGroup S] [Module ℝ S] [RepsCart A S]
  [ArcTheory] {w p q : ℝ} {U : Set X} {f : X → A}

/- Interpolate arcs to get uniform liftability of derivatives,
as for `PhaseBand` in Fourier space. -/

private theorem small_lift (hf : Budget w p U f) (hw : Avg.Wide w U)
    {v : X} (hv : Price w v) :
    LiftsOn (fun x => difZ f x v) U := by
  have arcs (x : U) : Arc (fun t => f (x.val + t • v)) := (hf.hol x.property).line hv
  have stays {x : X} (hx : x ∈ U) {t} (ht : t ∈ delta) : x + t • v ∈ U :=
    hw x hx (mapsTo_line_disc x hv ht)
  apply LiftsOn.limit
  intro cost
  obtain ⟨n, t, a, ht, -, h⟩ := arc_interp_coeffZ arcs
    (fun _ h => ⟨p, fun x => hf.value (stays x.property h)⟩) one_pos cost 1
  simp only [coeffZ_one, difZ_line] at h
  refine ⟨fun x => ∑ i, a i • f (x + t i • v), ?_, fun x hx => (h ⟨x, hx⟩).sub_symm⟩
  refine .sum fun i _ => .smul (.const _) (hf.lifts.comp (.add .id (.const _)) ?_)
  exact fun _ hx => stays hx ((ht i).high one_pos)

theorem dif (hf : Budget w p U f) (hw : Avg.Wide w U) {v : X} (hv : Price q v) :
    Budget w (p + q - w) U (fun x => difZ f x v) := by
  refine ⟨⟨?_, fun x hx => (hf.hol hx).hol_difZ_const (.disc ..) v⟩,
    fun x hx =>
      (hf.hol hx).price_difZ_disc (fun _ hy => hf.value (hw x hx hy)) mem_disc_self hv⟩
  have ht := (Price.mon (w - q)).smul hv
  rw [sub_add_cancel] at ht
  refine ((LiftsOn.const (mon (w - q))⁻¹).smul (hf.small_lift hw ht)).congr fun x hx => ?_
  dsimp only
  rw [(hf.holAt hx).difZ_dir_smul, inv_smul_smul₀ (mon_pos _).ne']

theorem dif0 (hf : Budget w p U f) (hw : Avg.Wide w U) {v : X} (hv : Price 0 v) :
    Budget w (p - w) U (fun x => difZ f x v) := by simpa only [add_zero] using hf.dif hw hv

end

end Budget

omit [Zoom] in
theorem wide_over {X Y : Type} [Sub X] [Prices X] [Sub Y] [Prices Y]
    {w : ℝ} {U : Set X} (hw : Avg.Wide w U) :
    Avg.Wide w (over U : Set (Y × X)) :=
  fun x hx _ hy => hw _ hx ((disc_prod w x ▸ hy).2)

theorem dir_price (i : Fin 4) : Price 0 (Pi.single i 1 : K4) := by
  refine price_pi_iff.mpr fun j => ?_
  rw [Pi.single_apply]
  split
  · exact .one
  · exact .zero

theorem dx_dir_price (i : Fin 4) : Price 0 ((Pi.single i 1, 0) : Phase 4) :=
  (dir_price i).pair .zero

theorem dp_dir_price (i : Fin 4) : Price 0 ((0, Pi.single i 1) : Phase 4) :=
  .pair .zero (dir_price i)

theorem dif_freeze {X Y A : Type} [AddCommGroup X] [Module K X]
    [AddCommGroup Y] [Module K Y] [AddCommGroup A] [Module K A] [Prices A] [PriceGroup A]
    (f : Y × X → A) (y : Y) (x v : X) :
    difZ (freeze f y) x v = difZ f (y, x) (0, v) :=
  difZ_congr_line (Eventually.of_forall fun t => by simp [freeze])

namespace Budget

section
variable {X R Y T A S : Type}
  [AddCommGroup X] [Module K X] [Prices X] [Arcs X] [Cart X]
  [Reps X R] [AddCommGroup R] [Module ℝ R] [RepsCart X R]
  [AddCommGroup Y] [Module K Y] [Prices Y] [Arcs Y] [Cart Y]
  [Reps Y T] [AddCommGroup T] [Module ℝ T] [RepsCart Y T]
  [AddCommGroup A] [Module K A] [Prices A] [Arcs A] [Cart A]
  [Reps A S] [AddCommGroup S] [Module ℝ S] [RepsCart A S]
  [ArcTheory] {w p q : ℝ}

theorem partial0 {U : Set X} {f : Y × X → A} (hf : Budget w p (over U) f)
    (hw : Avg.Wide w U) {v : X} (hv : Price 0 v) :
    Budget w (p - w) (over U) (fun z => difZ (freeze f z.1) z.2 v) := by
  simp_rw [dif_freeze]
  exact hf.dif0 (wide_over hw) (.pair .zero hv)

variable {U : Set (Phase 4)} {f : Phase 4 → A}

theorem grad_x (hf : Budget w p U f) (hw : Avg.Wide w U) :
    Budget w (p - w) U (OpticK.dx f) :=
  pi fun i => hf.dif0 hw (dx_dir_price i)

theorem grad_p (hf : Budget w p U f) (hw : Avg.Wide w U) :
    Budget w (p - w) U (dp f) :=
  pi fun i => hf.dif0 hw (dp_dir_price i)

variable {F G : Avg.Wave Y}

theorem wave_x (h : Budget w p (over U) F) (hw : Avg.Wide w U) (i) :
    Budget w (p - w) (over U) (Avg.dx i F) :=
  h.partial0 hw (dx_dir_price i)

theorem wave_p (h : Budget w p (over U) F) (hw : Avg.Wide w U) (i) :
    Budget w (p - w) (over U) (Avg.dp i F) :=
  h.partial0 hw (dp_dir_price i)

theorem bracket (hf : Budget w p (over U) F) (hg : Budget w q (over U) G)
    (hw : Avg.Wide w U) :
    Budget w ((p - w) + (q - w)) (over U) (Avg.br F G) :=
  sum (s := Finset.univ) fun i _ => ((hf.wave_p hw i).mul (hg.wave_x hw i)).sub
    ((hf.wave_x hw i).mul (hg.wave_p hw i))

end
end Budget

/-! ## Through a mean -/

theorem price_unit {i A S : Type} [Finite i]
    [AddCommGroup A] [Module K A] [Prices A] [Arcs A] [Cart A]
    [Reps A S] [AddCommGroup S] [Module ℝ S] [RepsCart A S]
    [IntegrationTheory] [GenericTheory]
    {f : Clock i → A} (hf : Lifts f) {r : ℝ} (h : ∀ t, Price r (f t)) :
    Price r (integralZ unitZ f) := by
  simpa only [zero_add] using price_integralZ_finite (μ := unitZ) (p := 0)
    (by rw [unitZ_mass]; exact Price.one) (hf.mono (subset_univ _)) (fun t _ => h t)

namespace Budget

variable {i A S X R : Type} [Finite i]
  [AddCommGroup A] [Module K A] [Prices A] [Arcs A] [Cart A]
  [Reps A S] [AddCommGroup S] [Module ℝ S] [RepsCart A S]
  [Prices X] [Arcs X] [Reps X R]
  {w p r : ℝ} {U : Set X} {F : Clock i × X → A}

omit [Cart A] [Finite i] [AddCommGroup A] [Module K A]
  [RepsCart A S] [AddCommGroup S] [Module ℝ S] in
theorem lifts_clock [Sub X] (hf : Budget w p (over U) F)
    {x} (hx : x ∈ U) : Lifts (fun t => F (t, x)) :=
  hf.lifts.comp (.pair .id (.const x)) (fun _ _ => hx)

variable [IntegrationTheory]

theorem mean_price [GenericTheory] [Sub X] (hf : Budget w p (over U) F)
    {x} (hx : x ∈ U) (h : ∀ t, Price r (F (t, x))) :
    Price r (Clock.mean F x) :=
  price_unit (hf.lifts_clock hx) h

theorem mean [GenericTheory] [Sub X] (hf : Budget w p (over U) F) (hw : Avg.Wide w U) :
    Budget w p U (Clock.mean F) := by
  refine ⟨⟨?_, fun x hx g hg hm => ?_⟩,
    fun x hx => hf.mean_price hx fun _ => hf.value hx⟩
  · exact liftsOn_boxZ (.const _) (.const _)
      (hf.lifts.comp (.pair (.snd .id) (.fst .id)) (fun _ hx => hx.1))
  · exact arc_integralZ_finite
      (fun t _ => (hf.frozen t).hol hx hg hm)
      (fun _ ht => (hf.lifts_clock (hw x hx (hm ht))).mono (subset_univ _))

variable [AddCommGroup X] [Module K X] [Cart X]
  [AddCommGroup R] [Module ℝ R] [RepsCart X R]

theorem mean_dif [ArcTheory] (hf : Budget w p (over U) F)
    (hw : Avg.Wide w U) {x} (hx : x ∈ U) (v : X) :
    difZ (Clock.mean F) x v =
      integralZ unitZ (fun t => difZ (freeze F t) x v) := by
  let L (s : K) := x + s • v
  have near : NearZ 0 (L ⁻¹' U) :=
    mem_nhdsZ.mp ((limZ_line x v).tendsto
      (mem_of_superset (disc_mem_nhdsZ w) (hw x hx)))
  let H (s : K) t := F (t, L s)
  let D (s : K) t := difZ F (t, L s) (0, v)
  have map : MapsTo (fun p => (p.2, L p.1)) ((L ⁻¹' U) ×ˢ unitZ.set)
      (over U : Set (Clock i × X)) := fun _ hp => hp.1
  have lifts : LiftsOn (fun p : K × Clock i => (p.2, L p.1)) ((L ⁻¹' U) ×ˢ unitZ.set) :=
    .pair (.snd .id) (.add (.const _) (.smul (.fst .id) (.const _)))
  obtain ⟨q, hq⟩ := exists_price ((0 : Clock i), v)
  have deriv := hf.dif (wide_over hw) hq
  have dif (s) (hs : s ∈ L ⁻¹' U) t : HasDifZ (fun r => H r t) s 1 (D s t) :=
    ((hf.holAt (x := (t, L s)) hs).hasDifZ (0, v)).congr_line <|
      Eventually.of_forall fun r => by simp [L, H, add_smul, add_assoc]
  have claim := hasDifZ_integralZ (f := H) (g := D) (μ := unitZ) near
    (hf.lifts.comp lifts map) (deriv.lifts.comp lifts map) (fun s hs t _ => dif s hs t)
  have e : (fun t => difZ (freeze F t) x v) = D 0 := by ext t; simp [D, L, dif_freeze]
  rw [e]
  exact (hasDifZ_line_iff (f := Clock.mean F) |>.mp claim).difZ

end Budget

/-! ## Jets -/

namespace Jet

variable {z : Phase 4} {p q : ℝ} {f g : OH}

theorem mono (hf : Jet p z f) (hle : q ≤ p) : Jet q z f :=
  ⟨hf.val.mono hle, hf.dx.mono hle, hf.dp.mono hle⟩

theorem congr (hf : Jet p z f) (eq : f =ᶠ[nhdsZ z] g) : Jet p z g :=
  ⟨eq_of_eventuallyEq_nhdsZ eq ▸ hf.val, dx_congr eq ▸ hf.dx, dp_congr eq ▸ hf.dp⟩

theorem of_dif (val : Price p (f z))
    (d : ∀ v, Price 0 v → Price p (difZ f z v)) :
    Jet p z f :=
  ⟨val, price_pi_iff.mpr fun i => d _ (dx_dir_price i),
    price_pi_iff.mpr fun i => d _ (dp_dir_price i)⟩

theorem const {a : KC} (ha : Price p a) : Jet p z (fun _ => a) :=
  of_dif ha fun _ _ => by rw [difZ_const]; exact .zero

theorem zero : Jet p z 0 := const .zero

variable [ArcTheory]

theorem dif (hf : Jet p z f) (h : HolAt f z) {v} (hv : Price q v) :
    Price (q + p) (difZ f z v) := by
  rw [difZ_eq_xp h]
  exact (Price.sum fun i _ => (hv.fst.apply i).smul (hf.dx.apply i)).add
    (.sum fun i _ => (hv.snd.apply i).smul (hf.dp.apply i))

theorem dif0 (hf : Jet p z f) (h : HolAt f z) {v} (hv : Price 0 v) :
    Price p (difZ f z v) := by
  simpa only [zero_add] using hf.dif h hv

theorem add (hf : Jet p z f) (hg : Jet p z g) (h : HolAt f z) (h' : HolAt g z) :
    Jet p z (fun x => f x + g x) :=
  of_dif (hf.val.add hg.val) fun v hv => by
    rw [h.difZ_add h']
    exact (hf.dif0 h hv).add (hg.dif0 h' hv)

theorem neg (hf : Jet p z f) (h : HolAt f z) :
    Jet p z (fun x => -f x) :=
  of_dif hf.val.neg fun v hv => by rw [h.difZ_neg]; exact (hf.dif0 h hv).neg

theorem sub (hf : Jet p z f) (hg : Jet p z g) (h : HolAt f z) (h' : HolAt g z) :
    Jet p z (fun x => f x - g x) := by
  simp only [sub_eq_add_neg]
  exact hf.add (hg.neg h') h h'.neg

theorem mul (hf : Jet p z f) (hg : Jet q z g) (h : HolAt f z) (h' : HolAt g z) :
    Jet (p + q) z (fun x => f x * g x) :=
  of_dif (hf.val.mul hg.val) fun v hv => by
    rw [h.difZ_mul h']
    exact ((hf.dif0 h hv).mul hg.val).add (hf.val.mul (hg.dif0 h' hv))

omit [ArcTheory] in
theorem bracket (hf : Jet p z f) (hg : Jet q z g) : Price (p + q) (brC f g z) :=
  .sum fun i _ => ((hf.dp.apply i).mul (hg.dx.apply i)).sub
    ((hf.dx.apply i).mul (hg.dp.apply i))

theorem inv (hf : Jet p z f) (h : HolAt f z) (hl : Low q (f z)) :
    Jet (p - q - q) z (fun x => (f x)⁻¹) := by
  have hp : p ≤ q := le_of_not_gt fun hn => hl (hf.val.high hn)
  refine of_dif (hl.inv.mono (by linarith only [hp])) fun v hv => ?_
  rw [h.difZ_inv hl.ne_zero, sq, ← div_div, div_eq_mul_inv, div_eq_mul_inv]
  simp only [sub_eq_add_neg]
  exact ((hf.dif0 h hv).neg.mul hl.inv).mul hl.inv

end Jet

namespace Budget

variable {w p r : ℝ} {U : Avg.Port} {z : Phase 4} [ArcTheory]

theorem jet {f : OH} (hf : Budget w p U f) (hw : Avg.Wide w U)
    (hz : z ∈ U) (h₀ : 0 ≤ w) : Jet (p - w) z f :=
  Jet.of_dif ((hf.value hz).mono (sub_le_self _ h₀)) fun _ hv =>
    (hf.dif0 hw hv).value hz

theorem mean_jet [IntegrationTheory] [GenericTheory] {i : Type} [Finite i] {F : OP i}
    (hf : Budget w p (over U) F) (hw : Avg.Wide w U) (hz : z ∈ U)
    (hj : ∀ t, Jet r z (freeze F t)) :
    Jet r z (Clock.mean F) := by
  refine Jet.of_dif (hf.mean_price hz fun t => (hj t).val) fun v hv => ?_
  rw [hf.mean_dif hw hz v]
  exact (hf.partial0 hw hv).mean_price hz fun t => (hj t).dif0 ((hf.frozen t).holAt hz) hv

end Budget

/-! ## One circle

The circle uses a one-dimensional clock. `tick` differentiates
along it. `probe` differentiates in a fixed phase-space direction.
-/

section
variable {w p r : ℝ} {U : Avg.Port} {F : OP Tick}

@[expose] def tick (F : OP Tick) : OP Tick := fun x => difZ F x (1, 0)

@[expose] def probe (v : Phase 4) (F : OP Tick) : OP Tick :=
  fun x => difZ (freeze F x.1) x.2 v

variable [ArcTheory]

theorem tick_probe {x} (h : HolAt F x) (v : Phase 4) :
    tick (probe v F) x = probe v (tick F) x := by
  unfold probe tick
  simp only [dif_freeze]
  exact h.difZ_comm _ _

theorem tick_deriv {t z} (h : HolAt F (t, z)) :
    HasDifZ (fun t => F (t, z)) t 1 (tick F (t, z)) :=
  (h.hasDifZ (1, 0)).congr_line (Eventually.of_forall fun _ => by simp)

theorem Budget.ticked (hf : Budget w p (over U) F) (hw : Avg.Wide w U) :
    Budget w (p - w) (over U) (tick F) :=
  hf.dif0 (wide_over hw) (.pair .one .zero)

theorem Budget.probed (hf : Budget w p (over U) F) (hw : Avg.Wide w U)
    {v} (hv : Price 0 v) :
    Budget w (p - w) (over U) (probe v F) :=
  hf.partial0 hw hv

/-- A better bound on a clock line differentiates there. -/
theorem Budget.tick_price (hf : Budget w p (over U) F) {z} (hz : z ∈ U)
    (h : ∀ t, Price r (F (t, z))) (t) : Price (r - w) (tick F (t, z)) := by
  have hh : Hol (fun u => F (u, z)) (disc w t) := by
    refine (hf.hol (x := (t, z)) hz).comp (.pair .id (.const z)) ?_
    intro u hu
    rw [disc_prod]
    exact ⟨hu, mem_disc_self⟩
  simpa only [(tick_deriv (hf.holAt (x := (t, z)) hz)).difZ, add_zero] using
    hh.price_difZ_disc (fun _ _ => h _) mem_disc_self Price.one

omit [ArcTheory] in
theorem periodic_probe {z} (hp : ∀ᶠ q in nhdsZ z, PeriodicZ (fun t => F (t, q))) (v) :
    PeriodicZ (fun t => probe v F (t, z)) :=
  fun t k hk => difZ_congr (hp.mono (fun _ h => h t k hk)) _

variable [IntegrationTheory]

/-- A circle derivative has zero mean. -/
theorem Budget.mean_tick (hf : Budget w p (over U) F) (hw : Avg.Wide w U)
    {z} (hz : z ∈ U) (hp : PeriodicZ (fun t => F (t, z))) :
    Clock.mean (tick F) z = 0 :=
  unitZ_dif hp (hf.lifts_clock hz) ((hf.ticked hw).lifts_clock hz)
    (fun _ => tick_deriv (hf.holAt hz))

variable [GenericTheory]

/-- Recover with no loss from the derivative in a mean-zero circle. -/
theorem Budget.recover (hf : Budget w p (over U) F) (hw : Avg.Wide w U)
    {z} (hz : z ∈ U) (hp : PeriodicZ (fun t => F (t, z))) (hm : Clock.mean F z = 0)
    (h : ∀ t, Price r (tick F (t, z))) (t) :
    Price r (F (t, z)) := by
  -- The differences over a period are priced by integrating the derivative.
  have diff (u : Clock Tick) (hu : u ∈ unitZ.set) : Price r (F (u + t, z) - F (t, z)) := by
    have hi : u 0 ∈ Icc 0 1 := unitZ_set_k ▸ mem_unitZ_set_pi.mp hu 0
    let L (a : K) := ((fun _ : Tick => a) + t, z)
    have l : Lifts L := .pair (.add (.pi fun _ => .id) (.const _)) (.const _)
    have m : MapsTo L univ (over U) := fun _ _ => hz
    have d := (hf.ticked hw).lifts.comp l m
    have eq := integralZ_eq_sub (a := 0) (b := u 0)
      ((hf.lifts.comp l m).mono (subset_univ _)) (d.mono (subset_univ _))
      (fun a _ => (tick_deriv (hf.holAt (x := L a) hz)).congr_line
        (Eventually.of_forall fun b => by
          congr 1
          ext i <;> simp [L, add_right_comm]))
    have l₀ : L 0 = (t, z) := Prod.ext (zero_add t) rfl
    have l₁ : L (u 0) = (u + t, z) :=
      Prod.ext (congrArg (· + t) (funext fun i => congrArg u (Subsingleton.elim ..))) rfl
    rw [← l₁, ← l₀, ← eq]
    have hm : Price 0 (boxZ 0 (u 0)).mass := by
      rw [boxZ_mass_k, sub_zero]
      exact Price.one.of_abs_le (by rw [abs_of_nonneg hi.1, abs_one]; exact hi.2)
    simpa only [zero_add] using price_integralZ_finite hm (d.mono (subset_univ _))
      (fun _ _ => h _)
  -- Integrate using mean zero.
  have lift := hf.lifts_clock hz
  have v : Lifts (fun u => F (u + t, z) - F (t, z)) :=
    (hf.lifts.comp (.pair (.add .id (.const t)) (.const z)) (fun _ _ => hz)).sub (.const _)
  have H := price_integralZ_finite (p := 0) (by rw [unitZ_mass]; exact .one)
    (μ := unitZ) (v.mono (subset_univ _)) diff
  rw [zero_add, integralZ_sub, unitZ_translate _ hp lift, integralZ_const, unitZ_mass] at H
  change Price r (Clock.mean F z - _) at H
  rw [hm, one_smul, zero_sub] at H
  simpa only [neg_neg] using H.neg

/-- Recover first jets, commuting derivatives on analytic germs. -/
theorem Budget.recover_jet (hf : Budget w p (over U) F) (hw : Avg.Wide w U)
    {z} (hz : z ∈ U)
    (hp : ∀ᶠ q in nhdsZ z, PeriodicZ (fun t => F (t, q))) (hm : Clock.mean F =ᶠ[nhdsZ z] 0)
    (h : ∀ t, Jet r z (freeze (tick F) t)) (t) :
    Jet r z (freeze F t) := by
  have hp₀ := of_eventually_nhdsZ hp
  refine Jet.of_dif (hf.recover hw hz hp₀
    (eq_of_eventuallyEq_nhdsZ hm) (fun u => (h u).val) t) fun v hv => ?_
  have hc : Clock.mean (probe v F) z = 0 := by
    change integralZ unitZ (fun t => difZ (freeze F t) z v) = 0
    rw [← hf.mean_dif hw hz, difZ_congr hm]
    exact difZ_const ..
  refine (hf.probed hw hv).recover hw hz (periodic_probe hp v) hc (fun u => ?_) t
  rw [tick_probe (hf.holAt hz)]
  exact (h u).dif0 (((hf.ticked hw).frozen u).holAt hz) hv

end

/-! ## Quadratic forms -/

section
variable {B : KMat 4 4}

theorem form_symm (hb : B.IsSymm) (p q) : form B p q = form B q p := by
  unfold form
  rw [Matrix.dotProduct_mulVec, dotProduct_comm, ← Matrix.vecMul_transpose, hb.eq]

theorem form_add_smul (B : KMat 4 4) (p k q : K4) (s : K) :
    form B (p + s • k) q = form B p q + s * form B k q := by
  rw [form, add_dotProduct, smul_dotProduct]
  rfl

theorem form_quad (hb : B.IsSymm) (p k : K4) (s : K) :
    form B (p + s • k) (p + s • k) =
      form B p p + 2 * form B p k * s + form B k k * s ^ 2 := by
  rw [form_add_smul, form_symm hb p, form_symm hb k, form_add_smul, form_add_smul,
    form_symm hb k p]
  ring

end

namespace Budget

section
variable {X R Y T Z V : Type} [AddCommGroup X] [Prices X] [Arcs X] [Reps X R]
  [Prices Y] [Arcs Y] [Reps Y T] [Prices Z] [Arcs Z] [Reps Z V]
  {w p q r : ℝ} {U : Set X}

theorem form {M : X → KMat 4 4} {f g : X → K4}
    (hm : Budget w q U M) (hf : Budget w p U f) (hg : Budget w r U g) :
    Budget w (p + (q + r)) U (fun x => Tone.form (M x) (f x) (g x)) :=
  hf.dot (hm.mulVec hg)

theorem pair {f : X → Y} {g : X → Z} (hf : Budget w p U f) (hg : Budget w p U g) :
    Budget w p U (fun x => (f x, g x)) :=
  ⟨⟨hf.lifts.pair hg.lifts, fun _ hx => (hf.hol hx).pair (hg.hol hx)⟩,
    fun _ hx => (hf.value hx).pair (hg.value hx)⟩

variable [Module K X] [Cart X] [ArcTheory]
  [AddCommGroup Y] [Module K Y] [Cart Y] {f : X → Y}

theorem jump (hf : Budget w p U f) (hw : Avg.Wide w U)
    {x y} (hx : x ∈ U) (hq : w ≤ q) (hy : y ∈ disc q x) :
    High (p + q - w) (f y - f x) :=
  (hf.hol hx).high_sub_disc (fun _ hz => hf.value (hw x hx hz))
    (disc_anti hq hy) mem_disc_self hy

end

end Budget

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Tone
