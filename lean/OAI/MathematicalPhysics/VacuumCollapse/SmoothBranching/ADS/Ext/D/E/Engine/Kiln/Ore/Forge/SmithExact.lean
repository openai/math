module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E.Engine.Kiln.Ore.Forge.Forge
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.EE.Ward
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Solo.Folio
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseArcTheory
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseElementary

/-!
# Exact slot equations

Taking physical responses to axial equations, for F D5–D10, ADS bchirp.
`Forge.Smith`: all clauses except `estimates`.

* Axial descent (to a transaction on a `Patch`).
* `Sounds`: restoring carrier phases. Compatibility with the shifted derivative.
* Frames: covariance under fixed chart pull followed by constant metric scaling.
  A response packet from a physical series is thus realized (`Lift`) by another
  physical series in the new frame, with boosted vacuum background.
* Squarefree singletons give linearizations. `batch` presents the shifted
  jets as a coffer; compatibility via coffer rotation shows that the
  shifted density is indeed the one read from the series. Together with
  linearity at the top coefficient this identifies `src`.
* Extracting coefficients in the Bianchi identity of the physical series:
  the Ward identity, also keeping co-singletons open. In the fully conserved
  case, the top linear correction is separately divergence-free.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E.Engine.Kiln.Ore.Forge

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

noncomputable section

open ZoomCalc Elastic.Taylor Elastic.Taylor.Oven Raw Filter
open scoped Classical Matrix

variable {σ : Type}

section
variable [Zoom]
/-! ## Axial restriction -/

lemma wide_mem {S : Set K4} (h : WideZ S) {x} (hx : x ∈ S) :
    ∀ᶠ y in nhdsZ x, y ∈ S :=
  h.imp fun _ hr => hr _ hx

lemma det_ofK (g : SW.Mat K) : (g.map KC.ofK).det = (g.det : KC) :=
  ((algebraMap K KC).map_det g).symm

namespace Space

variable {s : Space} {a : Patch} {p : Hz} {q : Freq} {y : MF} {u : Wave}

lemma Printed.at' {A : Type} {y : K4 → A} {z}
    (h : s.Printed a y z) {x} (hx : x ∈ s.S) :
    y x = z (drop a x) := h hx

lemma Printed.zero {A : Type} [Zero A] :
    s.Printed a (0 : K4 → A) 0 :=
  fun _ _ => rfl

lemma drop_add (x v : K4) (t : K) :
    drop a (x + t • v) = drop a x + t • drop a v := by
  ext i
  fin_cases i <;> simp [drop]
  ring

lemma drop_single (i) :
    drop a (Pi.single i 1) = a.partials i := by
  ext j
  fin_cases j <;> fin_cases i
  · exact (show (0 : K) - a.ν * 1 = -a.ν by rw [mul_one, zero_sub])
  · exact (show (1 : K) - a.ν * 0 = 1 by rw [mul_zero, sub_zero])
  · exact (show (0 : K) - a.ν * 0 = 0 by rw [mul_zero, sub_zero])
  · exact (show (0 : K) - a.ν * 0 = 0 by rw [mul_zero, sub_zero])
  all_goals rfl

variable (ha : s.Axial a)
include ha

lemma Printed.der (hp : s.Printed a p q) (hy : s.Printed a y u) (i) :
    s.Printed a (der p i y) (a.der q i u) := by
  intro x hx
  simp only [Function.comp_apply, Space.der, Patch.der, hp.at' hx, hy.at' hx]
  congr 1
  apply difZ_congr_line
  filter_upwards [(limZ_line x (Pi.single i 1)).tendsto.eventually (wide_mem ha.wide hx)] with t ht
  rw [hy.at' ht, drop_add, drop_single]

lemma Printed.der1 (hp : s.Printed a p q) (hy : s.Printed a y u) {x} (hx : x ∈ s.S) :
    (fun i => Space.der p i y x) = (fun i => a.der q i u (drop a x)) :=
  funext fun i => Printed.der ha hp hy i hx

lemma Printed.der2 (hp : s.Printed a p q) (hy : s.Printed a y u) {x} (hx : x ∈ s.S) :
    (fun i j => Space.der p i (Space.der p j y) x) =
      fun i j => a.der q i (a.der q j u) (drop a x) :=
  funext fun i => funext fun j => Printed.der ha hp (Printed.der ha hp hy j) i hx

lemma Axial.vol {x} (hx : x ∈ s.S) :
    vol s.g x = a.vol (drop a x) := by
  have h := ha.negative x hx
  rw [ha.bg.1.at' hx, Patch.bg, det_ofK, KC.ofK_re] at h
  rw [Raw.vol, ha.bg.1.at' hx, Patch.bg, det_ofK, ← KC.ofK_neg,
    KC.sqrt_ofK (neg_pos.mpr h), Patch.vol]

lemma Printed.lin (hp : s.Printed a p q) (hy : s.Printed a y u) :
    s.Printed a (s.lin p y) (a.lin q u) := by
  intro x hx
  rw [Function.comp_apply, Space.lin, Patch.lin, ha.lam, ha.vol hx, ha.bg.1.at' hx, hy.at' hx,
    Printed.der1 ha .zero ha.bg.1 hx, Printed.der2 ha .zero ha.bg.1 hx,
    Printed.der1 ha hp hy hx, Printed.der2 ha hp hy hx]

public lemma press : s.Press a where
  lin hp hy := Printed.lin ha hp.1 hy.1
  div hp hy x hx := by
    rw [Function.comp_apply, Space.div, Patch.div, Patch.gamma, ha.bg.1.at' hx, hy.1.at' hx,
      Printed.der1 ha .zero ha.bg.1 hx, Printed.der1 ha hp.1 hy.1 hx]
  bend hp hy F x hx := by
    unfold Function.comp Space.bendOn Patch.bendOn Patch.bend
    rw [ha.bg.1.at' hx, hy.1.at' hx, Printed.der1 ha .zero ha.bg.1 hx,
      Printed.der1 ha hp.1 hy.1 hx]

end Space
namespace Bar
open Space

variable {b : Bar σ} {a : Patch} {p : σ → Freq}

lemma printed_hz (hp : ∀ i, b.Engraved a (b.p i) (p i)) (I) :
    b.Printed a (b.Hz I) (∑ i ∈ I, p i) := by
  intro x hx
  rw [Function.comp_apply, Bar.Hz, Finset.sum_apply, Finset.sum_apply]
  exact Finset.sum_congr rfl fun i _ => (hp i).1 hx

variable [Finite σ]

lemma printed_density (ha : b.Axial a) {y : Finset σ → MF} {f}
    (hp : ∀ i, b.Engraved a (b.p i) (p i)) (hy : ∀ J, b.Printed a (y J) (f J)) (I) :
    b.Printed a (fun x =>
      cook b.Λ (vol b.g x) (fun J => y J x)
        (fun i J => der (b.Hz J) i (y J) x)
        (fun i j J => der (b.Hz J) i (der (b.Hz J) j (y J)) x) I)
      (a.density p f I) := by
  intro x hx
  rewrite [Function.comp_apply, Patch.density]
  dsimp only
  refine congr ?_ rfl
  refine congr (congr (congr (congr (congrArg cook ha.lam) (ha.vol hx)) ?_) ?_) ?_
  · exact funext fun J => hy J hx
  · exact funext fun _ => funext fun J =>
      Printed.der ha (printed_hz hp J) (hy J) _ hx
  · exact funext fun _ => funext fun _ => funext fun J =>
      Printed.der ha (printed_hz hp J)
        (Printed.der ha (printed_hz hp J) (hy J) _) _ hx

public lemma impression (ha : b.Axial a) : b.Impression a where
  op I _ _ hp hy := Printed.lin ha (printed_hz hp I) hy.1
  src I p y hp hy := by
    simp only [Bar.src, Patch.src]
    refine printed_density ha hp (fun J => ?_) I
    split
    · exact ha.bg.1
    rename_i hn
    split
    · exact (hy _ ‹_› (Finset.nonempty_iff_ne_empty.mpr hn)).1
    · exact Printed.zero

end Bar

/-! ## Demodulation -/

namespace Space

variable {s : Space} {p : Hz} {t : Φ} {y y' : MF}
variable [ArcTheory] [Cal.ZoomTheory]
variable [ElemTheory] {x : K4}

open Cal
open EE.Spot (dm ddm)

lemma Sounds.d1 (h : s.Sounds t y y') (hw : WideZ s.S)
    (ht : s.Chord p t) (hx : x ∈ s.S) (ny : niceM y' x) :
    KC.phase (t x) • (fun i => der p i y x) = dm y' x := by
  funext i
  let v : K4 := Pi.single i 1
  have ht' : HasDifZ t x v (p x i) := by
    simpa only [ht.grad _ hx, v, dotProduct_single, mul_one] using
      (ht.hol x hx).hasDifZ v
  have hy' : HasDifZ y' x v (dm y' x i) := by
    have e : difZ y' x v = dm y' x i := by
      ext k l : 1
      exact ny.difZ_D i k l
    rw [← e]; exact (niceM_zoom.mp ny).hasDifZ _
  have md := (ht'.neg.phase.smul' hy').congr (g := y) (by
    filter_upwards [wide_mem hw hx] with z hz
    rw [KC.phase_neg, ← h z hz, inv_smul_smul₀ (KC.phase_ne_zero _)])
  have d := md.difZ
  rw [KC.phase_neg, KC.ofK_neg, ← h x hx, smul_smul, show
      (KC.phase (t x))⁻¹ * KC.I * -↑(p x i) * KC.phase (t x) =
        -(KC.I * ↑(p x i)) by field_simp, neg_smul] at d
  rw [Pi.smul_apply, der]
  dsimp only [v] at d
  rw [d, add_right_comm, neg_add_cancel, zero_add, smul_inv_smul₀ (KC.phase_ne_zero _)]

lemma Sounds.d2 (h : s.Sounds t y y') (hw : WideZ s.S)
    (ht : s.Chord p t) (hx : x ∈ s.S) (ny : ∀ z ∈ s.S, niceM y' z) :
    KC.phase (t x) • (fun i j => der p i (der p j y) x) = ddm y' x := by
  funext i j
  have h' : s.Sounds t (der p j y) (fun z => dm y' z j) :=
    fun z hz => congrFun (h.d1 hw ht hz (ny z hz)) j
  exact congrFun (h'.d1 hw ht hx (EE.Spot.nice_dm (ny x hx) j)) i

omit [Cal.ZoomTheory] [ElemTheory] [ArcTheory] in
lemma Chord.zero (s : Space) : s.Chord 0 0 where
  hol _ _ := .const 0
  grad x _ v := by rw [Pi.zero_apply, zero_dotProduct]; exact difZ_const ..

omit [Cal.ZoomTheory] [ElemTheory] in
lemma chord_sum {p : σ → Hz} {t : σ → Φ} (h : ∀ i, s.Chord (p i) (t i)) (I) :
    s.Chord (∑ i ∈ I, p i) (∑ i ∈ I, t i) := by
  induction I using Finset.induction_on with
  | empty => rw [Finset.sum_empty, Finset.sum_empty]; exact Chord.zero s
  | insert i I ne ih =>
    rw [Finset.sum_insert ne, Finset.sum_insert ne]
    refine ⟨fun x hx => ((h i).hol x hx).add (ih.hol x hx), fun x hx v => ?_⟩
    rw [Pi.add_apply, add_dotProduct, ← (h i).grad _ hx, ← ih.grad _ hx]
    exact ((((h i).hol _ hx).hasDifZ _).add ((ih.hol _ hx).hasDifZ _)).difZ

/-- A representative of the background on the slot. -/
structure Root (s : Space) (g : MF) : Prop where
  wide : WideZ s.S
  nice (x : K4) (hx : x ∈ s.S) : niceM g x
  bg : Set.EqOn s.g g s.S

variable {g : MF}

omit [ArcTheory] [Cal.ZoomTheory] [ElemTheory] in
lemma Root.dc (r : s.Root g) : s.Sounds 0 s.g g :=
  fun _ hx => by rw [Pi.zero_apply, KC.phase_zero, one_smul, r.bg hx]

lemma Root.dm (r : s.Root g) (hx : x ∈ s.S) :
    (fun i => der 0 i s.g x) = dm g x := by
  have e := r.dc.d1 r.wide (Chord.zero s) hx (r.nice x hx)
  rwa [Pi.zero_apply, KC.phase_zero, one_smul] at e

lemma Root.ddm (r : s.Root g) (hx : x ∈ s.S) :
    (fun i j => der 0 i (der 0 j s.g) x) = ddm g x := by
  have e := r.dc.d2 r.wide (Chord.zero s) hx r.nice
  rwa [Pi.zero_apply, KC.phase_zero, one_smul] at e

lemma Sounds.div (h : s.Sounds t y y') (r : s.Root g) (ht : s.Chord p t)
    (hx : x ∈ s.S) (ny : niceM y' x) :
    KC.phase (t x) • s.div p y x = Raw.div g y' x := by
  rw [Space.div, r.dm hx, r.bg hx, ← (EE.divDen_linear _).smul, h x hx, h.d1 r.wide ht hx ny]
  rfl

lemma Sounds.lin (h : s.Sounds t y y') (r : s.Root g) (ht : s.Chord p t)
    (ny : ∀ z ∈ s.S, niceM y' z) :
    s.Sounds t (s.lin p y) (L s.Λ g y') := by
  intro x hx
  have e : vol s.g x = vol g x := by rw [Raw.vol, Raw.vol, r.bg hx]
  rw [Space.lin, e, r.dm hx, r.ddm hx, r.bg hx, ← (EE.linDensity_linear ..).smul,
    h x hx, h.d1 r.wide ht hx (ny x hx), h.d2 r.wide ht hx ny]
  rfl

end Space

/-! ## Frames -/

namespace Frame

open Cal
variable {s : Space} {c : Frame} {Y : MF} {x : K4}

/-- Constant metric factor and the unsigned chart determinant. -/
abbrev a (c : Frame) : KC := (KC.ofK c.u ^ 2)⁻¹
abbrev b (c : Frame) (x : K4) : KC := KC.ofK |(c.J x).det|

/-- Frame representative using the canonical Jacobian. -/
abbrev boosted (c : Frame) (Y : MF) : MF :=
  fun x => c.a • EE.Spot.pull c.φ Y x

lemma Smooth.good (h : c.Smooth Y x) : EE.Spot.IsSymmAt Y (c.φ x) :=
  ⟨niceM_zoom.mpr h.hol, h.symm⟩

namespace Fits

variable (h : c.Fits s)
include h

lemma ne : c.a ≠ 0 :=
  inv_ne_zero (pow_ne_zero _ (show algebraMap K KC c.u ≠ 0 from ((map_ne_zero _).mpr h.unit)))

lemma lam' : s.Λ = c.a⁻¹ * c.Λ := by rw [a, inv_inv]; exact h.lam

lemma base (hx : x ∈ s.S) : EE.Spot.IsMetricAt c.g (c.φ x) where
  nice := (h.gauge x hx).good.nice
  eventually_isSymm := (h.gauge x hx).symm
  det_ne e := ne_of_lt (h.negative x hx) (by rw [e, KC.zero_re])

variable [Cal.ZoomTheory]

lemma jac (hx : x ∈ s.S) : Jac c.φ x = c.J x := by
  ext i j : 1
  have ny := niceV_zoom.mpr (h.hol x hx)
  refine (ny.difZ_D j i).symm.trans ?_
  rw [h.dif x hx, Matrix.mulVec_single_one]
  rfl

lemma jacC (hx : x ∈ s.S) : EE.Spot.jac KC c.φ x = c.jac x := by
  rw [EE.Spot.jac, h.jac hx]; rfl

lemma chart (hx : x ∈ s.S) : EE.Spot.IsChartAt c.φ x :=
  ⟨niceV_zoom.mpr (h.hol x hx), by rw [h.jac hx]; exact h.det x hx⟩

lemma boost (hx : x ∈ s.S) :
    c.metric Y x = c.boosted Y x := by
  rw [boosted, EE.Spot.pull, h.jacC hx]; rfl

lemma boosted_metric (hx : x ∈ s.S) :
    EE.Spot.IsMetricAt (c.boosted c.g) x :=
  ((h.base hx).pull (h.chart hx)).smul (nice_const _) h.ne

lemma boosted_symm (hx : x ∈ s.S) (hy : c.Smooth Y x) :
    EE.Spot.IsSymmAt (c.boosted Y) x := by
  have ny := hy.good.pull (h.chart hx).nice
  exact ⟨ny.nice.smul (nice_const _), ny.eventually_isSymm.mono fun _ hs => hs.smul _⟩

lemma root : s.Root (c.boosted c.g) :=
  ⟨h.wide, fun _ hx => (h.boosted_metric hx).nice, fun _ hx => (h.bg hx).trans (h.boost hx)⟩

/-- The volume factor across the frame is $a^2 b$. -/
lemma volume (hx : x ∈ s.S) :
    0 < (-(c.boosted c.g x).det).re ∧
    vol (c.boosted c.g) x = c.a^2 * (c.b x * vol c.g (c.φ x)) := by
  let r : K := ((c.u^2)⁻¹)^2 * |(c.J x).det|
  have r' : KC.ofK r = c.a^2 * c.b x := by
    simp only [r, KC.ofK_mul, KC.ofK_pow, KC.ofK_inv]
  have pr : 0 < r := mul_pos (sq_pos_of_ne_zero (inv_ne_zero (pow_ne_zero _ h.unit)))
    (abs_pos.mpr (h.det x hx))
  have hn : 0 < (-(c.g (c.φ x)).det).re := by
    rw [KC.neg_re]; exact neg_pos.mpr (h.negative x hx)
  have e : -(c.boosted c.g x).det = KC.ofK (r^2) * (-(c.g (c.φ x)).det) := by
    rw [boosted, EE.Spot.pull, EE.pull, h.jacC hx, Matrix.det_smul, Fintype.card_fin,
      Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose, Frame.jac, det_ofK, KC.ofK_pow,
      r', mul_pow, b, ← KC.ofK_pow |(c.J x).det|, sq_abs, KC.ofK_pow]
    ring
  have aux (t : K) (z : KC) (pt : 0 < t) (pz : 0 < z.re) : 0 < (KC.ofK t * z).re := by
    simpa [KC.mul_re] using mul_pos pt pz
  have np : 0 < (-(c.boosted c.g x).det).re := by
    rw [e]; exact aux _ _ (pow_pos pr _) hn
  rw [← mul_assoc, ← r', Raw.vol, Raw.vol]
  exact ⟨np, KC.sqrt_eq np (aux _ _ pr (KC.sqrt_re_pos hn)) (by
    rw [mul_pow, KC.sq_sqrt hn, ← KC.ofK_pow, ← e])⟩

lemma sign (hx : x ∈ s.S) :
    ∃ r : K, ∀ᶠ y in hood x, |(Jac c.φ y).det| = r * (Jac c.φ y).det := by
  have n := (h.chart hx).nice.jac.det
  rcases (h.chart hx).det_ne.lt_or_gt with hn | hp
  · refine ⟨-1, (n.neg.eventually_pos (neg_pos.mpr hn)).mono (fun _ h => ?_)⟩
    rw [abs_of_neg (neg_pos.mp h), neg_one_mul]
  · refine ⟨1, (n.eventually_pos hp).mono (fun _ h => ?_)⟩
    rw [abs_of_pos h, one_mul]

lemma density (hx : x ∈ s.S) (Y : MF) :
    ∃ r : KC, (fun y => r • EE.Spot.pullDen c.φ Y y) =ᶠ[hood x] c.density Y := by
  obtain ⟨r, hr⟩ := h.sign hx
  use KC.ofK r
  filter_upwards [hr, wide_mem h.wide hx] with y hr hy
  rw [h.jac hy] at hr
  rw [EE.Spot.pullDen, h.jacC hy, Frame.density, hr, KC.ofK_mul, Frame.jac, det_ofK, mul_smul]

variable [EE.Theory]

lemma lin (hx : x ∈ s.S) (hy : c.Smooth Y x) :
    L s.Λ (c.boosted c.g) (c.boosted Y) x =
      c.density (L c.Λ c.g Y) x := by
  have co := h.chart hx
  have g := h.base hx
  let μ y := c.b y * vol c.g (c.φ y)
  have e := co.linDensity_push g hy.good c.Λ (vol c.g) (ν := μ) (c.b x) rfl
  rw [Frame.density, ← h.jacC hx, h.lam']
  exact (EE.Spot.linDensity_smul_metric h.ne (g.pull co).nice c.Λ μ
      (hy.good.pull co.nice).nice (h.volume hx).2).trans
    (EE.Spot.eq_of_push (co.det_jac_ne KC).isUnit e)

lemma div (hx : x ∈ s.S) (hy : c.Smooth Y x)
    (hd : Raw.div c.g Y (c.φ x) = 0) :
    niceM (c.density Y) x ∧ Raw.div (c.boosted c.g) (c.density Y) x = 0 := by
  obtain ⟨r, e⟩ := h.density hx Y
  have co := h.chart hx
  have g := h.base hx
  have n := EE.Spot.nice_pullDen co hy.good.nice
  have nf := n.smul (nice_const r)
  refine ⟨nf.congr e, ?_⟩
  rw [Raw.div] at hd ⊢
  rw [← (EE.Spot.divDen_linear _).congr nf e,
    (EE.Spot.divDen_linear _).smul _ n]
  unfold boosted
  rw [EE.Spot.divDen_smul_metric h.ne (g.pull co).nice, co.divDen_pull g hy.good.nice, hd,
    Matrix.mulVec_zero, smul_zero, smul_zero]

public lemma rules [ArcTheory] [ElemTheory] : c.Rules s where
  lin {p t y Y} hp hy hY x hx := by
    have hs : s.Sounds t y (c.boosted Y) :=
      fun x hx => (hy x hx).trans (h.boost hx)
    exact (hs.lin h.root hp (fun x hx => (h.boosted_symm hx (hY x hx)).nice) x hx).trans
      (h.lin hx (hY x hx))
  div hp hy hY x hx hd :=
    have k := h.div hx (hY x hx) hd
    (smul_eq_zero.mp ((hy.div h.root hp hx k.1).trans k.2)).resolve_left (KC.phase_ne_zero _)

lemma vacuum_boost (hx : x ∈ s.S) :
    Raw.E s.Λ (c.boosted c.g) x = 0 := by
  have co := h.chart hx
  have g := h.base hx
  let μ y := c.b y * vol c.g (c.φ y)
  rw [h.lam']
  refine (EE.Spot.density_smul h.ne (g.pull co).nice c.Λ μ
      (h.volume hx).2).trans ?_
  rw [EE.Spot.eq_of_push (co.det_jac_ne KC).isUnit
      (co.density_push g c.Λ (vol c.g) (ν := μ) (c.b x) rfl),
    ← Raw.E, h.vacuum _ hx, mul_zero, zero_mul, smul_zero]

end Fits
end Frame

/-! ## Realization by a series of fields -/

abbrev Curves (σ : Type) := Series σ MF

variable [Finite σ]

abbrev ν (G : Curves σ) := EE.Formal.vol G (vol (G 0))

abbrev ρ (Λ : KC) (G : Curves σ) : Curves σ :=
  EE.Formal.density (Series.C Λ) (ν G) G

structure Bar.Lift (b : Bar σ) (t : σ → Φ) (G : Curves σ) : Prop where
  root : b.Root (G 0)
  negative (x) (hx : x ∈ b.S) : 0 < (-(G 0 x).det).re
  vacuum (x) (hx : x ∈ b.S) : Raw.E b.Λ (G 0) x = 0
  metric (x) (hx : x ∈ b.S) : EE.Formal.IsMetricAt G x
  chord (i) : b.Chord (b.p i) (t i)
  y {I} (hn : I.Nonempty) :
    b.Sounds (∑ i ∈ I, t i) (b.y I) (G (MI.mark I))
  F {I} (hn : I.Nonempty) :
    b.Sounds (∑ i ∈ I, t i) (b.F I) (ρ b.Λ G (MI.mark I))

lemma Frame.push_eq (c : Frame) (Y : Finset σ → MF) (I) :
    c.push Y I = ρ c.Λ (Series.squarefree Y) (MI.mark I) :=
  rfl

namespace Frame.Strikes

open Cal

variable {c : Frame} {b : Bar σ} {t : σ → Φ} {Y : Finset σ → MF} (h : c.Strikes b Y t) {x : K4}
include h

lemma dc' : Series.squarefree Y 0 = c.g := by
  rw [← MI.mark_empty, Series.squarefree_mark, h.dc]

abbrev series (c : Frame) (Y : Finset σ → MF) : Curves σ :=
  c.a • EE.Formal.pull c.φ (Series.squarefree Y)

lemma dc_boost : series c Y 0 = c.boosted c.g :=
  congrArg c.boosted h.dc'

lemma good (hx : x ∈ b.S) :
    EE.Formal.IsMetricAt (Series.squarefree Y) (c.φ x) where
  isSymmAt n := by
    change EE.Spot.IsSymmAt (if h : ∃ I, MI.mark I = n then Y h.choose else 0) _
    split
    · exact (h.smooth _ _ hx).good
    · exact ⟨niceM_zoom.mpr (.const 0), .of_forall fun _ => Matrix.isSymm_zero⟩
  det_ne := by rw [h.dc']; exact (h.fits.base hx).det_ne

variable [Cal.ZoomTheory] [EE.Theory]

lemma smul_pull (hx : x ∈ b.S) (I : Finset σ) :
    ρ b.Λ (series c Y) (MI.mark I) x = c.density (c.push Y I) x := by
  have co := h.fits.chart hx
  have v : vol (series c Y 0) x = c.a^2 * c.b x * vol (Series.squarefree Y 0) (c.φ x) := by
    rw [h.dc_boost, h.dc', (h.fits.volume hx).2, mul_assoc]
  have e := EE.Formal.density_smul_pull co (h.good hx) h.fits.ne
    (Series.C c.Λ) _ _ v (MI.mark I)
  rw [Frame.density, ← h.fits.jacC hx, Frame.push_eq, ρ, h.fits.lam', map_mul]
  -- Coefficient arguments: avoid reducing the formal density under the projection.
  with_reducible exact EE.Spot.eq_of_push (co.det_jac_ne KC).isUnit e

lemma lift : ∃ G, b.Lift t G :=
  ⟨series c Y, {
    root := by rw [h.dc_boost]; exact h.fits.root
    negative := fun _ hx => by rw [h.dc_boost]; exact (h.fits.volume hx).1
    vacuum := fun _ hx => by rw [h.dc_boost]; exact h.fits.vacuum_boost hx
    metric := fun _ hx => ((h.good hx).pull (h.fits.chart hx)).smul h.fits.ne
    chord := h.chord
    y := fun {I} hn x hx => by
      change _ = c.boosted (Series.squarefree Y (MI.mark I)) x
      rw [Series.squarefree_mark, ← h.fits.boost hx]
      exact h.metric hn x hx
    F := fun hn x hx => (h.density hn x hx).trans (h.smul_pull hx _).symm }⟩

end Frame.Strikes

namespace Bar.Lift

open Cal

variable [ArcTheory] [ElemTheory]

omit [ArcTheory] in
lemma holAt_sqrt {z : KC} (hz : 0 < z.re) : HolAt KC.sqrt z := by
  obtain ⟨p, hp⟩ := exists_low hz.ne'
  have h : Low p z := fun e => hp e.re
  refine ⟨p, (hol_csqrt h).mono (fun y hy => ⟨hy, ?_⟩)⟩
  have e := (show High p (y-z) from hy).re.abs_lt hp
  rw [KC.sub_re, abs_of_pos hz] at e
  exact (sub_lt_sub_iff_right _).mp ((zero_sub z.re).trans_lt (abs_lt.mp e).1)

variable [Cal.ZoomTheory] {b : Bar σ} {t : σ → Φ} {G : Curves σ} (h : b.Lift t G) {x : K4}
include h

lemma nice_vol (hx : x ∈ b.S) : nice (vol (G 0)) x :=
  (holAt_sqrt (h.negative x hx)).comp (f := fun y => -(G 0 y).det)
    ((h.root.nice x hx).det.neg)

omit [ArcTheory] [ElemTheory] [Cal.ZoomTheory] in
lemma sq (hx : x ∈ b.S) :
    ∀ᶠ y in hood x, vol (G 0) y ^ 2 = -(G 0 y).det :=
  (wide_mem h.root.wide hx).mono fun y hy => KC.sq_sqrt (h.negative y hy)

lemma volume (hx : x ∈ b.S) : EE.Formal.IsVolumeAt G (ν G) x :=
  (h.metric x hx).isVolumeAt (h.nice_vol hx) (h.sq hx)

lemma volume_zero (hx : x ∈ b.S) : EE.Spot.IsVolumeAt (G 0) (vol (G 0)) x :=
  (h.metric x hx).zero.isVolumeAt_of_sq_neg (h.nice_vol hx) (h.sq hx)

end Bar.Lift

end

open Solo

variable [Finite σ]

/-! ## Singleton algebra -/

section
variable {R : Type} [Field R] [CharZero R]

/-- A coffer assembled from jets on subsets. -/
@[expose] public def rack (Λ μ : R) (f : Finset σ → Rod R) : Coffer σ R :=
  ⟨Λ, μ, Rod.make f⟩

omit [Finite σ] [CharZero R] in
public lemma rack_jet (Λ μ : R) (f : Finset σ → Rod R) (I) :
    (rack Λ μ f).jet I = f I :=
  Rod.make_part f I

omit [Finite σ] [CharZero R] in
public lemma rack_root (Λ μ : R) (f : Finset σ → Rod R) :
    (rack Λ μ f).root = (f ∅).g := by
  rw [← Coffer.jet_empty_g, rack_jet]

namespace Peek
variable (c : Coffer σ R)

omit [CharZero R] in
lemma mul_one_leg (a b : Series σ R) (i : σ) :
    (a * b) (MI.mark {i}) =
      a (MI.mark ∅) * b (MI.mark {i}) + a (MI.mark {i}) * b (MI.mark ∅) := by
  have e : ({i} : Finset σ).powerset = {∅, {i}} := by ext I; simp [Finset.subset_singleton_iff]
  rw [Series.mul_mark, e, Finset.sum_insert (by simp), Finset.sum_singleton,
      Finset.sdiff_empty, Finset.sdiff_self]

lemma christ_one (i : σ) :
    c.christ {i} = EE.christ (c.upper ∅) (c.jet {i}).dg +
      EE.christ (c.upper {i}) (c.jet ∅).dg := by
  funext j k l
  simp only [Coffer.christ, Coffer.christSeries, EE.christ, Pi.add_apply]
  rw [← EE.map_half (Series.C (σ := σ) (R := R)), Series.C_mul_apply,
    Series.sum_apply]
  simp only [mul_one_leg, Finset.sum_add_distrib, mul_add, Series.sub_apply, Series.add_apply]
  rfl

variable [FolioTheory]

lemma christ_dc :
    c.christ ∅ = EE.christ c.root⁻¹ (c.jet ∅).dg := by
  rw [← c.facts.upper_empty]
  funext j k l
  simp only [Coffer.christ, Coffer.christSeries, EE.christ]
  rw [← EE.map_half (Series.C (σ := σ) (R := R)), Series.C_mul_apply, Series.sum_apply]
  have mul (a b : Series σ R) :
      (a*b) (MI.mark ∅) = a (MI.mark ∅) * b (MI.mark ∅) := by
    rw [MI.mark_empty]
    exact map_mul Series.head a b
  simp only [mul, Series.sub_apply, Series.add_apply]
  rfl

lemma one (i : σ) (hg : EE.IsMetric c.root) (hm : c.μ ≠ 0) :
    c.density {i} =
      EE.linDensity c.Λ c.μ c.root c.root⁻¹ (c.jet ∅).dg (c.jet ∅).ddg
        (c.jet {i}).g (c.jet {i}).dg (c.jet {i}).ddg ∧
    c.christ {i} =
      EE.linChrist c.root⁻¹ (c.jet ∅).dg (c.jet {i}).g (c.jet {i}).dg := by
  let f I := (∏ _j ∈ I, (0 : R)) • c.jet I
  let d := rack c.Λ c.μ f
  have jd (I) : d.jet I = (∏ _j ∈ I, (0 : R)) • c.jet I := rack_jet _ _ f I
  have rot : c.Rotation d {i} 1 1 (fun _ => 0) :=
    ⟨by rw [one_pow, one_mul]; rfl, (one_mul _).symm,
     fun I _ => by rw [jd, Rod.scale_one]⟩
  have same : ∀ I, I ⊂ {i} → c.jet I = d.jet I := by
    intro I h
    have : I = ∅ := by simpa using h
    rw [jd, this, Finset.prod_empty, one_smul]
  have e := c.facts.density_top (Finset.singleton_nonempty i) (d := d) rfl rfl same hg hm
  have u := c.facts.upper_top (Finset.singleton_nonempty i) same hg
  have z : d.jet {i} = 0 := by rw [jd, Finset.prod_singleton, zero_smul]
  have zg : (d.jet {i}).g = 0 := by rw [z]; rfl
  have zd : (d.jet {i}).dg = 0 := by rw [z]; rfl
  have zdd : (d.jet {i}).ddg = 0 := by rw [z]; rfl
  rw [rot.facts.density, Finset.prod_singleton, mul_zero, zero_smul,
    zg, zd, zdd, sub_zero, sub_zero, sub_zero, sub_zero] at e
  rw [rot.facts.upper, Finset.prod_singleton, zero_smul, sub_zero, zg, sub_zero] at u
  refine ⟨e, ?_⟩
  rw [christ_one, c.facts.upper_empty, u, EE.linChrist]

end Peek

lemma rack_raw (Λ : R) (f : Finset σ → Rod R) :
    let y := fun I => (f I).g
    (rack Λ 1 f).densitySeries =
      EE.density (Series.C Λ) (Tree.vol y) (Tree.series y) (Tree.inv y)
        (fun i => Tree.series (fun I => (f I).dg i))
        (fun i j => Tree.series (fun I => (f I).ddg i j)) := by
  dsimp only
  rw [Coffer.densitySeries, Coffer.volSeries, Coffer.upperSeries, Coffer.di, rack_root,
    show (rack Λ 1 f).μ = 1 from rfl, map_one]
  rfl

lemma cook_eq (Λ μ : R) (y : Finset σ → SW.Mat R)
    (d : Fin 4 → Finset σ → SW.Mat R)
    (dd : Fin 4 → Fin 4 → Finset σ → SW.Mat R)
    (m : Tree.M (Series σ R))
    (e : m = EE.density (Series.C Λ) (Tree.vol y) (Tree.series y) (Tree.inv y)
      (fun i => Tree.series (d i)) (fun i j => Tree.series (dd i j))) (I) :
    μ • Series.mat m (MI.mark I) = cook Λ μ y d dd I := by
  rw [e, cook]

lemma rack_density [FolioTheory] (Λ μ : R) (f : Finset σ → Rod R) (I) :
    (rack Λ μ f).density I =
      cook Λ μ (fun J => (f J).g) (fun i J => (f J).dg i)
        (fun i j J => (f J).ddg i j) I := by
  have r : (rack Λ 1 f).Rotation (rack Λ μ f) I 1 μ (fun _ => 1) := by
    constructor
    · rw [one_pow, one_mul]; rfl
    · exact (mul_one _).symm
    · intro J _
      rw [Finset.prod_const_one, one_smul, Rod.scale_one, rack_jet, rack_jet]
  rw [r.facts.density, one_pow, Finset.prod_const_one, mul_one, mul_one,
    Coffer.density]
  apply cook_eq
  exact rack_raw Λ f

end

/-! ## Coffer from modulated fields -/

variable [Zoom]

namespace Space

@[expose] public def rod (p : Hz) (y : MF) (x : K4) : Rod KC :=
  (y x, fun i => der p i y x, fun i j => der p i (der p j y) x)

lemma der_zero (p : Hz) (i) : der p i 0 = (0 : MF) := by
  funext x; rw [der, Pi.zero_apply, smul_zero, add_zero]; exact difZ_const ..

public lemma rod_zero (p : Hz) (x) : rod p 0 x = 0 := by
  simp only [rod, der_zero]; rfl

@[expose] public def batch (s : Space) (p : Finset σ → Hz) (y : Finset σ → MF) (x : K4) :
    Coffer σ KC :=
  rack s.Λ (vol s.g x) (fun J => rod (p J) (y J) x)

variable {s : Space} {p : Finset σ → Hz} {y : Finset σ → MF} {x : K4}

omit [Finite σ] in
public lemma batch_jet (J) :
    (s.batch p y x).jet J = rod (p J) (y J) x :=
  rack_jet ..

omit [Finite σ] in
public lemma batch_root (hy : y ∅ = s.g) :
    (s.batch p y x).root = s.g x := by
  rw [← Coffer.jet_empty_g, batch_jet, hy]
  rfl

variable [FolioTheory] (hy : y ∅ = s.g) (hp : p ∅ = 0)
  (hg : EE.IsMetric (s.g x)) (hm : vol s.g x ≠ 0)
include hy hp hg hm

public lemma batch_one (i : σ) :
    (s.batch p y x).density {i} = s.lin (p {i}) (y {i}) x := by
  rw [(Peek.one _ _ (by rw [batch_root hy]; exact hg) hm).1, batch_root hy, batch_jet,
    batch_jet, hp, hy]
  rfl

lemma batch_christ (i : σ) :
    (s.batch p y x).christ {i} =
      EE.linChrist (s.g x)⁻¹ (fun j => der 0 j s.g x)
        (y {i} x) (fun j => der (p {i}) j (y {i}) x) := by
  rw [(Peek.one _ _ (by rw [batch_root hy]; exact hg) hm).2, batch_root hy, batch_jet,
    batch_jet, hp, hy]
  rfl

lemma batch_top {z : Finset σ → MF} {I : Finset σ} (hn : I.Nonempty)
    (e : ∀ J, J ⊂ I → y J = z J) (zero : z I = 0) :
    (s.batch p y x).density I - s.lin (p I) (y I) x = (s.batch p z x).density I := by
  have same : ∀ J, J ⊂ I → (s.batch p y x).jet J = (s.batch p z x).jet J := by
    intro J hj; rw [batch_jet, batch_jet, e J hj]
  have zz : (s.batch p z x).jet I = 0 := by rw [batch_jet, zero, rod_zero]
  rw [sub_eq_iff_eq_add, ← sub_eq_iff_eq_add',
    (s.batch p y x).facts.density_top hn (d := s.batch p z x) rfl rfl same
      (by rw [batch_root hy]; exact hg) hm, batch_root hy, zz, batch_jet, batch_jet, hp, hy]
  simp only [Rod.g, Rod.dg, Rod.ddg, Prod.fst_zero, Prod.snd_zero, sub_zero]
  rfl

end Space

namespace Bar

@[expose] public def strict (b : Bar σ) (I J : Finset σ) : MF :=
  if J = ∅ then b.g else if J ⊂ I then b.y J else 0

def full (b : Bar σ) (I : Finset σ) : MF :=
  if I = ∅ then b.g else b.y I

omit [Finite σ] in
lemma full_dc (b : Bar σ) : b.full ∅ = b.g := ite_eq_left rfl

omit [Finite σ] in
lemma full_y (b : Bar σ) {I : Finset σ} (hi : I.Nonempty) :
    b.full I = b.y I := ite_eq_right hi.ne_empty

omit [Finite σ] in
public lemma Hz_empty (b : Bar σ) : b.Hz ∅ = 0 := Finset.sum_empty

public lemma strict_density [FolioTheory] (b : Bar σ) (I : Finset σ) (x) :
    (b.batch b.Hz (b.strict I) x).density I = b.src I x := by
  rewrite [Space.batch, rack_density, Bar.src]
  rfl

lemma full_top [FolioTheory] (b : Bar σ) {I : Finset σ} (hn : I.Nonempty)
    {x} (hg : EE.IsMetric (b.g x)) (hm : vol b.g x ≠ 0) :
    (b.batch b.Hz b.full x).density I - b.op I x = b.src I x := by
  rw [← strict_density, op, ← b.full_y hn]
  refine Space.batch_top b.full_dc b.Hz_empty hg hm hn ?_ ?_
  · intro J hj; simp only [full, strict, ite_eq_left hj]
  · rw [strict, ite_eq_right hn.ne_empty, ite_eq_right (lt_irrefl _)]

end Bar

/-! ## Coffer from series of fields -/

def field (Λ : KC) (G : Curves σ) (x : K4) : Coffer σ KC :=
  Coffer.form Λ (vol (G 0)) G x

section
variable (Λ : KC) (G : Curves σ) (x : K4)

omit [Finite σ] in
lemma field_root : (field Λ G x).root = G 0 x := rfl

omit [Finite σ] in
lemma field_jet (I) : (field Λ G x).jet I = Rod.spot (G (MI.mark I)) x := rfl

lemma field_density (I) :
    (field Λ G x).density I = ρ Λ G (MI.mark I) x := by
  unfold field
  with_reducible exact Coffer.form_density ..

lemma field_one [FolioTheory] (hg : EE.IsMetric (G 0 x)) (hm : vol (G 0) x ≠ 0) (i : σ) :
    ρ Λ G (MI.mark {i}) x = L Λ (G 0) (G (MI.mark {i})) x := by
  rw [← field_density, (Peek.one (field Λ G x) i hg hm).1, field_root, field_jet, field_jet,
    MI.mark_empty]
  rfl
end

public lemma Frame.peel [FolioTheory] (c : Frame) : c.Peel where
  single Y h x symm _ neg i := by
    have e : Series.squarefree Y 0 = c.g := by
      rw [← MI.mark_empty, Series.squarefree_mark, h]
    have hg : EE.IsMetric (Series.squarefree Y 0 x) := by
      rw [e]
      exact ⟨by rw [← h]; exact (symm ∅).mem,
        (show (c.g x).det ≠ 0 from fun z => ne_of_lt neg (by rw [z, KC.zero_re])).isUnit⟩
    have hm : vol (Series.squarefree Y 0) x ≠ 0 := by
      rw [e]
      exact KC.sqrt_ne_zero (by rw [KC.neg_re]; exact neg_pos.mpr neg)
    rw [Frame.push_eq, field_one c.Λ _ _ hg hm, e, Series.squarefree_mark]

/-! ## Phase restoration -/

namespace Bar

abbrev note (t : σ → Φ) (I : Finset σ) : Φ := ∑ i ∈ I, t i

omit [Finite σ] in
lemma phase_note (t : σ → Φ) (I : Finset σ) (x) :
    KC.phase (note t I x) = ∏ i ∈ I, KC.phase (t i x) := by
  unfold note
  induction I using Finset.induction_on with
  | empty => rw [Finset.sum_empty, Pi.zero_apply, KC.phase_zero, Finset.prod_empty]
  | insert i I h ih =>
    rw [Finset.sum_insert h, Finset.prod_insert h, Pi.add_apply, KC.phase_add, ih]

omit [Finite σ] in
lemma phase_erase (t : σ → Φ) {I : Finset σ} (x) {i} (hi : i ∈ I) :
    KC.phase (note t {i} x) * KC.phase (note t (I.erase i) x) = KC.phase (note t I x) := by
  rw [phase_note, phase_note, phase_note, Finset.prod_singleton]
  exact Finset.mul_prod_erase _ (fun j => KC.phase (t j x)) hi

namespace Lift
open Cal

variable {b : Bar σ} {t : σ → Φ} {G : Curves σ} (h : b.Lift t G) {x : K4}
include h

lemma metric_y (I : Finset σ) :
    b.Sounds (note t I) (b.full I) (G (MI.mark I)) := by
  rcases I.eq_empty_or_nonempty with rfl|hn
  · rw [note, Finset.sum_empty, full_dc, MI.mark_empty]; exact h.root.dc
  · rw [b.full_y hn]; exact h.y hn

lemma vol (hx : x ∈ b.S) :
    Raw.vol b.g x = Raw.vol (G 0) x := by rw [Raw.vol, Raw.vol, h.root.bg hx]

lemma hm (hx : x ∈ b.S) : Raw.vol b.g x ≠ 0 := by
  rw [h.vol hx]; exact KC.sqrt_ne_zero (h.negative x hx)

lemma hg [Cal.ZoomTheory] (hx : x ∈ b.S) : EE.IsMetric (b.g x) := by
  rw [h.root.bg hx]; exact (h.metric x hx).zero.isMetric

lemma notes [ArcTheory] (I : Finset σ) : b.Chord (b.Hz I) (note t I) :=
  Space.chord_sum h.chord I

variable [ArcTheory] [ElemTheory] [Cal.ZoomTheory]

lemma phase_rotate (hx : x ∈ b.S) (I : Finset σ) :
    (b.batch b.Hz b.full x).Rotation (field b.Λ G x) I 1 1
      (fun i => KC.phase (t i x)) where
  Λ := by rw [one_pow, one_mul]; rfl
  μ := by rw [one_mul]; exact (h.vol hx).symm
  jet J _ := by
    rw [Space.batch_jet, field_jet, Rod.scale_one, ← phase_note]
    have hs := h.metric_y J
    have ny : ∀ z ∈ b.S, niceM (G (MI.mark J)) z :=
      fun z hz => ((h.metric z hz).isSymmAt _).nice
    exact Rod.ext (hs x hx).symm
      (hs.d1 h.root.wide (h.notes J) hx (ny x hx)).symm
      (hs.d2 h.root.wide (h.notes J) hx ny).symm

variable [FolioTheory]

lemma restored (hx : x ∈ b.S) {I : Finset σ} (hi : I.Nonempty) :
    b.F I x = (b.batch b.Hz b.full x).density I := by
  have e := (h.phase_rotate hx I).facts.density
  rw [one_pow, one_mul, one_mul, ← phase_note, field_density] at e
  exact smul_right_injective _ (KC.phase_ne_zero _) ((h.F hi x hx).trans e)

lemma pre_eq {I : Finset σ} (hi : I.Nonempty) : Set.EqOn (b.pre I) (b.src I) b.S := by
  intro x hx
  rw [pre, Pi.sub_apply, h.restored hx hi]
  exact b.full_top hi (h.hg hx) (h.hm hx)

lemma single (i : σ) : Set.EqOn (b.F {i}) (b.op {i}) b.S := by
  intro x hx
  have hi := Finset.singleton_nonempty i
  rw [h.restored hx hi, Space.batch_one b.full_dc b.Hz_empty (h.hg hx) (h.hm hx), b.full_y hi]

lemma christ (hx : x ∈ b.S) (i : σ) :
    (field b.Λ G x).christ {i} =
      KC.phase (note t {i} x) • EE.linChrist (b.g x)⁻¹ (fun j => Space.der 0 j b.g x)
        (b.y {i} x) (fun j => Space.der (b.p i) j (b.y {i}) x) := by
  rw [(h.phase_rotate hx {i}).facts.christ, one_mul, ← phase_note,
    Space.batch_christ b.full_dc b.Hz_empty (h.hg hx) (h.hm hx),
    b.full_y (Finset.singleton_nonempty _), Hz, Finset.sum_singleton]

end Lift
end Bar

/-! ## Coefficient of the Bianchi identity -/

abbrev kick (g : Fin 4 → Fin 4 → Fin 4 → KC) (m : KM) : z :=
  fun k => ∑ a, ∑ b, g k a b * m a b

lemma kick_zero (g : Fin 4 → Fin 4 → Fin 4 → KC) : kick g 0 = 0 := by
  funext k
  simp only [kick, Matrix.zero_apply, mul_zero, Finset.sum_const_zero, Pi.zero_apply]

lemma kick_smul (g : Fin 4 → Fin 4 → Fin 4 → KC) (m : KM) (r s : KC) :
    kick (r • g) (s • m) = (r*s) • kick g m := by
  funext k
  simp only [kick, Pi.smul_apply, Matrix.smul_apply, smul_eq_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ =>
    Finset.sum_congr rfl fun _ _ => mul_mul_mul_comm ..

lemma mark_sparse (I : Finset σ) (a b : Series σ KC)
    (h : ∀ J, J ⊆ I → J.card + 2 ≤ I.card → b (MI.mark J) = 0) :
    (a*b) (MI.mark I) = a (MI.mark ∅) * b (MI.mark I) +
      ∑ i ∈ I, a (MI.mark {i}) * b (MI.mark (I.erase i)) := by
  let T := I.image (fun i => ({i} : Finset σ))
  have t : ∅ ∉ T := by simp [T]
  have sub : insert ∅ T ⊆ I.powerset := by
    intro J hj
    rcases Finset.mem_insert.mp hj with rfl|hm
    · simp
    · rcases Finset.mem_image.mp hm with ⟨i, hi, rfl⟩
      simpa using hi
  rw [Series.mul_mark, ← Finset.sum_subset sub, Finset.sum_insert t, Finset.sdiff_empty]
  · dsimp only [T]
    rw [Finset.sum_image]
    · simp only [Finset.sdiff_singleton_eq_erase]
    · exact fun _ _ _ _ e => Finset.singleton_inj.mp e
  · intro J hj ne
    have hJ := Finset.mem_powerset.mp hj
    have hc : 2 ≤ J.card := by
      by_contra! lt
      apply ne
      rcases (show J.card = 0 ∨ J.card = 1 by omega) with h0|h1
      · rw [Finset.card_eq_zero.mp h0]
        exact Finset.mem_insert_self ..
      · rcases Finset.card_eq_one.mp h1 with ⟨i, rfl⟩
        exact Finset.mem_insert_of_mem <|
          Finset.mem_image_of_mem _ (Finset.singleton_subset_iff.mp hJ)
    have sum := Finset.card_sdiff_add_card_eq_card hJ
    rw [h (I \ J) Finset.sdiff_subset (by omega), mul_zero]

lemma div_sparse (I : Finset σ) (g : Fin 4 → Fin 4 → Fin 4 → Series σ KC)
    (W : Curves σ) (x : K4)
    (h : ∀ J, J ⊆ I → J.card + 2 ≤ I.card → W (MI.mark J) x = 0)
    (d : EE.divDen g (EE.Formal.packM W x) (EE.Formal.packDM W x) = 0) :
    let Γ J k a b := g k a b (MI.mark J)
    EE.divDen (Γ ∅) (W (MI.mark I) x) (EE.Spot.dm (W (MI.mark I)) x) +
      ∑ i ∈ I, kick (Γ {i}) (W (MI.mark (I.erase i)) x) = 0 := by
  intro Γ
  funext k
  have e := congrArg (fun A => Series.coeff A (MI.mark I)) (congrFun d k)
  have step (a b : Fin 4) := mark_sparse I (g k a b) (EE.Formal.packM W x a b) (by
    intro J hj hs
    change W (MI.mark J) x a b = 0
    rw [h _ hj hs]; rfl)
  simp only [EE.divDen, Series.add_apply, Series.sum_apply, step, Finset.sum_add_distrib] at e
  simp only [EE.divDen, kick, Pi.add_apply, Finset.sum_apply, add_assoc]
  rw [Finset.sum_comm (s := I)]
  refine Eq.trans (congrArg (_ + ·) (congrArg (_ + ·)
    (Finset.sum_congr rfl fun _ _ => Finset.sum_comm))) ?_
  exact e

lemma field_sparse [FolioTheory] (Λ : KC) (G W : Curves σ) (x : K4) (I : Finset σ)
    (h : ∀ J, J ⊆ I → J.card + 2 ≤ I.card → W (MI.mark J) x = 0)
    (d : EE.Formal.packV (EE.Formal.divDen G W) x = 0) :
    Raw.div (G 0) (W (MI.mark I)) x +
      ∑ i ∈ I, kick ((field Λ G x).christ {i}) (W (MI.mark (I.erase i)) x) = 0 := by
  have hc : EE.Spot.christ (G 0) x = (field Λ G x).christ ∅ := by
    rw [Peek.christ_dc, field_root, field_jet, MI.mark_empty]
    rfl
  rw [Raw.div, EE.Spot.divDen, hc]
  refine div_sparse I (field Λ G x).christSeries W x h ?_
  rw [EE.Formal.packV_divDen] at d
  rw [Coffer.christSeries, field, Coffer.form_upperSeries]
  exact d

namespace Bar.Lift
open Cal

variable {b : Bar σ} {t : σ → Φ} {G : Curves σ} (h : b.Lift t G)
  {x : K4} {I : Finset σ}
include h

lemma dc [FolioTheory] (hx : x ∈ b.S) :
    ρ b.Λ G (MI.mark ∅) x = 0 := by
  rw [← field_density, (field _ _ _).facts.density_empty, field_root, field_jet, MI.mark_empty]
  exact h.vacuum x hx

lemma zero (hx : x ∈ b.S) (hi : I.Nonempty) (z : b.Solves I) :
    ρ b.Λ G (MI.mark I) x = 0 := by
  rw [← h.F hi x hx, z hx, Pi.zero_apply, smul_zero]

variable [ArcTheory] [Cal.ZoomTheory] [ElemTheory]

lemma regular (hx : x ∈ b.S) (n) :
    EE.Spot.IsSymmAt (ρ b.Λ G n) x := by
  unfold ρ
  exact (h.metric x hx).density_isSymmAt _ (h.volume hx).nice n

variable [EE.Theory]

lemma bianchi (hx : x ∈ b.S) :
    EE.Formal.packV (EE.Formal.divDen G (ρ b.Λ G)) x = 0 :=
  (h.metric x hx).divDen_density _ (h.volume hx)

section
variable [FolioTheory]

lemma sparse (hi : I.Nonempty)
    (hs : ∀ J, J ⊆ I → J.Nonempty → J.card + 2 ≤ I.card → b.Solves J)
    (hx : x ∈ b.S) :
    KC.phase (note t I x) • b.div (b.Hz I) (b.F I) x +
      ∑ i ∈ I, kick ((field b.Λ G x).christ {i})
        (ρ b.Λ G (MI.mark (I.erase i)) x) = 0 := by
  rw [(h.F hi).div h.root (h.notes I) hx (h.regular hx _).nice]
  refine field_sparse _ _ _ _ _ (fun J hj hc => ?_) (h.bianchi hx)
  rcases J.eq_empty_or_nonempty with rfl|hn
  · exact h.dc hx
  · exact h.zero hx hn (hs J hj hn hc)

lemma ward (hn : 2 ≤ I.card)
    (hs : ∀ J, J ⊆ I → J.Nonempty → J.card + 2 ≤ I.card → b.Solves J)
    (x : K4) (hx : x ∈ b.S) :
    b.div (b.Hz I) (b.F I) x +
      ∑ i ∈ I, b.bendOn (b.p i) (b.y {i}) (b.F (I.erase i) x) x = 0 := by
  apply smul_right_injective _ (KC.phase_ne_zero (note t I x))
  dsimp only
  rw [smul_add, Finset.smul_sum, smul_zero,
    ← h.sparse (Finset.card_pos.mp (by omega)) hs hx]
  refine congrArg (_ + ·) (Finset.sum_congr rfl (fun i hi => ?_))
  have he : (I.erase i).Nonempty :=
    Finset.card_pos.mp (by rw [Finset.card_erase_of_mem hi]; omega)
  rw [h.christ hx, ← h.F he x hx, kick_smul, ← phase_erase t x hi]
  rfl

lemma div (hi : I.Nonempty) (hs : ∀ J, J ⊂ I → J.Nonempty → b.Solves J)
    (x : K4) (hx : x ∈ b.S) :
    b.div (b.Hz I) (b.F I) x = 0 := by
  have e := h.sparse hi (fun J hj hn hc =>
      hs J ⟨hj, fun ih => by have := Finset.card_le_card ih; omega⟩ hn) hx
  rw [Finset.sum_eq_zero, add_zero] at e
  · exact (smul_eq_zero.mp e).resolve_left (KC.phase_ne_zero _)
  · intro i hi
    suffices ρ b.Λ G (MI.mark (I.erase i)) x = 0 by rw [this, kick_zero]
    rcases (I.erase i).eq_empty_or_nonempty with he|he
    · rw [he]; exact h.dc hx
    · exact h.zero hx he (hs _ (Finset.erase_ssubset hi) he)

end

omit [EE.Theory] in
lemma pre_sound (hi : I.Nonempty) : b.Sounds (note t I) (b.pre I)
    (fun x => ρ b.Λ G (MI.mark I) x - L b.Λ (G 0) (G (MI.mark I)) x) := by
  intro x hx
  dsimp only [note, pre, op, Pi.sub_apply]
  rw [smul_sub, h.F hi x hx, (h.y hi).lin h.root (h.notes I)
    (fun _ hx => ((h.metric _ hx).isSymmAt _).nice) x hx]

omit [EE.Theory] in
lemma pre_symm (hi : I.Nonempty) (hx : x ∈ b.S) : (b.pre I x).IsSymm := by
  have s := (h.metric x hx).isSymmAt
  rw [← inv_smul_smul₀ (KC.phase_ne_zero (note t I x)) (b.pre I x),
    h.pre_sound hi x hx]
  exact ((h.regular hx _).isSymm.sub ((s _).linDensity_isSymm _ _ (s _))).smul _

lemma lin_div (hx : x ∈ b.S) (n) :
    Raw.div (G 0) (L b.Λ (G 0) (G n)) x = 0 := by
  rw [Raw.div, Raw.L,
    (h.metric x hx).zero.divDen_linDensity b.Λ (h.volume_zero hx)
      ((h.metric x hx).isSymmAt _),
    EE.Spot.varDivDen, ← Raw.E, h.vacuum x hx]
  funext k
  simp [EE.divDen]

lemma div_pre [FolioTheory] (hi : I.Nonempty) (hs : ∀ J, J ⊂ I → J.Nonempty → b.Solves J)
    (x : K4) (hx : x ∈ b.S) :
    b.div (b.Hz I) (b.pre I) x = 0 := by
  have n := (h.regular hx (MI.mark I)).nice
  have p : niceM (L b.Λ (G 0) (G (MI.mark I))) x :=
    (h.metric x hx).zero.nice_linDensity b.Λ (h.nice_vol hx)
      ((h.metric x hx).isSymmAt _).nice
  apply smul_right_injective _ (KC.phase_ne_zero (note t I x))
  dsimp only
  rw [(h.pre_sound hi).div h.root (h.notes I) hx (n.sub p), Raw.div,
    (EE.Spot.divDen_linear _).sub n p, ← Raw.div, ← Raw.div,
    h.lin_div hx, sub_zero, ← (h.F hi).div h.root (h.notes I) hx n, h.div hi hs x hx]

end Bar.Lift

public lemma Frame.Strikes.equations [ArcTheory] [Cal.ZoomTheory] [ElemTheory]
    [EE.Theory] [FolioTheory] {c : Frame} {b : Bar σ} {Y t}
    (hs : c.Strikes b Y t) : b.Equations := by
  obtain ⟨G, h⟩ := hs.lift
  exact {
    pre_eq := h.pre_eq
    single := h.single
    ward := h.ward
    div := h.div
    div_pre := h.div_pre
    pre_symm := fun hi _ hx => h.pre_symm hi hx }

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E.Engine.Kiln.Ore.Forge
