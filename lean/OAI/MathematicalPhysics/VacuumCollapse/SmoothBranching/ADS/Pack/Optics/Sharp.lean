module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Pack.APIOptic
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Pack.APIOpticThrough
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Pack.Optics.Frequency
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Pack.APIMoment
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Pack.APIThroughBridge
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseArcMore
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseIntegrationDisc

/-!
# Sharp optical estimates

ADS qpack. Several estimates work for profiles without
the helicity laws or annular condition, even though the main APIs
often assume them for uniformity. The messages of this file are:

* `Page` is an individual branch of an installation. Its Wigner
  self-density is supported in one of two tubes. For the diagonal
  matrix elements on the same page we get the thin window estimate;
  for pages on transverse planes we get a uniformly small characteristic instead.
* On one installation, the optical expectation splits into the
  direct and echo terms. The latter has gained the square of the
  width. On the direct part, the reflected branch exactly reduces to
  another unreflected one.
* The AF comparison is for direct self optics; the echo is a
  second-order error there too.
* `Passage`: Through estimates with a probe on another chart.
  We price the error in the pointwise expansion with retained optics,
  and also compare to the broader approximation, weakly through first
  order in the other width.
* Arc regularity in spite of thin installation: centered installation
  intertwines a Lorentz action. Use this to frame probes and deal
  with moving probes near transverse or self broad planes. We also
  get good angular regularity for the through field with optics retained.
* Provides OpticTheory, WingTheory, OpticThroughTheory.

This file is also internal; names matching theory fields are their proofs.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Pack.Optics

set_option autoImplicit false

-- Section lemmas can assume the relevant group of contracts, as in Crest.

set_option linter.unusedSectionVars false

@[expose] public section
noncomputable section

open scoped FastAdd

section
open scoped RealArith

open scoped Quick
open KSpin ZoomCalc
open scoped ComplexConjugate

variable [Zoom] [ArcTheory] [ElemTheory] [GenericTheory] [IntegrationTheory]
variable [FourierTheory] [LinChangeTheory] [KIPTheory] [PhaseTheory] [RotateTheory]
variable [SpinTheory] [InstallTheory] [PlaneTheory] [PlaneSpinTheory]

section

open Plane Filter

variable {p U V d r : ℝ}
variable {q q' u v : K} {Z Z' W : Zond} {a b : WallOsc}
variable {x x' y y' : Rad}

/-! ## Unfolding the two reflection branches -/

/-- One charted branch, before reflection. -/
def leaf (q u : K) (x : Rad) (i : Fin 2) : WallOsc :=
  winst q u (fun z => x z i)

lemma unfold_inst (q u : K) (x : Rad) :
    inst q u x = leaf q u x 0 + wflip (leaf q u x 1) := rfl

/-- Size control and support on one chart branch (possibly reflected). -/
structure Page (q : K) (p U : ℝ) (i : Bool) (a : WallOsc) : Prop where
  band : Band (U/2+p) a
  norm : Price (-3*p) (knorm2 a)
  tube {Z : Zond} : kwig a a Z ≠ 0 → BroadTube q i (U/2 + -p) Z

/-- Also record the chart-scaled support, for unreflected pages. -/
structure OpenPage (q u : K) (p U : ℝ) (a : WallOsc) : Prop
    extends Page q p U false a where
  support {Z : Zond} : kwig a a (twChart q u Z) ≠ 0 → Price (-p) Z

lemma norm_move {f : WallOsc → WallOsc} (h : OscMotion f) (ha : SoftZ a) :
    knorm2 (f a) = knorm2 a := by
  rw [knorm2, knorm2, ← kip2_re, ← kip2_re, h.kip ha ha]

lemma Budget.page (hx : Budget p x) (hp : 0 < p) (hu : Narrow 0 U u) (q : K) (i : Fin 2) :
    OpenPage q u p U (leaf q u x i) := by
  have h := hx.band.apply i
  have f := install q hu.pos
  have supp (Z) (e : kwig (leaf q u x i) (leaf q u x i) (twChart q u Z) ≠ 0) :
      Price (-p) Z := by
    rw [leaf, kwig_winst h.softZ h.softZ q hu.pos] at e
    exact (h.kwig h).support Z e
  refine { band := ?_, norm := ?_, tube := ?_, support := supp _ }
  · have e := f.pre_band hp.le hu.exactPrice h
    rw [abs_of_nonneg hu.width, add_comm p] at e
    exact e
  · rw [leaf, norm_move f.pre h.softZ]
    exact (pay_l2 h (fun z => hx.pay z i)).mono (by rarith)
  · intro Z
    obtain ⟨Z, rfl⟩ := (kSympl_twChart hu.pos q).bijective.2 Z
    exact fun e => broadTube_twChart hu.pos.le hu.exactPrice (supp Z e).snd q

variable {i j : Bool}

lemma Page.soft (ha : Page q p U i a) : SoftZ a := ha.band.softZ

lemma Page.flip (ha : Page q p U i a) : Page q p U (!i) (wflip a) where
  band := ha.band.precomp kOrth_flip.free.toLinearMap
    (fun _ => kOrth_flip.price_iff.mp) (fun _ => kOrth_flip.price_iff.mpr)
  norm := by rw [norm_move osc_laws.flip ha.soft]; exact ha.norm
  tube {Z} h := by
    rw [kwig_wflip ha.soft ha.soft] at h
    simpa only [twFlip_twFlip] using (ha.tube h).flip

/-! ## Unreflected window -/

lemma diag (hp : 0 < p) (hu : Narrow 0 U u)
    (ha : OpenPage q u p U a) (hb : OpenPage q u p U b) :
    Screen p U (-6*p) u a b :=
  ⟨hp, hu, ha.band, hb.band,
    (pay_kite ha.soft hb.soft ha.norm hb.norm u).mono (by rarith)⟩

lemma diag_window (hu : Narrow 0 U u)
    (ha : OpenPage q u p U a) (hb : OpenPage q u p U b) :
    Windowed (twLoc q u) p u a b := by
  have m := kSympl_twChart hu.pos q
  intro v hv d W g
  obtain ⟨Z, f, e⟩ := (hb.soft.weylShift _).overlap_kwig ha.soft hv
  rw [hb.soft.kwig_weylShift hb.soft] at f
  obtain ⟨Z, rfl⟩ := m.bijective.2 Z
  obtain ⟨Y, hy⟩ := m.bijective.2 (K.sqrt u • v)
  rw [← hy, ← m.linear.map_sub] at f
  have h := (ha.support e).sub (hb.support f)
  rw [sub_sub_cancel] at h
  have k : psPair v (twLoc q u W) = psPair Y W := by
    rw [← m Y W, hy, twChart, psPair_smul_left, psPair_smul_right,
      mul_inv_cancel_left₀ (K.sqrt_pos.mpr hu.pos).ne']
  rw [k]
  exact (price_ps h g).mono (by rarith)

/-! ## Crossed tubes

The characteristic for cross terms is uniformly **small**. By Moyal,
its square tests diagonal Wigners against one another with a translation.
Their tubes meet on volume controlled by both widths. To price that
volume even for unequal widths, change variables symplectically,
rescaling the two complementary lengths to their geometric mean.
-/

lemma tube_vol {f : Zond → KC} {r t d : ℝ} (hf : SoftZ f) (pf : Price d f)
    (width : ∀ Z W, f Z ≠ 0 → f W ≠ 0 →
      BroadTube q false r (Z - W) ∧ BroadTube q true t (Z - W)) :
    Price (d + 8*((r+t)/2)) (∫ᶻ Z, f Z) := by
  by_cases h : ∃ W, f W ≠ 0
  swap
  · push Not at h
    simp only [h, integralZ_zero]
    exact .zero
  obtain ⟨W, h⟩ := h
  let s := mon (r-t)
  have m := kSympl_twChart (u := s) (mon_pos _) q
  rw [← volumeZ_translate W hf.integrableZ, ← m.integralZ_comp (hf.translate W).integrableZ]
  refine price_vol
    (((hf.translate W).precomp (m.linear.mk' _) m.bijective.1).lifts) (fun _ => pf _) ?_
  intro Z hz
  change f (twChart q s Z + W) ≠ 0 at hz
  have f := width _ _ hz h
  rw [add_sub_cancel_right, BroadTube, BroadTube, twChart_eq (mon_pos _).le,
    twUnmove_twMove] at f
  have e : ExactPrice ((r-t)/2) (K.sqrt s) := (ExactPrice.mon _).sqrt (mon_pos _).le
  have x : Price t ((K.sqrt s)⁻¹ • Z.1) := f.2
  have y : Price r (K.sqrt s • Z.2) := f.1
  constructor
  · rw [← smul_inv_smul₀ e.ne_zero Z.1]
    exact (e.price.smul x).mono (by rarith)
  · rw [← inv_smul_smul₀ e.ne_zero Z.2]
    exact (e.inv.price.smul y).mono (by rarith)

/-- Crossing by reflection or separation. -/
def Crossed (p : ℝ) (q q' : K) (i j : Bool) : Prop :=
  q' = q ∧ j = (!i) ∨ Across p q q'

lemma Crossed.opposite (hp : 0 < p) (c : Crossed p q q' i j)
    (a : BroadTube q i (U/2 + -p) Z) (b : BroadTube q' j (V/2 + -p) Z) (le : V ≤ U) :
    BroadTube q (!i) (V/2 + -p - p) Z := by
  rcases c with ⟨rfl, rfl⟩ | h
  · exact b.mono (by rarith [hp])
  exact .of_price ((a.mono (by rarith [le])).across b h)

lemma tube_vol' {f : Zond → KC} {r t d : ℝ} (hf : SoftZ f) (pf : Price d f)
    (width : ∀ Z W, f Z ≠ 0 → f W ≠ 0 →
      BroadTube q i r (Z - W) ∧ BroadTube q (!i) t (Z - W)) :
    Price (d + 8*((r+t)/2)) (∫ᶻ Z, f Z) := by
  cases i
  · exact tube_vol hf pf width
  · rw [add_comm r]
    exact tube_vol hf pf (fun Z W hz hw => (width Z W hz hw).symm)

lemma cross_kick (hp : 0 < p) (c : Crossed p q q' i j) (le : V ≤ U)
    (ha : Page q p U i a) (hb : Page q' p V j b) (D : Zond) :
    Price (U+V-12*p) (kwin b a D) := by
  let h := weylShift D b
  have hh : SoftZ h := hb.soft.weylShift D
  have n : Price (-3*p) (knorm2 h) := by
    rw [hb.soft.knorm2_weylShift]; exact hb.norm
  let f Z := conj (kwig h h Z) * kwig a a Z
  have supp {Z} (e : f Z ≠ 0) :
      BroadTube q i (U/2 + -p) Z ∧ BroadTube q' j (V/2 + -p) (Z - D) := by
    refine ⟨ha.tube (right_ne_zero_of_mul e), hb.tube (fun hz => left_ne_zero_of_mul e ?_)⟩
    rw [hb.soft.kwig_weylShift hb.soft, hz, map_zero]
  have g : Price (2*(U+V-12*p)) (kip2 (kwig h h) (kwig a a)) := by
    simp only [kip2, kip_kc]
    refine (tube_vol' (f := f) (i := i) (q := q) (r := U/2 + -p) (t := V/2 + -p - p)
      ((hh.kwig hh).conj.mul (ha.soft.kwig ha.soft)) (fun Z =>
        (hh.price_kwig hh n n Z).conj.mul (ha.soft.price_kwig ha.soft ha.norm ha.norm Z)) ?_).mono
        (by rarith)
    intro Z W z w
    have x := (supp z).1.sub (supp w).1
    exact ⟨x, c.opposite hp x
      (sub_sub_sub_cancel_right Z W D ▸ (supp z).2.sub (supp w).2) le⟩
  rw [hh.kip2_kwig hh ha.soft ha.soft, ← kip2_conj_symm a h] at g
  change Price _ (kip2 h a)
  by_cases z : kip2 h a = 0
  · rw [z]; exact .zero
  obtain ⟨m, e⟩ := exists_exact z
  have l := g.le (((ExactPrice.fourierScale Sp).pow 2).smul (e.mul e.conj)).low
  exact e.price.mono (by rarith [l])

lemma cross_screen (hp : 0 < p) (hu : Narrow 0 U u) (c : Crossed p q q' i j) (le : V ≤ U)
    (ha : Page q p U i a) (hb : Page q' p V j b) :
    Screen p U (U+V-12*p) u a b := by
  have l : V/2+p ≤ U/2+p := by rarith [le]
  exact ⟨hp, hu, ha.band, hb.band.mono l l, fun _ => cross_kick hp c le ha hb _⟩

lemma Screen.add_left {a' : WallOsc}
    (h : Screen p U d u a b) (h' : Screen p U d u a' b) :
    Screen p U d u (a + a') b :=
  ⟨h.pos, h.narrow, h.a_band.add h'.a_band, h.b_band, fun W => by
    rw [kite, kwin_add_right]; exact (h.cost W).add (h'.cost W)⟩

lemma Screen.add_right {b' : WallOsc}
    (h : Screen p U d u a b) (h' : Screen p U d u a b') :
    Screen p U d u a (b + b') :=
  ⟨h.pos, h.narrow, h.a_band, h.b_band.add h'.b_band, fun W => by
    rw [kite, kwin_add_left]; exact (h.cost W).add (h'.cost W)⟩

lemma across_screen (hp : 0 < p) (hu : Narrow (10^17*p) U u)
    (hv : Narrow (10^17*p) V v) (hx : RadSmall p x) (hy : RadSmall p y)
    (c : Across p q q') (le : V ≤ U) :
    Screen p U (U+V-12*p) u (inst q u x) (inst q' v y) := by
  have e : 0 ≤ 10^17*p := by rarith [hp]
  have lx i := ((budget hx).page hp (hu.mono e) q i).toPage
  have ly i := ((budget hy).page hp (hv.mono e) q' i).toPage
  have both {a i} (ha : Page q p U i a) : Screen p U (U+V-12*p) u a (inst q' v y) :=
    (cross_screen hp (hu.mono e) (.inr c) le ha (ly 0)).add_right
      (cross_screen hp (hu.mono e) (.inr c) le ha (ly 1).flip)
  exact (both (lx 0)).add_left (both (lx 1).flip)

lemma price_optic_cross {p U V : ℝ} {x y : Rad} {u v q q' : K} (hp : 0 < p)
    (hu : Narrow (10^17*p) U u) (hv : Narrow (10^17*p) V v)
    (hx : RadSmall p x) (hy : RadSmall p y)
    (hq : Across p q q') (hm : V ≤ U)
    {Z : Zond} (pZ : Price (-p) Z) :
    Price (U + V - 10^7*p) (u • optic (inst q u x) (inst q' v y) Z) :=
  ((across_screen hp hu hv hx hy hq hm).price pZ).mono (by rarith [hp])

lemma lip_optic_cross {p U V : ℝ} {x y : Rad} {u v q q' : K} (hp : 0 < p)
    (hu : Narrow (10^17*p) U u) (hv : Narrow (10^17*p) V v)
    (hx : RadSmall p x) (hy : RadSmall p y)
    (hq : Across p q q') (hm : V ≤ U)
    {Z Z' : Zond} (pZ : Price (-p) Z) (pZ' : Price (-p) Z')
    {d : ℝ} (h : Price d (Z - Z')) :
    Price (d + V - 10^7*p)
      (u • (optic (inst q u x) (inst q' v y) Z - optic (inst q u x) (inst q' v y) Z')) := by
  rw [smul_sub]
  exact ((across_screen hp hu hv hx hy hq hm).lip pZ pZ' h).mono (by rarith [hp])

/-! ## Self terms and reflected remainder -/

def direct (q u : K) (x y : Rad) (Z : Zond) : KC :=
  u • optic (leaf q u x 0) (leaf q u y 0) Z +
  u • optic (leaf q u x 1) (leaf q u y 1) Z

def echo (q u : K) (x y : Rad) (Z : Zond) : KC :=
  u • optic (leaf q u x 0) (wflip (leaf q u y 1)) Z +
  u • optic (wflip (leaf q u x 1)) (leaf q u y 0) Z

/-- Self pair. -/
structure Book (p U : ℝ) (q u : K) (x y : Rad) : Prop where
  hp : 0 < p
  hu : Narrow 0 U u
  hx : Budget p x
  hy : Budget p y

lemma book (hp : 0 < p) (hu : Narrow (10^17*p) U u)
    (hx : RadSmall p x) (hy : RadSmall p y) (q : K) :
    Book p U q u x y :=
  ⟨hp, hu.mono (by rarith [hp]), budget hx, budget hy⟩

namespace Book

variable (h : Book p U q u x y)

include h

lemma left (i : Fin 2) : OpenPage q u p U (leaf q u x i) := h.hx.page h.hp h.hu q i
lemma right (i : Fin 2) : OpenPage q u p U (leaf q u y i) := h.hy.page h.hp h.hu q i

lemma split (Z : Zond) :
    u • optic (inst q u x) (inst q u y) Z =
      direct q u x y Z + echo q u x y Z := by
  have a := (h.left 0).soft
  have b := (h.left 1).flip.soft
  have c := (h.right 0).soft
  have d := (h.right 1).flip.soft
  have cd : SoftZ (leaf q u y 0 + wflip (leaf q u y 1)) := c.add d
  rw [unfold_inst, unfold_inst, (optic_lin cd Z).add a b, (optic_anti a Z).add c d,
    (optic_anti b Z).add c d, optic_wflip (h.left 1).soft (h.right 1).soft]
  simp only [smul_add, direct, echo]
  abel

lemma first : Screen p U (U+U-12*p) u (leaf q u x 0) (wflip (leaf q u y 1)) :=
  cross_screen h.hp h.hu (.inl ⟨rfl, rfl⟩) le_rfl (h.left 0).toPage (h.right 1).flip

lemma second : Screen p U (U+U-12*p) u (wflip (leaf q u x 1)) (leaf q u y 0) :=
  cross_screen h.hp h.hu (.inl ⟨rfl, rfl⟩) le_rfl (h.left 1).flip (h.right 0).toPage

lemma price_echo (z : Price (-p) Z) : Price (2*U-18*p) (echo q u x y Z) :=
  ((h.first.price z).add (h.second.price z)).mono (by rarith)

lemma lip_echo (z : Price (-p) Z) (z' : Price (-p) Z') (e : Price d (Z - Z')) :
    Price (d+U-20*p) (echo q u x y Z - echo q u x y Z') := by
  rw [echo, echo, add_sub_add_comm]
  exact ((h.first.lip z z' e).add (h.second.lip z z' e)).mono (by rarith)

lemma pu : Price 0 u := h.hu.exactPrice.price.mono h.hu.width

lemma lip_direct (hr : 0 ≤ r) (z : Price (-p) Z) (z' : Price (-p) Z')
    (hz : Axes (twLoc q u) r Z) (hz' : Axes (twLoc q u) r Z') (e : Price d (Z - Z')) :
    Price (d-r-14*p) (direct q u x y Z - direct q u x y Z') := by
  have g i := (diag h.hp h.hu (h.left i) (h.right i)).lip_window
    (diag_window h.hu (h.left i) (h.right i)) h.hp.le hr z z' hz hz' e
  rw [direct, direct, add_sub_add_comm]
  exact ((g 0).add (g 1)).mono (by rarith)

end Book

lemma lip_optic_self_far {p U : ℝ} {x y : Rad} {u : K} (hp : 0 < p)
    (hu : Narrow (10^17*p) U u) (hx : RadSmall p x) (hy : RadSmall p y)
    {Z Z' : Zond} (pZ : Price (-p) Z) (pZ' : Price (-p) Z')
    {d : ℝ} (h : Price d (Z - Z'))
    {r : ℝ} (hr : 0 ≤ r) {q : K}
    (hz : Low r (twUnmove q Z).1) (hζ : Low r (twUnmove q Z).2) :
    Price (d - r - 10^7*p)
      (u • (optic (inst q u x) (inst q u y) Z - optic (inst q u x) (inst q u y) Z')) := by
  have g := book hp hu hx hy q
  rw [smul_sub]
  rcases le_or_gt d r with l|l
  · have f := placed_screen hp g.hu g.hx g.hy q
    exact ((f.price pZ).sub (f.price pZ')).mono (by rarith [hp, l])
  have m := kOrth_twUnmove q
  have j : High r (twUnmove q Z - twUnmove q Z') := by
    rw [← m.linear.map_sub]
    exact (m.price_iff.mpr h).high l
  have hz' : Axes (twLoc q u) r Z' := by
    apply axes_loc g.pu
    · simpa only [Prod.fst_sub, sub_sub_cancel] using hz.sub j.fst
    · simpa only [Prod.snd_sub, sub_sub_cancel] using hζ.sub j.snd
  rw [g.split, g.split, add_sub_add_comm]
  exact ((g.lip_direct hr pZ pZ' (axes_loc g.pu hz hζ) hz' h).mono (by rarith [hp])).add
    ((g.lip_echo pZ pZ' h).mono (by rarith [hp, hr, g.hu.width]))

/-! ## Wing decay -/

lemma Book.fades (h : Book p U q u x y) (all : Fills (2*p) (channels Z ∘ id))
    (localRank : Fills (2*p) (channels Z ∘ twLoc q u)) :
    Fades (10^4*p) u Z (inst q u x) (inst q u y) := by
  have g i : Fades (10^4*p) u Z (leaf q u x i) (leaf q u y i) :=
    (diag h.hp h.hu (h.left i) (h.right i)).fades
      (diag_window h.hu (h.left i) (h.right i)) localRank (by rarith [h.hp])
  have e : 2*(U+p + 2*p) - 10^4*p ≤ U+U-12*p := by rarith [h.hp]
  exact ((g 0).add_right (h.first.fades h.first.window all e)).add_left
    ((h.second.fades h.second.window all e).add_right
      ((g 1).flip_both (h.left 1).soft (h.right 1).soft))

lemma wingDecay {p V : ℝ} (hp : 0 < p)
    {q q' v : K} (hv : Narrow (10^17*p) V v) (hq : Across p q q')
    {y y' : Rad} (hy : Band p y) (hy' : Band p y')
    (py : Price (-p) y) (py' : Price (-p) y')
    {u : K} (pu : Price (10^7*p) u)
    {Z : Zond} (pZ : Price (-p) Z) (hz : Low p Z.1)
    {Y : Zond} (hY : Y = twLoc q u Z ∨ Y = twFlip (twLoc q u Z)) :
    WingDecay p v (inst q' v y) (inst q' v y') Y := by
  have h : Book p V q' v y y' := ⟨hp, hv.mono (by rarith [hp]), ⟨hy, py⟩, hy', py'⟩
  have g : High (2*p) (twLoc q u Z - twBroad q Z.1) :=
    (loc_near q pu pZ).high (by rarith [hp])
  have f := h.fades (joint hp.le hz g) (joint_loc hq hz g h.pu)
  have z := (loc_free q (pu.mono (by rarith [hp]))).price pZ
  have e := placed_screen hp h.hu h.hx h.hy q'
  rcases hY with rfl|rfl
  · exact e.decay z f
  · exact e.decay (free_twFlip.price z) f.flip_probe

/-! ## Direct optics is one phase-space test -/

lemma leaf_limit (hu : 0 < u) (ha : SoftZ a) (hb : SoftZ b) (q : K) (Z : Zond) :
    LimZ atTop (fun T => test (symbolCut T Z ∘ twLoc q u) a b)
      (u • optic (winst q u a) (winst q u b) Z) := by
  have i := (install q hu).pre
  have p := K.sqrt_pos.mpr hu
  refine (((optic_lim (i.soft ha) (i.soft hb) Z).comp
    (tendsto_id.atTop_mul_const p)).const_smul u).congr (.of_forall fun T => ?_)
  change u • test (symbolCut (T * K.sqrt u) Z) _ _ = _
  rw [← test_smul]
  refine test_cov (kSympl_twChart hu q)
    ((LiftsOn.const u).smul (lifts_symbol_right _ Z))
    (i.soft ha) (i.soft hb) a b ?_ (kwig_winst ha hb q hu)
  intro W
  simpa only [twChart, smul_inv_smul₀ p.ne', abs_of_pos p, K.sq_sqrt hu.le,
    Pi.smul_apply, Function.comp_apply, smul_eq_mul] using
    (symbol_scale_right T (K.sqrt u) Z (twChart q u W)).symm

lemma Book.direct_lim (h : Book p U q u x y) (Z : Zond) :
    LimZ atTop (plate q u x y Z) (direct q u x y Z) := by
  have g i := leaf_limit h.hu.pos
    (h.hx.band.apply i).softZ (h.hy.band.apply i).softZ q Z
  refine ((g 0).add (g 1)).congr (.of_forall fun T => ?_)
  simp only [plate, test, kwig_pi x y, Fin.sum_univ_two, Pi.add_apply, smul_add, integralZ_add]

lemma optic_self_af {p U : ℝ} {x y : Rad} {u : K} (hp : 0 < p)
    (hu : Narrow (10^17*p) U u) (hx : RadSmall p x) (hy : RadSmall p y)
    {Z : Zond} (pZ : Price (-p) Z) (hz : Low p Z.1) (q : K) :
    Price (2*U - 10^7*p)
      (u • optic (inst q u x) (inst q u y) (twLoc q u Z) - afOpt (-K.log u) x y Z) := by
  have h := book hp hu hx hy q
  have g := (h.direct_lim (twLoc q u Z)).sub_price
    ((ev_big (-5*U)).mono fun _ e =>
      plate_af hp (hu.mono (by rarith [hp])) e.1 e.2 hx hy q pZ hz)
  rw [h.split, add_sub_right_comm]
  exact (g.add (h.price_echo ((loc_free q h.pu).price pZ))).mono (by rarith [hp])

/-! ## Through expansion

Here we compare at one fixed broad cutoff, large compared to
profile bandwidth but small compared to inverse width. Thanks
to Fourier support the direct term has no cutoff error.
Taylor estimates handle both terms given by first partials at
widths zero; we use a mixed estimate since there is no comparison
between widths. For the echo we use the gain in the Lipschitz
estimate in addition to its second-order smallness.
-/

structure Passage (p V : ℝ) (q q' v : K) (y y' : Rad) : Prop where
  pos : 0 < p
  narrow : Narrow (10^17*p) V v
  across : Across p q q'
  left : RadSmall p y
  right : RadSmall p y'
  even : Function.Even (mρ y y')

namespace Passage

local notation "T" => mon (-100*p)
local notation "D" => broadCut T q q' y y'
local notation "S" => disc (200*p) (0 : K)
local notation "O" => optic (inst q' v y) (inst q' v y')
local notation "E" => echo q' v y y'
local notation "F" => crossOpt q q' v y y'

variable (h : Passage p V q q' v y y')
include h

lemma pages : Book p V q' v y y' :=
  book h.pos h.narrow h.left h.right q'

lemma station (pu : Price (200*p) u) (z : Price (-p) Z) (hz : Low p Z.1) :
    direct q' v y y' (twLoc q u Z) = D Z u v := by
  have f := joint_loc h.across hz
    ((loc_near q pu z).high (by rarith [h.pos])) h.pages.pu
  refine (h.pages.direct_lim _).uniq ((LimZ.const _).congr ?_)
  filter_upwards [ev_big (-100*p)] with t ht
  have g {s : K} (ls : Low (-100*p) s) : ¬ Price (-p-2*p) s :=
    fun a => not_le.mpr (by rarith [h.pos]) (a.le ls)
  exact stable (h.left.band.kwig h.right.band) f (mon_pos _) ht.1
    (g (ExactPrice.mon _).low) (g ht.2)

lemma at_loc (pu : Price (200*p) u) (z : Price (-p) Z) (hz : Low p Z.1) :
    v • O (twLoc q u Z) = D Z u v + E (twLoc q u Z) := by
  rw [h.pages.split, h.station pu z hz]

omit h in
lemma flat (q : K) (Z : Zond) : twLoc q 0 Z = twBroad q Z.1 := by
  rw [twLoc, zero_smul, twBroad]

lemma at_zero (z : Price (-p) Z) (hz : Low p Z.1) :
    erg Z.1 • F (dir Z.1) = D Z 0 v + E (twBroad q Z.1) := by
  rw [← optic_broad h.left.band.softZ h.right.band.softZ h.narrow.pos]
  simpa only [flat] using h.at_loc .zero z hz

lemma lifts_D (s t : K) (ps : Price 0 s) (pt : Price 0 t) :
    Lifts (fun Z => D Z s t) :=
  lifts_test
    (((LiftsOn.const T).pair (((loc_free q ps).lifts LiftsOn.id.fst).pair
      ((loc_free q' pt).lifts LiftsOn.id.snd))).post lifts_symbol)
    (fun _ _ => h.left.band) (fun _ _ => h.right.band)
    (LiftsOn.id.snd.post h.left.band.lifts) (LiftsOn.id.snd.post h.right.band.lifts)

lemma tiny {s} (hs : s ∈ S) : Price (200*p) s := by
  rw [mem_disc, sub_zero] at hs
  exact hs.price

lemma small {s} (hs : s ∈ S) : Price 0 s :=
  (h.tiny hs).mono (by rarith [h.pos])

lemma price_D (z : Price (-p) Z) {s t} (hs : s ∈ S) (ht : t ∈ S) :
    Price (-18*p) (D Z s t) := by
  have ps := h.small hs
  have f := loc_free q' (h.small ht)
  exact (price_test ((f.lifts LiftsOn.id).post (lifts_symbol_right T (twLoc q s Z)))
    h.left.band h.right.band h.pages.hx.norm h.pages.hy.norm (fun W w =>
      price_symbol ((loc_free q ps).price z) (f.price w) (mon_pos _))).mono (by rarith)

lemma channel_near (z : Price (-p) Z) (w : Price (-p) W) {s t}
    (hs : s ∈ S) (ht : t ∈ S) :
    Price (100*p) (channels (twLoc q s Z) (twLoc q' t W) -
      channels (twBroad q Z.1) (twBroad q' W.1)) := by
  apply Price.sub_trans (b := channels (twBroad q Z.1) (twLoc q' t W))
  · rw [← channels_free.sub_left]
    exact (channels_free.price (loc_near q (h.tiny hs) z)
      ((loc_free q' (h.small ht)).price w)).mono (by rarith [h.pos])
  · rw [← channels_free.sub_right]
    exact (channels_free.price ((broad_free q).price z.fst)
      (loc_near q' (h.tiny ht) w)).mono (by rarith [h.pos])

lemma arc_D (z : Price (-p) Z) {s t : K → K} (hs : Arc s) (ht : Arc t)
    (ms : Set.MapsTo s delta S) (mt : Set.MapsTo t delta S) :
    Arc (fun r => D Z (s r) (t r)) := by
  refine arc_test (fun r hr =>
      (((loc_free q' (h.small (mt hr))).lifts LiftsOn.id).post
        (lifts_symbol_right T (twLoc q (s r) Z))))
    (fun W w => ?_) (fun _ _ => h.left.band) (fun _ _ => h.right.band)
    (.const _) (.const _)
  let g r := channels (twLoc q (s r) Z) (twLoc q' (t r) W)
  have ag : Arc g := channels_free.arc
    ((kOrth_twMove q).free.arc (.pair (.const _) (hs.smul (.const _))))
    ((kOrth_twMove q').free.arc (.pair (.const _) (ht.smul (.const _))))
  have i r (hr : r ∈ delta) : Price (100*p) (g r - g 0) :=
    Price.sub_trans (h.channel_near z w (ms hr) (mt hr))
      (h.channel_near z w (ms zero_mem_delta) (mt zero_mem_delta)).sub_symm
  simp only [symbolCut, div_eq_mul_inv]
  refine (arc_fCut ag.fst ag.snd (fun r hr => (i r hr).fst) (fun r hr => (i r hr).snd)
    ((ExactPrice.mon _).price.mono (by rarith))).mul (.const _)

lemma rows (z : Price (-p) Z) {s} (hs : s ∈ S) : Hol (D Z s) S :=
  fun _ a m => h.arc_D z (.const _) a (fun _ _ => hs) m

lemma cols (z : Price (-p) Z) {t} (ht : t ∈ S) :
    Hol (fun s => D Z s t) S :=
  fun _ a m => h.arc_D z a (.const _) m (fun _ _ => ht)

lemma small_narrow {t : K} (ht : Narrow (10^17*p) d t) : t ∈ S := by
  rw [mem_disc, sub_zero]
  exact ht.exactPrice.price.high (by rarith [ht.width, h.pos])

lemma taylor {t : K} (ht : Narrow (10^17*p) d t) {f : K → KC}
    (hf : Hol f S) (pf : ∀ s ∈ S, Price (-18*p) (f s)) :
    Price (2*d - 418*p) (f t - f 0 - t • difZ f 0 1) := by
  have g := hf.price_sub_difZ_disc pf (h.small_narrow ht)
    (by rw [sub_zero]; exact ht.exactPrice.price)
  rw [sub_zero, (hf.at_disc mem_disc_self).difZ_eq_smul] at g
  exact g.mono (by rarith)

lemma lip_row (z : Price (-p) Z) (s) (hs : s ∈ S) :
    Price (V - 218*p) (D Z s v - D Z s 0) :=
  ((h.rows z hs).price_sub_disc (fun _ => h.price_D z hs)
    (h.small_narrow h.narrow) mem_disc_self
    (by rw [sub_zero]; exact h.narrow.exactPrice.price)).mono (by rarith)

lemma mixed (z : Price (-p) Z) (hu : Narrow (10^17*p) U u) :
    Price (U + V - 418*p) ((D Z u v - D Z 0 v) - (D Z u 0 - D Z 0 0)) := by
  rw [sub_sub_sub_comm]
  exact (((h.cols z (h.small_narrow h.narrow)).sub (h.cols z mem_disc_self)).price_sub_disc
    (h.lip_row z) (h.small_narrow hu) mem_disc_self
    (by rw [sub_zero]; exact hu.exactPrice.price)).mono (by rarith)

/-- Expand around retained optics. -/
lemma retained (z : Price (-p) Z) (hz : Low p Z.1) (hu : Narrow (10^17*p) U u) :
    Price (U + min U V - 10^7*p)
      (v • O (twLoc q u Z) - erg Z.1 • F (dir Z.1) -
        u • difZ (fun s => D Z s 0) 0 1) := by
  have su := h.small_narrow hu
  rw [h.at_zero z hz, h.at_loc (h.tiny su) z hz, add_sub_add_comm,
    add_sub_right_comm (D Z u v - D Z 0 v)]
  have l : min U V ≤ U := min_le_left ..
  have r : min U V ≤ V := min_le_right ..
  apply Price.add
  · refine (Price.sub_trans ((h.mixed z hu).mono (by rarith [r, h.pos])) ?_)
    exact (h.taylor hu (h.cols z mem_disc_self)
      (fun _ hs => h.price_D z hs mem_disc_self)).mono (by rarith [l, h.pos])
  · exact (h.pages.lip_echo ((loc_free q (h.small su)).price z)
      ((broad_free q).price z.fst)
      (loc_near q hu.exactPrice.price z)).mono (by rarith [r, h.pos])

lemma leading (z : Price (-p) Z) (hz : Low p Z.1) :
    Price (V - 10^7*p) (erg Z.1 • F (dir Z.1) - D Z 0 0) := by
  rw [h.at_zero z hz, add_sub_right_comm]
  exact ((h.lip_row z _ mem_disc_self).mono (by rarith [h.pos])).add
    ((h.pages.price_echo ((broad_free q).price z.fst)).mono (by rarith [h.pos, h.narrow.width]))

lemma lifts_actual :
    Lifts (fun z => erg z • F (dir z)) := by
  simp only [← optic_broad h.left.band.softZ h.right.band.softZ h.narrow.pos]
  exact (LiftsOn.const _).smul (lifts_inst_optic
    (fun _ _ => h.narrow.pos) (.const _) (.const _)
    (fun _ _ => h.left.band) (fun _ _ => h.right.band)
    (LiftsOn.id.snd.post h.left.band.lifts) (LiftsOn.id.snd.post h.right.band.lifts)
    ((broad_free q).lifts LiftsOn.id))

lemma point (z : Price (-p) Z) (hz : Low p Z.1) :
    Price (2*V - 418*p)
      (erg Z.1 • F (dir Z.1) - D Z 0 0 - v • difZ (D Z 0) 0 1) := by
  rw [h.at_zero z hz, add_sub_right_comm, add_sub_right_comm]
  exact (h.taylor h.narrow (h.rows z mem_disc_self)
    (fun _ => h.price_D z mem_disc_self)).add
      ((h.pages.price_echo ((broad_free q).price z.fst)).mono (by rarith [h.pos]))

local notation "k" => fun z => kip (x' z) (x z)

omit h in
lemma density (hx : RadSmall p x) {z : Sp} (e : k z ≠ 0) :
    Price (-p) z ∧ Low p z := by
  have g : x z ≠ 0 := by
    intro l; apply e; simp only [l, kip_zero_right]
  exact ⟨hx.band.support z g, hx.annular z g⟩

lemma lifts_density_dif (hx : RadSmall p x) (hx' : RadSmall p x') :
    Lifts (fun z => k z * difZ (D (z,0) 0) 0 1) := by
  let G t z := k z * D (z,0) 0 t
  have r z (e : k z ≠ 0) := h.rows
    (Z := (z,0)) ((density hx e).1.pair .zero) mem_disc_self
  have g z : Hol (fun t => G t z) S := by
    by_cases e : k z = 0
    · simp only [G, e, zero_mul]
      exact .const _
    · exact (Hol.const _).mul (r z e)
  have i t (ht : t ∈ S) : IntegrableZ (G t) volumeZ :=
    integrableZ_volumeZ.mpr
      ⟨(hx'.band.lifts.kip hx.band.lifts).mul ((LiftsOn.id.pair (.const _)).post
        (h.lifts_D _ t .zero (h.small ht))),
        -p, fun z e => (density hx (left_ne_zero_of_mul e)).1⟩
  have j := integrableZ_difZ_hol (fun z _ => g z) i (NearZ.disc ..) 1
  refine (integrableZ_volumeZ.mp j).1.congr ?_
  intro z _
  by_cases e : k z = 0
  · simp [G, e]
  · exact ((r z e).at_disc mem_disc_self).difZ_linear (LinearMap.mulLeft K _) _

lemma tested (hx : RadSmall p x) (hx' : RadSmall p x') :
    Price (2*V - 10^7*p)
      (∫ᶻ z, k z * (erg z • F (dir z) - D (z,0) 0 0 - v • difZ (D (z,0) 0) 0 1)) := by
  refine (price_volumeZ ?_ ?_ (fun _ e => (density hx (left_ne_zero_of_mul e)).1)).mono
    (show 2*V-10^7*p ≤ (-p + -p + (2*V - 418*p)) + (Nat.card (Cart.Index Sp) : ℝ) * -p by
      rw [dim_sp, Nat.cast_ofNat]; rarith [h.pos])
  · simp only [mul_sub, mul_smul_comm _ _ (difZ ..)]
    have l := hx'.band.lifts.kip hx.band.lifts
    exact ((l.mul h.lifts_actual).sub (l.mul ((LiftsOn.id.pair (.const _)).post
      (h.lifts_D _ _ .zero .zero)))).sub ((LiftsOn.const _).smul (h.lifts_density_dif hx hx'))
  · intro z
    by_cases e : k z = 0
    · rw [e, zero_mul]; exact .zero
    obtain ⟨g, l⟩ := density hx e
    exact ((hx'.price z).kip (hx.price z)).mul (h.point (Z := (z,0)) ⟨g, .zero⟩ l)

open Wave

variable [Through] [ThroughBridgeTheory]

local notation "G" => crossVal (q-q') y y'

lemma value (hz : Low p Z.1) :
    D Z 0 0 = erg Z.1 • G (dir Z.1) :=
  broadCut_zero h.pos h.across h.left.toRadBand h.right.toRadBand h.even
    (mon_pos _) (ExactPrice.mon _).low hz

lemma control (n : KS2) : Price (V - 10^7*p) (F n - G n) := by
  let Z : Zond := ((2 : K) • momUnit n, 0)
  have e : erg Z.1 = 1 := orb (momUnit_spec n).2
  have d : dir Z.1 = n := (dir_smul two_ne_zero _).trans (momUnit_spec n).1
  have z : Price (-p) Z.1 :=
    price_erg.mp (by rw [e]; exact Price.one.mono (by rarith [h.pos]))
  have l : Low p Z.1 :=
    low_erg.mp (by rw [e]; exact ExactPrice.one.low.mono (by rarith [h.pos]))
  have g := h.leading (Z := Z) ⟨z, .zero⟩ l
  rwa [h.value l, e, one_smul, one_smul, d] at g

lemma lifts_gap : Lifts (fun n => F n - G n) := by
  refine liftsOn_descend_dir LiftsOn.id ?_
  let R (x : KS2 × KS3) := (2 : K) • x.2.1
  have l : Lifts R := (LiftsOn.const _).smul LiftsOn.id.snd.ksph_val
  refine (((l.post h.lifts_actual).sub
    ((l.pair (.const 0)).post (h.lifts_D _ _ .zero .zero))).restrict _).congr ?_
  rintro x ⟨_, d⟩
  have e : erg (R x) = 1 := orb x.2.2
  have g : Low p (R x) :=
    low_erg.mp (by rw [e]; exact ExactPrice.one.low.mono (by rarith [h.pos]))
  change erg (R x) • F (dir (R x)) - D (R x,0) 0 0 = _
  have d' : dir (R x) = x.1 := (dir_smul two_ne_zero _).trans d
  simp only [h.value (Z := (R x,0)) g, e, d', one_smul]

lemma exchange [MomentTheory] (hx : RadSmall p x) (hx' : RadSmall p x') :
    (∫ᶻ n, mρ x x' n * (F n - G n) ∂kProb2) =
      ∫ᶻ z, k z * (erg z • F (dir z) - D (z,0) 0 0) := by
  let f := energyWt k
  have g : AngBand p f :=
    energyWt_angBand (kip_angBand hx.toRadBand hx'.toRadBand)
  simp only [mul_comm (mρ ..)]
  change (∫ᶻ n, (F n - G n) * angVal f n ∂kProb2) = _
  rw [← angVal_int g h.lifts_gap]
  refine integralZ_congr' (fun z _ => ?_)
  change _ * (erg z • k z) = _
  by_cases e : k z = 0
  · beta_reduce at e ⊢
    rw [e, smul_zero, mul_zero, zero_mul]
  rw [h.value (Z := (z,0)) (density hx e).2]
  simp only [← smul_sub, mul_smul_comm]
  rw [mul_comm]

end Passage

open Wave

variable [Through] [ThroughBridgeTheory]

lemma optic_through {p U V : ℝ} {u v q q' : K} (hp : 0 < p)
    (hu : Narrow (10^17*p) U u) (hv : Narrow (10^17*p) V v) (hq : Across p q q')
    {y y' : Rad} (hy : RadSmall p y) (hy' : RadSmall p y') (ey : ∀ n, mρ y y' (-n) = mρ y y' n)
    {Z : Zond} (pZ : Price (-p) Z) (hz : Low p Z.1) :
    Price (U + min U V - 10^7*p)
      (v • optic (inst q' v y) (inst q' v y') (twLoc q u Z) -
        erg Z.1 • (crossOpt q q' v y y' (dir Z.1) +
          u • (twTime Z • crossTime (q-q') y y' (dir Z.1) +
            ∑ i, twImpact Z i • crossImpact (q-q') y y' (dir Z.1) i))) := by
  have h : Passage p V q q' v y y' := ⟨hp, hv, hq, hy, hy', ey⟩
  have g := h.retained pZ hz hu
  rw [broadCut_fst hp hq hy.toRadBand hy'.toRadBand ey (mon_pos _)
      (ExactPrice.mon _).low hz,
    smul_comm u (erg Z.1), sub_sub, ← smul_add] at g
  exact g

lemma crossOpt_through {p V : ℝ} {v q q' : K} (hp : 0 < p)
    (hv : Narrow (10^17*p) V v) (hq : Across p q q')
    {y y' : Rad} (hy : RadSmall p y) (hy' : RadSmall p y') (ey : ∀ n, mρ y y' (-n) = mρ y y' n)
    (n : KS2) :
    Price (V - 10^7*p) (crossOpt q q' v y y' n - crossVal (q-q') y y' n) :=
  Passage.control ⟨hp, hv, hq, hy, hy', ey⟩ n

variable [MomentTheory]

lemma crossOpt_test {p V : ℝ} {v q q' : K} (hp : 0 < p)
    (hv : Narrow (10^17*p) V v) (hq : Across p q q')
    {x x' : Rad} (hx : RadSmall p x) (hx' : RadSmall p x') (ex : ∀ n, mρ x x' (-n) = mρ x x' n)
    {y y' : Rad} (hy : RadSmall p y) (hy' : RadSmall p y') (ey : ∀ n, mρ y y' (-n) = mρ y y' n) :
    Price (2*V - 10^7*p) (∫ᶻ n, mρ x x' n *
      (crossOpt q q' v y y' n - crossVal (q-q') y y' n - v • crossAdj (q-q') y y' n)
      ∂kProb2) := by
  have h : Passage p V q q' v y y' := ⟨hp, hv, hq, hy, hy', ey⟩
  have e := broadCut_snd hp hq hx.toRadBand hx'.toRadBand ex hy.toRadBand hy'.toRadBand
    (mon_pos (-100*p)) (ExactPrice.mon _).low
  have rep (a b c : KC) : a * (b - v • c) = a*b - v • (a*c) := by
    rw [mul_sub, mul_smul_comm]
  simp only [rep, integralZ_sub, integralZ_smul, h.exchange hx hx', ← e]
  simpa only [rep, integralZ_sub, integralZ_smul] using h.tested hx hx'

end

section
open scoped ZoomCalc.ZMove

open Matrix

variable {m : CMat 2} {v : K} {a : WallOsc} {x y : Rad}

/-! ## Lorentz action on the centered phase space -/

def dual (m : CMat 2) : CMat 2 := (m⁻¹)ᴴ

def lor (m : CMat 2) (Z : Zond) : Zond := (spMat m Z.1, spMat (dual m) Z.2)

def SL (m : CMat 2) : Prop := m.det = 1

namespace SL

variable (h : SL m)
include h

lemma det : m.det = 1 := h
lemma unit : IsUnit m.det := h.det ▸ isUnit_one

lemma dual_det : (dual m).det = 1 := by
  rw [dual, det_conjTranspose, det_nonsing_inv, h.det, Ring.inverse_one, star_one]

lemma anti (z : Sp) : antip (spMat (dual m) z) = spMat m (antip z) := by
  have H : antip (spMat m (antip z)) = spMat (dual m) (antip (antip z)) :=
    antip_spMat h.det _
  simpa [kOrth_antip.linear.map_neg] using congrArg (fun x => -antip x) H.symm

lemma left (z : Sp) : spMat mᴴ (spMat (dual m) z) = z := by
  rw [dual, ← mul_spMat, ← conjTranspose_mul, nonsing_inv_mul _ h.unit, conjTranspose_one,
    one_spMat]

lemma right (z : Sp) : spMat (dual m) (spMat mᴴ z) = z := by
  rw [dual, ← mul_spMat, ← conjTranspose_mul, mul_nonsing_inv _ h.unit, conjTranspose_one,
    one_spMat]

lemma ip (z w : Sp) : spIP (spMat m z) (spMat (dual m) w) = spIP z w := by
  rw [adj_spMat, h.left]

lemma ip' (z w : Sp) : spIP (spMat (dual m) z) (spMat m w) = spIP z w := by
  rw [← conj_spIP, h.ip, conj_spIP]

lemma sympl : KSympl (lor m) := fun Z W => by
  simp only [psPair, lor, pairZ_spIP, h.ip, h.ip']

lemma symbol (T : K) (Z W : Zond) :
    Plane.symbolCut T (twWall (lor m Z)) (twWall (lor m W)) =
      Plane.symbolCut T (twWall Z) (twWall W) := by
  simp only [wall_move, symbol_move, twX_eq, lor, h.ip, h.ip', spdet_spMat, h.det, h.dual_det,
    one_mul]

lemma vol : kAbsDet (spMatEquiv h.unit.ne_zero) = 1 := by
  rw [kAbsDet_end, abs_det_spMatEquiv _ (by rw [h.det, KC.abs_one])]

lemma co (z : Sp) : (kAdj (spMatEquiv h.unit.ne_zero)).symm z = spMat (dual m) z := by
  rw [LinearEquiv.symm_apply_eq, kAdj_spMatEquiv, h.left]

lemma soft {A R : Type} [Zero A] [Arcs A] [Reps A R] {x : Sp → A} (hx : SoftZ x) :
    SoftZ (x ∘ spMat m) :=
  hx.precomp (spMatEquiv h.unit.ne_zero).toLinearMap (spMatEquiv h.unit.ne_zero).injective

end SL

/-! ## Wall reflection in the center -/

def j (z : Sp) : Sp := -spK (KSpin.flip z)

def bounce : Zond → Zond := Prod.map j j ∘ phaseRot (-(K.pi/2))

lemma j_orth : KOrth j := fun z w => by simpa [j] using (kOrth_spK.comp kOrth_flip) z w

lemma bounce_unit : KUnitary bounce := j_orth.kUnitary.comp (kUnitary_phaseRot _)

lemma bounce_wall : twWall ∘ bounce = twFlip ∘ twWall := by
  funext Z
  simp [Function.comp_apply, twFlip_twWall, bounce, phaseRot, j, kOrth_flip.linear.map_neg,
    kOrth_spK.linear.map_neg]

lemma bounce_eq (ha : SoftZ a) (z : Sp) : kRotate bounce a (j z) = fourierZ a z := by
  rw [bounce, ha.kRotate_comp j_orth.kUnitary (kUnitary_phaseRot _),
    (ha.kRotate (kUnitary_phaseRot _)).kRotate_prod_map j_orth, ha.kRotate_eq_fourierZ]

lemma SL.bounces (h : SL m) (ha : SoftZ a) :
    kRotate bounce (a ∘ spMat m) = kRotate bounce a ∘ spMat m := by
  funext z
  obtain ⟨w,rfl⟩ := j_orth.bijective.2 z
  have e : spMat m (j w) = j (spMat (dual m) w) := by
    simp only [j, spMat_neg, spK_flip, phase_eq_spC, spMat_spC, h.anti]
  rw [bounce_eq (h.soft ha), Function.comp_apply, e, bounce_eq ha]
  exact (fourierZ_comp_linearEquiv ha.integrableZ (spMatEquiv h.unit.ne_zero) w).trans
    (by rw [h.vol, inv_one, one_smul, h.co])

def slice (v : K) (x : Rad) (i : Fin 2) : WallOsc :=
  wsqueeze v (fun z => x z i)

/-- Centered installation: the second component is reflected. -/
def center (v : K) (x : Rad) : WallOsc :=
  slice v x 0 + kRotate bounce (slice v x 1)

lemma soft_slice (hv : 0 < v) (hx : SoftZ x) (i : Fin 2) : SoftZ (slice v x i) :=
  soft_wsqueeze (hx.apply i) hv

lemma soft_center (hv : 0 < v) (hx : SoftZ x) : SoftZ (center v x) :=
  (soft_slice hv hx 0).add ((soft_slice hv hx 1).kRotate bounce_unit)

lemma SL.centered (h : SL m) (hv : 0 < v) (hx : SoftZ x) :
    center v (x ∘ spMat m) = center v x ∘ spMat m := by
  have e (i) : slice v (x ∘ spMat m) i = slice v x i ∘ spMat m := by
    funext z; simp only [slice, wsqueeze, Function.comp_apply, spMat_smul]
  rw [center, e, e, h.bounces (soft_slice hv hx _)]
  rfl

lemma flip_rotate (ha : SoftZ a) : kRotate twFlip a = wflip a := by
  funext z
  simpa only [KSpin.flip_flip] using! ha.kRotate_prod_map kOrth_flip (KSpin.flip z)

lemma wall_unit : KUnitary twWall := ⟨kOrth_twWall, kSympl_twWall⟩
lemma flip_unit : KUnitary twFlip := ⟨kOrth_twFlip, kSympl_twFlip⟩

lemma center_inst (hv : 0 < v) (hx : SoftZ x) :
    inst 0 v x = kRotate twWall (center v x) := by
  have step i : winst 0 v (fun z => x z i) = kRotate twWall (slice v x i) := by
    rw [winst, kJump_eq]
    change kRotate _ (wtime 0 (slice v x i)) = _
    rw [(soft_slice hv hx i).wtime_zero]
  have hs := soft_slice hv hx 1
  rw [inst, step, step, center, kRotate_add, ← hs.kRotate_comp wall_unit bounce_unit,
    bounce_wall, hs.kRotate_comp flip_unit wall_unit, flip_rotate (hs.kRotate wall_unit)]

lemma wig (hv : 0 < v) (hx : SoftZ x) (hy : SoftZ y) (Z : Zond) :
    kwig (inst 0 v x) (inst 0 v y) (twWall Z) = kwig (center v x) (center v y) Z := by
  rw [center_inst hv hx, center_inst hv hy]
  exact (soft_center hv hx).kwig_kRotate (soft_center hv hy) wall_unit Z

/-! ## Covariance -/

def here (v : K) (x y : Rad) (Z : Zond) : KC :=
  optic (inst 0 v x) (inst 0 v y) (twWall Z)

lemma SL.bridge (h : SL m) (hv : 0 < v) (hx : SoftZ x) (hy : SoftZ y) (q d : K) (Z : Zond) :
    optic (inst q v x) (inst q v y) (twMove q (d • lor m Z)) =
      d^2 • here v (x ∘ spMat m) (y ∘ spMat m) Z := by
  have w := install 0 hv
  have t := optic_wtime (w.soft hx) (w.soft hy) q (twWall (d • lor m Z))
  rw [w.wtime_inst hx, w.wtime_inst hy, zero_add, ← twMove_eq_twRot,
    kOrth_twWall.linear.map_smul, optic_hom (w.soft hx) (w.soft hy)] at t
  rw [t]
  refine congrArg (_ • ·) (optic_cov (kSympl_twWall.comp (h.sympl.comp kSympl_twCenter))
    (w.soft hx) (w.soft hy) (w.soft (h.soft hx)) (w.soft (h.soft hy)) ?_ ?_)
  · intro T W
    obtain ⟨W,rfl⟩ := kOrth_twWall.bijective.2 W
    rw [Function.comp_apply, Function.comp_apply, twCenter_twWall, h.symbol]
  intro W
  obtain ⟨W,rfl⟩ := kOrth_twWall.bijective.2 W
  rw [Function.comp_apply, Function.comp_apply, twCenter_twWall,
    wig hv hx hy, wig hv (h.soft hx) (h.soft hy), h.centered hv hx, h.centered hv hy]
  symm
  refine ((soft_center hv hx).kwig_comp_linearEquiv (soft_center hv hy)
    (spMatEquiv h.unit.ne_zero) W).trans ?_
  rw [h.vol, inv_one, one_smul, h.co]; rfl

/-! ## Framing horizontal probes -/

def frame (Z : Zond) : CMat 2 :=
  of fun i j => if j = 0 then asSpin Z.1 i else asSpin (antip Z.2) i

lemma frame_free : FreeLin frame where
  add Z W := Matrix.ext fun i j => by
    simp [frame, kOrth_antip.linear.map_add, apply_ite₂ (· + ·)]
  smul d Z := Matrix.ext fun i j => by
    simp [frame, kOrth_antip.linear.map_smul, apply_ite (d • ·)]
  price h := price_matrix_iff.mpr fun i j => by
    rw [frame, of_apply]
    split
    · exact (free_asSpin.price h.fst).apply i
    · exact (free_asSpin.price (kOrth_antip.free.price h.snd)).apply i

lemma frame_injective : Function.Injective frame := by
  intro Z W h
  exact Prod.ext
    (asSpin_injective (funext fun i => congrArg (· i 0) h))
    (kOrth_antip.bijective.1 (asSpin_injective (funext fun i => congrArg (· i 1) h)))

lemma SL.frame_lor (h : SL m) (Z : Zond) : frame (lor m Z) = m * frame Z :=
  Matrix.ext fun i j => by
    rw [mul_apply]
    by_cases e : j = 0 <;>
      simp only [frame, of_apply, ite_eq_left, e, ite_false, lor, h.anti, asSpin_spMat] <;> rfl

variable {p r s : ℝ} {Z W : Zond}

def gauge (Z : Zond) : K := (spIP Z.1 Z.2).re

lemma det_frame (h : twHorizontal Z) : (frame Z).det = -(gauge Z : KC) := by
  have : (frame Z).det = spdet Z.1 (antip Z.2) := by
    rw [det_fin_two, spdet, mul_comm (frame Z 0 1)]; rfl
  rw [this, spdet_eq, spIP_antip, ← conj_spIP]
  change (spIP Z.1 Z.2).im = 0 at h
  congr 1
  ext <;> simp [gauge, h]

lemma next_price {A : Type} [AddCommGroup A] [Prices A] [PriceGroup A] {x y : A}
    (h : Price p x) (g : Price r (y-x)) (e : p ≤ r) : Price p y := by
  simpa using (g.mono e).add h

lemma near_gauge (px : Price p Z) (e : Price r (W-Z)) (h : p ≤ r) :
    Price (p+r) (gauge W - gauge Z) := by
  have py := next_price px e h
  rw [gauge, gauge, ← KC.sub_re]
  exact (free_spIP.price_sub px.fst py.snd e.fst e.snd (add_comm ..).le le_rfl).re

lemma price_minv (h : Price p m) (g : Low s m.det) : Price (-s+p) m⁻¹ := by
  rw [inv_def, Ring.inverse_eq_inv', adjugate_fin_two]
  refine g.inv.smul (price_matrix_iff.mpr fun i j => ?_)
  fin_cases i <;> fin_cases j
  · exact h.entry 1 1
  · exact (h.entry 0 1).neg
  · exact (h.entry 1 0).neg
  · exact h.entry 0 0

lemma exact_unit {a : K} (hp : 0 < p) (h : Price p (a-1)) : 0 < a ∧ ExactPrice 0 a :=
  keep_width zero_lt_one ExactPrice.one (by simpa using h.high hp)

lemma price_root {a : K} (hp : 0 < p) (h : Price p (a-1)) : Price p (a.sqrt - 1) := by
  have l : Low 0 (a.sqrt + 1) :=
    low_larger zero_le_one ExactPrice.one.low (by simpa using K.sqrt_nonneg a)
  have e : (a-1)/(a.sqrt+1) = a.sqrt - 1 := by
    rw [div_eq_iff l.ne_zero, mul_comm, ← sq_sub_sq, K.sq_sqrt (exact_unit hp h).1.le, one_pow]
  rw [← e]
  simpa using h.div l

lemma price_unit_inv {a : K} (hp : 0 < p) (h : Price p (a-1)) : Price p (a⁻¹ - 1) := by
  rw [← one_div, div_sub_one (exact_unit hp h).1.ne']
  simpa using h.neg.div (exact_unit hp h).2.low

/-- A small change of frame on an arc. -/
structure Drift (p : ℝ) (d : K → K) (m : K → CMat 2) : Prop where
  pos : 0 < p
  ad : Arc d
  am : Arc m
  pd : ∀ t ∈ delta, Price p (d t - 1)
  pm : ∀ t ∈ delta, Price p (m t - 1)
  sl : ∀ t ∈ delta, SL (m t)

/-- Use one frozen horizontal probe in moving frames.

We normalize the frames to match determinant, which is real by horizontality. -/
lemma follow {b : ℝ} (hp : 0 < p) {Y : K → Zond}
    (ay : Arc Y) (hor : ∀ t ∈ delta, twHorizontal (Y t))
    (py : Price r (Y 0)) (lo : Low s (gauge (Y 0)))
    (small : ∀ t ∈ delta, Price b (Y t - Y 0))
    (le : r ≤ b) (room : p ≤ b + r - s) :
    ∃ d m, Drift p d m ∧ ∀ t ∈ delta, Y t = d t • lor (m t) (Y 0) := by
  let F t := frame (Y t)
  have g : Low s (F 0).det := by
    rw [det_frame (hor 0 zero_mem_delta)]
    exact lo.ofK.neg
  have u := isUnit_iff_ne_zero.mpr g.ne_zero
  let c t := gauge (Y t) / gauge (Y 0)
  have c₀ : c 0 = 1 := div_self lo.ne_zero
  have pc t (ht : t ∈ delta) : Price p (c t - 1) := by
    rw [div_sub_one lo.ne_zero]
    exact ((near_gauge py (small t ht) le).div lo).mono (by rarith [room])
  let d t := K.sqrt (c t)
  let G t := F t * (F 0)⁻¹
  let m t := (d t)⁻¹ • G t
  have ad : Arc d := by
    have ac : Arc c := by
      simp only [c, div_eq_mul_inv]
      exact (free_spIP.arc ay.fst ay.snd).re.mul (.const _)
    refine ac.sqrt (c₀.symm ▸ ExactPrice.one.low) (fun t ht => ?_)
    rw [c₀]
    exact (pc t ht).mono hp.le
  have pd t ht := price_root hp (pc t ht)
  have ed t ht := (exact_unit hp (pd t ht)).2
  have sl t (ht : t ∈ delta) : SL (m t) := by
    have e : (G t).det = ↑(c t) := by
      rw [det_mul, det_nonsing_inv, Ring.inverse_eq_inv', det_frame (hor t ht),
        det_frame (hor 0 zero_mem_delta), inv_neg, neg_mul_neg, ← div_eq_mul_inv, ← KC.ofK_div]
    have cp := (exact_unit hp (pc t ht)).1
    rw [SL, det_smul_of_tower, Fintype.card_fin, e, inv_pow, K.sq_sqrt cp.le,
      KC.smul_def, ← KC.ofK_mul, inv_mul_cancel₀ cp.ne', KC.ofK_one]
  refine ⟨d,m,⟨hp, ad, ?_, pd, ?_, sl⟩, ?_⟩
  · exact (ad.inv (fun t ht => (ed t ht).price) (ed 0 zero_mem_delta).low).smul
      ((frame_free.arc ay).mul (.const _))
  · intro t ht
    have pg : Price p (G t - 1) := by
      rw [← mul_nonsing_inv _ u, ← sub_mul, ← frame_free.sub]
      exact ((frame_free.price (small t ht)).mul
        (price_minv (frame_free.price py) g)).mono (by rarith [room])
    have pi := price_unit_inv hp (pd t ht)
    have pm : Price p (m t - G t) := by
      simpa [m, sub_smul] using pi.smul (next_price Price.one pg hp.le)
    simpa using pm.add pg
  intro t ht
  apply frame_injective
  rw [frame_free.smul, (sl t ht).frame_lor, smul_mul_assoc,
    smul_inv_smul₀ (ed t ht).low.ne_zero, mul_assoc, nonsing_inv_mul _ u, mul_one]

structure Profile (p : ℝ) (x : K → Rad) : Prop where
  band : ∀ t ∈ delta, Band p (x t)
  arc : Arc x

namespace Drift

variable {d : K → K} {M : K → CMat 2} (h : Drift r d M)
include h

lemma ed (t) (ht : t ∈ delta) : ExactPrice 0 (d t) :=
  (exact_unit h.pos (h.pd t ht)).2

lemma pull {x : K → Rad} (hx : Profile p x) (le : 2*p < r) :
    Profile p (fun t => x t ∘ spMat (M t)) := by
  have b t (ht : t ∈ delta) : Band p (x t ∘ spMat (M t)) := by
    have s := h.sl t ht
    have pm := next_price Price.one (h.pm t ht) h.pos.le
    have pi := price_minv pm (show Low 0 (M t).det by rw [s.det]; exact ExactPrice.one.low)
    refine (hx.band t ht).precomp (spMatEquiv s.unit.ne_zero).toLinearMap
      (fun z (pz : Price _ (spMat _ _)) => ?_) (fun z pz => ?_)
    · simpa [← mul_spMat, nonsing_inv_mul _ s.unit] using free_spMat.price pi pz
    · exact (free_spMat.price pm pz).mono (by simp)
  refine ⟨b, arc_pi_iff.mpr fun z => ?_⟩
  by_cases pz : Price (-p) z
  · refine arc_diag (fun t u => x t (spMat (M u) z)) (fun t ht => ?_) (fun u _ => hx.arc.apply _)
    refine (hx.band t ht).hol z (free_spMat.arc h.am (.const z)) (fun u hu => ?_)
    change High p (spMat (M u) z - z)
    apply Price.high _ (show p < r + -p by rarith [le])
    simpa [free_spMat.sub_left] using free_spMat.price (h.pm u hu) pz
  exact (Arc.const 0).congr fun t ht => (not_ne_iff.mp (mt ((b t ht).support z) pz)).symm

variable {x y : K → Rad} {q v : K → K} {Y : K → Zond}

/-- Carry the arc question back to centered data, with probes in framed coordinates. -/
lemma carry (le : 2*p < r) (hx : Profile p x) (hy : Profile p y)
    (hv : ∀ t ∈ delta, 0 < v t)
    {Z : K → Zond} (e : ∀ t ∈ delta, Y t = twMove (q t) (d t • lor (M t) (Z t)))
    (a : ∀ x y, Profile p x → Profile p y → Arc (fun t => here (v t) (x t) (y t) (Z t))) :
    Arc (fun t => optic (inst (q t) (v t) (x t)) (inst (q t) (v t) (y t)) (Y t)) := by
  refine ((h.ad.pow 2).smul (a _ _ (h.pull hx le) (h.pull hy le))).congr (fun t ht => ?_)
  rw [e t ht, (h.sl t ht).bridge (hv t ht) (hx.band t ht).softZ (hy.band t ht).softZ]

lemma freeze (hp : 0 ≤ p) (le : 2*p < r) (hx : Profile p x) (hy : Profile p y)
    (hv : 0 < v 0) (av : Arc v) (iv : ∀ t ∈ delta, High (2*p) (v t / v 0 - 1))
    (Z : Zond) (e : ∀ t ∈ delta, Y t = twMove (q t) (d t • lor (M t) Z)) :
    Arc (fun t => optic (inst (q t) (v t) (x t)) (inst (q t) (v t) (y t)) (Y t)) := by
  obtain ⟨_,pv⟩ := exists_exact hv.ne'
  refine h.carry le hx hy (fun t ht => ?_) e ?_
  · exact (keep_width hv pv ((iv t ht).mono (by rarith [hp]))).1
  intro x y hx hy
  exact arc_placed hp hv av iv hx.band hy.band hx.arc hy.arc 0 _

end Drift

lemma follow_pos {b : ℝ} (hp : 0 < p) {z : K → Sp} (az : Arc z)
    (pz : Price r (z 0)) (lo : Low s (z 0))
    (small : ∀ t ∈ delta, Price b (z t - z 0)) (le : r ≤ b) (room : p ≤ b + r - (s+s)) :
    ∃ d m, Drift p d m ∧ ∀ t ∈ delta,
      z t = d t • spMat (m t) (z 0) ∧ z t = d t • spMat (dual (m t)) (z 0) := by
  have g : Low (s+s) (gauge (z 0, z 0)) := by
    rw [gauge, ← pairZ_spIP]
    exact low_pairZ_self.mpr lo
  have e t : twHorizontal (z t, z t) := by rw [twHorizontal_iff_twX, twX_eq, sub_self, zero_div]
  obtain ⟨d,m,h,f⟩ := follow hp (az.pair az) (fun t _ => e t)
    ⟨pz,pz⟩ g (fun t ht => ⟨small t ht, small t ht⟩) le room
  exact ⟨d,m,h,fun t ht => Prod.mk.inj (f t ht)⟩

/-! ## Angular regularity -/

lemma broad_rel (q q' : K) (z : Sp) :
    twBroad q ((2:K) • z) =
      twMove q' ((K.cos ((q-q')/2)*2) • z, (K.sin ((q-q')/2)*2) • z) := by
  rw [twBroad, ← twMove_twUnmove q' (twMove _ _), twUnmove_twMove_eq_twRot]
  simp [twRot, mul_smul]

lemma regular_crossOpt [KGeom] {p : ℝ} (hp : 0 < p)
    {y y' : Rad} (hy : Band p y) (hy' : Band p y')
    {v : K} (hv : 0 < v) (q q' : K) :
    RegularZ (10*p) (crossOpt q q' v y y') Set.univ := by
  constructor
  · let s := kThick (10*p) (Set.univ : Set KS2)
    have l {x : Rad} (h : Band p x) : LiftPacket (fun _ => x) s :=
      h.lifts.comp LiftsOn.id.snd (fun _ _ => trivial)
    have L : LiftsOn (fun t : KS2 × KS2 => crossOpt q q' v y y' t.2) (Prod.fst ⁻¹' s) :=
      lifts_crossOpt (y := fun _ : KS2 => y) (y' := fun _ => y') (v := fun _ => v)
        (q := fun _ => q) (q' := fun _ => q') (s := s)
        (fun _ _ => hy) (fun _ _ => hy') (l hy) (l hy') (fun _ _ => hv)
        (.const q) (.const q') (.const v)
    have i : LiftsOn (fun t => (t,t)) s := LiftsOn.id.pair LiftsOn.id
    have H := L.comp i (fun _ h => h)
    exact H
  intro w _ n an hn
  obtain ⟨z,az,dir,lip⟩ := lift_arc_dir an
  let u : K → Sp := fun t => (z t).1
  have sm t (ht : t ∈ delta) : Price (10*p) ((u t) - (u 0)) :=
    (lip _ (by rarith [hp]) t (motion (x := w.1) hn t ht)).price
  have e := exactPrice_ksph_val (z 0)
  obtain ⟨d,m,h,g⟩ := follow_pos (p := 3*p) (by rarith [hp])
    (show Arc u from KSph.arc_iff.mp az) e.price e.low sm (by rarith [hp]) (by rarith [hp])
  let Z := ((K.cos ((q-q')/2)*2) • (u 0), (K.sin ((q-q')/2)*2) • (u 0))
  have a : Arc (fun t => optic (inst q' v y) (inst q' v y') (twBroad q ((2:K) • (u t)))) := by
    refine h.freeze hp.le (by rarith [hp]) ⟨fun _ _ => hy, .const _⟩
      ⟨fun _ _ => hy', .const _⟩ hv (.const _) (fun _ _ => trivial_change hv _) Z (fun t ht => ?_)
    rw [broad_rel q q', lor]
    apply congrArg
    simp only [Z, spMat_smul, Prod.smul_mk]
    rw [smul_comm (d t), smul_comm (d t) (K.sin _ * _), ← (g t ht).1, ← (g t ht).2]
  refine ((Arc.const v).smul a).congr fun t ht => ?_
  rw [← dir t ht]
  exact from_dir hy.softZ hy'.softZ hv (z t)

/-! ## Probe near a transverse broad plane -/

lemma transverse {q q' : K} (hq : Across p q q') {z : Sp} (hz : Low p z) :
    Low (4*p) (gauge (twRot (q-q') (z,0))) := by
  rw [twRot, gauge, ← pairZ_spIP]
  simp only [smul_zero, sub_zero, add_zero]
  rw [pairZ_smul_left, pairZ_smul_right]
  rw [show 4*p = p+(p+(p+p)) by ring]
  exact (hq.low_cos_half.mul (hq.low_sin_half.mul (low_pairZ_self.mpr hz)))

lemma to_base {A : Type} [AddCommGroup A] [Prices A] [PriceGroup A] {x y z : A}
    (hy : Price p (y-x)) (hz : Price p (z-x)) : Price p (y-z) := by
  simpa using hy.sub hz

lemma rotated {q q' : K} (h : Price r (q/2 - q'/2)) {z : Sp} (g : Price p z) :
    Price (r+p) (twRot q (z,0) - twRot q' (z,0)) := by
  simp only [twRot, smul_zero, sub_zero, add_zero, Prod.mk_sub_mk, ← sub_smul]
  exact ⟨h.cos_sub.smul g, h.sin_sub.smul g⟩

lemma rotate_arc {q : K → K} (a : Arc q) {Z : K → Zond} (aZ : Arc Z)
    (h : ∀ t ∈ delta, Price 0 (q t /2 - q 0 /2)) :
    Arc (fun t => twRot (q t) (Z t)) := by
  have b : Arc (fun t => q t /2) := by
    simp only [div_eq_mul_inv]
    exact a.mul (.const _)
  simp only [twRot]
  zmove [aZ, b.cos h, b.sin h]

lemma arc_optic_across {p : ℝ} (hp : 0 < p) {q q' v r : K → K}
    (av : Arc v) (aq : Arc q) (aq' : Arc q') (ar : Arc r)
    (hv : 0 < v 0) (iv : ∀ t ∈ delta, High (10^7*p) (v t / v 0 - 1))
    (hq : Across p (q 0) (q' 0)) (iq : ∀ t ∈ delta, High (10^7*p) (q t - q 0))
    (iq' : ∀ t ∈ delta, High (10^7*p) (q' t - q' 0))
    (pr : ∀ t ∈ delta, Price (10^7*p) (r t))
    {y y' : K → Rad}
    (hy : ∀ t ∈ delta, Band p (y t)) (hy' : ∀ t ∈ delta, Band p (y' t))
    (ay : Arc y) (ay' : Arc y')
    {Z : K → Zond} (aZ : Arc Z) (pZ : Price (-p) (Z 0)) (hz : Low p (Z 0).1)
    (iZ : ∀ t ∈ delta, High (10^7*p) (Z t - Z 0))
    (h : ∀ t ∈ delta, twHorizontal (twLoc (q t) (r t) (Z t))) :
    Arc (fun t => optic (inst (q' t) (v t) (y t)) (inst (q' t) (v t) (y' t))
      (twLoc (q t) (r t) (Z t))) := by
  let k t := q t - q' t
  have i t (ht : t ∈ delta) : Price (10^7*p) (k t /2 - k 0 /2) := by
    rw [← sub_div, show k t - k 0 = q t - q 0 - (q' t - q' 0) by unfold k; ring]
    zprice [iq t ht, iq' t ht]
  let P t := ((Z t).1, r t • (Z t).2)
  let Y t := twRot (k t) (P t)
  have a : Arc Y :=
    rotate_arc (aq.sub aq') (aZ.fst.pair (ar.smul aZ.snd))
      (fun t ht => (i t ht).mono (by rarith [hp]))
  have e t : twLoc (q t) (r t) (Z t) = twMove (q' t) (Y t) := by
    rw [twLoc, ← twMove_twUnmove (q' t) (twMove _ _), twUnmove_twMove_eq_twRot]
  have hor t (ht : t ∈ delta) : twHorizontal (Y t) := by
    rw [twHorizontal_iff_twX, ← twX_twMove (q' t), ← e, ← twHorizontal_iff_twX]
    exact h t ht
  let W := ((Z 0).1, (0:Sp))
  have pw := (kOrth_twRot (k 0)).free.price (show Price (-p) W from ⟨pZ.fst, .zero⟩)
  have near t (ht : t ∈ delta) : Price (10^7*p + -p) (Y t - twRot (k 0) W) := by
    have pt := next_price pZ (iZ t ht).price (by rarith [hp])
    have g : Price (10^7*p + -p) (Y t - twRot (k t) W) := by
      rw [← (kOrth_twRot _).free.sub]
      refine (kOrth_twRot _).free.price ⟨(iZ t ht).price.fst.mono (by rarith [hp]), ?_⟩
      simpa [P,W] using (pr t ht).smul pt.snd
    simpa [W] using g.add (rotated (i t ht) pZ.fst)
  have n := near 0 zero_mem_delta
  have pg := near_gauge pw n (by rarith [hp])
  have low : Low (4*p) (gauge (Y 0)) := by
    have l : Low (4*p) (gauge (twRot (k 0) W)) := transverse hq hz
    simpa using l.add (pg.high (by rarith [hp]))
  obtain ⟨d,m,g,b⟩ := follow (p := 3*p) (by rarith [hp]) a hor
    (next_price pw n (by rarith [hp])) low
    (fun t ht => to_base (near t ht) n) (by rarith [hp]) (by rarith [hp])
  exact g.freeze hp.le (by rarith [hp]) ⟨hy,ay⟩ ⟨hy',ay'⟩ hv av
    (fun t ht => (iv t ht).mono (by rarith [hp])) (Y 0) (fun t ht => by rw [e, b t ht])

/-! ## Probe near own broad plane -/

lemma adj_free : FreeLin (fun m : CMat 2 => mᴴ) where
  add := conjTranspose_add
  smul t m := by rw [conjTranspose_smul, star_trivial]
  price h := price_matrix_iff.mpr fun i j => (h.entry j i).conj

/-- With position frozen, there is enough room for the cutoff argument:
the remaining motion includes the factor u. -/
lemma arc_normal (hp : 0 < p) {U : ℝ} {u : K} (hu : Narrow (10^17*p) U u)
    {x y : K → Rad} (hx : Profile p x) (hy : Profile p y)
    {z : Sp} (hz : Low p z) {η : K → Sp} (a : Arc η) (g : ∀ t ∈ delta, Price (-p) (η t))
    (h : ∀ t ∈ delta, Price (6*p) (η t - η 0)) :
    Arc (fun t => here u (x t) (y t) (z, u • η t)) := by
  have n : Narrow 0 U u := hu.mono (by rarith [hp])
  refine arc_near (q := 0) hp
    (fun t ht => placed_band hp n (hx.band t ht) 0)
    (fun t ht => placed_band hp n (hy.band t ht) 0)
    (arc_place hp.le n.pos (.const u) (fun _ _ => trivial_change n.pos _) hx.band hx.arc 0)
    (arc_place hp.le n.pos (.const u) (fun _ _ => trivial_change n.pos _) hy.band hy.arc 0)
    (kOrth_twWall.free.arc ((Arc.const z).pair ((Arc.const u).smul a))) hz ?_ ?_
  · intro t ht
    rw [twBroad, ← wall_move, ← kOrth_twWall.free.sub]
    simp only [Prod.mk_sub_mk, sub_self, sub_zero]
    exact (kOrth_twWall.free.price ⟨.zero, n.exactPrice.price.smul (g t ht)⟩).high
      (by rarith [hp, hu.width])
  · intro t ht
    rw [← kOrth_twWall.free.sub, Prod.mk_sub_mk, sub_self, ← smul_sub]
    exact kOrth_twWall.free.price
      ⟨.zero, (n.exactPrice.price.smul (h t ht)).mono (by rarith [hp])⟩

lemma arc_optic_self {x y : K → Rad} {p U : ℝ} (hp : 0 < p)
    {u : K} (hu : Narrow (10^17*p) U u)
    (hx : ∀ t ∈ delta, Band p (x t)) (hy : ∀ t ∈ delta, Band p (y t))
    (ax : Arc x) (ay : Arc y)
    {Z : K → Zond} (aZ : Arc Z) (pZ : Price (-p) (Z 0)) (hz : Low p (Z 0).1)
    (iZ : ∀ t ∈ delta, High (10^7*p) (Z t - Z 0)) (q : K) :
    Arc (fun t => optic (inst q u (x t)) (inst q u (y t)) (twLoc q u (Z t))) := by
  obtain ⟨d,m,f,g⟩ := follow_pos (p := 7*p) (by rarith [hp]) aZ.fst pZ.fst hz
    (fun t ht => (iZ t ht).price.fst) (by rarith [hp]) (by rarith [hp])
  let ω t := spMat (m t)ᴴ (Z t).2
  let η t := (d t)⁻¹ • ω t
  refine f.carry (Z := fun t => ((Z 0).1, u • η t)) (by rarith [hp])
    ⟨hx,ax⟩ ⟨hy,ay⟩ (fun _ _ => hu.pos) ?_ ?_
  · intro t ht
    rw [twLoc, lor, Prod.smul_mk, ← (g t ht).1, spMat_smul]
    simp only [η, ω]
    rw [spMat_smul, (f.sl t ht).right, smul_comm (d t), smul_inv_smul₀ (f.ed t ht).low.ne_zero]
  intro x y hx hy
  have a : Arc η :=
    (f.ad.inv (fun t ht => (f.ed t ht).price) (f.ed 0 zero_mem_delta).low).smul
      (free_spMat.arc (adj_free.arc f.am) aZ.snd)
  have near t (ht : t ∈ delta) : Price (6*p) (η t - (Z 0).2) := by
    have pt := next_price pZ (iZ t ht).price (by rarith [hp])
    have pm : Price (7*p) ((m t)ᴴ-1) := by
      simpa using adj_free.price (f.pm t ht)
    have po : Price (6*p) (ω t - (Z 0).2) := by
      rw [← one_spMat (Z 0).2]
      exact free_spMat.price_sub Price.one pt.snd pm (iZ t ht).price.snd
        (by rarith) (by rarith [hp])
    have e : Price (6*p) (η t - ω t) := by
      rw [show η t - ω t = ((d t)⁻¹ - 1) • ω t by rw [sub_smul, one_smul]]
      exact ((price_unit_inv f.pos (f.pd t ht)).smul
        (next_price pZ.snd po (by rarith [hp]))).mono (by rarith)
    simpa using e.add po
  exact arc_normal hp hu hx hy hz a (fun t ht => next_price pZ.snd (near t ht) (by rarith [hp]))
    (fun t ht => to_base (near t ht) (near 0 zero_mem_delta))

end

end

/-! ## Providers -/

open ZoomCalc Wave

variable [ArcTheory] [ElemTheory] [GenericTheory] [IntegrationTheory]
variable [FourierTheory] [LinChangeTheory] [KIPTheory] [PhaseTheory] [RotateTheory]
variable [SpinTheory] [InstallTheory] [PlaneTheory] [PlaneSpinTheory]

theorem makeOpticTheory [KGeom] : OpticTheory where
  optic_lim := Optics.optic_lim
  optic_lin := Optics.optic_lin
  optic_anti := Optics.optic_anti
  optic_conj := Optics.optic_conj
  optic_hom := Optics.optic_hom
  optic_twPhase := Optics.optic_twPhase
  optic_twFlip := Optics.optic_twFlip
  optic_wflip := Optics.optic_wflip
  optic_wtime := Optics.optic_wtime
  optic_wspin := Optics.optic_wspin
  optic_winvert := Optics.optic_winvert
  price_optic := Optics.price_optic
  lifts_optic := Optics.lifts_optic
  arc_optic := Optics.arc_optic
  approx_optic := Optics.approx_optic
  hol_optic_broad := Optics.hol_optic_broad
  optic_integralZ_left := Optics.optic_integralZ_left
  optic_integralZ_right := Optics.optic_integralZ_right
  afOpt_eq_cut := Optics.afOpt_eq_cut
  afOpt_lin := Optics.afOpt_lin
  afOpt_anti := Optics.afOpt_anti
  afOpt_conj := Optics.afOpt_conj
  afOpt_hom := Optics.afOpt_hom
  afOpt_twPhase := Optics.afOpt_twPhase
  afOpt_rspin := Optics.afOpt_rspin
  afOpt_rflip := Optics.afOpt_rflip
  afOpt_addL_even := Optics.afOpt_addL_even
  price_afOpt := Optics.price_afOpt
  lifts_afOpt := Optics.lifts_afOpt
  arc_afOpt := Optics.arc_afOpt
  arc_afOpt_probe := Optics.arc_afOpt_probe
  price_optic_self := Optics.price_optic_self
  lip_optic_self := Optics.lip_optic_self
  lip_optic_self_far := Optics.lip_optic_self_far
  price_optic_cross := Optics.price_optic_cross
  lip_optic_cross := Optics.lip_optic_cross
  price_optic_variance := Optics.price_optic_variance
  optic_self_af := Optics.optic_self_af
  arc_optic_self := Optics.arc_optic_self
  arc_optic_across := Optics.arc_optic_across
  optic_broad := Optics.optic_broad
  crossOpt_conj := Optics.crossOpt_conj
  crossOpt_even := Optics.crossOpt_even
  lifts_crossOpt := Optics.lifts_crossOpt
  arc_crossOpt := Optics.arc_crossOpt
  regular_crossOpt := Optics.regular_crossOpt
  price_crossOpt := Optics.price_crossOpt

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.ADS.Pack.Optics.makeOpticTheory

theorem makeWingTheory : WingTheory where
  lifts_wing := Optics.lifts_wing
  lifts_haze_wing := Optics.lifts_haze_wing
  opticCut_via_wing := Optics.opticCut_via_wing
  wingDecay := Optics.wingDecay

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.ADS.Pack.Optics.makeWingTheory

theorem makeOpticThroughTheory [Through] [ThroughBridgeTheory] [MomentTheory] :
    OpticThroughTheory where
  optic_through := Optics.optic_through
  crossOpt_through := Optics.crossOpt_through
  crossOpt_test := Optics.crossOpt_test

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.ADS.Pack.Optics.makeOpticThroughTheory

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Pack.Optics
