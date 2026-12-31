module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Screen.Channel.Work.Laboratory
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseIntegrationGenericComplex

/-!
# Radial integration through all the boxes

The hard case is a charged phase coefficient `f`. Here all tangential
frequencies have a large longitudinal component, ruling out frequency
zero even on radial slices. Use *averaging at box scale*: a suitable
smoothing average of `f`, over translates along the column within a
box, is thus identically zero.

It follows that such an average of its primitive is locally constant.
Importantly the constant doesn't depend on the particular step size
within its price class: to compare, simply average again and commute.
Hence by liftability the constant is global (we work with `f` extended
by zero). This is the endpoint value, and in the case of interest zero.

This expresses values of the primitive in terms of local averages of
differences, thus in terms of localized primitives of the input.
Tangential wavefront control follows directly.

See ADS qecho (primitive assertion). No partition required.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Screen.Channel.Work

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

/- Uniform implementation sections with full contract context. -/

set_option linter.unusedSectionVars false

section

open ZoomCalc Wave Echo
open Echo.Rays (Dir Vec)
open scoped Matrix

variable [Request] [Design] [Block] [Loom]
variable [GenericTheory] [IntegrationTheory] [ArcTheory] [ElemTheory] [KmanTheory]
  [Box.LocalTheory] [Box.ChartTheory] [Rays.Theory] [TorusTheory] [Box.StainTheory]

variable {P : Plan} {σ : Dir} {R : Reach} {x y a : K} {r : ℝ}
variable {n : KS2} {l : Phase} {u η : Box.Patch}
variable {f g : Channel.Field K}
variable {A : Type} [AddCommGroup A] [Module K A] [Prices A] [Arcs A] [Cart A]
variable {F : Channel.Field A}

local notation "road" => Set.Icc 0 (K.pi/2)
local notation "wall" => K.pi / 2

attribute [local instance] domains strides halos footprint regularity through
attribute [local instance] ground algebra families derivatives peeling
variable [ZoomCalc.TransferTheory] [ZoomCalc.FilterTheory]

variable [FourierTheory]

namespace Average

/-- A normalized averaging kernel that tests frequency zero. -/
structure Kernel where
  μ : MeasureZ K
  fin : μ.Finite
  sub : μ.set ⊆ Box.tile K
  w : K → KC
  lifts : Lifts w
  mass : integralZ μ w = 1
  test (v : K → KC) : LiftsOn v (Box.tile K) →
    (∫ᶻ t, w t * v t ∂μ) ≠ 0 → Box.WF v 0

attribute [local instance] Kernel.fin

lemma exists_kernel : Nonempty Kernel := by
  have lift : LiftsOn (fun _ => (1 : KC)) (Box.tile K) := .const _
  obtain ⟨ξ, hξ⟩ := Box.exists_wf lift (Box.mem_tile.mpr .zero) one_ne_zero
  have price := (Box.hol_tile_iff_wf lift).mp (.const 1) ξ hξ
  obtain ⟨χ, hχ, h⟩ := hξ.saturate (Price.sub .zero price)
  obtain ⟨μ, w, fin, sub, lw, test⟩ := Box.finite_testing hχ 0
  rw [test _ lift] at h
  simp only [mul_one] at h
  obtain ⟨ne, nw⟩ := smul_ne_zero_iff.mp h
  refine ⟨⟨μ, fin, sub, _, (LiftsOn.const (integralZ μ w)⁻¹).mul lw, ?_, ?_⟩⟩
  · rw [integralZ_const_mul_c, inv_mul_cancel₀ nw]
  · intro v lv nv
    simp only [mul_assoc, integralZ_const_mul_c] at nv
    exact ⟨χ, hχ, by rw [test _ lv]; exact smul_ne_zero ne (right_ne_zero_of_mul nv)⟩

namespace Kernel

variable (B : Kernel) {d e : K} {V v : K → KC}

/-- Convolution at step `d`. -/
def M (d : K) (V : K → KC) (x : K) : KC :=
  ∫ᶻ t, B.w t * V (x+d*t) ∂B.μ

lemma agrees {c} (h : ∀ t, Price 0 t → V (x+d*t) = c) : B.M d V x = c :=
  (integralZ_congr (fun t ht => congrArg (B.w t * ·) (h t (B.sub ht)))).trans
    (by rw [integralZ_mul_const_c, B.mass, one_mul])

lemma comm (h : Lifts V) (x d e) : B.M d (B.M e V) x = B.M e (B.M d V) x := by
  simp only [M, ←integralZ_const_mul_c]
  rw [integralZ_swap_finite]
  · apply integralZ_congr; intro s _
    apply integralZ_congr; intro t _
    beta_reduce
    rw [add_right_comm x, mul_left_comm]
  · have i := LiftsOn.id (U := B.μ.set ×ˢ B.μ.set)
    have y := ((LiftsOn.const x).add ((LiftsOn.const d).mul i.fst)).add ((LiftsOn.const e).mul i.snd)
    exact (B.lifts.comp i.fst (fun _ _ => trivial)).mul ((B.lifts.comp i.snd (fun _ _ => trivial)).mul
      (h.comp y (fun _ _ => trivial)))

lemma input (h : Lifts V) {d : K → K} (ld : Lifts d) :
    Lifts (fun z : K × K => B.w z.2 * V (z.1+d z.1*z.2)) :=
  (B.lifts.comp LiftsOn.id.snd (fun _ _ => trivial)).mul (h.comp (LiftsOn.id.fst.add
    ((ld.comp LiftsOn.id.fst (fun _ _ => trivial)).mul LiftsOn.id.snd)) (fun _ _ => trivial))

lemma liftM (h : Lifts V) {d : K → K} (ld : Lifts d) :
    Lifts (fun x => B.M (d x) V x) :=
  LiftsOn.integralZ_finite ((B.input h ld).mono (Set.subset_univ _))

lemma diffM (h : Lifts V) (h' : Lifts v) (df : ∀ y, HasDifZ V y 1 (v y)) (d x) :
    HasDifZ (B.M d V) x 1 (B.M d v x) := by
  refine hasDifZ_integralZ (μ := B.μ) (t := x) (f := fun x t => B.w t * V (x+d*t))
    (g := fun x t => B.w t * v (x+d*t)) ⟨0, Set.subset_univ _⟩
    ((B.input h (.const d)).mono (Set.subset_univ _))
    ((B.input h' (.const d)).mono (Set.subset_univ _)) ?_
  intro y _ t _
  have hg : HasDifZ (fun z => V (z+d*t)) y 1 (v (y+d*t)) := by
    simp only [HasDifZ, add_right_comm y _ (d*t)]
    exact df _
  exact hg.linear (LinearMap.mul K KC (B.w t))

end Kernel

/-! ## Patches and local means -/

def Close (P : Plan) (σ : Dir) (x y : K) := Price 0 ((y-x) / stride P σ x)
def Size (P : Plan) (σ : Dir) (x d : K) := ExactPrice 0 (d / stride P σ x)

variable {d e : K}

section
open scoped ZoomCalc.KGrow
variable (G : Good P)
include G

lemma sizeStride (σ : Dir) (x : K) : Size P σ x (stride P σ x) := by
  unfold Size; rw [div_self (strideNE G σ x)]; exact .one

lemma Size.shift (hd : Size P σ x d) (h : Close P σ x y) : Size P σ y d := by
  have p := pace G σ h
  unfold Size at *
  zprice [hd, p, strideNE G σ x]

lemma Size.step (hd : Size P σ x d) {t : K} (ht : Price 0 t) : Close P σ x (x+d*t) := by
  unfold Size at hd
  unfold Close
  rw [add_sub_cancel_left]
  zprice [ht, hd, strideNE G σ x]

lemma Close.seg (h : Close P σ x y) {z} (hz : z ∈ Set.uIcc x y) : Close P σ x z := by
  have le : |z-x| ≤ |y-x| := by
    rcases Set.mem_uIcc.mp hz with ⟨a, b⟩|⟨a, b⟩
    · exact absMono (sub_nonneg.mpr a) (sub_le_sub_right b x)
    · rw [abs_sub_comm, abs_sub_comm y x]
      exact absMono (sub_nonneg.mpr b) (sub_le_sub_left a x)
  unfold Close at *
  kgrow [le, h]

lemma nearClose (σ : Dir) (x : K) : NearZ x {y | Close P σ x y} :=
  let ⟨p, hp⟩ := exists_exact (strideNE G σ x)
  ⟨p, fun _ h => show Close .. by unfold Close; zprice [hp, h]⟩

lemma flat {V : K → KC} (l : Lifts V) (d : ∀ y, Close P σ x y → HasDifZ V y 1 0)
    (h : Close P σ x y) : V y = V x :=
  eq_of_hasDifZ_zero (l.mono (Set.subset_univ _))
    (fun _ hz => d _ (h.seg G (Set.uIoo_subset_uIcc_self hz)))

lemma strideLift (σ : Dir) : Lifts (stride P σ) :=
  let ⟨_, v⟩ := G.valid
  (LiftsOn.const _).mul ((LiftsOn.const _).mul
    (v.strip.liftL.comp ((LiftsOn.const _).mul LiftsOn.id) (fun _ _ => trivial)))

end

structure Pulse (P : Plan) (σ : Dir) (a : K) (V v : K → KC) : Prop where
  good : Good P
  lift : Lifts V
  lift' : Lifts v
  deriv (x : K) : HasDifZ V x 1 (v x)
  endpoint (x : K) : x ∉ middle P → v x = 0
  outside : a ∉ middle P
  base : V a = 0
  loud {x d : K} : Size P σ x d → ¬ Box.WF (fun t => v (x+d*t)) 0

namespace Pulse

variable {V v : K → KC} (p : Pulse P σ a V v) (B : Kernel)
include p

lemma vanishes (hd : Size P σ x d) : B.M d v x = 0 :=
  by_contra fun h => p.loud hd (B.test _ (p.lift'.comp
    ((LiftsOn.const x).add ((LiftsOn.const d).mul LiftsOn.id)) (fun _ _ => trivial)) h)

lemma localEq (hd : Size P σ x d) (h : Close P σ x y) : B.M d V y = B.M d V x :=
  flat p.good (B.liftM p.lift (.const d)) (fun z hz => by
    rw [←p.vanishes B (hd.shift p.good hz)]
    exact B.diffM p.lift p.lift' p.deriv d z) h

lemma twice (hd : Size P σ x d) (he : Size P σ x e) :
    B.M d (B.M e V) x = B.M e V x :=
  B.agrees fun _ ht => p.localEq B he (hd.step p.good ht)

lemma scale (hd : Size P σ x d) (he : Size P σ x e) :
    B.M d V x = B.M e V x := by
  rw [←p.twice B he hd, B.comm p.lift, p.twice B hd he]

lemma outsideVal (hd : Size P σ x d) (hx : x ∉ middle P) : B.M d V x = V x :=
  B.agrees fun _ ht => flat p.good p.lift (fun y hy => by
    rw [←p.endpoint y ((mileIff p.good σ hy).not.mp hx)]
    exact p.deriv y) (hd.step p.good ht)

lemma avg (hd : Size P σ x d) : B.M d V x = 0 := by
  let H y := B.M (stride P σ y) V y
  have lift : Lifts H := B.liftM p.lift (strideLift p.good σ)
  have s := sizeStride p.good σ
  have deriv y : HasDifZ H y 1 0 := by
    refine (HasDifZ.const (H y)).congr ?_
    rw [Filter.eventuallyEq_iff_exists_mem]
    exact ⟨_, mem_nhdsZ.mpr (nearClose p.good σ y), fun z hz =>
      (p.localEq B (s y) hz).symm.trans (p.scale B ((s y).shift p.good hz) (s z))⟩
  have he : H x = H a := eq_of_hasDifZ_zero (lift.mono (Set.subset_univ _)) (fun _ _ => deriv _)
  exact (p.scale B hd (s x)).trans (he.trans ((p.outsideVal B (s a) p.outside).trans p.base))

lemma endZero (hx : x ∉ middle P) : V x = 0 :=
  let ⟨C⟩ := exists_kernel
  (p.outsideVal C (sizeStride p.good σ x) hx).symm.trans (p.avg C (sizeStride p.good σ x))

lemma express (hd : Size P σ x d) :
    V x = ∫ᶻ t, B.w t * (V x - V (x+d*t)) ∂B.μ := by
  simp only [mul_sub, integralZ_sub, integralZ_mul_const_c, B.mass, one_mul]
  rw [←Kernel.M, p.avg B hd, sub_zero]

lemma diff (x i : K) :
    V x - V (x+i) = (-i : KC) * ∫ᶻ t, v (x+i*t) ∂unitZ := by
  rw [←neg_sub, ←integralZ_eq_sub (p.lift.mono (Set.subset_univ _))
    (p.lift'.mono (Set.subset_univ _)) (fun _ _ => p.deriv _),
    unitForm (p.lift'.mono (Set.subset_univ _)), add_sub_cancel_left, neg_mul]
  rw [Algebra.smul_def]
  rfl

end Pulse

/-- In a tangent patch, the local means along all radial slices
vanish. So `V` is a mean of differences (`Pulse.express`). Pass a
wavefront frequency through this mean, then through the local
primitive giving the difference. -/
lemma descend (b : SiteBox P σ) {V v : K × KS2 → KC}
    (pulse : ∀ n, Pulse P σ a (fun x => V (x, n)) (fun x => v (x, n)))
    (lift : Lifts V) (lift' : Lifts v)
    (hw : Box.WF (fun u => V (b.pt u)) η) :
    Box.WF (fun u => v (b.pt u)) η := by
  obtain ⟨B⟩ := exists_kernel
  have G := (pulse b.n).good
  let d := stride P σ b.x
  have s : Size P σ b.x d := sizeStride G σ b.x
  let F (t : K) u := V (b.pt u) - V ((b.pt u).1 + d*t, (b.pt u).2)
  have wm : Box.WF (fun u => ∫ᶻ t, B.w t * F t u ∂B.μ) η :=
    hw.congr fun u hu => (pulse (b.pt u).2).express B (s.shift G (s.step G hu.1))
  have i := LiftsOn.id (U := B.μ.set ×ˢ Box.tile Box.Patch)
  have j := b.pt_lifts.comp i.snd (fun _ _ => trivial)
  have lf : LiftsOn (Function.uncurry F) (B.μ.set ×ˢ Box.tile _) :=
    (lift.comp j (fun _ _ => trivial)).sub (lift.comp
      ((j.fst.add ((LiftsOn.const d).mul i.fst)).pair j.snd) (fun _ _ => trivial))
  obtain ⟨t, ht, w⟩ := wm.of_integralZ ((B.lifts.comp i.fst (fun _ _ => trivial)).mul lf)
  have wf : Box.WF (F t) η := w.of_const_mul
  let v' (r : K) u := v ((b.pt u).1+(d*t)*r, (b.pt u).2)
  have wave : Box.WF (fun u => ∫ᶻ r, v' r u ∂unitZ) η :=
    .of_const_mul (wf.congr (fun u _ => (pulse (b.pt u).2).diff (b.pt u).1 (d*t)))
  have i := LiftsOn.id (U := (unitZ : MeasureZ K).set ×ˢ Box.tile Box.Patch)
  have j := b.pt_lifts.comp i.snd (fun _ _ => trivial)
  have lv : LiftsOn (Function.uncurry v') (unitZ.set ×ˢ Box.tile _) :=
    lift'.comp ((j.fst.add ((LiftsOn.const _).mul i.fst)).pair j.snd) (fun _ _ => trivial)
  obtain ⟨r, hr, wv⟩ := wave.of_integralZ lv
  have sh : ((t*r, 0) : Box.Patch) ∈ Box.tile _ := by
    rw [unitZ_set_k] at hr
    exact Box.mem_tile.mpr (by zprice [Price.one.of_le hr.1 hr.2, Box.mem_tile.mp (B.sub ht)])
  refine Box.WF.of_translate (wv.congr ?_)
    (lift'.comp (b.pt_lifts.mono (Set.subset_univ _)) (fun _ _ => trivial)) sh
  intro u _
  simp only [v', SiteBox.pt, tangent, Prod.fst_add, Prod.snd_add, d, zero_add]
  rw [mul_add, mul_assoc, add_right_comm b.x, add_assoc]

end Average

/-! ## Through a bridge -/

lemma segmentBox (h : Bridge P R) (ha : a ∈ R.dom) (hx : x ∈ R.dom) :
    (boxZ a x).set ⊆ R.dom := by
  rw [boxZ_set_k]
  exact h.connected.uIcc_subset ha hx

lemma liftCF (lift : LiftsOn f.flat (belt R.dom)) (l : Phase) :
    LiftsOn (Function.uncurry (cf f l)) (R.dom ×ˢ Set.univ) := by
  have i := LiftsOn.id (U := (R.dom ×ˢ (Set.univ : Set KS2)) ×ˢ (Set.univ : Set Phase))
  let k (z : K × KS2) θ := (f θ z.1 z.2 : KC)
  have h : LiftsOn (Function.uncurry k) ((R.dom ×ˢ Set.univ) ×ˢ Set.univ) :=
    (lift.comp (i.snd.pair i.fst) (fun _ hz => hz.1.1)).ofK
  have c := Phase.liftsOn_coeff h (.const l)
  exact c

lemma constantCF (indep : ∀ φ, f φ x n = f 0 x n) :
    cf f 0 x n = (f 0 x n : KC) := by
  unfold cf
  rw [show (fun φ => (f φ x n : KC)) = (fun _ => (f 0 x n : KC)) from
    funext fun φ => congrArg _ (indep φ), Phase.coeff_const _ .zero, ite_eq_left rfl]

structure Leg (P : Plan) (σ : Dir) (R : Reach) (f : Channel.Field K) (a : K) : Prop where
  tint : Tint P σ R f
  bridge : Bridge P R
  in_dom : a ∈ R.dom
  outside : a ∉ middle P

namespace Leg

variable (p : Leg P σ R f a)
include p

lemma ready : Ready P R := p.bridge.toReady
lemma good : Good P := p.ready.toGood

lemma segment (hx : x ∈ R.dom) : (boxZ a x).set ⊆ R.dom := segmentBox p.bridge p.in_dom hx

lemma lift : LiftsOn (prim a f).flat (belt R.dom) := by
  let k (z : Phase × K × KS2) y := f z.1 y z.2.2
  have i := LiftsOn.id (U := belt R.dom)
  refine liftsOn_boxZ (f := k) (.const a) i.snd.fst ?_
  exact p.tint.lifts.comp (LiftsOn.id.fst.fst.pair (LiftsOn.id.snd.pair LiftsOn.id.fst.snd.snd))
    (fun _ h => p.segment h.1 h.2)

lemma per (hx : x ∈ R.dom) (n) : Phase.Per (fun θ => prim a f θ x n) :=
  fun θ k hk => integralZ_congr fun _ hy => p.tint.per _ (p.segment hx hy) n θ k hk

lemma ord (hx : x ∈ R.dom) (n) : Phase.Order 2 (fun θ => prim a f θ x n) :=
  Phase.Order.integralZ (fun _ hy => p.tint.order _ (p.segment hx hy) n)

lemma cfPrim (hx : x ∈ R.dom) (l : Phase) (n) :
    cf (prim a f) l x n = ∫ᶻ y in a..x, cf f l y n := by
  exact coeffIntegral (f := fun y θ => f θ y n)
    (p.tint.lifts.comp (LiftsOn.id.snd.pair (LiftsOn.id.fst.pair (.const n)))
      (fun _ hy => p.segment hx hy.1)) l

lemma liftLine (l : Phase) (n) : LiftsOn (fun y => cf f l y n) R.dom := by
  have h := (liftCF p.tint.lifts l).comp (LiftsOn.id.pair (U := R.dom) (.const n)) (fun _ h => ⟨h, trivial⟩)
  exact h

/-! ### Uncharged coefficient -/

lemma angleMean (hx : x ∈ R.dom) (n) : Hol (cf f 0 x) (kBall P.p n) := by
  by_cases hm : x ∈ middle P
  · intro z az dz
    have g := cfZero p.tint p.ready hm n ((Arc.const x).pair az)
      (fun _ ht => ⟨self_mem_window .., dz ht⟩)
    exact g
  · intro z az dz
    exact (p.tint.angle x hx hm 0 n az dz).ofK.congr (fun _ _ =>
      (constantCF (fun φ => p.tint.neutral x hx hm φ 0 _)).symm)

lemma anglePrim (hx : x ∈ R.dom) (n) : Hol (cf (prim a f) 0 x) (kBall P.p n) := by
  intro z az dz
  simp only [p.cfPrim hx]
  exact arc_integralZ_finite
    (fun _ hy => p.angleMean (p.segment hx hy) n az dz)
    (fun _ _ => (p.liftLine 0 _).mono (p.segment hx))

lemma radialMean (hx : x ∈ R.dom) (n) :
    Arc (fun t => cf f 0 (x+band P σ R x*t) n) := by
  by_cases hm : x ∈ middle P
  · rw [band_middle _ _ hm]
    have k := cfZero p.tint p.ready hm n ((lineArc x _).pair (.const n))
      (fun t ht => ⟨⟨t, ht, rfl⟩, mem_kBall⟩)
    exact k
  · rw [band_end _ _ hm]
    exact (p.tint.radial x hx hm 0 n).ofK.congr (fun t ht =>
      let ⟨d, e⟩ := p.ready.stay x hx hm t ht
      (constantCF (fun φ => p.tint.neutral _ d e φ 0 n)).symm)

lemma radialPrim (hx : x ∈ R.dom) (n) :
    Arc (fun t => cf (prim a f) 0 (x+band P σ R x*t) n) := by
  let d := band P σ R x
  have md t (ht : t ∈ delta) : x+d*t ∈ R.dom := p.ready.window_band σ hx ⟨t, ht, rfl⟩
  have l := p.liftLine 0 n
  have z : Arc (fun t => ∫ᶻ y in x..x+d*t, cf f 0 y n) := by
    refine arc_boxZ (f := fun _ y => cf f 0 y n) (.const x) (lineArc x d)
      (fun t ht => l.mono (segmentBox p.bridge hx (md t ht))) ?_
    intro u hu
    change Arc (fun t => cf f 0 (x+(x+d*t-x)*u) n)
    rw [unitZ_set_k] at hu
    have maps : Set.MapsTo (· * u) delta delta :=
      fun _ ht => by beta_reduce; zprice [ht, Price.one.of_le hu.1 hu.2]
    simp only [add_sub_cancel_left, mul_assoc]
    have k := (p.radialMean hx n).comp (Arc.id.mul (.const u)) maps
    exact k
  refine ((Arc.const (∫ᶻ y in a..x, cf f 0 y n)).add z).congr (fun t ht => ?_)
  beta_reduce
  rw [p.cfPrim (md t ht)]
  exact boxZ_add_k (l.mono (Set.union_subset
    (p.bridge.connected.uIcc_subset p.in_dom hx) (p.bridge.connected.uIcc_subset hx (md t ht))))

lemma neutralWave (b : SiteBox P σ) (hw : Box.WF (b.coeff (prim a f) 0) η) :
    Tangential P σ b.x b.n 0 η := by
  have z := b.quiet p.good (fun _ hx => p.anglePrim (p.ready.sub hx)) (fun x hx n => by
    rw [←band_middle _ R hx]
    exact arcWindow.mp (p.radialPrim (p.ready.sub hx) n))
  have l := (liftCF p.lift 0).comp (b.pt_lifts.mono (Set.subset_univ (Box.tile _)))
    (fun _ hu => ⟨b.pt_in p.ready hu, trivial⟩)
  exact tanLow ((Box.hol_tile_iff_wf l).mp z η hw)

/-! ### Charged coefficient -/

open Average

open Classical in
def red (P : Plan) (f : Channel.Field K) (l : Phase)
    (z : K × KS2) : KC :=
  if z.1 ∈ middle P then cf f l z.1 z.2 else 0

lemma redOutside (hn : x ∉ middle P) : red P f l (x, n) = 0 := ite_eq_right hn

variable (hl : l.Label) (hne : l ≠ 0)
include hl hne

lemma redEq (hx : x ∈ R.dom) : red P f l (x, n) = cf f l x n := by
  by_cases hm : x ∈ middle P
  · exact ite_eq_left hm
  rw [p.redOutside hm, cf, show (fun θ => (f θ x n : KC)) = (fun _ => (f 0 x n : KC)) from
    funext fun θ => congrArg _ (p.tint.neutral x hx hm θ 0 n), Phase.coeff_const _ hl, ite_eq_right hne]

lemma liftRed : Lifts (red P f l) := by
  obtain ⟨y, hy, cy⟩ := p.bridge.left
  obtain ⟨z, hz, ez⟩ := p.bridge.right
  have le : y ≤ z := ((left cy p.good.one_middle).trans (right p.good.one_middle ez)).le
  let clamp x := max y (min z x)
  have dom x : clamp x ∈ R.dom := p.bridge.connected.out hy hz
    ⟨le_max_left .., max_le le (min_le_left ..)⟩
  have c : Lifts (fun t : K × KS2 => clamp t.1) :=
    (LiftsOn.const y).max ((LiftsOn.const z).min LiftsOn.id.fst)
  refine ((liftCF p.tint.lifts l).comp (c.pair LiftsOn.id.snd)
    (fun _ _ => ⟨dom _, trivial⟩)).congr ?_
  rintro ⟨x, n⟩ _
  change cf f l (clamp x) n = _
  rw [←p.redEq hl hne (dom x)]
  rcases le_total x y with h|h
  · have e : clamp x = y := max_eq_left ((min_le_right ..).trans h)
    have hm : x ∉ middle P := fun hm => (left cy hm).not_ge h
    rw [e, p.redOutside cy.not_middle, p.redOutside hm]
  rcases le_total z x with h'|h'
  · have e : clamp x = z := by unfold clamp; rw [min_eq_left h', max_eq_right le]
    have hm : x ∉ middle P := fun hm => (right hm ez).not_ge h'
    rw [e, p.redOutside ez.not_middle, p.redOutside hm]
  unfold clamp; rw [min_eq_right h', max_eq_right h]

def blush (P : Plan) (f : Channel.Field K) (l : Phase) (a : K) (z : K × KS2) : KC :=
  ∫ᶻ y in a..z.1, red P f l (y, z.2)

lemma blushEq (hx : x ∈ R.dom) : blush P f l a (x, n) = cf (prim a f) l x n := by
  rw [p.cfPrim hx]
  exact integralZ_congr fun _ hy => p.redEq hl hne (p.segment hx hy)

lemma liftBlush : Lifts (blush P f l a) := by
  unfold blush Lifts
  refine liftsOn_boxZ (f := fun (z : K × KS2) y => red P f l (y, z.2)) (.const a) LiftsOn.id.fst ?_
  exact (p.liftRed hl hne).comp (LiftsOn.id.snd.pair LiftsOn.id.fst.snd) (fun _ _ => trivial)

lemma redWave {d : K} (hd : Size P σ x d) (n) :
    ¬Box.WF (fun t => red P f l (x+d*t, n)) 0 := by
  intro hw
  by_cases hm : x ∈ middle P
  case neg =>
    exact Box.not_wf_zero (hw.congr (fun _ ht =>
      p.redOutside ((mileIff p.good σ (hd.step p.good ht)).not.mp hm)))
  let b : SiteBox P σ := ⟨x, n, hm⟩
  let c := d / stride P σ x
  have hc : ExactPrice 0 c := hd
  let L : K →ₗ[K] Box.Patch := (LinearMap.mul K K c).prod 0
  have maps : Set.MapsTo L (Box.tile _) (Box.tile _) :=
    fun t ht => ⟨show Price 0 (c*t) by zprice [hc, Box.mem_tile.mp ht], Price.zero⟩
  have pt (t) : b.pt (0+L t) = (x+d*t, n) := by
    rw [zero_add]
    change (x + stride P σ x * ((d / stride P σ x) * t), Box.moveN _ (_ • 0)) = _
    rw [←mul_assoc, mul_div_cancel₀ _ (strideNE p.good σ x), smul_zero, Box.moveN_zero]
  have hw' : Box.WF (fun t => b.coeff f l (0+L t)) 0 :=
    hw.congr (fun t ht => by
      change _ = cf f l (b.pt _).1 (b.pt _).2
      rw [pt]
      exact ite_eq_left ((mileIff p.good σ (hd.step p.good ht)).mp hm))
  obtain ⟨η, w, e⟩ := hw'.of_affine (b.coeff_lifts p.tint p.ready l) maps (Box.mem_tile.mpr .zero)
  apply loud p.good (b.wave p.tint hl w) hm.1 hne
  specialize e 1 (Box.mem_tile.mpr .one)
  rw [show L 1 = (c*1, 0) from rfl, mul_one, pairZ_zero_left, pairZ_prod, pairZ_k, pairZ_zero_right, add_zero] at e
  change Price 0 (0-η.1*c) at e
  zprice [e, hc]

lemma pulse (n : KS2) :
    Average.Pulse P σ a (fun x => blush P f l a (x, n)) (fun x => red P f l (x, n)) := by
  have i := LiftsOn.id.pair (U := (Set.univ : Set K)) (.const n)
  have v := (p.liftRed hl hne).comp i (fun _ _ => trivial)
  have lift := (p.liftBlush hl hne).comp i (fun _ _ => trivial)
  have df (x : K) := hasDifZ_primitive (a := a) (b := x) v (Set.subset_univ _) ⟨0, Set.subset_univ _⟩
  refine {
    good := p.good
    lift := lift
    lift' := v
    deriv := df
    endpoint := fun _ => p.redOutside
    outside := p.outside
    loud := fun hd => p.redWave hl hne hd n
    base := ?_ }
  change (∫ᶻ y in a..a, red P f l (y, n)) = 0
  rw [unitForm (v.mono (Set.subset_univ _)), sub_self, zero_smul]

lemma chargedZero (hx : x ∈ R.dom) (hm : x ∉ middle P) (n) : cf (prim a f) l x n = 0 :=
  (p.blushEq hl hne hx).symm.trans ((p.pulse hl hne n).endZero hm)

lemma chargedWave (b : SiteBox P σ) (hw : Box.WF (b.coeff (prim a f) l) η) :
    Tangential P σ b.x b.n l η := by
  have v := descend b (p.pulse hl hne) (p.liftBlush hl hne) (p.liftRed hl hne)
    (hw.congr (fun _ hu => (p.blushEq hl hne (b.pt_in p.ready hu)).symm))
  exact b.wave p.tint hl (v.congr (fun _ hu => p.redEq hl hne (b.pt_in p.ready hu)))

omit hl hne

lemma neutral (hx : x ∈ R.dom) (hm : x ∉ middle P) θ φ n :
    prim a f θ x n = prim a f φ x n := by
  have lift := p.lift.comp (LiftsOn.id.pair (U := Set.univ) (.const (x, n))) (fun _ _ => hx)
  refine (Phase.depends_iff (s := ∅) lift (p.per hx n) (p.ord hx n).spectral).mpr ?_ θ φ
    (fun _ h => False.elim h)
  intro l hl h i hi
  have ne : l ≠ 0 := by rintro rfl; exact hi rfl
  exact Phase.signal_k.mp h (p.chargedZero hl ne hx hm n)

lemma constant (hx : x ∈ R.dom) (hm : x ∉ middle P) θ n :
    (cf (prim a f) 0 x n).re = prim a f θ x n := by
  rw [constantCF (p.neutral hx hm · 0 n), KC.ofK_re]
  exact p.neutral hx hm _ _ _

lemma finish : Tint P σ R (prim a f) where
  lifts := p.lift
  per _ := p.per
  order _ := p.ord
  neutral _ := p.neutral
  angle _ hx hm θ n _ az dz :=
    (p.anglePrim hx n az dz).re.congr (fun _ _ => p.constant hx hm θ _)
  radial x hx hm θ n := by
    have h := p.radialPrim hx n
    rw [band_end _ _ hm] at h
    exact h.re.congr (fun t ht =>
      let ⟨d, e⟩ := p.ready.stay x hx hm t ht
      p.constant d e θ n)
  wf := wfVia (by
    intro b l hl η hw
    by_cases e : l = 0
    · subst l; exact p.neutralWave b hw
    · exact p.chargedWave hl e b hw)

end Leg

lemma primCoord (a) (F : Channel.Field A) (i : Cart.Index A) :
    (fun θ x n => Cart.coord (prim a F θ x n) i) =
      prim a (fun θ x n => Cart.coord (F θ x n) i) := by
  funext θ x n
  exact Cart.coord_integralZ _ _ i

lemma primColor (h : Color P σ R F) (b : Bridge P R)
    (ha : a ∈ R.dom) (hm : a ∉ middle P) : Color P σ R (prim a F) := by
  intro i
  rw [primCoord]
  exact Leg.finish ⟨h i, b, ha, hm⟩

lemma primCost (h : Color P σ R F) (b : Bridge P R) (hp : Cost r R.dom F)
    (ha : a ∈ R.dom) : Cost r R.dom (prim a F) := by
  intro θ x hx n
  refine Cart.price_iff.mpr (fun i => ?_)
  rw [prim, Cart.coord_integralZ, ←zero_add r]
  exact price_integralZ_finite
    (by rw [boxZ_mass_k]; exact (b.toReady.price hx).sub (b.toReady.price ha))
    ((liftSlice (h i).lifts θ n).mono (segmentBox b ha hx))
    (fun _ hy => Cart.price_iff.mp (hp θ _ (segmentBox b ha hx hy) n) i)

lemma primitive : API.Primitive where
  prim := fun h b _ => primColor h b
  cost_prim := fun h b hp _ => primCost h b hp

theorem makeTheory : Theory where
  toDomains := domains
  toStrides := strides
  toHalos := halos
  toFootprint := footprint
  toRegularity := regularity
  toGround := ground
  toAlgebra := algebra
  toFamilies := families
  toPrimitive := primitive
  toDerivatives := derivatives
  toPeeling := peeling
  toThrough := through

end

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.ADS.Screen.Channel.Work.makeTheory

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Screen.Channel.Work
