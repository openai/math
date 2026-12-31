module
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoTensorBaseCalc
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.ThirdWedgeRimsAPI
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SecondFoundrySpecs
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoLorentzTopology
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Epoch.EpochBundle
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.View.FourthViewAlgebra
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.FifthNilReckon
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.FifthIncidentDamping
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.FifthNilLiftAPI
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Scale.FifthNilArcAPI
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.FifthPlotLinear
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.FifthPlotPd
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ER.Tensor
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.FourthInteriorRough
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.SixthChannelsTuned
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.ThirdTuneLowAPI
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.View.FourthViewRegular
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.FourthViewWorkAPI
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ladder.EpochRatePrice
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcFastAdditive

/-!
# Damping for small complex displacements

For the constraint on a positive printing beam (Send.9).
Here we deal with the PDE and extraction steps; it is a separate
beam-graph argument that our test conditions hold.

* Suppose a small complex displacement solves, to high accuracy,
  the frozen reduced equation on the whole working tube. Assume
  also it is negligible on the reading patch. Relative to a clean
  low background, the displacement constraint is itself strongly
  suppressed: `muffle`. As for real data, Bianchi gives the
  subsidiary C wave equation with small RHS, and we use the same
  rough estimate at the nominal sheet. The equation comparison
  and identities are on the ring of priced complex jets (so,
  in particular, no issue of real vs complex inversion or
  physical-scale factors growing along the tube).
* In `Prism`/`Prism.test`, extract this damping for the linearized
  constraint of an individual photon. Test with paths of waves,
  plotting with a parameter; in application the parameter multiplies
  the inputs of a gate. At the point in question they begin at cubic
  order, with the photon, in the sense of an approximation on a tiny
  window. Plot regularity lets us extrapolate its high-cost constraint
  bound despite the costly window; see `Cubic.extract`. This calculation
  is on the denominator-cleared constraint, with a dual number rule
  giving the cubic model.
-/

@[expose] public section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.Damp

noncomputable section
open scoped Price Reckon
set_option autoImplicit false
open scoped Accelerate FastAdditive

section
open scoped Epoch

open Scale ER Fifth

abbrev S := K.J4
abbrev V : Worth S := K.jetWorth 2
abbrev D := K.diff4

/-! ## Comparing nearby sheets -/

theorem slope : V.Slope 2 D := K.jetSlope 2

/-- Priced pair with a relative gap. -/
structure Near (β α : ℝ) (x y : S) : Prop where
  left : V.pay α x
  right : V.pay α y
  gap : V.pay (α - β) (y - x)

namespace Near

variable {α β : ℝ} {x y : S}

theorem same (h : V.pay α x) : Near β α x x :=
  ⟨h, h, by rw [sub_self]; exact Worth.pay.zero⟩

def link (β : ℝ) : RateLink 2 D D where
  rel := Near β
  zero' := same Worth.pay.zero
  add' := fun h g =>
    ⟨h.left.add g.left, h.right.add g.right, by rw [add_sub_add_comm]; exact h.gap.add g.gap⟩
  mul' {a b x y u v} h g :=
    ⟨h.left.mul g.left, h.right.mul g.right, by
      rw [show y*v - x*u = (y-x)*v + x*(v-u) by rw [sub_mul, mul_sub, sub_add_sub_cancel]]
      reckon only [h.gap, g.right, h.left, g.gap]⟩
  rat' q := same (Worth.pay.rat _)
  diff' i h :=
    ⟨slope h.left i, slope h.right i, by rw [← D.sub]; exact (slope h.gap i).mono (by price)⟩

theorem lo_of_unit (hx : x*y = 1) (hy : V.pay 0 y) : A.Lo 0 (x.coeff []) := by
  have hm : x.coeff [] * y.coeff [] = 1 := by
    simpa using congrArg (fun k => k.coeff []) hx
  have h := (JBd.val hy).inv (right_ne_zero_of_mul_eq_one hm)
  rwa [← eq_inv_of_mul_eq_one_left hm, neg_zero] at h

theorem lo (h : Near β 0 x y) (pos : 0 < β) (hx : A.Lo 0 (x.coeff [])) :
    A.Lo 0 (y.coeff []) := by
  have hz := JBd.val h.gap
  have k := hx.add (w := (y-x).coeff []) fun le => (not_le.mpr (by price)) (le.le hz)
  simpa using k

theorem unit (hx : A.Lo 0 (x.coeff [])) : IsUnit x :=
  (Jet.isUnit_iff _).mpr (isUnit_iff_ne_zero.mpr hx.ne_zero)

open Ring (inverse)

theorem inv (h : Near β 0 x y) (pos : 0 < β) (hx : A.Lo 0 (x.coeff [])) :
    Near β 0 (inverse x) (inverse y) := by
  have hy := h.lo pos hx
  have px : V.pay 0 (inverse x) := neg_zero (G := ℝ) ▸ JBd.inv h.left hx
  have py : V.pay 0 (inverse y) := neg_zero (G := ℝ) ▸ JBd.inv h.right hy
  refine ⟨px, py, ?_⟩
  have eq : inverse y - inverse x = -(inverse x * ((y-x) * inverse y)) := by
    rw [sub_mul, Ring.mul_inverse_cancel _ (unit hy), mul_sub, mul_one, ←mul_assoc,
        Ring.inverse_mul_cancel _ (unit hx), one_mul, neg_sub]
  rw [eq]
  reckon [h.gap]

theorem of_gap (pos : 0 < β) (hx : V.pay α x) (g : V.pay (-β) (y-x)) (nonneg : 0 ≤ α) :
    Near β α x y :=
  ⟨hx, by rw [← sub_add_cancel y x]; reckon, g.mono (by price)⟩

variable {r s : Sheet S}

theorem lo_det (hr : r.Funded V 2) : A.Lo 0 ((Raw.det r.g).coeff []) :=
  lo_of_unit hr.toGood.det_mul (by reckon)

theorem lo_u (hr : r.Funded V 2) : A.Lo 0 ((unpack r.u 0 0).coeff []) :=
  lo_of_unit (Ring.mul_inverse_cancel _ hr.u00) hr.r

/-- Nearby sheets are linked in all field calculations. -/
theorem fields (hr : r.Funded V 2) (pos : 0 < β) (g : V.vec (-β) (s-r)) :
    (link β).Fields r s := by
  have d : (link β).Increment 0 r s := by
    constructor
    · exact fun i => of_gap pos (hr.metric _) (g _) le_rfl
    · rw [zero_add]; exact fun i => of_gap pos (hr.aux _) (g _) (by norm_num)
    · rw [zero_add]; exact of_gap pos hr.lam (g _) (by norm_num)
    · rw [zero_add]; exact fun i => of_gap pos (hr.f _) (g _) (by norm_num)
  exact d.fields (fun h => inv h pos (lo_det hr)) (fun h => inv h pos (lo_u hr))

theorem funded (hr : r.Funded V 2) (pos : 0 < β) (g : V.vec (-β) (s-r)) :
    s.Funded V 2 := by
  have h := fields hr pos g
  refine ⟨⟨?_, ?_⟩, fun i => (h.metric i).2, fun i => (h.aux i).2, h.lam.2,
    fun i => (h.f i).2, fun i => (h.u i).2, h.r.2⟩
  · exact unit (lo (Raw.det.fee _ h.metric) pos (lo_det hr))
  · exact unit (lo (h.u _) pos (lo_u hr))

end Near

/-! ## The Bianchi estimate in jets

For employing the physical-divergence identity we need to adjoin
an integrating factor. No price bounds needed on it; only the
closedness condition.
-/

theorem bianchi {s : Sheet S} {q : ℝ} (h : s.Funded V 2)
    (hz : ∀ i j, D i (s.z j) = D j (s.z i)) (hl : s.lam = 0)
    (hf : V.vec q s.f) (hF : V.vec q (s.F D)) :
    V.vec (q+2) (s.cAux D (s.C D)) := by
  obtain ⟨m, n, u, grad, -⟩ := logFactor (d := 2) hz (fun i => h.aux (.z i))
  have hs : s.Scaled D m n := ⟨u, grad⟩
  have eq : s.div D (s.unacc (s.F D) + s.f) = s.div D (s.B D (s.C D)) := by
    rw [h.toGood.unacc_F, sub_add_cancel, hl, zero_smul, add_zero, (h.toGood.div_linear D).add,
        h.toGood.div_ein hs, zero_add]
  rw [h.toGood.cAux_eq, ←eq]
  reckon [slope]

/-- Bootstrapping estimate at the nominal sheet. -/
theorem near_cAux {r s : Sheet S} {q α β : ℝ} (h : r.Funded V 2) {c : Four S}
    (pos : 0 < β) (g : V.vec (-β) (s-r))
    (ha : V.vec α c) (hc : V.vec q (s.cAux D c)) :
    V.vec (max q (α+4-β)) (r.cAux D c) := by
  have x : (Near.link β).vec α c c := fun i => Near.same (ha i)
  have y : (Near.link β).vec (α+4) (r.cAux D c) (s.cAux D c) := by
    reckon [Near.fields h pos g]
  intro i
  rw [← sub_sub_cancel (s.cAux D c i) (r.cAux D c i)]
  reckon [Near.gap (y i)]

theorem zero_of_pay {x : S} (h : ∀ c, V.pay c x) : x = 0 :=
  Jet.ext fun w => A.eq_zero.mpr fun c => by simpa using h (c-w.length*2) w

/-! ## Setting up the global estimates -/

epoch_bundle Book where
  low := lowBook
  rim := rims
  patch := station_safePatch
  fir := tunedFIR
  estimate := roughC

variable [Epoch]

abbrev Y := workV 20

section
variable {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]

abbrev Pay (q : ℝ) (f : ℋ (X 4 → F)) : Prop := Y.Band 0 2 q f

theorem pay {q : ℝ} {f : ℋ (X 4 → F)} :
    Pay q f ↔ ∀ x : ℋ (X 4), Y.has x → K.Sym 2 q f x :=
  View.band_zero_of (by norm_num)
end

/-- Complex displacement used to test the constraint. -/
structure Quiet (e : ℋ LF) (v : ℋ CTenF) : Prop where
  small : Pay (-(0.003*b)) v
  silent (x : ℋ (X 4)) : Ev (x ∈ readPatch) → ∀ q, K.Sym 2 q v x
  residual (x : ℋ (X 4)) : Y.has x → K.Bd (-(2*b)) (beamF e v x - beamF e 0 x)

/-- Target accuracy on the empty constraint and reduced equation. -/
structure Target (q : ℝ) (e : ℋ LF) : Prop where
  lo : b ≤ q
  hi : q ≤ 2*b
  small : LFGood z (0.1*b) e
  clean : ∃ c ≤ -q, EulerClean 20 c e

variable {x : ℋ (X 4)} {e : ℋ LF} {q : ℝ} {v : ℋ CTenF}

section
omit [Epoch] in
private theorem l20 : (20:ℝ) ∈ levels := by unfold levels; price

variable [Book]

theorem patchY (hx : Ev (x ∈ readPatch)) : Y.has x := by
  obtain ⟨_, h⟩ := Book.rim.point
  evt [hx, h, Book.patch] with hx h p
  exact interior_subset ((h.work _ l20).inside x (p.inside x hx).2.1.le
    (Metric.mem_closedBall_self (div_nonneg h.delta.le (zero_le_one.trans h.one_le))))

omit [Book] in
theorem tubeY : Y.Sub (View.of K (Cyl.tube 1)) := View.of_sub (Ev.all (fun h => h.1))

theorem reg : Y.Reg 2 := Book.rim.work_reg (Ev.all l20)

theorem lfSub : Y.Sub lfView := View.of_sub <|
  Book.rim.deltaPos.mono fun pos _ hx =>
    ⟨hx.1, hx.2.trans (mul_le_mul_of_nonneg_right (by norm_num) pos.le)⟩

theorem rough [Ladder] {c : ℋ VecF} (hc : Y.Cap 2 c) (h : Pay q (law.cF gStar c)) :
    Pay (q + 0.001*b + 200) c := by
  have r := Book.estimate 0 ⟨Ev.all le_rfl, 0, Ev.all le_rfl⟩
  have eq : (workV 20).growth 0 = Y := by
    simp only [View.growth, zero_mul, Real.exp_zero]; rfl
  unfold RoughEstimate at r
  rw [eq] at r
  have est (t : ℋ ℝ) : (Y.through t).Band 0 2 (q + 0.001*b + 200) c := by
    have sub : (Y.through t).Sub Y := fun _ hx => ⟨hx.1, .refl⟩
    exact (r t ⟨by price, by price⟩ (hc.restrict sub) ((h.trade 100).restrict sub)).mono
      (by decide) le_rfl (by price)
  exact fun m x hx => est (x 0) m x ⟨hx, Ev.all le_rfl⟩

end

/-! ## Reference and nominal sheets -/

def seed [Cur] : X 4 → Sheet ℝ := frozenStar.sheet g0
def star [Cur] : X 4 → Sheet ℝ := frozenStar.sheet gStar

def nominal (x : ℋ (X 4)) : Sheet S := K.jetR4 x star

section
variable [Book]

theorem lam : Ev (frozenStar.lam = 0) :=
  Book.fir.now.mono fun h => h.freeze_lam _

theorem seed_lo (x : ℋ (X 4)) :
    K.Lo 0 (tensor g0 x).det ∧ K.Lo 0 ((tensor g0 x).inv 0 0) := by
  have := Book.low
  obtain ⟨C, hC⟩ := LowBook.size
  obtain ⟨y, ⟨hy, -⟩, h⟩ := exists_cv_mem (x := tensor g0 x) (isCompact_temporal 3 C)
    ((LowBook.temporal.and hC).mono fun h => ⟨h.1 _, h.2 _⟩)
  have lo {u : ℋ ℝ} {a} (ha : a ≠ 0) (hu : Cv u a) : K.Lo 0 u := by
    have p := norm_pos_iff.mpr ha
    apply (K.const_mag (half_pos p).ne').lo.mono_left
    rw [Real.norm_of_nonneg (half_pos p).le]
    exact hu.norm.eventually (le_mem_nhds (half_lt_self p))
  exact ⟨lo hy.lorentz.det (h.post Mat.continuous_det.continuousAt),
    lo hy.inv_zero_neg.ne (h.post ((Mat.smoothAt_inv hy.lorentz.det).entry 0 0).continuousAt)⟩

omit [Book] in
theorem pay_sheet {g f : ℋ TenF} {a : ℋ (X 4 → Aux ℝ)} {l : ℋ ScalF}
    (hg : Pay q g) (ha : Pay q a) (hl : Pay q l) (hf : Pay q f) :
    Pay q (fun x => Sheet.mk (g x) (a x) (l x) (f x)) := by
  refine pay.mpr fun x hx => Gauge.Sym.pi ?_
  intro i
  cases i with
  | g j => exact (pay.mp hg x hx).apply j
  | a j => exact (pay.mp ha x hx).apply j
  | lam => exact pay.mp hl x hx
  | f j => exact (pay.mp hf x hx).apply j

omit [Book] in
theorem allY : Y.Sub (View.all K _) := fun _ _ => ⟨trivial, .refl⟩

variable [Ladder]

theorem seed_pay : Pay 0 seed := by
  have := Book.low
  exact pay_sheet ((LowBook.cap.restrict allY).widen (by price))
    ((Book.fir.a.restrict tubeY).widen (by norm_num))
    (View.Band.zero.congr (lam.mono Eq.symm)) (Book.fir.f.band.restrict allY)

theorem seed_fund (hx : Y.has x) : (Sheet.Funded V 2 (K.jetR4 x seed)) := by
  obtain ⟨d, t⟩ := seed_lo x
  have a := pay.mp seed_pay x hx
  have j := RJ.of_sym a
  have p : V.vec 0 (K.jetR4 x seed) := j.sym_iff.mp a
  apply (Frozen.Lift.of_sheet j d.not_negl t.not_negl).funded _ d t
  exact ⟨fun i => p _, fun i => (p _).mono (by norm_num), (p _).mono (by norm_num),
         fun i => (p _).mono (by norm_num)⟩

omit [Book] [Ladder] in
theorem vary {f g : ℋ (X 4 → Sheet ℝ)} {δ : ℝ}
    (a : Pay 0 f) (p : 0 < δ) (h : Pay (-δ) (g - f)) :
    Pay 0 g ∧ ∀ y : ℋ (X 4), Y.has y → V.vec (-δ) (K.jetR4 y g - K.jetR4 y f) := by
  have b' : Pay 0 g := ((h.grow (by price)).add a).congr (Ev.all (sub_add_cancel _ _))
  refine ⟨b', fun y hy => ?_⟩
  have j : K.RJ y (g-f) (K.jetR4 y g - K.jetR4 y f) := by
    intro i
    simp only [Pi.sub_apply, Complex.ofReal_sub]
    exact (RJ.of_sym (pay.mp b' y hy) i).sub (RJ.of_sym (pay.mp a y hy) i)
  exact j.sym_iff.mp (pay.mp h y hy)

theorem star_gap : Pay (-b) (star - seed) := by
  have := Book.low
  have g : Pay (-b) (gStar - g0) :=
    reg.renew_bd (((LowBook.budget.restrict allY).widen (by price)).cap)
      (((LowBook.gap.restrict allY).grow (by price)).bd)
  apply (pay_sheet g View.Band.zero View.Band.zero View.Band.zero).congr
  apply Ev.all; intro
  funext y i
  cases i <;> simp [star, seed, Frozen.sheet, Sheet.mk]

theorem star_pay : Pay 0 star := (vary seed_pay (by price) star_gap).1

theorem funded (hx : Y.has x) : (nominal x).Funded V 2 :=
  Near.funded (seed_fund hx) (by price) ((vary seed_pay (by price) star_gap).2 x hx)

theorem lift_star (hx : Y.has x) :
    Frozen.Lift K x frozenStar gStar (nominal x) :=
  ⟨RJ.of_sym (pay.mp star_pay x hx), (funded hx).toGood⟩

end

/-! ## The unperturbed and displaced sheet -/

def baseField [Cur] (e : LF) : X 4 → Sheet ℝ := (frozen e).sheet (metric e)
def base (e : ℋ LF) (x : ℋ (X 4)) : Sheet S := K.jetR4 x (baseField e)

namespace Target
variable [Book] [Ladder] (h : Target q e)
include h

theorem star : Pay (-(0.1*b)) (baseField e - Damp.star) := by
  have p := (h.small.restrict lfSub).widen (show z ≤ 2 by price)
  have j : Pay (-(0.1*b)) (baseField e - seed) := by
    apply (pay_sheet p.fst p.snd.fst View.Band.zero p.snd.snd).congr
    evt [lam] with l
    funext x i
    cases i <;> simp [baseField, seed, Frozen.sheet, Sheet.mk, metric, frozen, l]
  exact (j.sub (star_gap.grow (by price))).congr (Ev.all (sub_sub_sub_cancel_right _ _ _))

theorem pay_base : Pay 0 (baseField e) := (vary star_pay (by price) h.star).1

theorem gap (hx : Y.has x) : V.vec (-(0.1*b)) (base e x - nominal x) :=
  (vary star_pay (by price) h.star).2 x hx

theorem fund (hx : Y.has x) : (base e x).Funded V 2 :=
  Near.funded (funded hx) (by price) (h.gap hx)

theorem lift (hx : Y.has x) :
    Frozen.Lift K x (frozen e) (metric e) (base e x) :=
  ⟨RJ.of_sym (pay.mp h.pay_base x hx), (h.fund hx).toGood⟩

theorem lam_zero (hx : Y.has x) : (base e x).lam = 0 :=
  ((h.lift hx).jet .lam).unique .zero

omit h [Ladder] in
private theorem refine_jet {ι : Type} [Fintype ι] {a p : ℝ} {f : ℋ (X 4 → ι → ℝ)}
    (hx : Y.has x) (z : (ℋ (X 4)) → ι → S)
    (hj : ∀ y : ℋ (X 4), Y.has y → K.RJ y f (z y))
    (hp : ∀ y : ℋ (X 4), Y.has y → V.vec a (z y))
    (bd : Y.Bd p f) (le : p ≤ q) : V.vec q (z x) := by
  have coarse := pay.mpr fun y hy => (hj y hy).sym_iff.mpr (hp y hy)
  exact (hj x hx).sym_iff.mp (pay.mp ((reg.renew_bd coarse.cap bd).grow le) x hx)

theorem constraint (hx : Y.has x) : V.vec (-q) ((base e x).C D) := by
  obtain ⟨p, le, clean⟩ := h.clean
  exact refine_jet (a := 2) hx (fun y => (base e y).C D) (fun y hy => (h.lift hy).C)
    (fun y hy => by reckon [h.fund hy, slope]) clean.constraint le

theorem reduced (hx : Y.has x) : V.vec (-q) ((base e x).F D) := by
  obtain ⟨p, le, clean⟩ := h.clean
  exact refine_jet (a := 4) hx (fun y => (base e y).F D) (fun y hy => (h.lift hy).F)
    (fun y hy => by reckon [h.fund hy, slope]) clean.residual le

theorem stress (hx : Y.has x) : V.vec (-q) (base e x).f := by
  obtain ⟨p, le, clean⟩ := h.clean
  exact refine_jet (a := 4) hx (fun y => (base e y).f)
    (fun y hy i => (h.lift hy).jet (.f i))
    (fun y hy => by reckon [h.fund hy, slope]) clean.stress le

theorem z_closed (hx : Y.has x) (i j) : D i ((base e x).z j) = D j ((base e x).z i) := by
  apply sub_eq_zero.mp
  let f : ℋ VecF := Raw.z ∘ (frozen e).a
  let curl : ℋ (X 4 → Unit → ℝ) := fun y _ => pd i f y j - pd j f y i
  let t (y : ℋ (X 4)) (_ : Unit) := D i ((base e y).z j) - D j ((base e y).z i)
  have jet (y : ℋ (X 4)) (hy : Y.has y) : K.RJ y curl (t y) := by
    have a : K.RJ y f (base e y).z := fun k => (h.lift hy).jet (.a (.z k))
    intro u
    simp only [curl, Complex.ofReal_sub]
    exact (a.pd i j).sub (a.pd j i)

  have coarse (y : ℋ (X 4)) (hy : Y.has y) : V.vec 4 (t y) := by
    intro; dsimp only [t]; reckon [h.fund hy, slope]
  obtain ⟨_, _, clean⟩ := h.clean
  have van (c : ℝ) : Y.Bd c curl := by
    refine View.bd_of.mpr fun y hy => Bd.zero.congr ?_
    evt [clean.closed y hy] with g
    exact funext fun _ => (sub_eq_zero.mpr (g i j)).symm
  exact zero_of_pay fun c => refine_jet hx t jet coarse (van c) le_rfl ()

end Target

def displaced (e : ℋ LF) (x : ℋ (X 4)) (w : Ten S) : Sheet S :=
  base e x + Sheet.wave w

def actual (e : ℋ LF) (v : ℋ CTenF) (x : ℋ (X 4)) : Sheet S :=
  displaced e x (K.jetC4 x v)

def beamC [Cur] (e : LF) (v : CTenF) (x : X 4) : Four ℂ :=
  let j := beamInput e v x
  j.C ((Raw.det j.g)⁻¹ • Raw.adj j.g)

theorem displaced_zero : displaced e x 0 = base e x := by
  have eq : Sheet.wave (0 : Ten S) = 0 := funext fun i => by cases i <;> rfl
  rw [displaced, eq, add_zero]

namespace Quiet

variable (h : Quiet e v)
include h

theorem wave (hx : Y.has x) : K.CJ x v (K.jetC4 x v) :=
  CJ.of_sym (pay.mp h.small x hx)

theorem small_wave (hx : Y.has x) : V.vec (-(0.003*b)) (K.jetC4 x v) :=
  (h.wave hx).sym_iff.mp (pay.mp h.small x hx)

variable [Book] [Ladder] (t : Target q e)
include t

theorem gap (hx : Y.has x) : V.vec (-(0.003*b)) (actual e v x - nominal x) := by
  rw [actual, displaced, add_sub_right_comm]
  apply Worth.vec.add ((t.gap hx).mono (by price))
  intro i; cases i with
  | g j => exact h.small_wave hx j
  | _ => exact Worth.pay.zero

theorem fund (hx : Y.has x) : (actual e v x).Funded V 2 :=
  Near.funded (funded hx) (by price) (h.gap t hx)

omit [Epoch] [Ladder] [Book] t h in
private theorem input_add (r s : Sheet S) : (r+s).inp D = r.inp D + s.inp D := by
  funext i; cases i with
  | g => rfl
  | p i k => exact D.add i (r.g k) (s.g k)
  | q i j k =>
    exact (congrArg (D i) (D.add j (r.g k) (s.g k))).trans (D.add _ _ _)
  | data i =>
    cases i with
    | da i k => exact D.add i (r.a k) (s.a k)
    | _ => rfl

omit h in
theorem input {w : Ten S} (hx : Y.has x) (j : K.CJ x v w) :
    K.CJ x (beamInput e v) ((displaced e x w).inp D) := by
  rw [displaced, input_add]
  exact fun i => (Frozen.Lift.input_RJ (t.lift hx).jet i).add (wave_CJ j i)

theorem jet (hx : Y.has x) : K.CJ x (beamC e v) ((actual e v x).C D) :=
  (h.fund t hx).toGood.input_C (input t hx (h.wave hx))

theorem jet_F (hx : Y.has x) : K.CJ x (beamF e v) ((actual e v x).F D) :=
  (h.fund t hx).toGood.input_F (input t hx (h.wave hx))

omit h in
theorem empty (hx : Y.has x) : K.Sym 2 (-q) (beamF e 0) x := by
  have j := input (v := 0) (w := 0) t hx (fun _ => .zero)
  rw [displaced_zero] at j
  exact ((t.fund hx).toGood.input_F j).sym_iff.mpr (t.reduced hx)

theorem reduced (hx : Y.has x) : V.vec (-q) ((actual e v x).F D) := by
  have coarse : Pay 4 (beamF e v) := by
    refine pay.mpr fun y hy => (h.jet_F t hy).sym_iff.mpr ?_
    change V.vec 4 _
    reckon [h.fund t hy, slope]
  have bd : Y.Bd (-q) (beamF e v) := by
    refine View.bd_of.mpr fun y hy => ?_
    exact (((h.residual y hy).mono (neg_le_neg t.hi)).add
      (bd_iff_dom.mpr (empty t hy).val)).congr (Ev.all (sub_add_cancel _ _))
  exact (h.jet_F t hx).sym_iff.mp (pay.mp (reg.renew_bd coarse.cap bd) x hx)

theorem crude : Pay 2 (beamC e v) := by
  refine pay.mpr fun y hy => (h.jet t hy).sym_iff.mpr ?_
  change V.vec 2 _
  reckon [h.fund t hy, slope]

theorem silent_C (hx : Ev (x ∈ readPatch)) : K.Sym 2 (-q) (beamC e v) x := by
  have hy := patchY hx
  have hand : actual e v x = base e x := by
    have w : K.jetC4 x v = 0 := funext fun i =>
      zero_of_pay fun c => (h.wave hy).sym_iff.mp (h.silent x hx c) i
    rw [actual, w, displaced_zero]
  apply (h.jet t hy).sym_iff.mpr
  rw [hand]
  exact t.constraint hy

theorem damped (hx : Y.has x) :
    V.vec (-q+2) ((actual e v x).cAux D ((actual e v x).C D)) := by
  have a (i) : (actual e v x).z i = (base e x).z i := add_zero _
  have z : (actual e v x).lam = (base e x).lam := add_zero _
  have f : (actual e v x).f = (base e x).f := funext fun _ => add_zero _
  refine bianchi (h.fund t hx) ?_ (z.trans (t.lam_zero hx)) ?_ (h.reduced t hx)
  · intro; simpa only [a] using t.z_closed hx _
  · rw [f]; exact t.stress hx

theorem near {α : ℝ} (ha : Pay α (beamC e v)) (hx : Y.has x) :
    V.vec (max (-q+2) (α+4-0.003*b)) ((nominal x).cAux D ((actual e v x).C D)) :=
  near_cAux (funded hx) (by price) (h.gap t hx)
    ((h.jet t hx).sym_iff.mp (pay.mp ha x hx)) (h.damped t hx)

end Quiet

/-! ## Transfer through the real C-wave estimate -/

omit [Epoch] in
theorem correction_jet {fr : ℋ Frozen} {g h : ℋ TenF} {s : Sheet S} {t : Ten S}
    (l : Frozen.Lift K x fr g s) (j : K.RJ x h t) :
    K.RJ x (fun y => (2 * normalizer (g y)) • fr.div g h y)
      ((2 * s.r) • s.div D t) := by
  let r := K.rjRel x
  have a : K.RJ x g s.g := fun i => l.jet (.g i)
  have pd := Raw.physD.polyrel r 0 0 (fieldAt g) _ a (fieldAt (grad4 g)) _ a.pd
      (fieldAt (Raw.z ∘ fr.a)) s.z (fun i => l.jet (.a (.z i)))
  let u := fieldAt (fun y => invTen (g y))
  have c := Raw.gamma.polyrel r 0 0 u _ l.invTen _ _ pd
  have dv := Raw.div.polyrel r 0 0 0 u _ l.invTen _ _ c (fieldAt h) _ j (fieldAt (grad4 h)) _ j.pd

  have d : K.RJ x (fr.div g h) (s.div D t) := dv
  intro i
  simp only [two_mul, Pi.smul_apply, smul_eq_mul, Complex.ofReal_mul, Complex.ofReal_add]
  exact (l.r_jet.add l.r_jet).mul (d i)

theorem estimate [Book] [Ladder] {c : ℋ VecF} (hc : Y.Cap 2 c) {α : ℝ}
    (silent : ∀ y : ℋ (X 4), Ev (y ∈ readPatch) → K.Sym 2 (-q) c y)
    (ha : -q + 2 ≤ α) (h : Pay α (frozenStar.cF gStar c)) :
    Pay (α + 0.001*b + 200) c := by
  apply rough hc
  refine h.sub (pay.mpr fun y hy => ?_)
  have p : K.Sym 2 (-q) (law.ic c) y :=
    (Book.fir.ic.sym (fun z hz => (silent z (hz.mono (fun hz => hz.1))).val)).cost
      fun _ => bd_iff_dom.mp ((K.const_bd (1:ℝ)).mono (by norm_num))
  have i := RJ.of_sym p
  apply (correction_jet (lift_star hy) i).sym_iff.mpr
  have v : V.vec (-q) (K.jetR4 y (law.ic c)) := i.sym_iff.mp p
  change V.vec α _
  reckon [funded hy, slope]

namespace Parts

abbrev Pair := Bool → VecF
abbrev CVec := X 4 → Four ℂ

def join (f : Pair) : CVec :=
  fun y i => f false y i + Complex.I * f true y i

def part (g : CVec) : Pair
  | true => fun y i => (g y i).im
  | false => fun y i => (g y i).re

omit [Epoch] in
theorem both (g : CVec) : join (part g) = g := by
  funext y i; dsimp [join, part]; rw [mul_comm, Complex.re_add_im]

variable {g : ℋ CVec} {f : ℋ Pair}

omit [Epoch] in
theorem take_part (h : K.Sym 2 q g x) (p : Bool) : K.Sym 2 q (part g p) x := by
  cases p
  · exact Gauge.Sym.pi fun i => (h.apply i).clm Complex.reCLM
  · exact Gauge.Sym.pi fun i => (h.apply i).clm Complex.imCLM

omit [Epoch] in
theorem join_iff : K.Sym 2 q (join f) x ↔ ∀ p : Bool, K.Sym 2 q (f p) x := by
  constructor
  · intro h p
    have eq (c : Pair) : part (join c) p = c p := by
      cases p <;> funext y i <;> simp [join, part]
    simpa only [eq] using take_part h p
  · intro h
    exact Gauge.Sym.pi fun i =>
      (((h false).apply i).clm Complex.ofRealCLM).add
        (((h true).apply i).clm (Complex.I • Complex.ofRealCLM))

def ji : S := Jet.const (K.asc Complex.I)

omit [Epoch] in
theorem jet {j : Bool → Four S} (h : ∀ p : Bool, K.RJ x (f p) (j p)) :
    K.CJ x (join f) (j false + ji • j true) := by
  have ii : K.HasJet x (fun _ => Complex.I) ji :=
    .const (K.const_bd _).modt
  exact fun i => (h false i).add (ii.mul (h true i))

theorem transfer [Book] [Ladder] (hx : Y.has x) (h : K.Sym 2 q g x) {c : Four S}
    (hc : K.CJ x g c) {α : ℝ} (ha : V.vec α ((nominal x).cAux D c)) (p : Bool) :
    K.Sym 2 α (frozenStar.cF gStar (part g p)) x := by
  let j p := K.jetR4 x (part g p)
  have t (p) : K.RJ x (part g p) (j p) := RJ.of_sym (take_part h p)
  have a := jet t
  simp only [both] at a
  have link := jet (f := fun p => frozenStar.cF gStar (part g p))
    (j := fun p => (nominal x).cAux D (j p)) (fun p => (lift_star hx).cF (t p))
  refine (join_iff.mp (link.sym_iff.mpr ?_)) p
  have eq : c = j false + ji • j true := funext fun i => (hc i).unique (a i)
  have lin : D.Linear ((nominal x).cAux D) := (funded hx).toGood.cAux_linear D
  have k i : D i ji = 0 := Jet.diff_const ..
  rw [← lin.smul k, ← lin.add, ← eq]
  exact ha

end Parts

/-! ## Damping -/

open Parts

/-- Small constraint for each of the displaced sheets. -/
theorem muffle [Book] [Ladder] (t : Target q e) (h : Quiet e v) :
    Pay (-q+0.002*b) (beamC e v) := by
  apply Worth.bootstrap (P := fun a => Pay a (beamC e v))
    (show 0 < 0.001*b by price) ⟨2, by price [t.lo], h.crude t⟩
  intro a _ ha
  let α := max (-q+2) (a+4-0.003*b)
  have pt (p : Bool) : Pay (α+0.001*b+200) (part (beamC e v) p) := by
    have crude : Pay a (part (beamC e v) p) :=
      pay.mpr fun y hy => take_part (pay.mp ha y hy) p
    refine estimate crude.cap (fun y hy => take_part (h.silent_C t hy) p) (le_max_left _ _) ?_
    exact pay.mpr fun y hy =>
      transfer hy (pay.mp ha y hy) (h.jet t hy) (h.near t ha hy) p
  have all : Pay (α+0.001*b+200) (join (part (beamC e v))) :=
    pay.mpr fun y hy => join_iff.mpr fun p => pay.mp (pt p) y hy
  simp only [both] at all
  exact all.grow (by unfold α; price)

end

/-! ## Extracting damping at cubic order -/

open Scale ER Fifth

open DualNumber
open scoped Reckon.DualCache

abbrev Arc := K.Param .arc
abbrev Path := Arc → S

/-! ## The cleared polynomial -/

namespace Clear
open scoped ER.Tensor

variable {R : Type} [CommRing R] [Algebra ℚ R] (d : Diff (Fin 4) R)

def offset (x : Sheet R) (c : Four R) : Four R :=
  (x.inp d).C (Raw.adj x.g) + (Raw.det x.g - 1) • (x.inp d).C 0 -
    Raw.det x.g • c

theorem homogen (g u : Ten R) (p : Four (Ten R)) (a : Aux R) (t : R) :
    Raw.C g (t • u) p a + (t - 1) • Raw.C g 0 p a = t • Raw.C g u p a := by
  unfold Raw.C Raw.gSource Raw.gSourceUpper
  generalize Raw.physD g p (Raw.z a) = m
  ein_tensor [Raw.lorenz, Raw.mv, Raw.tr]

theorem eq {x : Sheet R} (h : x.Good) (c) :
    offset d x c = Raw.det x.g • (x.C d - c) := by
  have adj : Raw.adj x.g = Raw.det x.g • x.u := by
    rw [Sheet.u, smul_smul, Ring.mul_inverse_cancel _ h.det, one_smul]
  rw [offset, adj, smul_sub]
  exact congrArg (· - _) (homogen _ _ _ _ _)

variable {T : Type} [CommRing T] [Algebra ℚ T]
variable {d} {d' : Diff (Fin 4) T} {p : ℝ} {P : RateLink p d d'}

theorem link {x : Sheet R} {y : Sheet T} {c r} (h : P.Increment 0 x y)
    (hc : P.vec p c r) :
    P.vec p (offset d x c) (offset d' y r) := by
  have m {u v} (k : P.vec 0 u v) : P.vec p ((x.inp d).C u) ((y.inp d').C v) := by
    apply Raw.C.fee P p h.metric k
    · intro i j
      simpa only [zero_add] using! P.diff' i (h.metric j)
    · simpa only [zero_add] using! h.aux
  unfold offset; reckon

end Clear

/-! ## A small-window cubic model for arcs

Here an arc `x` (of jets) has a model of the form `x₀ + t³ x₃` up to
fixed precision on the window |t| ≤ K^(-3 b) (all bounds in powers).
This is easy to propagate through differential calculations.
Because the path has Plot regularity, smallness on the full disk
also bounds x₃ — without paying the window losses.
-/

private theorem plot_range {x : Path} :
    K.JPlot .arc x ↔ ∃ y, (K.velocity 0 0).rel 0 x y := velocity_domain.symm

private theorem plot_add {x y : Path} (p : K.JPlot .arc x) (q : K.JPlot .arc y) :
    K.JPlot .arc (x+y) := by
  rw [plot_range] at *
  obtain ⟨u, p⟩ := p
  obtain ⟨v, q⟩ := q
  exact ⟨_, p.add q⟩

private theorem plot_mul {x y : Path} (p : K.JPlot .arc x) (q : K.JPlot .arc y) :
    K.JPlot .arc (x*y) := by
  rw [plot_range] at *
  obtain ⟨u, p⟩ := p
  obtain ⟨v, q⟩ := q
  exact ⟨_, p.mul₀ q⟩

def cube (t : Arc) : S := Jet.const (K.asc (Complex.ofReal (t.val ^ 3)))

theorem cast_bd {r : ℋ ℝ} {a : ℝ} (h : K.Bd a r) : K.Bd a (Complex.ofReal r) :=
  h.mono_left (Ev.all (Complex.norm_real _).le)

variable [Epoch]

def Tiny (t : Arc) : Prop := K.Bd (-3*b) t.val

structure Cubic (α : ℝ) (x : Path) (z : S[ε]) : Prop where
  plot : K.JPlot .arc x
  val : V.pay α z.fst
  payload : V.pay α z.snd
  window {t : Arc} : Tiny t →
    V.pay (α - 12*b) (x t - (z.fst + cube t * z.snd))

namespace Cubic
variable {α β : ℝ} {x y : Path} {u v : S[ε]}

theorem mono (p : Cubic α x u) (le : α ≤ β) : Cubic β x u :=
  ⟨p.plot, p.val.mono le, p.payload.mono le, fun h => (p.window h).mono (by price)⟩

theorem steady {z : S} (p : V.pay α z) : Cubic α (fun _ => z) ⟨z, 0⟩ := by
  refine ⟨fun w => ?_, p, Worth.pay.zero, fun _ => ?_⟩
  · exact ⟨fun _ => _, Plot.const (z.coeff w).rep_modt, fun _ => A.asc_rep _⟩
  · simpa using Worth.pay.zero (W := V) (a := α - 12*b)

theorem add (p : Cubic α x u) (q : Cubic α y v) : Cubic α (x+y) (u+v) := by
  refine ⟨plot_add p.plot q.plot, p.val.add q.val, p.payload.add q.payload, ?_⟩
  intro t h
  simp only [Pi.add_apply, TrivSqZeroExt.fst_add, TrivSqZeroExt.snd_add, mul_add]
  rw [add_add_add_comm u.fst, add_sub_add_comm]
  exact (p.window h).add (q.window h)

theorem add_base {a b' : S} (p : V.pay α a) (q : Cubic α x ⟨0, b'⟩) :
    Cubic α (fun t => a + x t) ⟨a, b'⟩ := by
  have e : (⟨a, b'⟩ : S[ε]) = ⟨a, 0⟩ + ⟨0, b'⟩ := by ext1 <;> simp
  rw [e]; exact (steady p).add q

variable [Ladder]

theorem mul (p : Cubic α x u) (q : Cubic β y v) : Cubic (α+β) (x*y) (u*v) := by
  refine ⟨plot_mul p.plot q.plot, p.val.mul q.val, ?_, ?_⟩
  · rw [DualNumber.snd_mul]
    exact (p.val.mul q.payload).add (p.payload.mul q.val)
  · intro t h
    have c : V.pay (-9*b) (cube t) :=
      JBd.const ((cast_bd (Bd.pow h 3)).mono (by price)).asc
    let r := u.fst + cube t * u.snd
    let s := v.fst + cube t * v.snd
    have er : V.pay α r := by unfold r; reckon [p.val, p.payload]
    have es : V.pay β s := by unfold s; reckon [q.val, q.payload]
    have ey : V.pay β (y t) := by
      rw [←sub_add_cancel (y t) s]
      exact ((q.window h).mono (by price)).add es
    have dx : V.pay (α - 12*b) (x t - r) := p.window h
    have dy : V.pay (β - 12*b) (y t - s) := q.window h
    have eq : (x*y) t - ((u*v).fst + cube t * (u*v).snd) =
        (x t - r)*y t + r*(y t - s) + cube t ^ 2 * (u.snd * v.snd) := by
      rw [Pi.mul_apply, TrivSqZeroExt.fst_mul, DualNumber.snd_mul]
      dsimp only [r, s]; ring
    rw [eq]; reckon [p.payload, q.payload]

def link : RateLink 2 (D.pi (σ := Arc)) D.onDual where
  rel := Cubic
  zero' := steady Worth.pay.zero
  rat' q := steady (Worth.pay.rat _)
  add' := add
  mul' := mul
  diff' i h := by
    refine ⟨fun w => h.plot (w ++ [i]), slope h.val _, slope h.payload _, ?_⟩
    intro t ht
    have z := slope (h.window ht) i
    have c : D i (cube t) = 0 := Jet.diff_const _ _
    rw [D.sub, D.add, D.mul, c, zero_mul, zero_add] at z
    exact z.mono (by price)

private theorem extract_scalar {f : ℋ (ℝ → ℂ)} {p : ℋ ℂ}
    (plot : K.Plot .arc f)
    (full : ∀ t : ℋ ℝ, K.PlotDom .arc t → K.Bd β (f t))
    (window : ∀ t : ℋ ℝ, K.Bd (-3*b) t → K.Bd (β-9*b) (f t - t^3 • p)) :
    K.Bd β p := by
  let s : ℋ ℝ := K.val ^ (-3*b)
  have m : K.Mag (-3*b) s := K.pow_mag _
  have m3 : K.Mag (-9*b) (s^3) := by
    rw [show -9*b = (-3*b)*↑(3:ℕ) by price]
    exact m.pow 3
  let f' : ℋ (ℝ → ℂ) := fun t => f (s*t)
  have c : K.Bd (β-9*b) (K.pcoeff .arc f' 3) := by
    have err := plot.pcoeff_comp_mul (m.bd.mono (by price)) 3 (β-9*b)
    have g := m3.bd.smul (pcoeff_bd full 3)
    exact (err.add (g.mono (by price))).congr (Ev.all (sub_add_cancel ..))
  let q : ℋ ℂ := s^3 • p
  let g : ℋ (ℝ → ℂ) := fun t => t^3 • q
  have d : K.Bd (β-9*b) (K.pcoeff .arc f' 3 - K.pcoeff .arc g 3) := by
    apply pcoeff_sub_bd
    intro t h
    change K.Bd 0 t at h
    apply (window _ ((m.bd.mul h).mono (by price))).congr
    apply Ev.all
    intro; dsimp only [g, q, f']
    rw [mul_pow, mul_comm (s^3), smul_smul]
  have atom : PlotKind.arc.adm 3 := by unfold PlotKind.adm; decide
  have qbd : K.Bd (β-9*b) q := by
    apply (c.sub d).congr
    evt [K.pcoeff_mono atom q] with h
    rw [sub_sub_cancel]
    exact (h _).trans (ite_eq_left rfl)
  apply ((m3.lo.inv.smul qbd).mono (by price)).congr
  apply Ev.all
  intro
  have hs : 0 < s := Real.rpow_pos_of_pos K.pos _
  exact inv_smul_smul₀ (pow_pos hs 3).ne' _

theorem extract (h : Cubic α x u) (zero : u.fst = 0)
    (full : ∀ t, V.pay β (x t)) (le : α ≤ β + 3*b) : V.pay β u.snd := by
  intro w
  obtain ⟨f, plot, e⟩ := h.plot w
  change K.Bd _ (u.snd.coeff w).rep
  apply extract_scalar plot
  · intro t ht
    rw [←asc_bd (plot.modt ht), e ⟨t, ht⟩]
    exact full _ w
  · intro t ht
    let τ : Arc := ⟨t, ht.mono (by price)⟩
    have cf := plot.modt τ.2
    have p := (u.snd.coeff w).rep_modt
    have s := (cast_bd (ht.pow 3)).modt
    apply (asc_bd (cf.sub (s.mul p))).mp
    rw [asc_sub cf (s.mul p),
      e τ, asc_mul s p, A.asc_rep]
    have cost := h.window (t := τ) ht w
    rw [zero, zero_add, Jet.coeff_sub, cube, Jet.const_mul, Jet.coeff_smul] at cost
    exact cost.mono (by price)

end Cubic

/-! ## Applying the model to the constraint -/

variable [Ladder]

omit [Epoch] [Ladder] in
set_option backward.isDefEq.respectTransparency.types false in
theorem Clear.payload {y : Sheet S[ε]} (h : y.fst.Good) :
    Clear.offset D.onDual y (pairVar (y.fst.C D) 0) =
      pairVar 0 (Raw.det y.fst.g • y.fst.linC D y.snd) := by
  have g := Sheet.good_dual.mpr h
  have e : (Raw.det y.g).fst = Raw.det y.fst.g :=
    Raw.det.fee _ (g.fst_link D).metric
  rw [Clear.eq _ g, g.dual_C]
  funext i
  ext1 <;> simp [pairVar, e]

theorem extract_constraint {r : Sheet S} {x : Sheet Path} {w : Sheet S} {β : ℝ}
    (wide : 2 ≤ β + 3*b)
    (hr : r.Funded V 2) (hx : ∀ t, Sheet.Funded V 2 (evalPi x t))
    (g : V.vec β (r.C D)) (f : ∀ t, V.vec β (Sheet.C (evalPi x t) D))
    (model : Cubic.link.Increment 0 x (pairVar r w)) :
    V.vec β (r.linC D w) := by
  let c : Four Path := fun i _ => r.C D i
  have hc : Cubic.link.vec 2 c (pairVar (r.C D) 0) := fun i =>
    Cubic.steady (by reckon only [hr, slope])
  have p := Clear.link model hc
  have right : Clear.offset D.onDual (pairVar r w) (pairVar (r.C D) 0) =
      pairVar 0 (Raw.det r.g • r.linC D w) :=
    Clear.payload (y := pairVar r w) hr.toGood
  rw [right] at p

  intro i
  have left (t) : V.pay β (Clear.offset D.pi x c i t) := by
    have eq : Clear.offset D.pi x c i t = Clear.offset D (evalPi x t) (r.C D) i :=
      Clear.link (RateLink.vec_pi D t x).increment (RateLink.vec_pi D t c) i
    rw [eq, Clear.eq _ (hx t).toGood]
    reckon only [f t, g, hx t]
  have e : V.pay β (Raw.det r.g * r.linC D w i) :=
    (Cubic.extract (p i) rfl left wide :)
  rw [← one_mul (r.linC D w i), ←hr.toGood.det_mul, mul_comm (Raw.det r.g), mul_assoc]
  reckon only [hr, e]

/-- Path in the complex displacement dome, realizing a photon `u`
at order three, up to a carrier-scale factor K^ρ. -/
structure Prism (e : ℋ LF) (u : ℋ CTenF) (y : ℋ (X 4)) (ρ : ℝ)
    (w : ℋ (ℝ → CTenF)) : Prop where
  lower : -0.016*b ≤ ρ
  reg : K.Sym 2 (-ρ) u y
  quiet (t : ℋ ℝ) : K.Bd 0 t → Quiet e (w t)
  arc : Y.Plot .arc w
  cubic (t : ℋ ℝ) : K.Bd (-3*b) t →
    K.Sym 2 (-(12*b)) (w t - (t^3*K.val^ρ) • u) y

namespace Prism
open scoped Sat.Tactic

variable {e : ℋ LF} {u : ℋ CTenF} {y : ℋ (X 4)} {ρ : ℝ}
variable {w : ℋ (ℝ → CTenF)} (p : Prism e u y ρ w)

omit [Epoch] [Ladder] in
private theorem jet_smul {v : Ten S} (hu : K.CJ y u v) (t : Arc) :
    K.CJ y ((t.val^3*K.val^ρ) • u) (cube t • ((K.coin ρ : S) • v)) := by
  have a := HasJet.const (x := y) (cast_bd (Bd.pow t.2 3)).modt
  have b' := HasJet.const (x := y) (cast_bd (K.pow_mag ρ).bd).modt
  rw [asc_ofReal (K.pow_mag ρ).bd.modt] at b'
  simp only [← smul_smul]
  exact fun i => a.mul (b'.mul (hu i))

variable [Book]
include p

omit [Ladder] in
theorem displacement {v : Ten S} (hy : Y.has y) (u' : K.CJ y u v) (i : IdS) :
    Cubic 0 (fun t => K.jetC4 y (w t.val) i) ⟨0, K.coin ρ * v i⟩ := by
  have j (t : Arc) := (p.quiet _ t.2).wave hy
  have ds := p.arc.pds (fun t h => (p.quiet t h).small.cap) (by sati) Damp.reg
  constructor
  · exact (plot_cj (z := fun i t => K.jetC4 y (w t.val) i) j).mpr
      (fun l => ds l y hy) i
  · exact Worth.pay.zero
  · have a : V.pay ρ (K.coin ρ) := coin_bd _ _ _
    exact (a.mul (u'.sym_iff.mp p.reg i)).mono (by price)
  · intro t ht
    have r : K.CJ y (w t.val - (t.val^3*K.val^ρ) • u)
        (K.jetC4 y (w t.val) - cube t • ((K.coin ρ : S) • v)) :=
      fun k => (j t k).sub (jet_smul u' t k)
    change V.pay _ (_ - (0+_))
    rw [zero_sub, zero_add]
    exact r.sym_iff.mp (p.cubic t.val ht) i

theorem test {q : ℝ} (s : Target q e) (hy : Y.has y) :
    K.Bd (0.020*b - q) ((frozen e).linCℂ (metric e) u y) := by
  let v := K.jetC4 y u
  let x : Sheet Path := fun k t => actual e (w t.val) y k
  let W : Sheet S := (K.coin ρ : S) • Sheet.wave v
  have z : K.CJ y u v := CJ.of_sym p.reg
  have h (t : Arc) : Quiet e (w t.val) := p.quiet _ t.2
  have vp (k) : Cubic 0 (x k) (pairVar (base e y) W k) := by
    let g (t : Arc) := Sheet.wave (K.jetC4 y (w t.val)) k
    have b' : Cubic 0 g ⟨0, W k⟩ := by
      cases k with
      | g i => exact p.displacement hy z i
      | _ =>
        change Cubic 0 (fun _ => 0) ⟨0, _ * 0⟩
        rw [mul_zero]
        exact Cubic.steady Worth.pay.zero
    have paid : V.pay 0 (base e y k) :=
      (s.lift hy).jet.sym_iff.mp (pay.mp s.pay_base y hy) k
    exact Cubic.add_base paid b'

  have model : Cubic.link.Increment 0 x (pairVar (base e y) W) :=
    ⟨fun i => vp _, fun i => (vp _).mono (by norm_num),
      (vp _).mono (by norm_num), fun i => (vp _).mono (by norm_num)⟩
  have ex : V.vec (-q+0.002*b) ((base e y).linC D W) :=
    extract_constraint (by price [s.hi]) (s.fund hy) (fun t => (h t).fund s hy)
      ((s.constraint hy).mono (by price))
      (fun t => by
        change V.vec _ ((actual e (w t.val) y).C D)
        exact ((h t).jet s hy).sym_iff.mp (pay.mp (muffle s (h t)) y hy))
      model
  let coins : V.Coins D := K.jetCoins 2
  have lin : D.Linear ((base e y).linC D) := (s.fund hy).toGood.linC_linear D
  apply bd_iff_dom.mpr
  refine (((s.lift hy).linCℂ z).sym_iff (d := 2)).mpr ?_ |>.val
  change V.vec _ ((base e y).linC D (coins.t ρ • _)) at ex
  rw [lin.smul (fun i => coins.diff i ρ)] at ex
  exact fun i => (coins.cancel (a := ρ)).mp ((ex i).mono (by price [p.lower]))

end Prism

end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.Damp
