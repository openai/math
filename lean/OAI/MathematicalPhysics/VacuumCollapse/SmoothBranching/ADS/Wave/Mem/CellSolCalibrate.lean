module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.LatticeBeamAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.Mem.CellSolRails
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.Mem.Payload
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.Mem.Weft
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.Mem.PrincipalLeadingWeb

/-!
# Calibration of the interaction currents

Reflecting proof (ADS hcell). Identities for beat testing and
the principal beat calibration. We have to match two leading
formulas in different amplitude variables: frequency variation
in normalized coordinates versus in physical coordinates.
Also the leading and exact roles in the expression of the
flat-minus-through part of the interaction currents.
Verification of the regularity hypotheses along paths, including
amplitude estimates via regular functions of the variables of one
transverse slice. Altogether we verify the premises of
`VolleyTheory` and hence obtain the interaction estimates along
the tour (`Tour.rally`).
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.Mem

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section
open scoped RealArith

section
open ZoomCalc Pack

/-! ## Beat testing -/

section
variable [Zoom]

/-- Remove the longitude mean. -/
def rebase : (K → K) →ₗ[K] (K → K) where
  toFun f ψ := f ψ - integralZ circleZ f
  map_add' f g := by
    funext ψ
    rw [Pi.add_apply, Pi.add_apply]
    have : integralZ circleZ (f + g) = _ := integralZ_add circleZ f g
    rw [this, add_sub_add_comm]
  map_smul' c f := by
    funext ψ
    have : integralZ circleZ (c • f) = _ := integralZ_smul circleZ c f
    rw [this, RingHom.id_apply, Pi.smul_apply, Pi.smul_apply, smul_sub]

theorem rebase_apply (f : K → K) (ψ) :
    rebase f ψ = f ψ - integralZ circleZ f := rfl

theorem rebase_mean (f : K → K) : integralZ circleZ (rebase f) = 0 := by
  show ∫ᶻ ψ, f ψ - integralZ circleZ f ∂circleZ = 0
  rw [integralZ_sub, integralZ_const]
  simp

theorem Ribbon.rebase {p} {f : K → K} (h : Ribbon p f) : Ribbon p (rebase f) :=
  h.sub (.const _)

theorem tap_rebase {h : K → K} (hm : integralZ circleZ h = 0) (f) :
    tap h (rebase f) = tap h f := by
  simp only [tap_apply, rebase_apply, mul_sub, integralZ_sub, integralZ_mul_const,
    hm, zero_mul, sub_zero]

def pulse (ℓ : K) (A Z : Pattern KC) (ψ : K) :=
  -2 / ℓ ^ 2 * saw (fun t => (kip2 (A t) (Z t)).im) ψ

section
variable [RibbonTheory] {p : ℝ} {A Z : Pattern KC}
  (hip : Ribbon p (fun t => (kip2 (A t) (Z t)).im)) (ℓ : K)
include hip

theorem pulse_ribbon : Ribbon p (pulse ℓ A Z) :=
  (Ribbon.const _).mul (RibbonTheory.saw_ribbon hip)

theorem pulse_mean : integralZ circleZ (pulse ℓ A Z) = 0 := by
  unfold pulse
  rw [integralZ_const_mul, RibbonTheory.mean_saw hip, mul_zero]

theorem pulse_test {q} {h : K → K} (hh : Ribbon q h) :
    tap h (pulse ℓ A Z) = 2 * (Zone.circleIP (Zone.twist ℓ h A) Z).re := by
  let g ψ := (kip2 (A ψ) (Z ψ)).im
  calc
    _ = -(2 / ℓ ^ 2) * ∫ᶻ ψ, h ψ * saw g ψ ∂circleZ := by
      rw [tap_apply, ← integralZ_const_mul]
      congr 1
      funext
      unfold pulse
      rw [neg_div, mul_left_comm]
    _ = (2 / ℓ ^ 2) * ∫ᶻ ψ, saw h ψ * g ψ ∂circleZ := by
      have k : Ribbon p g := hip
      rw [RibbonTheory.saw_antisymm hh k, mul_neg, neg_mul]
    _ = _ := by
      rw [Zone.circleIP, re_integralZ, ← integralZ_const_mul, ← integralZ_const_mul]
      congr 1
      funext ψ
      rw [Zone.twist, kip2_real_left, kip2_I_left, KC.smul_re, KC.mul_re]
      simp [g]
      ring
end
end

/-! ## Leading recipe -/

variable [Request] [Design] [Block] [Loom]

def kick (f : K → K) (A : Pattern KC) : Pattern KC := fun ψ => freqTest (f ψ) (A ψ)

def crossTerm (f : K → K) (A Z : Pattern KC) (ψ) :=
  2 * (kip2 (kick f A ψ) (Z ψ)).re

/-- Leading recipe at a target leaf. -/
structure Recipe where
  s : Menu
  lam : K
  x : Vars
  a : Bowl
  A : Pattern KC

namespace Recipe

open Classical

variable (r : Recipe)

/-- Amplitude in normalized coordinates. -/
def N := r.a.std r.A

def val (ψ) := r.s.gift r.lam r.x r.a ψ (r.N ψ)
def valD (ψ) := r.s.giftD r.lam r.x r.a ψ (r.N ψ)

/-- Principal physical current. -/
def out := r.a.phys (fun ψ => r.a.f ψ • r.val ψ)

/-- Contribution to cadence. -/
def tick (ψ) := (kip2 (r.N ψ) (r.valD ψ)).re / r.a.f ψ

/-- Principal beat. Must combine with the cross term to recover the cadence. -/
def beat := rebase fun ψ => (r.tick ψ - crossTerm r.a.f r.A r.out ψ) / r.a.β

/-- Response to a physical test. -/
def debt (v) := Zone.circleIP (r.a.std v) r.val

def paid (v) (i j) :=
  netEntry r.s.ell r.a (r.s.bowl r.x i j) r.N (r.x.bright i j)
    (r.a.std v) (r.x.bright i j)

theorem debt_eq (v) :
    r.debt v = ∑ i ∈ Finset.univ.filter r.s.Active, ∑ j,
      carWeight r.lam i • r.paid v i j := by
  simp only [debt, Zone.circleIP, val, Menu.gift, kip2_sum_right, kip2_real_right,
    integralZ_sum, integralZ_smul, paid, netEntry]

def toll (df : K → K) (i j) :=
  ∫ᶻ ψ, df ψ / r.a.f ψ *
    (kip2 (r.N ψ) (dNetRate r.a (r.s.bowl r.x i j)
      (r.x.bright i j) (r.x.bright i j) ψ (r.N ψ))).re ∂circleZ

omit [Loom] in
private theorem lin (f : K → K) (c : K) (g : K → K) :
    (∫ᶻ ψ, f ψ * (c * g ψ) ∂circleZ) = c * ∫ᶻ ψ, f ψ * g ψ ∂circleZ := by
  rw [← integralZ_const_mul]
  simp only [mul_left_comm c]

theorem tick_eq (df) :
    tap df r.tick = ∑ i ∈ Finset.univ.filter r.s.Active, ∑ j,
      carWeight r.lam i * r.toll df i j := by
  calc
    _ = ∫ᶻ ψ, df ψ / r.a.f ψ * (kip2 (r.N ψ) (r.valD ψ)).re ∂circleZ := by
      rw [tap_apply]; congr 1; funext; unfold tick; ring
    _ = _ := by
      simp only [valD, Menu.giftD, kip2_sum_right, kip2_real_right, KC.re_sum,
        KC.smul_re, Finset.mul_sum, integralZ_sum, lin, toll]

/-- Wind the target frequency. -/
def wind (h : K → K) : Recipe :=
  { r with a := { r.a with f := fun ψ => (r.a.β * r.a.f ψ + h ψ) / r.a.β } }

def df (h : K → K) (ψ) := h ψ / r.a.β

def crosser (h : K → K) : Pattern KC :=
  fun ψ => r.df h ψ • kick r.a.f r.A ψ

structure Legal (p : ℝ) : Prop where
  bowl : r.a.Serving
  target : Laced p r.A
  source {i} : r.s.Active i → ∀ j,
    (r.s.bowl r.x i j).Serving ∧ Laced p (r.x.bright i j)

namespace Legal

variable [LeadingTheory] {r} {p : ℝ} (hr : r.Legal p)
  {h : K → K} (hl : Lifts h) (hp : PeriodicAngle h)
include hr hl hp

theorem paid_diff {i} (hi : r.s.Active i) (j) :
    HasDifZ (fun t : K => ((r.wind (t • h)).paid r.A i j).re) 0 1
      (r.toll (r.df h) i j - 2 * (r.paid (r.crosser h) i j).re) :=
  hasDifZ_line_iff.mpr
    (test_netEntry hr.bowl (hr.source hi j).1 hr.target (hr.source hi j).2 r.s.ell h hl hp)

theorem debt_diff :
    HasDifZ (fun t : K => ((r.wind (t • h)).debt r.A).re) 0 1
      (tap (r.df h) r.tick - 2 * (r.debt (r.crosser h)).re) := by
  simp only [debt_eq, tick_eq, KC.re_sum, KC.smul_re, Finset.mul_sum, ← Finset.sum_sub_distrib]
  simp only [show ∀ v, (r.wind v).s = r.s from fun _ => rfl,
    show ∀ v, (r.wind v).lam = r.lam from fun _ => rfl]
  apply HasDifZ.sum
  intro i hi
  apply HasDifZ.sum
  intro j _
  rw [mul_left_comm 2, ← mul_sub]
  exact (hr.paid_diff hl hp (Finset.mem_filter.mp hi).2 j).const_smul _

theorem test (hm : integralZ circleZ h = 0)
    (dual : Zone.circleIP (r.crosser h) r.out = r.debt (r.crosser h)) :
    HasDifZ (fun t : K => ((r.wind (t • h)).debt r.A).re) 0 1 (tap h r.beat) := by
  have e : tap h r.beat = tap (r.df h) r.tick - 2 * (r.debt (r.crosser h)).re := by
    rw [beat, tap_rebase hm, ← dual, Zone.circleIP, re_integralZ,
      tap_apply, tap_apply, ← integralZ_const_mul, ← integralZ_sub]
    congr 1
    funext ψ
    rw [crosser, kip2_real_left, KC.smul_re, df, crossTerm]
    ring
  rw [e]
  exact hr.debt_diff hl hp

end Legal
end Recipe

/-! ## Currents on tour -/

namespace Tour

variable (T : Tour)

def order (t : K) (a : Bowl) (u : Pattern KC) : Recipe :=
  ⟨(T.s t).toMenu, T.lam t, T.x t, a, u⟩

def recipe (P : Rail) (j) (t) :=
  T.order t (P.bowl j t) (P.U j t)

variable [Through]

/-- Exact flat minus through contribution. -/
def af (t) := Zone.flow (T.lam t) (T.X t)

/-- Same, in packet coordinates. -/
def afRaw (P : Rail) (j) (t) :=
  (P.d t).raw T.ℓ j (T.af t P.w)

def slot (P : Rail) : Zone.Lane where
  p := P.p
  q := P.p - T.M.r
  s := P.p + T.M.r - 2 * P.e
  L := P.L
  U := P.U
  g := P.g
  common := P.common
  Z := T.afRaw P
  Z₀ j t := (T.recipe P j t).out
  B j t := pulse T.ℓ (P.U j t) (T.afRaw P j t)
  B₀ j t := (T.recipe P j t).beat

def zone : Zone :=
  ⟨T.belt, T.S, T.cast, T.stars, fun w => T.slot (T.pick w), T.lam, T.X⟩

variable {T} {P : Rail} {t : K}

theorem On.lane (h : T.On P) : T.zone.lane P.w = T.slot P :=
  congrArg T.slot h.pick

/-! ## Widths and fields -/

section
variable [CoverTheory] (T)

theorem housed (ht : t ∈ delta) : (T.roof t).Housed false T.p := by
  have h : (T.roof t).Housed false T.M.r := (T.view ht).deck.housed (by simp)
  exact ⟨⟨h.tier.1.trans T.width.1, by price [T.width]⟩, h.firm, h.drop.mono T.width.1⟩

theorem cased (ht : t ∈ T.S.samples) : (T.X t).Cased :=
  (T.fits ht).cased (T.housed (T.S.samples_subset ht))

theorem wide (ht : t ∈ delta) (hn : T.lam t ≠ 0) : (T.roof t).Fits T.p :=
  ((T.view ht).fits T.p).mpr ⟨T.width.1, fun _ => ((T.permit ht).2 hn).2⟩
end

def ρ (T : Tour) (t) := budρ (T.lam t) (T.X t)
def shadow (T : Tour) (t) := Through.val 0 (T.ρ t)

section
variable [CoverTheory] [SingleTheory] (T)
open SingleTheory

theorem even_ρ (ht : t ∈ T.S.samples) : EvenZ T.p (T.ρ t) :=
  (moments.fits (T.housed (T.S.samples_subset ht)) (T.wide (T.S.samples_subset ht))
    (T.fits ht)).first

theorem bend_fits (ht : t ∈ delta) {f : KS2 → K} (hf : EvenZ T.p f)
    {Y} (hy : T.Fits t Y) :
    T.Fits t (fun w => mADens (fun n => (f n : KC)) (Y w)) := by
  rw [← bends.scalar]
  exact bends.fits (T.housed ht) (Trio.good_scalar hf) hy

variable [ThroughTheory]

theorem even_shadow (ht : t ∈ T.S.samples) : EvenZ T.p (T.shadow t) :=
  (ThroughTheory.smooth_val.good _).evenZ (by rarith [T.good.ledger, T.width.1])
    (T.even_ρ ht).reg

variable [FitTheory]

theorem af_fits (ht : t ∈ T.S.samples) : T.Fits t (T.af t) := by
  have d := T.S.samples_subset ht
  exact (afG.fits (T.housed d) (T.wide d) (T.fits ht)).sub
    (T.bend_fits d (T.even_shadow ht) (T.fits ht))

variable [Echo.Rays.RowSeparation] [Kinematics] {T}

theorem On.cloth_afRaw (h : T.On P) (ht : t ∈ T.S.samples) (j) :
    P.Cloth T.M.r (T.afRaw P j t) :=
  (h.ready ht).raw (h.tube ht (T.af_fits ht)) j

end

/-! ## Leading matching -/

open Classical

omit [Through] in
theorem carWeight_eq (lam : K) (i : Clr) :
    lam ^ satDeg (Stem.car i) = carWeight lam i := by
  by_cases h : i = 0
  · have no : ¬ IntK (1 / 2) := by
      intro e
      have := IntK.zero.add_one_le e (by norm_num)
      norm_num at this
    subst i
    rw [satDeg, Stem.car, Pi.single_eq_same, ite_eq_right one_ne_zero, ite_eq_right no,
      pow_one, carWeight, ite_eq_left rfl]
  · simp [satDeg, Stem.car, carWeight, h]

omit [Through] [Loom] in
theorem bill_eq (ℓ : K) (a b : Wing) :
    Zone.bill ℓ ⟨a, b⟩ =
      netEntry ℓ a.bowl b.bowl (a.bowl.std a.u) (b.bowl.std b.u)
        (a.bowl.std a.v) (b.bowl.std b.v) := by
  simp only [Zone.bill, Fold.table, netEntry, netRate, flatEntry, thruEntry,
    kip2_sub_right, integralZ_sub]

theorem On.wing_bowl (h : T.On P) (ht : t ∈ delta) (j v) :
    ((T.slot P).wing j t v).bowl = P.bowl j t :=
  Bowl.ext rfl rfl (funext fun _ => mul_div_cancel_left₀ _ (h.valid ht).radius.ne_zero)

open scoped ComplexConjugate

/-- Normalized amplitudes of the sources. -/
def Source (T : Tour) (t : K) : Prop :=
  ∀ i, T.Active i → ∀ j,
    let P := T.car i
    ∃ c : K → KC, (∀ x, conj (c x) * c x = 1) ∧
      (T.recipe P j t).N = fun ψ => c ψ • (T.x t).bright i j ψ

namespace Source

variable [LeadingTheory] (hs : T.Source t) (ht : t ∈ delta)
include hs ht

theorem bill (a : Wing) {i} (hi : T.Active i) (j) :
    let x := T.zone.lane (Stem.car i)
    Zone.bill T.ℓ ⟨a, x.wing j t (x.U j t)⟩ =
      (T.order t a.bowl a.u).paid a.v i j := by
  obtain ⟨c, hc, e⟩ := hs i hi j
  have h := On.car hi
  have l : T.zone.lane (Stem.car i) = _ := h.lane
  dsimp only
  rw [l, bill_eq, h.wing_bowl ht, ← T.ell_eq ht]
  let r := T.order t a.bowl a.u
  show netEntry _ _ _ _ (T.recipe (T.car i) j t).N _ (T.recipe (T.car i) j t).N =
    r.paid a.v i j
  rw [e, Recipe.paid]
  unfold netEntry
  congr 1
  funext ψ
  rw [(netRateLaw _).tint _ _ _ _ _ _ _ hc]
  rfl

theorem due (a : Wing) :
    T.zone.due t a = (T.order t a.bowl a.u).debt a.v := by
  rw [Zone.due, Recipe.debt_eq]
  have st : T.zone.stars = T.active.image Stem.car := rfl
  have ac : Finset.univ.filter (T.order t a.bowl a.u).s.Active = T.active := by
    ext
    rw [Finset.mem_filter, T.mem_active, and_iff_right (Finset.mem_univ _)]
    exact T.active_iff ht
  rw [st, Finset.sum_image car_inj.injOn, ac]
  refine Finset.sum_congr rfl (fun i hi => ?_)
  rw [carWeight_eq, Finset.smul_sum]
  exact Finset.sum_congr rfl (fun j _ => congrArg
    (carWeight (T.lam t) i • ·) (hs.bill ht a (T.mem_active.mp hi) j))

theorem due_slot (h : T.On P) (j v) :
    T.zone.due t ((T.slot P).wing j t v) = (T.recipe P j t).debt v := by
  rw [hs.due ht, h.wing_bowl ht]
  rfl

theorem due_wind (P : Rail) (j h) :
    T.zone.due t (((T.slot P).wing j t (P.U j t)).windBy h) =
      ((T.recipe P j t).wind h).debt (P.U j t) :=
  hs.due ht _

end Source

/-! ## Calibration criterion -/

/-- Remaining amplitude geometry. -/
structure Boost (T : Tour) : Prop where
  arc {P : Rail} : T.On P → ∀ j, Arc (P.U j)
  stroll {i} {t : K} : T.Active i → t ∈ delta → ∀ j, Stroll (-T.cost) ((T.car i).U j t)
  mirror {i} {t : K} : T.Active i → t ∈ delta →
    ∃ v, T.belt.Web v ∧ Price 0 v ∧
      (∃ s : KC, (s = 1 ∨ s = -1) ∧ ∀ ψ y, v ψ (-y) = s * v ψ y) ∧
      (∀ j, ∃ s : KC, (s = 1 ∨ s = -1) ∧
        Price (T.M.D - 1.5 * T.M.H) ((T.car i).U j t - s • v))

/-- Regularity at a slot. -/
structure Primed (T : Tour) (P : Rail) (j : Fin 2) (t : K) : Prop where
  ip {u} : P.Cloth T.M.r u → Ribbon P.p (fun ψ => (kip2 (P.U j t ψ) (u ψ)).im)
  legal : ∃ p, (T.recipe P j t).Legal p
  out : P.Cloth T.M.r (T.recipe P j t).out
  dual {u} : P.Cloth T.M.r u →
    Zone.circleIP u (T.recipe P j t).out = (T.recipe P j t).debt u
  beat : P.w ∈ T.stars → Ribbon P.p (T.recipe P j t).beat
  crosser : P.w ∈ T.stars → ∀ {h}, Ribbon P.p h → P.Cloth T.M.r ((T.recipe P j t).crosser h)

def SetUp (T : Tour) (t : K) : Prop :=
  T.Source t ∧ ∀ P, T.On P → ∀ j, T.Primed P j t

variable [CoverTheory] [Echo.Rays.RowSeparation]

section
variable [ThroughTheory] [FitTheory] [SingleTheory] [LeadingTheory]
  [Kinematics] [RibbonTheory]

theorem SetUp.shot (hs : T.SetUp t) (ht : t ∈ T.S.samples) : T.zone.Shot t := by
  have d := T.S.samples_subset ht
  refine ⟨T.cased ht, fun h => T.off ht h, ?_, ?_, ?_⟩
  · intro w hw
    obtain ⟨P, h, rfl⟩ := cast_iff.mp hw
    rw [h.lane]
    exact h.wave d
  · intro w hw j
    obtain ⟨P, h, rfl⟩ := cast_iff.mp hw
    rw [h.lane]
    have k := hs.2 P h j
    refine ⟨h.cloth_afRaw ht j, k.out, fun {v} hv => ⟨?_, ?_⟩⟩
    · exact ((h.ready ht).nip_one (h.tube ht (T.af_fits ht)) j hv).symm
    · rw [hs.1.due_slot d h]
      exact k.dual hv
  · intro w hw j
    obtain ⟨P, h, rfl⟩ := cast_iff.mp (cast_stars hw)
    rw [h.lane]
    have k := hs.2 P h j
    have ip := k.ip (h.cloth_afRaw ht j)
    refine ⟨pulse_ribbon ip _, k.beat hw, ?_, ?_⟩
    · exact (integralZ_sub ..).trans
        (sub_eq_zero.mpr ((pulse_mean ip _).trans (rebase_mean _).symm))
    · intro g hg hm
      refine ⟨pulse_test ip _ hg, ?_⟩
      show HasDifZ (fun c =>
        (T.zone.due t (((T.slot P).wing j t (P.U j t)).windBy (c • g))).re) 0 1 _
      simp only [hs.1.due_wind d]
      obtain ⟨_, legal⟩ := k.legal
      exact legal.test hg.lifts hg.periodic hm (k.dual (k.crosser hw hg))
end

variable [ArcTheory] [RibbonTheory]

theorem Boost.orbit (hb : T.Boost) (h : T.On P) :
    Zone.Orbit T.belt T.S (P.w ∈ T.stars) (T.slot P) where
  widths := by
    dsimp only [belt, slot]
    price [T.costs, h.width]
  g := h.glides
  arc_U := hb.arc h
  web := h.cloth
  price := h.price_U
  stroll hw ht := by
    obtain ⟨i, hi, rfl⟩ := h.star hw
    exact hb.stroll hi ht
  common := h.glides_common
  delta_g ht j := ⟨(h.split_price ht j).mono (by price [T.good.ledger]), h.split_mean ht j⟩
  fuse ht j := (h.stamp_split ht j).mono (show P.p ≤ T.M.r + T.cost by rarith [h.width, T.costs])
  arc_fuse := h.arc_stamp_split
  mirror hw ht := by
    obtain ⟨i, hi, rfl⟩ := h.star hw
    exact hb.mirror hi ht

theorem Boost.map (hb : T.Boost) : T.zone.Map where
  stars := cast_stars
  short hw := hw.1.1.1
  orbit hw := by
    obtain ⟨P, h, rfl⟩ := cast_iff.mp hw
    rw [h.lane]
    exact hb.orbit h
  steer := by
    by_cases hs : T.Sailing
    · right
      intro w hw t ht
      obtain ⟨P, h, rfl⟩ := cast_iff.mp hw
      rw [h.lane]
      intro j
      refine ⟨sub_eq_zero.mp (h.split_zero hs ht j), fun ψ => ?_⟩
      have e := hs.steady h ht j ψ
      exact ⟨congrArg ((P.L t).β * ·) e.1, e.2⟩
    · left
      intro w hw
      obtain ⟨P, h, rfl⟩ := cast_iff.mp hw
      rw [h.lane]
      exact fun _ => h.stationary hs
  pair hu hv := by
    obtain ⟨P, h, rfl⟩ := cast_iff.mp hu
    obtain ⟨Q, k, rfl⟩ := cast_iff.mp hv
    rw [h.lane, k.lane]
    exact fun _ => h.pair k
  gap hu hv ne := by
    obtain ⟨P, h, rfl⟩ := cast_iff.mp hu
    obtain ⟨Q, k, rfl⟩ := cast_iff.mp hv
    rw [h.lane, k.lane]
    dsimp only [slot, Rail.common]
    intro t ht ψ
    rw [Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul,
      mul_div_cancel_left₀ _ (h.valid ht).radius.ne_zero,
      mul_div_cancel_left₀ _ (k.valid ht).radius.ne_zero]
    exact (h.gap ht k ne ψ).mono T.belt.margin.nonneg
  balance hu hv hw ha eq ne := by
    obtain ⟨P, h, rfl⟩ := cast_iff.mp hu
    obtain ⟨Q, k, rfl⟩ := cast_iff.mp hv
    obtain ⟨R, m, rfl⟩ := cast_iff.mp hw
    obtain ⟨S, n, rfl⟩ := cast_iff.mp ha
    rw [h.lane, k.lane, m.lane, n.lane]
    dsimp only [slot]
    rcases h.line_balance k m n eq ne with ⟨y, z, a⟩ | ⟨y, z, a⟩
    · left
      intro t ht
      have u := (k.agree h ht).mpr y
      have v := (m.agree h ht).mpr z
      have w := (n.agree h ht).mpr a
      exact ⟨u, v, w, h.balance k m n eq ht u v w⟩
    · exact .inr ⟨y, z, fun _ ht => (h.agree k ht).not.mpr a⟩

variable [ThroughTheory] [FitTheory] [SingleTheory] [LeadingTheory] [Kinematics]

theorem play_of (hb : T.Boost) (hs : ∀ t ∈ T.S.samples, T.SetUp t) :
    T.zone.Play :=
  ⟨hb.map, ⟨T.arc_lam, fun _ ht => (T.permit ht).1.price⟩, fun ht => (hs _ ht).shot ht⟩

end Tour
end

section
open ZoomCalc Pack

/-! ## Regularity of leading currents -/

theorem Ribbon.sqrt_exact [Zoom] [ElemTheory] {p q : ℝ} {f : K → K} (h : Ribbon p f)
    (he : ∀ ψ, ExactPrice q (f ψ)) : Ribbon p (fun ψ => K.sqrt (f ψ)) where
  periodic ψ _ hk := congrArg _ (h.periodic ψ hk)
  lifts := h.lifts.sqrt
  hol ψ _ a ha := (h.hol ψ a ha).sqrt (he _).low (fun _ _ => (he _).price.sub (he _).price)

/-- Regularity in the symmetric band. -/
abbrev Rail.Net [Request] [Design] [Block] [Loom] (P : Rail) :=
  Web (A := KC) P.p (P.p - P.e) (P.p - P.e)

variable [Request] [Design] [Block] [Loom]
  [Through] [CoverTheory] [ArcTheory] [ElemTheory] [Echo.Rays.RowSeparation]

namespace Tour

variable {T : Tour} {P : Rail} {i : Clr} {t : K}

omit [Echo.Rays.RowSeparation] [ArcTheory] in
theorem bright (hi : T.Active i) (ht : t ∈ delta) (j) :
    (T.car i).Net ((T.x t).bright i j) :=
  (((T.view ht).shape.m i).ribbon j |>.sqrt_exact
    (fun ψ => ((T.view ht).mass ((T.active_iff ht).mpr hi) j ψ).2)).smul_web
    (((T.view ht).shape.u i).web j)

namespace On

variable (h : T.On P) (ht : t ∈ delta)
include h ht

omit [Echo.Rays.RowSeparation] [Through] [CoverTheory] [ElemTheory] in
theorem ribbon_f (j) : Ribbon P.p (P.bowl j t).f := (h.skims_f j).ribbon ht

omit [ElemTheory] in
theorem serving (j) : (P.bowl j t).Serving :=
  ⟨(h.valid ht).radius.ne_zero, fun ψ => (h.freq ht j ψ).1,
    (h.ribbon_f ht j).lifts, (h.ribbon_f ht j).periodic⟩

theorem legal (j) : (T.recipe P j t).Legal T.cost := by
  refine ⟨h.serving ht j, ?_, fun {i} hi k => ?_⟩
  · have a := h.cloth ht j
    exact ⟨a.periodic, a.lifts, fun ψ => (a.band ψ).mono
      (by rarith [h.width, T.costs]) (by rarith [h.width, T.costs])⟩
  · have hi' := (T.active_iff ht).mp hi
    have a := bright hi' ht k
    have d : (T.car i).p - (T.car i).e ≤ T.cost := by rarith [(On.car hi').width, T.costs]
    exact ⟨(On.car hi').serving ht k, a.periodic, a.lifts, fun ψ => (a.band ψ).mono d d⟩

variable (j : Fin 2)
local notation "a" => P.bowl j t

omit [ElemTheory] [ArcTheory] in
theorem arg_price (ψ) : 0 < |(a).β| * (a).f ψ ∧
    ExactPrice (2 * T.M.r - 2 * P.e) (|(a).β| * (a).f ψ) := by
  have b : ExactPrice 0 |(a).β| := (h.valid ht).radius.abs
  exact ⟨mul_pos (lt_of_le_of_ne (abs_nonneg _) (Ne.symm b.ne_zero)) (h.freq ht j ψ).1,
    by rw [← zero_add (2 * _ - 2 * _)]
       exact b.mul (h.freq ht j ψ).2⟩

omit [ElemTheory] [ArcTheory] in
theorem scale_price (ψ) :
    0 < (a).D ψ ∧ ExactPrice (T.M.r - P.e) ((a).D ψ) := by
  obtain ⟨pos, pr⟩ := h.arg_price ht j ψ
  rw [show T.M.r - P.e = (2 * T.M.r - 2 * P.e) / 2 by ring]
  exact ⟨K.sqrt_pos.mpr pos, pr.sqrt pos.le⟩

omit [ElemTheory] [ArcTheory] in
theorem width_price (ψ) :
    ExactPrice (P.e - T.M.r) ((a).width ψ) := by
  rw [show P.e - T.M.r = 0 - (T.M.r - P.e) by ring]
  exact (h.valid ht).radius.abs.div (h.scale_price ht j ψ).2

theorem scale_ribbon : Ribbon P.p (a).D :=
  ((Ribbon.const _).mul (h.ribbon_f ht j)).sqrt_exact (fun ψ => (h.arg_price ht j ψ).2)

omit [ElemTheory] [Through] [CoverTheory] [Echo.Rays.RowSeparation] in
theorem swing {ψ x} (d : High P.p (x - ψ)) :
    Price (P.p + T.gentle) ((a).f x - (a).f ψ) := by
  have k := (h.ribbon_f ht j).hol ψ
  refine k.price_sub_disc_of_dir (fun z hz => ?_) (mem_disc.mpr d) mem_disc_self
  rw [(k.at_disc hz).difZ_eq_smul]
  exact d.price.smul (((h.skims_f j).slow ht).price z)

omit [ElemTheory] in
theorem width_delta {ψ x} (d : High P.p (x - ψ)) :
    High T.cost ((a).width x / (a).width ψ - 1) := by
  obtain ⟨px, lx⟩ := h.scale_price ht j x
  obtain ⟨py, _⟩ := h.scale_price ht j ψ
  have sq y : ((a).D y) ^ 2 = |(a).β| * (a).f y := K.sq_sqrt (h.arg_price ht j y).1.le
  have low : Low (T.M.r - P.e) ((a).D ψ + (a).D x) := lx.low.of_abs_le (by
    rw [abs_of_pos px, abs_of_pos (add_pos py px)]
    exact le_add_of_nonneg_left py.le)
  have b : ExactPrice 0 |(a).β| := (h.valid ht).radius.abs
  have e : (a).width x / (a).width ψ - 1 =
      |(a).β| * (-((a).f x - (a).f ψ)) / ((a).D ψ + (a).D x) / (a).D x := by
    unfold Bowl.width
    field_simp [b.ne_zero, px.ne', py.ne', low.ne_zero]
    linear_combination sq ψ - sq x
  rw [e]
  exact (((b.price.mul (h.swing ht j d).neg).div low).div lx.low).high
    (by rarith [T.good.ledger, h.width, T.costs])

omit [ElemTheory] [Through] [CoverTheory] [ArcTheory] [Echo.Rays.RowSeparation] in
theorem widen (hn : carWeight (T.lam t) i ≠ 0) : (T.car i).p ≤ P.p := by
  suffices (T.v 0).pc i ≤ T.p from this.trans h.width.2.2.2
  unfold Venue.pc Venue.pw
  split
  · exact le_rfl
  · next hi =>
      obtain rfl := car_support hi
      rw [carWeight, ite_eq_left rfl] at hn
      exact max_le le_rfl (((T.permit ht).2 hn).2)

omit [ElemTheory] in
theorem bowl_fit : (a).Fit P.p T.M.r P.e where
  width := h.width.2.1
  beta := (h.valid ht).radius
  freq := h.freq ht j
  ribbon := h.ribbon_f ht j
  osc d := (h.swing ht j d).high (by rarith [T.good.ledger, h.width, T.costs])

theorem width_ribbon : Ribbon P.p (a).width := by
  unfold Bowl.width
  simp only [div_eq_mul_inv]
  exact (Ribbon.const _).mul
    ((h.scale_ribbon ht j).inv_of_exact (fun ψ => (h.scale_price ht j ψ).2))

theorem net_rate {L} (g : Weaves L) {Q : Rail} (k : T.On Q) (n : Fin 2)
    (w : Q.p ≤ P.p) {u v} (hu : P.Net u) (hv : Q.Net v) :
    P.Net (fun ψ => L (a) (Q.bowl n t) v v ψ (u ψ)) := by
  have cost : 2 * (Q.p - Q.e) ≤ T.cost := by rarith [k.width, T.costs]
  have x := hv.mono w le_rfl le_rfl
  exact g (h.serving ht j) (k.serving ht n) (sub_nonneg.mpr k.width.2.1)
    (sub_nonneg.mpr h.width.2.1) (fun ψ y =>
      ((h.width_price ht j ψ).div (k.width_price ht n y)).price.mono (by rarith [w]))
    (h.width_ribbon ht j) ((k.width_ribbon ht n).mono w)
    (fun _ _ d => (h.width_delta ht j d).mono cost)
    (fun _ _ d => (k.width_delta ht n (d.mono w)).mono cost)
    x x hu

open Classical

omit [ElemTheory] [Through] [CoverTheory] [ArcTheory] [Echo.Rays.RowSeparation] h ht in
theorem net_sum {ι : Type} {s : Finset ι} {u : ι → Pattern KC}
    (hu : ∀ i ∈ s, P.Net (u i)) :
    P.Net (fun ψ => ∑ i ∈ s, u i ψ) := by
  rw [show (fun ψ => ∑ i ∈ s, u i ψ) =
    fun ψ y => ∑ i ∈ s, u i ψ y by funext ψ y; rw [Finset.sum_apply]]
  exact Web.sum hu

theorem net_gift {L} (g : Weaves L) {u} (hu : P.Net u) :
    P.Net (fun ψ => ∑ i ∈ Finset.univ.filter (T.s t).Active, ∑ n, carWeight (T.lam t) i •
      L (a) ((T.s t).bowl (T.x t) i n) ((T.x t).bright i n) ((T.x t).bright i n) ψ (u ψ)) := by
  apply net_sum
  intro i hi
  apply net_sum
  intro n _
  by_cases e : carWeight (T.lam t) i = 0
  · simp only [e, zero_smul]
    exact Web.zero
  · have ac := (T.active_iff ht).mp (Finset.mem_filter.mp hi).2
    exact (h.net_rate ht j g (On.car ac) n (h.widen ht e) hu (bright ac ht n)).const_smul
      (carWeight (T.lam t) i)

variable [BowlTheory]
local notation "r" => T.recipe P j t

omit [ElemTheory] in
theorem net_N : P.Net (r).N :=
  (h.bowl_fit ht j).std_web (h.cloth ht j)

variable [LeadingWeb]

theorem net_val : P.Net (r).val :=
  h.net_gift ht j (weaves_netRate _) (h.net_N ht j)

theorem net_valD : P.Net (r).valD :=
  h.net_gift ht j weaves_dNetRate (h.net_N ht j)

theorem cloth_out : P.Cloth T.M.r (r).out :=
  (h.bowl_fit ht j).phys_web ((h.ribbon_f ht j).smul_web (h.net_val ht j))

omit [ArcTheory] [ElemTheory] [LeadingWeb] in
theorem std_out (ψ) :
    (a).std (r).out ψ = (a).f ψ • (r).val ψ :=
  qStd_qPhys (h.valid ht).radius.ne_zero (h.freq ht j ψ).1 _

theorem dual_point {v} (hv : P.Cloth T.M.r v) (ψ) :
    kip2 (v ψ) ((r).out ψ) = kip2 ((a).std v ψ) ((r).val ψ) := by
  have pos := (h.serving ht j).pos ψ
  apply smul_right_injective _ pos.ne'
  dsimp only
  symm
  rw [← kip2_real_right, ← h.std_out ht j ψ]
  exact (kip2_qStd (h.valid ht).radius.ne_zero pos
    (hv.band ψ).softZ ((h.cloth_out ht j).band ψ).softZ)

theorem dual {v} (hv : P.Cloth T.M.r v) :
    Zone.circleIP v (r).out = (r).debt v :=
  congrArg (integralZ circleZ) (funext (h.dual_point ht j hv))

theorem tick_ribbon [RibbonTheory] : Ribbon P.p (r).tick := by
  unfold Recipe.tick
  simp only [div_eq_mul_inv]
  exact ((h.net_N ht j).kip2 (h.net_valD ht j)).re.mul
    ((h.ribbon_f ht j).inv_of_exact (fun ψ => (h.freq ht j ψ).2))

end On

end Tour
end

section
namespace Tour
open ZoomCalc Pack

/-! ## Normalization -/

section
variable [Zoom]

open scoped ComplexConjugate in
theorem circle_unit {z : KC} (h : z.abs = 1) : conj z * z = 1 := by
  rw [mul_comm, KC.mul_conj, ← KC.sq_abs, h]
  simp

def stdL (β f : K) : (Y → KC) →ₗ[KC] (Y → KC) where
  toFun := qStd β f
  map_add' := by intros; funext; simp [qStd, qDil, smul_add]
  map_smul' := by intros; funext; simp [qStd, qDil]

def physL (β f : K) : (Y → KC) →ₗ[KC] (Y → KC) where
  toFun := qPhys β f
  map_add' := by intros; funext; simp [qPhys, qDil, smul_add]
  map_smul' := by intros; funext; simp [qPhys, qDil]

end

section
variable [Request] [Design] [Block] [Loom] [Through] [CoverTheory]
  {T : Tour} {i : Clr} {t : K} (hi : T.Active i) (ht : t ∈ delta)

local notation "s" => T.s t
local notation "x" => T.x t
local notation "P" => T.car i
include hi ht

open scoped ComplexConjugate

theorem tint_unit (j ψ) :
    conj ((s).tint x i j ψ) * (s).tint x i j ψ = 1 :=
  circle_unit ((T.view ht).hue ((T.active_iff ht).mpr hi) j ψ)

theorem mass (j ψ) : 0 < (x).m i j ψ ∧ ExactPrice 0 ((x).m i j ψ) :=
  (T.view ht).mass ((T.active_iff ht).mpr hi) j ψ

theorem unit (j ψ) : kip2 ((x).u i j ψ) ((x).u i j ψ) = 1 :=
  (T.view ht).unit ((T.active_iff ht).mpr hi) j ψ

variable [BowlTheory]

theorem N_car (j ψ) :
    (T.recipe P j t).N ψ = (s).tint x i j ψ • (x).bright i j ψ := by
  let L := stdL ((s).β i) ((x).f i j ψ)
  have n : L ((s).naked x i j ψ) = (x).u i j ψ :=
    qStd_qPhys (T.exact_β ht hi).ne_zero
      ((T.view ht).freq ((T.active_iff ht).mpr hi) j ψ).1 _
  show L ((s).amp x i j ψ) = _
  rw [Seat.amp, L.map_smul_of_tower, L.map_smul, n, Vars.bright, smul_comm]

omit hi in
theorem source : T.Source t :=
  fun _ hk j => ⟨_, tint_unit hk ht j, funext (N_car hk ht j)⟩

theorem norm_N (j ψ) :
    kip2 ((T.recipe P j t).N ψ) ((T.recipe P j t).N ψ) = (x).m i j ψ • 1 := by
  rw [N_car hi ht, kip2_smul_left, kip2_smul_right, ← mul_assoc, tint_unit hi ht,
    one_mul, Vars.bright, kip2_real_left, kip2_real_right, unit hi ht, smul_smul]

  rw [← pow_two, K.sq_sqrt (mass hi ht j ψ).1.le]

theorem norm_U (j ψ) :
    (kip2 ((P).U j t ψ) ((P).U j t ψ)).re = (x).m i j ψ / (x).f i j ψ := by
  have f := ((T.view ht).freq ((T.active_iff ht).mpr hi) j ψ).1
  have u := (((On.car hi).cloth ht j).band ψ).softZ
  have eq := (kip2_qStd (T.exact_β ht hi).ne_zero f u u).symm.trans (norm_N hi ht j ψ)
  have re := congrArg KC.re eq
  rw [KC.smul_re, KC.smul_re, KC.one_re, mul_one] at re
  exact (eq_div_iff f.ne').mpr ((mul_comm ..).trans re)

theorem exact_norm_U (j ψ) :
    ExactPrice (0 - (2 * T.M.r - 2 * (P).e)) (kip2 ((P).U j t ψ) ((P).U j t ψ)).re := by
  rw [norm_U hi ht]
  exact (mass hi ht j ψ).2.div ((T.view ht).freq ((T.active_iff ht).mpr hi) j ψ).2

end

/-! ## Set up the calibration -/

variable [Request] [Design] [Block] [Loom] [Through] [CoverTheory]
  [Echo.Rays.RowSeparation] [BowlTheory] [ArcTheory] [RibbonTheory]
  {T : Tour} {P : Rail} {t : K}

namespace On
variable (h : T.On P) (ht : t ∈ delta) (j : Fin 2)
include h ht

theorem cloth_kick (w : P.w ∈ T.stars) : P.Cloth T.M.r (kick (P.f j t) (P.U j t)) := by
  obtain ⟨_, hi, rfl⟩ := h.star w
  exact (h.cloth ht j).freqTest (h.ribbon_f ht j) (fun ψ => (h.freq ht j ψ).2)
    (exact_norm_U hi ht j)

theorem ribbon_cross (w : P.w ∈ T.stars) {u} (hu : P.Cloth T.M.r u) :
    Ribbon P.p (crossTerm (P.f j t) (P.U j t) u) :=
  (Ribbon.const _).mul ((h.cloth_kick ht j w).kip2 hu).re

theorem primed [ElemTheory] [LeadingWeb] : T.Primed P j t where
  ip hu := ((h.cloth ht j).kip2 hu).im
  legal := ⟨_, h.legal ht j⟩
  out := h.cloth_out ht j
  dual := h.dual ht j
  beat hw := by
    apply Ribbon.rebase
    simp only [div_eq_mul_inv]
    exact ((h.tick_ribbon ht j).sub (h.ribbon_cross ht j hw (h.cloth_out ht j))).mul (.const _)
  crosser hw _ hg := by
    unfold Recipe.crosser Recipe.df
    simp only [div_eq_mul_inv]
    exact (hg.mul (.const _)).smul_web (h.cloth_kick ht j hw)

end On

theorem setup [ElemTheory] [LeadingWeb] (ht : t ∈ delta) : T.SetUp t :=
  ⟨source ht, fun _ h j => h.primed ht j⟩

end Tour
end

open ZoomCalc Pack

/-! ## Regularity in the slice variables -/

/-- Slice sizes: normalized band j, dilation d, total budget b. -/
structure Brim where
  j : ℝ
  d : ℝ
  b : ℝ
  width : 0 ≤ j ∧ 0 ≤ d ∧ j + d ≤ b

variable [Request] [Design] [Block]

namespace Brim
variable (s : Brim)

abbrev Good (m : Mold) := m.Good s.j s.d

structure Test (m : K → Mold) : Prop where
  good {t} : t ∈ delta → s.Good (m t)
  arc : Arc m
  step {t} : t ∈ delta → High (100 * s.b) (m t - m 0)

/-- Priced function on the mold domain that is analytic along
test trajectories. -/
structure Clear {A : Type} [Prices A] [Arcs A] (p : ℝ) (f : Mold → A) : Prop where
  price {m} : s.Good m → Price p (f m)
  arc {m} : s.Test m → Arc (fun t => f (m t))

variable [MoldTheory] {s}

theorem Test.out {m} (hm : s.Test m) : Arc (fun t => (m t).out) := by
  apply MoldTheory.arc (fun _ ht => hm.good ht) hm.arc
  intro t ht
  exact ⟨(hm.step ht).fst.mono (by rarith [s.width]),
    (hm.step ht).snd.snd.fst.mono (by rarith [s.width])⟩

theorem clear_amp (s) : Clear s 0 Mold.amp where
  price hm := (MoldTheory.shape hm).price.2.2.2
  arc hm := hm.out.2.2.2

/-- Amplified segment. -/
def line (x y : Mold) (r : ℝ) (t : K) : Mold :=
  x + (t * mon (-r)) • (y - x)

omit [MoldTheory] in
theorem line_left (x y : Mold) (r) : line x y r 0 = x := by simp [line]

omit [MoldTheory] in
theorem line_right (x y : Mold) (r) : line x y r (mon r) = y := by
  rw [line, ← mon_add]
  simp

theorem line_test {x y} (hx : s.Good x) (hy : s.Good y) {r}
    (h : Price (r + 100 * s.b) (y - x)) : s.Test (line x y r) := by
  have d {t} (ht : t ∈ delta) : High (100 * s.b) ((t * mon (-r)) • (y - x)) :=
    (((mem_delta.mp ht).mul_price (.mon _)).smul_price h).mono (by rarith [])
  constructor
  · intro t ht
    refine MoldTheory.perturb hx ?_ ((d ht).mono (by rarith [s.width]))
    exact ⟨(hy.band.1.sub hx.band.1).const_smul (t * mon (-r)),
      (hy.band.2.sub hx.band.2).const_smul (t * mon (-r))⟩
  · unfold line
    simp only [mul_smul]
    exact Arc.gline ..
  · intro t ht
    rw [line_left, line, add_sub_cancel_left]
    exact d ht

variable [ArcTheory] {A : Type} [AddCommGroup A] [Module K A] [Prices A] [Arcs A]
  [Gauze A] {p q : ℝ} {f : Mold → A}

theorem Clear.lip (hf : s.Clear p f) {x y} (hx : s.Good x) (hy : s.Good y)
    (h : Price q (x - y)) : Price (p + q - 100 * s.b) (f x - f y) := by
  by_cases e : 100 * s.b < q
  · rw [add_sub_assoc]
    have t := line_test hy hx (r := q - 100 * s.b) (by rwa [sub_add_cancel])
    have a : BoundArc p (fun z => f (line y x (q - 100 * s.b) z)) :=
      ⟨hf.arc t, fun _ ht => hf.price (t.good ht)⟩
    have r := Price.mon (q - 100 * s.b)
    have d := a.price_sub (r.high (sub_pos.mpr e)) zero_mem_delta (by rw [sub_zero]; exact r)
    rwa [line_left, line_right] at d
  · exact ((hf.price hx).sub (hf.price hy)).mono (by rarith [e])

theorem Clear.stroll (hf : s.Clear p f) {x : K → Mold}
    (hx : ∀ ψ, s.Good (x ψ)) (h : Stroll q x) :
    Stroll (p + q - 100 * s.b) (fun ψ => f (x ψ)) :=
  fun _ _ _ hd d => (hf.lip (hx _) (hx _) (h hd d)).mono (by rarith [])

end Brim

/-! ## Slice paths in a tour -/

variable [Loom]

namespace Tour
variable (T : Tour) {t : K}

theorem payload (ht : t ∈ delta) :
    (T.s t).Payload T.M.primary T.M.r T.M.sat T.p (T.z t) :=
  ⟨T.sound ht, T.width.1, T.width.2, T.fit ht, (T.stop ht).visit.small⟩

theorem payload_zero (ht : t ∈ delta) :
    (T.s t).Payload T.M.primary T.M.r T.M.sat T.p 0 :=
  ⟨T.sound ht, T.width.1, T.width.2, .zero, .zero⟩

section
variable [PayloadTheory]

theorem arc_payload :
    Arc (fun t => (T.x t, (T.s t).tint (T.x t),
      (T.s t).amp (T.x t), (T.s t).ampH (T.x t))) := by
  apply PayloadTheory.arc (fun _ ht => T.payload ht)
  · exact ⟨T.arc_base,
      (Arc.const _).congr fun _ ht => (T.ell_eq ht).symm,
      (Arc.const _).congr fun _ ht => (T.flag_eq ht).symm,
      (Arc.const _).congr fun _ ht => (T.β_eq ht).symm,
      (Arc.const _).congr fun _ ht => (T.sign_eq ht).symm,
      (Arc.const _).congr fun _ ht => (T.fixed ht).2.2.symm⟩
  · exact T.arc_z
  · intro t ht
    rw [T.β_eq ht, (T.fixed ht).2.2, sub_self, sub_self]
    have hp : 100 * (auxTop - T.M.r) < T.stride := by
      unfold stride
      price [T.good.range, T.M.a_cost]
    exact Price.high ⟨(T.step ht).2.2.1, .zero, .zero⟩ hp

theorem arc_x : Arc T.x := T.arc_payload.1

theorem On.arc_U {T : Tour} {P} (h : T.On P) (j) : Arc (P.U j) := by
  cases h with
  | car _ => exact T.arc_payload.2.2.1 _ _
  | harm _ _ => exact T.arc_payload.2.2.2 _ _
end

/-- Rough transverse band for slice calculations. -/
abbrev band := 2 * T.m

variable (i : Clr)

def brim : Brim where
  j := (T.car i).p - (T.car i).e
  d := (T.car i).e - T.M.r
  b := T.band
  width := by dsimp only [band, car]; price [T.width_i i]

def clay (j) (t) := (T.s t).mold (T.z t) i j

def center (t) := (T.s t).mold 0 i 0

def push (j : Fin 2) (t ψ : K) : Mold :=
  (0, (T.z t).m i j ψ, 0, 0, (T.z t).f i j ψ, (T.z t).u i j ψ)

variable (ht : t ∈ delta)
include ht

theorem center_eq (j : Fin 2) : T.center i t = (T.s t).mold 0 i j := by
  fin_cases j
  · rfl
  · show T.center i t = (T.s t).mold 0 i 1
    obtain ⟨m, f, u⟩ := (T.sound ht).twin i
    funext
    simp [center, Seat.mold, m, f, u]

theorem clay_eq (j ψ) :
    T.clay i j t ψ = T.center i t ψ + T.push i j t ψ := by
  rw [T.center_eq i ht j]
  simp [clay, Seat.mold, push]

omit ht in
theorem center_unfold (ψ) :
    T.center i t ψ =
      ((T.s t).β i, (T.s t).base.m i 0 ψ, (T.s t).base.f i 0 ψ,
        (T.s t).base.u i 0 ψ, 0, 0) := by
  simp [center, Seat.mold]

theorem price_push (j ψ) : Price (-T.M.H + T.M.D) (T.push i j t ψ) :=
  let h := (T.ball ht).light.price
  ⟨.zero, h.1 i j ψ, .zero, .zero, h.2.1 i j ψ, h.2.2.1 i j ψ⟩

theorem clay_error (j ψ) :
    Price (-T.M.H + T.M.D) (T.clay i j t ψ - T.center i t ψ) := by
  rw [T.clay_eq i ht, add_sub_cancel_left]
  exact T.price_push i ht ..

theorem clay_spin (ψ) :
    Price (-T.M.H + T.M.r) (T.clay i 1 t ψ - T.clay i 0 t ψ) := by
  rw [T.clay_eq i ht, T.clay_eq i ht, add_sub_add_left_eq_sub]
  unfold push
  simp only [Prod.mk_sub_mk, sub_self]
  exact ⟨.zero, ((T.ball ht).spin_m i ψ).mono (by rarith [T.good.ledger]),
    .zero, .zero, ((T.ball ht).spin_f i ψ).mono (by rarith [T.good.ledger]),
    (T.ball ht).spin_u i ψ⟩

section
variable [ArcTheory]

omit [ArcTheory] ht in
theorem pc_lt : (T.v t).pc i < 100 := by
  rarith [T.width_i i t, T.costs, T.good.ledger]

theorem stroll_center : Stroll T.gentle (T.center i t) := by
  have sh := (T.sound ht).shape
  have w := (T.base_pc i t).trans_lt (T.pc_lt i)
  have s := (T.sturdy ht).slow i 0
  have m := ((sh.m i).ribbon 0).stroll_difZ w (fun ψ => (s ψ).1)
  have f := ((sh.f i).ribbon 0).stroll_difZ w (fun ψ => (s ψ).2.1)
  have u := ((sh.u i).web 0).stroll_difZ w (fun y ψ => (s ψ).2.2 y)
  intro _ _ _ hd d
  simp only [T.center_unfold, Prod.mk_sub_mk, sub_self]
  exact ⟨.zero, m hd d, f hd d, u hd d, .zero, .zero⟩

theorem stroll_push (j) : Stroll (-T.M.H + T.M.L) (T.push i j t) := by
  have sh := T.fit ht
  have w := T.pc_lt (t := t) i
  have s := (T.ball ht).bright
  have m := ((sh.m i).ribbon j).stroll_difZ w (s.dm i j).price
  have f := ((sh.f i).ribbon j).stroll_difZ w (s.df i j).price
  have u := ((sh.u i).web j).stroll_difZ w (fun y => (s.du i j y).price)
  intro _ _ _ hd d
  simp only [push, Prod.mk_sub_mk, sub_self]
  exact ⟨.zero, (m hd d).mono (by rarith [T.good.ledger]), .zero, .zero,
    (f hd d).mono (by rarith [T.good.ledger]), u hd d⟩

theorem stroll_clay (j) : Stroll T.gentle (T.clay i j t) := by
  rw [funext (T.clay_eq i ht j)]
  exact (T.stroll_center i ht).add
    ((T.stroll_push i ht j).mono (by rarith [T.costs, T.good.ledger]))
end

theorem step_center (ψ) :
    Price T.stride (T.center i t ψ - T.center i 0 ψ) := by
  have h := T.step ht
  simp only [T.center_unfold, T.β_eq ht, Prod.mk_sub_mk, sub_self]
  exact ⟨.zero, h.2.1 i 0 ψ, h.2.2.1 i 0 ψ, h.2.2.2.1 i 0 ψ, .zero, .zero⟩

theorem step_clay (j ψ) :
    Price T.stride (T.clay i j t ψ - T.clay i j 0 ψ) := by
  rw [T.clay_eq i ht, T.clay_eq i zero_mem_delta, add_sub_add_comm]
  exact (T.step_center i ht ψ).add
    (((T.price_push i ht ..).sub (T.price_push i zero_mem_delta ..)).mono
      (by rarith [T.costs, T.good.ledger]))

omit ht

theorem arc_center (ψ) : Arc (fun t => T.center i t ψ) := by
  have b := T.arc_base
  simp only [T.center_unfold]
  exact ⟨(Arc.const _).congr (fun _ ht => congrFun (T.β_eq ht).symm i),
    b.1 i 0 ψ, b.2.1 i 0 ψ, b.2.2.1 i 0 ψ, .const _, .const _⟩

theorem arc_clay (j ψ) : Arc (fun t => T.clay i j t ψ) := by
  have z := T.arc_z
  have b := T.arc_base
  unfold clay Seat.mold
  exact ⟨(T.arc_center i ψ).1, (b.1 i j ψ).add (z.1 i j ψ), b.2.1 i j ψ, b.2.2.1 i j ψ,
    z.2.1 i j ψ, z.2.2.1 i j ψ⟩

theorem band_cost :
    0 ≤ T.band ∧ 10 ^ 6 * T.band ≤ T.cost ∧ 100 * T.band < T.stride := by
  unfold band
  price [T.costs]

section
variable [PayloadTheory] {i}

theorem test_center (hi : T.Active i) (ψ) : (T.brim i).Test (fun t => T.center i t ψ) where
  good ht := (PayloadTheory.skin (T.payload_zero ht)).good ((T.active_iff ht).mpr hi) ..
  arc := T.arc_center ..
  step ht := (T.step_center i ht ψ).high T.band_cost.2.2

theorem test_clay (hi : T.Active i) (j ψ) : (T.brim i).Test (fun t => T.clay i j t ψ) where
  good ht := (PayloadTheory.skin (T.payload ht)).good ((T.active_iff ht).mpr hi) ..
  arc := T.arc_clay ..
  step ht := (T.step_clay i ht j ψ).high T.band_cost.2.2

end

/-! ## Amplitudes -/

def dye (j) := (T.s 0).dye i j

open scoped ComplexConjugate

theorem dye_sign (j) : T.dye i j = T.dye i 0 ∨ T.dye i j = -T.dye i 0 := by
  rcases sq_eq_one_iff.mp ((T.sound zero_mem_delta).sign_sq i) with e|e <;>
    fin_cases j <;> simp [dye, Seat.dye, e]

theorem dye_abs (j) : (T.dye i j).abs = 1 := by
  rcases T.dye_sign i j with e|e <;> rw [e] <;>
    simp [dye, Seat.dye, Menu.phase, KC.abs_phase]

theorem dye_unit (j) : conj (T.dye i j) * T.dye i j = 1 :=
  circle_unit (T.dye_abs i j)

theorem dye_price (j) : Price 0 (T.dye i j) := by
  have h : Price 0 (T.dye i j).abs := by rw [T.dye_abs]; exact .one
  zprice [h]

include ht

theorem dye_eq (j) : (T.s t).dye i j = T.dye i j := by
  simp only [dye, Seat.dye, Menu.phase, T.sign_eq ht, (T.fixed ht).2.2]

theorem clay_amp (j ψ) :
    (T.car i).U j t ψ = T.dye i j • (T.clay i j t ψ).amp := by
  rw [← T.dye_eq i ht]
  exact (T.s t).amp_eq ..

def still (t) := (T.s t).amp ((T.s t).atZ 0) i 0

theorem center_amp (ψ) :
    T.still i t ψ = T.dye i 0 • (T.center i t ψ).amp := by
  rw [← T.dye_eq i ht]
  exact (T.s t).amp_eq ..

omit ht in
theorem center_hat (ψ) :
    (T.center i t ψ).hat = (T.s t).base.u i 0 ψ := by
  have side : (T.center i t ψ).side = 0 := by
    simp [T.center_unfold, Mold.side, Mold.du, across, alongside]
  simp [Mold.hat, side]
  rw [T.center_unfold]

theorem still_parity :
    ∃ z : KC, (z = 1 ∨ z = -1) ∧ ∀ ψ y, T.still i t ψ (-y) = z * T.still i t ψ y := by
  obtain ⟨k, hk, e⟩ := (T.sturdy ht).parity i
  refine ⟨k, ?_, fun ψ y => ?_⟩
  · rcases sq_eq_one_iff.mp hk with rfl|rfl <;> simp
  · rw [T.center_amp i ht]
    simp only [Mold.amp, Mold.raw, qPhys, T.center_hat, Pi.smul_apply, qDil, smul_neg, e]

    rcases sq_eq_one_iff.mp hk with rfl | rfl <;> simp

omit ht

section
variable [PayloadTheory] [MoldTheory] [ArcTheory] {i}

theorem stroll_car (hi : T.Active i) (ht : t ∈ delta) (j) :
    Stroll (T.M.sig - T.cost) ((T.car i).U j t) := by
  have h := (T.brim i).clear_amp.stroll
    (fun ψ => (T.test_clay hi j ψ).good ht) (T.stroll_clay i ht j)
  intro x y d hd hxy
  rw [T.clay_amp i ht, T.clay_amp i ht, ← smul_sub]
  have e := (T.dye_price i j).smul (h hd hxy)
  exact e.mono (by dsimp only [brim]; rarith [T.costs, T.band_cost])

theorem stroll_still (hi : T.Active i) (ht : t ∈ delta) :
    Stroll (T.M.sig - T.cost) (T.still i t) := by
  have h := (T.brim i).clear_amp.stroll
    (fun ψ => (T.test_center hi ψ).good ht) (T.stroll_center i ht)
  intro x y d hd hxy
  rw [T.center_amp i ht, T.center_amp i ht, ← smul_sub]
  have e := (T.dye_price i 0).smul (h hd hxy)
  exact e.mono (by dsimp only [brim]; rarith [T.costs, T.band_cost])

theorem near_still (hi : T.Active i) (ht : t ∈ delta) (j) :
    ∃ z : KC, (z = 1 ∨ z = -1) ∧
      Price (T.M.D - 1.5 * T.M.H) ((T.car i).U j t - z • T.still i t) := by
  obtain ⟨z, hz, e⟩ : ∃ z : KC, (z = 1 ∨ z = -1) ∧ z * T.dye i 0 = T.dye i j := by
    rcases T.dye_sign i j with h|h
    · exact ⟨1, .inl rfl, by rw [h, one_mul]⟩
    · exact ⟨-1, .inr rfl, by rw [h, neg_one_mul]⟩
  refine ⟨z, hz, fun ψ => ?_⟩
  rw [Pi.sub_apply, Pi.smul_apply, T.clay_amp i ht, T.center_amp i ht, smul_smul, e, ← smul_sub]
  exact ((T.dye_price i j).smul
    ((T.brim i).clear_amp.lip ((T.test_clay hi j ψ).good ht) ((T.test_center hi ψ).good ht)
      (T.clay_error i ht j ψ))).mono (by dsimp only [brim]; price [T.costs, T.band_cost])

theorem boost : T.Boost where
  arc h := h.arc_U
  stroll hi ht j := (T.stroll_car hi ht j).mono (by rarith [T.good.ledger])
  mirror {i} {t} hi ht := by
    have k := PayloadTheory.skin (T.payload_zero ht)
    refine ⟨T.still i t, ?_, k.price_amp i 0, T.still_parity i ht, T.near_still hi ht⟩
    have u : (T.car i).Cloth T.M.r (T.still i t) := k.amp i 0
    unfold Zone.Belt.Web
    dsimp only [belt]
    apply u.mono <;> rarith [(On.car hi).width, T.costs]

end

variable [Through]

/-- Interaction estimates at the labels. -/
def Rally : Prop := ∀ ⦃P : Rail⦄, T.On P →
  Zone.Reach T.belt T.S (P.w ∈ T.stars) (T.slot P)

section
variable [ArcTheory] [ElemTheory] [CoverTheory] [Echo.Rays.RowSeparation]
  [RibbonTheory] [ThroughTheory] [FitTheory] [SingleTheory] [LeadingTheory] [Kinematics]
  [BowlTheory] [PayloadTheory] [MoldTheory] [LeadingWeb]

theorem play : T.zone.Play :=
  play_of T.boost (fun _ ht => setup (T.S.samples_subset ht))

theorem rally [VolleyTheory] : T.Rally := by
  intro _ h
  rw [← h.lane]
  exact T.play.reach h.cast
end
end Tour

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.Mem
