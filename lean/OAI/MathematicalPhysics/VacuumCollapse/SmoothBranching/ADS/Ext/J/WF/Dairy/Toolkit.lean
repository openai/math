module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.J.WF.DairyGeometry
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.J.FieldPave
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseIntegrationDisc

/-!
# Scalar tools

Belt support, basic operations, price closure, moments and widths
for the scalar modules. We include tools centered on the soft labels
(near-midband angular tests, lane coordinates for `Trail`, primitive control and
transposed tests).
See ADS janchor (Angular rates of balanced products).
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.J.WF.Dairy

set_option autoImplicit false

@[expose] public section
noncomputable section

section

open ZoomCalc
open scoped Matrix ComplexConjugate

variable [Zoom]

open Set Filter

variable {f g : Scalar} {l k : Label} {u : K → KC} {p q b w : ℝ}

/-! ## Support, jars -/

def Belt (p : ℝ) (f : Scalar) : Prop :=
  ∀ X, f X ≠ 0 → Price (-p) (X 2)

lemma Belt.mono (h : Belt p f) (hp : p ≤ q) : Belt q f :=
  fun X hX => (h X hX).mono (neg_le_neg hp)

lemma Belt.cut (h : Belt p f) (hc : ∀ X, f X = 0 → g X = 0) : Belt p g :=
  fun X hX => h X fun e => hX (hc X e)

lemma Belt.zero_at (h : Belt p f) {X} (hX : ¬Price (-p) (X 2)) : f X = 0 :=
  not_ne_iff.mp fun hn => hX (h X hn)

lemma Belt.add (hf : Belt p f) (hg : Belt p g) : Belt p (f + g) := by
  intro X hn
  by_contra h
  exact hn (by rw [Pi.add_apply, hf.zero_at h, hg.zero_at h, add_zero])

lemma Dz_zero {X} {i} (e : f =ᶠ[nhdsZ X] 0) : Cal.D i f X = 0 :=
  (difZ_congr e _).trans (difZ_const _ _ _)

lemma plus_price {x y : K} (hx : Price p x) (hy : Price p (y - x)) : Price p y :=
  sub_add_cancel y x ▸ hy.add hx

lemma Belt.D (hf : Belt p f) (i) : Belt p (Cal.D i f) := by
  intro X hn
  by_contra h
  apply hn
  exact Dz_zero ((eventually_high_nhdsZ (-p)).mono fun _ hY =>
    hf.zero_at fun hp => h (plus_price hp (hY.price.apply 2).sub_symm))

lemma still_rad : Still (fun X : K4 => X 2) := fun _ _ _ _ _ => add_zero _

lemma still_angle {A : Type} {v : K → A} (h : CircuitPeriodic v) :
    Still (fun X : K4 => v (X 3)) := by
  intro X y z k hk
  change v (X 3 + 2 * K.pi * k) = _
  rw [mul_comm _ k]
  exact h _ _ hk

lemma reg_angle (h : UniformZ w u) : Reg (fun X : K4 => u (X 3)) :=
  ⟨_, h.comp (w := w) (UniformZ.id.apply 3) (fun _ _ h => High.apply h 3)⟩

section
variable [Request] [Design] [Forecast] {s : Stage} {c : Cellar}

lemma Sealed.exists_belt (hf : Sealed s f) :
    ∃ p, p < Soft.collar s ∧ Belt p f := hf

lemma Sealed.belt (hf : Sealed s f) : Belt (Soft.collar s) f :=
  let ⟨_, hp, h⟩ := hf.exists_belt
  h.mono hp.le

lemma Sealed.short (hf : Sealed s f) : Short f := ⟨_, hf.belt⟩

lemma Sealed.zero : Sealed s 0 :=
  ⟨_, (margins s).collar, fun _ h => (h rfl).elim⟩

lemma Sealed.cut (hf : Sealed s f) (hc : ∀ X, f X = 0 → g X = 0) : Sealed s g :=
  let ⟨_, hp, h⟩ := hf.exists_belt
  ⟨_, hp, h.cut hc⟩

lemma Sealed.add (hf : Sealed s f) (hg : Sealed s g) : Sealed s (f + g) :=
  let ⟨_, hp, h⟩ := hf.exists_belt
  let ⟨_, hq, k⟩ := hg.exists_belt
  ⟨_, max_lt hp hq, (h.mono (le_max_left ..)).add (k.mono (le_max_right ..))⟩

lemma Sealed.mul (hf : Sealed s f) (g) : Sealed s (g * f) :=
  hf.cut (fun X h => by rw [Pi.mul_apply, h, mul_zero])

lemma Sealed.D (hf : Sealed s f) (i) : Sealed s (Cal.D i f) :=
  let ⟨_, hp, h⟩ := hf.exists_belt
  ⟨_, hp, h.D i⟩

namespace Jar

lemma belt (hf : Jar s l f) : Belt (Soft.collar s) f := hf.sealed.belt

lemma zero : Jar s l 0 := ⟨.zero, .zero⟩

lemma add (hf : Jar s l f) (hg : Jar s l g) : Jar s l (f + g) :=
  ⟨hf.toProfile.add hg.toProfile, hf.sealed.add hg.sealed⟩

lemma scale (hf : Jar s l f) (a : KC) : Jar s l (a • f) :=
  ⟨hf.toProfile.const_smul a, hf.sealed.mul (fun _ => a)⟩

lemma linear : Linear (Jar s l) where
  zero := zero
  add := add
  scale a _ h := h.scale a

lemma sub (hf : Jar s l f) (hg : Jar s l g) : Jar s l (f - g) := linear.sub hf hg

lemma mul (hf : Jar s l f) (hg : Jar s k g) : Jar s (l + k) (f * g) :=
  ⟨hf.toProfile.mul hg.toProfile, hg.sealed.mul f⟩

lemma mul_zero_label (hf : Jar s 0 f) (hg : Jar s l g) : Jar s l (f * g) :=
  zero_add l ▸ hf.mul hg

lemma radial (hf : Jar s l f) : Jar s l (rad f) :=
  ⟨hf.toProfile.still_smul still_rad (Reg.id.apply 2),
    hf.sealed.cut (fun _ h => by rw [rad, h, smul_zero])⟩

lemma angular (hf : Jar s l f) (hu : UniformZ w u) (hp : CircuitPeriodic u) :
    Jar s l (ang u f) :=
  ⟨hf.toProfile.still_mul (still_angle hp) (reg_angle hu),
    hf.sealed.mul (fun X => u (X 3))⟩

lemma D [ArcTheory] [TransferTheory] [FilterTheory] (hf : Jar s l f) (i) :
    Jar s l (Cal.D i f) :=
  ⟨hf.toProfile.D i, hf.sealed.D i⟩

end Jar
end

/-! ## Retiming -/

def carrier (l k : Label) (X : K4) :=
  KC.phase ((k.b - l.b) * X 0 + (k.ell - l.ell) * X 3)

lemma reg_carrier [ElemTheory] (l k) : Reg (carrier l k) := by
  let L : K4 →ₗ[K] K :=
    (k.b - l.b) • LinearMap.proj 0 + (k.ell - l.ell) • LinearMap.proj 3
  apply (Reg.phase.pre_linear L).cong
  intro X
  simp only [carrier, L, LinearMap.add_apply, LinearMap.smul_apply, LinearMap.proj_apply,
    smul_eq_mul]

lemma flo_carrier (h : k.q = l.q) : Flo (k - l) (carrier l k) := by
  intro X y u i _
  change KC.phase (_ * (X 0 + y) + _ * (X 3 + 2 * K.pi * i)) =
    KC.phase ((k.b - l.b) * y + (k.q - l.q) * u + 2 * K.pi * ((k.ell - l.ell) * i)) * KC.phase _
  rw [← KC.phase_add]
  apply congrArg
  rw [h, sub_self, zero_mul, add_zero, mul_left_comm (2 * K.pi),
    mul_add, mul_add, add_add_add_comm, add_comm]

section
variable [Request] [Design] [Forecast] {s : Stage} {c : Cellar}

lemma Jar.retime [ElemTheory] (hf : Jar s l f) (h : k.q = l.q) : Jar s k (retime l k f) := by
  have h' := hf.toProfile.flo_mul (flo_carrier h) (reg_carrier l k)
  rw [sub_add_cancel] at h'
  exact ⟨h', hf.sealed.mul (carrier l k)⟩

end

lemma retime_pair (l k) (f g) :
    retime l k f * g = f * retime (-k) (-l) g := by
  funext X
  change KC.phase _ * f X * g X =
    f X * (KC.phase ((-l.b - -k.b) * _ + (-l.ell - -k.ell) * _) * g X)
  rw [neg_sub_neg, neg_sub_neg, mul_assoc, mul_left_comm]

/-! ## Approximation -/

variable {P Q : Class}

namespace Approx

lemma of_mem (hf : P f) : Approx P f :=
  fun _ => ⟨_, hf, sub_self f ▸ Price.zero⟩

lemma bind (h : Approx P f) (hq : ∀ ⦃g⦄, P g → Approx Q g) : Approx Q f :=
  fun p =>
    let ⟨_, hg, hg'⟩ := h p
    let ⟨_, hk, hk'⟩ := hq hg p
    ⟨_, hk, hg'.sub_trans hk'⟩

lemma mono (h : Approx P f) (hq : ∀ ⦃g⦄, P g → Q g) : Approx Q f :=
  h.bind fun _ hg => of_mem (hq hg)

lemma map (h : Approx P f) (T : Scalar → Scalar)
    (cont : ∀ p, ∃ q, ∀ g, P g → Price q (f - g) → Price p (T f - T g))
    (hq : ∀ g, P g → Approx Q (T g)) : Approx Q (T f) :=
  fun p =>
    let ⟨q, hc⟩ := cont p
    let ⟨g, hg, hg'⟩ := h q
    let ⟨_, hk, hk'⟩ := hq g hg p
    ⟨_, hk, (hc g hg hg').sub_trans hk'⟩

lemma vanishes (h : Approx P f) {X} (hz : ∀ g, P g → g X = 0) : f X = 0 :=
  eq_of_price fun p =>
    let ⟨g, hg, hg'⟩ := h p
    hz g hg ▸ show Price p (f X - g X) from hg'.apply X

lemma uniform (h : Approx P f) (hu : ∀ ⦃g⦄, P g → UniformZ w g) : UniformZ w f :=
  UniformZ.of_approx fun p =>
    let ⟨_, hg, hg'⟩ := h p
    ⟨_, hu hg, hg'.sub_symm⟩

lemma hol {A : Type} [Arcs A] (h : Approx P f) (T : A → K4) {S : Set A}
    (hh : ∀ g, P g → Hol (fun z => g (T z)) S) :
    Hol (fun z => f (T z)) S := by
  intro γ hγ hS
  refine arc_of_approx fun _ _ p => ?_
  obtain ⟨g, hg, hg'⟩ := h p
  exact ⟨_, hh g hg hγ hS, fun t _ => hg'.apply (T (γ t))⟩

end Approx

lemma Linear.approx (h : Linear P) : Linear (Approx P) where
  zero := Approx.of_mem h.zero
  add hf hg p := by
    obtain ⟨_, hf, hf'⟩ := hf p
    obtain ⟨_, hg, hg'⟩ := hg p
    exact ⟨_, h.add hf hg, by rw [add_sub_add_comm]; exact hf'.add hg'⟩
  scale a _ hf p := by
    obtain ⟨q, hq⟩ := exists_price a
    obtain ⟨_, hg, hg'⟩ := hf (p - q)
    refine ⟨_, h.scale a hg, ?_⟩
    rw [← smul_sub]
    intro X
    exact (hq.mul (hg'.apply X)).mono (add_sub_cancel q p).ge

lemma D_zero (i) : Cal.D i (0 : Scalar) = 0 := funext fun _ => difZ_const ..

section
variable [ArcTheory]

lemma D_add (hf : Reg f) (hg : Reg g) (i) : Cal.D i (f + g) = Cal.D i f + Cal.D i g :=
  funext fun X => (hf.holAt X).difZ_add (hg.holAt X) _

lemma D_mul (hf : Reg f) (hg : Reg g) (i) :
    Cal.D i (f * g) = Cal.D i f * g + f * Cal.D i g :=
  funext fun X => (hf.holAt X).difZ_mul (hg.holAt X) _

lemma D_smul (hf : Reg f) (i) (a : KC) : Cal.D i (a • f) = a • Cal.D i f :=
  funext fun X => (hf.holAt X).difZ_linear (LinearMap.mul K KC a) _

lemma price_sub_D (hf : UniformZ w f) (hg : UniformZ w g)
    (h : Price (p + w) (f - g)) (i) :
    Price p (Cal.D i f - Cal.D i g) := by
  have hv : Price 0 (Pi.single i 1 : K4) := by
    intro j
    rw [Pi.single_apply]
    split_ifs
    · exact Price.one
    · exact Price.zero
  have hd := (hf.sub' hg).price_difZ h hv
  rw [add_zero, add_sub_cancel_right] at hd
  intro X
  have := hd.apply X
  rw [(hf.holAt X).difZ_sub (hg.holAt X)] at this
  exact this

lemma Approx.deriv (hf : Approx P f) (hu : ∀ ⦃g⦄, P g → UniformZ w g)
    (i) (hq : ∀ g, P g → Approx Q (Cal.D i g)) :
    Approx Q (Cal.D i f) :=
  hf.map _ (fun _ => ⟨_, fun _ hg h => price_sub_D (hf.uniform hu) (hu hg) h _⟩) hq

end

namespace Approx

/-- Transfer through a multiplier, given a price bound on non-trivial points. -/
lemma multiply (hf : Approx P f) (a : Scalar)
    (ha : ∃ b, ∀ X, ¬Price b (a X) → f X = 0 ∧ ∀ g, P g → g X = 0)
    (hq : ∀ g, P g → Approx Q (a * g)) :
    Approx Q (a * f) := by
  refine hf.map _ ?_ hq
  intro p
  obtain ⟨b, hb⟩ := ha
  refine ⟨p - b, fun g hg h => ?_⟩
  rw [← mul_sub]
  intro X
  by_cases hc : Price b (a X)
  · exact (hc.mul (h.apply X)).mono (add_sub_cancel b p).ge
  · obtain ⟨e, e'⟩ := hb X hc
    rw [Pi.mul_apply, Pi.sub_apply, e, e' _ hg, sub_self, mul_zero]
    exact Price.zero

lemma mul (hf : Approx P f) (a : Scalar) (ha : ∃ b, Price b a)
    (hq : ∀ g, P g → Approx Q (a * g)) :
    Approx Q (a * f) :=
  let ⟨_, hb⟩ := ha
  hf.multiply a ⟨_, fun X h => (h (hb.apply X)).elim⟩ hq

lemma retime (hf : Approx P f) (l k) (hq : ∀ g, P g → Approx Q (retime l k g)) :
    Approx Q (retime l k f) :=
  hf.mul (carrier l k) ⟨_, fun _ => Price.phase _⟩ hq

lemma radial (hf : Approx P f)
    (hb : Belt p f) (hu : ∀ g, P g → Belt p g)
    (hq : ∀ g, P g → Approx Q (rad g)) :
    Approx Q (rad f) := by
  have eq (f) : rad f = (fun X : K4 => (X 2 : KC)) * f :=
    funext fun _ => KC.smul_def ..
  rw [eq]
  refine hf.multiply _ ⟨-p, ?_⟩ (fun g hg => (eq g) ▸ hq g hg)
  intro X hX
  have h : ¬Price (-p) (X 2) := fun h => hX h.ofK
  exact ⟨hb.zero_at h, fun _ hg => (hu _ hg).zero_at h⟩

lemma angular [IntegrationTheory] [GenericTheory] (hf : Approx P f)
    (hu : UniformZ w u) (hp : CircuitPeriodic u)
    (hq : ∀ g, P g → Approx Q (ang u g)) :
    Approx Q (ang u f) := by
  refine hf.mul (fun X => u (X 3)) ?_ hq
  have hc : CompactZ (Icc (0 : K) (2 * K.pi)) := by
    rw [← uIcc_of_le Plane.two_kpi_pos.le, ← boxZ_set_k]
    exact MeasureZ.compact_set _
  obtain ⟨_, hb⟩ := hc.exists_price_image (hu.lifts.restrict _)
  exact ⟨_, fun X => (still_angle hp).flo.price_of_section X hb⟩

end Approx

/-! ## Moments -/

lemma int_mul {α : Type} (μ : MeasureZ α) (a : KC) (F : α → KC) :
    (∫ᶻ x, a * F x ∂μ) = a * integralZ μ F :=
  (map_integralZ μ F (LinearMap.mul K KC a)).symm

lemma moment_zero : moment 0 = 0 :=
  funext fun _ => integralZ_zero _

lemma moment_add (f g) : moment (f + g) = moment f + moment g := by
  funext t
  simp only [moment, Pi.add_apply, integralZ_add]

lemma moment_smul (a : KC) (f) : moment (a • f) = a • moment f :=
  funext fun t => int_mul _ a (fun x => f (section4 x t))

lemma moment_ang (u : K → KC) (f) (t) : moment (ang u f) t = u t * moment f t :=
  int_mul _ (u t) (fun x => f (section4 x t))

lemma moment_sub (f g) : moment (f - g) = moment f - moment g := by
  funext t
  simp only [moment, Pi.sub_apply, integralZ_sub]

namespace Narrow

lemma zero : Narrow w 0 := by rw [Narrow, moment_zero]; exact UniformZ.const _

lemma add (h : Narrow w f) (hg : Narrow w g) : Narrow w (f + g) := by
  rw [Narrow, moment_add]
  exact UniformZ.add' h hg

lemma scale (h : Narrow w f) (a : KC) : Narrow w (a • f) := by
  rw [Narrow, moment_smul]
  exact (UniformZ.const a).mul' h

lemma linear : Linear (Narrow w) where
  zero := zero
  add := add
  scale a _ h := h.scale a

lemma sub (h : Narrow w f) (hg : Narrow w g) : Narrow w (f - g) := linear.sub h hg

end Narrow

section
variable [Request] [Design] [Forecast] {s : Stage} {c : Cellar}

lemma Approx.narrow [IntegrationTheory] (h : Approx P f) (hf : Jar s l f)
    (hp : ∀ g, P g → Jar s l g) (hq : ∀ g, P g → Narrow w g) :
    Narrow w f := by
  refine UniformZ.of_approx fun p => ?_
  obtain ⟨_, hg, hg'⟩ := h (p - -Soft.collar s)
  refine ⟨_, hq _ hg, ?_⟩
  rw [← moment_sub]
  intro t
  have hs := (hp _ hg).sub hf
  exact (price_nint hs.reg.lifts hg'.sub_symm hs.belt t).mono (sub_add_cancel ..).ge

end

lemma sec_two : section4 1 0 = Pi.single 2 1 := by
  funext i
  fin_cases i <;> simp [section4]

lemma sec_three : section4 0 1 = Pi.single 3 1 := by
  funext i
  fin_cases i <;> simp [section4]

section
variable [ArcTheory]

lemma hasDifZ_x (hf : Reg f) (x t) :
    HasDifZ (fun z => f (section4 z t)) x 1 (Cal.D 2 f (section4 x t)) :=
  (ArcTheory.hasDifZ (hf.holAt _) _).congr_line
    (.of_forall fun _ => by
      rw [← sec_two, ← section4_smul, ← section4_add, mul_zero, add_zero]; rfl)

lemma hasDifZ_t (hf : Reg f) (x t) :
    HasDifZ (fun z => f (section4 x z)) t 1 (Cal.D 3 f (section4 x t)) :=
  (ArcTheory.hasDifZ (hf.holAt _) _).congr_line
    (.of_forall fun _ => by
      rw [← sec_three, ← section4_smul, ← section4_add, mul_zero, add_zero]; rfl)

variable [IntegrationTheory]

lemma hasDifZ_moment (hf : Reg f) (hs : Short f) (t) :
    HasDifZ (moment f) t 1 (moment (Cal.D 3 f) t) := by
  obtain ⟨w, h⟩ := hf.sec
  refine (hasDifZ_integralZ_hol (f := fun t x => f (section4 x t))
    (fun x _ => (h.fix_fst x).hol t) (fun z _ => integrable_normal hf.lifts hs z)
    (NearZ.disc w t) 1).congr_value ?_
  exact integralZ_congr fun x _ => (hasDifZ_t hf x t).difZ

variable [TransferTheory] [FilterTheory]

lemma moment_radial (hf : Reg f) (hs : Short f) : moment (Cal.D 2 f) = 0 :=
  funext fun t => IntegrationTheory.volumeZ_dif
    (integrable_normal hf.lifts hs t)
    (integrable_normal (hf.D 2).lifts (hs.D 2) t)
    (fun x => hasDifZ_x hf x t)

end

lemma D_Y_zero [ElemTheory] (h : Flo 0 f) : Cal.D 0 f = 0 := by
  funext X
  rw [h.D_Y]
  change (_ * ((0 : K) : KC)) • _ = 0
  rw [KC.ofK_zero, mul_zero, zero_smul]

lemma D_U_zero [ElemTheory] (h : Flo 0 f) : Cal.D 1 f = 0 := by
  funext X
  rw [h.D_U]
  change (_ * ((0 : K) : KC)) • _ = 0
  rw [KC.ofK_zero, mul_zero, zero_smul]

lemma Narrow.D [ArcTheory] [IntegrationTheory] [TransferTheory] [FilterTheory] [ElemTheory]
    (h : Narrow w f) (hf : Profile 0 f) : ∀ i, Narrow w (Cal.D i f) := by
  apply Plane.byFour
  · rw [D_Y_zero hf.flo]
    exact zero
  · rw [D_U_zero hf.flo]
    exact zero
  · rw [Narrow, moment_radial hf.reg hf.short]
    exact UniformZ.const _
  · have e : (fun t => difZ (moment f) t 1) = moment (Cal.D 3 f) :=
      funext fun t => (hasDifZ_moment hf.reg hf.short t).difZ
    rw [Narrow, ← e]
    exact UniformZ.difZ_dir h 1

lemma reg_moment [IntegrationTheory] [GenericTheory] (hf : Reg f) (hs : Short f) :
    Reg (moment f) :=
  let ⟨_, h⟩ := hf.sec
  ⟨_, lifts_nint hf.lifts hs, fun t =>
    hol_integralZ (f := fun t x => f (section4 x t))
      (fun x _ => (h.fix_fst x).hol t) (fun z _ => integrable_normal hf.lifts hs z)⟩

/-! ## Slice calculus -/

abbrev rect (b w : ℝ) (x t : K) := disc b x ×ˢ disc w t

variable {x y z t : K} {S : Set (K × K)}

lemma wide_rect : WideZ (rect b w x t) := (WideZ.disc ..).prod (WideZ.disc ..)

lemma hol_section {X : Type} [Arcs X] {S : Set X} {a d : X → K}
    (ha : Hol a S) (hd : Hol d S) :
    Hol (fun x => section4 (a x) (d x)) S := (ha.pair hd).linear secLin

/-- Derivative closure in a chart with section `T`. Here the radial
and angular derivatives in lane coordinates correspond to ξ⁻¹ ∂ᵣ
and ∂θ − r (ξ'/ξ) ∂ᵣ; no shrinking of the rectangle is needed. -/
lemma hol_chart_D [ArcTheory]
    {T : K × K → K4} {R : K4 → K × K} {Z : Set K4}
    (hS : WideZ S) (hZ : WideZ Z)
    (hT : Hol T S) (mT : MapsTo T S Z) (hR : Hol R Z)
    (inv : ∀ y, R (T y) = y)
    (hf : f = (f ∘ T) ∘ R) (h : Hol (f ∘ T) S)
    (i) : Hol (Cal.D i f ∘ T) S := by
  let v : K4 := Pi.single i 1
  have hd := (hR.hol_difZ_const hZ v).comp hT mT
  have m : MapsTo (fun y => R (T y)) S S := fun y hy => show R (T y) ∈ S by rwa [inv]
  refine ((h.hol_difZ hS).comp ((hR.comp hT mT).pair hd)
    (fun _ hy => ⟨m hy, trivial⟩)).congr fun y hy => ?_
  have e := (h.atZ (hS.near (m hy))).difZ_comp
    (hR.atZ (hZ.near (mT hy))) v
  exact e.symm.trans (congrArg (fun g => Cal.D i g (T y)) hf.symm)

lemma hol_onSlice_D [ArcTheory]
    (hS : WideZ S) (hf : Still f) (h : Hol (onSlice f) S) (i) :
    Hol (onSlice (Cal.D i f)) S :=
  hol_chart_D (T := fun z => section4 z.1 z.2) hS WideZ.univ
    (hol_section Hol.id.fst Hol.id.snd) (mapsTo_univ ..)
    ((Hol.id.apply 2).pair (Hol.id.apply 3))
    (fun _ => rfl) (funext fun X => (hf.section_eq X).symm) h i

lemma hol_sec_angle {A : Type} [Arcs A] {v : K → A}
    (h : Hol v (disc w t)) : Hol (fun z => v z.2) (rect b w x t) :=
  h.comp Hol.id.snd fun _ hz => hz.2

namespace Mid

lemma zero : Mid w 0 := fun _ _ _ => Hol.const 0

lemma linear : Linear (Mid w) where
  zero := zero
  add hf hg x hx t := (hf x hx t).add (hg x hx t)
  scale a _ hf x hx t := (Hol.const a).mul (hf x hx t)

lemma mul (hf : Mid w f) (hg : Mid w g) : Mid w (f * g) :=
  fun x hx t => (hf x hx t).mul (hg x hx t)

lemma radial (hf : Mid w f) : Mid w (rad f) :=
  fun x hx t => Hol.id.fst.smul (hf x hx t)

lemma angular (hf : Mid w f) (hu : UniformZ w u) : Mid w (ang u f) :=
  fun x hx t => (hol_sec_angle (hu.hol t)).mul (hf x hx t)

lemma D [ArcTheory] (hf : Mid w f) (hs : Still f) (i) : Mid w (Cal.D i f) :=
  fun x hx t => hol_onSlice_D wide_rect hs (hf x hx t) i

end Mid

lemma Approx.mid (h : Approx P f) (hh : ∀ g, P g → Mid w g) : Mid w f :=
  fun x hx t => h.hol _ (fun g hg => hh g hg x hx t)

lemma price_rect (hx : Price p x) (h : p ≤ b) {z} (hz : z ∈ rect b w x t) :
    Price p z.1 :=
  plus_price hx ((High.price hz.1).mono h)

lemma Off.mid (hf : Off f) (hw : 0 ≤ w) : Mid w f :=
  fun _ hx _ => (Hol.const 0).congr fun _ hz => (hf _ (price_rect hx hw hz)).symm

lemma Off.mul (hf : Off f) (g) : Off (f * g) :=
  fun _ hp => by rw [Pi.mul_apply, hf _ hp, zero_mul]

lemma Off.linear : Linear Off where
  zero _ _ := rfl
  add hf hg _ hp := by rw [Pi.add_apply, hf _ hp, hg _ hp, add_zero]
  scale _ _ hf _ hp := by rw [Pi.smul_apply, hf _ hp, smul_zero]

lemma Approx.off (h : Approx P f) (hh : ∀ g, P g → Off g) : Off f :=
  fun _ hp => h.vanishes (fun g hg => hh g hg _ hp)

/-! ## Stretching rectangles -/

lemma mul_price_unit {a : K} (h : Price p x) (ha : Price 0 a) :
    Price p (x * a) := (h.mul ha).mono (add_zero _).ge

lemma high_mul_sub {u v : K}
    (hd : High p (x - y)) (hk : High q (u - v))
    (hy : Price (p - q) y) (hu : Price 0 u) :
    High p (x * u - y * v) := by
  rw [← sub_add_sub_cancel _ (y * u), ← sub_mul, ← mul_sub]
  exact ((hd.mul_price hu).mono (add_zero _).ge).add
    ((hy.mul_high hk).mono (sub_add_cancel ..).ge)

lemma high_diff [IntegrationTheory] [ArcTheory] {v : K → K}
    (h : UniformZ w v) (hp : ∀ x, Price 0 (difZ v x 1))
    (hd : High p (x - y)) : High p (v x - v y) := by
  have key {x y : K} (hlt : y < x) (hd : High p (x - y)) : High p (v x - v y) := by
    obtain ⟨m, _, e⟩ := IntegrationTheory.mean_valueZ hlt (h.lifts.restrict _)
      (fun z _ => ArcTheory.hasDifZ (h.holAt z) 1)
    rw [e]
    exact ((hp m).mul_high hd).mono (zero_add _).ge
  rcases lt_trichotomy y x with hl | rfl | hg
  · exact key hl hd
  · rw [sub_self]; exact High.zero
  · exact (key hg hd.sub_symm).sub_symm

structure SmoothUnit (w : ℝ) (v : K → K) : Prop extends UniformZ w v where
  unit (x : K) : ExactPrice 0 (v x)
  high {x y : K} {p : ℝ} : High p (x - y) → High p (v x - v y)

namespace SmoothUnit

variable {v v' : K → K}

lemma price (h : SmoothUnit w v) (x) : Price 0 (v x) := (h.unit x).price

lemma ne (h : SmoothUnit w v) (x) : v x ≠ 0 := (h.unit x).ne_zero

lemma mono (h : SmoothUnit w v) (hw : w ≤ b) : SmoothUnit b v :=
  ⟨h.toUniformZ.mono' hw, h.unit, h.high⟩

lemma mul (h : SmoothUnit w v) (h' : SmoothUnit w v') :
    SmoothUnit w (fun x => v x * v' x) where
  toUniformZ := h.toUniformZ.mul' h'.toUniformZ
  unit x := zero_add (0 : ℝ) ▸ (h.unit x).mul (h'.unit x)
  high hd := high_mul_sub (h.high hd) (h'.high hd) ((h.price _).mono (sub_self _).le) (h'.price _)

lemma inv [ArcTheory] (h : SmoothUnit w v) :
    SmoothUnit w (fun x => (v x)⁻¹) where
  toUniformZ := h.toUniformZ.inv h.unit
  unit x := neg_zero (G := ℝ) ▸ (h.unit x).inv
  high hd := by
    rw [inv_sub_inv (h.ne _) (h.ne _)]
    exact ((h.high hd).sub_symm.div ((h.unit _).mul (h.unit _)).low).mono (by simp)

lemma stretch (h : SmoothUnit w v) (hx : Price p x) (t) :
    Price p (x * v t) := mul_price_unit hx (h.price t)

lemma hol_stretch {F : K × K → KC}
    (h : SmoothUnit w v) (hx : Price (b - w) x)
    (hf : Hol F (rect b w (x * v t) t)) :
    Hol (fun z => F (z.1 * v z.2, z.2)) (rect b w x t) :=
  hf.comp ((Hol.id.fst.mul (hol_sec_angle (h.hol t))).pair Hol.id.snd)
    fun _ hz => ⟨high_mul_sub hz.1 (h.high hz.2) hx (h.price _), hz.2⟩

lemma of_reg [IntegrationTheory] [ArcTheory]
    (hr : Plane.Reg v w) (hb : Plane.LimitedSix v)
    (hu : ∀ x, Plane.Appreciable (v x)) : SmoothUnit w v where
  toUniformZ := hr.uniform
  unit x := (hu x).exactPrice
  high := high_diff hr.uniform (fun x => (hb.dif x).price)

end SmoothUnit

lemma hol_translate {F : K × K → KC}
    (hf : Hol F (rect b w (x + y) t)) :
    Hol (fun z => F (z.1 + y, z.2)) (rect b w x t) :=
  hf.comp ((Hol.id.fst.add (Hol.const y)).pair Hol.id.snd) fun _ hz =>
    ⟨show High b (_ - _) by rw [add_sub_add_right_eq_sub]; exact hz.1, hz.2⟩

/-! ## Lane coordinates -/

variable [Request] [Design] [Forecast] {s : Stage} {c : Cellar}

/-- Minimal environment used for lanes; this exposes the reciprocal units too. -/
structure Road (s : Stage) (w : ℝ) : Prop where
  nn : 0 ≤ w
  xi : SmoothUnit w s.ξ
  sign (t : K) : 0 < s.ξ t
  periodic : CircuitPeriodic s.ξ
  inv : SmoothUnit w (fun t => (s.ξ t)⁻¹)

section
variable [PlaneTheory] [ArcTheory] [IntegrationTheory]

lemma Env.road (e : Env s w c) : Road s w :=
  have h := SmoothUnit.of_reg e.plane.ξ_reg e.plane.bounds.ξ e.plane.bounds.ξ_unit
  ⟨e.pos.le, h, e.plane.ξ_pos, e.plane.ξ_reg.periodic, h.inv⟩

lemma Env.rho (e : Env s w c) : SmoothUnit w s.ρ :=
  SmoothUnit.of_reg e.plane.ρ_reg e.plane.bounds.ρ e.plane.bounds.ρ_unit

end

namespace Road

/-- Lane coordinate on the whole field. -/
def r (s : Stage) (X : K4) : K :=
  X 2 * (s.ξ (X 3))⁻¹

lemma mono (h : Road s w) (hw : w ≤ b) : Road s b :=
  ⟨h.nn.trans hw, h.xi.mono hw, h.sign, h.periodic, h.inv.mono hw⟩

lemma uniform_r (h : Road s w) : UniformZ w (r s) :=
  (UniformZ.id.apply 2).mul'
    (h.inv.toUniformZ.comp (UniformZ.id.apply 3) (fun _ _ hy => High.apply hy 3))

lemma still_r (h : Road s w) : Still (r s) :=
  still_rad.mul ((still_angle h.periodic).post (·⁻¹))

lemma lane_back (h : Road s w) (f) (x t : K) :
    lane s f (x * (s.ξ t)⁻¹, t) = onSlice f (x, t) := by
  change onSlice f (x * _ * _, _) = _
  rw [inv_mul_cancel_right₀ (h.xi.ne _)]

lemma lane_r (h : Road s w) (hf : Still f) (X : K4) :
    lane s f (r s X, X 3) = f X :=
  (h.lane_back f _ _).trans (hf.section_eq X)

lemma r_lane (h : Road s w) (x t : K) :
    r s (section4 (x * s.ξ t) t) = x :=
  mul_inv_cancel_right₀ (h.xi.ne _) x

lemma hol_slice (h : Road s w) (hx : Price (b - w) x)
    (hf : Hol (lane s f) (rect b w (x * (s.ξ t)⁻¹) t)) :
    Hol (onSlice f) (rect b w x t) :=
  (h.inv.hol_stretch hx hf).congr fun z _ => h.lane_back f z.1 z.2

lemma mid_iff (h : Road s w) : Mid w f ↔
    ∀ x, Price 0 x → ∀ t, Hol (lane s f) (rect w w x t) := by
  constructor
  · intro hf x hx t
    exact h.xi.hol_stretch (by rwa [sub_self]) (hf _ (h.xi.stretch hx t) t)
  · intro hf x hx t
    exact h.hol_slice (by rwa [sub_self]) (hf _ (h.inv.stretch hx t) t)

lemma lifts_lane (h : Road s w) (hf : Lifts f) : Lifts (lane s f) :=
  (liftsOn_section (.mul (.fst .id) ((LiftsOn.id.snd).post h.xi.lifts)) (.snd .id)).post hf

lemma hol_lane_D [ArcTheory] (h : Road s w) (hs : Still f)
    (hf : Hol (lane s f) (rect b w x t)) (i) :
    Hol (lane s (Cal.D i f)) (rect b w x t) := by
  let Z : Set K4 := {X | X 3 ∈ disc w t}
  have hZ : WideZ Z :=
    ⟨w, fun _ hx _ hy => (High.apply hy 3).sub_trans hx⟩
  have hr : Hol (r s) Z :=
    (Hol.id.apply 2).mul ((h.inv.hol t).comp (Hol.id.apply 3) (fun _ hx => hx))
  refine hol_chart_D wide_rect hZ (hol_section
    (Hol.id.fst.mul (hol_sec_angle (h.xi.hol t))) Hol.id.snd) (fun _ hz => hz.2)
    (hr.pair (Hol.id.apply 3)) (fun _ => Prod.ext (h.r_lane ..) rfl)
    (funext fun _ => (h.lane_r hs _).symm) hf i

lemma lane_supp (h : Road s w) (hf : Belt p f)
    (hn : lane s f (x, t) ≠ 0) : Price (-p) x := by
  rw [← h.r_lane x t]
  exact h.inv.stretch (hf _ hn) t

/-- Uniform regularity in raw coordinates follows from that in
lane coordinates; the cost difference is the belt width. -/
lemma uniform_raw (h : Road s w) (hp : 0 ≤ p)
    (hf : Still f) (hl : Lifts f) (hb : Belt p f)
    (hw : ∀ x t, Hol (lane s f) (rect w w x t)) :
    UniformZ (p + w) f := by
  refine ⟨hl, fun X => ?_⟩
  have hw' : w ≤ p + w := le_add_of_nonneg_left hp
  have hq : -p ≤ p + w := (neg_nonpos.mpr hp).trans (h.nn.trans hw')
  by_cases hx : Price (-p) (X 2)
  · have hr := (h.uniform_r.mono' hw').hol X
    refine ((hw (r s X) (X 3)).comp (hr.pair (Hol.id.apply 3)) ?_).congr
      (fun _ _ => h.lane_r hf _)
    intro Y hy
    have hd := High.apply hy 3
    exact ⟨high_mul_sub ((High.apply hy 2).mono hw') (h.inv.high hd)
      (by rwa [add_comm p, sub_add_eq_sub_sub, sub_self, zero_sub]) (h.inv.price _), hd.mono hw'⟩
  · exact (Hol.const 0).congr fun Y hy =>
      (hb.zero_at fun hY => hx (plus_price hY
        (((High.apply hy 2).price.mono hq).sub_symm))).symm

section
variable [IntegrationTheory]

lemma integrable_lane (h : Road s w) (hf : Lifts f) (hs : Short f) (t) :
    IntegrableZ (fun x => lane s f (x, t)) volumeZ := by
  obtain ⟨a, ha⟩ := hs
  have hb : Belt (-a) f := by unfold Belt; rwa [neg_neg]
  exact integrableZ_volumeZ.mpr
    ⟨(LiftsOn.id.pair (.const t)).post (h.lifts_lane hf), _, fun _ hn => h.lane_supp hb hn⟩

/-- Moment via integration on lanes. This makes angular regularity a
direct consequence of lane regularity. -/
lemma moment_lane (h : Road s w) (hf : Lifts f) (hs : Short f) (t) :
    moment f t = s.ξ t • ∫ᶻ x, lane s f (x, t) := by
  have e := IntegrationTheory.volumeZ_scale (integrable_normal hf hs t) (h.xi.ne t)
  have hc : Nat.card (Cart.Index K) = 1 := by
    change Nat.card Unit = _
    simp
  rw [abs_of_pos (h.sign t), hc, pow_one] at e
  refine e.symm.trans (congrArg _ (integralZ_congr fun x _ => ?_))
  rw [smul_eq_mul, mul_comm _ x]
  rfl

end

end Road

/-! ## Trails -/

omit [Request] [Design] [Forecast] in
lemma rect_mono {b' w'} (hb : b ≤ b') (hw : w ≤ w') :
    rect b' w' x t ⊆ rect b w x t :=
  fun _ hz => ⟨High.mono hz.1 hb, High.mono hz.2 hw⟩

namespace Trail

lemma zero : Trail s w b 0 := ⟨.zero, fun _ _ => Hol.const 0, fun _ _ => Hol.const 0⟩

lemma add (hf : Trail s w b f) (hg : Trail s w b g) : Trail s w b (f + g) where
  toJar := hf.toJar.add hg.toJar
  hol x t := (hf.hol x t).add (hg.hol x t)
  far h t := (hf.far h t).add (hg.far h t)

lemma scale (hf : Trail s w b f) (a : KC) : Trail s w b (a • f) where
  toJar := hf.toJar.scale a
  hol x t := (Hol.const a).mul (hf.hol x t)
  far h t := (Hol.const a).mul (hf.far h t)

lemma linear : Linear (Trail s w b) where
  zero := zero
  add := add
  scale a _ h := h.scale a

lemma sub (hf : Trail s w b f) (hg : Trail s w b g) : Trail s w b (f - g) := linear.sub hf hg

lemma mul (hf : Trail s w b f) (hg : Trail s w b g) : Trail s w b (f * g) where
  toJar := hf.toJar.mul_zero_label hg.toJar
  hol x t := (hf.hol x t).mul (hg.hol x t)
  far h t := (hf.far h t).mul (hg.far h t)

lemma mono (hf : Trail s w b f) (hb : b ≤ p) : Trail s w p f where
  toJar := hf.toJar
  hol := hf.hol
  far h t := (hf.far h t).mono (rect_mono hb le_rfl)

lemma closed : Closed s 0 (Trail s w b) := by
  intro f hf h
  exact ⟨hf, fun x t => h.hol _ (fun _ hg => hg.hol x t),
    fun hx t => h.hol _ (fun _ hg => hg.far hx t)⟩

lemma mid (hf : Trail s w b f) (h : Road s w) : Mid w f :=
  h.mid_iff.mpr fun x _ => hf.hol x

lemma radial (hf : Trail s w b f) (h : Road s w) : Trail s w b (rad f) where
  toJar := hf.toJar.radial
  hol x t := (Hol.id.fst.mul (hol_sec_angle (h.xi.hol t))).smul (hf.hol x t)
  far hx t := (Hol.id.fst.mul (hol_sec_angle (h.xi.hol t))).smul (hf.far hx t)

lemma angular (hf : Trail s w b f) (hu : UniformZ w u) (hp : CircuitPeriodic u) :
    Trail s w b (ang u f) where
  toJar := hf.toJar.angular hu hp
  hol x t := (hol_sec_angle (hu.hol t)).mul (hf.hol x t)
  far h t := (hol_sec_angle (hu.hol t)).mul (hf.far h t)

lemma D [ArcTheory] [TransferTheory] [FilterTheory] (hf : Trail s w b f) (h : Road s w)
    (i) : Trail s w b (Cal.D i f) where
  toJar := hf.toJar.D i
  hol x t := h.hol_lane_D hf.flo.still (hf.hol x t) i
  far hx t := h.hol_lane_D hf.flo.still (hf.far hx t) i

lemma narrow [IntegrationTheory] [GenericTheory] (hf : Trail s w b f) (h : Road s w) :
    Narrow w f where
  lifts := lifts_nint hf.reg.lifts hf.short
  hol t := by
    have hint := hol_integralZ (f := fun t x => lane s f (x, t))
      (fun x _ => (hf.hol x t).comp ((Hol.const x).pair Hol.id)
        (fun _ hz => ⟨(NearZ.disc ..).mem, hz⟩))
      (fun y _ => h.integrable_lane hf.reg.lifts hf.short y)
    exact ((h.xi.hol t).smul hint).congr fun _ _ =>
      (h.moment_lane hf.reg.lifts hf.short _).symm

lemma uniform (hf : Trail s w b f) (h : Road s w) : UniformZ (Soft.collar s + w) f :=
  h.uniform_raw (margins s).collar.le hf.flo.still hf.reg.lifts hf.sealed.belt hf.hol

/-- Trails can be built without a separate regularity estimate. -/
lemma make (h : Road s w) (hs : Still f) (hl : Lifts f) (hb : Sealed s f)
    (hw : ∀ x t, Hol (lane s f) (rect w w x t))
    (hf : ∀ x, ¬Price 0 x → ∀ t, Hol (lane s f) (rect b w x t)) :
    Trail s w b f where
  reg := ⟨_, h.uniform_raw (margins s).collar.le hs hl hb.belt hw⟩
  flo := hs.flo
  short := hb.short
  sealed := hb
  hol := hw
  far := hf _

end Trail

/-! ## Chamber comparisons -/

namespace Env

variable [PlaneTheory] [ArcTheory] [IntegrationTheory]

/-- At pitch `y`, the lane coordinate is (y + xρ/ξ). -/
lemma chamber_eq (e : Env s w c) (f y x t) :
    chamberSlice s y f (x, t) =
      lane s f (x * (s.ρ t * (s.ξ t)⁻¹) + y, t) := by
  change onSlice f (_, _) = onSlice f ((_ + y) * _, _)
  rw [add_mul, ← mul_assoc x, inv_mul_cancel_right₀ (e.road.xi.ne t), mul_comm x]

lemma trail_chamber (e : Env s w c)
    (hf : Trail s w b f) (hb : 0 ≤ b) (hy : c.chamber y)
    (hx : Price (b - w) x) (t) :
    Hol (chamberSlice s y f) (rect b w x t) := by
  have h := e.rho.mul e.road.inv
  have hz : ¬Price 0 (x * (s.ρ t * (s.ξ t)⁻¹) + y) := by
    intro hh
    have h1 : -s.bandN ≤ b - w := by
      rw [sub_eq_add_neg]
      exact (neg_le_neg e.le_n).trans (le_add_of_nonneg_left hb)
    apply e.far hy
    exact (add_sub_cancel_left _ y) ▸
      ((hh.mono (neg_nonpos.mpr (margins s).n.le)).sub ((h.stretch hx t).mono h1))
  exact (h.hol_stretch hx (hol_translate (hf.far hz t))).congr fun z _ =>
    (e.chamber_eq f y z.1 z.2).symm

lemma lane_eq (e : Env s w c) (f y x t) :
    lane s f (x, t) =
      chamberSlice s y f ((x - y) * (s.ρ t * (s.ξ t)⁻¹)⁻¹, t) := by
  rw [e.chamber_eq, inv_mul_cancel_right₀ ((e.rho.mul e.road.inv).ne t), sub_add_cancel]

lemma trail_of_chamber (e : Env s w c) (hf : Profile 0 f)
    (hb : 0 ≤ b) (hb' : b ≤ w) (hy : c.chamber y)
    (hol : ∀ x t, Hol (chamberSlice s y f) (rect b w x t))
    (supp : ∀ x t, chamberSlice s y f (x, t) ≠ 0 → Price 0 x) :
    Trail s w b f := by
  have h := e.rho.mul e.road.inv
  have hs (x t) (hn : lane s f (x, t) ≠ 0) : Price 0 (x - y) := by
    rw [e.lane_eq f y] at hn
    have := h.stretch (supp _ _ hn) t
    rwa [inv_mul_cancel_right₀ (h.ne t)] at this
  have hseal : Sealed s f := by
    refine ⟨_, (margins s).pitch_collar, fun X hn => ?_⟩
    rw [← e.road.lane_r hf.flo.still X] at hn
    have hp := plus_price (e.reach hy)
      ((hs _ _ hn).mono (neg_nonpos.mpr (margins s).pitch.le))
    unfold Road.r at hp
    have := e.road.xi.stretch hp (X 3)
    rwa [inv_mul_cancel_right₀ (e.road.xi.ne _)] at this
  have hh (x t) : Hol (lane s f) (rect b w x t) := by
    by_cases hx : Price 0 (x - y)
    · rw [sub_eq_add_neg] at hx
      refine (hol_translate (h.inv.hol_stretch (hx.mono (sub_nonpos.mpr hb')) (hol _ _))).congr ?_
      intro z _
      have := (e.lane_eq f y z.1 z.2).symm
      rw [sub_eq_add_neg] at this
      exact this
    · refine (Hol.const 0).congr fun z hz => Eq.symm (not_ne_iff.mp fun hn => hx ?_)
      exact (((High.price hz.1).mono hb).sub_symm).sub_trans (hs _ _ hn)
  exact ⟨⟨hf, hseal⟩, fun x t => (hh x t).mono (rect_mono hb' le_rfl), fun _ => hh _⟩

end Env

end

/-!
# Primitives in the soft sector

The soft slot uses radial integration towards one side (with
cutoff for localization on the other). This is particularly
convenient for angular control along the lanes:

* compare the primitive in lane coordinates with moving endpoints;
* transpose against angularly narrow test fields;
* propagate the width at MID also for this dual construction.

-/

open ZoomCalc
open scoped Matrix ComplexConjugate

variable [Zoom]

open Set Filter

variable {f g : Scalar} {l k : Label} {u : K → KC} {p q b w : ℝ}
variable {o x y t : K}

/-! ## Parametrized primitive -/

section
variable [IntegrationTheory]
variable {F : K × K → KC}

lemma hol_local_int (hl : Lifts F) (hf : Hol F (rect b w x t)) :
    Hol (fun z => ∫ᶻ r in x..z.1, F (r, z.2)) (rect b w x t) := by
  intro γ hγ hm
  refine IntegrationTheory.arc_boxZ (Arc.const x) hγ.fst
    (fun _ _ => (LiftsOn.id.pair (.const _)).post hl) ?_
  intro r hr
  have hp : Price 0 r := by
    rw [unitZ_set_k] at hr
    exact Price.one.of_le hr.1 hr.2
  have e (z : K) : Cart.boxMap x z r = x + (z - x) * r := Cart.coord_boxMap x z r ()
  simp only [e]
  refine hf (((Arc.const x).add ((hγ.fst.sub (.const x)).mul (.const r))).pair hγ.snd) ?_
  intro z hz
  refine ⟨show High b (_ - _) from ?_, (hm hz).2⟩
  rw [add_sub_cancel_left]
  exact (High.mul_price (hm hz).1 hp).mono (add_zero _).ge

lemma hol_above (hl : Lifts F) {a x : K}
    (hf : ∀ r ∈ uIcc a x, Hol (fun u => F (r, u)) (disc w t)) :
    Hol (fun u => ∫ᶻ r in a..x, F (r, u)) (disc w t) :=
  hol_integralZ (by simpa only [boxZ_set_k] using hf)
    fun _ _ => ((LiftsOn.id.pair (.const _)).post hl).integrableZ

lemma hol_prim {a : K} (hl : Lifts F) (hf : Hol F (rect b w x t))
    (hx : Hol (fun u => ∫ᶻ r in a..x, F (r, u)) (disc w t)) :
    Hol (fun z => ∫ᶻ r in a..z.1, F (r, z.2)) (rect b w x t) :=
  ((hol_sec_angle hx).add (hol_local_int hl hf)).congr fun _ _ =>
    IntegrationTheory.boxZ_add_k ((LiftsOn.id.pair (.const _)).post hl)

lemma reg_prim (hf : Reg F) (a : K) :
    Reg (fun z : K × K => ∫ᶻ r in a..z.1, F (r, z.2)) := by
  obtain ⟨w, hf⟩ := hf
  refine ⟨w, IntegrationTheory.liftsOn_boxZ (.const _) (.fst .id)
    ((LiftsOn.id.snd.pair LiftsOn.id.fst.snd).post hf.lifts), ?_⟩
  rintro ⟨x, t⟩
  have e : disc w (x, t) = rect w w x t :=
    Set.ext fun _ => ⟨fun h => ⟨High.fst h, High.snd h⟩, fun h => High.pair h.1 h.2⟩
  rw [e]
  exact hol_prim hf.lifts (e ▸ hf.hol (x, t))
    (hol_above hf.lifts (fun r _ => (hf.fix_fst r).hol t))

end

/-! ## Cutoffs -/

lemma opp_sign (ho : Soft.Sign o) : Soft.Sign (-o) := by
  rcases ho with rfl|rfl
  · right; rfl
  · left; exact neg_neg _

lemma abs_sign (ho : Soft.Sign o) : |o| = 1 := by rcases ho with rfl|rfl <;> simp

lemma price_sign (ho : Soft.Sign o) : Price 0 o := sign_unit ho

variable [Request] [Design] [Forecast] {s : Stage} {c : Cellar}

lemma Sealed.belt_pos (hf : Sealed s f) :
    ∃ p, 0 ≤ p ∧ p < Soft.collar s ∧ Belt p f :=
  let ⟨_, hp, h⟩ := hf.exists_belt
  ⟨_, le_max_left .., max_lt (margins s).collar hp, h.mono (le_max_right ..)⟩

lemma Road.price_r (h : Road s w) {X : K4} (hp : Price p (X 2)) :
    Price p (Road.r s X) := h.inv.stretch hp _

lemma Road.of_price_r (h : Road s w) {X} (hp : Price p (Road.r s X)) :
    Price p (X 2) := by
  have := h.xi.stretch hp (X 3)
  rwa [r, inv_mul_cancel_right₀ (h.xi.ne _)] at this

/-- Lane width condition without the belt support. -/
structure Rope (s : Stage) (w b : ℝ) (f : Scalar) : Prop where
  still : Still f
  lifts : Lifts f
  hol (x t : K) : Hol (lane s f) (rect w w x t)
  far {x : K} : ¬Price 0 x → ∀ t, Hol (lane s f) (rect b w x t)

lemma Trail.rope (hf : Trail s w b f) : Rope s w b f :=
  ⟨hf.flo.still, hf.reg.lifts, hf.hol, hf.far⟩

lemma Rope.trail (hf : Rope s w b f) (h : Road s w) (hb : Sealed s f) :
    Trail s w b f := .make h hf.still hf.lifts hb hf.hol (fun _ => hf.far)

lemma Rope.mul (hf : Rope s w b f) (hg : Rope s w b g) :
    Rope s w b (f * g) where
  still := hf.still.mul hg.still
  lifts := hf.lifts.mul hg.lifts
  hol x t := (hf.hol x t).mul (hg.hol x t)
  far hx t := (hf.far hx t).mul (hg.far hx t)

lemma Rope.mul_trail (hf : Rope s w b f) (h : Road s w) (hg : Trail s w b g) :
    Trail s w b (f * g) := (hf.mul hg.rope).trail h (hg.sealed.mul _)

/-- Lane step cutting in either direction. -/
def flag (s : Stage) (o a : K) : Scalar :=
  fun X => K.smoothTransition (a + o * Road.r s X)

lemma price_flag (s : Stage) (o a : K) : Price 0 (flag s o a) :=
  fun _ => (Price.smoothTransition _).ofK

lemma flag_zero {a X} (hz : a + o * Road.r s X ≤ 0) :
    flag s o a X = 0 := (KC.ofK_eq_zero _).mpr (K.smoothTransition.zero_of_nonpos hz)

lemma flag_one {a X} (hz : 1 ≤ a + o * Road.r s X) :
    flag s o a X = 1 := (KC.ofK_eq_one _).mpr (K.smoothTransition.one_of_one_le hz)

lemma Road.lane_flag (h : Road s w) (o a x t) :
    lane s (flag s o a) (x, t) = (K.smoothTransition (a + o * x) : KC) := by
  rw [lane, onSlice, flag, h.r_lane]

section
variable [ElemTheory]

lemma Road.rope_flag (h : Road s w) (hb : 0 ≤ b) (ho : Soft.Sign o) (a) :
    Rope s w b (flag s o a) := by
  have key (x t : K) : Hol (lane s (flag s o a)) (rect 0 w x t) := by
    refine ((UniformZ.smoothTransition.ofK.hol (a + o * x)).comp
      ((Hol.const a).add ((Hol.const o).mul Hol.id.fst)) ?_).congr
      (fun _ _ => (h.lane_flag ..).symm)
    intro z hz
    change High 0 (a + _ - _)
    rw [add_sub_add_left_eq_sub, ← mul_sub]
    exact ((price_sign ho).mul_high hz.1).mono (zero_add _).ge
  exact ⟨h.still_r.post (fun x => (K.smoothTransition (a + o * x) : KC)),
    ((LiftsOn.const a).add ((LiftsOn.const o).mul h.uniform_r.lifts)).post
      UniformZ.smoothTransition.ofK.lifts,
    fun x t => (key x t).mono (rect_mono h.nn le_rfl),
    fun _ t => (key _ t).mono (rect_mono hb le_rfl)⟩

/-- A cutoff between two belts. -/
lemma Road.pad (h : Road s w) (hb : 0 ≤ b) (hp : 0 ≤ p) (hq : p < q)
    (hq' : q < Soft.collar s) :
    ∃ χ, Trail s w b χ ∧ Belt q χ ∧ (∀ X, Price (-p) (X 2) → χ X = 1) := by
  let a : K := mon (-q)
  let χ := flag s 1 a * flag s (-1) a
  have belt : Belt q χ := by
    intro X hn
    change flag s 1 a X * flag s (-1) a X ≠ 0 at hn
    have hlo := lt_of_not_ge (fun h => (mul_ne_zero_iff.mp hn).1 (flag_zero h))
    have hhi := lt_of_not_ge (fun h => (mul_ne_zero_iff.mp hn).2 (flag_zero h))
    rw [one_mul, add_comm, ← neg_lt_iff_pos_add] at hlo
    rw [neg_one_mul, ← sub_eq_add_neg, sub_pos] at hhi
    exact h.of_price_r (Price.of_mon (abs_le.mpr ⟨hlo.le, hhi.le⟩))
  refine ⟨χ, ((h.rope_flag hb (.inl rfl) a).mul (h.rope_flag hb (.inr rfl) a)).trail h
    ⟨_, hq', belt⟩, belt, ?_⟩
  intro X hx
  have he {o} (ho : Soft.Sign o) : flag s o a X = 1 := by
    apply flag_one
    apply sub_le_iff_le_add.mp
    exact (le_abs_self _).trans (High.abs_lt_mon
      ⟨_, neg_lt_neg hq, (Price.one.mono (neg_nonpos.mpr hp)).sub
        (pmul (price_sign ho) (h.price_r hx))⟩).le
  dsimp only [χ, Pi.mul_apply]
  rw [he (.inl rfl), he (.inr rfl), one_mul]

/-- Rope multipliers can be used on a compact product. The product
is unchanged after trimming the multiplier to the class of trails. -/
lemma Rope.trim (hf : Rope s w b f) (h : Road s w) (hb : 0 ≤ b)
    (hg : Sealed s (f * g)) : ∃ f', Trail s w b f' ∧ f * g = f' * g := by
  obtain ⟨p, hp, hp', ha⟩ := hg.belt_pos
  obtain ⟨_, hq, hq'⟩ := exists_between hp'
  obtain ⟨χ, hχ, _, he⟩ := h.pad hb hp hq hq'
  refine ⟨_, hf.mul_trail h hχ, ?_⟩
  rw [mul_comm f χ, mul_assoc]
  funext X
  rw [Pi.mul_apply χ]
  by_cases hz : (f * g) X = 0
  · rw [hz, mul_zero]
  · rw [he _ (ha X hz), one_mul]

end

/-! ## Pour: the primitive before cutting -/

def width (s : Stage) : K := mon (-Soft.collar s)

def edge (s : Stage) (o : K) := o * width s

def pour (s : Stage) (o : K) (f : Scalar) : Scalar :=
  fun X => ∫ᶻ x in edge s o..X 2, f (Function.update X 2 x)

lemma roll_eq (s : Stage) (o f) : Soft.roll s o f = flag s o 3 * pour s o f := by
  funext X
  rw [Soft.roll, Soft.lane, div_eq_mul_inv, KC.smul_def]
  rfl

lemma pour_zero (s : Stage) (o) : pour s o 0 = 0 :=
  funext fun _ => integralZ_zero _

lemma pour_add (s : Stage) (o f g) : pour s o (f + g) = pour s o f + pour s o g := by
  funext X
  simp only [pour, Pi.add_apply, integralZ_add]

lemma pour_sub (s : Stage) (o f g) : pour s o (f - g) = pour s o f - pour s o g := by
  funext X
  simp only [pour, Pi.sub_apply, integralZ_sub]

lemma pour_smul (s : Stage) (o) (a : KC) (f) : pour s o (a • f) = a • pour s o f :=
  funext fun X => int_mul _ a (fun x => f (Function.update X 2 x))

lemma roll_zero (s : Stage) (o) : Soft.roll s o 0 = 0 := by rw [roll_eq, pour_zero, mul_zero]

lemma roll_add (s : Stage) (o f g) :
    Soft.roll s o (f + g) = Soft.roll s o f + Soft.roll s o g := by
  rw [roll_eq, roll_eq, roll_eq, pour_add, mul_add]

lemma roll_sub (s : Stage) (o f g) :
    Soft.roll s o (f - g) = Soft.roll s o f - Soft.roll s o g := by
  rw [roll_eq, roll_eq, roll_eq, pour_sub, mul_sub]

lemma roll_smul (s : Stage) (o) (a : KC) (f) : Soft.roll s o (a • f) = a • Soft.roll s o f := by
  rw [roll_eq, roll_eq, pour_smul, mul_smul_comm]

lemma still_pour (s : Stage) (o) (hf : Still f) : Still (pour s o f) := by
  intro X y u k hk
  rw [pour, pour, show (X + shift4 y u k) 2 = X 2 from add_zero _]
  refine integralZ_congr fun x _ => ?_
  refine Eq.trans (congrArg f ?_) (hf _ y u k hk)
  funext i
  rw [Pi.add_apply]
  by_cases hi : i = 2
  · rw [hi, Function.update_self, Function.update_self]
    exact (add_zero _).symm
  · rw [Function.update_of_ne hi, Function.update_of_ne hi, Pi.add_apply]

lemma pour_section (s : Stage) (o f x t) :
    pour s o f (section4 x t) = ∫ᶻ u in edge s o..x, f (section4 u t) := by
  rw [pour]
  refine integralZ_congr fun y _ => congrArg f ?_
  funext i
  fin_cases i <;> simp [section4]

lemma reg_pour [IntegrationTheory] (s : Stage) (o) (hf : Reg f) (hs : Still f) :
    Reg (pour s o f) := by
  obtain ⟨b, h⟩ := reg_prim hf.sec (edge s o)
  have hc : UniformZ b (fun X : K4 => (X 2, X 3)) :=
    (UniformZ.id.apply 2).pair (UniformZ.id.apply 3)
  refine (Reg.of_uniform (h.comp hc (fun _ _ hy => (High.apply hy 2).pair (High.apply hy 3)))).cong
    (fun X => ?_)
  exact (pour_section ..).symm.trans ((still_pour s o hs).section_eq X)

/-! ## Tail geometry -/

lemma width_pos (s : Stage) : 0 < width s := mon_pos _

lemma edge_oriented (ho : Soft.Sign o) : o * edge s o = width s := by
  rcases ho with rfl|rfl <;> simp [edge]

lemma abs_edge (ho : Soft.Sign o) : |edge s o| = width s := by
  rw [edge, abs_mul, abs_sign ho, one_mul, abs_of_pos (width_pos s)]

lemma Sealed.high (hf : Sealed s f) {X} (hn : f X ≠ 0) :
    High (-Soft.collar s) (X 2) :=
  let ⟨_, hp, h⟩ := hf.exists_belt
  ⟨_, neg_lt_neg hp, h X hn⟩

lemma Sealed.inside (hf : Sealed s f) {X} (hn : f X ≠ 0) :
    |X 2| < width s := (hf.high hn).abs_lt_mon

lemma Sealed.zero_edge (hf : Sealed s f) (ho : Soft.Sign o) (t) :
    f (section4 (edge s o) t) = 0 :=
  not_ne_iff.mp fun hn => (hf.inside hn).ne (abs_edge ho)

omit [Request] [Design] [Forecast] in
lemma inward {a b z : K} (ho : Soft.Sign o) (hz : z ∈ uIcc a b)
    (h : o * z < o * a) : o * b ≤ o * z := by
  rcases ho with rfl|rfl
  · rw [one_mul, one_mul] at h ⊢
    exact (min_le_iff.mp hz.1).resolve_left h.not_ge
  · rw [neg_one_mul, neg_one_mul, neg_lt_neg_iff] at h
    rw [neg_one_mul, neg_one_mul, neg_le_neg_iff]
    exact (le_max_iff.mp hz.2).resolve_left h.not_ge

omit [Request] [Design] [Forecast] in
lemma oriented_le (ho : Soft.Sign o) (x) : o * x ≤ |x| := by
  rcases ho with rfl|rfl
  · rw [one_mul]; exact le_abs_self _
  · rw [neg_one_mul]; exact neg_le_abs _

lemma pour_support (hf : Sealed s f) (ho : Soft.Sign o) {X}
    (hn : pour s o f X ≠ 0) :
    ∃ x, f (Function.update X 2 x) ≠ 0 ∧ o * X 2 ≤ o * x := by
  by_contra nh
  apply hn
  refine (integralZ_congr ?_).trans (integralZ_zero _)
  intro x hx
  by_contra h
  apply nh
  have hlt := hf.inside h
  rw [Function.update_self] at hlt
  rw [boxZ_set_k] at hx
  exact ⟨x, h, inward ho hx ((oriented_le ho x).trans_lt
    ((edge_oriented ho).symm ▸ hlt))⟩

def Side (s : Stage) (o : K) (f : Scalar) : Prop :=
  ∃ p, p < Soft.collar s ∧ ∀ X, f X ≠ 0 → 0 ≤ o * X 2 → Price (-p) (X 2)

lemma Side.sealed (hf : Side s o f) (hg : Side s (-o) g) :
    Sealed s (f * g) := by
  obtain ⟨_, hp, hf⟩ := hf
  obtain ⟨_, hq, hg⟩ := hg
  refine ⟨_, max_lt hp hq, fun X hn => ?_⟩
  obtain ⟨hx, hy⟩ := mul_ne_zero_iff.mp hn
  rcases le_total 0 (o * X 2) with h|h
  · exact (hf X hx h).mono (neg_le_neg (le_max_left ..))
  · exact (hg X hy (by rw [neg_mul]; exact neg_nonneg.mpr h)).mono
      (neg_le_neg (le_max_right ..))

lemma Sealed.side_pour (hf : Sealed s f) (ho : Soft.Sign o) :
    Side s o (pour s o f) := by
  obtain ⟨_, hp, hb⟩ := hf.exists_belt
  refine ⟨_, hp, fun X hn hlo => ?_⟩
  obtain ⟨_, hx, hi⟩ := pour_support hf ho hn
  have h := hb _ hx
  rw [Function.update_self] at h
  refine h.of_abs_le ?_
  rw [← one_mul |X 2|, ← abs_sign ho, ← abs_mul, abs_of_nonneg hlo]
  exact hi.trans (oriented_le ho _)

lemma Road.side_flag (h : Road s w) (ho : Soft.Sign o) :
    Side s (-o) (flag s o 3) := by
  refine ⟨_, (margins s).collar, fun X hn hlo => ?_⟩
  rw [neg_zero]
  apply h.of_price_r
  have hlo' : 0 ≤ -o * r s X := by
    rw [r, ← mul_assoc]
    exact mul_nonneg hlo (inv_nonneg.mpr (h.sign _).le)
  have hhi := lt_of_not_ge (fun hz => hn (flag_zero hz))
  have hhi' : -o * r s X < 3 := by rwa [neg_mul, neg_lt_iff_pos_add]
  refine ((Price.ofNat 3).of_le hlo' hhi'.le).of_abs_le ?_
  rw [abs_mul, abs_neg, abs_sign ho, one_mul]

lemma Road.sealed_roll (h : Road s w) (ho : Soft.Sign o) (hf : Sealed s f) :
    Sealed s (Soft.roll s o f) := by
  rw [roll_eq, mul_comm]
  exact (hf.side_pour ho).sealed (h.side_flag ho)

section
variable [IntegrationTheory]

lemma Jar.roll [ElemTheory] (hf : Jar s 0 f) (h : Road s w) (ho : Soft.Sign o) :
    Jar s 0 (Soft.roll s o f) := by
  have hs := h.sealed_roll ho hf.sealed
  rw [roll_eq] at hs ⊢
  refine ⟨?_, hs⟩
  obtain ⟨_, hχ, e⟩ := (h.rope_flag h.nn ho 3).trim h h.nn hs
  rw [e]
  exact hχ.toProfile.mul_still (still_pour s o hf.flo.still) (reg_pour s o hf.reg hf.flo.still)

variable [GenericTheory]

lemma Jar.price_roll (hf : Jar s 0 f) (h : Road s w) (ho : Soft.Sign o)
    (hp : Price (p + Soft.collar s) f) : Price p (Soft.roll s o f) := by
  intro X
  by_cases hz : Soft.roll s o f X = 0
  · rw [hz]; exact Price.zero
  have hx := (h.sealed_roll ho hf.sealed).belt X hz
  rw [roll_eq, Pi.mul_apply, ← (still_pour s o hf.flo.still).section_eq X, pour_section]
  have hm : Price (-Soft.collar s) (boxZ (edge s o) (X 2)).mass := by
    rw [boxZ_mass_k]
    exact hx.sub (pmul (price_sign ho) (Price.mon _))
  exact (((price_flag s o 3).apply X).mul (price_integralZ_finite hm
    ((liftsOn_section .id (.const _)).post hf.reg.lifts) (fun _ _ => hp.apply _))).mono (by
      rw [zero_add, add_comm p, neg_add_cancel_left])

lemma Approx.roll {P Q : Class} (ha : Approx P f) (hf : Jar s 0 f) (h : Road s w) (ho : Soft.Sign o)
    (hp : ∀ g, P g → Jar s 0 g) (hq : ∀ g, P g → Approx Q (Soft.roll s o g)) :
    Approx Q (Soft.roll s o f) := by
  refine ha.map _ (fun p => ⟨p + Soft.collar s, ?_⟩) hq
  intro g hg hfg
  rw [← roll_sub]
  exact (hf.sub (hp g hg)).price_roll h ho hfg

end

/-! ## Changing the integration endpoint -/

variable [IntegrationTheory]

lemma pour_section_add (s : Stage) (o) (hl : Lifts f) (x y t) :
    pour s o f (section4 x t) + (∫ᶻ u in x..y, f (section4 u t)) =
      pour s o f (section4 y t) := by
  rw [pour_section, pour_section]
  exact IntegrationTheory.boxZ_add_k ((liftsOn_section .id (.const t)).post hl)

omit [IntegrationTheory] in
lemma pour_zero_at (hf : Sealed s f) (ho : Soft.Sign o)
    (hy : ∀ u, f (section4 u t) ≠ 0 → o * u < o * y) :
    pour s o f (section4 y t) = 0 := by
  by_contra hn
  obtain ⟨_, hne, hi⟩ := pour_support hf ho hn
  refine hi.not_gt (hy _ ?_)
  convert hne using 2
  funext i
  fin_cases i <;> simp [section4]

lemma lane_pour_add (s : Stage) (o) (hl : Lifts f) (x y t) :
    lane s (pour s o f) (x, t) + s.ξ t • (∫ᶻ u in x..y, lane s f (u, t)) =
      lane s (pour s o f) (y, t) := by
  have e := IntegrationTheory.boxZ_scale (a := x) (b := y) (c := s.ξ t)
    ((liftsOn_section .id (.const t)).post hl)
  have hc : Nat.card (Cart.Index K) = 1 := by
    change Nat.card Unit = _
    simp
  simp only [hc, pow_one, smul_eq_mul (α := K), mul_comm (s.ξ t)] at e
  simp only [lane, onSlice]
  rw [e]
  exact pour_section_add s o hl ..

omit [IntegrationTheory] in
lemma Road.lane_pour_zero (h : Road s w) (hf : Sealed s f) (ho : Soft.Sign o)
    (hy : ∀ u, lane s f (u, t) ≠ 0 → o * u < o * y) :
    lane s (pour s o f) (y, t) = 0 := by
  apply pour_zero_at hf ho
  intro u hu
  have := hy (u * (s.ξ t)⁻¹) (by rw [h.lane_back]; exact hu)
  rwa [← mul_assoc, ← div_eq_mul_inv, div_lt_iff₀ (h.sign _), mul_assoc] at this

omit [IntegrationTheory] in
lemma Road.lane_pour_edge (h : Road s w) (hf : Sealed s f) (ho : Soft.Sign o) (t) :
    lane s (pour s o f) (edge s o, t) = 0 := by
  apply h.lane_pour_zero hf ho
  intro u hn
  obtain ⟨_, hp, hb⟩ := hf.exists_belt
  rw [edge_oriented ho]
  exact (oriented_le ho u).trans_lt (High.abs_lt_mon
    ⟨_, neg_lt_neg hp, h.lane_supp hb hn⟩)

lemma Road.hol_pour (h : Road s w) (hl : Lifts f) (o)
    (hx : Hol (lane s f) (rect b w x t))
    (hv : Hol (fun t => lane s (pour s o f) (x, t)) (disc w t)) :
    Hol (lane s (pour s o f)) (rect b w x t) :=
  ((hol_sec_angle hv).add ((hol_sec_angle (h.xi.hol t)).smul
    (hol_local_int (h.lifts_lane hl) hx))).congr fun _ _ => lane_pour_add s o hl ..

lemma Road.hol_pour_move (h : Road s w) (hl : Lifts f) (o)
    (hy : Hol (fun t => lane s (pour s o f) (y, t)) (disc w t))
    (hx : ∀ r ∈ uIcc y x, Hol (fun t => lane s f (r, t)) (disc w t)) :
    Hol (fun t => lane s (pour s o f) (x, t)) (disc w t) :=
  (hy.add ((h.xi.hol t).smul (hol_above (h.lifts_lane hl) hx))).congr
    fun _ _ => lane_pour_add s o hl ..

omit [IntegrationTheory] [Request] [Design] [Forecast] in
lemma hol_vertical {F : K × K → KC} (hf : Hol F (rect b w x t)) :
    Hol (fun t => F (x, t)) (disc w t) :=
  hf.comp ((Hol.const x).pair Hol.id) fun _ hz => ⟨(NearZ.disc ..).mem, hz⟩

lemma Trail.rope_pour (hf : Trail s w b f) (h : Road s w) (ho : Soft.Sign o) :
    Rope s w b (pour s o f) := by
  have hv (x t) : Hol (fun t => lane s (pour s o f) (x, t)) (disc w t) :=
    h.hol_pour_move hf.reg.lifts o
      ((Hol.const 0).congr (fun _ _ => (h.lane_pour_edge hf.sealed ho _).symm))
      (fun _ _ => hol_vertical (hf.hol _ _))
  exact ⟨still_pour s o hf.flo.still, (reg_pour s o hf.reg hf.flo.still).lifts,
    fun x t => h.hol_pour hf.reg.lifts o (hf.hol x t) (hv x t),
    fun hx t => h.hol_pour hf.reg.lifts o (hf.far hx t) (hv _ t)⟩

lemma Trail.roll [ElemTheory] (hf : Trail s w b f) (h : Road s w) (hb : 0 ≤ b)
    (ho : Soft.Sign o) : Trail s w b (Soft.roll s o f) := by
  have hs := h.sealed_roll ho hf.sealed
  rw [roll_eq] at hs ⊢
  exact ((h.rope_flag hb ho 3).mul (hf.rope_pour h ho)).trail h hs

/-! ## Narrow pairings also control MID for primitives -/

lemma pour_offset (hf : Sealed s f) (ho : Soft.Sign o) (hl : Lifts f) (x t) :
    pour s o f (section4 x t) =
      pour s (-o) f (section4 x t) - o • moment f t := by
  have hm : moment f t = pour s (-1) f (section4 (edge s 1) t) := by
    rw [pour_section, edge, edge, neg_one_mul, one_mul]
    have hle := ((neg_neg_of_pos (width_pos s)).trans (width_pos s)).le
    refine IntegrationTheory.volumeZ_eq_boxZ ((liftsOn_section .id (.const t)).post hl)
      (fun _ => hle) ?_
    intro y hn
    rw [boxZ_set_k, uIcc_of_le hle]
    exact abs_le.mp (hf.inside hn).le
  have e := pour_section_add s (-1) hl (edge s 1) x t
  rw [← hm, ← pour_section] at e
  rcases ho with rfl|rfl
  · rw [← e, one_smul, add_sub_cancel_left]
  · rw [neg_neg, neg_one_smul, sub_neg_eq_add, ← e, add_comm]

omit [IntegrationTheory] [Request] [Design] [Forecast] in
lemma price_uIcc (hx : Price 0 x) (hy : Price 0 y) {z} (hz : z ∈ uIcc x y) : Price 0 z := by
  rcases le_total 0 z with h|h
  · rcases le_max_iff.mp hz.2 with hu|hu
    · exact hx.of_le h hu
    · exact hy.of_le h hu
  · rcases min_le_iff.mp hz.1 with hl|hl
    · exact hx.of_abs_le (by rw [abs_of_nonpos h]; exact (neg_le_neg hl).trans (neg_le_abs _))
    · exact hy.of_abs_le (by rw [abs_of_nonpos h]; exact (neg_le_neg hl).trans (neg_le_abs _))

lemma Road.hol_pour_move_mid (h : Road s w) (hl : Lifts f) (hm : Mid w f) (o)
    (hx : Price 0 x) (hy : Price 0 y)
    (hv : Hol (fun t => lane s (pour s o f) (y, t)) (disc w t)) :
    Hol (fun t => lane s (pour s o f) (x, t)) (disc w t) :=
  h.hol_pour_move hl o hv fun _ hz =>
    hol_vertical (h.mid_iff.mp hm _ (price_uIcc hy hx hz) t)

/-- The dual condition on moments used in the soft case. -/
def Tests (s : Stage) (w : ℝ) (f : Scalar) :=
  ∀ ⦃g⦄, Trail s w 0 g → Narrow w (f * g)

section
variable [ElemTheory]

omit [IntegrationTheory] in
lemma Tests.rope (hf : Tests s w f) (h : Road s w) (hs : Sealed s f) (hg : Rope s w 0 g) :
    Narrow w (g * f) := by
  obtain ⟨_, ht, e⟩ := hg.trim h le_rfl (hs.mul g)
  rw [e, mul_comm]
  exact hf ht

omit [IntegrationTheory] [ElemTheory] in
lemma Rope.mid (hf : Rope s w b f) (h : Road s w) :
    Mid w f := h.mid_iff.mpr fun x _ => hf.hol x

lemma Tests.mid_pour (hf : Tests s w f) (h : Road s w) (hs : Sealed s f)
    (hl : Lifts f) (hm : Mid w f) (ho : Soft.Sign o) :
    Mid w (pour s o f) := by
  apply h.mid_iff.mpr
  intro x hx t
  apply h.hol_pour hl o (h.mid_iff.mp hm x hx t)
  -- Split via an outward step, which is zero on the inward side and
  -- one on the outward side except within bounded lane coordinate.
  let g := flag s o 0 * f
  have ht := h.rope_flag (le_refl 0) ho 0
  have sl : Sealed s g := hs.mul _
  have ll : Lifts g := ht.lifts.mul hl
  have ml : Mid w g := (ht.mid h).mul hm
  -- Therefore pouring g to the origin amounts to taking its moment.
  have hv : Hol (fun t => lane s (pour s o g) (x, t)) (disc w t) := by
    refine h.hol_pour_move_mid ll ml o hx (y := 0) Price.zero ?_
    have hn : UniformZ w (moment g) := hf.rope h hs ht
    refine ((Hol.const (-o)).smul (hn.hol t)).congr fun u _ => Eq.symm ?_
    have hz : lane s (pour s (-o) g) (0, u) = 0 := by
      refine h.lane_pour_zero sl (opp_sign ho) ?_
      intro y hn'
      change lane s (flag s o 0) (y, u) * lane s f (y, u) ≠ 0 at hn'
      rw [h.lane_flag, zero_add] at hn'
      rw [mul_zero, neg_mul, neg_lt_zero]
      exact lt_of_not_ge fun h => hn' (by
        rw [K.smoothTransition.zero_of_nonpos h, KC.ofK_zero, zero_mul])
    simp only [lane, onSlice] at hz ⊢
    rw [pour_offset sl ho ll, hz, zero_sub, neg_smul]
  -- For the remainder it is enough to integrate from lane coordinate o.
  have hv' : Hol (fun t => lane s (pour s o (f - g)) (x, t)) (disc w t) := by
    refine h.hol_pour_move_mid (hl.sub ll) (Mid.linear.sub hm ml) o hx (price_sign ho) ?_
    have sr : Sealed s (f - g) := by
      rw [sub_eq_add_neg]
      exact hs.add (sl.cut fun _ hz => by rw [Pi.neg_apply, hz, neg_zero])
    refine (Hol.const 0).congr fun u _ => Eq.symm (h.lane_pour_zero sr ho ?_)
    intro y hn
    have e : o * o = 1 := by rcases ho with rfl|rfl <;> simp
    rw [e]
    refine lt_of_not_ge fun hh => hn ?_
    change lane s f (y, u) - lane s (flag s o 0) (y, u) * lane s f (y, u) = 0
    rw [h.lane_flag, zero_add, K.smoothTransition.one_of_one_le hh, KC.ofK_one, one_mul, sub_self]
  rw [pour_sub] at hv'
  exact (hv'.add hv).congr fun _ _ => sub_add_cancel _ _

end

/-! ## Transposing the primitive -/

variable [ArcTheory]

lemma Jar.D_pour (hf : Jar s 0 f) (o) : Cal.D 2 (pour s o f) = f := by
  have hp := reg_pour s o hf.reg hf.flo.still
  refine ((still_pour s o hf.flo.still).D 2).flo.ext_section hf.flo fun x t => ?_
  rw [← (hasDifZ_x hp x t).difZ]
  simp only [pour_section]
  exact (IntegrationTheory.hasDifZ_primitive ((liftsOn_section .id (.const t)).post hf.reg.lifts)
    (subset_univ _) NearZ.univ).difZ

variable [TransferTheory] [FilterTheory]

lemma Jar.pour_D (hf : Jar s 0 f) (ho : Soft.Sign o) :
    pour s o (Cal.D 2 f) = f := by
  refine (still_pour s o (hf.flo.still.D 2)).flo.ext_section hf.flo fun x t => ?_
  rw [pour_section, IntegrationTheory.integralZ_eq_sub
    ((liftsOn_section .id (.const t)).post hf.reg.lifts)
    ((liftsOn_section .id (.const t)).post (hf.reg.D 2).lifts)
    (fun _ _ => hasDifZ_x hf.reg _ _),
    hf.sealed.zero_edge ho, sub_zero]

lemma Jar.roll_D (hf : Jar s 0 f) (ho : Soft.Sign o) :
    Soft.roll s o (Cal.D 2 f) = flag s o 3 * f := by
  rw [roll_eq, hf.pour_D ho]

lemma Jar.transpose (hf : Jar s 0 f) (hg : Jar s 0 g) (ho : Soft.Sign o) :
    moment (pour s o f * g) = -moment (f * pour s (-o) g) := by
  have hs := (hf.sealed.side_pour ho).sealed (hg.sealed.side_pour (opp_sign ho))
  have rf := reg_pour s o hf.reg hf.flo.still
  have rg := reg_pour s (-o) hg.reg hg.flo.still
  have e := moment_radial (rf.mul rg) hs.short
  rw [D_mul rf rg, hf.D_pour, hg.D_pour, moment_add] at e
  exact eq_neg_of_add_eq_zero_right e

lemma Tests.roll [ElemTheory] (hf : Tests s w f) (h : Road s w)
    (hj : Jar s 0 f) (ho : Soft.Sign o) :
    Tests s w (Soft.roll s o f) := by
  intro g hg
  have ht := (h.rope_flag (le_refl 0) ho 3).mul_trail h hg
  rw [Narrow, roll_eq, mul_assoc, mul_left_comm, hj.transpose ht.toJar ho, mul_comm]
  exact UniformZ.neg' (hf.rope h hj.sealed (ht.rope_pour h (opp_sign ho)))

omit [ArcTheory] [TransferTheory] [FilterTheory] in
lemma Tests.mid_roll [ElemTheory] (hf : Tests s w f) (h : Road s w) (hj : Jar s 0 f)
    (hm : Mid w f) (ho : Soft.Sign o) :
    Mid w (Soft.roll s o f) := by
  rw [roll_eq]
  exact ((h.rope_flag h.nn ho 3).mid h).mul (hf.mid_pour h hj.sealed hj.reg.lifts hm ho)

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.J.WF.Dairy
