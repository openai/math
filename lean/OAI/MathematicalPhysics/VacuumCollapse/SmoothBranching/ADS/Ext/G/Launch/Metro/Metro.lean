module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseFair
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Cal.Zoom
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.WAction.WaveWBaseActionTheory

/-!
# Moving between compact charts

Reflecting proof (ADS G end). We collect regularity and error estimates
for the compact vacuum defect and its variations as used in
transporting solutions, and approximate solutions, between charts.
The price accounting rests on a jet-wise Taylor relation as well
as width-bounded analytic estimates.

-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.G.Launch.Metro

set_option autoImplicit false

@[expose] public section
noncomputable section

/-!
## Transport through the wall

We repeatedly pass between compact
charts. The operators are regular at the boundary; one may transport
them even there.
-/

section

open WAction Filter Cal
open EE.Spot
open scoped Matrix

variable {F : Type} [Field F] [Streets F] [Spots F F]
local notation "V" => (Fin 4 → F)
local notation "Ten" => Tensor (Fin 4) F F

/-- Local hypotheses for a conformal chart. -/
structure Tram (f : V → V) (ρ z w : V → F) (x : V) : Prop where
  niceF : niceV f x
  jac : (Jac f x).det ≠ 0
  niceρ : nice ρ x
  ne : ρ x ≠ 0
  niceZ : nice z (f x)
  scale : ∀ᶠ y in hood x, w y = ρ y * z (f y)
  punct : ∃ᶠ y in hood x, w y ≠ 0

variable {f : (Fin 4 → F) → (Fin 4 → F)} {ρ z w : (Fin 4 → F) → F} {g g' h h' k k' : Tensor (Fin 4) F F} {x : (Fin 4 → F)}

omit [Streets F] in
theorem pull_eq (f : V → V) (ρ : V → F) (g : Ten) (x : V) :
    pull f ρ g x = ρ x ^ 2 • ((Jac f x)ᵀ * g (f x) * Jac f x) :=
  rfl

variable [Algebra ℚ F] [LinearOrder F] [IsStrictOrderedRing F] [City F] [Laws F F]

theorem B_congr (hg : niceM g x) (eg : g =ᶠ[hood x] g') :
    B z g x = B z g' x := by
  unfold B T
  rw [data_congr' z hg eg rfl]

theorem dB_congr (hg : niceM g x) (hh : niceM h x)
    (eg : g =ᶠ[hood x] g') (eh : h =ᶠ[hood x] h') :
    dB z g h x = dB z g' h' x := by
  unfold dB dT
  rw [data_congr' z hg eg rfl, (wjet_slot z x).congr hh eh]

theorem d2B_congr (hg : niceM g x) (hh : niceM h x) (hk : niceM k x)
    (eg : g =ᶠ[hood x] g') (eh : h =ᶠ[hood x] h') (ek : k =ᶠ[hood x] k') :
    d2B z g h k x = d2B z g' h' k' x := by
  unfold d2B d2T
  rw [data_congr' z hg eg rfl, (wjet_slot z x).congr hh eh, (wjet_slot z x).congr hk ek]

namespace Tram

variable (t : Tram f ρ z w x)
include t

omit [Algebra ℚ F] [LinearOrder F] [IsStrictOrderedRing F] [City F] in
theorem pull_nice (hh : niceM h (f x)) : niceM (pull f ρ h) x :=
  nice_pull t.niceF t.niceρ hh

omit [Algebra ℚ F] in
theorem metric (hg : IsMetricAt g (f x)) : IsMetricAt (pull f ρ g) x :=
  metric_pull t.niceF t.jac t.niceρ t.ne hg

omit [Algebra ℚ F] [Laws F F] in
theorem tendsto : Tendsto f (hood x) (hood (f x)) :=
  tendsto_hood t.niceF

omit [Algebra ℚ F] [LinearOrder F] [IsStrictOrderedRing F] [City F] in
theorem niceW : nice w x :=
  (t.niceρ.mul (t.niceZ.comp t.niceF)).congr (EventuallyEq.symm t.scale)

variable [WAction.Theory]

theorem freq (hg : IsMetricAt g (f x)) :
    ∃ᶠ y in hood x, Covariant f ρ z w g y 0 0 0 := by
  have hn := t.niceF
  have hj : niceM (Jac f) x := fun i j => (hn i).diff j
  apply (t.punct.and_eventually (show ∀ᶠ y in hood x,
    w y ≠ 0 → Covariant f ρ z w g y 0 0 0 from ?_)).mono fun y h => h.2 h.1
  filter_upwards [hn.eventually, hj.det.eventually_ne t.jac, t.niceρ.eventually,
    t.niceρ.eventually_ne t.ne, t.tendsto.eventually t.niceZ.eventually, hood_hood t.scale,
    t.tendsto.eventually hg.eventually] with y hf hj hr hn hz he hg h
  have h' : z (f y) ≠ 0 := right_ne_zero_of_mul (by rw [← hood_self he]; exact h)
  exact WAction.Theory.covariant (Fintype.card_fin _) hf hj hr hn hz h' he hg 0 0 0 (by simp)

omit [Algebra ℚ F] [Theory] [LinearOrder F] [IsStrictOrderedRing F] [City F] in
private theorem extend {l r : Ten} (hl : niceM l x) (hr : niceM r (f x))
    (e : ∃ᶠ y in hood x, l y = pull f ρ r y) :
    l x = pull f ρ r x :=
  Matrix.ext fun i j =>
    (hl i j).eq_of_frequently (t.pull_nice hr i j)
      (e.mono fun _ ey => congrArg (fun a => a i j) ey)

theorem B_pull (hg : IsMetricAt g (f x)) :
    B w (pull f ρ g) x = pull f ρ (B z g) x :=
  t.extend (nice_B t.niceW (t.metric hg).nice (t.metric hg).det_ne)
    (nice_B t.niceZ hg.nice hg.det_ne)
    ((t.freq hg).mono fun _ h => h.T_pull .ein)

theorem dB_pull (hg : IsMetricAt g (f x)) (hh : SymAt h (f x)) :
    dB w (pull f ρ g) (pull f ρ h) x = pull f ρ (dB z g h) x :=
  t.extend (nice_dB t.niceW (t.metric hg).nice (t.metric hg).det_ne (t.pull_nice hh.nice))
    (nice_dB t.niceZ hg.nice hg.det_ne hh.nice)
    (((t.freq hg).and_eventually (t.tendsto.eventually hh.eventually)).mono
      fun _ h => h.1.dT_pull .ein h.2)

theorem d2B_pull (hg : IsMetricAt g (f x)) (hh : SymAt h (f x)) (hk : SymAt k (f x)) :
    d2B w (pull f ρ g) (pull f ρ h) (pull f ρ k) x = pull f ρ (d2B z g h k) x :=
  t.extend (nice_d2B t.niceW (t.metric hg).nice (t.metric hg).det_ne
      (t.pull_nice hh.nice) (t.pull_nice hk.nice))
    (nice_d2B t.niceZ hg.nice hg.det_ne hh.nice hk.nice)
    (((t.freq hg).and_eventually (t.tendsto.eventually (hh.eventually.and hk.eventually))).mono
      fun _ h => h.1.d2T_pull .ein h.2.1 h.2.2)

end Tram

end

/-!
## Local prices

A price bound with analytic
width is particularly convenient because it pays for a bound on
the whole jet.
-/

section

open ZoomCalc

variable [Zoom] {X A : Type} {r p q : ℝ}

/-- Price and holomorphic width at a point. -/
structure Token [Sub X] [Prices X] [Arcs X] [Prices A] [Arcs A]
    (r p : ℝ) (f : X → A) (x : X) : Prop where
  hol : Hol f (disc r x)
  paid : ∀ y ∈ disc r x, Price p (f y)

namespace Token

variable [Prices X] [Arcs X] [Prices A] [Arcs A]
variable {f g : X → A} {x y : X}

section
variable [Sub X]

theorem mono (h : Token r p f x) (le : q ≤ p) : Token r q f x :=
  ⟨h.hol, fun y hy => (h.paid y hy).mono le⟩

theorem narrow (h : Token r p f x) (le : r ≤ q) : Token q p f x :=
  ⟨h.hol.mono (disc_anti le), fun _ hy => h.paid _ (disc_anti le hy)⟩

theorem holAt (h : Token r p f x) : HolAt f x :=
  ⟨_, h.hol⟩

theorem congr (h : Token r p f x) (e : Set.EqOn f g (disc r x)) : Token r p g x :=
  ⟨h.hol.congr e, fun _ hy => e hy ▸ h.paid _ hy⟩

theorem entry {ι : Type} {u : X → Matrix ι ι K}
    (h : Token r p u x) (i j) : Token r p (fun y => u y i j) x :=
  ⟨h.hol.entryZ i j, fun _ hy => h.paid _ hy i j⟩

theorem det {ι : Type} [Fintype ι] [DecidableEq ι] {u : X → Matrix ι ι K}
    (h : Token r 0 u x) : Token r 0 (fun y => (u y).det) x :=
  ⟨h.hol.detZ, fun _ hy => by simpa only [mul_zero] using (h.paid _ hy).detZ⟩

variable [AddCommGroup A] [Module K A] [Cart A]

theorem add (h : Token r p f x) (k : Token r p g x) : Token r p (fun y => f y + g y) x :=
  ⟨h.hol.add k.hol, fun y hy => (h.paid y hy).add (k.paid y hy)⟩

theorem sub (h : Token r p f x) (k : Token r p g x) : Token r p (fun y => f y - g y) x :=
  ⟨h.hol.sub k.hol, fun y hy => (h.paid y hy).sub (k.paid y hy)⟩

theorem smul {a : X → K} (h : Token r p a x) (k : Token r q f x) :
    Token r (p+q) (fun y => a y • f y) x :=
  ⟨h.hol.smul k.hol, fun y hy => (h.paid y hy).smul (k.paid y hy)⟩

end

variable [AddCommGroup X] [Module K X] [Cart X]

theorem price (h : Token r p f x) : Price p (f x) := h.paid _ mem_disc_self

theorem center (h : Token r p f x) (hy : y ∈ disc r x) : Token r p f y := by
  refine ⟨h.hol.center hy, ?_⟩
  rw [disc_eq hy]
  exact h.paid

variable [AddCommGroup A] [Module K A] [Cart A] [ArcTheory]

theorem dif {v : X} (h : Token r p f x) (hv : Price q v) :
    Token r (p+q-r) (fun y => difZ f y v) x :=
  ⟨h.hol.hol_difZ_const (.disc ..) _, fun _ hy => h.hol.price_difZ_disc h.paid hy hv⟩

theorem near (h : Token r p f x) (hy : y ∈ disc r x) : High p (f y - f x) :=
  h.hol.mapsTo_disc h.paid hy

theorem low (h : Token r p f x) (hx : Low p (f x)) (hy : y ∈ disc r x) : Low p (f y) :=
  fun he => hx (by simpa using he.sub (h.near hy))

theorem D {ι : Type} [Fintype ι] [DecidableEq ι] {x : ι → K}
    {a : (ι → K) → K} (h : Token r p a x) (i) : Token r (p-r) (Cal.D i a) x := by
  have hv : Price 0 (Pi.single i 1 : ι → K) := by
    intro j
    rw [Pi.single_apply]
    split
    · exact .one
    · exact .zero
  exact (h.dif hv).mono (by rw [add_zero])

end Token

end

/-!
## A Taylor relation

We need Taylor estimates of
curvature polynomials, in the price norms. A relation on the
coefficient rings tracks an error bound from a dual-number
approximation. It extends automatically to the `Raw` curvature
operators and their variations.
-/

section

open ZoomCalc
open scoped DualNumber

variable {p q r : ℝ}

/-- Second-order price approximation. -/
structure Slip {A : Type} [Prices A] [AddGroup A] (p q : ℝ) (a da a' : A) : Prop where
  base : Price q a
  dif : Price (p + q) da
  err : Price (2 * p + q) (a' - a - da)

namespace Slip
section

variable {A : Type} [AddCommGroup A] [Prices A] [PriceGroup A] {a da a' b db b' : A}

theorem delta (h : Slip p q a da a') (hp : 0 ≤ p) :
    Price (p + q) (a' - a) :=
  by simpa using (h.err.mono (by linarith)).add h.dif

theorem target (h : Slip p q a da a') (hp : 0 ≤ p) :
    Price q a' :=
  by simpa using ((h.delta hp).mono (by linarith)).add h.base

theorem add (h : Slip p q a da a') (k : Slip p q b db b') :
    Slip p q (a+b) (da+db) (a'+b') :=
  ⟨h.base.add k.base, h.dif.add k.dif, by
    rw [add_sub_add_comm, add_sub_add_comm]
    exact h.err.add k.err⟩

theorem neg (h : Slip p q a da a') :
    Slip p q (-a) (-da) (-a') :=
  ⟨h.base.neg, h.dif.neg, by
    rw [← neg_sub', ← neg_sub']
    exact h.err.neg⟩

theorem of_delta (h : Price q a) (k : Price (p+q) (a' - a)) :
    Slip p q a (a' - a) a' :=
  ⟨h, k, by rw [sub_self]; exact .zero⟩

theorem const (h : Price q a) : Slip p q a 0 a :=
  ⟨h, .zero, by rw [sub_self, sub_self]; exact .zero⟩

omit [PriceGroup A] in
theorem mono (h : Slip p q a da a') (hr : r ≤ q) : Slip p r a da a' :=
  ⟨h.base.mono hr, h.dif.mono (by gcongr), h.err.mono (by gcongr)⟩

end

theorem mul {A : Type} [Ring A] [Prices A] [PriceGroup A] [PriceMul A]
    {a b da db a' b' : A} (h : Slip p q a da a') (k : Slip p r b db b') (hp : 0 ≤ p) :
    Slip p (q+r) (a*b) (a*db + da*b) (a'*b') :=
  ⟨h.base.mul k.base, ((h.base.mul k.dif).mono (by linarith)).add
      ((h.dif.mul k.base).mono (by linarith)), by
    rw [show a'*b' - a*b - (a*db + da*b) =
      (a'-a-da)*b + a*(b'-b-db) + (a'-a)*(b'-b) by
        simp only [sub_mul, mul_sub]; abel]
    exact (((h.err.mul k.base).mono (by linarith)).add
      ((h.base.mul k.err).mono (by linarith))).add
      (((h.delta hp).mul (k.delta hp)).mono (by linarith))⟩

end Slip

variable [Zoom]

theorem price_half : Price 0 (EE.half : K) := by
  rw [EE.half, map_inv₀, map_ofNat]
  simpa only [map_inv₀, map_ofNat] using Price.real (2:ℝ)⁻¹

/-- Our approximation relation from dual numbers over `K` to `K`. -/
def pass (hp : 0 ≤ p) (hr : 0 ≤ r) : EE.Rel K[ε] K where
  r n a b := Slip p (-(n*r)) a.fst a.snd b
  mono h le := h.mono (by gcongr)
  add h k := h.add k
  neg h := h.neg
  mul h k := by
    rw [Nat.cast_add, add_mul, neg_add]
    exact h.mul k hp
  zero := Slip.const .zero
  one := Slip.const (by simpa using Price.one)
  half := Slip.const (a := EE.half) (by simpa using price_half)

end

/-!
## Taylor estimates of raw curvature

We transfer the slip estimates
to the raw Einstein defect.
-/

section

open ZoomCalc WAction.Raw
open scoped Matrix

variable [Zoom] {ι : Type} {p q r : ℝ}
variable {j j' h k : MJ ι K}
variable {a b d : Matrix ι ι K}

/-- Jet costs; differentiation fee r. -/
structure Fare (r q : ℝ) (j : MJ ι K) : Prop where
  val : Price q j.1
  first (i) : Price (q-r) (j.2.1 i)
  second (i a) : Price (q-2*r) (j.2.2 i a)

theorem Slip.entry (h : Slip p q a d b) (i l) :
    Slip p q (a i l) (d i l) (b i l) :=
  ⟨h.base i l, h.dif i l, h.err i l⟩

theorem Fare.passJet (fj : Fare r 0 j) (fd : Fare r p (j' - j))
    (hp : 0 ≤ p) (hr : 0 ≤ r) :
    (pass hp hr).jet 1 0 (duoJ j (j' - j)) j' := by
  have aux {q s : ℝ} {n : ℕ} {a b : Matrix ι ι K}
      (ha : Price q a) (hd : Price s (b-a)) (eq : q = -(n*r)) (es : s = p + q) :
      (pass hp hr).mat n (EE.duoM a (b-a)) b := by
    rw [es] at hd
    subst q
    exact fun i l => (Slip.of_delta ha hd).entry i l
  refine ⟨aux fj.val fd.val (by simp) (by simp),
    fun i => aux (fj.first i) (fd.first i) (by simp) (by ring),
    fun i l => aux (fj.second i l) (fd.second i l) (by simp) (by ring)⟩

theorem Fare.passConst (fj : Fare r 0 j) (hp : 0 ≤ p) (hr : 0 ≤ r) :
    (pass hp hr).jet 1 0 (constJ j) j := by
  have h : Fare r p (j - j) := by
    rw [sub_self]
    exact ⟨Price.zero, fun _ => .zero, fun _ _ => .zero⟩
  simpa only [sub_self, constJ] using fj.passJet h hp hr

theorem of_pass (hp : 0 ≤ p) (hr : 0 ≤ r)
    (h : (pass hp hr).mat 2 (EE.duoM a d) b) : Slip p (-(2*r)) a d b := by
  rw [← Nat.cast_ofNat (R := ℝ)]
  exact ⟨fun i l => (h i l).base, fun i l => (h i l).dif,
    fun i l => (h i l).err⟩

variable [Fintype ι] [DecidableEq ι]

theorem slip_inv (hd : Price p (b - a))
    (ha : a.det ≠ 0) (hb : b.det ≠ 0)
    (fa : Price 0 a⁻¹) (fb : Price 0 b⁻¹) :
    Slip p 0 a⁻¹ (EE.linInv a⁻¹ (b-a)) b⁻¹ := by
  have e : b⁻¹ - a⁻¹ = -(a⁻¹ * (b-a) * b⁻¹) := by
    rw [mul_sub, sub_mul, Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr ha), mul_assoc,
      Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hb), mul_one, one_mul, neg_sub]
  have fee := fa.mul hd
  rw [zero_add] at fee
  have fd : Price p (b⁻¹ - a⁻¹) := by
    rw [e]
    simpa only [add_zero] using (fee.mul fb).neg
  unfold EE.linInv EE.raise
  refine ⟨fa, (fee.mul fa).neg, ?_⟩
  rw [e, ← neg_sub', ← mul_sub, add_zero, two_mul]
  exact (fee.mul fd).neg

def state (j : MJ ι K) : State ι K :=
  (j, j.1⁻¹, 0)

structure Trip (r p : ℝ) (j j' : MJ ι K) : Prop where
  width : 0 ≤ r
  rate : 0 ≤ p
  base : Fare r 0 j
  delta : Fare r p (j'-j)
  det : j.1.det ≠ 0
  det' : j'.1.det ≠ 0
  inv : Price 0 j.1⁻¹
  inv' : Price 0 j'.1⁻¹

theorem Trip.passState (t : Trip r p j j') :
    (pass t.rate t.width).state 1 0 (tangent (state j) (j'-j)) (state j') := by
  refine ⟨t.base.passJet t.delta t.rate t.width, fun i l => ?_, ?_⟩
  · have h := slip_inv t.delta.val t.det t.det' t.inv t.inv'
    rw [show (0:ℝ) = -((0:ℕ)*r) by simp] at h
    exact h.entry i l
  · change Slip _ _ 0 (dvol 0 _ _) 0
    rw [dvol, mul_zero, zero_mul]
    exact .const .zero

theorem Trip.slip (t : Trip r p j j') :
    Slip p (-(2*r)) (B (state j)) (dB (state j) (j'-j)) (B (state j')) := by
  have f := (pass t.rate t.width).T .ein t.passState
  rw [T_tangent] at f
  exact of_pass _ _ f

omit [Fintype ι] [DecidableEq ι] in
theorem Fare.scale (fh : Fare r q h) : ∃ g, Fare r 0 g ∧ h = mon q • g := by
  have m := Price.mon (-q)
  refine ⟨mon (-q) • h, ⟨(m.smul fh.val).mono (by linarith),
    fun i => (m.smul (fh.first i)).mono (by linarith),
    fun i a => (m.smul (fh.second i a)).mono (by linarith)⟩, ?_⟩
  rw [smul_smul, ← mon_add, add_neg_cancel, mon_zero, one_smul]

omit [Fintype ι] [DecidableEq ι] in
theorem Slip.scale (s : Slip p q a d b) (u : ℝ) :
    Slip p (u+q) (mon u • a) (mon u • d) (mon u • b) := by
  have m := Price.mon u
  refine ⟨m.smul s.base, (m.smul s.dif).mono (by linarith), ?_⟩
  rw [← smul_sub, ← smul_sub]
  exact (m.smul s.err).mono (by linarith)

theorem Trip.first (t : Trip r p j j') (fh : Fare r q h) :
    Slip p (q-2*r) (dB (state j) h) (d2B (state j) (j'-j) h) (dB (state j') h) := by
  obtain ⟨g, fg, rfl⟩ := fh.scale
  unfold dB d2B
  rw [(dT_linear ..).map_smul, (d2T_linear2 ..).map_smul, (dT_linear ..).map_smul]
  have f := (pass t.rate t.width).dT .ein t.passState (fg.passConst ..)
  rw [dT_tangent_const] at f
  exact (of_pass _ _ f).scale q

theorem Trip.second {u : ℝ} (t : Trip r p j j') (fh : Fare r q h) (fk : Fare r u k) :
    Slip p (q+u-2*r)
      (d2B (state j) h k) (d3B (state j) (j'-j) h k) (d2B (state j') h k) := by
  obtain ⟨g, fg, rfl⟩ := fh.scale
  obtain ⟨l, fl, rfl⟩ := fk.scale
  unfold d2B d3B
  rw [(d2T_linear1 ..).map_smul, (d2T_linear2 ..).map_smul,
    (d3T_linear2 ..).map_smul, (d3T_linear3 ..).map_smul,
    (d2T_linear1 ..).map_smul, (d2T_linear2 ..).map_smul, add_sub_assoc]
  have f := (pass t.rate t.width).d2T .ein t.passState (fg.passConst ..) (fl.passConst ..)
  rw [d2T_tangent_const] at f
  exact ((of_pass _ _ f).scale u).scale q

end

/-!
## Taylor estimates for curvature

At metrics with valuation-unit
determinant and bounds with width r, curvature costs at most 2r. So
do its variations, and its Taylor remainder has the same cost
besides the quadratic gain from the change in metric.
-/

section

open ZoomCalc WAction

variable [Zoom] {ι : Type} {r p q : ℝ}

theorem Fare.weight {j : Raw.MJ ι K} (h : Fare r p j) {z : K} {u : ι → K} {v : Matrix ι ι K}
    (a : Price 0 z) (b : Price (0-r) u) (c : Price (0-2*r) v) :
    Fare r p (Raw.weight z u v j) := by
  have t : Price 0 (2 : K) := .ofNat _
  have s : Price 0 (6 : K) := .ofNat _
  refine ⟨h.val, fun i => ((a.smul (h.first i)).mono (by simp)).sub
    (((t.mul (b i)).smul h.val).mono (by linarith)), fun i l => ?_⟩
  refine .add (.sub (((a.pow 2).smul (h.second i l)).mono (by simp)) ?_)
    (((((s.mul (b i)).mul (b l))).smul h.val).mono (by linarith))
  exact ((t.mul a).smul ((((c i l).smul h.val).add
    (((b l).smul (h.first i)).mono (by linarith))).add
    (((b i).smul (h.first l)).mono (by linarith)))).mono (by linarith)

variable [Fintype ι] [DecidableEq ι]
variable {x y : ι → K} {g g' h k : Tensor ι K K} {z : (ι → K) → K}

/-- Token for a metric, with determinant a valuation unit. -/
structure Pass (r : ℝ) (g : Tensor ι K K) (x : ι → K) : Prop where
  token : Token r 0 g x
  low : Low 0 (g x).det

theorem Token.nice (h : Token r p g x) : Cal.niceM g x :=
  Cal.niceM_zoom.mpr h.holAt

theorem Pass.ne (t : Pass r g x) : (g x).det ≠ 0 := t.low.ne_zero

theorem Pass.price_inv (t : Pass r g x) : Price 0 (g x)⁻¹ := by
  simpa using t.token.price.matrix_invZ t.low

theorem Pass.narrow (t : Pass r g x) (le : r ≤ q) : Pass q g x :=
  ⟨t.token.narrow le, t.low⟩

variable [ArcTheory]

theorem low_of_near {a b : Matrix ι ι K}
    (ha : Price 0 a) (hl : Low 0 a.det) (hn : High 0 (b - a)) :
    Low 0 b.det :=
  have t : Token 0 0 (fun b => b) a :=
    ⟨.id, fun _ hy => by simpa using (mem_disc.mp hy).price.add ha⟩
  t.det.low hl hn

theorem Pass.center (t : Pass r g x) (hy : y ∈ disc r x) : Pass r g y :=
  ⟨t.token.center hy, t.token.det.low t.low hy⟩

theorem Pass.perturb (t : Pass r g x) (d : Token r p (g'-g) x) (hp : 0 < p) :
    Pass r g' x :=
  ⟨((d.mono hp.le).add t.token).congr (fun _ _ => sub_add_cancel _ _),
    low_of_near t.token.price t.low (d.price.high hp)⟩

theorem Pass.inv (t : Pass r g x) : Token r 0 (fun y => (g y)⁻¹) x :=
  ⟨t.token.hol.matrix_invZ (fun _ hy => ⟨t.token.det.paid _ hy, (t.center hy).low⟩),
    fun _ hy => (t.center hy).price_inv⟩

theorem Token.jetFare (t : Token r p g x) : Fare r p (jet g x) :=
  ⟨t.price, fun i j k => ((t.entry j k).D i).price, fun i l j k =>
    (((t.entry j k).D l).D i).price.mono (by linarith)⟩

theorem Token.fare (t : Token r p g x) (a : Token r 0 z x) :
    Fare r p (wjet z g x) :=
  t.jetFare.weight a.price (fun i => (a.D i).price) (fun i l =>
    ((a.D l).D i).price.mono (by linarith))

/-- Setting for a Taylor estimate. -/
structure Rail (r p : ℝ) (z : (ι → K) → K) (g g' : Tensor ι K K) (x : ι → K) : Prop where
  width : 0 ≤ r
  rate : 0 ≤ p
  scale : Token r 0 z x
  src : Pass r g x
  tgt : Pass r g' x
  change : Token r p (g'-g) x

variable [Cal.ZoomTheory]

namespace Rail

omit [ArcTheory] in
theorem wsub (t : Rail r p z g g' x) :
    wjet z (g'-g) x = wjet z g' x - wjet z g x :=
  (wjet_slot z x).sub t.tgt.token.nice t.src.token.nice

theorem trip (t : Rail r p z g g' x) :
    Trip r p (wjet z g x) (wjet z g' x) :=
  ⟨t.width, t.rate, t.src.token.fare t.scale, t.wsub ▸ t.change.fare t.scale,
    t.src.ne, t.tgt.ne, t.src.price_inv, t.tgt.price_inv⟩

theorem slip (t : Rail r p z g g' x) :
    Slip p (-(2*r)) (B z g x) (dB z g (g'-g) x) (B z g' x) := by
  unfold dB dT
  rw [t.wsub]
  exact t.trip.slip

theorem first (t : Rail r p z g g' x) (a : Token r q h x) :
    Slip p (q - 2*r) (dB z g h x) (d2B z g (g'-g) h x) (dB z g' h x) := by
  unfold d2B d2T
  rw [t.wsub]
  exact t.trip.first (a.fare t.scale)

theorem second (t : Rail r p z g g' x) {u : ℝ} (a : Token r q h x) (b : Token r u k x) :
    Slip p (q + u - 2*r) (d2B z g h k x) (d3B z g (g'-g) h k x) (d2B z g' h k x) := by
  unfold d3B d3T
  rw [t.wsub]
  exact t.trip.second (a.fare t.scale) (b.fare t.scale)

end Rail

end

/-!
## Preservation of widths

The compact Einstein polynomials
preserve widths where the inverse does.
-/

section

open ZoomCalc WAction

variable [Zoom] {ι : Type}

namespace RawHol

open WAction.Raw

variable {X : Type} [Arcs X] {U : Set X}

def holRel (U : Set X) : EE.Rel (X → K) (X → K) where
  r _ f _ := Hol f U
  mono h _ := h
  add a b := a.add b
  neg a := a.neg
  mul a b := a.mul b
  zero := .const 0
  one := .const 1
  half := .const EE.half

variable {g : X → Matrix ι ι K}

theorem relM (hg : (holRel U).mat 0 (stackM g) (stackM g)) : Hol g U :=
  fun _ hc hm i j => hg i j hc hm

variable {s : X → State ι K} {j h : X → MJ ι K}

theorem ofJet (hj : (holRel U).jet 0 0 (stackJet j) (stackJet j)) : Hol j U :=
  fun _ hc hm =>
    ⟨fun i l => hj.val i l hc hm,
     fun a i l => hj.first a i l hc hm,
     fun a b i l => hj.second a b i l hc hm⟩

theorem toJet (hj : Hol j U) :
    (holRel U).jet 0 0 (stackJet j) (stackJet j) :=
  ⟨fun i l _ hc hm => (hj hc hm).1 i l,
   fun a i l _ hc hm => (hj hc hm).2.1 a i l,
   fun a b i l _ hc hm => (hj hc hm).2.2 a b i l⟩

theorem toState (hs : Hol s U) :
    (holRel U).state 0 0 (stackState s) (stackState s) :=
  ⟨toJet hs.fst, hs.snd.fst.entryZ, hs.snd.snd⟩

theorem weight (hj : Hol j U)
    {z : X → K} {d : X → ι → K} {dd : X → Matrix ι ι K}
    (hz : Hol z U) (hd : Hol d U) (hdd : Hol dd U) :
    Hol (fun y => Raw.weight (z y) (d y) (dd y) (j y)) U := by
  apply ofJet
  rw [stack_weight]
  exact (holRel U).weight (p := 0) (q := 0) hz hd.apply hdd.entryZ (toJet hj)

variable [Fintype ι]

theorem op (o) (hs : Hol s U) : Hol (fun y => Raw.T o (s y)) U := by
  apply relM
  rw [stack_T]
  exact (holRel U).T _ (toState hs)

theorem first (o) (hs : Hol s U) (hj : Hol j U) :
    Hol (fun y => Raw.dT o (s y) (j y)) U := by
  apply relM
  rw [stack_dT]
  exact (holRel U).dT _ (toState hs) (toJet hj)

theorem second (o) (hs : Hol s U) (hj : Hol j U) (hh : Hol h U) :
    Hol (fun y => Raw.d2T o (s y) (j y) (h y)) U := by
  apply relM
  rw [stack_d2T]
  exact (holRel U).d2T _ (toState hs) (toJet hj) (toJet hh)

end RawHol

variable [Fintype ι] [DecidableEq ι] [ArcTheory]
variable {g h k : Tensor ι K K} {z : (ι → K) → K}

section
variable {U : Set (ι → K)} (hu : WideZ U)
include hu

theorem hol_d (hz : Hol z U) (i : ι) : Hol (Cal.D i z) U :=
  hz.hol_difZ_const hu _

theorem hol_jet (hg : Hol g U) : Hol (jet g) U :=
  fun _ hc hm =>
    ⟨hg hc hm,
     fun i a b => hol_d hu (hg.entryZ a b) i hc hm,
     fun i j a b => hol_d hu (hol_d hu (hg.entryZ a b) j) i hc hm⟩

theorem hol_wjet (hz : Hol z U) (hg : Hol g U) : Hol (wjet z g) U :=
  RawHol.weight (hol_jet hu hg) hz
    (fun _ hc hm i => hol_d hu hz i hc hm)
    (fun _ hc hm i j => hol_d hu (hol_d hu hz j) i hc hm)

theorem hol_data (hz : Hol z U) (hg : Hol g U)
    (hi : Hol (fun x => (g x)⁻¹) U) : Hol (data z 0 g) U :=
  (hol_wjet hu hz hg).pair (hi.pair (.const 0))

end

variable {r : ℝ} {x : ι → K}

theorem Pass.dataHol (t : Pass r g x) (hz : Hol z (disc r x)) :
    Hol (data z 0 g) (disc r x) :=
  hol_data (.disc ..) hz t.token.hol t.inv.hol

theorem Pass.op (t : Pass r g x) (hz : Hol z (disc r x)) :
    Hol (B z g) (disc r x) :=
  RawHol.op .ein (t.dataHol hz)

theorem Pass.first (t : Pass r g x) (hz : Hol z (disc r x)) (hh : Hol h (disc r x)) :
    Hol (dB z g h) (disc r x) :=
  RawHol.first .ein (t.dataHol hz) (hol_wjet (.disc ..) hz hh)

theorem Pass.second (t : Pass r g x) (hz : Hol z (disc r x))
    (hh : Hol h (disc r x)) (hk : Hol k (disc r x)) :
    Hol (d2B z g h k) (disc r x) :=
  RawHol.second .ein (t.dataHol hz) (hol_wjet (.disc ..) hz hh) (hol_wjet (.disc ..) hz hk)

end

/-!
## Differentiating in jet space

The compact operator as a
function of the weighted jet, and its derivative.
-/

section

open ZoomCalc WAction.Raw Cal

variable [Zoom] {ι : Type} [Fintype ι] [DecidableEq ι]

def signal (j : MJ ι K) : Matrix ι ι K := B (state j)

variable {j : MJ ι K}

theorem hol_signal [ArcTheory] (hj : j.1.det ≠ 0) : HolAt signal j := by
  have hi : HolAt (fun x => x) j := .id
  have hs : HolAt state j := hi.pair ((hi.fst.matrix_invZ hj).pair (.const 0))
  obtain ⟨_, hs⟩ := hs
  exact ⟨_, RawHol.op .ein hs⟩

variable [Cal.ZoomTheory]

private theorem lineDot (a b : K) :
    (dotRel (0 : K)).r 0 (fun t => a+t*b) (EE.duo a b) := by
  refine ⟨(.add (.const a) (.mul .id (.const b))), ?_⟩
  rw [dot_add (.const a) (.mul .id (.const b)), dot_mul .id (.const b),
    dot_const, dot_const, dot_id]
  simp

theorem dif_signal (hj : j.1.det ≠ 0) (k : MJ ι K) :
    difZ signal j k = dB (state j) k := by
  let f (t : K) := j + t • k
  let r := dotRel (E := K) (0 : K)
  have e : f 0 = j := by simp [f]
  have h : r.jet 0 0 (stackJet f) (duoJ j k) :=
    ⟨fun _ _ => lineDot .., fun _ _ _ => lineDot .., fun _ _ _ _ => lineDot ..⟩
  have hs : r.state 0 0 (stackState fun t => state (f t)) (tangent (state j) k) := by
    refine ⟨h, ?_, ?_⟩
    · have hf : niceAtM (fun t => (f t).1) 0 := fun a b => (h.val a b).1
      have hn : (f 0).1.det ≠ 0 := e.symm ▸ hj
      have hd : dotM (fun t => (f t).1) 0 = k.1 := dotRel_mat h.val
      have hi := dotRel_dotM (hf.inv hn)
      rw [dotM_inv hf hn, hd, e] at hi
      exact hi
    · change r.r 0 (fun _ => 0) (EE.duo 0 (dvol 0 _ _))
      rw [dvol, mul_zero, zero_mul]
      exact dotRel_const 0 0
  have t := r.T .ein hs
  rw [T_tangent, ← stack_T] at t
  have hs : niceAtM (fun s => signal (f s)) 0 := fun a b => (t a b).1
  simpa only [f, difZ_line] using
    ((dotM_zoom hs).symm.trans (dotRel_mat t) :
      difZ (fun s => signal (f s)) 0 1 = dB (state j) k)

end

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.G.Launch.Metro
