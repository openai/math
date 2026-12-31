module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.WaveScreenTurboBoxAverage
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Screen.Pulse.Filter

/-!
# Coupons: temporal bands as a linear constraint

How to show that a linear operator on sections preserves a temporal band in
an extra variable? We need to commute it with time integrals. Here we implement
an approach via the box-average method.

For an input family `f : K → A` we form its **coupons**, an extended family
`coupon f : Index → A`, indexed by four elements of `K`. This is an elementary
operation by integration; recovers the original at `Index.now`. Works pointwise
in extra variables — in particular, if `f` denotes a family of sections, we
can often show the extended family is still a family of sections of the same
type, with the same price and joint liftability.

A band condition on `f` becomes a three-term linear constraint (`Honors`)
on coupons. Conversely, **any** liftable family honoring that constraint
restricts to a band at `now`. The constraint encodes values of box averages
at certain indices, and then just adds equations involving those indices.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Screen.Pulse.Coupon

set_option autoImplicit false

@[expose] public section
noncomputable section

open ZoomCalc

variable [Zoom]

/-- Parameters of two linear paths, by endpoints. -/
abbrev Index := (K × K) × (K × K)

def Index.now (t : K) : Index := ((-1, 1), t, t)

def Index.roll (q : ℝ) (t x y : K) : Index :=
  ((x, y), t - mon q * x, t - mon q * y)

def Index.pay (i : Index) (u : K) : K :=
  2 * gasket (i.1.1 + (i.1.2 - i.1.1) * u)

def Index.atTime (i : Index) (u : K) : K :=
  i.2.1 + (i.2.2 - i.2.1) * u

/-- Bandwidths and (optional) support. Use `Set.univ` to omit support. -/
structure Terms where
  lower : Bool
  l : ℝ
  h : ℝ
  support : Set K

open Index in
/-- Three-term relations `a*f(i) + b*f(j) = c*f(k)` on extended families. -/
inductive Law (d : Terms) : K → Index → K → Index → K → Index → Prop
  | add (q : ℝ) (t x y z : K) :
    Law d (y - x) (roll q t x y) (z - y) (roll q t y z) (z - x) (roll q t x z)
  | diag (q : ℝ) (t x : K) :
    Law d (2 * gasket x) (now (t - mon q * x)) 0 (now 0) 1 (roll q t x x)
  | gap (q : ℝ) (t : K) (hl : d.lower = true) (hq : q < d.l) :
    Law d 1 (roll q t (-1) 1) 0 (now 0) 0 (now 0)
  | fixed (q : ℝ) (t : K) (hq : d.h < q) :
    Law d 1 (roll q t (-1) 1) 0 (now 0) 1 (now t)
  | off (t : K) (ht : t ∉ d.support) :
    Law d 1 (now t) 0 (now 0) 0 (now 0)

def Honors {A : Type} [Add A] [SMul K A] (d : Terms) (f : Index → A) : Prop :=
  ∀ ⦃a i b j c k⦄, Law d a i b j c k → a • f i + b • f j = c • f k

variable {A : Type} [AddCommGroup A] [Module K A] [Prices A] [Arcs A] [Cart A]

/-- Temporal band test: low passes below the band vanish, and low passes above
return the original. -/
structure Meets (d : Terms) (f : K → A) : Prop where
  gap : d.lower → Gap d.l f
  fixed : ∀ q, d.h < q → LP q f = f
  off : ∀ t, t ∉ d.support → f t = 0

/-- Issuing coupons, indexed by the two paths for the gasket and the time argument. -/
def coupon (f : K → A) (i : Index) : A :=
  ∫ᶻ u, i.pay u • f (i.atTime u) ∂unitZ

open Index

theorem coupon_map {B : Type} [AddCommGroup B] [Module K B] [Prices B] [Arcs B] [Cart B]
    (L : A →ₗ[K] B) (f : K → A) (i) :
    coupon (fun t => L (f t)) i = L (coupon f i) := by
  simp only [coupon, map_integralZ, map_smul]

section Params
variable {X S : Type} [Reps X S] {U : Set X}

theorem lifts_now : Lifts now :=
  .pair (.const _) (.pair .id .id)

theorem lifts_roll (q t) : Lifts (Function.uncurry (roll q t)) :=
  .pair .id (.pair (.sub (.const _) (.mul (.const _) (.fst .id)))
    (.sub (.const _) (.mul (.const _) (.snd .id))))

theorem lifts_atTime {i : X → Index} {u : X → K} (hi : LiftsOn i U) (hu : LiftsOn u U) :
    LiftsOn (fun x => (i x).atTime (u x)) U :=
  hi.snd.fst.add ((hi.snd.snd.sub hi.snd.fst).mul hu)

theorem lifts_pay (hg : IsGasket gasket)
    {i : X → Index} {u : X → K} (hi : LiftsOn i U) (hu : LiftsOn u U) :
    LiftsOn (fun x => (i x).pay (u x)) U :=
  .mul (.const _) (hg.lifts.comp (hi.fst.fst.add ((hi.fst.snd.sub hi.fst.fst).mul hu))
    (Set.mapsTo_univ _ _))

theorem price_pay (hg : IsGasket gasket) (i : Index) (u) : Price 0 (i.pay u) := by
  have h : Price 0 (2 : K) := by rw [show (2 : K) = 1+1 by norm_num]; exact Price.one.add Price.one
  simpa [pay] using h.mul (hg.price _)

end Params

private theorem coupon_roll (f : K → A) (q : ℝ) (t x y : K) :
    coupon f (roll q t x y) =
      (2 : K) • boxAvg (fun u => gasket u • f (t - mon q * u)) x y := by
  rw [coupon, boxAvg, ← integralZ_smul]
  apply integralZ_congr
  intro u _
  dsimp only
  rw [show (roll q t x y).atTime u = t - mon q * (x + (y - x) * u) by
    dsimp only [roll, atTime]
    ring, smul_smul]
  rfl

variable [IntegrationTheory]

theorem coupon_now (hg : IsGasket gasket) (f : K → A) (t : K) :
    coupon f (now t) = f t := by
  simp only [coupon, now, pay, atTime, sub_self, zero_mul, add_zero]
  erw [integralZ_smul_const, integralZ_smul _ (2 : K) (fun u : K => gasket (-1 + (1 - -1) * u))]
  change ((2 : K) • boxAvg gasket (-1) 1) • f t = f t
  rw [show (2 : K) = 1 - -1 by norm_num, smul_boxAvg (hg.lifts.mono (Set.subset_univ _)),
    hg.integral, one_smul]

variable {R : Type} [Reps A R] [AddCommGroup R] [Module ℝ R] [RepsCart A R]

theorem honors_coupon (hg : IsGasket gasket) {d : Terms} {f : K → A}
    (hf : Meets d f) (hl : Lifts f) : Honors d (coupon f) := by
  have hl' (q : ℝ) (t : K) (U : Set K) :
      LiftsOn (fun u => gasket u • f (t - mon q * u)) U :=
    .smul (hg.lifts.mono (Set.subset_univ _))
      (hl.comp (.sub (.const _) (.mul (.const _) .id)) (Set.mapsTo_univ _ _))
  have he (q t) : coupon f (roll q t (-1) 1) = LP q f t := by
    rw [coupon_roll, show (2 : K) = 1 - -1 by norm_num, smul_boxAvg (hl' q t _)]
    rfl
  intro a i b j c k h
  cases h with
  | add q t x y z =>
    rw [coupon_roll, coupon_roll, coupon_roll, smul_comm _ (2 : K), smul_comm (z - y),
      smul_comm (z - x), ← smul_add, boxAvg_add (hl' q t _)]
  | diag =>
    rw [coupon_roll, coupon_now hg, boxAvg_self, zero_smul, add_zero, one_smul, smul_smul]
  | gap q t hb hq => simp [he, hf.gap hb q hq]
  | fixed q t hq => simp [he, coupon_now hg, hf.fixed q hq]
  | off t ht => simp [coupon_now hg, hf.off t ht]

variable [GenericTheory]

/-- Liftable families honoring the constraint restrict to the band. -/
theorem Honors.meets {d : Terms} {m : Index → A} (hm : Honors d m)
    (hl : Lifts m) : Meets d (fun t => m (now t)) := by
  have he (q t) : LP q (fun v => m (now v)) t = m (roll q t (-1) 1) := by
    apply smul_right_injective A (two_ne_zero' K)
    dsimp only
    rw [LP, ← integralZ_smul, show
      (fun x => (2 : K) • gasket x • m (now (t - mon q * x))) =
      (fun x => m (roll q t x x)) from funext fun x => by
        rw [smul_smul]
        simpa only [zero_smul, add_zero, one_smul] using hm (.diag q t x)]
    rw [boxAvg_integral (fun x y => m (roll q t x y)), show (2 : K) = 1 - -1 by norm_num]
    · exact hl.comp ((lifts_roll q t).mono (Set.subset_univ _)) (Set.mapsTo_univ _ _)
    · exact fun x _ y _ z _ => hm (.add q t x y z)
  constructor
  · intro hb q hq
    funext t
    rw [he]
    simpa using hm (.gap q t hb hq)
  · intro q hq
    funext t
    rw [he]
    simpa using hm (.fixed q t hq)
  · exact fun t ht => by simpa using hm (.off t ht)

theorem price_coupon (hg : IsGasket gasket) {f : K → A} (hl : Lifts f)
    {p : ℝ} (hp : ∀ t, Price p (f t)) (i) : Price p (coupon f i) := by
  rw [← zero_add p]
  exact price_integralZ_finite ((unitZ_mass (A := K)).symm ▸ Price.one)
    (.smul (lifts_pay hg (.const _) .id)
      (hl.comp (lifts_atTime (.const _) .id) (Set.mapsTo_univ _ _)))
    (fun u _ => by simpa using (price_pay hg i u).smul (hp _))

/-! ### Families -/

variable {X S : Type} [Reps X S] {U : Set X}

def coupons (f : K → X → A) (i : Index) (x : X) := coupon (fun t => f t x) i

omit [GenericTheory] in
theorem coupons_now (hg : IsGasket gasket) (f : K → X → A) (t : K) :
    coupons f (now t) = f t :=
  funext fun _ => coupon_now hg _ t

theorem lifts_coupons (hg : IsGasket gasket) {f : K → X → A}
    (hl : LiftsOn (Function.uncurry f) (Set.univ ×ˢ U)) :
    LiftsOn (Function.uncurry (coupons f)) (Set.univ ×ˢ U) :=
  .integralZ_finite
    (.smul (lifts_pay hg (.fst (.fst .id)) (.snd .id))
      (hl.comp (.pair (lifts_atTime (.fst (.fst .id)) (.snd .id)) (.snd (.fst .id)))
        (fun _ hx => ⟨trivial, hx.1.2⟩)))

structure MeetsOn (d : Terms) (U : Set X) (f : K → X → A) : Prop where
  lifts : LiftsOn (Function.uncurry f) (Set.univ ×ˢ U)
  meets (x) : x ∈ U → Meets d (fun t => f t x)

structure HonorsOn (d : Terms) (U : Set X) (f : Index → X → A) : Prop where
  lifts : LiftsOn (Function.uncurry f) (Set.univ ×ˢ U)
  honors (x) : x ∈ U → Honors d (fun i => f i x)

variable {d : Terms}

theorem MeetsOn.honors {f : K → X → A} (h : MeetsOn d U f) (hg : IsGasket gasket) :
    HonorsOn d U (coupons f) :=
  ⟨lifts_coupons hg h.lifts, fun x hx => honors_coupon hg (h.meets x hx)
    (h.lifts.comp (.pair .id (.const x)) (fun _ ht => ⟨ht, hx⟩))⟩

theorem HonorsOn.meets {f : Index → X → A} (h : HonorsOn d U f) :
    MeetsOn d U (fun t => f (now t)) :=
  ⟨h.lifts.comp (.pair (lifts_now.comp (.fst .id) (Set.mapsTo_univ _ _)) (.snd .id))
     (fun _ hx => ⟨trivial, hx.2⟩), fun x hx => (h.honors x hx).meets
      (h.lifts.comp (.pair .id (.const x)) (fun _ hi => ⟨hi, hx⟩))⟩

omit [IntegrationTheory] [GenericTheory] in
theorem lifts_integrand (hg : IsGasket gasket) {f : K → X → A}
    (hl : LiftsOn (Function.uncurry f) (Set.univ ×ˢ U)) (i : Index) (V : Set K) :
    LiftsOn (Function.uncurry (fun u x => i.pay u • f (i.atTime u) x)) (V ×ˢ U) :=
  .smul (lifts_pay hg (.const i) (.fst .id))
    (hl.comp (.pair (lifts_atTime (.const i) (.fst .id)) (.snd .id))
      (fun _ hx => ⟨trivial, hx.2⟩))

theorem price_smul_coupon (hg : IsGasket gasket) {f : K → A} (hl : Lifts f)
    {p : ℝ} {a : K} (hp : ∀ t, Price p (a • f t)) (i) :
    Price p (a • coupon f i) := by
  change Price p ((a • LinearMap.id : A →ₗ[K] A) (coupon f i))
  rw [← coupon_map]
  exact price_coupon hg (.smul (.const a) hl) hp i

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Screen.Pulse.Coupon
