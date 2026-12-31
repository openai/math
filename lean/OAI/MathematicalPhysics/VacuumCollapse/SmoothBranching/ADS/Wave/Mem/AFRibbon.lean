module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.Mem.AFLine
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseArcTheory
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseFourierBand

/-!
# Calculus of envelopes

Convenience lemmas for `Ribbon` and `Web` (`Line`; ADS hmem).
Basic algebra; slices in one variable (`ribbon` / `band`);
analytic properties, including the `saw` and `primitive`
conventions for periodic antiderivatives, and the associated
phase `stamp`. Use `[RibbonTheory]`.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.Mem

set_option autoImplicit false

public section

noncomputable section

open ZoomCalc Set Filter
open scoped ComplexConjugate

section
variable [Zoom] {A R B S C T : Type} {p q s : ℝ}

/-! ## Slices, shifts, assembly -/

section
variable [Arcs A] [Reps A R] {f : K → A}

theorem Ribbon.holAt (h : Ribbon p f) (ψ : K) : HolAt f ψ :=
  ⟨p, h.hol ψ⟩

theorem Ribbon.const (a : A) : Ribbon p (fun _ => a) :=
  ⟨.const _, .const _, fun _ => .const _⟩

theorem Ribbon.translate (h : Ribbon p f) (t : K) :
    Ribbon p (fun ψ => f (ψ+t)) where
  periodic := h.periodic.translate t
  lifts := (LiftsOn.id.add (.const _)).post h.lifts
  hol ψ := (h.hol (ψ+t)).comp (.add .id (.const _)) (fun x hx =>
    mem_disc.mpr (by simpa only [add_sub_add_right_eq_sub] using mem_disc.mp hx))

variable [Zero A] {u : Pattern A}

theorem Web.eq_zero (h : Web p q s u) (ψ : K) {y : Y} (hy : ¬ Price (-s) y) :
    u ψ y = 0 :=
  not_ne_iff.mp fun hn => hy (h.support ψ y hn)

theorem Web.holAt (h : Web p q s u) (ψ : K) (y : Y) :
    HolAt (Function.uncurry u) (ψ, y) :=
  (h.hol ψ y).atZ (.prod (.disc ..) (.disc ..))

theorem Web.ribbon (h : Web p q s u) (y : Y) :
    Ribbon p (fun ψ => u ψ y) where
  periodic := h.periodic.apply y
  lifts := (LiftsOn.id.pair (.const y)).post h.lifts
  hol ψ := (h.hol ψ y).comp (.pair .id (.const y)) (fun _ hx => ⟨hx,mem_disc_self⟩)

theorem Web.band (h : Web p q s u) (ψ : K) :
    PhaseBand s q (u ψ) where
  lifts := (LiftsOn.pair (.const ψ) .id).post h.lifts
  hol y := (h.hol ψ y).comp (.pair (.const ψ) .id) (fun _ hy => ⟨mem_disc_self,hy⟩)
  support := h.support ψ

theorem Web.const {v : Y → A} (hv : PhaseBand s q v) :
    Web p q s (fun _ => v) where
  periodic := .const _
  lifts := LiftsOn.id.snd.post hv.lifts
  hol _ y := (hv.hol y).comp Hol.id.snd (fun _ hy => hy.2)
  support _ := hv.support

theorem Web.translate (h : Web p q s u) (t : K) :
    Web p q s (fun ψ => u (ψ+t)) where
  periodic := h.periodic.translate t
  lifts := ((LiftsOn.id.fst.add (.const t)).pair LiftsOn.id.snd).post h.lifts
  hol ψ y := (h.hol (ψ+t) y).comp (.pair (.add Hol.id.fst (.const t)) Hol.id.snd)
    (fun x hx => ⟨mem_disc.mpr
      (by simpa only [add_sub_add_right_eq_sub] using mem_disc.mp hx.1), hx.2⟩)
  support _ := h.support _

theorem Ribbon.zero : Ribbon p (0 : K → A) := .const 0

theorem Web.zero : Web p q s (0 : Pattern A) :=
  ⟨.const _, .const _, fun _ _ => .const _, fun _ _ hn => (hn rfl).elim⟩

end

section
variable {ι : Type} {D R' : ι → Type} [∀ i, Arcs (D i)] [∀ i, Reps (D i) (R' i)]
    {f : K → ∀ i, D i}

theorem Ribbon.apply (h : Ribbon p f) (i : ι) :
    Ribbon p (fun ψ => f ψ i) :=
  ⟨h.periodic.apply i, h.lifts.apply i, fun ψ => (h.hol ψ).apply i⟩

theorem Ribbon.pi (h : ∀ i, Ribbon p (fun ψ => f ψ i)) : Ribbon p f where
  periodic := .pi (fun i => (h i).periodic)
  lifts := .pi (fun i => (h i).lifts)
  hol ψ := hol_pi_iff.mpr (fun i => (h i).hol ψ)

variable [∀ i, Zero (D i)] {u : Pattern (∀ i, D i)}

theorem Web.apply (h : Web p q s u) (i : ι) :
    Web p q s (fun ψ y => u ψ y i) where
  periodic ψ _ hk := congrArg (fun v y => v y i) (h.periodic ψ hk)
  lifts := h.lifts.apply i
  hol ψ y := (h.hol ψ y).apply i
  support ψ y hn := h.support ψ y (fun e => hn (congrFun e i))

theorem Web.pi (h : ∀ i, Web p q s (fun ψ y => u ψ y i)) : Web p q s u where
  periodic ψ _ hk := funext (fun y => funext (fun i => congrFun ((h i).periodic ψ hk) y))
  lifts := .pi (fun i => (h i).lifts)
  hol ψ y := hol_pi_iff.mpr (fun i => (h i).hol ψ y)
  support ψ y hn := by
    by_contra hy
    exact hn (funext (fun i => (h i).eq_zero ψ hy))

end

/-! ## Algebra -/

variable [AddCommGroup B] [Module K B] [Prices B] [Arcs B] [Cart B]
    [Reps B S] [AddCommGroup S] [Module ℝ S] [RepsCart B S]
variable [AddCommGroup C] [Module K C] [Prices C] [Arcs C] [Cart C]
    [Reps C T] [AddCommGroup T] [Module ℝ T] [RepsCart C T]

section
variable [AddCommGroup A] [Module K A] [Prices A] [Arcs A] [Cart A]
    [Reps A R] [AddCommGroup R] [Module ℝ R] [RepsCart A R]

variable {f g : K → A} {u v : Pattern A}

theorem Ribbon.add (hf : Ribbon p f) (hg : Ribbon p g) :
    Ribbon p (fun ψ => f ψ + g ψ) :=
  ⟨hf.periodic.add hg.periodic, hf.lifts.add hg.lifts, fun ψ => (hf.hol ψ).add (hg.hol ψ)⟩

theorem Web.add (hu : Web p q s u) (hv : Web p q s v) :
    Web p q s (fun ψ y => u ψ y + v ψ y) where
  periodic := hu.periodic.add hv.periodic
  lifts := hu.lifts.add hv.lifts
  hol ψ y := (hu.hol ψ y).add (hv.hol ψ y)
  support ψ y hn := by
    by_contra hy
    apply hn
    rw [hu.eq_zero ψ hy, hv.eq_zero ψ hy, add_zero]

theorem Ribbon.linear (hf : Ribbon p f) (L : A →ₗ[K] B) :
    Ribbon p (fun ψ => L (f ψ)) :=
  ⟨hf.periodic.post _, hf.lifts.linear L, fun ψ => (hf.hol ψ).linear L⟩

theorem Web.linear (hu : Web p q s u) (L : A →ₗ[K] B) :
    Web p q s (fun ψ y => L (u ψ y)) where
  periodic := hu.periodic.post (fun a y => L (a y))
  lifts := hu.lifts.linear L
  hol ψ y := (hu.hol ψ y).linear L
  support ψ y hn := hu.support ψ y (fun he => hn (by rw [he, map_zero]))

theorem Ribbon.neg (h : Ribbon p f) :
    Ribbon p (fun ψ => -f ψ) :=
  h.linear (-LinearMap.id)

theorem Ribbon.sub (h : Ribbon p f) (k : Ribbon p g) :
    Ribbon p (fun ψ => f ψ - g ψ) := by
  simp only [sub_eq_add_neg]
  exact h.add k.neg

theorem Ribbon.sum {ι : Type*} {w : ι → K → A} {t : Finset ι}
    (h : ∀ i ∈ t, Ribbon p (w i)) :
    Ribbon p (fun ψ => ∑ i ∈ t, w i ψ) := by
  classical
  induction t using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    exact .zero
  | insert i t hi ih =>
    simp only [Finset.sum_insert hi]
    exact (h i (Finset.mem_insert_self ..)).add
      (ih fun j hj => h j (Finset.mem_insert_of_mem hj))

theorem Web.neg (h : Web p q s u) :
    Web p q s (fun ψ y => -u ψ y) :=
  h.linear (-LinearMap.id)

theorem Web.sub (h : Web p q s u) (k : Web p q s v) :
    Web p q s (fun ψ y => u ψ y - v ψ y) := by
  simp only [sub_eq_add_neg]
  exact h.add k.neg

theorem Web.sum {ι : Type*} {w : ι → Pattern A} {t : Finset ι}
    (h : ∀ i ∈ t, Web p q s (w i)) :
    Web p q s (fun ψ y => ∑ i ∈ t, w i ψ y) := by
  classical
  induction t using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    exact .zero
  | insert i t hi ih =>
    simp only [Finset.sum_insert hi]
    exact (h i (Finset.mem_insert_self ..)).add
      (ih fun j hj => h j (Finset.mem_insert_of_mem hj))

private theorem lifts_bilinear {X X' : Type} [Reps X X']
    {a : X → A} {b : X → B} (ha : Lifts a) (hb : Lifts b)
    (L : A →ₗ[K] B →ₗ[K] C) :
    Lifts (fun x => L (a x) (b x)) := by
  let := Fintype.ofFinite (Cart.Index B)
  have : Lifts (fun x => ∑ i, Cart.coord (b x) i • L (a x) (Cart.unit i)) :=
    .sum fun i _ => (hb.coord.apply i).smul (ha.linear (L.flip _))
  simpa only [← map_smul, ← map_sum, Cart.sum_coord] using this

theorem Ribbon.bilinear {b : K → B} (hf : Ribbon p f) (hb : Ribbon p b)
    (L : A →ₗ[K] B →ₗ[K] C) :
    Ribbon p (fun ψ => L (f ψ) (b ψ)) where
  periodic := (hf.periodic.pair hb.periodic).post (fun x => L x.1 x.2)
  lifts := lifts_bilinear hf.lifts hb.lifts L
  hol ψ := (hf.hol ψ).bilinear (hb.hol ψ) L

theorem web_bilinear {b : Pattern B} (hp : PeriodicAngle u)
    (hl : Lifts (Function.uncurry u))
    (ha : ∀ ψ y, Hol (Function.uncurry u) (disc p ψ ×ˢ disc q y))
    (hb : Web p q s b) (L : A →ₗ[K] B →ₗ[K] C) :
    Web p q s (fun ψ y => L (u ψ y) (b ψ y)) where
  periodic := (hp.pair hb.periodic).post (fun x y => L (x.1 y) (x.2 y))
  lifts := lifts_bilinear hl hb.lifts L
  hol ψ y := (ha ψ y).bilinear (hb.hol ψ y) L
  support ψ y hn := hb.support ψ y (fun he => hn (by rw [he, map_zero]))

theorem Web.bilinear {b : Pattern B} (hu : Web p q s u) (hb : Web p q s b)
    (L : A →ₗ[K] B →ₗ[K] C) :
    Web p q s (fun ψ y => L (u ψ y) (b ψ y)) :=
  web_bilinear hu.periodic hu.lifts hu.hol hb L

theorem Ribbon.bilinear_web {b : Pattern B} (hf : Ribbon p f) (hb : Web p q s b)
    (L : A →ₗ[K] B →ₗ[K] C) :
    Web p q s (fun ψ y => L (f ψ) (b ψ y)) :=
  web_bilinear (hf.periodic.post (fun x _ => x))
    (LiftsOn.id.fst.post hf.lifts)
    (fun ψ _ => (hf.hol ψ).comp Hol.id.fst (fun _ hx => hx.1)) hb L

end

section
variable [Ring A] [Module K A] [Prices A] [Arcs A] [Cart A]
    [Reps A R] [AddCommGroup R] [Module ℝ R] [RepsCart A R]
variable {f g : K → A} {u v : Pattern A}

section
variable [Module A B] [IsScalarTower K A B] [SMulCommClass K A B]
    {b : Pattern B}

private def scaleMap : A →ₗ[K] B →ₗ[K] B :=
  LinearMap.mk₂ K (· • ·) add_smul smul_assoc smul_add (fun _ _ _ => (smul_comm _ _ _).symm)

theorem Ribbon.smul {c : K → B} (hf : Ribbon p f) (hc : Ribbon p c) :
    Ribbon p (fun ψ => f ψ • c ψ) :=
  hf.bilinear hc scaleMap

theorem Web.smul (hu : Web p q s u) (hb : Web p q s b) :
    Web p q s (fun ψ y => u ψ y • b ψ y) :=
  hu.bilinear hb scaleMap

theorem web_smul (hp : PeriodicAngle u)
    (hl : Lifts (Function.uncurry u))
    (ha : ∀ ψ y, Hol (Function.uncurry u) (disc p ψ ×ˢ disc q y))
    (hb : Web p q s b) :
    Web p q s (fun ψ y => u ψ y • b ψ y) :=
  web_bilinear hp hl ha hb scaleMap

theorem Ribbon.smul_web (hf : Ribbon p f) (hb : Web p q s b) :
    Web p q s (fun ψ y => f ψ • b ψ y) :=
  hf.bilinear_web hb scaleMap

end

variable [IsScalarTower K A A] [SMulCommClass K A A]

theorem Ribbon.mul (hf : Ribbon p f) (hg : Ribbon p g) :
    Ribbon p (fun ψ => f ψ * g ψ) :=
  hf.smul hg

theorem Web.mul (hu : Web p q s u) (hv : Web p q s v) :
    Web p q s (fun ψ y => u ψ y * v ψ y) :=
  hu.smul hv

theorem Ribbon.mul_web (hf : Ribbon p f) (hv : Web p q s v) :
    Web p q s (fun ψ y => f ψ * v ψ y) :=
  hf.smul_web hv

end

theorem Web.const_smul [Ring A] [Module K A] [Module A B]
    [IsScalarTower K A B] [SMulCommClass K A B]
    {b : Pattern B} (hb : Web p q s b) (a : A) :
    Web p q s (fun ψ y => a • b ψ y) :=
  hb.linear (scaleMap a)

private def conjMap : KC →ₗ[K] KC where
  toFun := conj
  map_add' := map_add _
  map_smul' _ _ := by simp only [KC.smul_def, map_mul, KC.conj_ofK, RingHom.id_apply]

theorem Ribbon.«conj» {f : K → KC} (h : Ribbon p f) :
    Ribbon p (fun ψ => conj (f ψ)) :=
  h.linear conjMap

theorem Ribbon.re {f : K → KC} (h : Ribbon p f) :
    Ribbon p (fun ψ => KC.re (f ψ)) :=
  h.linear KC.reₗ

theorem Ribbon.im {f : K → KC} (h : Ribbon p f) :
    Ribbon p (fun ψ => KC.im (f ψ)) :=
  h.linear KC.imₗ

theorem Ribbon.ofK {f : K → K} (h : Ribbon p f) :
    Ribbon p (fun ψ => KC.ofK (f ψ)) :=
  h.linear (Algebra.linearMap K KC)

theorem Web.«conj» {u : Pattern KC} (h : Web p q s u) :
    Web p q s (fun ψ y => conj (u ψ y)) :=
  h.linear conjMap

theorem Web.re {u : Pattern KC} (h : Web p q s u) :
    Web p q s (fun ψ y => KC.re (u ψ y)) :=
  h.linear KC.reₗ

theorem Web.im {u : Pattern KC} (h : Web p q s u) :
    Web p q s (fun ψ y => KC.im (u ψ y)) :=
  h.linear KC.imₗ

theorem Web.ofK {u : Pattern K} (h : Web p q s u) :
    Web p q s (fun ψ y => KC.ofK (u ψ y)) :=
  h.linear (Algebra.linearMap K KC)

theorem Web.smul_coord {b : Pattern B} (hb : Web p q s b) (i : Fin 2) :
    Web p q s (fun ψ y => y i • b ψ y) :=
  web_smul (.const (fun y : Y => y i)) (LiftsOn.id.snd.apply i) (fun _ _ => Hol.id.snd.apply i) hb

end

/-! ## Calculus -/

local macro "∀shape " A:ident R:ident ", " b:term : term =>
  `(∀ {$A $R : Type} [AddCommGroup $A] [Module K $A] [Prices $A] [Arcs $A] [Cart $A]
      [Reps $A $R] [AddCommGroup $R] [Module ℝ $R] [RepsCart $A $R], $b)

class RibbonTheory : Prop where
  -- Boundedness and closure
  exists_price : ∀ [Zoom], ∀shape A R, ∀ {p} {f : K → A},
    Ribbon p f → ∃ r, Price r f

  exists_web_price : ∀ [Zoom], ∀shape A R, ∀ {p q s} {u : Pattern A},
    Web p q s u → ∃ r, Price r u

  ribbon_of_approx : ∀ [Zoom], ∀shape A R, ∀ {p} {f : K → A},
    (∀ r, ∃ g, Ribbon p g ∧ Price r (g - f)) → Ribbon p f

  web_of_approx : ∀ [Zoom], ∀shape A R, ∀ {p q s} {u : Pattern A},
    (∀ r, ∃ v, Web p q s v ∧ Price r (v - u)) → Web p q s u

  -- Differentiation
  deriv : ∀ [Zoom], ∀shape A R, ∀ {p} {f : K → A},
    Ribbon p f → Ribbon p (fun ψ => difZ f ψ 1)

  deriv_ψ : ∀ [Zoom], ∀shape A R, ∀ {p q s} {u : Pattern A},
    Web p q s u → Web p q s (fun ψ y => difZ (fun x => u x y) ψ 1)

  deriv_y : ∀ [Zoom], ∀shape A R, ∀ {p q s} {u : Pattern A},
    Web p q s u → ∀ v, Web p q s (fun ψ y => difZ (u ψ) y v)

  price_deriv : ∀ [Zoom], ∀shape A R, ∀ {p r} {f : K → A},
    Ribbon p f → Price r f → Price (r-p) (fun ψ => difZ f ψ 1)

  price_deriv_ψ : ∀ [Zoom], ∀shape A R, ∀ {p q s r} {u : Pattern A},
    Web p q s u → Price r u →
    Price (r-p) (fun ψ y => difZ (fun x => u x y) ψ 1)

  price_deriv_y : ∀ [Zoom], ∀shape A R, ∀ {p q s r} {u : Pattern A} {v : Y},
    Web p q s u → Price r u → Price 0 v →
    Price (r-q) (fun ψ y => difZ (u ψ) y v)

  -- Integration
  integrable_slice : ∀ [Zoom], ∀shape A R, ∀ {p q s} {u : Pattern A},
    Web p q s u → ∀ ψ, IntegrableZ (u ψ) volumeZ

  integral_y : ∀ [Zoom], ∀shape A R, ∀ {p q s} {u : Pattern A},
    Web p q s u → Ribbon p (fun ψ => integralZ volumeZ (u ψ))

  price_integral_y : ∀ [Zoom], ∀shape A R, ∀ {p q s r} {u : Pattern A},
    Web p q s u → Price r u →
    Price (r-2*s) (fun ψ => integralZ volumeZ (u ψ))

  ribbon_integral : ∀ [Zoom], ∀shape A R,
    ∀ {p} {B S : Type} [Reps B S] {μ : MeasureZ B} [μ.Finite] {f : B → K → A},
    LiftsOn (Function.uncurry f) (μ.set ×ˢ univ) →
    (∀ b ∈ μ.set, Ribbon p (f b)) → Ribbon p (fun ψ => ∫ᶻ b, f b ψ ∂μ)

  web_integral : ∀ [Zoom], ∀shape A R,
    ∀ {p q s} {B S : Type} [Reps B S] {μ : MeasureZ B} [μ.Finite] {u : B → Pattern A},
    LiftsOn (fun t : B × K × Y => u t.1 t.2.1 t.2.2) (μ.set ×ˢ univ) →
    (∀ b ∈ μ.set, Web p q s (u b)) → Web p q s (fun ψ y => ∫ᶻ b, u b ψ y ∂μ)

  -- Analytic families
  arc_eval_ribbon : ∀ [Zoom], ∀shape A R, ∀ {p} {f : K → K → A} {ψ : K → K},
    (∀ t ∈ delta, Ribbon p (f t)) → Arc f →
    Arc ψ → (∀ t ∈ delta, High p (ψ t - ψ 0)) →
    Arc (fun t => f t (ψ t))

  arc_eval_web : ∀ [Zoom], ∀shape A R, ∀ {p q s} {u : K → Pattern A} {ψ : K → K} {y : K → Y},
    (∀ t ∈ delta, Web p q s (u t)) → Arc u →
    Arc ψ → (∀ t ∈ delta, High p (ψ t - ψ 0)) →
    Arc y → (∀ t ∈ delta, High q (y t - y 0)) →
    Arc (fun t => u t (ψ t) (y t))

  ribbon_deriv_arc : ∀ [Zoom], ∀shape A R, ∀ {p} {f : K → K → A} {t},
    (∀ t ∈ delta, Ribbon p (f t)) → Arc f → t ∈ delta →
    Ribbon p (fun ψ => difZ (fun i => f i ψ) t 1)

  web_deriv_arc : ∀ [Zoom], ∀shape A R, ∀ {p q s} {u : K → Pattern A} {t},
    (∀ t ∈ delta, Web p q s (u t)) → Arc u → t ∈ delta →
    Web p q s (fun ψ y => difZ (fun i => u i ψ y) t 1)

  arc_ribbon_deriv : ∀ [Zoom], ∀shape A R, ∀ {p} {f : K → K → A},
    (∀ t ∈ delta, Ribbon p (f t)) → Arc f →
    Arc (fun t ψ => difZ (f t) ψ 1)

  arc_web_deriv_ψ : ∀ [Zoom], ∀shape A R, ∀ {p q s} {u : K → Pattern A},
    (∀ t ∈ delta, Web p q s (u t)) → Arc u →
    Arc (fun t ψ y => difZ (fun x => u t x y) ψ 1)

  arc_web_deriv_y : ∀ [Zoom], ∀shape A R, ∀ {p q s} {u : K → Pattern A},
    (∀ t ∈ delta, Web p q s (u t)) → Arc u →
    ∀ v, Arc (fun t ψ y => difZ (u t ψ) y v)

  -- The periodic antiderivative
  saw_ribbon : ∀ [Zoom], ∀shape A R, ∀ {p} {f : K → A},
    Ribbon p f → Ribbon p (saw f)

  price_saw : ∀ [Zoom], ∀shape A R, ∀ {p r} {f : K → A},
    Ribbon p f → Price r f → Price r (saw f)

  mean_saw : ∀ [Zoom], ∀shape A R, ∀ {p} {f : K → A},
    Ribbon p f → integralZ circleZ (saw f) = 0

  hasDifZ_saw : ∀ [Zoom], ∀shape A R, ∀ {p} {f : K → A},
    Ribbon p f → ∀ ψ, HasDifZ (saw f) ψ 1 (f ψ - integralZ circleZ f)

  saw_difZ : ∀ [Zoom], ∀shape A R, ∀ {p} {f : K → A},
    Ribbon p f → ∀ ψ, saw (fun x => difZ f x 1) ψ = f ψ - integralZ circleZ f

  saw_antisymm : ∀ [Zoom] {p q} {f g : K → K},
    Ribbon p f → Ribbon q g →
    ∫ᶻ ψ, saw f ψ * g ψ ∂circleZ = -∫ᶻ ψ, f ψ * saw g ψ ∂circleZ

  hasDifZ_primitive : ∀ [Zoom], ∀shape A R, ∀ {p} {f : K → A},
    Ribbon p f → ∀ ψ, HasDifZ (primitive f) ψ 1 (f ψ)

  primitive_sub : ∀ [Zoom], ∀shape A R, ∀ {p} {f : K → A},
    Ribbon p f → ∀ b a,
    primitive f b - primitive f a = integralZ (boxZ a b) f

  arc_saw : ∀ [Zoom], ∀shape A R, ∀ {p} {f : K → K → A},
    (∀ t ∈ delta, Ribbon p (f t)) → Arc f → Arc (fun t => saw (f t))

  arc_primitive : ∀ [Zoom], ∀shape A R, ∀ {p} {f : K → K → A},
    (∀ t ∈ delta, Ribbon p (f t)) → Arc f → Arc (fun t => primitive (f t))

  liftsOn_saw : ∀ [Zoom], ∀shape A R, ∀ {B S : Type} [Reps B S] {D : Set B}
      {f : B → K → A},
    LiftsOn (Function.uncurry f) (D ×ˢ univ) →
    LiftsOn (Function.uncurry fun t => saw (f t)) (D ×ˢ univ)

  -- The stamp
  hasDifZ_stamp : ∀ [Zoom] {p} {g : K → K},
    Ribbon p g → ∀ ℓ ψ, HasDifZ (stamp ℓ g) ψ 1
      ((g ψ / ℓ^2) • (KC.I * stamp ℓ g ψ))

  stamp_ribbon : ∀ [Zoom] {p} {g : K → K} {ℓ},
    Ribbon p g → Wind ℓ g → (∀ ψ, Price (-p) (g ψ / ℓ^2)) →
    Ribbon p (stamp ℓ g)

  stamp_translate : ∀ [Zoom] {p} {g : K → K},
    Ribbon p g → ∀ ℓ ψ t,
      stamp ℓ g (ψ+t) =
        KC.phase (t * (integralZ circleZ g / ℓ^2)) * stamp ℓ (fun x => g (x+t)) ψ

  arc_stamp : ∀ [Zoom] {p} {g : K → K → K} {ℓ : K},
    (∀ t ∈ delta, Ribbon p (g t)) → Arc g →
    (∀ t ∈ delta, Wind ℓ (g t)) →
    (∀ t ∈ delta, Price 0 (fun ψ => (g t ψ - g 0 ψ) / ℓ^2)) →
    Arc (fun t => stamp ℓ (g t))

  lifts_stamp : ∀ [Zoom] {g : K → K},
    Lifts g → ∀ ℓ, Lifts (stamp ℓ g)

  liftsOn_stamp : ∀ [Zoom] {B S : Type} [Reps B S] {D : Set B}
      {g : B → K → K} {ℓ : B → K},
    LiftsOn (Function.uncurry g) (D ×ˢ univ) →
    LiftsOn ℓ D → (∀ t ∈ D, ℓ t ≠ 0) →
    LiftsOn (Function.uncurry fun t => stamp (ℓ t) (g t)) (D ×ˢ univ)

namespace Ribbon
export RibbonTheory (exists_price deriv price_deriv saw_ribbon price_saw mean_saw
  hasDifZ_saw saw_difZ saw_antisymm hasDifZ_primitive primitive_sub
  hasDifZ_stamp stamp_ribbon stamp_translate)
end Ribbon

namespace Web
export RibbonTheory (exists_web_price deriv_ψ deriv_y price_deriv_ψ price_deriv_y
  integrable_slice integral_y price_integral_y)
end Web

export RibbonTheory (ribbon_of_approx web_of_approx ribbon_integral web_integral
  arc_eval_ribbon arc_eval_web ribbon_deriv_arc web_deriv_arc
  arc_ribbon_deriv arc_web_deriv_ψ arc_web_deriv_y arc_saw arc_primitive
  liftsOn_saw arc_stamp lifts_stamp liftsOn_stamp)

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.Mem
