module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.T.RawVac.Scale
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.T.Round
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.T.PatchLuma

/-!
# Ring of waveforms

Companion to ADS, “From transverse states to a vacuum metric.”

Here we set up a ring for doing differential algebra and price
estimates on a small neighborhood of one particle center. It has:

* the fast phases (with angular winding);
* support control;
* sharp regularity on curves;
* liftability.

The meridian domain is a collar, thicker than the actual support
ring of the oscillations, but small enough to use a uniform local
model of the geometry. We take values complex to work with
polarized and frequency-projected quantities. In terms of this
ring we'll build **both** analytic and Fourier calculi.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.T.RawVac

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

open scoped Band
open ZoomCalc
open scoped Matrix ComplexConjugate

variable [Request] [Design] [Block]

/-- The domain. -/
def collar : Set (KV 2) := {Z | Price τVal (Luma.gap Z)}

abbrev Sheet := KV 2 → KV 2 → KC

variable [Radii.Spec]

/-- Regularity required on the collar. -/
structure Form (f : Sheet) : Prop where
  lifts : LiftsOn (Function.uncurry f) (collar ×ˢ Set.univ)
  reg : Luma.Reg Round.wind collar f
  bounded : ∃ p : ℝ, ∀ ⦃Z⦄, Z ∈ collar → Price p (f Z)

/-- The space. Extended by zero by convention. -/
structure R where
  toFun : Sheet
  form : Form toFun
  off {Z} : Z ∉ collar → toFun Z = 0

/-- Trigonometric closure properties, recorded for constructing the ring. -/
class Arts : Prop where
  const (c : KC) : Luma.Trig (fun _ => c)
  add {f g : KV 2 → KC} : Luma.Trig f → Luma.Trig g → Luma.Trig (f+g)
  mul {f g : KV 2 → KC} : Luma.Trig f → Luma.Trig g → Luma.Trig (f*g)
  cj {f : KV 2 → KC} : Luma.Trig f → Luma.Trig (fun ψ => conj (f ψ))
  wave (k : Fin 2 → ℤ) : Luma.Trig (waveZ ((fun i => k i) : KV 2))
  closed {f : ℕ → KV 2 → KC} {g : KV 2 → KC} :
    (∀ n, Luma.Trig (f n)) → Convs f g → Luma.Trig g

namespace Form

variable {f g : Sheet}

lemma congr (h : Form f) (e : Set.EqOn f g collar) : Form g where
  lifts := h.lifts.congr fun _ hx => congrFun (e hx.1) _
  reg := {
    trig := fun hZ => (e hZ) ▸ h.reg.trig hZ
    soft := fun hZ => (e hZ) ▸ h.reg.soft hZ
    arc := fun hz hc ψ => (h.reg.arc hz hc ψ).congr fun _ ht => congrFun (e (hc ht)) _ }
  bounded := h.bounded.imp fun _ hp _ hZ => (e hZ) ▸ hp hZ

variable [Arts]

lemma const (c : KC) : Form (fun _ _ => c) :=
  ⟨.const c, ⟨fun _ => Arts.const c, fun _ _ _ => rfl, fun _ _ _ => .const c⟩,
   (exists_price c).imp fun _ h _ _ _ => h⟩

lemma add (h : Form f) (t : Form g) : Form (f + g) where
  lifts := h.lifts.add t.lifts
  reg := {
    trig := fun hZ => Arts.add (h.reg.trig hZ) (t.reg.trig hZ)
    soft := fun hZ a ψ => congrArg₂ (· + ·) (h.reg.soft hZ a ψ) (t.reg.soft hZ a ψ)
    arc := fun hz hc ψ => (h.reg.arc hz hc ψ).add (t.reg.arc hz hc ψ) }
  bounded := by
    obtain ⟨p,hp⟩ := h.bounded
    obtain ⟨q,hq⟩ := t.bounded
    exact ⟨_, fun {_} hZ ψ => Scale.add (hp hZ ψ) (hq hZ ψ)⟩

lemma mul (h : Form f) (t : Form g) : Form (f * g) where
  lifts := h.lifts.mul t.lifts
  reg := {
    trig := fun hZ => Arts.mul (h.reg.trig hZ) (t.reg.trig hZ)
    soft := fun hZ a ψ => congrArg₂ (· * ·) (h.reg.soft hZ a ψ) (t.reg.soft hZ a ψ)
    arc := fun hz hc ψ => (h.reg.arc hz hc ψ).mul (t.reg.arc hz hc ψ) }
  bounded := by
    obtain ⟨p,hp⟩ := h.bounded
    obtain ⟨q,hq⟩ := t.bounded
    exact ⟨_, fun {_} hZ ψ => Price.mul (hp hZ ψ) (hq hZ ψ)⟩

lemma neg (h : Form f) : Form (-f) :=
  ((const (-1)).mul h).congr fun _ _ => funext fun _ => neg_one_mul _

lemma sub (h : Form f) (t : Form g) : Form (f - g) := by
  rw [sub_eq_add_neg]; exact h.add t.neg

end Form

namespace R

instance : CoeFun R (fun _ => Sheet) := ⟨toFun⟩

@[ext] lemma ext {x y : R} (h : ∀ Z, Z ∈ collar → ∀ ψ, x Z ψ = y Z ψ) : x = y := by
  suffices x.toFun = y.toFun by cases x; cases y; cases this; rfl
  funext Z
  by_cases hz : Z ∈ collar
  · exact funext (h Z hz)
  · rw [x.off hz, y.off hz]

variable {Z : KV 2}

open Classical in
def make (f : Sheet) (h : Form f) : R where
  toFun Z := if Z ∈ collar then f Z else 0
  form := h.congr fun _ hZ => (ite_eq_left hZ).symm
  off hz := ite_eq_right hz

@[simp] theorem make_apply {f} {h : Form f} (hz : Z ∈ collar) :
    make f h Z = f Z := by simp [make, hz]

variable [Arts]

def const (c : KC) : R := make _ (Form.const c)

@[simp] lemma const_apply (c : KC) (hz : Z ∈ collar) (ψ) :
    const c Z ψ = c := congrFun (make_apply hz) ψ

instance : Zero R := ⟨⟨0,.const 0,fun _ => rfl⟩⟩
instance : One R := ⟨const 1⟩

@[simp] lemma zero_apply (Z ψ) : (0:R) Z ψ = 0 := rfl
@[simp] lemma one_apply (hz : Z ∈ collar) (ψ) : (1:R) Z ψ = 1 := const_apply _ hz ψ

instance : Add R := ⟨fun x y =>
  ⟨_, x.form.add y.form, fun hz => by simp [x.off hz, y.off hz]⟩⟩

@[simp] lemma add_apply (x y : R) (Z ψ) : (x + y) Z ψ = x Z ψ + y Z ψ := rfl

instance : Mul R := ⟨fun x y =>
  ⟨_, x.form.mul y.form, fun hz => by simp [x.off hz, y.off hz]⟩⟩

@[simp] lemma mul_apply (x y : R) (Z ψ) : (x * y) Z ψ = x Z ψ * y Z ψ := rfl

instance : Sub R := ⟨fun x y =>
  ⟨_, x.form.sub y.form, fun hz => by simp [x.off hz, y.off hz]⟩⟩

@[simp] lemma sub_apply (x y : R) (Z ψ) : (x - y) Z ψ = x Z ψ - y Z ψ := rfl

instance : Neg R := ⟨fun x => ⟨_, x.form.neg, fun hz => by simp [x.off hz]⟩⟩

@[simp] lemma neg_apply (x : R) (Z ψ) : (-x) Z ψ = -x Z ψ := rfl

instance : CommRing R where
  nsmul := nsmulRec
  zsmul := zsmulRec
  add_assoc _ _ _ := ext fun _ _ _ => add_assoc _ _ _
  add_comm _ _ := ext fun _ _ _ => add_comm _ _
  zero_add _ := ext fun _ _ _ => zero_add _
  add_zero _ := ext fun _ _ _ => add_zero _
  neg_add_cancel _ := ext fun _ _ _ => neg_add_cancel _
  sub_eq_add_neg _ _ := ext fun _ _ _ => sub_eq_add_neg _ _
  left_distrib _ _ _ := ext fun _ _ _ => left_distrib _ _ _
  right_distrib _ _ _ := ext fun _ _ _ => right_distrib _ _ _
  mul_assoc _ _ _ := ext fun _ _ _ => mul_assoc _ _ _
  mul_comm _ _ := ext fun _ _ _ => mul_comm _ _
  zero_mul _ := ext fun _ _ _ => zero_mul _
  mul_zero _ := ext fun _ _ _ => mul_zero _
  one_mul _ := ext fun _ hz _ => by rw [mul_apply, one_apply hz, one_mul]
  mul_one _ := ext fun _ hz _ => by rw [mul_apply, one_apply hz, mul_one]

/-- Constants. -/
def c : KC →+* R where
  toFun := const
  map_zero' := ext fun _ hz _ => const_apply _ hz _
  map_one' := rfl
  map_add' _ _ := ext fun _ hz _ => by simp [hz]
  map_mul' _ _ := ext fun _ hz _ => by simp [hz]

@[simp] lemma c_apply (a : KC) (hz : Z ∈ collar) (ψ) : c a Z ψ = a := const_apply _ hz ψ

instance : Algebra KC R := c.toAlgebra

def r : K →+* R := c.comp (algebraMap K KC)
instance : Algebra K R := r.toAlgebra
instance : Algebra ℚ R := (c.comp (algebraMap ℚ KC)).toAlgebra

instance : IsScalarTower K KC R := IsScalarTower.of_algebraMap_eq fun _ => rfl

@[simp] lemma r_apply (a : K) (hz : Z ∈ collar) (ψ) : r a Z ψ = KC.ofK a := c_apply _ hz ψ

lemma c_ofK (a : K) : c (KC.ofK a) = r a := rfl

def sample (Z : KV 2) (hz : Z ∈ collar) (ψ : KV 2) : R →ₐ[KC] KC where
  toFun x := x Z ψ
  map_zero' := rfl
  map_one' := one_apply hz ψ
  map_add' _ _ := rfl
  map_mul' _ _ := rfl
  commutes' a := c_apply a hz ψ

@[simp] lemma sample_apply (hz : Z ∈ collar) (ψ x) : sample Z hz ψ x = x Z ψ := rfl

@[simp] lemma pow_apply (x : R) (n : ℕ) (hz : Z ∈ collar) (ψ) :
    (x ^ n) Z ψ = x Z ψ ^ n := map_pow (sample Z hz ψ) _ _

@[simp] lemma ofNat_apply (n : ℕ) [n.AtLeastTwo] (hz : Z ∈ collar) (ψ) :
    (ofNat(n) : R) Z ψ = ofNat(n) := map_ofNat (sample Z hz ψ) _

@[simp] lemma smul_apply (a : KC) (x : R) (Z ψ) : (a • x) Z ψ = a • x Z ψ := by
  change (c a * x) Z ψ = a * x Z ψ
  rw [mul_apply]
  by_cases hz : Z ∈ collar
  · rw [c_apply a hz]
  · rw [x.off hz, Pi.zero_apply, mul_zero, mul_zero]

@[simp] lemma smulK_apply (a : K) (x : R) (Z ψ) : (a • x) Z ψ = a • x Z ψ := by
  rw [← IsScalarTower.algebraMap_smul KC a x, smul_apply, IsScalarTower.algebraMap_smul]

def forget : R →ₗ[K] Sheet where
  toFun := toFun
  map_add' _ _ := rfl
  map_smul' _ _ := funext₂ (smulK_apply _ _)

@[simp] lemma sum_apply {ι : Type} (s : Finset ι) (x : ι → R) (Z ψ) :
    (∑ i ∈ s, x i) Z ψ = ∑ i ∈ s, x i Z ψ := by
  change forget _ Z ψ = _
  rw [map_sum, Finset.sum_apply, Finset.sum_apply]
  rfl

open Classical in
/-- Read a function as waveform if possible. -/
def snap (f : Sheet) : R := if h : Form f then make f h else 0

lemma snap_apply {f : Sheet} (h : Form f) (hz : Z ∈ collar) :
    snap f Z = f Z := by simp [snap, h, hz]

/-! ## Conjugation -/

instance : Star R where
  star x := ⟨fun Z ψ => conj (x Z ψ),
    { lifts := x.form.lifts.conj
      reg := {
        trig := fun hz => Arts.cj (x.form.reg.trig hz)
        soft := fun hz a ψ => congrArg conj (x.form.reg.soft hz a ψ)
        arc := fun hz hc ψ => Scale.Paths.conjugate (x.form.reg.arc hz hc ψ) }
      bounded := x.form.bounded.imp fun _ hp _ hz ψ => (hp hz ψ).conj },
    fun hz => funext fun ψ => by simp [x.off hz]⟩

instance : StarRing R where
  star_involutive _ := ext fun _ _ _ => star_star _
  star_mul _ _ := ext fun _ _ _ => star_mul _ _
  star_add _ _ := ext fun _ _ _ => star_add _ _

@[simp] lemma conj_apply (x : R) (Z ψ) : conj x Z ψ = conj (x Z ψ) := rfl

@[simp] lemma conj_c (a : KC) : conj (c a) = c (conj a) :=
  ext fun _ hz _ => by simp [hz]

@[simp] lemma conj_r (a : K) : conj (r a) = r a :=
  ext fun _ hz _ => by simp [hz]

/-! ## Prices and arcs -/

instance : Prices R where
  price p x := Price p x.toFun
  mono := Price.mono
  close := Prices.close

instance : PriceGroup R where
  zero _ _ := Price.zero
  add h g Z ψ := Price.add (h Z ψ) (g Z ψ)
  neg h Z ψ := Price.neg (h Z ψ)
  sep h := ext fun Z _ ψ => PriceGroup.sep (fun p => h p Z ψ)

instance : PriceMul R := ⟨fun h g Z ψ => Price.mul (h Z ψ) (g Z ψ)⟩
instance : PriceSMul K R := ⟨fun h g Z ψ => by rw [smulK_apply]; exact h.smul (g Z ψ)⟩
instance : PriceSMul KC R := ⟨fun h g Z ψ => by rw [smul_apply]; exact h.smul (g Z ψ)⟩

variable {x y : R} {p q : ℝ}

omit [Arts] in
lemma price_of (h : ∀ Z ∈ collar, ∀ ψ, Price p (x Z ψ)) : Price p x := by
  intro Z ψ
  by_cases hz : Z ∈ collar
  · exact h Z hz ψ
  · rw [x.off hz]; exact .zero

instance : PriceFinite R :=
  ⟨fun x => x.form.bounded.imp fun _ h => price_of (fun _ hz => h hz)⟩

instance : Arcs R where
  arc f := Arc (fun t => (f t).toFun)
  congr h e := Arc.congr h (fun _ ht => congrArg _ (e ht))
  const x := Arc.const x.toFun

instance : Audio R := Audio.pull forget Iff.rfl Iff.rfl

omit [Arts] in
lemma arc_of {f : K → R} (h : ∀ Z ∈ collar, ∀ ψ, Arc (fun t => f t Z ψ)) : Arc f := by
  intro Z ψ
  by_cases hz : Z ∈ collar
  · exact h Z hz ψ
  · simp only [off _ hz]; exact .const _

@[tune_rule] lemma price_c {a : KC} (h : Price p a) : Price p (c a) :=
  price_of fun _ hz _ => by rw [c_apply _ hz]; exact h

@[tune_rule] lemma price_r {a : K} (h : Price p a) : Price p (r a) := price_c h.ofK

@[tune_rule] lemma price_conj (h : Price p x) : Price p (conj x) :=
  fun Z ψ => (h Z ψ).conj

instance : PriceOne R := ⟨by rw [← map_one c]; exact price_c .one⟩

@[tune_rule] lemma arc_c {f : K → KC} (h : Arc f) : Arc (fun t => c (f t)) :=
  arc_of fun _ hz _ => by simpa [hz]

@[tune_rule] lemma arc_r {f : K → K} (h : Arc f) : Arc (fun t => r (f t)) :=
  arc_c h.ofK

@[tune_rule] lemma arc_conj {f : K → R} (h : Arc f) : Arc (fun t => conj (f t)) :=
  fun Z ψ => Scale.Paths.conjugate (h Z ψ)

omit [Arts] in
@[tune_rule] lemma price_eval (h : Price p x) : Price p x.toFun := h

omit [Arts] in
@[tune_rule] lemma arc_eval {f : K → R} (h : Arc f) : Arc (fun t => (f t).toFun) := h

@[tune_rule +contrast] lemma contrast_eval (h : Price p (x-y)) :
    Price p (x.toFun - y.toFun) := h

@[tune_rule +contrast] lemma contrast_c {a b : KC} (h : Price p (a-b)) :
    Price p (c a - c b) := by rw [← map_sub]; exact price_c h

@[tune_rule +contrast] lemma contrast_r {a b : K} (h : Price p (a-b)) :
    Price p (r a - r b) := by rw [← map_sub]; exact price_r h

@[tune_rule +contrast] lemma contrast_conj (h : Price p (x-y)) :
    Price p (conj x - conj y) := by rw [← map_sub]; exact price_conj h

example (hx : Price p x) (hy : Price p y) (h : Price q (x-y)) :
    Price (p+q) (conj (x^2) - conj (y^2)) := by
  tune_price +contrast [hx, hy, h]
  price []

open Filter

lemma lim_eval {ι : Type} {l : Filter ι} {f : ι → R} (h : LimZ l f x) :
    LimZ l (fun i => (f i).toFun) x.toFun := h

instance [ArcTheory] : PriceComplete R where
  complete {f} hf := by
    obtain ⟨g, hg⟩ := (show PriceCauchy (fun i => (f i).toFun) from hf).complete
    have e := hg.limZ
    refine ⟨⟨g,
      { lifts := LiftsOn.limit fun p => ?_
        reg := {
          trig := fun hz => Arts.closed (fun n => (f n).form.reg.trig hz) (e.apply _)
          soft := fun {Z} hz a ψ => (((e.apply Z).apply ψ).congr (.of_forall fun n =>
            (f n).form.reg.soft hz a ψ)).uniq ((e.apply Z).apply 0)
          arc := fun hz hc ψ => arc_of_convs (fun n => (f n).form.reg.arc hz hc ψ)
            fun _ _ => (e.apply _).apply _ }
        bounded := ?_ },
      fun hz => ((e.apply _).congr (.of_forall fun n => (f n).off hz)).uniq (.const _)⟩, e⟩
    · obtain ⟨n, hn⟩ := (hg p).exists
      exact ⟨_, (f n).form.lifts, fun a _ => hn a.1 a.2⟩
    · obtain ⟨n, hn⟩ := (hg 0).exists
      obtain ⟨p, hp⟩ := exists_price (f n)
      refine ⟨min p 0, fun {Z} _ => ?_⟩
      rw [← sub_sub_self (f n Z) (g Z)]
      exact Scale.sub (hp Z) (hn Z)

instance [ArcTheory] : ArcLimitZ R := Audio.arcLimit

/-! ## Hensel operations -/

/-- Congruent to 1. -/
def Bright (x : R) := High 0 (x - 1)

lemma Bright.one : Bright 1 := by simp [Bright]

lemma Bright.price (h : Bright x) : Price 0 x := by
  simpa using (High.price h).add Price.one

variable [ArcTheory]

private lemma Bright.basin (h : Bright x) :
    BasinZ (fun t => 1 - (x-1)*t) (disc 0 1) := by
  obtain ⟨q, hq, hx⟩ := h
  refine .of_disc ?_ hq ?_
  · intro a _ b _ p hp
    rw [sub_sub_sub_cancel_left, ← mul_sub, add_comm]
    exact hx.mul hp.sub_symm
  · rw [mem_disc, mul_one, sub_right_comm, sub_self, zero_sub]
    exact (hx.high hq).neg

private lemma Bright.calc (h : Bright x) :
    IsUnit x ∧ fixedZ (fun t => 1 - (x-1)*t) (disc 0 1) = Ring.inverse x := by
  have e := h.basin.fixed
  generalize fixedZ (A := R) _ _ = a at *
  have ha : x * a = 1 := by linear_combination -e
  have u : IsUnit x := isUnit_iff_exists_inv.mpr ⟨a, ha⟩
  exact ⟨u, u.mul_right_inj.mp (ha.trans (Ring.mul_inverse_cancel x u).symm)⟩

lemma Bright.unit (h : Bright x) : IsUnit x := h.calc.1
lemma Bright.inverse (h : Bright x) : Bright (Ring.inverse x) := h.calc.2 ▸ h.basin.mem

lemma arc_inverse {f : K → R} (h : Arc f) (b : ∀ t ∈ delta, Bright (f t)) :
    Arc (fun t => Ring.inverse (f t)) :=
  (arc_fixedZ (fun t ht => (b t ht).basin)
    ⟨_,Arc.const 1, fun _ _ => mem_disc_self⟩
    (fun x hx _ => by tune_play [h,hx])).congr fun t ht => (b t ht).calc.2

lemma Bright.diff (hx : Bright x) (hy : Bright y) (d : Price p (x-y)) :
    Price p (Ring.inverse x - Ring.inverse y) := by
  have : Ring.inverse x - Ring.inverse y = Ring.inverse x * (y-x) * Ring.inverse y := by
    rw [mul_sub, Ring.inverse_mul_cancel x hx.unit, sub_mul, one_mul, mul_assoc,
      Ring.mul_inverse_cancel y hy.unit, mul_one]
  rw [this]
  simpa using (hx.inverse.price.mul d.sub_symm).mul hy.inverse.price

/-- Inverse of 2 in the ring. -/
def half : R := r (2⁻¹)

omit [ArcTheory] in
@[tune_rule] lemma price_half : Price 0 half := by
  unfold half; tune_price []; price []

omit [ArcTheory] in
lemma two_half : 2 * half = 1 := by
  rw [half, ← map_ofNat r, ← map_mul]
  simp

def root (x : R) : R :=
  1 + (x-1) * fixedZ (fun t => half*(1-(x-1)*t^2)) {t | Price 0 t}

private lemma Bright.root_basin (h : Bright x) :
    BasinZ (fun t => half*(1-(x-1)*t^2)) {t | Price 0 t} := by
  obtain ⟨q,hq,hx⟩ := h
  refine ⟨⟨0,(Price.zero : Price 0 (0 : R))⟩, .price _, fun a _ b _ => exists_price _, ?_, q, hq, ?_⟩
  · intro a ha
    simp only [Set.mem_ofPred_eq] at ha ⊢
    tune_price [hx,ha]
    price [hq]
  · intro a ha b hb p d
    simp only [Set.mem_ofPred_eq] at ha hb
    tune_price (cap := p+q) +contrast [hx,ha,hb,d]
    price []

lemma Bright.root (h : Bright x) : Bright (R.root x) := by
  rw [Bright, R.root, add_sub_cancel_left]
  simpa using High.mul_price h (show Price 0 (fixedZ _ _) from h.root_basin.mem)

lemma Bright.root_sq (h : Bright x) : (R.root x)^2 = x := by
  have e := h.root_basin.fixed
  unfold R.root
  generalize fixedZ (A := R) _ _ = t at *
  linear_combination -2*(x-1) * e +
    (x-1)*(1-(x-1)*t^2) * two_half

lemma arc_root {f : K → R} (h : Arc f) (b : ∀ t ∈ delta, Bright (f t)) :
    Arc (fun t => root (f t)) := by
  have e := arc_fixedZ (fun t ht => (b t ht).root_basin)
    ⟨_, .const 0, fun _ _ => (Price.zero : Price 0 (0 : R))⟩
    (fun x hx _ => by tune_play [h,hx])
  unfold root
  tune_play [e,h]

omit [ArcTheory] in
lemma Bright.mean (hx : Bright x) (hy : Bright y) :
    Bright (half * (x+y)) := by
  have e : half*(x+y)-1 = ((x-1)+(y-1))*half := by linear_combination two_half
  rw [Bright, e]
  simpa using (High.add hx hy).mul_price price_half

lemma Bright.cancel (hx : Bright x) (hy : Bright y) (h : Price p (x^2-y^2)) :
    Price p (x-y) := by
  have b := hx.mean hy
  have e : x-y = (x^2-y^2)*half*Ring.inverse (half*(x+y)) := by
    linear_combination -(x-y) * Ring.mul_inverse_cancel _ b.unit
  rw [e]
  simpa using (h.mul price_half).mul b.inverse.price

lemma Bright.root_diff (hx : Bright x) (hy : Bright y) (h : Price p (x-y)) :
    Price p (R.root x - R.root y) :=
  hx.root.cancel hy.root (by rwa [hx.root_sq, hy.root_sq])

lemma Bright.root_eq (hx : Bright x) (hy : Bright y) (e : y^2 = x) : R.root x = y :=
  eq_of_price fun _ => hx.root.cancel hy (by rw [hx.root_sq, e, sub_self]; exact .zero)

/-! ## Matrix calculus -/

end R

namespace R

variable [Arts]
variable {ι : Type}

lemma price_prod {f : ι → R} {s : Finset ι} (h : Price 0 f) :
    Price 0 (∏ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [Finset.prod_empty]; exact .one
  | insert i s hi ih => rw [Finset.prod_insert hi]; simpa using (h i).mul ih

lemma price_prod_sub {p : ℝ} {f g : ι → R} {s : Finset ι}
    (h : Price 0 f) (k : Price 0 g) (d : Price p (f-g)) :
    Price p ((∏ i ∈ s, f i) - ∏ i ∈ s, g i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    rw [Finset.prod_insert hi, Finset.prod_insert hi]
    simpa using Scale.Contrast.mul (d i) ih (price_prod h) (k i)

lemma arc_prod [ArcTheory] {f : K → ι → R} {s : Finset ι} (h : Arc f) :
    Arc (fun t => ∏ i ∈ s, f t i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [Finset.prod_empty]; exact .const _
  | insert i s hi ih => simp only [Finset.prod_insert hi]; exact Audio.mul (h i) ih

variable [Fintype ι] [DecidableEq ι] {g h : Matrix ι ι R} {p : ℝ}

lemma price_det (hg : Price 0 g) : Price 0 g.det := by
  rw [Matrix.det_apply']
  exact Price.sum fun σ _ => by
    simpa using (Price.intCast _).mul (price_prod (f := fun i => g (σ i) i) (fun _ => hg _ _))

lemma price_det_sub (hg : Price 0 g) (hh : Price 0 h) (d : Price p (g-h)) :
    Price p (g.det - h.det) := by
  rw [Matrix.det_apply', Matrix.det_apply', ← Finset.sum_sub_distrib]
  exact Price.sum fun σ _ => by
    rw [← mul_sub]
    simpa using (Price.intCast _).mul (price_prod_sub
      (f := fun i => g (σ i) i) (g := fun i => h (σ i) i)
      (fun _ => hg _ _) (fun _ => hh _ _) (fun _ => d _ _))

@[tune_rule] lemma arc_det [ArcTheory] {f : K → Matrix ι ι R} (hf : Arc f) :
    Arc (fun t => (f t).det) := by
  simp only [Matrix.det_apply']
  exact Audio.sum fun _ _ => Audio.mul (.const _) (arc_prod (fun _ => hf _ _))

lemma price_adjugate (hg : Price 0 g) : Price 0 g.adjugate := by
  intro i j
  rw [Matrix.adjugate_apply]
  refine price_det ?_
  intro a b
  rw [Matrix.updateRow_apply, Pi.single_apply]
  split
  · split
    · exact .one
    · exact .zero
  · exact hg a b

@[tune_rule] lemma arc_adjugate [ArcTheory] {f : K → Matrix ι ι R} (hf : Arc f) :
    Arc (fun t => (f t).adjugate) := by
  intro i j
  simp only [Matrix.adjugate_apply]
  refine arc_det ?_
  intro a b
  simp only [Matrix.updateRow_apply]
  tune_play [hf]

/-- Controlled metric size and determinant close to −1. -/
structure Poise (g : Matrix ι ι R) : Prop where
  price : Price 0 g
  det : Bright (-g.det)

def vol (g : Matrix ι ι R) : R := root (-g.det)

namespace Poise

lemma perturb (hh : Poise h) (d : High 0 (g-h)) : Poise g := by
  have hg : Price 0 g := by simpa using d.price.add hh.price
  have e : High 0 (g.det - h.det) :=
    let ⟨_, hp, dp⟩ := d
    (price_det_sub hg hh.price dp).high hp
  refine ⟨hg,?_⟩
  exact (show High 0 (-g.det - -h.det) by simpa only [neg_sub'] using e.neg).sub_trans hh.det

variable [ArcTheory]

lemma unit (hg : Poise g) : IsUnit g.det := by simpa using hg.det.unit.neg

lemma inv_eq (hg : Poise g) :
    g⁻¹ = -Ring.inverse (-g.det) • g.adjugate := by
  rw [Matrix.inv_def]
  congr 1
  exact hg.unit.mul_right_inj.mp (by
    rw [Ring.mul_inverse_cancel _ hg.unit, mul_neg, ← neg_mul, Ring.mul_inverse_cancel _ hg.det.unit])

lemma inv (hg : Poise g) : Price 0 g⁻¹ := by
  rw [hg.inv_eq]
  simpa using hg.det.inverse.price.neg.smul (price_adjugate hg.price)

lemma inv_sub (hg : Poise g) (hh : Poise h) (d : Price p (g - h)) :
    Price p (g⁻¹ - h⁻¹) := by
  have e : g⁻¹ - h⁻¹ = g⁻¹ * (h - g) * h⁻¹ := by
    rw [mul_sub, Matrix.nonsing_inv_mul _ hg.unit, sub_mul, one_mul, mul_assoc,
      Matrix.mul_nonsing_inv _ hh.unit, mul_one]
  rw [e]
  simpa using (hg.inv.matMul d.sub_symm).matMul hh.inv

lemma vol_bright (hg : Poise g) : Bright (vol g) := hg.det.root

lemma vol_sq (hg : Poise g) : vol g ^ 2 = -g.det := hg.det.root_sq

lemma vol_sub (hg : Poise g) (hh : Poise h) (d : Price p (g - h)) :
    Price p (vol g - vol h) :=
  hg.det.root_diff hh.det (by simpa only [neg_sub'] using (price_det_sub hg.price hh.price d).neg)

variable {f : K → Matrix ι ι R}

lemma arc_inv (hf : Arc f) (p : ∀ t ∈ delta, Poise (f t)) :
    Arc (fun t => (f t)⁻¹) :=
  (Audio.smul (Audio.neg (arc_inverse (Audio.neg (arc_det hf)) (fun t ht => (p t ht).det)))
    (arc_adjugate hf)).congr fun t ht => (p t ht).inv_eq.symm

lemma arc_vol (hf : Arc f) (p : ∀ t ∈ delta, Poise (f t)) : Arc (fun t => vol (f t)) :=
  arc_root (Audio.neg (arc_det hf)) (fun t ht => (p t ht).det)

end Poise
end R

/-! ## The collar and its ring -/

namespace Zone
omit [Radii.Spec]

variable {Y Z : KV 2} {p : ℝ}

lemma pos : 0 < τVal := by price []

lemma sq : ExactPrice (2*τVal) (τZ^2) := by zprice []

lemma ring : Luma.Ring Z ↔ Price (2*τVal) (Luma.gap Z) := by
  constructor
  · intro h
    have d := Price.mul h sq.price
    rwa [zero_add, div_mul_cancel₀ _ sq.low.ne_zero] at d
  · intro h; simpa [Luma.Ring] using h.div sq.low

lemma ring_in (h : Luma.Ring Z) : Z ∈ collar := (ring.mp h).mono (by price [])

lemma gap (h : Z ∈ collar) : Price τVal (Luma.gap Z) := h

lemma length (h : Z ∈ collar) : Shadows (Z ⬝ᵥ Z) 1 := by
  simpa [Luma.gap] using ((gap h).high pos).shadows.add Shadows.one

lemma core (h : Z ∈ collar) : Luma.Core Z := ⟨_,length h,by norm_num⟩

lemma small (h : Z ∈ collar) (a : Fin 2) : |Z a| < 2 := by
  have l := (length h).lt (Shadows.one.add .one) (by norm_num)
  have e : Z a * Z a ≤ Z ⬝ᵥ Z :=
    Finset.single_le_sum (f := fun i => Z i * Z i)
      (fun i _ => mul_self_nonneg _) (Finset.mem_univ a)
  have sq : (Z a)^2 < (2:K)^2 :=
    lt_of_le_of_lt (by simpa [pow_two] using e) (lt_trans l (by norm_num))
  simpa using sq_lt_sq.mp sq

lemma price (h : Z ∈ collar) : Price 0 Z :=
  fun a => Price.of_abs_le (.ofNat 2) ((small h a).le.trans (le_abs_self _))

lemma thick (h : Z ∈ collar) (d : Price τVal (Y - Z)) : Y ∈ collar := by
  have y : Price 0 Y := by simpa using (d.mono pos.le).add (price h)
  have g : Price τVal (Luma.gap Y - Luma.gap Z) := by
    unfold Luma.gap
    rw [sub_sub_sub_cancel_right]
    tune_price +contrast [y, price h, d]
    price []
  simpa [collar] using g.add (gap h)

lemma ring_thick (h : Luma.Ring Z) (d : Price (2*τVal) (Y - Z)) : Luma.Ring Y := by
  have z := price (ring_in h)
  have y : Price 0 Y := by simpa using (d.mono (by price [])).add z
  have g : Price (2*τVal) (Luma.gap Y - Luma.gap Z) := by
    unfold Luma.gap
    rw [sub_sub_sub_cancel_right]
    tune_price +contrast [y, z, d]
    price []
  simpa [ring] using g.add (ring.mp h)

lemma depth : Low (2 * τVal) (Luma.depth Z) := by
  unfold Luma.depth
  refine sq.low.of_abs_le ?_
  rw [abs_of_nonneg (sq_nonneg _)]
  exact (le_add_of_nonneg_right (abs_nonneg _)).trans (le_abs_self _)

/-- Convenience for arcs in discs centered on the collar. -/
lemma curve (h : Z ∈ collar) {z : K → KV 2}
    (a : Arc z) (h' : Set.MapsTo z delta (disc (2*τVal) Z)) :
    Luma.Curve z ∧ Set.MapsTo z delta collar := by
  have d := fun t ht => mem_disc.mp (h' (x := t) ht)
  have m : Set.MapsTo z delta collar :=
    fun _ ht => thick h ((d _ ht).price.mono (by price []))
  have e t ht := (d t ht).sub_trans (d _ zero_mem_delta).sub_symm
  refine ⟨⟨a, core (m zero_mem_delta),
    fun t ht => (e t ht).mono (by price []), ?_⟩,m⟩
  intro t ht
  have g : High (2*τVal) (Luma.gap (z t) - Luma.gap (z 0)) := by
    obtain ⟨q, hq, he⟩ := e t ht
    refine ⟨q,hq,?_⟩
    unfold Luma.gap
    rw [sub_sub_sub_cancel_right]
    tune_price +contrast [price (m ht), price (m zero_mem_delta), he]
    price []
  simpa using g.div depth

variable {z : K → KV 2} {t : K}

lemma curve_gap (h : Luma.Curve z) (ht : t ∈ delta) (le : p ≤ 2*τVal) :
    Price p (Luma.gap (z t)) ↔ Price p (Luma.gap (z 0)) := by
  have key q (hq : q ≤ 2*τVal) (u : Price q (Luma.gap (z 0))) :
      High q (Luma.gap (z t) - Luma.gap (z 0)) := by
    have e := (h.radial t ht).mul_price (show Price q (Luma.depth (z 0)) from
      (sq.price.mono hq).add u.abs)
    rwa [zero_add, div_mul_cancel₀ _ depth.ne_zero] at e
  constructor
  · intro hp
    by_contra w
    have lo : Low p (Luma.gap (z 0)) := fun g => w g.price
    obtain ⟨_,u⟩ := exists_price (Luma.gap (z 0))
    obtain ⟨q,ex⟩ := between u lo
    have qlt : q < p := lt_of_not_ge (fun l => w (ex.price.mono l))
    have d := ex.add (key q (qlt.le.trans le) ex.price)
    rw [add_comm, sub_add_cancel] at d
    exact qlt.not_ge (d.price_iff.mp hp)
  · intro u; simpa using (key p le u).price.add u

lemma curve_in (h : Luma.Curve z) (ht : t ∈ delta) :
    z t ∈ collar ↔ z 0 ∈ collar := curve_gap h ht (by price [])

lemma curve_ring (h : Luma.Curve z) (ht : t ∈ delta) :
    Luma.Ring (z t) ↔ Luma.Ring (z 0) := by rw [ring, ring]; exact curve_gap h ht le_rfl

end Zone

namespace R

variable {x y : R}

/-- Supported on the charge ring (may still be soft). -/
def Thin (x : R) : Prop := ∀ ⦃Z⦄, ¬ Luma.Ring Z → x Z = 0

/-- No phase dependence. -/
def Still (x : R) : Prop := ∀ Z ψ, x Z ψ = x Z 0

lemma Thin.lifts (h : Thin x) : Lifts (Function.uncurry x) := by
  have g : LiftsOn (fun a : KV 2 × KV 2 => Luma.gap a.1) Set.univ :=
    (LiftsOn.sum (fun i _ => (.mul (LiftsOn.id.fst.apply i)
      (LiftsOn.id.fst.apply i)))).sub (.const _)
  refine LiftsOn.glue₂ (DetectOn.high g τVal) (DetectOn.not_price g (2*τVal))
    (fun a _ => or_iff_not_imp_left.mpr fun h hp => h (hp.high (by price [])))
    (x.form.lifts.mono fun _ h => ⟨h.2.price,trivial⟩)
    ((LiftsOn.const 0).congr fun a ha => ?_)
  exact (congrFun (h (mt Zone.ring.mp ha.2)) a.2).symm

lemma soft (x : R) {Z} (h : ¬ Luma.Ring Z) (ψ) : x Z ψ = x Z 0 := by
  by_cases hz : Z ∈ collar
  · exact x.form.reg.soft hz h ψ
  · simp [x.off hz]

lemma curve (x : R) {z} (h : Luma.Curve z) (ψ) :
    Arc (fun t => x (z t) (ψ - Luma.turn Round.wind (z t))) := by
  by_cases hz : z 0 ∈ collar
  · exact x.form.reg.arc h (fun _ ht => (Zone.curve_in h ht).mpr hz) ψ
  · exact (Arc.const 0).congr fun _ ht =>
      (congrFun (x.off (mt (Zone.curve_in h ht).mp hz)) _).symm

lemma Still.core (h : Still x) (ψ) : Luma.SmoothCore (fun Z => x Z ψ) :=
  fun _ hz => (x.curve hz ψ).congr fun _ _ => (h _ _).trans (h _ _).symm

lemma still_of {x : R} (h : ∀ Z, Luma.Ring Z → ∀ ψ, x Z ψ = x Z 0) : Still x :=
  fun Z => by by_cases e : Luma.Ring Z; exact h Z e; exact x.soft e

variable [Arts]

lemma trig (x : R) (Z) : Luma.Trig (x Z) := by
  by_cases hz : Z ∈ collar
  · exact x.form.reg.trig hz
  · rw [x.off hz]; exact Arts.const 0

lemma reg (x : R) (D : Set (KV 2)) : Luma.Reg Round.wind D x :=
  ⟨fun _ => x.trig _, fun _ => x.soft, fun h _ => x.curve h⟩

omit [Arts] in
lemma thin_of (h : ∀ Z ∈ collar, ¬ Luma.Ring Z → ∀ ψ, x Z ψ = 0) : Thin x := by
  intro Z a
  by_cases hz : Z ∈ collar
  · exact funext (h _ hz a)
  · exact x.off hz

lemma thin_sub (x y : R) (h : ∀ Z ∈ collar, ¬ Luma.Ring Z → ∀ ψ, x Z ψ = y Z ψ) :
    Thin (x-y) :=
  thin_of fun _ hz a ψ => sub_eq_zero.mpr (h _ hz a ψ)

namespace Thin

@[tune_rule] lemma zero : Thin 0 := fun _ _ => rfl
@[tune_rule] lemma add (h : Thin x) (g : Thin y) : Thin (x+y) :=
  fun _ a => funext fun ψ => by simp [h a,g a]
@[tune_rule] lemma neg (h : Thin x) : Thin (-x) :=
  fun _ a => funext fun ψ => by simp [h a]
@[tune_rule] lemma sub (h : Thin x) (g : Thin y) : Thin (x-y) :=
  fun _ a => funext fun ψ => by simp [h a,g a]

@[tune_rule] lemma mul_left (h : Thin x) (z : R) : Thin (z*x) :=
  fun _ a => funext fun ψ => by simp [h a]
@[tune_rule] lemma mul_right (h : Thin x) (z : R) : Thin (x*z) :=
  fun _ a => funext fun ψ => by simp [h a]
@[tune_rule] lemma smul (h : Thin x) (z : KC) : Thin (z • x) :=
  fun _ a => funext fun ψ => by simp [h a]
@[tune_rule] lemma smulK (h : Thin x) (z : K) : Thin (z • x) :=
  fun _ a => funext fun ψ => by simp [h a]

@[tune_rule] lemma cj (h : Thin x) : Thin (conj x) :=
  fun _ a => funext fun ψ => by simp [h a]

open Filter

@[tune_rule] lemma sum {ι : Type} {s : Finset ι} {f : ι → R}
    (h : ∀ i ∈ s, Thin (f i)) : Thin (∑ i ∈ s, f i) := by
  intro Z a
  funext ψ
  rw [sum_apply]
  exact Finset.sum_eq_zero (fun i hi => congrFun (h i hi a) ψ)

lemma lim {ι : Type} {l : Filter ι} [l.NeBot] {f : ι → R}
    (h : LimZ l f x) (g : ∀ i, Thin (f i)) : Thin x :=
  fun _ a => (((lim_eval h).apply _).congr (.of_forall fun i => g i a)).uniq (.const _)

lemma choir : Choir Thin :=
  ⟨zero, fun h g z => (h.smulK z).add g, fun h => lim h.limZ⟩

end Thin

/-- Stationary constructor. -/
def recut (f : KV 2 → KC) : R := snap (fun Z _ => f Z)

structure Cut (f : KV 2 → KC) : Prop where
  lifts : LiftsOn f collar
  curve {z} : Luma.Curve z → Set.MapsTo z delta collar → Arc (fun t => f (z t))
  bounded : ∃ p : ℝ, ∀ Z ∈ collar, Price p (f Z)

namespace Cut
variable {f : KV 2 → KC}

lemma form (h : Cut f) : Form (fun Z _ => f Z) :=
  ⟨h.lifts.comp LiftsOn.id.fst (fun _ ha => ha.1),
    ⟨fun _ => Arts.const _, fun _ _ _ => rfl, fun hz m _ => h.curve hz m⟩,
    h.bounded.imp fun _ hp _ hz _ => hp _ hz⟩

lemma recut_eq (h : Cut f) {Z} (hz : Z ∈ collar) (ψ) : recut f Z ψ = f Z :=
  congrFun (snap_apply h.form hz) ψ

lemma recut_still (h : Cut f) : Still (recut f) :=
  still_of fun _ a ψ => by simp [h.recut_eq (Zone.ring_in a)]

end Cut

/-- Meridian coordinates, as stationary waveforms. -/
def coord (i : Fin 2) : R := recut (fun Z => KC.ofK (Z i))

omit [Arts] [Radii.Spec] in
private lemma coord_cut (i : Fin 2) : Cut (fun Z => KC.ofK (Z i)) :=
  ⟨(LiftsOn.id.apply i).ofK,
   fun hz _ => (hz.arc i).ofK,
   ⟨0,fun _ h => (Zone.price h i).ofK⟩⟩

@[simp] lemma coord_apply (i : Fin 2) {Z} (hz : Z ∈ collar) (ψ) :
    coord i Z ψ = KC.ofK (Z i) := (coord_cut i).recut_eq hz ψ

lemma still_coord (i) : Still (coord i) := (coord_cut i).recut_still

@[tune_rule] lemma price_coord : Price 0 coord :=
  fun i => price_of fun _ hz _ => by rw [coord_apply _ hz]; exact (Zone.price hz i).ofK

@[simp] lemma conj_coord (i) : conj (coord i) = coord i :=
  ext fun _ hz _ => by simp [hz]

def sq : R := ∑ i, coord i * coord i

@[simp] lemma sq_apply {Z} (hz : Z ∈ collar) (ψ) :
    sq Z ψ = KC.ofK (Z ⬝ᵥ Z) := by
  simp [sq, hz, dotProduct, Fin.sum_univ_two]

lemma bright_sq : Bright sq := by
  apply Price.high (p := τVal) _ Zone.pos
  apply price_of
  intro Z hz ψ
  simpa [Luma.gap, hz] using (Zone.gap hz).ofK

end R

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.T.RawVac
