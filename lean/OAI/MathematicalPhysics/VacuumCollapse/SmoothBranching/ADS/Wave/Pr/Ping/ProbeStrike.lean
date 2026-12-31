module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.Pr.Normal
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseArcTheory
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseIntegrationGenericComplex
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseIntegrationAPI
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseZPrice

/-!
# Symbol at and near an equatorial ruling

Algebra of the probes of the reflecting proof
(ADS).
We first make an exact calculation of values and
first derivatives of the kernel symbol. In particular, the
singular probes (mixed-component probe and two-degree probe) are
calibrated for

* value zero right on the ruling;
* first jet giving exactly the static terms of `Call.key`.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.Pr.Ping

set_option autoImplicit false

@[expose] public section

noncomputable section

open ZoomCalc Pack Screen Matrix Normal Mem

variable [Zoom]

/-- First jet of a path. -/
structure Tip {A : Type} [Sub A] [SMul K A] [Prices A] (f : K → A) (x y : A) : Prop where
  value : f 0 = x
  deriv : HasDifZ f 0 1 y

namespace Tip

theorem equal {A : Type} [Sub A] [SMul K A] [Prices A] {f : K → A} {x y u v}
    (h : Tip f x y) (hx : x = u) (hy : y = v) : Tip f u v := hx ▸ hy ▸ h

section
variable {A : Type} [AddCommGroup A] [Module K A] [Prices A] [PriceGroup A]
  {f g : K → A} {x y u v : A}

theorem const (a : A) : Tip (fun _ => a) a 0 := ⟨rfl, .const _⟩

theorem add (h : Tip f x y) (i : Tip g u v) : Tip (fun s => f s + g s) (x + u) (y + v) :=
  ⟨congrArg₂ _ h.value i.value, h.deriv.add i.deriv⟩

theorem sub (h : Tip f x y) (i : Tip g u v) : Tip (fun s => f s - g s) (x - u) (y - v) :=
  ⟨congrArg₂ _ h.value i.value, h.deriv.sub i.deriv⟩

theorem neg (h : Tip f x y) : Tip (fun s => -f s) (-x) (-y) :=
  ⟨congrArg _ h.value, h.deriv.neg⟩

end

theorem lin {A B : Type} [AddCommGroup A] [Module K A] [Prices A] [Arcs A] [Cart A]
    [AddCommGroup B] [Module K B] [Prices B] [Arcs B] [Cart B]
    {f : K → A} {x y} (h : Tip f x y) (L : A →ₗ[K] B) :
    Tip (fun s => L (f s)) (L x) (L y) :=
  ⟨congrArg _ h.value, h.deriv.linear L⟩

theorem re {f : K → KC} {x y} (h : Tip f x y) :
    Tip (fun s => (f s).re) x.re y.re := h.lin KC.reₗ
theorem ofK {f : K → K} {x y} (h : Tip f x y) :
    Tip (fun s => (f s : KC)) x y := h.lin (Algebra.linearMap K KC)

section
variable {A : Type} [Field A] [Module K A] [Prices A] [PriceGroup A] [PriceFinite A]
  [PriceMul A] [PriceSMul K A] [IsScalarTower K A A] [SMulCommClass K A A]
  {f g : K → A} {x y u v : A}

theorem mul (h : Tip f x y) (i : Tip g u v) :
    Tip (fun s => f s * g s) (x * u) (y * u + x * v) := by
  rw [← h.value, ← i.value]
  exact ⟨rfl, h.deriv.mul i.deriv⟩

theorem cmul (h : Tip f x y) (c : A) :
    Tip (fun s => c * f s) (c * x) (c * y) := by
  simpa only [zero_mul, zero_add] using (const c).mul h

theorem mulc (h : Tip f x y) (c : A) :
    Tip (fun s => f s * c) (x * c) (y * c) := by
  simpa only [mul_zero, add_zero] using h.mul (const c)

theorem div [PriceInv A] (h : Tip f x y) (i : Tip g u v) (hu : u ≠ 0) :
    Tip (fun s => f s / g s) (x/u) ((y*u - x*v)/u^2) := by
  rw [← i.value] at hu
  rw [← h.value, ← i.value]
  exact ⟨rfl, h.deriv.div i.deriv hu⟩
end

theorem id : Tip (fun s : K => s) 0 1 := ⟨rfl, .id⟩

theorem path (x y : K) : Tip (fun s => x + s*y) x y := by
  simpa only [zero_mul, add_zero, one_mul, zero_add] using (const x).add (id.mulc y)

section
variable [ElemTheory] {f : K → K} {x y}

theorem sqrt (h : Tip f x y) (hx : 0 < x) :
    Tip (fun s => K.sqrt (f s)) x.sqrt (y/(2*x.sqrt)) := by
  rw [← h.value] at hx ⊢
  exact ⟨rfl, h.deriv.sqrt hx⟩

theorem sin (h : Tip f x y) :
    Tip (fun s => K.sin (f s)) x.sin (x.cos * y) := by
  rw [← h.value]
  exact ⟨rfl, h.deriv.sin⟩

theorem cos (h : Tip f x y) :
    Tip (fun s => K.cos (f s)) x.cos (-x.sin * y) := by
  rw [← h.value]
  exact ⟨rfl, h.deriv.cos⟩

end
end Tip

/-! ### Test tensors and contraction -/

section

variable [Chime]

def plate (x y : Vec) : Spectrum :=
  (Matrix.of (fun i j => Chime.quad⁻¹ * (x i * y j)), 0)

def comb (x : Vec) : Spectrum :=
  (0, fun i j => Matrix.of (fun k l => Chime.fourth⁻¹ * (x i * x j * x k * x l)))

section
variable {b : Fin 3 → KC} {d d' : Spectrum} {v v' : Vec}

theorem strike_add :
    strike (d+d') (v+v') b = strike d v b + strike d' v' b := by
  simp only [strike, Prod.fst_add, Prod.snd_add, Pi.add_apply, Matrix.add_apply, add_mul,
    Finset.sum_add_distrib]
  ring

theorem strike_smul (c : K) :
    strike (c • d) (c • v) b = c * strike d v b := by
  simp only [strike, Prod.smul_fst, Prod.smul_snd, Pi.smul_apply, Matrix.smul_apply, smul_eq_mul,
    mul_assoc, ← Finset.mul_sum]
  ring

@[simp] theorem strike_v :
    strike 0 v b = Chime.pole * ∑ i, v i * (b i).re := by simp [strike]

theorem strike_add_zero :
    strike (d+d') 0 b = strike d 0 b + strike d' 0 b :=
  by simpa using strike_add (d := d) (d' := d') (v := 0) (v' := 0) (b := b)

theorem strike_smul_zero (c : K) :
    strike (c • d) 0 b = c * strike d 0 b := by
  simpa using strike_smul (d := d) (v := 0) (b := b) c

end

def soak (x : Vec) (b : Fin 3 → KC) : KC :=
  ∑ i, x i * b i

section
variable [Tide] [Normal]

theorem strike_plate (x y : Vec) (b) :
    strike (plate x y) 0 b = (soak x b * soak y b).re := by
  unfold soak
  rw [Finset.sum_mul]
  simp only [Finset.mul_sum, KC.re_sum]
  simp only [strike, plate, Finset.mul_sum, Matrix.zero_apply, Matrix.of_apply, Pi.zero_apply,
    zero_mul, Finset.sum_const_zero, mul_zero, add_zero]
  apply Finset.sum_congr rfl; intro i _
  apply Finset.sum_congr rfl; intro j _
  rw [mul_assoc Chime.quad⁻¹, mul_inv_cancel_left₀ Normal.quad.ne_zero]
  simp; ring

theorem strike_comb (x : Vec) (b) :
    strike (comb x) 0 b = (soak x b ^ 4).re := by
  simp only [soak, pow_succ, pow_zero, one_mul, Finset.mul_sum, Finset.sum_mul, KC.re_sum]
  simp only [strike, comb, Finset.mul_sum, Matrix.zero_apply, Matrix.of_apply, Pi.zero_apply,
    zero_mul, Finset.sum_const_zero, mul_zero, add_zero, zero_add]
  have pull (y : K) (z : KC) : y * z.re = ((y:KC) * z).re := by simp
  iterate 4 (apply Finset.sum_congr rfl; intro _ _)
  rw [mul_assoc Chime.fourth⁻¹, mul_inv_cancel_left₀ Normal.fourth.ne_zero, pull]
  congr 1
  simp only [KC.ofK_mul]
  ring

end

/-! ### Equatorial value -/

/-- Latitude and longitude tangents at the equator. -/
def zenith (q : KS3) : Vec := q.rotate *ᵥ arr3 0 0 1

def east (q : KS3) (φ : K) : Vec := q.rotate *ᵥ arr3 (-K.sin φ) (K.cos φ) 0

/-- Equatorial ink along a ruling with impact β. -/
def pigment (q : KS3) (β φ : K) : Fin 3 → KC :=
  fun j => (zenith q j - KC.I * east q φ j) / β

omit [Chime] in
theorem ink_equator (q : KS3) (β φ : K) {f} (hf : f ≠ 0) :
    ink q φ 0 f (β*f) 0 = pigment q β φ := by
  funext j
  simp only [ink, pigment, zenith, east, sq, neg_zero, zero_mul, sub_zero, K.sqrt_one,
    div_one, KC.ofK_zero, KC.ofK_mul, mul_zero, add_zero]
  rw [mul_comm (β:KC), mul_div_mul_left]
  simpa

omit [Chime] in
theorem soak_pigment (x : Vec) (q : KS3) (β φ : K) :
    soak x (pigment q β φ) = ((x ⬝ᵥ zenith q : K) - KC.I * (x ⬝ᵥ east q φ : K)) / β := by
  simp only [soak, pigment, dotProduct, KC.ofK_sum, KC.ofK_mul, Finset.mul_sum,
    ← Finset.sum_sub_distrib, Finset.sum_div]
  apply Finset.sum_congr rfl; intro i _
  ring

/-! ### The stiff probe -/

def fore (c : Call) (φ : K) := c.mix 0 * K.cos φ + c.mix 1 * K.sin φ

def port (c : Call) (φ : K) := -c.mix 0 * K.sin φ + c.mix 1 * K.cos φ

def horizontal (c : Call) (q : KS3) : Vec :=
  q.rotate *ᵥ arr3 (c.mix 0) (c.mix 1) 0

/-- The stiff (amplified) part of the test. -/
def heddle (c : Call) (L : Line) : Spectrum :=
  let Z := L.β • zenith L.frm
  let M := L.β • horizontal c L.frm
  let w := c.slope * |L.β|/2
  plate Z M + w • plate Z Z + (-w) • comb Z

@[simp]
theorem heddle_zero (L : Line) : heddle 0 L = 0 := by
  have : horizontal 0 L.frm = 0 := by
    unfold horizontal
    change _ *ᵥ arr3 0 0 0 = _
    rw [show arr3 (0 : K) 0 0 = 0 by ext i; fin_cases i <;> simp, mulVec_zero]
  simp only [heddle, this, show (0 : Call).slope = 0 from rfl, smul_zero, zero_mul, zero_div,
    zero_smul, neg_zero, add_zero]
  simp only [plate, Pi.zero_apply, mul_zero]
  rfl

theorem tuning_split (c : Call) (L : Line) (ℓ x : K) :
    c.tuning L.frm |L.β| ℓ x =
      ℓ⁻¹ • heddle c L + (c.tap x) • plate (L.β • zenith L.frm) (L.β • zenith L.frm) := by
  have h : |L.β|^4 = L.β^4 := (show Even 4 from ⟨2,rfl⟩).pow_abs _
  ext <;>
    simp only [Call.tuning, heddle, plate, zenith, horizontal, comb, h,
      sq_abs, Prod.fst_add, Prod.smul_fst, Prod.smul_snd, Prod.snd_add,
      Pi.add_apply, Matrix.add_apply, Matrix.of_apply, Pi.smul_apply, Matrix.smul_apply,
      Matrix.zero_apply, Pi.zero_apply, smul_eq_mul] <;> ring

omit [Chime] in section
private def fraction (β z f g h : K) : KC :=
  let c := K.sqrt (1-z^2)
  ((β*f : K) : KC) / (((g / c : K) : KC) + KC.I * ((h*c : K) : KC))

private theorem soak_ink (q : KS3) (φ z β f g h : K) (u : Vec) :
    soak (β • (q.rotate *ᵥ u)) (ink q φ z f g h) =
      fraction β z f g h *
       ((u ⬝ᵥ arr3 (-z * K.cos φ) (-z * K.sin φ) (K.sqrt (1-z^2)) : K) -
        KC.I * (u ⬝ᵥ arr3 (-K.sin φ) (K.cos φ) 0 : K)) := by
  rw [← KS3.rotate_dot q u, ← KS3.rotate_dot q u (arr3 (-K.sin φ) (K.cos φ) 0)]
  simp only [ink, soak, Pi.smul_apply, smul_eq_mul, fraction, dotProduct,
    KC.ofK_sum, KC.ofK_mul, Finset.mul_sum, ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl; intro i _
  ring

private theorem soak_zenith (q : KS3) (φ z β f g h : K) :
    soak (β • zenith q) (ink q φ z f g h) =
      fraction β z f g h * K.sqrt (1-z^2) := by
  simp [zenith, soak_ink, dotProduct, Fin.sum_univ_succ]

private theorem soak_horizontal (c : Call) (q : KS3) (φ z β f g h : K) :
    soak (β • horizontal c q) (ink q φ z f g h) =
      fraction β z f g h * ((-z * fore c φ : K) - KC.I * port c φ) := by
  simp [horizontal, soak_ink, dotProduct, Fin.sum_univ_succ, fore, port]
  left; ring

variable [ElemTheory]

private theorem tip_radius {z : K → K} {dz} (hz : Tip z 0 dz) :
    Tip (fun s => K.sqrt (1 - z s ^ 2)) 1 0 := by
  simp only [pow_two]
  apply (((Tip.const 1).sub (hz.mul hz)).sqrt (by norm_num)).equal <;> simp

private theorem tip_fraction {β f df : K} (hb : β ≠ 0) (hf : f ≠ 0)
    {z F H : K → K} {dz dh} (hz : Tip z 0 dz) (hF : Tip F f df) (hH : Tip H 0 dh) :
    Tip (fun s => fraction β (z s) (F s) (β*f) (H s))
      1 (((df/f : K) : KC) - KC.I * ((dh/(β*f) : K) : KC)) := by
  have D :=
    (((Tip.const (β*f)).div (tip_radius hz) one_ne_zero).ofK).add
      ((hH.mul (tip_radius hz)).ofK.cmul KC.I)
  simp only [div_one, mul_zero, sub_self, zero_div, KC.ofK_zero, add_zero, mul_one,
    zero_add] at D
  apply ((hF.cmul β).ofK.div D (by simp [hb,hf])).equal
  · simp [hb,hf]
  have : (β:KC) ≠ 0 := by simpa
  have : (f:KC) ≠ 0 := by simpa
  simp only [KC.ofK_mul, KC.ofK_div]
  field_simp

private theorem tip_mix (c : Call) (q : KS3)
    {β f df ψ dψ : K} (hb : β ≠ 0) (hf : f ≠ 0)
    {z F H φ : K → K} {dz dh} (hz : Tip z 0 dz) (hF : Tip F f df) (hH : Tip H 0 dh)
    (hp : Tip φ ψ dψ) :
    Tip (fun s =>
          let b := ink q (φ s) (z s) (F s) (β*f) (H s)
          (soak (β • zenith q) b * soak (β • horizontal c q) b).re)
      0 (-dz*fore c ψ - 2*(dh/(β*f))*port c ψ) := by
  have ⟨a, ha⟩ : ∃ a, Tip (fore c ∘ φ) (fore c ψ) a :=
    ⟨_, (hp.cos.cmul _).add (hp.sin.cmul _)⟩
  have ⟨b, hh⟩ : ∃ b, Tip (port c ∘ φ) (port c ψ) b :=
    ⟨_, (hp.sin.cmul _).add (hp.cos.cmul _)⟩
  unfold Function.comp at ha hh
  have hz' := (hz.neg.mul ha).ofK.sub (hh.ofK.cmul KC.I)
  have ht := tip_fraction hb hf hz hF hH
  simp only [soak_zenith, soak_horizontal]
  apply ((ht.mul (tip_radius hz).ofK).mul (ht.mul hz')).re.equal
  · simp
  · simp [-KC.ofK_div]
    ring

end

section
variable [ElemTheory] [Tide] [Normal]

/-- Calibration of the stiff probe along the ruling.
Time-frequency increment measured in units `1/|β|`.
Longitude variation does not enter. -/
theorem tip_heddle (L : Line) (c : Call)
    {f df ψ dψ : K} (hb : L.β ≠ 0) (hf : f ≠ 0)
    {φ z F H : K → K} {dz dh} (hp : Tip φ ψ dψ) (hz : Tip z 0 dz)
    (hF : Tip F f (df/|L.β|)) (hH : Tip H 0 dh) :
    Tip (fun s =>
          F s * strike (heddle c L) 0
            (ink L.frm (φ s) (z s) (F s) (L.β*f) (H s)))
      0 (-f*dz*fore c ψ - 2/L.β*port c ψ*dh - c.slope*df) := by
  let k := fun s =>
    soak (L.β • zenith L.frm) (ink L.frm (φ s) (z s) (F s) (L.β*f) (H s))
  have hh := (tip_fraction hb hf hz hF hH).mul (tip_radius hz).ofK
  simp only [KC.ofK_one, KC.ofK_zero, mul_one, mul_zero, add_zero] at hh
  have hv : Tip k 1 (↑(df / |L.β| / f : K) - KC.I * ↑(dh / (L.β*f) : K)) := by
    simpa only [k, soak_zenith] using hh
  have h2 : Tip (fun s => (k s * k s).re) 1 (2*(df/|L.β|/f)) := by
    apply (hv.mul hv).re.equal
    · simp
    · simp [-KC.ofK_div]; ring
  have h4 : Tip (fun s => (k s ^ 4).re) 1 (4*(df/|L.β|/f)) := by
    simp only [show (4:ℕ)=2*2 by rfl, pow_mul, pow_two]
    apply ((hv.mul hv).mul (hv.mul hv)).re.equal
    · simp
    · simp [-KC.ofK_div]; ring
  simp only [heddle, strike_add_zero, strike_smul_zero, strike_plate, strike_comb]
  have hm := tip_mix c L.frm hb hf hz hF hH hp
  let w := c.slope * |L.β|/2
  apply (hF.mul ((hm.add (h2.cmul w)).add (h4.cmul (-w)))).equal
  · ring
  · unfold w
    field_simp
    ring

end

section
variable [Tide] [Normal]
omit [Tide] [Normal] [Chime] in
theorem soak_pigment_zenith (q : KS3) (φ : K) {β : K} (hb : β ≠ 0) :
    soak (β • zenith q) (pigment q β φ) = 1 := by
  rw [soak_pigment, smul_dotProduct, smul_dotProduct]
  simp only [zenith, east, KS3.rotate_dot]
  simp [dotProduct, Fin.sum_univ_succ, hb]

theorem strike_pigment_zenith (q : KS3) (φ : K) {β : K} (hb : β ≠ 0) :
    strike (plate (β • zenith q) (β • zenith q)) 0 (pigment q β φ) = 1 := by
  rw [strike_plate, soak_pigment_zenith q φ hb]
  simp

end

end

/-! ### Frequency derivatives and moment extraction -/

open Filter

namespace Tip
theorem congr {A : Type} [Sub A] [SMul K A] [Prices A] {f g : K → A} {x y}
    (h : Tip f x y) (e : f =ᶠ[nhdsZ 0] g) : Tip g x y :=
  ⟨(show f 0 = g 0 from NearZ.mem (S := {x | f x = g x}) e).symm.trans h.value, h.deriv.congr e⟩

theorem phase [ElemTheory] {f : K → K} {x y} (h : Tip f x y) :
    Tip (fun s => KC.phase (f s)) (KC.phase x) (KC.phase x * KC.I * y) := by
  rw [← h.value]
  exact ⟨rfl, h.deriv.phase⟩

variable {α R : Type} [Reps α R]
variable {B S : Type} [AddCommGroup B] [Module K B] [Prices B] [Arcs B] [Cart B]
  [Reps B S] [AddCommGroup S] [Module ℝ S] [RepsCart B S]

theorem integral [IntegrationTheory] {μ : MeasureZ α} [μ.Finite] {f : K → α → B} {r : ℝ}
    (hol : ∀ u ∈ μ.set, Hol (fun s => f s u) (disc r 0))
    (hi : ∀ s ∈ disc r 0, Lifts (f s))
    {g h : α → B} (tip : ∀ u ∈ μ.set, Tip (fun s => f s u) (g u) (h u)) :
    Tip (fun s => integralZ μ (f s)) (integralZ μ g) (integralZ μ h) := by
  refine ⟨integralZ_congr (fun u hu => (tip u hu).value), ?_⟩
  let v := mon r
  have hv : Price r v := Price.mon r
  have step : HasDifZ (fun s => integralZ μ (f s)) 0 v (v • integralZ μ h) := by
    rw [← hasDifZ_line_iff]
    refine (hasDifZ_integralZ_arc _
      (fun u hu => (hol u hu).line hv)
      (fun s hs => (hi _ (mapsTo_line_disc 0 hv hs)).integrableZ μ)
      zero_mem_delta).congr_value ?_
    rw [← integralZ_smul]
    refine integralZ_congr fun u hu => HasDifZ.difZ ?_
    rw [hasDifZ_line_iff (f := fun s => f s u)]
    simpa using (tip u hu).deriv.dir_smul v
  have : v ≠ 0 := (ExactPrice.mon r).ne_zero
  simpa [this] using step.dir_smul v⁻¹

end Tip

/-- Box integral with its value, for moments against the kernel. -/
def Count (f : Param → KC) (a : KC) : Prop :=
  integralZ unitZ f = a

namespace Count
variable {f g : Param → KC} {a b : KC}

theorem congr (h : Count f a) (e : ∀ u, f u = g u) (eq : a = b) : Count g b :=
  funext e ▸ eq ▸ h

theorem mul (h : Count f a) (c : KC) : Count (fun u => c * f u) (c*a) :=
  (integralZ_const_mul_c ..).trans (congrArg _ h)

theorem add (h : Count f a) (k : Count g b) : Count (fun u => f u + g u) (a+b) :=
  (integralZ_add ..).trans (congrArg₂ _ h k)

end Count

theorem Tip.unique {A : Type} [AddCommGroup A] [Module K A] [Prices A] [PriceGroup A]
    {f : K → A} {x y u v} (h : Tip f x y) (k : Tip f u v) : y = v :=
  h.deriv.difZ.symm.trans k.deriv.difZ

section
variable [IntegrationTheory] [ElemTheory]

theorem moment {F : Param → KC} {X : Param → K} {p : ℝ}
    (h : Lifts F) (hx : Lifts X) (hp : Price p X)
    {a b} (ht : Tip (fun s => ∫ᶻ u, KC.phase (s * X u) * F u ∂unitZ) a b) :
    Count (fun u => (KC.I * X u) * F u) b := by
  refine Tip.unique (x := integralZ unitZ F) ?_ ht
  apply Tip.integral (r := -p)
  · intro u _ y hy hm
    refine ((hy.mul (.const _)).phase ?_).mul (.const _)
    have key {t} (ht : t ∈ delta) : Price 0 (y t * X u) := by
      have hj := (mem_disc.mp (hm ht)).price
      rw [sub_zero] at hj
      simpa using hj.mul (hp u)
    exact fun _ ht => (key ht).sub (key zero_mem_delta)
  · intro s _; exact (((LiftsOn.const s).mul hx).phase).mul h
  · intro u _
    simpa using ((Tip.id.mulc (X u)).phase.mulc (F u))
end

/-! ### A scene

One probe applied to a tuned packet, with a kernel in hand. There is
a weak test in addition to the stiff probe; later this may be the tap
probe, or a marker. (`call.tap` isn't used in `heddle`.)
-/

variable [Chime] [Tide]

structure Scene where
  a : ℝ
  p : ℝ
  r : ℝ
  e : ℝ
  q : ℝ
  ℓ : K
  row : RayRow
  L : Line
  g : Chirps
  U : Sheets
  χ : Signal
  v : Vec
  call : Call
  k : Kernel
  r_ok : |r-1| ≤ a
  e_ok : |e-1| ≤ a
  tuned : TunedPair row p r e ℓ L g
  web (i) : CutWeb p r e (U i)
  price : Price q U
  setup : Setup a p row ℓ (heddle call L) χ v
  law : Law a p row ℓ (heddle call L) χ v k

namespace Scene
variable (d : Scene)

theorem pos : 0 < d.a := d.setup.pos
theorem width : |d.p-1| ≤ d.a := d.setup.width
theorem tiny : d.a ≤ 1/10^100 := d.setup.tiny
theorem radius : ExactPrice 0 d.L.β := (d.tuned 0).valid.radius
theorem scale : ExactPrice d.r d.ℓ := (d.tuned 0).scale

def time (y : Y) : K :=
  d.L.τ - |d.L.β| * d.ℓ * y 0

/-- Jump in ψ (in units ℓ²). -/
def gap (u : Param) : K :=
  (d.k.jump u).2.1 - (d.k.jump u).1/d.L.β

/-- Jump in y (in units ℓ). -/
def hop (u : Param) : Y :=
  arr2 (-(d.k.jump u).1/|d.L.β|) (d.k.jump u).2.2

theorem word_eq (g v w : K) (u : Param) :
    word (g/d.L.β + v/|d.L.β|) g w (d.k.jump u) =
      d.gap u * g + (d.hop u 0 * v + d.hop u 1 * w) := by
  simp only [word, gap, hop, arr2_0, arr2_1]
  ring

theorem price_gap : Price (-loss d.a) d.gap := by
  intro u; unfold gap
  zprice [d.law.jump_price u, d.radius]

theorem price_hop : Price (-loss d.a) d.hop := by
  intro u i
  fin_cases i <;> simp [hop] <;> zprice [d.law.jump_price u, d.radius]

theorem lift_gap : Lifts d.gap := by
  unfold gap; simp only [div_eq_mul_inv]
  exact d.law.jump_lifts.snd.fst.sub (d.law.jump_lifts.fst.mul (.const _))

theorem lift_hop : Lifts d.hop := by
  apply LiftsOn.pi; intro i
  fin_cases i <;> simp [hop]
  · simp only [div_eq_mul_inv]; exact d.law.jump_lifts.fst.neg.mul (.const _)
  · exact d.law.jump_lifts.snd.snd

/-- Frequency region. -/
def Good (γ : K) : Prop :=
  Price (-10*d.a) γ ∧ Low (10*d.a) γ ∧ 0 < γ/d.L.β

theorem good_add {γ b : K} (hg : d.Good γ) (hb : High (10*d.a) b) : d.Good (γ+b) := by
  unfold Good at hg ⊢
  rw [add_div]
  zprice +sign [d.pos,hg,hb,d.radius]

theorem good (i : Fin 2) (ψ : K) : d.Good (d.g i ψ) := by
  have t := d.tuned i
  have freq := (t.row.sizeF ψ).mul t.freq
  rw [zero_add, div_mul_cancel₀ _ t.freq.ne_zero] at freq
  have carrier : d.Good (d.ℓ^2 * (d.L.β * d.row.F ψ)) := by
    have ex := (d.scale.pow 2).mul (d.radius.mul freq)
    refine ⟨ex.price.mono ?_, ex.low.mono ?_, ?_⟩
    · push_cast; linarith only [abs_le.mp d.r_ok, abs_le.mp d.e_ok]
    · push_cast; linarith only [abs_le.mp d.r_ok, abs_le.mp d.e_ok]
    · rw [mul_div_assoc, mul_div_cancel_left₀ _ d.radius.ne_zero]
      exact mul_pos (sq_pos_of_ne_zero d.scale.ne_zero) (t.row.positive ψ)
  have error := ((d.scale.pow 2).price.mul (t.closeF ψ)).high (q := 10*d.a) (by
    push_cast
    linarith only [abs_le.mp d.r_ok, abs_le.mp d.width, d.tiny])
  have e := d.good_add carrier error
  rwa [mul_sub, add_sub_cancel, mul_div_cancel₀ _ (d.scale.pow 2).ne_zero] at e

def Small (y : Y) : Prop := Price (-10*d.a) y

theorem enter {γ : K} (hg : d.Good γ) {y : Y} (hy : d.Small y) (φ : K)
    {z v w : K} (hz : High 0 z) (hv : High (10*d.a) v) (hw : Price (-10*d.a) w) :
    InZone d.a d.row (d.time y, φ, z) (γ/d.L.β + v/|d.L.β|) γ w := by
  obtain ⟨lo, hi, pos⟩ := hg
  constructor
  · dsimp; rw [time, ← (d.tuned 0).time]
    simp only [sub_sub_cancel_left]
    unfold Small at hy
    zprice [hy,d.scale,d.radius,d.r_ok,d.pos]
  · exact hz
  · zprice +sign [hi,pos,hv,d.radius]
  · zprice [lo,hv,d.radius,hw,d.pos]
  · zprice [hi,hv,d.radius]
  · exact hi

def point (y : Y) (ψ : K) : Polar := (d.time y, ψ, 0)

/-- Stiff kernel modulated at the equatorial frequency. -/
def spine (y : Y) (ψ γ : K) (u : Param) : KC :=
  KC.phase (d.gap u * γ) * d.k.stiff u (d.point y ψ)

theorem lift_spine (y : Y) (ψ γ : K) : Lifts (d.spine y ψ γ) :=
  (d.lift_gap.mul (.const _)).phase.mul
    (d.law.smooth_stiff.lift.comp (LiftsOn.id.pair (.const _)) (fun _ _ => trivial))

variable {d : Scene}

theorem eq_stiff {γ} (hg : d.Good γ) {y} (hy : d.Small y) (φ : K)
    {z v w} (hz : High 0 z) (hv : High (10*d.a) v) (hw : Price (-10*d.a) w) :
    Count
      (fun u => KC.phase (d.hop u 0 * v + d.hop u 1 * w) *
        (KC.phase (d.gap u * γ) * d.k.stiff u (d.time y, φ, z)))
      (let F := γ/d.L.β + v/|d.L.β|
       ((F * strike (heddle d.call d.L) 0 (ink d.L.frm φ z F γ w) : K) : KC)) := by
  have m := d.law.symbol_stiff (d.enter hg hy φ hz hv hw)
  dsimp only at m
  rw [← (d.tuned 0).frame] at m
  refine Eq.trans (integralZ_congr ?_) m
  intro u _
  simp only [d.word_eq, KC.phase_add]
  ring

omit [Chime] [Tide] in
theorem eventually_high (x : K) (p : ℝ) : ∀ᶠ s in nhdsZ (0:K), High p (s*x) := by
  have h : LimZ (nhdsZ (0:K)) (fun s => s * x) (0 * x) := .mul .id (.const _)
  rw [zero_mul] at h
  filter_upwards [h.eventually_price (p := p+1) Price.zero] with _ h
  exact h.high (by linarith)

section
variable [Normal] [ElemTheory] {γ ψ dψ : K} {y : Y}
variable (hg : d.Good γ) (hy : d.Small y)
include hg hy

theorem tip_stiff {φ} (hp : Tip φ ψ dψ) (z v w : K) :
    Tip (fun s => ∫ᶻ u, KC.phase (s * (v * d.hop u 0 + w * d.hop u 1)) *
            (KC.phase (d.gap u * γ) * d.k.stiff u (d.time y, φ s, s*z)) ∂unitZ)
      0 ((-(γ/d.L.β)*z*fore d.call ψ - 2/d.L.β*port d.call ψ*w - d.call.slope*v : K) : KC) := by
  have m := tip_heddle d.L d.call d.radius.ne_zero hg.2.2.ne' hp
    ((Tip.id.mulc z).equal (zero_mul _) (one_mul _))
    (Tip.path _ (v/|d.L.β|))
    ((Tip.id.mulc w).equal (zero_mul _) (one_mul _))
  rw [mul_div_cancel₀ γ d.radius.ne_zero] at m
  have n := m.ofK
  rw [KC.ofK_zero] at n
  apply n.congr
  filter_upwards [eventually_high z 0, eventually_high v (10*d.a),
    eventually_high w (-10*d.a)] with s hz hv hw
  have e := eq_stiff hg hy (φ s) hz hv hw.price
  rw [← mul_div_assoc s]
  symm
  refine Eq.trans (integralZ_congr ?_) e
  intro u _
  dsimp only
  rw [show s * (v * d.hop u 0 + w * d.hop u 1) =
    d.hop u 0 * (s * v) + d.hop u 1 * (s * w) by ring]

theorem zero_spine (ψ : K) : Count (d.spine y ψ γ) 0 := by
  unfold Count spine point
  simpa only [zero_mul, KC.phase_zero, one_mul] using
    (tip_stiff hg hy (Tip.const ψ) 0 0 0).value

variable [IntegrationTheory]

theorem hop₀ (ψ : K) :
    Count (fun u => (KC.I * (d.hop u 0 : KC)) * d.spine y ψ γ u) (↑(-d.call.slope)) := by
  apply moment (a := 0) (d.lift_spine ..) (d.lift_hop.apply _) (fun u => d.price_hop u 0)
  simpa only [one_mul, zero_mul, add_zero, mul_zero, sub_zero, mul_one, zero_sub] using!
    tip_stiff hg hy (Tip.const ψ) 0 1 0

theorem hop₁ (ψ : K) :
    Count (fun u => (KC.I * (d.hop u 1 : KC)) * d.spine y ψ γ u)
      (↑(-(2/d.L.β*port d.call ψ))) := by
  apply moment (a := 0) (d.lift_spine ..) (d.lift_hop.apply _) (fun u => d.price_hop u 1)
  simpa only [one_mul, zero_mul, zero_add, mul_zero, sub_zero, mul_one, zero_sub] using!
    tip_stiff hg hy (Tip.const ψ) 0 0 1

theorem gap_once (ψ : K) :
    Count (fun u => (d.gap u : KC) * d.spine y ψ γ u) 0 := by
  have t : Tip (fun s => ∫ᶻ u, KC.phase (s * d.gap u) * d.spine y ψ γ u ∂unitZ) 0 0 := by
    refine (Tip.const _).congr ?_
    filter_upwards [eventually_high 1 (10*d.a)] with s hs
    simp only [mul_one] at hs
    symm
    refine (integralZ_congr ?_).trans (zero_spine (d.good_add hg hs) hy ψ)
    intro u _
    simp only [spine, mul_add, KC.phase_add, mul_comm s]
    ring
  have m := moment (d.lift_spine ..) d.lift_gap d.price_gap t
  apply (m.mul (-KC.I)).congr
  · intro u; rw [← mul_assoc, ← mul_assoc]; simp
  · ring

theorem gap_twice (ψ : K) :
    Count (fun u => (KC.I * (d.gap u : KC)) * ((d.gap u : KC) * d.spine y ψ γ u)) 0 := by
  apply moment (a := 0) (d.lift_gap.ofK.mul (d.lift_spine ..)) d.lift_gap d.price_gap
  refine (Tip.const _).congr ?_
  filter_upwards [eventually_high 1 (10*d.a)] with s hs
  simp only [mul_one] at hs
  symm
  refine (integralZ_congr ?_).trans (gap_once (d.good_add hg hs) hy ψ)
  intro u _
  simp only [spine, mul_add, KC.phase_add, mul_comm s]
  ring

end

variable (d)

def sound (ψ : K) (y : Y) : K :=
  strike (weakTest d.ℓ (heddle d.call d.L) d.χ (d.time y)) d.v
    (pigment d.L.frm d.L.β ψ)

def pitch (ψ : K) (y : Y) : K :=
  d.sound ψ y - y 1 * fore d.call ψ

theorem weak {γ} (hg : d.Good γ) {y} (hy : d.Small y) (ψ : K) :
    Count (fun u => KC.phase (d.gap u * γ) * d.k.weak u (d.point y ψ))
      ((γ/d.L.β * d.sound ψ y : K) : KC) := by
  have m := d.law.symbol_weak (d.enter hg hy ψ High.zero High.zero Price.zero)
  dsimp only at m
  rw [← (d.tuned 0).frame, zero_div, add_zero] at m
  have ib := ink_equator d.L.frm d.L.β ψ hg.2.2.ne'
  rw [mul_div_cancel₀ _ d.radius.ne_zero] at ib
  rw [ib] at m
  refine Eq.trans (integralZ_congr ?_) m
  intro u _
  have e := d.word_eq γ 0 0 u
  simp only [zero_div, add_zero, mul_zero] at e
  dsimp only
  rw [e, mul_comm]
  rfl

end Scene

/-! ## A dilated kernel

To prove the estimates (including derivative estimates) at once, we
deform the kernel and the jumps out to a radius much larger than ℓ,
keeping the jump parameters fixed. We explicitly compute the answer and
its derivative at the center of this disc. Then the errors at ℓ are
controlled by a simple Schwarz estimate.

Here are conventions for the deformation parameter s:

* move latitude, longitude from the equator linearly in s.
* increments in sheared longitude (ψ) are taken to be ℓs times `gap`.
* however, the corresponding shift in longitude at kernel evaluation
  is taken to be s² times `gap` — just so we won't need a moment
  identity for the angular derivative of the kernel.
-/

namespace Tip

omit [Tide] [Chime] in section

theorem vel (v : K) : Tip (fun s : K => s*v) 0 v := by
  simpa using id.mulc v

variable {A B : Type} [AddCommGroup A] [Module K A] [Prices A] [Arcs A] [Cart A]
  [AddCommGroup B] [Module K B] [Prices B] [Arcs B] [Cart B]
  {f : K → A} {x v : A}

omit [Arcs A] [Cart A] [Arcs B] [Cart B] in
theorem pair {g : K → B} {y w} (hf : Tip f x v) (hg : Tip g y w) :
    Tip (fun s => (f s, g s)) (x, y) (v, w) :=
  ⟨congrArg₂ _ hf.value hg.value, hf.deriv.pair hg.deriv⟩

theorem comp [ArcTheory] {g : A → B} (hf : Tip f x v) (hg : HolAt g x) :
    Tip (fun s => g (f s)) (g x) (difZ g x v) := by
  rw [← hf.value] at hg ⊢
  exact ⟨rfl, hf.deriv.comp hg⟩

end
end Tip

namespace Scene
variable (d : Scene)

def rest (i : Fin 2) : Shell :=
  ((d.ℓ ^ 2 : K))⁻¹ • (d.k.mat i i - (d.k.stiff + d.ℓ • d.k.weak))

def muscle (i : Fin 2) (s : K) (u : Param) (x : Polar) : KC :=
  d.k.stiff u x + s * (d.k.weak u x + s * d.rest i u x)

theorem muscle_end (i u x) : d.muscle i d.ℓ u x = d.k.mat i i u x := by
  have : (d.ℓ : KC) ≠ 0 := by simpa using d.scale.ne_zero
  simp [muscle, rest, Algebra.smul_def]
  field_simp
  ring

theorem rest_smooth (i : Fin 2) : Smooth (d.rest i) where
  lift := (LiftsOn.const _).smul ((d.law.smooth_mat i i).lift.sub
    (d.law.smooth_stiff.lift.add ((LiftsOn.const _).smul d.law.smooth_weak.lift)))
  angular u t x := (Hol.const _).smul (((d.law.smooth_mat i i).angular u t x).sub
    ((d.law.smooth_stiff.angular u t x).add ((Hol.const _).smul (d.law.smooth_weak.angular u t x))))

/-- Velocity of the angular shift. -/
def aim (y : Y) : K := -d.L.σ * y 0

def elbow (ψ : K) (y : Y) (s t : K) (u : Param) : Polar :=
  (d.time y, ψ + s*d.aim y - (s*s) * (t*d.gap u), s*y 1)

def joint (ψ : K) (y : Y) (u : Param) : KC :=
  difZ (fun x => d.k.stiff u (d.time y, x)) (ψ,0) (d.aim y, y 1)

theorem tip_muscle [ArcTheory] (i : Fin 2) (ψ : K) (y : Y) (t : K) (u : Param) :
    Tip (fun s => d.muscle i s u (d.elbow ψ y s t u))
      (d.k.stiff u (d.point y ψ))
      (d.joint ψ y u + d.k.weak u (d.point y ψ)) := by
  have angle : Tip (fun s => (d.elbow ψ y s t u).2) (ψ,0) (d.aim y, y 1) := by
    apply Tip.pair _ (Tip.vel _)
    apply ((Tip.path ..).sub ((Tip.id.mul Tip.id).mulc _)).equal <;> simp

  have stiff := angle.comp ((d.law.smooth_stiff.angular u (d.time y) _).at_disc mem_disc_self)
  have weak := angle.comp ((d.law.smooth_weak.angular u (d.time y) _).at_disc mem_disc_self)
  have rest := angle.comp (((d.rest_smooth i).angular u (d.time y) _).at_disc mem_disc_self)
  apply (stiff.add (Tip.id.ofK.mul (weak.add (Tip.id.ofK.mul rest)))).equal <;>
    simp [point, joint]

/-- Exponent for the disc of deformation. -/
def η : ℝ := 10^25 * d.a

theorem one_lt : d.a < d.η := by
  unfold η; linarith only [d.pos]

theorem price_σ : Price 0 d.L.σ := by
  simpa [Line.σ] using d.radius.price.div d.radius.abs.low

theorem price_aim {y} (hy : d.Small y) : Price (-10*d.a) (d.aim y) := by
  simpa only [zero_add, aim] using d.price_σ.neg.mul (hy 0)

theorem count_joint [ArcTheory] [IntegrationTheory] [ElemTheory] [Normal]
    {γ} (hg : d.Good γ) {y} (hy : d.Small y) (ψ : K) :
    Count (fun u => KC.phase (d.gap u * γ) * (d.joint ψ y u + d.k.weak u (d.point y ψ)))
      (↑(γ/d.L.β * d.pitch ψ y)) := by
  have j : Count (fun u => KC.phase (d.gap u * γ) * d.joint ψ y u)
      (↑(-(γ/d.L.β)*y 1*fore d.call ψ)) := by
    have h := tip_stiff hg hy (Tip.path ψ (d.aim y)) (y 1) 0 0
    simp only [zero_mul, add_zero, mul_zero, KC.phase_zero, one_mul, sub_zero] at h
    refine Tip.unique (x := integralZ unitZ (d.spine y ψ γ)) ?_ h
    apply Tip.integral (r := d.η)

    · intro u _
      refine (Hol.const _).mul ?_
      refine (d.law.smooth_stiff.angular u (d.time y) (ψ,0)).comp ?_ ?_
      · exact ((Hol.const _).add (Hol.id.mul (.const _))).pair (Hol.id.mul (.const _))
      · intro s hs
        have hs := mem_disc.mp hs
        rw [sub_zero] at hs
        apply mem_disc.mpr
        simp only [Prod.mk_sub_mk, add_sub_cancel_left, sub_zero]
        have hη : 0 < d.η + -10*d.a := by unfold η; linarith only [d.pos]
        exact ⟨_, hη, hs.price.mul (d.price_aim hy), hs.price.mul (hy 1)⟩
    · intro s _
      exact (d.lift_gap.mul (.const _)).phase.mul
        (d.law.smooth_stiff.lift.comp (LiftsOn.id.pair (.const _)) (fun _ _ => trivial))
    · intro u _
      exact (((Tip.path ψ (d.aim y)).pair (Tip.vel (y 1))).comp
        ((d.law.smooth_stiff.angular u (d.time y) _).at_disc mem_disc_self)).cmul _
  apply (j.add (d.weak hg hy ψ)).congr
  · intro _; rw [mul_add]
  · rw [pitch, ← KC.ofK_add]
    congr 1; ring

/-- Envelope probe. Here `v` is the value and `x`, `z` are the D derivatives. -/
def touch (ψ : K) (y : Y) (γ : K) (v x z : KC) : KC :=
  ((γ/d.L.β * d.pitch ψ y : K) : KC) * v -
    ((2/d.L.β * port d.call ψ : K) : KC) * z -
    d.call.slope * x

def taps (u : Param) (x z a b : KC) : KC :=
  KC.I * d.hop u 0 * x + KC.I * d.hop u 1 * z +
    d.gap u * a + KC.I * d.gap u * d.gap u * b

variable [ArcTheory] [IntegrationTheory] [ElemTheory] [Normal]

/-- Exact first-order probe calculation: from the jet of a trial wave
input, compute the jet of the kernel output. In `taps`, `a` can
account for the longitudinal derivative of the envelope and `b` for
the chirp derivative. Both disappear in the output thanks to the
vanishing-on-ruling property. -/
theorem tip_touch {γ} (hg : d.Good γ) {y} (hy : d.Small y)
    {i : Fin 2} {ψ t : K} {v x z a b : KC}
    {A F : K → Param → KC}
    (hF : ∀ s u, F s u = d.muscle i s u (d.elbow ψ y s t u) * A s u)
    (hol : ∀ u, Hol (fun s => F s u) (disc d.η 0))
    (lift : ∀ s, Lifts (F s))
    (tip : ∀ u, Tip (fun s => A s u)
      (KC.phase (d.gap u * γ) * v)
      (KC.phase (d.gap u * γ) * d.taps u x z a b)) :
    Tip (fun s => integralZ unitZ (F s)) 0 (d.touch ψ y γ v x z) := by
  let top := fun u => v * d.spine y ψ γ u
  let d1 := fun u => v *
    (KC.phase (d.gap u * γ) * (d.joint ψ y u + d.k.weak u (d.point y ψ)))
  let d2 := fun u => d.taps u x z a b * d.spine y ψ γ u
  have t0 : ∀ u, Tip (fun s => F s u) (top u) (d1 u + d2 u) := by
    intro u
    simp only [hF]
    unfold top d1 d2 spine
    apply ((d.tip_muscle ..).mul (tip u)).equal <;> ring
  apply (Tip.integral (μ := unitZ) (fun u _ => hol u) (fun s _ => lift s)
    (fun u _ => t0 u)).equal
  · exact Eq.trans ((zero_spine hg hy ψ).mul v) (mul_zero v)
  have c2 : Count d2
      (-((2/d.L.β * port d.call ψ : K) : KC) * z - d.call.slope * x) := by
    refine (((((hop₀ hg hy ψ).mul x).add ((hop₁ hg hy ψ).mul z)).add
      ((gap_once hg hy ψ).mul a)).add ((gap_twice hg hy ψ).mul b)).congr ?_ ?_
    · intro u; unfold d2 taps; ring
    · simp only [KC.ofK_neg]; ring
  refine Eq.trans (((d.count_joint hg hy ψ).mul v).add c2) ?_
  unfold touch
  ring

end Scene

/-! ### Application to the wave -/

omit [Chime] [Tide] in
theorem price_unit {x : K} (hx : x ∈ unitZ.set) : Price 0 x := by
  rw [unitZ_set_k] at hx
  exact Price.one.of_le hx.1 hx.2

namespace Scene
variable (d : Scene)

def veer (t r : K) (u : Param) : K := ((r-t)*d.ℓ)*d.gap u

def along (ψ t s : K) (u : Param) (r : K) : K :=
  ψ + s*d.veer t r u

/-- Chirp increment in the wave, with variation parameter `b`. -/
def hum (i : Fin 2) (ψ t s b : K) (u : Param) : K :=
  ((∫ᶻ r, d.g i (d.along ψ t s u r) ∂unitZ) + b) * d.gap u

/-- Wave integrand, including diagonal kernel and arbitrary longitudinal tester `B`. -/
def arm (i : Fin 2) (B : K → KC) (ψ : K) (y : Y) (t s b : K) (u : Param) : KC :=
  d.muscle i s u (d.elbow ψ y s t u) *
    (KC.phase (d.hum i ψ t s b u) *
      (B (d.along ψ t s u 0) * d.U i (d.along ψ t s u 1) (y + s • d.hop u)))

def strikeOut (i : Fin 2) (ψ : K) (y : Y) (γ : K) : KC :=
  d.touch ψ y γ (d.U i ψ y)
    (-KC.I * difZ (d.U i ψ) y (arr2 1 0)) (-KC.I * difZ (d.U i ψ) y (arr2 0 1))

theorem along_mem (ψ : K) {t r s : K} (ht : Price 0 t) (hr : Price 0 r)
    (hs : s ∈ disc d.η 0) (u : Param) :
    d.along ψ t s u r ∈ disc d.p ψ := by
  have hs := mem_disc.mp hs
  rw [sub_zero] at hs
  apply mem_disc.mpr
  rw [along, add_sub_cancel_left]
  apply (hs.price.mul (((hr.sub ht).mul d.scale.price).mul (d.price_gap u))).high
  unfold η loss
  linarith only [abs_le.mp d.width, abs_le.mp d.r_ok, d.pos]

theorem hol_g (i : Fin 2) (ψ : K) {t r} (ht : Price 0 t) (hr : Price 0 r) (u : Param) :
    Hol (fun s => d.g i (d.along ψ t s u r)) (disc d.η 0) :=
  ((d.tuned i).ribbon.hol ψ).comp ((Hol.const _).add (.mul .id (.const _)))
    (fun _ hs => d.along_mem ψ ht hr hs u)

theorem lift_g (i : Fin 2) (ψ t s : K) (u : Param) :
    Lifts (fun r => d.g i (d.along ψ t s u r)) :=
  (d.tuned i).ribbon.lifts.comp
    ((LiftsOn.const _).add (.mul (.const _) (.mul (.mul (.sub .id (.const _)) (.const _)) (.const _))))
    (fun _ _ => trivial)

variable [ArcTheory]

theorem tip_hum [IntegrationTheory] (i : Fin 2) (ψ : K) {t} (ht : Price 0 t) (b : K) :
    ∃ c, ∀ u, Tip (fun s => d.hum i ψ t s b u)
      (d.gap u * (d.g i ψ + b)) ((c * d.gap u) * d.gap u) := by
  let dg := difZ (d.g i) ψ 1
  let C r := dg * ((r-t)*d.ℓ)
  refine ⟨integralZ unitZ C, fun u => ?_⟩
  have p (r) : Tip (fun s => d.g i (d.along ψ t s u r)) (d.g i ψ) (C r * d.gap u) := by
    have h := ((d.tuned i).ribbon.hol ψ).at_disc mem_disc_self
    apply ((Tip.path ..).comp h).equal rfl
    rw [h.difZ_eq_smul, smul_eq_mul]
    unfold C dg veer; ring
  have int := Tip.integral (fun _ hr => d.hol_g i ψ ht (price_unit hr) u)
    (fun s _ => d.lift_g i ψ t s u) (fun r _ => p r)
  rw [integralZ_const, unitZ_mass, one_smul, integralZ_mul_const] at int
  apply ((int.add (.const b)).mulc (d.gap u)).equal (mul_comm ..)
  rw [add_zero]

theorem tip_card (i : Fin 2) (ψ t : K) (y : Y) :
    ∃ c : KC, ∀ u, Tip (fun s => d.U i (d.along ψ t s u 1) (y + s • d.hop u)) (d.U i ψ y)
      ((d.gap u : KC) * c +
        d.hop u 0 * difZ (d.U i ψ) y (arr2 1 0) +
        d.hop u 1 * difZ (d.U i ψ) y (arr2 0 1)) := by
  let D := difZ (Function.uncurry (d.U i)) (ψ,y)
  have h := ((d.web i).hol ψ y).atZ ((NearZ.disc ..).prod (NearZ.disc ..))
  let v := ((1-t)*d.ℓ, (0:Y))
  refine ⟨D v, fun u => ?_⟩
  have hy : Tip (fun s : K => y + s • d.hop u) y (d.hop u) := by
    refine ⟨by simp, ?_⟩
    simpa using (HasDifZ.const y).add (Tip.id.deriv.smul (.const (d.hop u)))
  apply (((Tip.path ψ (d.veer t 1 u)).pair hy).comp h).equal rfl
  have dy (w : Y) : difZ (d.U i ψ) y w = D (0,w) := by
    have p : HasDifZ (fun x => (ψ, x)) y w (0,w) := (HasDifZ.const _).pair .id
    exact (p.comp h).difZ
  rw [dy, dy]
  have eq : (d.veer t 1 u, d.hop u) =
      d.gap u • v + d.hop u 0 • (0, arr2 1 0) + d.hop u 1 • (0, arr2 0 1) := by
    ext j
    · simp [v, veer]; ring
    · fin_cases j <;> simp [v]
  rw [eq, h.difZ_dir_add, h.difZ_dir_add, h.difZ_dir_smul, h.difZ_dir_smul, h.difZ_dir_smul]
  simp [D, Algebra.smul_def]

theorem tip_left (ψ t : K) {B : K → KC} (h : HolAt B ψ) :
    ∃ c : KC, ∀ u, Tip (fun s => B (d.along ψ t s u 0)) (B ψ) ((d.gap u : KC) * c) := by
  refine ⟨((0-t)*d.ℓ) • difZ B ψ 1, fun u => ?_⟩
  apply ((Tip.path ψ (d.veer t 0 u)).comp h).equal rfl
  rw [h.difZ_eq_smul]
  simp [veer, Algebra.smul_def]; ring

/-- At s = 0, the deformed kernel applied to the deformed trial wave
vanishes, and its first derivative is given by the probe envelope
operator, with the chirp variation included. -/
theorem tip_arm [ElemTheory] [IntegrationTheory] [Normal]
    {i : Fin 2} {ψ t b : K} {y : Y} {B : K → KC}
    (hy : d.Small y) (hB : HolAt B ψ) (ht : Price 0 t)
    (hg : d.Good (d.g i ψ + b))
    (hol : ∀ u, Hol (fun s => d.arm i B ψ y t s b u) (disc d.η 0))
    (lift : ∀ s, Lifts (d.arm i B ψ y t s b)) :
    Tip (fun s => integralZ unitZ (d.arm i B ψ y t s b))
      0 (B ψ * d.strikeOut i ψ y (d.g i ψ + b)) := by
  obtain ⟨a, ha⟩ := d.tip_left ψ t hB
  obtain ⟨c, hc⟩ := d.tip_card i ψ t y
  obtain ⟨q, hq⟩ := d.tip_hum i ψ ht b
  let v := B ψ * d.U i ψ y
  let x := difZ (d.U i ψ) y (arr2 1 0)
  let z := difZ (d.U i ψ) y (arr2 0 1)
  let D (p : KC) := -KC.I * (B ψ * p)
  let A := a * d.U i ψ y + B ψ * c
  let packet s u := KC.phase (d.hum i ψ t s b u) *
    (B (d.along ψ t s u 0) * d.U i (d.along ψ t s u 1) (y + s • d.hop u))
  have p (u) : Tip (fun s => packet s u)
      (KC.phase (d.gap u * (d.g i ψ + b)) * v)
      (KC.phase (d.gap u * (d.g i ψ + b)) * d.taps u (D x) (D z) A (q*v)) := by
    apply ((hq u).phase.mul ((ha u).mul (hc u))).equal rfl
    have id (k p : KC) : KC.I * k * D p = k * B ψ * p := by
      calc _ = -(KC.I ^ 2) * (k * B ψ * p) := by unfold D; ring
           _ = _ := by rw [KC.I_sq, neg_neg, one_mul]
    rw [taps, id, id]
    unfold v A x z; rw [KC.ofK_mul, KC.ofK_mul]
    ring
  apply (d.tip_touch (i := i) (t := t) hg hy (fun _ _ => rfl) hol lift p).equal rfl
  unfold strikeOut touch D v x z
  ring

end Scene

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.Pr.Ping
