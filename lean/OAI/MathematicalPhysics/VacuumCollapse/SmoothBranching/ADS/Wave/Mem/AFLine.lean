module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.WaveCircle
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Pack.RadiationBasic
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseLift

/-!
# Equatorial packets

Coordinates for profiles on a ruling of an optical membrane
(ADS hmem; used e.g. in hcell). These are profiles over the zoom
field K; Fourier transforms, derivatives, etc. on this field include
arbitrarily small power-law corrections.

* `Line`: equatorial ruling, specified by a frame, time center τ and
  signed radius β. Use the longitudinal shear
  `ψ = φ − (q−τ)/β` on Pack radiation space (`q` retarded time).
  This choice makes `ψ` the carrier phase coordinate.
* `Line.pack`: multiply the envelope by the carrier phase (`stamp`);
  change from `ψ`, transverse variables to radiation coordinates and
  then back to oscillator variables. Scale to cell energy normalization:
  the lhs L² norm squared in oscillator variables is ℓ² times the norm
  squared of the envelope (`ψ`-**average** and transverse Lebesgue),
  for suitably localized and regular positive-frequency packet data.
* `Leaf`: one such packet's data (less the shared parameter `ℓ`).
* `Web`: bandwidth and support of an envelope. These matter down to
  the *exact price* when solving equations in tube spaces. `Ribbon`
  for a function of longitude alone.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.Mem

set_option autoImplicit false

@[expose] public section

noncomputable section

open Pack ZoomCalc
open scoped ComplexConjugate

variable [Zoom]

/-! ## Longitude functions and envelopes -/

/-- Periodic function with bandwidth `p`. -/
structure Ribbon {A R : Type} [Arcs A] [Reps A R] (p : ℝ) (f : K → A) : Prop where
  periodic : PeriodicAngle f
  lifts : Lifts f
  hol (x : K) : Hol f (disc p x)

/-- Transverse profile coordinates.
`y 0`: radial radiation-time displacement, `y 1`: vertical displacement. -/
abbrev Y := Fin 2 → K

abbrev Pattern (A : Type) := K → Y → A

/-- Envelope with bandwidth `p` longitudinal, `q` transverse, and transverse
extent `s` (support has `Price (-s)`). Larger parameters mean bigger space. -/
structure Web {A R : Type} [Zero A] [Arcs A] [Reps A R] (p q s : ℝ)
    (u : Pattern A) : Prop where
  periodic : PeriodicAngle u
  lifts : Lifts (Function.uncurry u)
  hol (ψ : K) (y : Y) : Hol (Function.uncurry u) (disc p ψ ×ˢ disc q y)
  support (ψ : K) (y : Y) : u ψ y ≠ 0 → Price (-s) y

/-! ## The stamp -/

section
variable {A : Type} [AddCommGroup A] [Module K A] [Prices A] [Arcs A] [Cart A]

/-- Periodic antiderivative after subtracting the mean; additive
constant chosen so that this too has mean zero. -/
def saw (f : K → A) (x : K) : A :=
  ∫ᶻ t, (t-K.pi) • f (x+t) ∂circleZ

/-- Add back the slope. -/
def primitive (f : K → A) (x : K) : A :=
  saw f x + x • integralZ circleZ f

end

/-- Required winding condition for periodicity of `stamp` when `g` is periodic. -/
def Wind (ℓ : K) (g : K → K) : Prop :=
  IntK (integralZ circleZ g / ℓ^2)

/-- Scalar carrier phase. Thus `g/ℓ²` is the local angular frequency. -/
def stamp (ℓ : K) (g : K → K) (ψ : K) : KC :=
  KC.phase (primitive g ψ / ℓ^2)

/-! ## Coordinate changes -/

/-- A ruling: equatorial frame, center time τ, signed radius β.
Frame convention active (as in `Pack.radiation`). -/
@[ext] structure Line where
  frm : KS3
  τ : K
  β : K

structure Line.Valid (L : Line) : Prop where
  time : Price 0 L.τ
  radius : ExactPrice 0 L.β

namespace Line

variable (L : Line)

/-- Ruling sign -/
def σ : K := L.β / |L.β|

/-- Longitudinal coordinate -/
def shear (p : Polar) : K := p.2.1 - (p.1-L.τ) / L.β

/-- Transverse coordinates -/
def transverse (ℓ : K) (p : Polar) : Y :=
  arr2 ((L.τ-p.1) / (|L.β| * ℓ)) (p.2.2 / ℓ)

/-- From longitudinal and transverse coordinates to radiation coordinates -/
def screen (ℓ ψ : K) (y : Y) : Polar :=
  (L.τ - |L.β| * ℓ*y 0, ψ - L.σ*ℓ*y 0, ℓ*y 1)

/-- Half-density factor times ℓ -/
def factor : K := (K.sqrt (2*K.pi*|L.β|))⁻¹

/-- Unitary normalization; no stamp -/
def fit (ℓ : K) (u : Pattern Hel) : Rad :=
  unradiation L.frm fun p => (L.factor/ℓ) • u (L.shear p) (L.transverse ℓ p)

/-- Film of the stamped packet (energy normalization) -/
def exposeFilm (ℓ : K) (g : K → K) (u : Pattern Hel) : Film :=
  fun p => L.factor • stamp ℓ g (L.shear p) • u (L.shear p) (L.transverse ℓ p)

def developFilm (ℓ : K) (g : K → K) (v : Film) : Pattern Hel :=
  fun ψ y => L.factor⁻¹ • conj (stamp ℓ g ψ) • v (L.screen ℓ ψ y)

/-- Stamped packet (energy normalization) -/
def pack (ℓ : K) (g : K → K) (u : Pattern Hel) : Rad :=
  unradiation L.frm (L.exposeFilm ℓ g u)

def unpack (ℓ : K) (g : K → K) (a : Rad) : Pattern Hel :=
  L.developFilm ℓ g (radiation L.frm a)

/-- Scalar version: one helicity -/
def packOne (ℓ : K) (hel : Fin 2) (g : K → K) (u : Pattern KC) : Rad :=
  L.pack ℓ g fun ψ y => Pi.single hel (u ψ y)

/-- Extract one helicity -/
def unpackOne (ℓ : K) (hel : Fin 2) (g : K → K) (a : Rad) : Pattern KC :=
  fun ψ y => L.unpack ℓ g a ψ y hel

end Line

/-! ## Leaf -/

/-- One packet's data; `g` is the stamp frequency with ℓ² factored out. -/
@[ext] structure Leaf where
  L : Line
  hel : Fin 2
  g : K → K
  U : Pattern KC

def Leaf.packet (x : Leaf) (ℓ : K) : Rad :=
  x.L.packOne ℓ x.hel x.g x.U

/-- `f/ℓ²` instantaneous radiation frequency -/
def Leaf.f (x : Leaf) (ψ : K) : K :=
  x.g ψ / x.L.β

/-! ## Basic API -/

section
variable {A R : Type} [Arcs A] [Reps A R] {p q s p' q' s' : ℝ}

theorem Ribbon.mono {f : K → A} (h : Ribbon p f) (le : p ≤ p') :
    Ribbon p' f :=
  ⟨h.periodic, h.lifts, fun x _ ha hm =>
    h.hol x ha (fun _ hx => disc_anti le (hm hx))⟩

theorem Web.mono [Zero A] {u : Pattern A} (h : Web p q s u)
    (hp : p ≤ p') (hq : q ≤ q') (hs : s ≤ s') :
    Web p' q' s' u :=
  ⟨h.periodic, h.lifts,
    fun ψ y _ ha hm => h.hol ψ y ha (fun _ hx =>
      ⟨disc_anti hp (hm hx).1, disc_anti hq (hm hx).2⟩),
    fun ψ y hy => (h.support ψ y hy).mono (neg_le_neg hs)⟩

end

instance : Reps Line (S3 × ℝ × ℝ) :=
  .inject (fun L => (L.frm, L.τ, L.β)) fun _ _ e =>
    Line.ext (congrArg Prod.fst e)
      (congrArg (·.2.1) e) (congrArg (·.2.2) e)

theorem liftsOn_line_iff {A R : Type} [Reps A R] {t : Set A} {L : A → Line} :
    LiftsOn L t ↔
    LiftsOn (fun a => (L a).frm) t ∧ LiftsOn (fun a => (L a).τ) t ∧ LiftsOn (fun a => (L a).β) t :=
  show LiftsOn (fun a => ((L a).frm, (L a).τ, (L a).β)) t ↔ _ from
  ⟨fun h => ⟨h.fst,h.snd.fst,h.snd.snd⟩, fun h => h.1.pair (h.2.1.pair h.2.2)⟩

instance : Arcs Line where
  arc L := Arc (fun t => (L t).frm) ∧ Arc (fun t => (L t).τ) ∧ Arc (fun t => (L t).β)
  const _ := ⟨.const _, .const _, .const _⟩
  congr h e := ⟨h.1.congr (fun _ hx => congrArg _ (e hx)),
    h.2.1.congr (fun _ hx => congrArg _ (e hx)), h.2.2.congr (fun _ hx => congrArg _ (e hx))⟩

structure LeafPath (x : K → Leaf) : Prop where
  line : Arc (fun t => (x t).L)
  hel : ∀ t ∈ delta, (x t).hel = (x 0).hel
  g : Arc (fun t => (x t).g)
  u : Arc (fun t => (x t).U)

instance : Arcs Leaf where
  arc := LeafPath
  const _ := ⟨.const _, fun _ _ => rfl, .const _, .const _⟩
  congr h e := ⟨h.line.congr (fun _ hx => congrArg _ (e hx)),
    fun _ hx => by rw [← e hx, ← e zero_mem_delta]; exact h.hel _ hx,
    h.g.congr (fun _ hx => congrArg _ (e hx)),
    h.u.congr (fun _ hx => congrArg _ (e hx))⟩

section
variable {A : Type} [AddCommGroup A] [Module K A] [Prices A] [Arcs A] [Cart A]

theorem saw_add (f g : K → A) : saw (f + g) = saw f + saw g := by
  funext x
  simp only [Pi.add_apply, saw, smul_add, integralZ_add]

theorem primitive_add (f g : K → A) : primitive (f + g) = primitive f + primitive g := by
  funext x
  rw [Pi.add_apply, primitive, primitive, primitive, saw_add, Pi.add_apply,
    show integralZ circleZ (f + g) = _ from integralZ_add _ f g, smul_add]
  exact add_add_add_comm ..

theorem saw_smul (t : K) (f : K → A) : saw (t • f) = t • saw f := by
  funext x
  rw [Pi.smul_apply, saw, saw, ← integralZ_smul]
  exact integralZ_congr (fun _ _ => smul_comm _ _ _)

theorem primitive_smul (t : K) (f : K → A) : primitive (t • f) = t • primitive f := by
  funext x
  rw [Pi.smul_apply, primitive, primitive, saw_smul, Pi.smul_apply,
    show integralZ circleZ (t • f) = _ from integralZ_smul _ t f, smul_add, smul_comm x]

def sawLinear : (K → A) →ₗ[K] (K → A) := ⟨⟨_, saw_add⟩, saw_smul⟩

def primitiveLinear : (K → A) →ₗ[K] (K → A) :=
  ⟨⟨_, primitive_add⟩, primitive_smul⟩

@[simp] theorem saw_zero : saw (0 : K → A) = 0 := sawLinear.map_zero
@[simp] theorem primitive_zero : primitive (0 : K → A) = 0 := primitiveLinear.map_zero

theorem periodic_saw {f : K → A} (hf : PeriodicAngle f) :
    PeriodicAngle (saw f) := by
  intro x k hk
  apply integralZ_congr
  intro t _
  dsimp only
  rw [add_right_comm, hf _ hk]

end

section
variable {ℓ : K} {g : K → K}

@[simp] theorem stamp_zero (ℓ : K) : stamp ℓ 0 = 1 := by
  funext ψ
  simp only [stamp, primitive_zero, Pi.zero_apply, zero_div, KC.phase_zero, Pi.one_apply]

theorem stamp_add (ℓ : K) (f g : K → K) :
    stamp ℓ (f + g) = stamp ℓ f * stamp ℓ g := by
  funext ψ
  rw [Pi.mul_apply, stamp, primitive_add, Pi.add_apply, add_div, KC.phase_add]
  rfl

theorem conj_stamp_mul_self (ℓ : K) (g : K → K) (ψ : K) :
    conj (stamp ℓ g ψ) * stamp ℓ g ψ = 1 := by
  rw [stamp, KC.conj_phase, ← KC.phase_add, neg_add_cancel, KC.phase_zero]

theorem Wind.periodic (h : Wind ℓ g) (hp : PeriodicAngle g) :
    PeriodicAngle (stamp ℓ g) := by
  intro ψ k hk
  unfold stamp primitive
  let m := integralZ circleZ g
  rw [periodic_saw hp _ hk, smul_eq_mul, smul_eq_mul,
      show (saw g ψ + (ψ + 2*K.pi*k)*m) / ℓ^2 =
        (saw g ψ + ψ*m)/ℓ^2 + 2*K.pi*(k*(m/ℓ^2)) by ring,
      KC.phase_add, ← KC.wave, (hk.mul h).wave_eq_one, mul_one]

namespace Line.Valid

variable {L : Line}

theorem factor_pos (h : L.Valid) : 0 < L.factor :=
  inv_pos.mpr (K.sqrt_pos.mpr (mul_pos (mul_pos (by norm_num) K.pi_pos)
    (abs_pos.mpr h.radius.ne_zero)))

theorem σ_eq (h : L.Valid) : L.σ = |L.β| / L.β :=
  (div_eq_div_iff (abs_ne_zero.mpr h.radius.ne_zero) h.radius.ne_zero).mpr
    (abs_mul_abs_self _).symm

theorem shear_screen (h : L.Valid) (ℓ ψ : K) (y : Y) :
    L.shear (L.screen ℓ ψ y) = ψ := by
  simp only [shear, screen, h.σ_eq]
  ring

theorem transverse_screen (h : L.Valid) (hℓ : ℓ ≠ 0) (ψ : K) (y : Y) :
    L.transverse ℓ (L.screen ℓ ψ y) = y := by
  simp only [transverse, screen, sub_sub_cancel]
  funext i
  fin_cases i
  · exact mul_div_cancel_left₀ _ (mul_ne_zero (abs_ne_zero.mpr h.radius.ne_zero) hℓ)
  · exact mul_div_cancel_left₀ _ hℓ

theorem screen_shear (h : L.Valid) (hℓ : ℓ ≠ 0) (p : Polar) :
    L.screen ℓ (L.shear p) (L.transverse ℓ p) = p := by
  have hb := h.radius.ne_zero
  have ha := abs_ne_zero.mpr hb
  simp only [screen, shear, transverse, h.σ_eq, arr2_0, arr2_1]
  refine Prod.ext ?_ (Prod.ext ?_ ?_) <;> dsimp only <;> field_simp <;> ring

theorem develop_expose (h : L.Valid) (hℓ : ℓ ≠ 0) (g : K → K) (u : Pattern Hel) :
    L.developFilm ℓ g (L.exposeFilm ℓ g u) = u := by
  funext ψ y
  rw [developFilm, exposeFilm, smul_comm _ L.factor, h.shear_screen,
    h.transverse_screen hℓ, inv_smul_smul₀ h.factor_pos.ne',
    ← mul_smul, conj_stamp_mul_self, one_smul]

theorem expose_develop (h : L.Valid) (hℓ : ℓ ≠ 0) (g : K → K) (v : Film) :
    L.exposeFilm ℓ g (L.developFilm ℓ g v) = v := by
  funext p
  rw [exposeFilm, developFilm, smul_comm _ L.factor⁻¹, h.screen_shear hℓ,
    smul_inv_smul₀ h.factor_pos.ne',
    ← mul_smul, mul_comm, conj_stamp_mul_self, one_smul]

end Line.Valid

end

/-! ## Linearity -/

namespace Line

variable (L : Line) (ℓ : K) (hel : Fin 2) (g : K → K)

theorem pack_add (x y : Pattern Hel) :
    L.pack ℓ g (x+y) = L.pack ℓ g x + L.pack ℓ g y := by
  unfold pack
  rw [← unradiation_add]
  congr 1
  funext p
  simp only [exposeFilm, Pi.add_apply, smul_add]

theorem pack_smul (c : KC) (x : Pattern Hel) :
    L.pack ℓ g (c • x) = c • L.pack ℓ g x := by
  unfold pack
  rw [← unradiation_smul]
  congr 1
  funext p
  simp only [exposeFilm, Pi.smul_apply]
  rw [smul_comm _ c, smul_comm _ c]

theorem unpack_add (a b : Rad) :
    L.unpack ℓ g (a+b) = L.unpack ℓ g a + L.unpack ℓ g b := by
  funext ψ y
  simp only [unpack, developFilm, radiation_add, Pi.add_apply, smul_add]

theorem unpack_smul (c : KC) (a : Rad) :
    L.unpack ℓ g (c • a) = c • L.unpack ℓ g a := by
  funext ψ y
  simp only [unpack, developFilm, radiation_smul, Pi.smul_apply]
  rw [smul_comm _ c, smul_comm _ c]

theorem packOne_add (x y : Pattern KC) :
    L.packOne ℓ hel g (x+y) = L.packOne ℓ hel g x + L.packOne ℓ hel g y := by
  unfold packOne
  rw [← pack_add]
  congr 1
  funext ψ v
  simp only [Pi.add_apply, Pi.single_add]

theorem packOne_smul (c : KC) (x : Pattern KC) :
    L.packOne ℓ hel g (c • x) = c • L.packOne ℓ hel g x := by
  unfold packOne
  rw [← pack_smul]
  congr 1
  funext ψ v
  simp only [Pi.smul_apply, Pi.single_smul]

theorem unpackOne_add (a b : Rad) :
    L.unpackOne ℓ hel g (a+b) = L.unpackOne ℓ hel g a + L.unpackOne ℓ hel g b := by
  funext ψ y
  rw [unpackOne, unpack_add]
  rfl

theorem unpackOne_smul (c : KC) (a : Rad) :
    L.unpackOne ℓ hel g (c • a) = c • L.unpackOne ℓ hel g a := by
  funext ψ y
  rw [unpackOne, unpack_smul]
  rfl

def packLinear : Pattern Hel →ₗ[KC] Rad where
  toFun := pack L ℓ g
  map_add' := pack_add L ℓ g
  map_smul' := pack_smul L ℓ g

@[simp] theorem pack_zero : pack L ℓ g 0 = 0 :=
  (packLinear L ℓ g).map_zero

def unpackLinear : Rad →ₗ[KC] Pattern Hel where
  toFun := unpack L ℓ g
  map_add' := unpack_add L ℓ g
  map_smul' := unpack_smul L ℓ g

@[simp] theorem unpack_zero : unpack L ℓ g 0 = 0 :=
  (unpackLinear L ℓ g).map_zero

def packOneLinear : Pattern KC →ₗ[KC] Rad where
  toFun := packOne L ℓ hel g
  map_add' := packOne_add L ℓ hel g
  map_smul' := packOne_smul L ℓ hel g

@[simp] theorem packOne_zero : packOne L ℓ hel g 0 = 0 :=
  (packOneLinear L ℓ hel g).map_zero

def unpackOneLinear : Rad →ₗ[KC] Pattern KC where
  toFun := unpackOne L ℓ hel g
  map_add' := unpackOne_add L ℓ hel g
  map_smul' := unpackOne_smul L ℓ hel g

@[simp] theorem unpackOne_zero : unpackOne L ℓ hel g 0 = 0 :=
  (unpackOneLinear L ℓ hel g).map_zero

/-! ## Changing the stamp

Multiplying by a longitudinal scalar before `packOne` is exactly how a
change of the stamp acts. This is useful not only for phase linearization
but for frequency commutator arguments with two slots.
-/

theorem packOne_stamp_add (dg : K → K) (u : Pattern KC) :
    L.packOne ℓ hel (g + dg) u =
    L.packOne ℓ hel g (fun ψ => stamp ℓ dg ψ • u ψ) := by
  unfold packOne pack
  congr 1
  funext p
  simp only [exposeFilm, stamp_add, Pi.mul_apply, mul_smul, Pi.smul_apply, Pi.single_smul]

open scoped ComplexConjugate in
theorem unpackOne_stamp_add (dg : K → K) (a : Rad) (ψ : K) :
    L.unpackOne ℓ hel (g + dg) a ψ =
    conj (stamp ℓ dg ψ) • L.unpackOne ℓ hel g a ψ := by
  funext y
  simp only [unpackOne, unpack, developFilm, stamp_add, Pi.mul_apply, map_mul,
    Pi.smul_apply, mul_smul]
  rw [smul_comm _ (conj (stamp ℓ dg ψ)), smul_comm _ (conj (stamp ℓ dg ψ))]

end Line

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.Mem
