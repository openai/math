module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Tube.Room
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ReflectPastTubeWardSymbol
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Tube.ProfileRays

/-!
# Symbol rows for pure and mixed charges

Coefficient fields for symbol algebra, in particular TT coordinates
along the families, and projections for the hard part of the parametrix.
See ADS, aprobe (characteristic algebra) and atube (charged waves).

Everything below uses the *real* symbols (no `i`). Concretely the real
momentum of a hard charge is the scaled carrier gradient without
phase correction. All operators are pointwise.

## Sheet rows

These are the principal fields over a sheet, i.e., an optical family `s`.
They include:
* `send`, `hear`: injection and projection for TT amplitudes in
  the potential.
* `soundOut`: obstruction in the kinetic row (image of symbol
  characterized by this, lowSlot and divergence); normalized
  so transport acts along the beam.
* `clear`: complementary partial inverse of the kinetic symbol.
* `speed`: linearized optical speed correction.
* `whole`: null-square current.

These describe the symbol on the collar of the sheet, `tube s (r*.8)`
in the slab. They are exact there and globally extended as coefficient
fields. Think of them as *any* such smooth fields satisfying the stated
identities and estimates. We pick specific ones using `Sym`.

## Charged fields

At a hard (nonzero) charge, pure or mixed:
* `symbol` at the reference coframe and charge momentum.
* `probe` shared test vector (unit pairing with momentum); pure
  uses internal time and mixed uses null cross-pairing.
* `gauge`: longitudinal projector.
* `cmp`: complementary rows (partial inverse of symbol).
* `cok`: obstruction.
* `tt`: projector to TT (in potential).
On mixed charges the last two vanish. Algebra is valid where the charge
can be supported (and in the specified band).

## Bounds and laws

See `SymAPI` below. When applying an operator to an amplitude, use its
global coefficient field with the available bounds, even if the
algebraic description makes sense locally.

-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching

set_option autoImplicit false

@[expose] public section
noncomputable section

namespace ADS.Tube
open scoped Extensions.Matrix
open CEFE
open scoped Matrix Matrix.Norms.Elementwise ContDiff
open scoped FastInstances FastInstances.Normed FastInstances.Elementwise Fleet

sb_fix_matrix
open Ultra

namespace Lines
open Size.Extensions
open scoped Toll.Tactic PolyFamily
open CEFE.Wave

/-! ## Exterior symbol -/

/-- Contraction on a three-form. -/
def ctr₃ {E : Type} [AddCommGroup E] [Module ℝ E] (p : V 4) (q : Tri E) : Two E :=
  -- e.g. (01) = −p₂ q₃ + p₃ q₂
  (-cross3 (tail p) (tail q), long3 (tail p) (q 0) - p 0 • tail q)

/-- Covector wedged with two-form. -/
def wedge₂ {E : Type} [AddCommGroup E] [Module ℝ E] (p : V 4) (z : Two E) : Tri E :=
  w12 (· • ·) p z

poly_compile [ctr₃, wedge₂]

@[toll_rule]
theorem bi_ctr₃ {E : Type} [AddCommGroup E] [Module ℝ E] :
    IsBilinearMap ℝ (ctr₃ (E := E)) := by poly_fam

@[toll_rule]
theorem bi_wedge₂ {E : Type} [AddCommGroup E] [Module ℝ E] :
    IsBilinearMap ℝ (wedge₂ (E := E)) := by poly_fam

/-- Bundle a linear operation, using the conformal polynomial tactic. -/
def asCL {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    (f : E → F) (h : IsLinearMap ℝ f := by poly_fam) : E →L[ℝ] F :=
  h.tubeCL

/-- Real principal symbol at a background of vanishing potential. -/
def princ (m : Mtx) (p : V 4) : Split →L[ℝ] Res :=
  asCL (fun u => (long4 p u.I, wedgeK p u.U, wedge₂ p u.b, kin m p u.a))

/-! ## Collar and sheet fields -/

variable [Setup]

def collar [Load] (s : Bool) : Set (V 4) := tube s (r * 0.8)

def prism [Load] (s : Bool) (x : V 4) : Sym.Prism :=
  (frame x, optic s x, across s 2 x)

/-- Range for extending chart symbol fields. -/
def shell : Set Sym.Prism :=
  Classical.epsilon fun K => IsCompact K ∧ (∀ d ∈ K, Sym.Bright d) ∧
    ∀ [Ready] [Pick] (s : Bool), Ev (∀ x ∈ slab ∩ collar s, prism s x ∈ K)

/-- Extend a coefficient from the collar. -/
def lay [Load] {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (s : Bool) (f : Sym.Prism → F) : Fld F :=
  blanket shell f ∘ prism s

section
variable [Load]

@[irreducible] def send (s : Bool) : Fld (V 2 →L[ℝ] Pot) :=
  lay s fun d => asCL (Sym.castTT d)

@[irreducible] def hear (s : Bool) : Fld (Pot →L[ℝ] V 2) :=
  lay s fun d => asCL (Sym.readTT d)

@[irreducible] def clear (s : Bool) : Fld (Tri HP →L[ℝ] Pot) :=
  lay s fun d => asCL (Sym.cmp d)

@[irreducible] def soundOut (s : Bool) : Fld (Tri HP →L[ℝ] V 2) :=
  lay s fun d => asCL (Sym.cok d)

@[irreducible] def speed (s : Bool) : Fld (Frm (V 4) →L[ℝ] ℝ) :=
  lay s fun d => asCL (Sym.speed d.m d.p ∘ legsMat)

@[irreducible] def whole (s : Bool) : Fld (Current) :=
  lay s fun d => Sym.pp d.m d.p

@[irreducible] def readPP (s : Bool) : Fld (Current →L[ℝ] ℝ) :=
  lay s fun d => asCL (Sym.readPP d.m d.p)

@[irreducible] def inside (s : Bool) : Fld (V 4) :=
  lay s fun d => Sym.inside d.m d.p

@[irreducible] def axis (s : Bool) : Fld (V 4) :=
  lay s fun d => Sym.test₀ d.m d.p

@[irreducible] def time (s : Bool) : Fld (ℝ) :=
  lay s fun d => Sym.vec d.m d.p 0

@[irreducible] def invTime (s : Bool) : Fld ℝ :=
  lay s fun d => (Sym.vec d.m d.p 0)⁻¹

end

/-! ## Charged fields -/

def crossTerm [Load] (x : V 4) : ℝ :=
  dot4 (optic true x) (time false x • beam false x)

/-- Range for dividing by the optical cross-term on mixed interactions. -/
def crossShell : Set ℝ :=
  Classical.epsilon fun K => IsCompact K ∧ 0 ∉ K ∧
    ∀ [Ready] [Pick],
      Ev (∀ x ∈ slab ∩ (collar false ∩ collar true), crossTerm x ∈ K)

def crossInv [Load] : Fld ℝ :=
  blanket crossShell (·⁻¹) ∘ crossTerm

/-- Pole packaged as a bilinear operator. -/
def biPole (m : Mtx) : V 4 →L[ℝ] Tri HP →L[ℝ] Pot :=
  (show IsBilinearMap ℝ (pole m) by poly_fam).toContinuousBilinearMap

/-- Cases for single-family or mixed. Zero charge defaults to mixed. -/
def pickBranch {α : Type} (k : Charge) (single : Bool → α) (mixed : α) : α :=
  if k false = 0 ∧ k true ≠ 0 then single true
  else if k true = 0 ∧ k false ≠ 0 then single false else mixed

section
variable [UIdx] [Load]

@[irreducible] def symbol (k : Charge) : Fld (Split →L[ℝ] Res) :=
  fun x => princ (frame x) (moment k x)

@[irreducible] def probe (k : Charge) : Fld (V 4) :=
  pickBranch k
    (fun s => (beat s k)⁻¹ • axis s)
    (fun x => ((beat true k)⁻¹ * crossInv x * time false x) • beam false x)

@[irreducible] def cmpE (k : Charge) : Fld (Frm Tcr →L[ℝ] Tcr) :=
  fun x => asCL (contract4 (probe k x))

@[irreducible] def cmpF (k : Charge) : Fld (Two TAlg →L[ℝ] Frm TAlg) :=
  fun x => asCL (Sym.ctr₂ (probe k x))

@[irreducible] def cmpG (k : Charge) : Fld (Tri LorAlg →L[ℝ] Two LorAlg) :=
  fun x => asCL (ctr₃ (probe k x))

/-- Potential gauge projector. -/
@[irreducible] def gaugeA (k : Charge) : Fld (Pot →L[ℝ] Pot) :=
  fun x => asCL (long4 (moment k x) ∘ contract4 (probe k x))

@[irreducible] def cmpH (k : Charge) : Fld (Tri HP →L[ℝ] Pot) :=
  pickBranch k
    (fun s => (beat s k)⁻¹ • clear s)
    (fun x =>
      let r := (2 * beat false k * beat true k)⁻¹ * crossInv x
      let L := blanket port.range biPole (frame x) (moment k x)
      r • (L - (gaugeA k x).comp L))

@[irreducible] def cmp (k : Charge) : Fld (Res →L[ℝ] Split) :=
  fun x => ((cmpE k x).comp (asCL Res.E)).prod <|
    ((cmpF k x).comp (asCL Res.F)).prod <|
      ((cmpG k x).comp (asCL Res.G)).prod ((cmpH k x).comp (asCL Res.H))

@[irreducible] def gaugeU (k : Charge) : Fld (Frm TAlg →L[ℝ] Frm TAlg) :=
  fun x => asCL (long4 (moment k x) ∘ contract4 (probe k x))

@[irreducible] def gaugeE (k : Charge) : Fld (Frm (V 4) →L[ℝ] Frm (V 4)) :=
  fun x => asCL (long4 (moment k x) ∘ contract4 (probe k x))

@[irreducible] def gaugeB (k : Charge) : Fld (Two LorAlg →L[ℝ] Two LorAlg) :=
  fun x => asCL (wedgeK (moment k x) ∘ Sym.ctr₂ (probe k x))

@[irreducible] def gauge (k : Charge) : Fld (Split →L[ℝ] Split) :=
  fun x => (0 : Split →L[ℝ] Tcr).prod <|
    ((gaugeU k x).comp (asCL Split.U)).prod <|
      ((gaugeB k x).comp (asCL Split.b)).prod ((gaugeA k x).comp (asCL Split.a))

@[irreducible] def tt (k : Charge) : Fld (Pot →L[ℝ] Pot) :=
  pickBranch k (fun s x => (send s x).comp (hear s x)) 0

@[irreducible] def cok (k : Charge) : Fld (Tri HP →L[ℝ] V 2) :=
  pickBranch k soundOut 0

end

/-! ## Bounds and laws -/

/-- Parameter family of fields with mild derivatives after the nineteenth. -/
structure Static {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : [UIdx] → [Load] → Fld E) : Prop where
  family : Ev (Family (vary f))
  season [Pick] {x : Hy (V 4)} : Ev (x ∈ slab) → SeasonAt q₀ 19 f x
  spot [Pick] : Spot slab q₀ 0 f
  pdSpot [Pick] (i : Fin 4) : Spot slab q₀ 0 (pd i f)

/-- Charge-dependent version with losses. -/
structure Pricing {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : [UIdx] → [Load] → Charge → Fld E) : Prop where
  family : Ev (∀ k, Family (vary (f k)))
  spot [Pick] {k : Hy Charge} : Ev (Band k) → Spot slab q₀ 0 (f k)
  pdSpot [Pick] {k : Hy Charge} : Ev (Band k) → ∀ i : Fin 4, Spot slab q₀ 0 (pd i (f k))

/-! ### Exact laws, on a sheet -/

section
variable [Load]

/-- A potential mode in the kernel. -/
def Polar (s : Bool) (x : V 4) (a : Pot) : Prop :=
  kin (frame x) (optic s x) a = 0

structure Illuminated (s : Bool) (x : V 4) : Prop where
  /- Geometric identification -/
  bright : Sym.Bright (prism s x)
  light : Sym.Light (frame x) (optic s x)
  vec_eq : Sym.vec (frame x) (optic s x) = time s x • beam s x
  time_ne : time s x ≠ 0
  invTime_eq : invTime s x = (time s x)⁻¹
  send_eq (t) : send s x t = Sym.castTT (prism s x) t
  hear_eq (a) : hear s x a = Sym.readTT (prism s x) a
  clear_eq (h) : clear s x h = Sym.cmp (prism s x) h
  soundOut_eq (h) : soundOut s x h = Sym.cok (prism s x) h
  speed_eq (e) : speed s x e = Sym.speed (frame x) (optic s x) (legsMat e)
  whole_eq : whole s x = Sym.pp (frame x) (optic s x)
  readPP_eq (j) : readPP s x j = Sym.readPP (frame x) (optic s x) j
  inside_eq : inside s x = Sym.inside (frame x) (optic s x)
  axis_eq : axis s x = Sym.test₀ (frame x) (optic s x)
  time_eq : time s x = Sym.vec (frame x) (optic s x) 0

  /- TT -/
  axis_dot : dot4 (optic s x) (axis s x) = 1
  kin_send (t) : Polar s x (send s x t)
  kin_long (z) : Polar s x (long4 (optic s x) z)
  axis_send (t) : contract4 (axis s x) (send s x t) = 0
  hear_send (t) : hear s x (send s x t) = t
  hear_long (z) : hear s x (long4 (optic s x) z) = 0
  hear_clear (h) : hear s x (clear s x h) = 0
  axis_clear (h) : contract4 (axis s x) (clear s x h) = 0
  clear_kin (a) :
    clear s x (kin (frame x) (optic s x) a) =
      a - long4 (optic s x) (contract4 (axis s x) a) - send s x (hear s x a)

  /- Transport -/
  soundOut_kin (a) : soundOut s x (kin (frame x) (optic s x) a) = 0
  soundOut_angle {a} (ha : Polar s x a) (ζ) :
    soundOut s x (kin (frame x) ζ a) = dot4 ζ (beam s x) • hear s x a
  soundOut_speed {a} (ha : Polar s x a) (e) :
    soundOut s x (kin (legsMat e) (optic s x) a) = -speed s x e • hear s x a
  dispersion {a} (ha : Polar s x a) {ζ} (hζ : dot4 ζ (beam s x) = 0) :
    soundOut s x (kin (frame x) ζ (clear s x (kin (frame x) ζ a))) =
      (-(invTime s x * quad (frame x) ζ / 2)) • hear s x a

  /- Null-square current and speed -/
  whole : Lines.whole s x = time s x • long4 (beam s x) (inside s x)
  readPP_whole : readPP s x (Lines.whole s x) = 1
  JC_whole {a c} (ha : Polar s x a) (hc : Polar s x c) :
    JC (refSol x).e a c = readPP s x (JC (refSol x).e a c) • Lines.whole s x
  soundOut_whole (I) : soundOut s x (HJ I (Lines.whole s x)) = 0
  speed_long (z) : speed s x (long4 (optic s x) z) = 0
  speed_zero {a e} (ha : Polar s x a) (ρ : ℝ)
      (he : wedgeK (optic s x) e = ρ • Sym.torsionSrc (frame x) a) :
    speed s x e = 0

end

/-! ### Charged rows -/

section
variable [UIdx] [Load]

/-- Identities holding globally, e.g. parity. -/
structure Shape (k : Charge) : Prop where
  symbol_neg : symbol (-k) = -symbol k
  probe_neg : probe (-k) = -probe k
  cmpE_neg : cmpE (-k) = -cmpE k
  cmpF_neg : cmpF (-k) = -cmpF k
  cmpG_neg : cmpG (-k) = -cmpG k
  cmpH_neg : cmpH (-k) = -cmpH k
  cmp_neg : cmp (-k) = -cmp k
  gaugeU_neg : gaugeU (-k) = gaugeU k
  gaugeE_neg : gaugeE (-k) = gaugeE k
  gaugeB_neg : gaugeB (-k) = gaugeB k
  gaugeA_neg : gaugeA (-k) = gaugeA k
  gauge_neg : gauge (-k) = gauge k
  tt_neg : tt (-k) = tt k
  cok_neg : cok (-k) = cok k

  /- Shape -/
  symbol_eq (x u) :
    symbol k x u = (long4 (moment k x) u.I, wedgeK (moment k x) u.U,
      wedge₂ (moment k x) u.b, kin (frame x) (moment k x) u.a)
  cmp_eq (x y) :
    cmp k x y = (cmpE k x y.E, cmpF k x y.F, cmpG k x y.G, cmpH k x y.H)
  gauge_eq (x u) :
    gauge k x u = (0, gaugeU k x u.U, gaugeB k x u.b, gaugeA k x u.a)
  gauge_e (x u) :
    (gauge k x u).e = gaugeE k x u.e

  cmpE_eq (x y) : cmpE k x y = contract4 (probe k x) y
  cmpF_eq (x y) : cmpF k x y = Sym.ctr₂ (probe k x) y
  cmpG_eq (x y) : cmpG k x y = ctr₃ (probe k x) y
  gaugeU_eq (x u) : gaugeU k x u = long4 (moment k x) (contract4 (probe k x) u)
  gaugeE_eq (x e) : gaugeE k x e = long4 (moment k x) (contract4 (probe k x) e)
  gaugeB_eq (x z) : gaugeB k x z = wedgeK (moment k x) (Sym.ctr₂ (probe k x) z)
  gaugeA_eq (x a) : gaugeA k x a = long4 (moment k x) (contract4 (probe k x) a)

  /- Single vs mixed -/
  probe_single {s} (hs : Single s k) (x) : probe k x = (beat s k)⁻¹ • axis s x
  cmpH_single {s} (hs : Single s k) (x h) : cmpH k x h = (beat s k)⁻¹ • clear s x h
  tt_single {s} (hs : Single s k) (x a) : tt k x a = send s x (hear s x a)
  cok_single {s} (hs : Single s k) : cok k = soundOut s
  tt_mixed (hs : Mixed k) : tt k = 0
  cok_mixed (hs : Mixed k) : cok k = 0

/-- Laws at a charge in band, on its support. -/
structure Rows (k : Charge) (x : V 4) : Prop where
  probe_dot : dot4 (moment k x) (probe k x) = 1
  gauge_idem (u) : gauge k x (gauge k x u) = gauge k x u
  gauge_cmp (y) : gauge k x (cmp k x y) = 0
  symbol_gauge (u) : symbol k x (gauge k x u) = 0
  cmp_symbol (u) :
    cmp k x (symbol k x u) = u - gauge k x u - (show Split from (0, 0, 0, tt k x u.a))
  gaugeA_idem (a) : gaugeA k x (gaugeA k x a) = gaugeA k x a
  gaugeA_tt (a) : gaugeA k x (tt k x a) = 0
  tt_gaugeA (a) : tt k x (gaugeA k x a) = 0
  tt_idem (a) : tt k x (tt k x a) = tt k x a
  kin_gaugeA (a) : kin (frame x) (moment k x) (gaugeA k x a) = 0
  kin_tt (a) : kin (frame x) (moment k x) (tt k x a) = 0

  cok_kin (a) : cok k x (kin (frame x) (moment k x) a) = 0
  cmpH_kin (a) :
    cmpH k x (kin (frame x) (moment k x) a) = a - gaugeA k x a - tt k x a
  gaugeA_cmpH (h) : gaugeA k x (cmpH k x h) = 0
  tt_cmpH (h) : tt k x (cmpH k x h) = 0

  /- More pure laws -/
  gaugeA_single {s} (hs : Single s k) (a) :
    gaugeA k x a = long4 (optic s x) (contract4 (axis s x) a)
  speed_gauge {s} (hs : Single s k) (e) : speed s x (gaugeE k x e) = 0

  /-- Coframe response to kinetic amplitude. -/
  torsion {s} (hs : Single s k) {a} (ha : Polar s x a) (I) :
    let F := Fℓ I (kinetic (refSol x).e a)
    let e := legs (cmpF k x F)
    wedgeK (moment k x) e = de F ∧ speed s x e = 0

end

/-! ## Further operators for aligned currents -/

section
variable [Load]

/-- Covector with spatial coordinates k in the chart basis,
annihilating the beam. -/
def spatialCov (s : Bool) (k : V 3) (x : V 4) : V 4 :=
  contract3 k (fun i => across s i.succ x)

/-- Prism with transverse covector depending on k. No smoothness in
k needed. We could normalize using any fixed norm. -/
def sidePrism (s : Bool) (k : V 3) (x : V 4) : Sym.Prism :=
  let v := if sp k = 0 then across s 2 x else
    spatialCov s (tx 0 (‖sp k‖⁻¹ • sp k)) x
  (frame x, optic s x, v)

end

/-- Range for extending the aligned-source symbol. -/
def sideShell : Set (Sym.Prism × V 4) :=
  Classical.epsilon fun K => IsCompact K ∧ (∀ z ∈ K, Sym.Bright z.1 ∧ z.2 ≠ 0) ∧
    ∀ [Ready] [Pick] (s : Bool),
      Ev (∀ k : V 3, ‖k‖ = 1 → ∀ x ∈ slab ∩ collar s,
        (sidePrism s k x, spatialCov s k x) ∈ K)

section
variable [Load]

/-- Particular kinetic-symbol solution for an aligned source.
See `Sym.strike`. -/
@[irreducible] def strike (s : Bool) (k : V 3) : Fld Pot :=
  fun x => blanket sideShell (Function.uncurry Sym.strike)
    (sidePrism s k x, spatialCov s k x)

/-- Dual to internal vector slot of aligned null-square currents
on slightly smaller collars. -/
@[irreducible] def isolate (s : Bool) : Fld (V 4 →L[ℝ] ℝ) :=
  fun x =>
    let uno := (readPP s x).comp (asCL (long4 (beam s x)))
    let dos := (invTime s x * crossInv x) • asCL (mdot (inside (!s) x))
    uno + viaRay (!s) (rayCut (r * 0.65) (r * 0.75)) x • (dos - uno)

end

end Lines
open Lines

/-- Price and algebra of symbol fields. -/
class SymAPI : Prop where
  send [Setup] [Ready] (s : Bool) : Static (send s)
  hear [Setup] [Ready] (s : Bool) : Static (hear s)
  clear [Setup] [Ready] (s : Bool) : Static (clear s)
  soundOut [Setup] [Ready] (s : Bool) : Static (soundOut s)
  speed [Setup] [Ready] (s : Bool) : Static (speed s)
  whole [Setup] [Ready] (s : Bool) : Static (whole s)
  readPP [Setup] [Ready] (s : Bool) : Static (readPP s)
  inside [Setup] [Ready] (s : Bool) : Static (inside s)
  axis [Setup] [Ready] (s : Bool) : Static (axis s)
  time [Setup] [Ready] (s : Bool) : Static (time s)
  invTime [Setup] [Ready] (s : Bool) : Static (invTime s)

  symbol [Setup] [Ready] : Pricing symbol
  probe [Setup] [Ready] : Pricing probe
  cmpE [Setup] [Ready] : Pricing cmpE
  cmpF [Setup] [Ready] : Pricing cmpF
  cmpG [Setup] [Ready] : Pricing cmpG
  cmpH [Setup] [Ready] : Pricing cmpH
  cmp [Setup] [Ready] : Pricing cmp
  gaugeU [Setup] [Ready] : Pricing gaugeU
  gaugeE [Setup] [Ready] : Pricing gaugeE
  gaugeB [Setup] [Ready] : Pricing gaugeB
  gaugeA [Setup] [Ready] : Pricing gaugeA
  gauge [Setup] [Ready] : Pricing gauge
  tt [Setup] [Ready] : Pricing tt
  cok [Setup] [Ready] : Pricing cok

  illuminates [Setup] [Ready] [Pick] :
    Ev (∀ s, ∀ x ∈ slab ∩ collar s, Illuminated s x)
  shape [Setup] [Ready] [Pick] :
    Ev (∀ k, Shape k)
  rows [Setup] [Ready] [Pick] :
    Ev (∀ k, k ≠ 0 → Band k → ∀ x ∈ slab ∩ joint k, Rows k x)

  /- Additional margins -/
  within [Setup] [Ready] [Pick] {s : Bool} {x : Hy (V 4)}
      (hx : Ev (x ∈ slab ∩ collar s)) :
    Within Sym.Bright (prism s x)
  cross [Setup] [Ready] [Pick] {x : Hy (V 4)}
      (hx : Ev (x ∈ slab ∩ (collar false ∩ collar true))) :
    1 ≲ crossTerm x
  moment [Setup] [Ready] [Pick] {k : Hy Charge} (hk : Ev (k ≠ 0 ∧ Band k))
      {x : Hy (V 4)} (hx : Ev (x ∈ slab ∩ joint k)) :
    ‖moment k x‖ ≐[loss] 1
  mixed [Setup] [Ready] [Pick] {k : Hy Charge} (hk : Ev (Mixed k ∧ Band k))
      {x : Hy (V 4)} (hx : Ev (x ∈ slab ∩ joint k)) :
    Wave.quad (frame x) (Tube.moment k x) ≐[loss] 1

  /- Aligned source -/
  strike [Setup] [Ready] [Pick] (s : Bool) {k : Hy (V 3)} (hk : Ev (‖k‖ = 1)) :
    Ev (Fine (strike s k)) ∧
      ∀ x : Hy (V 4), Ev (x ∈ slab) → SeasonAt q₀ 19 (strike s k) x
  kin_strike [Setup] [Ready] [Pick] (s : Bool) :
    Ev (∀ k : V 3, ‖k‖ = 1 → ∀ x ∈ slab ∩ collar s,
      Wave.kin (frame x) (spatialCov s k x) (Lines.strike s k x) =
        fun i => (0, Lines.whole s x i))
  isolate [Setup] [Ready] (s : Bool) : Static (isolate s)
  dual [Setup] [Ready] [Pick] (s t : Bool) :
    Ev (∀ x ∈ slab ∩ tube t (r * 0.65), ∀ i,
      Lines.isolate s x (Lines.whole t x i) = if s = t then beam t x i else 0)

end ADS.Tube

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching
