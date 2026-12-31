module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.Mem.PortFlame

/-!
# Lifting reduced packet inputs

Reflecting proof. (ADS hcell.) Build a section of the chart tangent map at a hot cell
(`Seat.Stove.lift`). We do not use a global manifold theorem. We
encode one part at a time, in triangular order:

* phase modulation (encoded by changing frequency) and mean phase,
* normalized state and mass,
* harmonic packets.

The lift is exactly at the input band widths. This part requires
little price bookkeeping. It's used to show *injectivity* on the
packet side from injectivity of the gauged system, whereas estimates
want bounds for an inverse in the opposite direction.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.Mem

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

/-!
## Hat tangent

An aligned chart tangent can be built from an amplitude perturbation.
-/

open ZoomCalc Pack Filter
open scoped ComplexConjugate

namespace Shoulder

variable [Request] [Design] [Block]

/-- Subtract off this multiple to meet both normalization
and chart slice conditions. -/
def comment (u U V : Y → KC) : KC :=
  ((kip2 U V).re : KC) + KC.I * (((kip2 u V).im / (kip2 u U).re : K) : KC)

def kick (u U V : Y → KC) : Y → KC :=
  V - comment u U V • U

theorem slice {u U V} (e : kip2 U U = 1) (a : (kip2 u U).im = 0)
    (n : (kip2 u U).re ≠ 0) :
    (kip2 U (kick u U V)).re = 0 ∧ (kip2 u (kick u U V)).im = 0 := by
  simp [kick, kip2_sub_right, kip2_smul_right, e, comment, KC.mul_re, KC.mul_im, a, n, -KC.ofK_div]

def cap (v : Y → KC) : K := 1 - (kip2 v v).re
def hat (u z : Y → KC) : Y → KC :=
  across u z + (cap (across u z)).sqrt • u

theorem cap_path (v w : Y → KC) :
    HasDifZ (fun t : K => cap (v + t • w)) 0 1 (-2*(kip2 v w).re) := by
  have e : (kip2 w v).re = (kip2 v w).re := by rw [← kip2_conj_symm, KC.conj_re]
  have id : HasDifZ (fun t : K => t) 0 1 1 := .id
  have d := (HasDifZ.const (cap v)).sub (id.mul ((HasDifZ.const (2*(kip2 v w).re)).add
    (id.mul (HasDifZ.const (kip2 w w).re))))
  simp only [zero_mul, add_zero, one_mul, zero_sub, ← neg_mul] at d
  refine d.congr (.of_forall fun t => ?_)
  simp only [cap, kip2_add_left, kip2_add_right, kip2_real_left, kip2_real_right,
    KC.add_re, KC.smul_re, e]
  ring

variable {u z y : Y → KC}

theorem cross_kip (e : kip2 u u = 1) : kip2 u (across u z) = 0 := by
  rw [across, alongside, kip2_sub_right, kip2_smul_right, e, mul_one, sub_self]

theorem hat_kip (e : kip2 u u = 1) :
    kip2 u (hat u z) = ((cap (across u z)).sqrt : KC) := by
  rw [hat, kip2_add_right, cross_kip e, zero_add, kip2_real_right, e, KC.smul_def, mul_one]

theorem hat_path [ElemTheory] (e : kip2 u u = 1) (h : 0 < cap (across u z))
    (g : (kip2 (hat u z) y).re = 0) (b : (kip2 u y).im = 0) (r : Y) :
    HasDifZ (fun t : K => hat u (z + t • across u y) r) 0 1 (y r) := by
  let v := across u z
  let w := across u y
  have k : kip2 v u = 0 := by rw [← kip2_conj_symm, cross_kip e, map_zero]
  have d := (cap_path v w).sqrt (by simpa using h)
  rw [zero_smul, add_zero, show (-2*(kip2 v w).re / (2*(cap v).sqrt)) = (kip2 u y).re by
    rw [div_eq_iff (mul_ne_zero two_ne_zero (K.sqrt_pos.mpr h).ne')]
    rw [hat, kip2_add_left, kip2_real_left, KC.add_re, KC.smul_re] at g
    rw [show kip2 v w = kip2 v y by
      rw [show w = y - kip2 u y • u from rfl, kip2_sub_right, kip2_smul_right, k, mul_zero, sub_zero]]
    linear_combination -2*g] at d
  have id : HasDifZ (fun t : K => t) 0 1 1 := .id
  have a := ((HasDifZ.const (v r)).add (id.smul (.const (w r)))).add (d.smul (.const (u r)))
  have l : w r + (kip2 u y).re • u r = y r := by
    rw [KC.smul_def, show KC.ofK (kip2 u y).re = kip2 u y by apply KC.ext <;> simp [b]]
    exact sub_add_cancel _ _
  rw [smul_zero, add_zero, zero_add, one_smul, smul_zero, add_zero, l] at a
  refine a.congr (.of_forall fun t => ?_)
  change _ = hat _ _ _
  rw [hat, show across u (z + t • across u y) = v + t • w by
    change across u (z + t • w) = _
    rw [across, alongside, kip2_add_right, kip2_real_right, cross_kip e, smul_zero, add_zero,
      add_sub_right_comm]; rfl]
  rfl

theorem rate {f : K → KC} {x d : KC} {c : K}
    (h : HasDifZ f 0 1 (d*x)) (hx : f 0 = x) (n : x ≠ 0)
    (g : ∀ᶠ t in nhdsZ (0:K), (f t).normSq = x.normSq + t * (2*x.normSq*c)) :
    d.re = c := by
  have r : HasDifZ (fun t => (f t).re) 0 1 (d*x).re := h.linear KC.reₗ
  have i : HasDifZ (fun t => (f t).im) 0 1 (d*x).im := h.linear KC.imₗ
  have id : HasDifZ (fun t : K => t) 0 1 1 := .id
  have e := ((r.mul r).add (i.mul i)).uniq
    (((HasDifZ.const x.normSq).add (id.mul (.const (2*x.normSq*c)))).congr
      (g.mono fun _ k => k.symm.trans (by rw [KC.normSq_apply, sq, sq])))
  apply mul_left_cancel₀ (mul_ne_zero two_ne_zero (KC.normSq_pos n).ne')
  rw [hx, KC.mul_re, KC.mul_im] at e
  rw [KC.normSq_apply] at *
  linear_combination e

/-- V is a target packet perturbation in normal variables.
Having fixed frequency, vary chart state and mass as prescribed by
`kick` and `comment.re`. The outgoing packet perturbation is correct
modulo the phase direction; alignment rules out any such discrepancy. -/
theorem respond [ElemTheory]
    {U V R : Y → KC} {β f : K} {A B C : Y → KC} {x : KC} {μ : K → KC} {m : K}
    (hr : (kip2 R A).re ≠ 0) (hb : (kip2 R B).im = 0) (hc : (kip2 R C).im = 0)
    (base : kip2 u u = 1) (pad : 0 < cap (across u z)) (hat₀ : hat u z = U)
    (unit : kip2 U U = 1)
    (hy : y = across u (kick u U V))
    (exact : x • qPhys β f U = A) (aim : x • qPhys β f V = B)
    (norm : m = x.normSq) (xn : x ≠ 0) (mx : μ 0 = x) (md : ∃ w, HasDifZ μ 0 1 w)
    (mn : ∀ᶠ t in nhdsZ (0:K),
      (μ t).normSq = m + t * (2*m*(comment u U V).re))
    (out : ∀ a, HasDifZ
      (fun t : K => μ t * qPhys β f (hat u (z + t • y)) a) 0 1 (C a)) :
    C = B := by
  let c := comment u U V
  let P := portPhys β f
  obtain ⟨w, dμ⟩ := md
  let d := w/x
  rw [show w = d*x from (div_mul_cancel₀ _ xn).symm] at dμ
  rw [norm] at mn
  have r : (d-c).re = 0 := by rw [KC.sub_re]; exact sub_eq_zero.mpr (rate dμ mx xn mn)
  obtain ⟨g, b⟩ := slice (V := V) (u := u) unit
    (by rw [← hat₀, hat_kip base, KC.ofK_im])
    (by rw [← hat₀, hat_kip base, KC.ofK_re]; exact (K.sqrt_pos.mpr pad).ne')
  have du := hat_path base pad (by rw [hat₀]; exact g) b
  rw [← hy] at du
  have shape : C = B + (d-c) • A := by
    subst A B
    funext a
    have k : HasDifZ (fun t : K => P (hat u (z + t • y)) a) 0 1 (P (kick u U V) a) :=
      ((du _).const_smul _).const_smul _
    rw [(out a).uniq (dμ.mul k), mx, zero_smul, add_zero, hat₀, kick, map_sub, map_smul]
    change d*x*P U a + x*(P V a - c*P U a) = x*P V a + (d-c)*(x*P U a)
    ring
  rw [shape, kip2_add_right, kip2_smul_right, KC.add_im, hb, zero_add,
    KC.mul_im, r, zero_mul, zero_add] at hc
  have e : d-c = 0 := KC.ext (r.trans (by simp))
    (((mul_eq_zero.mp hc).resolve_right hr).trans (by simp))
  rwa [e, zero_smul, add_zero] at shape

end Shoulder

open Engine Shoulder

/-! ## Band and derivative tools -/

section
variable [Zoom] {M N : Type} [AddCommGroup M] [Module K M] [Prices M]
  [AddCommGroup N] [Module K N] [Prices N]

theorem toe_dif {f : K → M} {a} (d : HasDifZ f 0 1 a) (L : M →ₗ[K] N)
    (c : ℝ) (b : ∀ᶠ t in nhdsZ (0:K), ∀ p, Price p (t⁻¹ • (f t - f 0) - a) →
      Price (p-c) (L (t⁻¹ • (f t - f 0) - a))) :
    HasDifZ (fun t => L (f t)) 0 1 (L a) := by
  simp only [hasDifZ_iff_limZ, smul_eq_mul, mul_one, zero_add] at *
  intro p
  filter_upwards [d (p+c), b.filter_mono puncturedZ_le] with t h g
  rw [← map_sub, ← map_smul, ← map_sub]
  simpa using g _ h

end

variable [Request] [Design] [Block]

section
variable [RibbonTheory] [LinChangeTheory] [ArcTheory]

theorem kick_reg {p e} {s} (hs : s^2 = 1)
    {u U V : Sheets} (hu : Sheets.Reg p e s u) (hU : Sheets.Reg p e s U)
    (hV : Sheets.Reg p e s V) {m : Chirps} (hm : Chirps.Reg p m)
    (k : ∀ j ψ, ExactPrice 0 (kip2 (u j ψ) (U j ψ)).re) :
    Chirps.Reg p (fun j ψ => 2*m j ψ*(comment (u j ψ) (U j ψ) (V j ψ)).re) ∧
    Sheets.Reg p e s (fun j ψ => kick (u j ψ) (U j ψ) (V j ψ)) := by
  let c := fun j ψ => comment (u j ψ) (U j ψ) (V j ψ)
  have r j : Ribbon p (c j) := by
    simp only [c, comment, div_eq_mul_inv]
    exact (((hU.web j).kip2 (hV.web j)).re.ofK).add ((Ribbon.const _).mul
      ((((hu.web j).kip2 (hV.web j)).im.mul
         (((hu.web j).kip2 (hU.web j)).re.inv_of_exact (k j))).ofK))
  have g (j : Fin 2) (ψ : K) : c j.rev (ψ+K.pi) = c j ψ := by
    have b {u v} (h : Sheets.Reg p e s u) (w : Sheets.Reg p e s v) :=
      Twin.kip (h.flip j ψ) (w.flip j ψ) hs ((h.web _).band _) ((w.web _).band _)
    simp only [c, comment, b hu hU, b hu hV, b hU hV]
  refine ⟨⟨fun j => ((Ribbon.const _).mul (hm.ribbon j)).mul (r j).re, ?_⟩,
    ⟨fun j => (hV.web j).sub ((r j).smul_web (hU.web j)), ?_⟩⟩
  · intro j ψ; rw [hm.flip]
    exact congrArg (fun a : KC => _ * a.re) (g j ψ)
  · intro j ψ y
    change (V j.rev _ - c j.rev _ • U j.rev _) (yflip y) = _
    rw [g]
    exact Twin.sub (hV.flip j ψ) (Twin.csmul (hU.flip j ψ) _) y

end

section
variable [RibbonTheory] {p : ℝ}

theorem pitch_reg {g : Chirps} (h : Chirps.Reg p g) :
    Chirps.Reg p (fun j ψ => difZ (g j) ψ 1) where
  ribbon j := (h.ribbon j).deriv
  flip j ψ := difZ_congr_line (.of_forall fun t => by rw [add_right_comm, h.flip])

theorem pitch_dif {g : K → K} (h : Ribbon p g) :
    integralZ circleZ (fun ψ => difZ g ψ 1) = 0 := by
  have d := (h.deriv.hasDifZ_saw 0).add (HasDifZ.const (integralZ circleZ g))
  have k := (d.congr (g := g) (.of_forall fun t => by simp only [h.saw_difZ, sub_add_cancel])).difZ
  exact sub_eq_self.mp ((add_zero _).symm.trans k.symm)

theorem pitch_lift [IntegrationTheory] {g : Chirps} (h : Chirps.Reg p g)
    {β ℓ : K} (b : β ≠ 0) (l : ℓ ≠ 0) (j ψ) :
    primitive (β • ((ℓ^2/β) • (fun x => difZ (g j) x 1))) ψ / ℓ^2 =
      g j ψ - integralZ circleZ (g 0) := by
  rw [smul_smul, mul_div_cancel₀ _ b, primitive_smul, Pi.smul_apply, smul_eq_mul,
    mul_div_cancel_left₀ _ (pow_ne_zero _ l), primitive, pitch_dif (h.ribbon j),
    smul_zero, add_zero, (h.ribbon j).saw_difZ]
  fin_cases j
  · rfl
  · have r := h.ribbon 0
    rw [← circleZ_translate K.pi r.periodic r.lifts]
    exact congrArg (_ - ·) (congrArg _ (funext (h.flip 1)).symm)

end

/-! ## Section ingredients -/

variable [Loom]

namespace Stem

def swivel (m : Stem) (α : Word) : Aux :=
  { (0 : Aux) with y.X := m.X.rPhase α }

variable [FitKit.Core] {m : Stem} {p} {a b : Aux}

theorem Trim.sub (h : m.Trim p a) (g : m.Trim p b) : m.Trim p (a-b) where
  fits := h.fits.sub g.fits
  w := (congrArg₂ (·-·) h.w g.w).trans (sub_self _)
  W := (congrArg₂ (·-·) h.W g.W).trans (sub_self _)
  clear := h.clear.sub g.clear
  nu e := (congrArg₂ (·-·) (h.nu e) (g.nu e)).trans (sub_self _)
  geo e := (congrArg₂ (·-·) (h.geo e) (g.geo e)).trans (sub_self _)
  phase e := (congrArg₂ (·-·) (h.phase e) (g.phase e)).trans (sub_self _)

theorem Input.sub (h : m.Input p a) (g : m.Input p b) : m.Input p (a-b) where
  toTrim := h.toTrim.sub g.toTrim
  phase_zero := (congrArg₂ (·-·) h.phase_zero g.phase_zero).trans (sub_self _)

end Stem

namespace Seat

/-- Coordinate choice for an input with vanishing carrier components. -/
def peel (s : Seat) (z : Vars) (a : Aux) : Vars :=
  { (0 : Vars) with
    nu := s.ell^2 • a.y.nu
    b := a.y.b
    geo := fun i => (s.gain z i / s.ell)⁻¹ • a.geo i
    harm := fun w j ψ => (s.ell^2)⁻¹ • (s.bowlH (s.atZ z) w).f ψ •
      (s.rows (s.atZ z) a.y.X).harm w j ψ }

theorem peel_nil (s : Seat) (z) (a : Aux) {w} (e : (s.rows (s.atZ z) a.y.X).harm w = 0) :
    (s.peel z a).harm w = 0 := by simp [peel, e]; rfl

/-- Reference endpoint for carrier phase alignment. -/
def home (s : Seat) (i : Clr) : Sheets :=
  fun j => s.dye i j • s.naked s.base i j

/-- Readout at fixed stamp. -/
def toe (s : Seat) (z : Vars) (i : Clr) : Sheaf →ₗ[KC] Sheets :=
  ((s.line i).recoverLinear s.ell (s.g (s.atZ z) i)).comp (LinearMap.proj (Stem.car i))

def toe_kip (u : Y → KC) (j : Fin 2) (ψ : K) : Sheets →ₗ[K] KC where
  toFun a := kip2 u (a j ψ)
  map_add' _ _ := kip2_add_right ..
  map_smul' _ _ := kip2_real_right ..

def waft (s : Seat) (z y : Vars) : Sheaf := (s.whiff z (0, y)).X

def Tuneless (s : Seat) (z : Vars) (P : Sheaf) : Prop :=
  ∀ ⦃i⦄, s.Active i → ∀ j ψ, (kip2 (s.home i j ψ) (s.toe z i P j ψ)).im = 0

def bent (s : Seat) (z : Vars) (P : Sheaf) (i : Clr) : Chirps :=
  fun j ψ => (kip2 (s.home i j ψ) (s.toe z i P j ψ)).im *
    (kip2 (s.home i j ψ) (s.amp (s.atZ z) i j ψ)).re⁻¹

def capstan (s : Seat) (z : Vars) (i : Clr) (j : Fin 2) (ψ : K) :=
  K.sqrt ((s.atZ z).m i j ψ) • s.tint (s.atZ z) i j ψ

/-- Normal-form target. -/
def loadState (s : Seat) (z : Vars) (P : Sheaf) (i : Clr) : Sheets :=
  fun j ψ => (K.sqrt ((s.atZ z).m i j ψ))⁻¹ • conj (s.tint (s.atZ z) i j ψ) •
    (s.bowl (s.atZ z) i j).std (s.toe z i P j) ψ

/-!
## Through alignment

Track the frequency effect on alignment using a fixed readout on packets.
-/

variable {s : Seat} {primary : Bool} {r sat : ℝ} {z : Vars}
local notation "x" => s.atZ z
local notation "E" => s.ember primary z

variable {p : ℝ} {i : Clr}
local notation "v" => s.venue r sat p
local notation "A" => s.amp x i
local notation "R" => s.home i
local notation "B" => s.toe z i

section
theorem Stop.toe_base [PayloadTheory] [WallTheory] [Kinematics]
    (h : s.Stop primary r sat p z) (g : s.Opening primary r sat p z p)
    (hi : s.Active i) :
    B (s.waves x) = A := by
  change (s.line i).recover s.ell _ (s.waves x _) = _
  rw [h.waves_car]
  exact (h.walls.tuned g hi).recover_render (h.skin.amp i)

variable [BowlTheory]

theorem Stop.home_pair [WallTheory] (h : s.Stop primary r sat p z) (hi : s.Active i) :
    PairCut ((v).pc i) r ((v).ec i) R where
  web j := (Ribbon.const (s.dye i j)).smul_web
    (BowlTheory.phys_web (h.payload.base_staves.carriers hi j)
      ((h.payload.base_shape.u i).web j))
  twin j ψ y := by
    have g : Twin (s.sign i) (s.naked s.base i j ψ) (s.naked s.base i j.rev (ψ+K.pi)) := by
      simp only [Menu.naked, Bowl.as_phys, Menu.bowl, (h.shape.f i).flip]
      exact Twin.phys ((h.shape.u i).flip j ψ) _ _
    have e : s.dye i j.rev = s.sign i • s.dye i j := by
      unfold dye
      rw [smul_smul]
      congr 1
      fin_cases j
      · exact (mul_one _).symm
      · exact ((sq _).symm.trans (h.sign_sq i)).symm
    simp only [home, Pi.smul_apply, g y, one_smul]
    rw [e, smul_assoc, smul_comm (s.dye i j), smul_smul, ← sq, h.sign_sq, one_smul]

variable [PayloadTheory] [RibbonTheory] [ArcTheory]

theorem Stop.chord (h : s.Stop primary r sat p z) (hi : s.Active i) (j ψ) :
    ExactPrice (2*((v).ec i - r)) (kip2 (R j ψ) (A j ψ)).re ∧
    (kip2 (R j ψ) (A j ψ)).im = 0 := by
  let m := s.mold z i j ψ
  have w := (h.skin.good hi j ψ).hue_exact.norm
  have e : kip2 m.seat0 m.amp = ((m.mass.sqrt * m.hue.abs : K) : KC) := by
    rw [Mold.amp, kip2_real_right, kip2_smul_right, ← kip2_conj_symm,
      show kip2 m.raw m.seat0 = m.hue from rfl,
      Mold.tone, smul_mul_assoc, KC.mul_conj, ← KC.sq_abs,
      KC.smul_def m.hue.abs⁻¹, ← KC.ofK_mul, sq, inv_mul_cancel_left₀ w.ne_zero,
      KC.smul_def, KC.ofK_mul]
  have g : conj (s.dye i j) * s.dye i j = 1 := by
    rw [mul_comm, KC.mul_conj, ← KC.sq_abs, h.payload.dye_abs, one_pow, KC.ofK_one]
  rw [s.amp_eq, show R j ψ = s.dye i j • m.seat0 from rfl,
    kip2_smul_left, kip2_smul_right, ← mul_assoc, g, one_mul, e, KC.ofK_re, KC.ofK_im]
  have a := (h.skin.good hi j ψ).mass
  exact ⟨by simpa only [zero_div, zero_add] using (a.2.sqrt a.1.le).mul w, rfl⟩

end

namespace Stove

-- Internal diagram lemmas work over the same background theory throughout;
-- this keeps intermediate lemmas easy to add, reorder or extract.

set_option linter.unusedSectionVars false

variable [Through]
variable [KGeom] [WallTheory] [PayloadTheory] [BowlTheory] [MoldTheory] [Kinematics]
variable [TubeTheory] [LinChangeTheory] [KIPTheory] [MomentTheory]
variable [RibbonTheory] [IntegrationTheory] [GenericTheory]
variable [ArcTheory] [ElemTheory] [CellarTheory]
local notation "S" => s.satchel r sat p
local notation "o" => ((0, z) : K × Vars)
local notation "D" => Wallet.ball S 300 o

variable (h : s.Stove primary r sat z p) {P : Sheaf}
local notation "Fits" => Sheaf.Fits (Stem.can E) false p
include h
variable (hi : s.Active i)

section
variable [FitKit.Core] {y : Vars}
local notation "Y'" => s.waft z y
local notation "walk(" t ")" => z + (t:K) • y
local notation "walkX(" t ")" => s.waves (s.atZ walk(t))

theorem strand (f : Fits P) : s.Strand primary r sat p z p P :=
  ⟨h.start, h.gap, false, Bool.false_le _, f⟩

section
include hi

theorem car_tube (f : Fits P) :
    Tube ((v).pc i) ((E).can.row false (Stem.car i)) (P (Stem.car i)) :=
  (h.strand f).tube (port_car_pure _ i)

theorem toe_pair (f : Fits P) : PairCut ((v).pc i) r ((v).ec i) (B P) :=
  (h.start.dock h.gap hi).recover_pair (h.car_tube hi f) (f.flip _)

theorem toe_here : B (E).X = A := h.start.toe_base h.gap hi

theorem toe_price (f : Fits P) {q} (k : Price q P) :
    Price (q - 100*(v).pc i) (B P) :=
  (h.start.walls.tuned h.gap hi).price_recover (h.car_tube hi f) (k _)

end

section
variable (fy : (s.venue r sat p).Fit y)
include fy

theorem waft_fits : Fits Y' := (h.holds (has_zero fy)).X

theorem waft_clear : Carried (E).can Y' := h.whiff_clear (has_zero fy)

theorem walk_small : ∀ᶠ t in nhdsZ (0:K), (0, walk(t)) ∈ D := by
  obtain ⟨q, k⟩ := has_zero fy
  filter_upwards [eventually_high_nhdsZ (300-q)] with t ht
  rw [sub_zero] at ht
  rw [show ((0:K), walk(t)) = o + t • (0, y) by simp]
  exact Wallet.add_mem_ball Wallet.ball_self ((k.smul ht.price).mono (by linarith))

theorem waft_dif : HasDifZ (fun t => walkX(t)) 0 1 Y' := by
  refine (Bud.eye_X.hasDifZ (h.did (has_zero fy))).congr_line (.of_forall fun t => ?_)
  rw [zero_add, smul_eq_mul, mul_one]
  rfl

include hi

theorem post_dif {N : Type} [AddCommGroup N] [Module K N] [Prices N]
    (L : Sheets →ₗ[K] N) (c : ℝ)
    (b : ∀ P q, Fits P → Price q (B P) → Price (q-c) (L (B P))) :
    HasDifZ (fun t => L (B walkX(t))) 0 1 (L (B Y')) := by
  refine toe_dif (h.waft_dif fy) (L.comp ((B).restrictScalars K))
    (100*(v).pc i + c) ?_
  have start : Fits walkX(0) := by rw [zero_smul, add_zero]; exact h.ready_up.fits.X
  filter_upwards [h.walk_small fy] with t ht
  intro q k
  have tfit : Fits walkX(t) := (h.socket_buf ht).fits.X
  have f := (((tfit.sub start).smul t⁻¹).sub (h.waft_fits fy))
  rw [sub_add_eq_sub_sub]
  exact b _ _ f (h.toe_price hi f k)

theorem toe_did : HasDifZ (fun t => B walkX(t)) 0 1 (B Y') :=
  h.post_dif hi fy .id 0 (fun _ _ _ k => by rwa [sub_zero])

theorem chord_did (j ψ) :
    HasDifZ (fun t => kip2 (R j ψ) (B walkX(t) j ψ)) 0 1
      (kip2 (R j ψ) (B Y' j ψ)) := by
  let w := (h.start.home_pair hi).web j
  obtain ⟨q, k⟩ := w.exists_web_price
  refine h.post_dif hi fy (toe_kip (R j ψ) j ψ)
    (2*((v).pc i + r - 2*(v).ec i)-q) ?_
  exact fun _ _ f e => (price_kip (w.band ψ) (((h.toe_pair hi f).web j).band ψ)
    (k ψ) (e j ψ)).mono (by linarith)

variable (j : Fin 2) (ψ : K)
local notation "ω" => primitive ((s.β i) • y.f i j) ψ / s.ell^2

/-- Exact stamp relation at nearby points. -/
theorem following :
    ∀ᶠ t in nhdsZ (0:K),
      KC.phase (-(t * (ω))) • B walkX(t) j ψ =
        s.amp (s.atZ walk(t)) i j ψ := by
  filter_upwards [h.walk_small fy] with t ht
  obtain ⟨g, persist⟩ := h.start.persist ht
  have df : s.g (s.atZ walk(t)) i j = s.g x i j + t • ((s.β i) • y.f i j) := by
    funext r'
    simp only [Menu.g, atZ, Vars.add_f, Vars.smul_f,
      Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    ring
  rw [← g.toe_base (persist h.gap) hi]
  change _ = (s.line i).unpackOne s.ell j _ (walkX(t) (Stem.car i)) ψ
  rw [df, Line.unpackOne_stamp_add, stamp, KC.conj_phase, primitive_smul t, Pi.smul_apply,
    smul_eq_mul, mul_div_assoc]
  rfl

/-- Phase coordinate of a whiff. -/
theorem chord_feel :
    (kip2 (R j ψ) (B Y' j ψ)).im = (ω) * (kip2 (R j ψ) (A j ψ)).re := by
  have id : HasDifZ (fun t : K => t) 0 1 1 := .id
  have d := ((id.mul (.const (ω))).neg.phase.mul (h.chord_did hi fy j ψ)).linear KC.imₗ
  have a := d.uniq ((HasDifZ.const 0).congr (by
    filter_upwards [h.walk_small fy, h.following hi fy j ψ] with t ht e
    change 0 = (KC.phase _ * _).im
    rw [← kip2_smul_right, e]
    exact ((h.start.persist ht).1.chord hi j ψ).2.symm))
  rw [zero_mul, neg_zero, KC.phase_zero, zero_mul, add_zero, one_mul,
    one_mul, one_mul, zero_smul, add_zero,
    h.start.toe_base h.gap hi] at a
  change KC.im (_ + _) = 0 at a
  rw [KC.add_im, KC.mul_im, KC.mul_im, KC.mul_re] at a
  simp only [KC.I_re, KC.I_im, KC.ofK_im, KC.ofK_re] at a
  linear_combination a

end

/-!
## Lifting phase

The first step of spanning packet directions by chart tangents.
-/

section
include hi

theorem toe_phase (α : Word) :
    B ((E).X.rPhase α) = (KC.I * (α i : KC)) • A := by
  rw [← h.toe_here hi, ← map_smul]
  have e : α ⬝ᵥ Stem.car i = α i := by simp [Stem.car]
  exact congrArg ((s.line i).recover _ _) (show (KC.I * ((α ⬝ᵥ Stem.car i : K) : KC)) •
    (E).X (Stem.car i) = _
    by rw [e]; rfl)

theorem bent_reg (f : Fits P) : Chirps.Reg ((v).pc i) (s.bent z P i) := by
  let a := h.start.home_pair hi
  let b := h.toe_pair hi f
  let c := h.start.pair_amp hi
  constructor
  · exact fun j => ((a.web j).kip2 (b.web j)).im.mul (((a.web j).kip2 (c.web j)).re.inv_of_exact
      fun ψ => (h.start.chord hi j ψ).1)
  · intro j ψ
    rw [bent, bent]
    rw [(a.twin j ψ).kip (b.twin j ψ) (one_pow _) ((a.web _).band _) ((b.web _).band _),
      (a.twin j ψ).kip (c.twin j ψ) (one_pow _) ((a.web _).band _) ((c.web _).band _)]

end

/-- Assemble active carrier data. -/
theorem tattoo (m g : Clr → Chirps) (u : Clr → Sheets)
    (forms : ∀ i, s.Active i →
      Chirps.Reg ((v).pc i) (m i) ∧ Chirps.Reg ((v).pc i) (g i) ∧
      (∀ j, integralZ circleZ (g i j) = 0) ∧
      Sheets.Reg ((v).pc i) ((v).ec i) (s.sign i) (u i) ∧
      (∀ j ψ, kip2 (s.base.u i j ψ) (u i j ψ) = 0)) :
    ∃ y, (v).Fit y ∧ s.excess y = 0 ∧ ∀ i, s.Active i →
      y.m i = m i ∧ y.f i = g i ∧ y.u i = u i := by
  classical
  let y := { (0 : Vars) with
    m := fun i => if s.Active i then m i else 0
    f := fun i => if s.Active i then g i else 0
    u := fun i => if s.Active i then u i else 0 }
  refine ⟨y, {
    (show (v).Fit 0 from .zero) with
      m := ?_
      f := ?_
      mean := ?_
      u := ?_
      off := fun {i} hi =>
        let b : ¬ s.Active i := hi
        ⟨ite_eq_right b, ite_eq_right b, ite_eq_right b, rfl⟩
  }, ?_, fun _ hi => ⟨ite_eq_left hi, ite_eq_left hi, ite_eq_left hi⟩⟩
  · intro i; dsimp only [y]; split
    · exact (forms i ‹_›).1
    · exact .zero
  · intro i; dsimp only [y]; split
    · exact (forms i ‹_›).2.1
    · exact .zero
  · intro i; dsimp only [y]; split
    · exact (forms i ‹_›).2.2.2.1
    · exact .zero
  · intro i j; dsimp only [y]; split
    · exact (forms i ‹_›).2.2.1 j
    · exact circleZ_const _
  · apply Vars.ext <;> try rfl
    funext i j ψ
    change alongside _ (y.u i j ψ) = 0
    dsimp only [y, alongside]
    split
    · rw [(forms i ‹_›).2.2.2.2, zero_smul]
    · rw [Pi.zero_apply, Pi.zero_apply, kip2_zero_right, zero_smul]

theorem sing (f : Fits P) :
    ∃ y α, (v).Fit y ∧ s.excess y = 0 ∧
      s.Tuneless z (P - s.waft z y - (E).X.rPhase α) := by
  let g := s.bent z P
  let α : Word := fun i => integralZ circleZ (g i 0)
  let u : Clr → Chirps := fun i => (s.ell^2/s.β i) • (fun j ψ => difZ (g i j) ψ 1)
  obtain ⟨y, fy, e, b⟩ := h.tattoo 0 u 0 (by
    intro i hi
    have w := h.bent_reg hi f
    refine ⟨.zero, (pitch_reg w).smul _, ?_, .zero, fun _ _ => kip2_zero_right _⟩
    intro j
    change integralZ circleZ (fun ψ => (s.ell^2/s.β i) • difZ (s.bent z P i j) ψ 1) = 0
    rw [integralZ_smul, pitch_dif (w.ribbon j), smul_zero])
  refine ⟨y, α, fy, e, ?_⟩
  intro i hi j ψ
  have lift : primitive (s.β i • (u i j)) ψ / s.ell^2 = g i j ψ - α i :=
    pitch_lift (h.bent_reg hi f) (h.start.skin.bowl hi j).beta.ne_zero h.ell.ne_zero j ψ
  simp only [map_sub, h.toe_phase hi, Pi.sub_apply, Pi.smul_apply, kip2_sub_right,
    kip2_smul_right, KC.sub_im, h.chord_feel hi fy, (b i hi).2.1, lift, KC.mul_im, KC.mul_re,
    KC.I_re, KC.I_im, KC.ofK_im, KC.ofK_re, zero_mul, mul_zero, one_mul, zero_add, sub_zero]
  rw [sub_sub, ← add_mul, sub_add_cancel]
  dsimp only [g, bent]
  rw [inv_mul_cancel_right₀ (h.start.chord hi j ψ).1.ne_zero, sub_self]

/-!
## Lifting aligned tangents

Normal-form response with frozen frequencies.
-/

section
include hi
local notation "V" => s.loadState z P i

theorem load_reg (f : Fits P) :
    Sheets.Reg ((v).pc i) ((v).ec i) (s.sign i) V := by
  have k := h.toe_pair hi f
  have m := h.start.skin.shape.m i
  have g := h.start.skin.shape.f i
  constructor
  · intro j
    have n := h.start.slice_mass hi j
    have r := (m.ribbon j).root_exact (fun ψ => (n ψ).2)
    exact (r.inv_of_exact (fun ψ => (n ψ).2.sqrt (n ψ).1.le)).smul_web
      ((h.start.skin.tint hi j).conj.smul_web ((h.start.skin.bowl hi j).std_web (k.web j)))
  · intro j ψ y
    simp only [loadState, Bowl.as_std, Menu.bowl, m.flip, g.flip, h.start.twin_tint hi, Pi.smul_apply]
    rw [(k.twin j ψ).std _ _ y, one_smul]
    have c (a : K) (b : KC) : conj (a • b) = a • conj b := by ext <;> simp
    rw [c, smul_assoc, smul_comm _ (s.sign i)]

variable (j : Fin 2) (ψ : K)
local notation "m" => Vars.m x i j ψ
local notation "μ" => s.capstan z i j ψ
local notation "L" => portPhys (s.β i) (Vars.f x i j ψ)

theorem load_aim :
    μ • L (V j ψ) = B P j ψ := by
  have b := h.start.skin.bowl hi j
  have g : L ((s.bowl x i j).std (B P j) ψ) = B P j ψ :=
    qPhys_qStd b.beta.ne_zero (b.freq ψ).1 _
  rw [capstan, loadState, (L).map_smul_of_tower, map_smul, g,
    smul_assoc, smul_comm _ (K.sqrt m)⁻¹, smul_inv_smul₀
      (K.sqrt_pos.mpr (h.start.slice_mass hi j ψ).1).ne',
    smul_smul, KC.mul_conj, ← KC.sq_abs, h.start.hue hi, one_pow, KC.ofK_one, one_smul]

theorem weight_norm {z'} (g : s.Stop primary r sat p z') :
    (s.capstan z' i j ψ).normSq = (s.atZ z').m i j ψ := by
  rw [capstan, KC.smul_def, KC.normSq_mul, KC.normSq_ofK, K.sq_sqrt (g.slice_mass hi j ψ).1.le,
    ← KC.sq_abs, g.hue hi, one_pow, mul_one]

theorem wheel : OnBall S (Wallet.cash KC) 300 0
    (fun a => s.capstan a.2 i j ψ) o := by
  refine .of_bound (fun _ e f => ?_) (fun a k => ?_)
  · have c := h.start.course e f
    exact (arc_root (c.actual.1 i j ψ)
      (fun _ ht => (((h.start.persist (f ht)).1).slice_mass hi j ψ).2)).smul (c.tint i j ψ)
  · have g := (h.start.persist k).1
    have u : Price 0 (s.tint (s.atZ a.2) i j ψ) :=
      price_norm_iff.mp (by rw [g.hue hi]; exact ExactPrice.one.price)
    exact ((g.slice_mass hi j ψ).2.price.sqrt.smul u).mono (by norm_num)

local notation "u₀" => s.base.u i j ψ
local notation "U" => Vars.u x i j ψ

omit hi in
theorem winding (z') :
    s.amp (s.atZ z') i j ψ = s.capstan z' i j ψ •
      qPhys (s.β i) ((s.atZ z').f i j ψ) ((s.atZ z').u i j ψ) := by
  rw [capstan, smul_assoc]
  rfl

variable (fy : (s.venue r sat p).Fit y)
include fy

theorem match_load (e : s.Tuneless z P) (rest : y.f i = 0)
    (k : y.u i j ψ = across u₀ (kick u₀ U (V j ψ)))
    (mass : y.m i j ψ = 2*m*(comment u₀ U (V j ψ)).re) :
    B Y' j ψ = B P j ψ := by
  have w := h.weight_norm hi j ψ h.start
  refine respond («U» := U) («μ» := fun t => s.capstan walk(t) i j ψ)
    (h.start.chord hi j ψ).1.ne_zero (e hi j ψ) ?_ (h.unit hi j ψ)
    (h.start.skin.good hi j ψ).pad_exact.1 rfl (h.start.aligned hi j ψ).1 k
    (h.winding j ψ z).symm (h.load_aim hi j ψ)
    w.symm ?_ ?_ ?_ ?_ ?_
  · rw [h.chord_feel hi fy, rest, Pi.zero_apply, smul_zero, primitive_zero, Pi.zero_apply,
      zero_div, zero_mul]
  · exact mt (KC.normSq_eq_zero _).mpr (w.symm ▸ (h.start.slice_mass hi j ψ).1.ne')
  · rw [zero_smul, add_zero]
  · exact ⟨_, ((h.wheel hi j ψ).hasDifZ Wallet.ball_self (has_zero fy)).congr_line
      (.of_forall fun t => by rw [zero_add, smul_eq_mul, mul_one]; rfl)⟩
  · filter_upwards [h.walk_small fy] with t ht
    have w' := h.weight_norm hi j ψ (h.start.persist ht).1
    exact w'.trans (by rw [← mass]; exact (add_assoc (s.base.m i j ψ) (z.m i j ψ) _).symm)
  · intro a
    refine ((((h.toe_did hi fy).apply j).apply ψ).apply a).congr ?_
    filter_upwards [h.following hi fy j ψ] with t ht
    have l : (s.atZ walk(t)).f i j ψ = (x).f i j ψ := by simp [atZ, rest]
    rw [rest, Pi.zero_apply, smul_zero, primitive_zero, Pi.zero_apply,
      zero_div, mul_zero, neg_zero, KC.phase_zero, one_smul, h.winding, l] at ht
    exact congrFun ht a

end

theorem tune_match (f : Fits P) (e : s.Tuneless z P) :
    ∃ y, (v).Fit y ∧ s.excess y = 0 ∧
      ∀ i, s.waft z y (Stem.car i) = P (Stem.car i) := by
  let U := (x).u
  let u := s.base.u
  let V := s.loadState z P
  let m i j ψ := 2*(x).m i j ψ*(comment (u i j ψ) (U i j ψ) (V i j ψ)).re
  let b i j ψ := across (u i j ψ) (kick (u i j ψ) (U i j ψ) (V i j ψ))
  obtain ⟨y, fy, w, d⟩ := h.tattoo m 0 b (by
    intro i hi
    have k := h.start.payload.base_shape.u i
    have a := h.start.skin.shape
    obtain ⟨cm, ck⟩ := kick_reg (h.sign_sq i) k (a.u i) (h.load_reg hi f) (a.m i) (by
      intro j ψ
      have p := (h.start.skin.good hi j ψ).pad_exact
      change ExactPrice _ (kip2 _ (hat (u i j ψ) (z.u i j ψ))).re
      rw [hat_kip (h.unit hi j ψ), KC.ofK_re, ← zero_div (2:ℝ)]
      exact p.2.sqrt p.1.le)
    exact ⟨cm, .zero, fun _ => circleZ_const _, k.across ck (h.sign_sq i),
      fun _ _ => cross_kip (h.unit hi _ _)⟩)
  refine ⟨y, fy, w, fun i => ?_⟩
  have g := h.waft_fits fy
  by_cases hi : s.Active i
  swap
  · rw [(h.strand g).off hi, (h.strand f).off hi]
  have t := h.start.walls.tuned h.gap hi
  rw [← t.render_recover (h.car_tube hi g), ← t.render_recover (h.car_tube hi f)]
  apply congrArg
  change s.toe z i (s.waft z y) = s.toe z i P
  funext j ψ
  exact h.match_load hi j ψ fy e (d i hi).2.1
    (congrFun (congrFun (d i hi).2.2 j) ψ) (congrFun (congrFun (d i hi).1 j) ψ)

end

/-!
## Finishing the packet section

Lift harmonic packets; combine to a section on reduced inputs.
-/

variable [FitKit.Sheaves]

section
variable {a : Aux} (g : (s.ember primary z).Input p a)
include g
local notation "y" => s.peel z a

theorem peel_fit : (v).Fit y := by
  let n := h.strand g.fits.X
  have b := n.rows_fit
  refine { (show (v).Fit 0 from .zero) with
    off := fun k => ⟨rfl, rfl, rfl, ?_⟩
    geo := fun k => ?_
    shot := fun nz => b.shot (mt (peel_nil s z a) nz)
    harm := fun w => ?_
    lifts := fun j => ?_ }
  · change s.ell^2 • a.y.nu _ = 0
    rw [g.nu (by rw [ember_active]; exact k), smul_zero]
  · change _ • a.geo _ = 0
    rw [g.geo (by rw [ember_pin]; exact k), smul_zero]
  · by_cases e : (s.rows x a.y.X).harm w = 0
    · rw [peel_nil _ _ _ e]
      exact .zero
    have r := h.start.skin.bowlH (b.shot e).2.2.1 (b.shot e).2.2.2
    constructor
    · exact fun j => (Ribbon.const ((s.ell^2)⁻¹)).smul_web (r.ribbon.smul_web ((b.harm w).web j))
    · intro j ψ t
      simp only [peel, h.start.bowlH_shift, Pi.smul_apply, (b.harm w).flip, one_smul]
  · have d := (n.net (U := Set.univ (α := Word))).hall.freqH .id
    exact (LiftsOn.const ((s.ell^2)⁻¹)).smul
      ((d.comp (.pair (.fst .id) (.fst (.snd .id))) (fun _ _ => Set.mem_univ _)).smul (b.lifts j))

variable (bare : ∀ i, a.y.X (Stem.car i) = 0)
include bare

theorem peel_packet (w) : s.packH { x with harm := (y).harm } w = a.y.X w := by
  by_cases e : a.y.X w = 0
  · have r : (s.rows x a.y.X).harm w = 0 :=
      not_not.mp fun nz => (s.rows_harm_nonzero _ _ nz).2.2 e
    rw [e]
    exact s.packH_nil (peel_nil s z a r)
  have d : Harm w := fun i t => e (t ▸ bare i)
  have u : s.board.Pure w := ember_pure ▸ g.clear.pure w e
  let n := h.strand g.fits.X
  have b := n.shot e
  let bowl := s.bowlH x w
  let Z := (s.lineH w).recover s.ell (s.gH x w) (a.y.X w)
  have eq : s.ampH { x with harm := (y).harm } w = Z := by
    funext j ψ
    let L := portPhys bowl.β (bowl.f ψ)
    have l : L (bowl.std (s.rawAmpH x a.y.X w j) ψ) = s.ell^2 • Z j ψ :=
      let r := h.start.skin.bowlH b u
      qPhys_qStd r.beta.ne_zero (r.freq ψ).1 _
    have f : bowl.f ψ ≠ 0 := ((h.start.skin.bowlH b u).freq ψ).1.ne'
    change s.phase w • L ((s.ell^2)⁻¹ • bowl.f ψ • (s.rows x a.y.X).harm w j ψ) = _
    rw [show (s.rows x a.y.X).harm w = s.rawStateH x a.y.X w by
      simp only [rows, ite_eq_left (And.intro d u)]]
    change _ • L (_ • _ • (bowl.f ψ)⁻¹ • conj (s.phase w) • bowl.std _ ψ) = _
    rw [smul_inv_smul₀ f, L.map_smul_of_tower, map_smul, l, smul_comm (conj _),
      inv_smul_smul₀ (pow_ne_zero _ h.ell.ne_zero), smul_smul, KC.mul_conj, Menu.phase,
      KC.normSq_phase, KC.ofK_one, one_smul]
  rw [Menu.packH, eq]
  exact (h.start.walls.tunedH h.gap b u).render_recover (n.tube u)

/-- Harmonic-only variations affect only the harmonic packets, linearly. -/
theorem peel_walk (t : K) :
    s.waves (s.atZ (z+t • y)) = s.waves x + t • a.y.X := by
  let c := s.atZ (z+t • y)
  have ef : c.f = (x).f := by simp [c, peel, atZ]
  have em : c.m = (x).m := by simp [c, peel, atZ]
  have eu : c.u = (x).u := by simp [c, peel, atZ]
  have eh : c.harm = (x).harm + t • (y).harm := (add_assoc _ _ _).symm
  let v' := { c with f := (x).f, m := (x).m, u := (x).u,
                     harm := (x).harm + t • (y).harm }
  have col : s.packH v' = s.packH x + t • a.y.X := by
    funext w
    rw [Pi.add_apply, Pi.smul_apply, ← h.peel_packet g bare w]
    let L := (s.lineH w).renderLinear s.ell (s.gH x w)
    change L (s.ampH v' w) = L _ + t • L _
    rw [← L.map_smul_of_tower, ← map_add]
    apply congrArg
    funext j ψ
    let M := portPhys (s.bowlH x w).β ((s.bowlH x w).f ψ)
    change s.phase w • M ((x).harm w j ψ + t • (y).harm w j ψ) = _
    rw [map_add, M.map_smul_of_tower, smul_add, smul_comm _ t]
    rfl
  change s.waves c = _
  rw [show c = v' by exact Vars.ext em ef eu rfl rfl rfl eh,
    waves, waves, col, add_right_comm]
  rfl

theorem peel_lift (l : a.y.lam = 0) :
    ∃ u, (v).Fit u ∧ s.excess u = 0 ∧ s.dress z (0, u) = a := by
  refine ⟨y, h.peel_fit g, ?_, ?_⟩
  · apply Vars.ext <;> try rfl
    funext i j ψ
    change alongside _ 0 = 0
    rw [alongside, kip2_zero_right, zero_smul]
  have k := has_zero (h.peel_fit g)
  refine Aux.ext (Bud.ext ((h.whiff_lam k).trans l.symm) (h.whiff_b k)
    ((h.whiff_w k).trans g.w.symm) ((h.whiff_W k).trans g.W.symm) ?_ ?_) ?_ g.phase_zero.symm
  · exact (h.whiff_nu k).trans (inv_smul_smul₀ (pow_ne_zero _ h.ell.ne_zero) _)
  · apply (h.waft_dif (h.peel_fit g)).uniq
    have e : HasDifZ (fun p : Sheaf => p) (s.waves x) a.y.X a.y.X := .id
    exact e.congr_line (.of_forall fun t => by
      rw [zero_add, smul_eq_mul, mul_one, h.peel_walk g bare])
  · funext i
    change (s.gain z i / s.ell) • (s.gain z i / s.ell)⁻¹ • a.geo i = _
    by_cases b : s.Pin i
    · rw [smul_inv_smul₀ (h.gain_ne b.1)]
    · rw [g.geo (ember_pin.symm ▸ b), smul_zero, smul_zero]

end

theorem combine {a b : Vars} (u : (v).Fit a) (w : (v).Fit b) :
    s.dress z (0, a+b) = s.dress z (0, a) + s.dress z (0, b) := by
  rw [show ((0:K), a+b) = (0, a) + (0, b) by simp]
  exact Aux.ext (h.cloud.difZ_add Wallet.ball_self (has_zero u) (has_zero w))
    ((s.wrap z).map_add _ _) (add_zero _).symm

theorem bend (α) : (E).Input p ((E).swivel α) where
  fits :=
    { (show (0 : Bud).Fits _ false _ from .zero) with
      X := (h.ready_up.fits.X.retain h.bed).freq α }
  w := rfl
  W := rfl
  clear := fun w e => by
    change (E).X.rPhase α w = 0
    rw [Sheaf.rPhase, h.clear w e, smul_zero]
  nu _ := rfl
  geo _ := rfl
  phase _ := rfl
  phase_zero := rfl

/-- The required linear section. -/
theorem lift {a} (g : (E).Input p a) (l : a.y.lam = 0) :
    ∃ y α, (v).Fit y ∧ s.excess y = 0 ∧
      a = s.dress z (0, y) + (E).swivel α := by
  obtain ⟨u, α, fu, eu, b⟩ := h.sing g.fits.X
  have r := (g.sub (h.dressed (has_zero fu))).sub (h.bend α)
  obtain ⟨w, fw, ew, d⟩ := h.tune_match r.fits.X b
  have m := r.sub (h.dressed (has_zero fw))
  obtain ⟨t, ft, et, e⟩ := h.peel_lift m
    (fun i => sub_eq_zero.mpr (d i).symm)
    (by
      change a.y.lam - (s.whiff z (0, u)).lam - 0 - (s.whiff z (0, w)).lam = 0
      simp [l, h.whiff_lam (has_zero fu), h.whiff_lam (has_zero fw)])
  have add (u w) : s.excess (u+w) = s.excess u + s.excess w := (s.shelf).map_add ..
  refine ⟨u+w+t, α, (fu.add fw).add ft, by simp [add, eu, ew, et], ?_⟩
  rw [h.combine (fu.add fw) ft, h.combine fu fw, e]
  abel

end Stove
end Seat

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.Mem
