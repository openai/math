module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Sphere.Shooting.Wave
public import Mathlib.Analysis.SpecialFunctions.SmoothTransition

/-!
# Turn of the primary pulse

Construct the self-similar primary packet around its turn and through
the onset of the energy-band regime (V C5). See also SB Xb1.

Here q < 0, k < 0 and we solve with q as independent variable. Feed in a
smooth bump H of energy, giving f (root) at turn. Write z = e + d for
angular parameter z of energy e, using signed turn parameter d, so
q = (d² - e²)/2. Then
```
f = H(e) exp(∫ from 0 to d, -1/(k(e+u)))
```
where in the integrand k is taken at q = (u² - e²)/2 (the denominator is
k times (e+u)). Thus a history function of the field k.

* Simultaneously solve the remaining equations using Volterra. Smoothness
  of the velocity on a continuous-path space: the integral above at fixed
  angle would lead to evaluating the path at varying times. But we use
  rescaled turn parameters when computing the moments.
* Also prove point dynamics, continuation, and band conversion.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Sphere.Shooting

set_option autoImplicit false

@[expose] public section

noncomputable section

open Set Filter Topology MeasureTheory
open scoped ContDiff unitInterval FastInstances FastInstances.Normed Normed

open scoped RealArith

/-! ## Primary data and bump functions -/

variable {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] {n : ℕ}

def bump (a b e : ℝ) : ℝ := expNegInvGlue (e - a) * expNegInvGlue (b - e)
def pack (a b : ℝ) : Packet := band.pull (bump a b)

section
variable {a b e : ℝ}

lemma bump_ne : bump a b e ≠ 0 ↔ e ∈ Ioo a b := by simp [bump]

lemma bump_nn : 0 ≤ bump a b e := mul_nonneg (expNegInvGlue.nonneg _) (expNegInvGlue.nonneg _)

lemma glue_cd : ContDiff ℝ n expNegInvGlue := expNegInvGlue.contDiff (n := n)

lemma bump_cd {a b e : X → ℝ} {x : X} (ha : ContDiffAt ℝ n a x)
    (hb : ContDiffAt ℝ n b x) (he : ContDiffAt ℝ n e x) :
    ContDiffAt ℝ n (fun y => bump (a y) (b y) (e y)) x :=
  (glue_cd.comp_contDiffAt x (he.sub ha)).mul (glue_cd.comp_contDiffAt x (hb.sub he))

lemma pack_eval (e : band.S) : pack a b e = bump a b e :=
  band.pull_eval (fun _ _ =>
    (bump_cd (n := 0) contDiffAt_const contDiffAt_const contDiffAt_id).continuousAt.continuousWithinAt) e

lemma pack_nice (h : Ioo a b ⊆ shelf) : Nice (pack a b) :=
  ⟨fun e he => by_contra (fun hn => he (h (bump_ne.mp (by rwa [pack_eval] at hn)))),
    fun e => by rw [pack_eval]; exact bump_nn⟩

lemma pack_occ (h : Ioo a b ⊆ shelf) : occ (pack a b) = Ioo a b :=
  occ_eq (pack_nice h).supp h (fun _ => by rw [pack_eval,bump_ne])

lemma pack_fiber {a b : X → ℝ} {x : X} (ha : ContDiffAt ℝ n a x) (hb : ContDiffAt ℝ n b x) :
    Fiber n (fun y => pack (a y) (b y)) x :=
  Fiber.of_eval (g := fun r => bump (a r.1) (b r.1) r.2) (Eventually.of_forall fun _ => pack_eval)
    (fun _ _ => bump_cd (ha.comp _ contDiffAt_fst) (hb.comp _ contDiffAt_fst) contDiffAt_snd)

end

namespace Primary

/-- Target scale on a primary crossing strip. Narrowness of energy support
is set in terms of this. -/
def scale (p : Plane) : ℝ := (10^9 + Real.exp p.1)⁻¹
def upper (p : Plane) : ℝ := √(3 + scale p ^ 2)

def raw (p : Plane) := pack (√3) (upper p)
def amp (p : Plane) :=
  p.2^2 * Real.exp (10^12 / scale p) / √(mass 0 (raw p))

def pulse (p : Plane) := amp p • raw p
def prim (p : Plane) := occ (pulse p)
def H (p : Plane) (e : ℝ) := band.lift (pulse p) e

variable (p : Plane)

lemma scale_pos : 0 < scale p := by unfold scale; positivity

lemma scale_lt : scale p < 1/10^9 := by
  rw [scale,one_div]
  exact inv_strictAnti₀ (by positivity) ((lt_add_iff_pos_right _).mpr (Real.exp_pos _))

lemma scale_cd : ContDiffAt ℝ n scale p :=
  (contDiffAt_const.add contDiffAt_fst.exp).inv (by dsimp; positivity)

lemma scale_cont : ContinuousAt scale p := (scale_cd (n := 0) p).continuousAt

lemma scale_tendsto : Tendsto (fun u => scale (u,0)) atTop (𝓝 0) :=
  (tendsto_atTop_add_const_left _ _ Real.tendsto_exp_atTop).inv_tendsto_atTop

lemma upper_cd : ContDiffAt ℝ n upper p :=
  (contDiffAt_const.add ((scale_cd p).pow 2)).sqrt (by dsimp; positivity)

lemma sqrt_lo : 17/10 < Real.sqrt 3 := (Real.lt_sqrt (by rarith)).mpr (by rarith)

lemma upper_lo : √3 < upper p :=
  Real.sqrt_lt_sqrt (by rarith) (by rarith [pow_pos (scale_pos p) 2])

lemma upper_hi : upper p < 18/10 := by
  rw [upper, Real.sqrt_lt (by positivity) (by rarith)]
  rarith [pow_le_pow_left₀ (scale_pos p).le (scale_lt p).le 2]

lemma shelf_sub : Ioo (√3) (upper p) ⊆ shelf :=
  fun _ h => ⟨(sqrt_lo.trans h.1).le,by rarith [h.2,upper_hi p]⟩

lemma raw_nice : Nice (raw p) := pack_nice (shelf_sub p)

lemma raw_fiber : Fiber n raw p := pack_fiber contDiffAt_const (upper_cd p)

lemma raw_mass : 0 < mass 0 (raw p) :=
  (mass_pos ..).mpr ((occ_nonempty _).mp
    ((pack_occ (shelf_sub p)).symm ▸ nonempty_Ioo.mpr (upper_lo p)))

lemma amp_nn : 0 ≤ amp p := by unfold amp; positivity

lemma amp_cd : ContDiffAt ℝ n amp p :=
  ((contDiffAt_snd.pow 2).mul
    (contDiffAt_const.div (scale_cd p) (scale_pos p).ne').exp).div
    ((mass_cd contDiffAt_const ((raw_fiber p).cd (Eventually.of_forall fun p => (raw_nice p).supp))).sqrt
      (raw_mass p).ne')
    (Real.sqrt_pos.mpr (raw_mass p)).ne'

lemma pulse_nice : Nice (pulse p) := (raw_nice p).smul (amp_nn p)

lemma pulse_fiber : Fiber n pulse p := (raw_fiber p).smul (amp_cd p)

lemma pulse_zero (h : p.2 = 0) : pulse p = 0 := by simp [pulse,amp,h]

lemma pulse_mass (h : p.2 = 1) :
    mass 0 (pulse p) = Real.exp (10^12 / scale p) ^ 2 := by
  rw [pulse,mass_smul,amp,h,one_pow,one_mul,div_pow,Real.sq_sqrt (raw_mass p).le,
    div_mul_cancel₀ _ (raw_mass p).ne']

lemma prim_sub : prim p ⊆ Ioo (√3) (upper p) := by
  by_cases h : amp p = 0
  · simp [prim,pulse,h]
  rw [prim,pulse,occ_smul h,raw,pack_occ (shelf_sub p)]

lemma prim_shelf : prim p ⊆ shelf := (prim_sub p).trans (shelf_sub p)
lemma prim_lo : prim p ⊆ Ioo (17/10) (18/10) :=
  (prim_sub p).trans (Ioo_subset_Ioo sqrt_lo.le (upper_hi p).le)

lemma prim_pos {e : ℝ} (he : e ∈ prim p) : 0 < e := by rarith [(prim_lo p he).1]

lemma prim_sq {e : ℝ} (he : e ∈ prim p) : e^2 ∈ Ioo 3 (3 + scale p ^ 2) :=
  ⟨(Real.sqrt_lt (by rarith) (prim_pos p he).le).mp (prim_sub p he).1,
    (Real.lt_sqrt (prim_pos p he).le).mp (prim_sub p he).2⟩

lemma prim_empty (h : p.2 = 0) : prim p = ∅ := by rw [prim,pulse_zero p h,occ_zero]

lemma H_nn (e : ℝ) : 0 ≤ H p e := (pulse_nice p).lift e
lemma H_ne (e : ℝ) : H p e ≠ 0 ↔ e ∈ prim p := Iff.rfl
lemma H_band (e : band.S) : H p e = pulse p e := band.lift_val ..

lemma H_cd {p : X → Plane} {e : X → ℝ} {x : X}
    (hp : ContDiffAt ℝ n p x) (he : ContDiffAt ℝ n e x) :
    ContDiffAt ℝ n (fun t => H (p t) (e t)) x :=
  ((pulse_fiber (p x)).all (Eventually.of_forall fun p => (pulse_nice p).supp)
    (e x)).comp (f := fun t => (p t,e t)) (g := tracePacket pulse) x (hp.prodMk he)

end Primary

lemma step_cd : ContDiff ℝ n Real.smoothTransition := Real.smoothTransition.contDiff (n := n)

/-- Smooth positive part, agreeing above one. -/
def raise (t : ℝ) := 1 + (t - 1) * Real.smoothTransition t

lemma raise_pos (t : ℝ) : 0 < raise t := by
  unfold raise
  rcases le_or_gt t 0 with h|h
  · rw [Real.smoothTransition.zero_of_nonpos h]
    rarith
  rcases le_or_gt t 1 with h'|h'
  · rarith [h,h' * (Real.smoothTransition.le_one t)]
  · rarith [h'.le * (Real.smoothTransition.nonneg t)]

lemma raise_eq {t : ℝ} (h : 1 ≤ t) : raise t = t := by
  rw [raise,Real.smoothTransition.one_of_one_le h]
  rarith

lemma raise_cd : ContDiff ℝ n raise :=
  contDiff_const.add ((contDiff_id.sub contDiff_const).mul step_cd)

section

variable {Y : Type} [NormedAddCommGroup Y] [NormedSpace ℝ Y] {x : X}

/-- Smooth dependence of a unit interval integral. -/
lemma cd_intI_path {γ : X → C(I,Y)} {g : Y → ℝ}
    (hγ : ContDiffAt ℝ n γ x)
    (hg : ∀ u, ContDiffAt ℝ n g (γ x u)) :
    ContDiffAt ℝ n (fun z => intI (fun u => g (γ z u)) 1) x := by
  have c := (contDiffAt_nem hg (by simp)).comp x hγ
  have d := evalC 1 (intIL.contDiff.comp_contDiffAt x c)
  apply d.congr_of_eventuallyEq
  filter_upwards [hγ.continuousAt.eventually (eventually_nem_apply₀ hg)] with z hz
  rw [Function.comp_apply, Function.comp_apply,intIL_apply, funext hz]

lemma cd_prod_path {W K : Type} [NormedAddCommGroup W] [NormedSpace ℝ W]
    [TopologicalSpace K] [CompactSpace K] {γ : X → C(K,Y)} {δ : X → C(K,W)}
    (hγ : ContDiffAt ℝ n γ x) (hδ : ContDiffAt ℝ n δ x) :
    ContDiffAt ℝ n (fun z => pathProdL (γ z, δ z)) x :=
  (pathProdL (E := Y) (F := W) (K := K)).contDiff.comp_contDiffAt x (hγ.prodMk hδ)

lemma cd_intI {g : X × ℝ → ℝ} (hg : ∀ u : I, ContDiffAt ℝ n g (x,u)) :
    ContDiffAt ℝ n (fun z => intI (fun u => g (z,u)) 1) x :=
  cd_intI_path (γ := fun z => pathProdL (pathConstL I z, ⟨Subtype.val,continuous_subtype_val⟩)) (g := g)
    (cd_prod_path (pathConstL I).contDiff.contDiffAt contDiffAt_const)
    hg

lemma cd_int {d : X → ℝ} {g : X × ℝ → ℝ} (hd : ContDiffAt ℝ n d x)
    (hg : ∀ u : I, ContDiffAt ℝ n g (x,d x*u)) :
    ContDiffAt ℝ n (fun z => ∫ u in (0:ℝ)..d z, g (z,u)) x := by
  have c := cd_intI (g := fun r => g (r.1,d r.1 * r.2)) (x := x) (fun u =>
    (hg u).comp (x,(u:ℝ)) (contDiffAt_fst.prodMk ((hd.comp _ contDiffAt_fst).mul contDiffAt_snd)))
  exact (hd.smul c).congr_of_eventuallyEq <| Eventually.of_forall fun z => by
    simpa using (intI_mul (fun u => g (z,u)) (d z) 1).symm

end

/-! ## Turn geometry -/

namespace Turn

open Primary Radial

variable {p : Plane} {t d z e : ℝ}

def q (t : ℝ) := t - 4
def scan (e d : ℝ) := (d^2 - e^2)/2 + 4
def E (t d : ℝ) := disc (-(q t)) d
def Z (t d : ℝ) := plus (-(q t)) d
def width (t : ℝ) := √(2 * raise t)

lemma q_cd : ContDiff ℝ n q := contDiff_id.sub contDiff_const

lemma scan_cd {e d : X → ℝ} {x : X} (he : ContDiffAt ℝ n e x) (hd : ContDiffAt ℝ n d x) :
    ContDiffAt ℝ n (fun a => scan (e a) (d a)) x :=
  (((hd.pow _).sub (he.pow _)).div_const _).add contDiffAt_const

lemma E_arg (hn : q t < 0) (d : ℝ) : 0 < d^2 + 2*(-q t) := by rarith [hn,sq_nonneg d]
lemma E_pos (hn : q t < 0) (d : ℝ) : 0 < E t d := disc_pos (E_arg hn d)
lemma Z_pos (hn : q t < 0) (d : ℝ) : 0 < Z t d := plus_pos_of_pos (neg_pos.mpr hn) d
lemma Z_eq (t d : ℝ) : Z t d = E t d + d := add_comm _ _
lemma energy_Z (hn : q t < 0) (d : ℝ) : energy (q t) (Z t d) = E t d := energy_turn hn d

lemma width_pos (t : ℝ) : 0 < width t := Real.sqrt_pos.mpr (by rarith [raise_pos t])
lemma width_sq (h : 1 ≤ t) : width t ^ 2 = 2*t := by
  rw [width,raise_eq h,Real.sq_sqrt (by rarith [h])]
lemma width_cd : ContDiff ℝ n width :=
  (contDiff_const.mul raise_cd).sqrt (fun t => (by rarith [raise_pos t] : 0 < 2 * raise t).ne')

/-- A point on a stream of fixed energy (in q < 0). -/
structure Ray (t e d : ℝ) : Prop where
  scan : scan e d = t
  pos : 0 < e
  z : 0 < e + d

lemma ray_E (hn : q t < 0) (d : ℝ) : Ray t (E t d) d where
  pos := E_pos hn d
  z := Z_eq t d ▸ Z_pos hn d
  scan := by
    unfold scan E
    rw [disc_sq (E_arg hn d).le,q]
    rarith

lemma ray_energy (hn : q t < 0) (hz : 0 < z) :
    Ray t (energy (q t) z) (z - energy (q t) z) where
  pos := energy_pos hn.le hz
  z := by rarith [hz]
  scan := by
    rw [scan,← energy_sq _ hz.ne']
    unfold q
    rarith

lemma Ray.energy (h : Ray t e d) : Radial.energy (q t) (e+d) = e := by
  rw [energy_eq_iff h.z.ne',← h.scan,q,Turn.scan]
  rarith

lemma seg_sq (u : I) : (u:ℝ)^2 ≤ 1 := by rarith [u.prop.2,u.prop.1*u.prop.2]

lemma Ray.early (h : Ray t e d) (u : I) : Turn.scan e (d*u) ≤ t := by
  rw [← h.scan]
  unfold Turn.scan
  rarith [(sq_nonneg d) * (seg_sq u)]

lemma Ray.add (h : Ray t e d) (u : I) : 0 < e + d*u := by
  rcases le_total 0 d with hd|hd
  · rarith [h.pos,hd*u.prop.1]
  · rarith [h.z,hd*u.prop.2]

lemma Ray.d_sq (h : Ray t e d) (he : e ∈ prim p) : d^2 < 2*t - 4 := by
  rw [← h.scan,Turn.scan]
  rarith [pow_lt_pow_left₀ (prim_lo p he).2 h.pos.le (show (2:ℕ) ≠ 0 by decide)]

lemma Ray.active (h : Ray t e d) (he : e ∈ prim p) : 1 < t := by
  rarith [h.d_sq he,sq_nonneg d]

lemma Ray.range (h : Ray t e d) (he : e ∈ prim p) : d ∈ Icc (-width t) (width t) :=
  abs_le.mp ((sq_le_sq.mp (by rarith [h.d_sq he,width_sq (h.active he).le] :
    d^2 ≤ (width t)^2)).trans (abs_of_pos (width_pos t)).le)

lemma z_range (ht : t < 7/2) (hz : 0 < z) (he : energy (q t) z ∈ prim p) :
    z ∈ Ioo (1/4) 4 := by
  have hq : q t < -(1/2) := by unfold q; rarith [ht]
  have h : z^2/2 + 1/2 < (18/10)*z := by
    rarith [energy_mul (q t) hz.ne',hq,(prim_lo p he).2 * hz]
  constructor
  · rarith [sq_nonneg z,h]
  · rarith [sq_nonneg (z-4),h]

/-! ## Velocity

State = ((k,y),(r,l)). Input is a parameter, time t, and continuous path
of such states up to time t. In the moment change d = width(t)s, s ∈ [-1,1],
the scan times at which k is needed take the form t times an explicit
fraction depending only on s and on another integration variable in [0,1].
-/

abbrev V := (ℝ × ℝ) × (ℝ × ℝ)
abbrev Data := Hist Plane V

namespace Density

def box : Box := ⟨-1,1,by rarith⟩

def frac (s : box.S) (u : I) : I :=
  ⟨1 - s^2 * (1 - u^2),by
    have h : (s:ℝ)^2 ≤ 1 := by
      obtain ⟨a,b⟩ : -1 ≤ (s:ℝ) ∧ _ := s.prop
      change (s:ℝ) ≤ 1 at b
      rarith [a*b]
    constructor
    · rarith [h,(sq_nonneg (s:ℝ)) * (sq_nonneg (u:ℝ))]
    · rarith [(sq_nonneg (s:ℝ)) * (seg_sq u)]⟩

lemma scan_eq (s : box.S) (u : I) (h : Ray t e (width t*s)) (he : e ∈ prim p) :
    scan e (width t*s*u) = t * frac s u := by
  have hs := h.scan
  unfold scan at *
  dsimp only [frac]
  rarith [hs,(width_sq (h.active he).le) * ((s:ℝ)^2 * (1-(u:ℝ)^2))]

abbrev Kway := C(I,ℝ)

set_option backward.isDefEq.respectTransparency.types false in
def sample : Data →L[ℝ] C(box.S,Kway) where
  toFun x := ⟨fun s => ⟨fun u => (x.2 (frac s u)).1.1,by unfold frac; fun_prop⟩,by
    apply ContinuousMap.continuous_of_continuous_uncurry; unfold Function.uncurry frac; dsimp; fun_prop⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  cont := by
    apply ContinuousMap.continuous_of_continuous_uncurry
    apply ContinuousMap.continuous_of_continuous_uncurry
    unfold Function.uncurry; dsimp; unfold frac; fun_prop

-- Integrate the transport ODE exponent

def effect (e d : ℝ) (k : Kway) :=
  d * intI (fun u => -1 / (k u * (e + d*u))) 1

lemma effect_cd {x : X} {e d : X → ℝ} {k : X → Kway}
    (he : ContDiffAt ℝ n e x) (hd : ContDiffAt ℝ n d x) (hk : ContDiffAt ℝ n k x)
    (hp : ∀ u : I, 0 < e x + d x*u)
    (hn : ∀ u, k x u < 0) :
    ContDiffAt ℝ n (fun r => effect (e r) (d r) (k r)) x := by
  let U : Kway := ⟨Subtype.val, continuous_subtype_val⟩
  have c : ContDiffAt ℝ n (fun r => k r * (pathConstL I (e r) + d r • U)) x :=
    hk.mul (((pathConstL (E := ℝ) I).contDiff.comp_contDiffAt x he).add
      (hd.smul (contDiffAt_const (c := U))))
  exact hd.mul (cd_intI_path (g := fun z => -1/z) c fun u =>
    contDiffAt_const.div contDiffAt_id (mul_ne_zero (hn u).ne (hp u).ne'))

-- For the outer moment integral. ((p,t),(r,s,k)).

abbrev Sample := (Plane × ℝ) × ℝ × ℝ × Kway

def path (x : Data) : C(box.S,Sample) :=
  pathProdL (pathConstL _ x.1, pathProdL (pathConstL _ x.last.2.1, pathProdL (box.arg, sample x)))

lemma path_cd (x : Data) : ContDiffAt ℝ n path x :=
  cd_prod_path ((pathConstL box.S).contDiff.comp_contDiffAt x contDiffAt_fst) <|
    cd_prod_path ((pathConstL box.S).contDiff.comp_contDiffAt x Hist.cdLast.snd.fst) <|
    cd_prod_path contDiffAt_const sample.contDiff.contDiffAt

def cell (j : ℕ) (b : Sample) :=
  let d := width b.1.2 * b.2.2.1
  let e := E b.1.2 d
  let z := Z b.1.2 d
  let f := H b.1.1 e * Real.exp (effect e d b.2.2.2)
  (z/e) * (z^j * (Real.exp b.2.1 ^ 2 * f^2 / z^3))

lemma cell_cd (j : ℕ) {b : Sample} (hn : q b.1.2 < 0) (hk : ∀ u, b.2.2.2 u < 0) :
    ContDiffAt ℝ n (cell j) b := by
  let d := fun x : Sample => width x.1.2 * x.2.2.1
  have i : ContDiffAt ℝ n id b := contDiffAt_id
  have cd : ContDiffAt ℝ n d b := (width_cd.comp_contDiffAt b i.fst.snd).mul i.snd.snd.fst
  have cq := (q_cd.comp_contDiffAt b i.fst.snd).neg
  have ce : ContDiffAt ℝ n (fun x => E x.1.2 (d x)) b := contDiffAt_disc cq cd (E_arg hn _)
  have cz : ContDiffAt ℝ n (fun x => Z x.1.2 (d x)) b := contDiffAt_plus cq cd (E_arg hn _)
  have cf := (H_cd i.fst.fst ce).mul (effect_cd ce cd i.snd.snd.snd (ray_E hn _).add hk).exp
  exact (cz.div ce (E_pos hn _).ne').mul ((cz.pow j).mul
    (((i.snd.fst.exp.pow 2).mul (cf.pow 2)).div (cz.pow 3) (pow_ne_zero _ (Z_pos hn _).ne')))

def moment (j : ℕ) (x : Data) :=
  width x.1.2 * box.int (nem (cell j) (path x))

end Density

structure Ok (x : Data) : Prop where
  t : x.1.2 < 7/2
  k : x.last.1.1 < 0

def Good (x : Data) : Prop := ∀ u, Ok (x.pre u)

variable {x : Data}

lemma Good.ok (h : Good x) : Ok x := by simpa using h 1
lemma Ok.q (h : Ok x) : Turn.q x.1.2 < 0 := by unfold Turn.q; rarith [h.t]
lemma Good.k (h : Good x) (u : I) : (x.2 u).1.1 < 0 := by simpa using (h u).k

lemma Ok.ev (h : Ok x) : ∀ᶠ r in 𝓝 x, Ok r :=
  ((continuousAt_fst.snd.eventually (gt_mem_nhds h.t)).and
    ((Hist.cdLast (n := 0)).continuousAt.fst.fst.eventually (gt_mem_nhds h.k))).mono
    (fun _ a => ⟨a.1,a.2⟩)

open Density

set_option backward.isDefEq.respectTransparency.types false in
lemma Good.cell (h : Good x) (j : ℕ) (s : box.S) :
    ContDiffAt ℝ n (Density.cell j) (path x s) :=
  cell_cd j h.ok.q (fun u => h.k (frac s u))

lemma Good.nem (h : Good x) (j : ℕ) (s : box.S) :
    nem (Density.cell j) (path x) s = Density.cell j (path x s) :=
  nem_apply_of_continuousAt (fun r => (h.cell (n := 0) j r).continuousAt) s

lemma Good.moment (h : Good x) (j : ℕ) : ContDiffAt ℝ n (Density.moment j) x :=
  (width_cd.comp_contDiffAt x contDiffAt_fst.snd).mul
    (box.int.contDiff.comp_contDiffAt x
      ((contDiffAt_nem (h.cell j) (by simp)).comp x (path_cd x)))

def init : V := ((-3,-4),(Real.log 4,1/4))

def velocity (x : Data) : V :=
  let l := x.last.2.2
  let G := 2*l*(1 - q x.1.2*l)
  (-x.last.1.1)⁻¹ • (((-2 + 3*G + 3*Density.moment 2 x, (1:ℝ)),
    (-l,l^2 - Density.moment 0 x)) : V)

lemma Good.velocity (h : Good x) : ContDiffAt ℝ n velocity x := by
  have i := Hist.cdLast (n := n) (z := x)
  have l := i.snd.snd
  have G := ((contDiffAt_const (c := 2)).mul l).mul ((contDiffAt_const (c := 1)).sub
    ((q_cd.comp_contDiffAt x contDiffAt_fst.snd).mul l))
  exact (i.fst.fst.neg.inv (neg_ne_zero.mpr h.ok.k.ne)).smul
    ((((contDiffAt_const.add (contDiffAt_const.mul G)).add (contDiffAt_const.mul (h.moment 2))).prodMk
      contDiffAt_const).prodMk (l.neg.prodMk ((l.pow 2).sub (h.moment 0))))

/-! ### The turn solver -/

end Turn

structure Launch where
  n : ℕ
  order : 2 ≤ n

namespace Launch

open Primary Radial Turn Turn.Density

variable (L : Launch)

def solver : Volterra L.n Plane V where
  velocity := velocity
  init := fun _ => init
  ok := Ok
  order := by have := L.order; omega
  cdVelocity h := Good.velocity h
  cdInit _ := contDiffAt_const
  evOk h := (Good.ok h).ev

abbrev Reach := L.solver.Reach
def k (p : Plane) (t : ℝ) := (L.solver.value p t).1.1
def y (p : Plane) (t : ℝ) := (L.solver.value p t).1.2

lemma zero (p : Plane) : L.Reach p 0 :=
  Volterra.reach_zero (show Ok _ from ⟨show (0:ℝ) < _ from by rarith,
    show (-3:ℝ) < _ from by rarith⟩)

lemma value_zero (p : Plane) : L.solver.value p 0 = init := (L.zero p).value_zero

lemma y_zero (p : Plane) : L.y p 0 = -4 := by rw [y,L.value_zero]; rfl

variable {L} {p : Plane} {t d z e : ℝ}

lemma Reach.good (h : L.Reach p t) : Good (L.solver.arg p t) := h.sol.good
lemma Reach.kt (h : L.Reach p t) : L.k p t < 0 := h.good.ok.k
lemma Reach.lt (h : L.Reach p t) : t < 7/2 := h.good.ok.t
lemma Reach.qn (h : L.Reach p t) : q t < 0 := h.good.ok.q

lemma Reach.speed (h : L.Reach p t) : 0 < (-L.k p t)⁻¹ := inv_pos.mpr (neg_pos.mpr h.kt)

lemma Reach.cdK (h : L.Reach p t) : ContDiffAt ℝ L.n (Function.uncurry L.k) (p,t) :=
  h.cdValue.fst.fst

lemma Reach.cdY (h : L.Reach p t) : ContDiffAt ℝ L.n (Function.uncurry L.y) (p,t) :=
  h.cdValue.fst.snd

lemma Reach.dy (h : L.Reach p t) : HasDerivAt (L.y p) (-L.k p t)⁻¹ t := by
  simpa only [mul_one] using (show HasDerivAt (L.y p) ((-L.k p t)⁻¹ * 1) t from h.deriv.fst.snd)

def clock (L : Launch) : L.solver.Clock where
  read := L.y
  speed p t := (-L.k p t)⁻¹
  cd := Reach.cdY
  deriv := Reach.dy
  nonneg h := (Reach.speed h).le
  punctured h := (h.eventually_t.mono (fun _ => Reach.speed)).filter_mono nhdsWithin_le_nhds

end Launch

open Hist in
lemma Volterra.sol_ode {P E : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {v : Volterra n P E} {z : Hist P E} (hg : v.Good z)
    {f : ℝ → E} (h : ∀ s : I, z.2 s = f (z.1.2*s))
    (hf : ∀ s : I, HasDerivAt f (v.velocity (z.pre s)) (z.1.2*s))
    (hi : f 0 = v.init z.1.1) : v.Sol z := by
  refine ⟨hg,fun s => ?_⟩
  have c : Continuous (fun x => z.1.2 • v.velocity (z.pre (clip x))) :=
    continuous_const.smul (continuous_iff_continuousAt.mpr fun x =>
      (v.cdVelocity (hg.pre (clip x))).continuousAt.comp (f := fun y => z.pre (clip y)) <|
        (continuous_pre.comp (continuous_const.prodMk continuous_clip)).continuousAt)
  rw [h,accum_pre,intI,← intervalIntegral.integral_smul,
    intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun u => f (z.1.2 * u)) _ (c.intervalIntegrable ..),
    mul_zero,hi,add_sub_cancel]
  intro u hu
  rw [uIcc_of_le s.prop.1] at hu
  have d := hf (clip u)
  rw [coe_clip ⟨hu.1,hu.2.trans s.prop.2⟩] at d
  simpa only [mul_one] using! d.scomp u ((hasDerivAt_id' u).const_mul z.1.2)

/-! ### Flat space -/

namespace Turn

def w (t : ℝ) := √(9-2*t)

def flat (t : ℝ) : V :=
  ((-w t, -(1+w t)), (Real.log (1+w t), (1+w t)⁻¹))

variable {t : ℝ}

lemma w_arg (h : t < 7/2) : 0 < 9 - 2*t := by rarith [h]
lemma w_pos (h : t < 7/2) : 0 < w t := Real.sqrt_pos.mpr (w_arg h)
lemma w_sq (h : t < 7/2) : w t ^ 2 = 9 - 2*t := Real.sq_sqrt (w_arg h).le

lemma flat_cont : Continuous flat := by
  have cw : Continuous w := (continuous_const.sub (continuous_const.mul continuous_id)).sqrt
  have c := (continuous_const (y := (1:ℝ))).add cw
  have hn (t : ℝ) : 1 + w t ≠ 0 := by unfold w; positivity
  exact (cw.neg.prodMk c.neg).prodMk ((c.log hn).prodMk (c.inv₀ hn))

lemma w_zero : w 0 = 3 := by
  unfold w
  rw [show (9:ℝ)-2*0=3^2 by rarith,Real.sqrt_sq (by rarith)]

lemma flat_zero : flat 0 = init := by norm_num [flat,w_zero,init]

lemma d_flat (h : t < 7/2) :
    HasDerivAt flat ((w t)⁻¹ • (((1,1), (-(1+w t)⁻¹, ((1+w t)⁻¹)^2)) : V)) t := by
  have hw := (w_pos h).ne'
  have hp : 1 + w t ≠ 0 := (by rarith [w_pos h] : 0 < 1 + w t).ne'
  have d : HasDerivAt w (-(w t)⁻¹) t := by
    convert! (((hasDerivAt_id' t).const_mul (2:ℝ)).const_sub (9:ℝ)).sqrt (w_arg h).ne' using 1
    change -(w t)⁻¹ = _ / (_ * w t)
    field_simp
  have e := d.const_add 1
  convert! (d.neg.prodMk e.neg).prodMk ((e.log hp).prodMk (e.inv hp)) using 1
  ext <;> simp <;> field_simp

structure Empty (p : Plane) (t : ℝ) : Prop where
  lt : t < 7/2
  case : t ≤ 1 ∨ p.2 = 0

open Primary Density

variable {p : Plane}

lemma empty (p : Plane) (ht : t ≤ 1) : Empty p t := ⟨by rarith [ht],.inl ht⟩

lemma Empty.mul (h : Empty p t) (s : I) : Empty p (t*s) := by
  rcases le_total t 0 with ht|ht
  · exact empty p (by rarith [ht*s.prop.1])
  have hl := mul_le_of_le_one_right ht s.prop.2
  exact ⟨hl.trans_lt h.lt,h.case.imp_left (hl.trans ·)⟩

lemma Empty.zero (h : Empty p t) {e d : ℝ} (hr : Ray t e d) : H p e = 0 := by
  by_contra hn
  rcases h.case with ht|hp
  · exact (hr.active hn).not_ge ht
  · change e ∈ prim p at hn
    rw [prim_empty p hp] at hn
    exact hn

lemma Empty.moment {x : Data} (h : Empty x.1.1 x.1.2) (hg : Good x) (j : ℕ) :
    Density.moment j x = 0 := by
  have he : nem (cell j) (path x) = 0 := by
    ext s
    rw [hg.nem]
    have hz : H (path x s).1.1 (E (path x s).1.2
        (width (path x s).1.2 * (path x s).2.2.1)) = 0 := h.zero (ray_E hg.ok.q _)
    simp [cell,hz]
  rw [Density.moment,he,map_zero,mul_zero]

lemma Empty.d_flat {x : Data} (h : Empty x.1.1 x.1.2) (hg : Good x)
    (hf : x.last = flat x.1.2) :
    HasDerivAt flat (velocity x) x.1.2 := by
  have hp : 1 + w x.1.2 ≠ 0 := by unfold w; positivity
  have hG : 2 * (1+w x.1.2)⁻¹ * (1 - q x.1.2 * (1+w x.1.2)⁻¹) = 1 := by
    field_simp
    unfold q
    rarith [w_sq h.lt]
  rw [velocity,hf,flat,h.moment hg,h.moment hg]
  dsimp
  rw [hG,mul_zero,add_zero,sub_zero,neg_neg,show (-2:ℝ)+3*1=1 by rarith]
  exact Turn.d_flat h.lt

def histFlat (p : Plane) (t : ℝ) : Data :=
  ((p,t), ⟨fun s => flat (t*s),flat_cont.comp (continuous_const.mul continuous_subtype_val)⟩)

lemma Empty.sol (L : Launch) (h : Empty p t) : L.solver.Sol (histFlat p t) := by
  have he (s : I) : ((histFlat p t).pre s).last = flat (t*s) := Hist.last_pre ..
  have hg : L.solver.Good (histFlat p t) := by
    intro s
    refine ⟨(h.mul s).lt,?_⟩
    rw [he]
    exact neg_neg_of_pos (w_pos (h.mul s).lt)
  exact Volterra.sol_ode hg (f := flat) (fun _ => rfl) (fun s =>
    Empty.d_flat (x := (histFlat p t).pre s) (h.mul s) (hg.pre s) (he s)) flat_zero

end Turn

namespace Launch

open Primary Radial Turn Turn.Density

variable {L : Launch} {p : Plane} {t d z e : ℝ}

lemma empty_reach (L : Launch) (h : Turn.Empty p t) : L.Reach p t := (h.sol L).reach

lemma empty_value (L : Launch) (h : Turn.Empty p t) : L.solver.value p t = flat t := by
  rw [Volterra.value, show L.solver.arg p t = _ from (h.sol L).arg]
  change flat (t*(1:I)) = _
  simp

lemma empty_y (L : Launch) (h : Turn.Empty p t) : L.y p t = -(1+w t) := by
  rw [y,L.empty_value h]; rfl

lemma Reach.le (h : L.Reach p t) {u : ℝ} (hu : u ≤ t) : L.Reach p u :=
  (le_total 0 u).elim (fun g => h.early g hu) (fun g => L.empty_reach (empty p (g.trans zero_le_one)))

/-! ### The gas -/

variable (L)

def rate (p : Plane) (e u : ℝ) := -1 / (L.k p (scan e u) * (e+u))
def drift (p : Plane) (e d : ℝ) := ∫ u in (0:ℝ)..d, L.rate p e u
def stream (p : Plane) (e d : ℝ) := H p e * Real.exp (L.drift p e d)

def f (p : Plane) (t z : ℝ) :=
  if 0 < z then L.stream p (energy (q t) z) (z - energy (q t) z) else 0

def slice (p : Plane) (t : ℝ) : Point where
  q := q t
  k := L.k p t
  r := (L.solver.value p t).2.1
  l := (L.solver.value p t).2.2
  f := L.f p t

lemma f_ray (h : Ray t e d) : L.f p t (e+d) = L.stream p e d := by
  rw [f,ite_eq_left h.z,h.energy,add_sub_cancel_left]

lemma f_nn (p : Plane) (t z : ℝ) : 0 ≤ L.f p t z := by
  unfold f
  split
  · exact mul_nonneg (H_nn ..) (Real.exp_pos _).le
  · exact le_rfl

lemma f_ne : L.f p t z ≠ 0 ↔ 0 < z ∧ energy (q t) z ∈ prim p := by
  unfold f stream
  split <;> rename_i h <;> simp [h,H_ne]

lemma empty_f (h : Turn.Empty p t) : L.f p t = 0 := by
  ext z
  by_contra hn
  obtain ⟨hz,he⟩ := L.f_ne.mp hn
  exact he (h.zero (ray_energy (L.empty_reach h).qn hz))

lemma f_Z (hq : q t < 0) (d : ℝ) : L.f p t (Z t d) = L.stream p (E t d) d := by
  rw [Z_eq,L.f_ray (ray_E hq d)]

variable {L}

lemma Reach.f_range (h : L.Reach p t) (hf : L.f p t z ≠ 0) :
    z ∈ Ioo (1/4) 4 :=
  z_range h.lt (L.f_ne.mp hf).1 (L.f_ne.mp hf).2

lemma Reach.cd_rate (h : L.Reach p t) (hr : Ray t e d) (u : I) :
    ContDiffAt ℝ L.n (fun r : (Plane × ℝ) × ℝ => L.rate r.1.1 r.1.2 r.2) ((p,e),d*u) := by
  have g := h.le (hr.early u)
  exact contDiffAt_const.div
    ((g.cdK.comp ((p,e),d*u) (contDiffAt_fst.fst.prodMk (scan_cd contDiffAt_fst.snd contDiffAt_snd))).mul
      (contDiffAt_fst.snd.add contDiffAt_snd)) (mul_ne_zero g.kt.ne (hr.add u).ne')

lemma Reach.cd_stream (h : L.Reach p t) (hr : Ray t e d) :
    ContDiffAt ℝ L.n (fun r : (Plane × ℝ) × ℝ => L.stream r.1.1 r.1.2 r.2) ((p,e),d) :=
  by
    have cs := cd_int (n := L.n) (x := ((p,e),d)) (g := fun r => L.rate r.1.1.1 r.1.1.2 r.2) contDiffAt_snd
      (fun u => (h.cd_rate hr u).comp (((p,e),d),d*u) (f := fun r => (r.1.1,r.2))
        (contDiffAt_fst.fst.prodMk contDiffAt_snd))
    exact (H_cd contDiffAt_fst.fst contDiffAt_fst.snd).mul cs.exp

lemma Reach.cd_f (h : L.Reach p t) (hz : 0 < z) :
    ContDiffAt ℝ L.n (fun r : (Plane × ℝ) × ℝ => L.f r.1.1 r.1.2 r.2) ((p,t),z) := by
  have i : ContDiffAt ℝ L.n id ((p,t),z) := contDiffAt_id
  have c := contDiffAt_energy (q_cd.comp_contDiffAt _ i.fst.snd) i.snd hz.ne'
  refine ((h.cd_stream (ray_energy h.qn hz)).comp ((p,t),z)
    ((i.fst.fst.prodMk c).prodMk (i.snd.sub c))).congr_of_eventuallyEq ?_
  filter_upwards [continuousAt_snd.eventually (lt_mem_nhds hz)] with r hr
  rw [f,ite_eq_left hr]
  rfl

lemma Reach.gas (h : L.Reach p t) : (L.slice p t).Gas where
  nonneg := L.f_nn p t
  support z hz := ⟨by rarith [(h.f_range hz).1],by rarith [(h.f_range hz).2]⟩

lemma Reach.high (h : L.Reach p t) : Point.High L.n (Function.uncurry L.slice) (p,t) where
  gas := h.eventually.mono (fun _ => Reach.gas)
  q := q_cd.comp_contDiffAt _ contDiffAt_snd
  k := h.cdK
  r := h.cdValue.snd.fst
  l := h.cdValue.snd.snd
  rad i _ u := by
    rcases le_or_gt u 0 with hu|hu
    · have hs : √u < 1/4 := by rw [Real.sqrt_eq_zero_of_nonpos hu]; rarith
      apply (contDiffAt_const (c := 0)).congr_of_eventuallyEq
      filter_upwards [continuousAt_fst.eventually h.eventually,
        continuousAt_snd.sqrt.eventually (gt_mem_nhds hs)] with r hr hs'
      have hf : (L.slice r.1.1 r.1.2).f (√r.2) = 0 :=
        by_contra fun hn => (Reach.f_range hr hn).1.asymm hs'
      rw [Function.uncurry,hf,zero_div]
    · have c : ContDiffAt ℝ L.n (fun r => √r.2) ((p,t),u) := contDiffAt_snd.sqrt hu.ne'
      have hs := Real.sqrt_pos.mpr hu
      exact ((h.cd_f hs).comp ((p,t),u) (contDiffAt_fst.prodMk c)).div
        (c.pow i) (pow_ne_zero i hs.ne')

lemma Reach.d_stream (h : L.Reach p t) (hr : Ray t e d) :
    HasDerivAt (L.stream p e) (L.stream p e d * (-1 / (L.k p t * (e+d)))) d := by
  have c (x : ℝ) (hx : x ∈ uIcc 0 d) : ContDiffAt ℝ L.n (L.rate p e) x := by
    obtain ⟨u,rfl⟩ := seg_mul hx
    exact (h.cd_rate hr u).comp (d*u) (f := fun v => ((p,e),v)) (contDiffAt_const.prodMk contDiffAt_id)
  have ds : HasDerivAt (L.drift p e) (L.rate p e d) d :=
    int_deriv (fun x hx => (c x hx).continuousAt.continuousWithinAt)
      (((c _ right_mem_uIcc).eventually (by simp)).mono (fun _ h => h.continuousAt))
  rw [← hr.scan,← rate,stream,mul_assoc]
  exact ds.exp.const_mul _

lemma Reach.drift_nn (h : L.Reach p t) (hr : Ray t e d) (hd : 0 ≤ d) :
    0 ≤ L.drift p e d := by
  apply intervalIntegral.integral_nonneg hd
  intro x hx
  obtain ⟨u,rfl⟩ := seg_mul (show x ∈ uIcc 0 d by rwa [uIcc_of_le hd])
  exact (div_pos_of_neg_of_neg (by rarith)
    (mul_neg_of_neg_of_pos (h.le (hr.early u)).kt (hr.add u))).le

/-! ### Identifying the moments -/

set_option backward.isDefEq.respectTransparency.types false in
lemma Reach.stream_sample (h : L.Reach p t) (s : box.S) (hr : Ray t e (width t*s)) :
    H p e * Real.exp (effect e (width t*s) (sample (L.solver.arg p t) s)) =
      L.stream p e (width t*s) := by
  rw [stream]
  by_cases he : H p e = 0
  · simp [he]
  have eqn (u : I) :
      -1 / (sample (L.solver.arg p t) s u * (e + width t*s*u)) =
      L.rate p e (width t*s*u) := by
    rw [rate,k,scan_eq s u hr he,← h.arg_eval]
    rfl
  rw [effect,funext eqn,← smul_eq_mul (width t*s), intI_mul,show ((1:I):ℝ) = 1 from rfl,mul_one]
  rfl

def streamCell (L : Launch) (p : Plane) (t : ℝ) (j : ℕ) (d : ℝ) :=
  Z t d / E t d * (Z t d ^ j * (L.slice p t).den (Z t d))

lemma Reach.cell_eq (h : L.Reach p t) (j : ℕ) (s : box.S) :
    nem (cell j) (path (L.solver.arg p t)) s = L.streamCell p t j (width t*s) := by
  rw [h.good.nem,streamCell,Point.den]
  rw [show (L.slice p t).f = L.f p t from rfl,L.f_Z h.qn,
    ← h.stream_sample s (ray_E h.qn _)]
  rfl

lemma Reach.moment (h : L.Reach p t) (j : ℕ) :
    Turn.Density.moment j (L.solver.arg p t) = (L.slice p t).moment (· ^ j) := by
  rw [Turn.Density.moment,L.solver.arg_t,box.int_eq (g := fun s => L.streamCell p t j (width t*s))
    (h.cell_eq j), ← smul_eq_mul,intervalIntegral.smul_integral_comp_mul_left,
    show box.lo = -1 from rfl, show box.hi = 1 from rfl,mul_neg_one,mul_one,
    intervalIntegral.integral_of_le (by rarith [width_pos t]),← integral_Icc_eq_integral_Ioc,
    setIntegral_eq_integral_of_forall_compl_eq_zero,Point.moment,integral_turn h.qn]
  · rfl
  · intro d hd
    have hz : (L.slice p t).f (Z t d) = 0 := by
      by_contra hn
      have he := (L.f_ne.mp hn).2
      rw [energy_Z h.qn] at he
      exact hd ((ray_E h.qn d).range he)
    rw [streamCell,(L.slice p t).den_zero hz,mul_zero,mul_zero]

lemma Reach.dValue (h : L.Reach p t) :
    HasDerivAt (L.solver.value p)
      ((-L.k p t)⁻¹ • ((((L.slice p t).dk,1), (-(L.slice p t).l,(L.slice p t).dl)) : V)) t := by
  have hd : Turn.Density.moment 0 (L.solver.arg p t) = (L.slice p t).D := by
    rw [h.moment]
    simpa using (L.slice p t).moment_D
  have g : HasDerivAt _ (Turn.velocity _) _ := h.deriv
  rw [Turn.velocity,hd,h.moment,Point.moment_C] at g
  exact g

/-! ### Dynamics -/

def Here (L : Launch) := L.clock.Shows

def front (L : Launch) (p : Plane) (a : ℝ) := L.slice p (L.clock.time p a)

lemma Reach.here (h : L.Reach p t) : L.Here p (L.y p t) := L.clock.shows h

lemma Reach.front (h : L.Reach p t) : L.front p (L.y p t) = L.slice p t :=
  congrArg (L.slice p) (L.clock.time_read h)

variable {a b : ℝ}

lemma Here.shows (h : L.Here p a) : L.clock.Shows p a := h
lemma Here.reach (h : L.Here p a) : L.Reach p (L.clock.time p a) := h.shows.reach
lemma Here.read (h : L.Here p a) : L.y p (L.clock.time p a) = a := h.shows.read
lemma Here.ev (h : L.Here p a) : ∀ᶠ r in 𝓝 (p,a), L.Here r.1 r.2 := h.shows.eventually

lemma Here.k_neg (h : L.Here p a) : (L.front p a).k < 0 := h.reach.kt
lemma Here.q_neg (h : L.Here p a) : (L.front p a).q < 0 := h.reach.qn

lemma Here.high (h : L.Here p a) : Point.High L.n (Function.uncurry L.front) (p,a) :=
  h.reach.high.comp (f := fun r => (r.1,L.clock.time r.1 r.2)) (y := (p,a))
    (contDiffAt_fst.prodMk (h.shows.cdTime h.reach.speed.ne'))

lemma Here.high_y (h : L.Here p a) : Point.High L.n (L.front p) a :=
  h.high.comp (f := fun r => (p,r)) (contDiffAt_const.prodMk contDiffAt_id)

lemma Here.rates (h : L.Here p a) : Point.Rates (L.front p) a := by
  have d := h.shows.dTime h.reach.speed.ne'
  have g := h.reach.dValue.scomp a d
  rw [show L.clock.speed p _ = (-L.k p (L.clock.time p a))⁻¹ from rfl] at d g
  rw [inv_inv] at d
  rw [inv_smul_smul₀ h.reach.speed.ne'] at g
  exact ⟨d.sub_const _,g.fst.fst,g.snd.fst,h.high_y.l.continuousAt,fun _ => g.snd.snd⟩

lemma Here.diff (h : L.Here p a) (z : ℝ) :
    DifferentiableAt ℝ (fun r => (L.front p r.1).f r.2) (a,z) :=
  (h.high_y.f z).differentiableAt (by exact_mod_cast (by have := L.order; omega : L.n ≠ 0))

lemma Reach.trans (h : L.Reach p t) (hr : Ray t e d) :
    fderiv ℝ (fun r => (L.front p r.1).f r.2) (L.y p t,e+d)
      ((e+d)^2/2 + q t, -L.k p t*(e+d)) = L.f p t (e+d) := by
  obtain ⟨rfl,hp,hz⟩ := hr
  have ds : HasDerivAt (scan e) d d := by
    convert! ((((hasDerivAt_id' d).pow 2).sub_const (e^2)).div_const 2).add_const 4 using 1
    norm_num
  have g := dir_pair (g := fun u => L.y p (scan e u)) (h := fun u => e+u) (t := d)
    (h.here.diff (e+d)) (h.dy.comp d ds) ((hasDerivAt_id' d).const_add e)
  have eqn := g.unique ((h.d_stream ⟨rfl,hp,hz⟩).congr_of_eventuallyEq (by
    filter_upwards [ds.continuousAt.eventually h.eventually_t,
      (continuousAt_const.add continuousAt_id).eventually (lt_mem_nhds hz)] with u hu hz'
    rw [Reach.front hu]
    exact L.f_ray ⟨rfl,hp,hz'⟩))
  have hk := h.kt.ne
  have he : (e+d)^2/2 + q (scan e d) = (e+d)*d := by unfold Turn.q scan; rarith
  rw [show ((e+d)^2/2 + q (scan e d), -L.k p (scan e d)*(e+d)) =
      (-L.k p (scan e d)*(e+d)) • ((-L.k p (scan e d))⁻¹*d,(1:ℝ)) from by
        rw [he]
        ext <;> simp; field_simp, map_smul,eqn, L.f_ray ⟨rfl,hp,hz⟩,smul_eq_mul]
  field_simp

lemma Here.ray (h : L.Here p a) : Point.Ray (L.front p) a where
  diff z _ := h.diff z
  trans z hz := by
    have g := h.reach.trans (ray_energy h.reach.qn hz)
    rw [add_sub_cancel,h.read] at g
    exact g

lemma Here.run (h : L.Here p a) : Point.Run (L.front p) a :=
  h.high_y.run L.order h.ray h.rates (h.rates.dl_off h.q_neg.ne)

end Launch

/-! ### Core and constraints -/

namespace Point

structure Core (s : Point) (y : ℝ) : Prop where
  lt : y < 0
  q : s.q = -(y^2 + 2*y)/2
  k : s.k = y + 1
  r : s.r = Real.log (-y)
  l : s.l = -1/y
  f : s.f = 0

variable {s : Point} {y : ℝ}

lemma Core.p (h : s.Core y) : s.p = -y/2 := by
  have := h.lt.ne
  rw [Point.p,h.l,h.q]
  field_simp
  rarith

lemma Core.G (h : s.Core y) : s.G = 1 := by
  have := h.lt.ne
  rw [Point.G,h.l,h.p]
  field_simp

lemma Core.positive (h : s.Core y) : s.Positive where
  l := by rw [h.l]; exact div_pos_of_neg_of_neg (by rarith) h.lt
  p := by rw [h.p]; rarith [h.lt]

lemma Core.R (h : s.Core y) : s.R = -y := by
  rw [Point.R,h.r,Real.exp_log (neg_pos.mpr h.lt)]

lemma vacuum (h : s.f = 0) : s.D = 0 ∧ s.C = 0 ∧ s.N = 0 ∧ s.W = 0 := by
  simp [N,W,D,C,J,U,h,Radial.moment]

lemma Core.lock (h : s.Core y) : s.Lock := by
  obtain ⟨_,_,dn,dw⟩ := vacuum h.f
  rw [lock_iff,h.k,x,h.p,dn,h.G,dw]
  constructor <;> rarith

end Point

namespace Launch

open Primary Radial Turn

variable {L : Launch} {p : Plane} {t a : ℝ}

lemma empty_core (L : Launch) (h : Turn.Empty p t) :
    (L.slice p t).Core (L.y p t) := by
  rw [L.empty_y h]
  refine ⟨by rarith [w_pos h.lt], by change Turn.q t = _; unfold Turn.q; rarith [w_sq h.lt],
    ?_,?_,?_,L.empty_f h⟩
  · change L.k p t = _
    rw [k,L.empty_value h]
    change -w t = _
    rarith
  · rw [neg_neg,slice,L.empty_value h]; rfl
  · rw [neg_div_neg_eq,one_div,slice,L.empty_value h]; rfl

lemma core (L : Launch) (p : Plane) (ha : a ≤ -4) :
    L.Here p a ∧ (L.front p a).Core a := by
  let t := (9 - (a+1)^2)/2
  have he := empty p (show t ≤ 1 from by dsimp only [t]; rarith [ha,sq_nonneg (a+4)])
  have hy : L.y p t = a := by
    rw [L.empty_y he,w,show 9 - 2*t = (-(a+1))^2 from by dsimp only [t]; rarith,
      Real.sqrt_sq (by rarith [ha])]
    rarith
  have h := L.empty_reach he
  rw [← hy,h.front]
  exact ⟨h.here,L.empty_core he⟩

lemma Here.le (h : L.Here p a) {b : ℝ} (hb : b ≤ a) : L.Here p b := by
  rcases le_total b (-4) with ha|ha
  · exact (L.core p ha).1
  exact (Volterra.Clock.between (c := L.clock) (L.zero p) h.reach
    (show b ∈ Icc (L.y p _) (L.y p _) from by rw [y_zero,h.read]; exact ⟨ha,hb⟩)).1

lemma Here.lock (h : L.Here p a) : (L.front p a).Lock := by
  have g := L.core p (min_le_left _ a)
  exact Point.propagate (convex_Iic a) (fun _ ht => (h.le ht).run)
    (show min (-4) a ≤ a from min_le_right _ _) g.2.lock self_mem_Iic

/-! ### Continuation -/

lemma limit_neg {b : ℝ} {f : ℝ → ℝ} (h : ∃ z, Tendsto (fun x => -f x) (𝓝[<] b) (𝓝 z)) :
    ∃ z, Tendsto f (𝓝[<] b) (𝓝 z) := by
  obtain ⟨z,hz⟩ := h
  exact ⟨-z,by simpa using hz.neg⟩

lemma advance {T c : ℝ} (ht : T ∈ Ioo 0 (7/2)) (hc : 0 < c)
    (hr : ∀ t ∈ Ico 0 T, L.Reach p t)
    (hb : ∀ t ∈ Ico 0 T, L.k p t ≤ -c ∧ (L.slice p t).l ∈ Icc 0 1 ∧
      -4 ≤ L.y p t ∧ (L.slice p t).r ≤ Real.log 4) :
    L.Reach p T := by
  have hv := inv_pos.mpr hc
  have ev : ∀ᶠ t in 𝓝[<] T, t ∈ Ico 0 T ∧ (-L.k p t)⁻¹ ≤ c⁻¹ := by
    filter_upwards [Ico_mem_nhdsLT ht.1] with t ht
    exact ⟨ht,inv_anti₀ hc (by rarith [(hb t ht).1])⟩
  obtain ⟨Y,hY⟩ := limit_of_upper (b := T) (f := L.y p) c⁻¹ (-4) hv.le
    (ev.mono (fun t h => ⟨(hb t h.1).2.2.1,_,(hr t h.1).dy,h.2⟩))
  obtain ⟨K,hK⟩ : ∃ z, Tendsto (L.k p) (𝓝[<] T) (𝓝 z) := by
    apply limit_neg
    apply limit_of_upper (c⁻¹*2) 0 (by rarith [hv])
    filter_upwards [ev] with t g
    have h := hr t g.1
    have d : HasDerivAt (L.k p) ((-L.k p t)⁻¹ * (L.slice p t).dk) t := h.dValue.fst.fst
    refine ⟨neg_nonneg.mpr h.kt.le,_,d.neg,?_⟩
    rw [← mul_neg]
    apply mul_le_mul_of_nonneg g.2 _ h.speed.le (by rarith)
    have hl := (hb t g.1).2.1.1
    have hp : 0 ≤ (L.slice p t).p := by
      rw [Point.p]
      have hq : (L.slice p t).q ≤ 0 := h.qn.le
      rarith [hq*hl]
    rw [Point.dk,Point.G]
    rarith [hl*hp,(L.slice p t).C_nn]
  obtain ⟨l,hl⟩ : ∃ z, Tendsto (fun t => (L.slice p t).l) (𝓝[<] T) (𝓝 z) := by
    apply limit_of_upper c⁻¹ 0 hv.le
    filter_upwards [ev] with t g
    have h := hr t g.1
    have e := (hb t g.1).2.1
    refine ⟨e.1,(-L.k p t)⁻¹ * (L.slice p t).dl,h.dValue.snd.snd, le_trans ?_ g.2⟩
    apply mul_le_of_le_one_right h.speed.le
    rw [Point.dl]
    rarith [e.2,e.1*e.2,(L.slice p t).D_nn]
  obtain ⟨r,hR⟩ : ∃ z, Tendsto (fun t => (L.slice p t).r) (𝓝[<] T) (𝓝 z) := by
    apply limit_neg
    apply limit_of_upper c⁻¹ (-(Real.log 4)) hv.le
    filter_upwards [ev] with t g
    have h := hr t g.1
    have d : HasDerivAt (fun t => (L.slice p t).r) ((-L.k p t)⁻¹ * -(L.slice p t).l) t :=
      h.dValue.snd.fst
    refine ⟨neg_le_neg (hb t g.1).2.2.2,_,d.neg,le_trans ?_ g.2⟩
    rw [mul_neg,neg_neg]
    exact mul_le_of_le_one_right h.speed.le (hb t g.1).2.1.2
  obtain ⟨z,hz⟩ := Volterra.limit_value ht.1 hr (e := ((K,Y),(r,l)))
    ((hK.prodMk_nhds hY).prodMk_nhds (hR.prodMk_nhds hl))
  apply hz.extend
  refine ⟨by rw [hz.fst]; exact ht.2, lt_of_le_of_lt ?_ (neg_neg_of_pos hc)⟩
  exact le_of_tendsto
    ((Hist.cdLast (n := 0)).continuousAt.fst.fst.tendsto.comp hz.tendsto)
    (ev.mono (fun t g => (hb t g.1).1))

end Launch

/-! ### Band regime -/

namespace Launch

open Primary Radial

def upper (L : Launch) (r : (Plane × ℝ) × ℝ) :=
  (L.front r.1.1 r.1.2).f (plus (L.front r.1.1 r.1.2).q r.2)

def lower (L : Launch) (r : (Plane × ℝ) × ℝ) :=
  (L.front r.1.1 r.1.2).f (minus (L.front r.1.1 r.1.2).q r.2)

def state (L : Launch) (p : Plane) (y : ℝ) :=
  let s := L.front p y
  State.mk s.q s.k s.r s.l (band.pull (fun e => L.upper ((p,y),e)))
    (band.pull (fun e => L.lower ((p,y),e)))

structure Overlap (L : Launch) (p : Plane) (y : ℝ) : Prop where
  here : L.Here p y
  zone : (L.front p y).q ∈ zone

variable {L : Launch} {p : Plane} {a e z : ℝ}

lemma front_ne (L : Launch) :
    (L.front p a).f z ≠ 0 ↔ 0 < z ∧ energy (L.front p a).q z ∈ prim p :=
  L.f_ne

namespace Overlap

lemma ev (h : L.Overlap p a) : ∀ᶠ r in 𝓝 (p,a), L.Overlap r.1 r.2 :=
  (h.here.ev.and (h.here.high.q.continuousAt.eventually
    (zone_open.mem_nhds h.zone))).mono fun _ g => ⟨g.1,g.2⟩

lemma upper_cd (h : L.Overlap p a) (he : e ∈ band.S) :
    ContDiffAt ℝ L.n L.upper ((p,a),e) :=
  (h.here.high.f _).comp (f := fun r => (r.1,plus (L.front r.1.1 r.1.2).q r.2))
    ((p,a),e) (contDiffAt_fst.prodMk
    (contDiffAt_plus (h.here.high.q.comp (f := Prod.fst) ((p,a),e) contDiffAt_fst) contDiffAt_snd (gap h.zone he)))

lemma lower_cd (h : L.Overlap p a) (he : e ∈ band.S) :
    ContDiffAt ℝ L.n L.lower ((p,a),e) :=
  (h.here.high.f _).comp (f := fun r => (r.1,minus (L.front r.1.1 r.1.2).q r.2))
    ((p,a),e) (contDiffAt_fst.prodMk
    (contDiffAt_minus (h.here.high.q.comp (f := Prod.fst) ((p,a),e) contDiffAt_fst) contDiffAt_snd (gap h.zone he)))

lemma a_eval (h : L.Overlap p a) (e : band.S) :
    (L.state p a).a e = L.upper ((p,a),e) :=
  band.pull_eval (f := fun z => L.upper ((p,a),z))
    (fun _ he => ((h.upper_cd he).continuousAt.comp
      (continuousAt_const.prodMk continuousAt_id)).continuousWithinAt) e

lemma b_eval (h : L.Overlap p a) (e : band.S) :
    (L.state p a).b e = L.lower ((p,a),e) :=
  band.pull_eval (f := fun z => L.lower ((p,a),z))
    (fun _ he => ((h.lower_cd he).continuousAt.comp
      (continuousAt_const.prodMk continuousAt_id)).continuousWithinAt) e

lemma a_ne (h : L.Overlap p a) (e : band.S) :
    (L.state p a).a e ≠ 0 ↔ (e:ℝ) ∈ prim p := by
  rw [h.a_eval,Launch.upper,L.front_ne,energy_plus (band_pos e.prop) (gap h.zone e.prop).le,
    and_iff_right (plus_b _ e.prop)]

lemma b_ne (h : L.Overlap p a) (e : band.S) :
    (L.state p a).b e ≠ 0 ↔ (e:ℝ) ∈ prim p := by
  rw [h.b_eval,lower,L.front_ne,energy_minus h.here.q_neg.ne (band_pos e.prop)
    (gap h.zone e.prop).le,and_iff_right (minus_pos h.here.q_neg (band_pos e.prop))]

lemma ok (h : L.Overlap p a) : (L.state p a).Ok where
  zone := h.zone
  zero he := (h.here.q_neg.ne he).elim
  a := ⟨fun e he => by_contra fun hn => he (prim_shelf p ((h.a_ne e).mp hn)),
    fun e => by rw [h.a_eval]; exact L.f_nn ..⟩
  b := ⟨fun e he => by_contra fun hn => he (prim_shelf p ((h.b_ne e).mp hn)),
    fun e => by rw [h.b_eval]; exact L.f_nn ..⟩

lemma occ_a (h : L.Overlap p a) : occ (L.state p a).a = prim p :=
  occ_eq h.ok.a.supp (prim_shelf p) h.a_ne

lemma occ_b (h : L.Overlap p a) : occ (L.state p a).b = prim p :=
  occ_eq h.ok.b.supp (prim_shelf p) h.b_ne

lemma high (h : L.Overlap p a) : State.High L.n (Function.uncurry L.state) (p,a) :=
  State.High.of_ne h.here.q_neg.ne (h.ev.mono fun _ => ok)
    (State.cdMk h.here.high.q h.here.high.k h.here.high.r h.here.high.l
      (band.pull_cd (g := L.upper) fun e => h.upper_cd e.prop)
      (band.pull_cd (g := L.lower) fun e => h.lower_cd e.prop))
    (Fiber.of_eval (g := L.upper) (h.ev.mono fun _ => a_eval)
      (fun _ he => h.upper_cd (in_band he)))
    (Fiber.of_eval (g := L.lower) (h.ev.mono fun _ => b_eval)
      (fun _ he => h.lower_cd (in_band he)))

lemma point (h : L.Overlap p a) : (L.state p a).o = L.front p a := by
  refine Point.ext rfl rfl rfl rfl (funext fun z => ?_)
  rcases le_or_gt z 0 with hz|hz
  · exact ((L.state p a).f_zero hz).trans (h.here.run.good.toGas.nonpos hz).symm
  let q := (L.front p a).q
  have hp : 0 < energy q z := energy_pos h.here.q_neg.le hz
  by_cases he : energy q z ∈ shelf
  · let e : band.S := ⟨_,shelf_band he⟩
    rcases le_total (energy q z) z with hl|hl
    · rw [← plus_energy hz.ne' hl]
      exact (h.ok.plus_val e).trans (h.a_eval e)
    · rw [← minus_energy hz.ne' hl]
      have g := h.ok.minus_val e
      rw [abs_of_pos (minus_pos (q := (L.state p a).o.q) h.here.q_neg (band_pos e.prop))] at g
      exact g.trans (h.b_eval e)
  rw [h.ok.f_pos_support hz (show |energy q z| ∉ shelf by rwa [abs_of_pos hp])]
  exact (by_contra fun hn => he (prim_shelf p (L.front_ne.mp hn).2) : (L.front p a).f z = 0).symm

lemma lock (h : L.Overlap p a) : (L.state p a).o.Lock := h.point.symm ▸ h.here.lock

lemma run (h : L.Overlap p a) : State.Run (L.state p) a :=
  (h.high.comp (f := fun t => (p,t)) (y := a) (contDiffAt_const.prodMk contDiffAt_id)).run_of_point
    L.order (h.here.run.congr
      ((continuousAt_const.prodMk continuousAt_id).eventually (h.ev.mono fun _ => point)))

open Turn in
lemma bound (h : L.Overlap p a) (e : band.S) : pulse p e ≤ (L.state p a).a e := by
  let t := L.clock.time p a
  let d := disc (Turn.q t) e
  have hr := ray_energy h.here.reach.qn (plus_b (Turn.q t) e.prop)
  rw [energy_plus (band_pos e.prop) (gap (show Turn.q t ∈ Shooting.zone from h.zone) e.prop).le,
    plus,add_sub_cancel_left] at hr
  rw [h.a_eval,← H_band]
  change H p e ≤ L.f p t (e + d)
  rw [L.f_ray hr,stream]
  exact le_mul_of_one_le_right (H_nn ..)
    (Real.one_le_exp_iff.mpr (h.here.reach.drift_nn hr (disc_nonneg ..)))

end Overlap
end Launch

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Sphere.Shooting
