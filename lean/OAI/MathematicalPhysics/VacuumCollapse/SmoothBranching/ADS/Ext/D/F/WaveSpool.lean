module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseArcTheory
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.F.Bare.StressBare
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.F.LayoutGateway

/-!
# Pocket waves

Cylindrical representation of a field over a pocket. Pocket vectors and
covectors, derivatives of amplitudes, and Einstein density jet notation.

See part ADS demit and Geons F4. At fixed extra parameters, fields depend
on total time and total axial coordinate. This file uses six-dimensional
cylindrical coordinates, `Spool.Cyl`, displaying this symmetry. Two of the
coordinates are periodic and are the ones we analyze spectrally. Amplitudes
live on the remaining `Place`.

* `Spool.eval`, `Spool.dx`, `Chance.jet`: evaluating and differentiating a
  field on the cylinder.
* `Chance.momentum`, `Chance.der`, `Chance.pack`, `Chance.lin`: phase
  gradients, derivatives, jets and the linearized Einstein density on
  waves.
* `Chirp.wave` inserts a wave. On a road the phases and spectroscopic
  decomposition are `Road.arg`, `Road.stage`, `Road.band`.
* The lemmas include jets of modulated waves, linearity and locality,
  change of modulation, power counting and costs.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.F

set_option autoImplicit false

@[expose] public section

noncomputable section

open ZoomCalc T.Glide

attribute [local irreducible] HolAt

open scoped Matrix

variable [Request] [Design] [Forecast] [Zoom]

namespace Spool
/-- A point on the cylinder, in order θ, z, (t,v), x, y.
The two fast coordinates θ and z are respectively the stamp and total axial coordinate;
t is total time. `x,y` are pocket depth and angle; v is the extra sky coordinate.
Cylindrical coordinates already quotient out the exact joint translations. -/
abbrev Cyl := K × K × Place

variable (c : Chance)

/-- From a sky plus pocket point. -/
def eval (θ : K) (a : KV 3) (u : KV 4) : Cyl :=
  (θ, c.b.pocket u 1 + a 1, c.place a u)

def eval0 (u : KV 4) : Place := c.place 0 u

/-- A section. -/
def sky (z : Cyl) : KV 3 := ![z.2.2.1.1, z.2.1, z.2.2.1.2]

def mid (p : Place) : KV 4 := ![0, 0, p.2.1, p.2.2]

def origin (p : Place) : Cyl := (0, 0, p)

/-- Pocket vector displacement on the cylinder. -/
def step (i : Fin 4) : Cyl := eval c 0 0 (Pi.single i 1)

def dx (i : Fin 4) {V : Type} [Sub V] [SMul K V] [Prices V] (f : Cyl → V) (z : Cyl) : V :=
  difZ f z (step c i)

end Spool
open Spool

namespace Chance
variable (c : Chance)

/-- Pocket displacement on the lane base. -/
def velocity (i : Fin 4) : Place := eval0 c (Pi.single i 1)

def dp (i : Fin 4) {V : Type} [Sub V] [SMul K V] [Prices V] (f : Place → V) (p : Place) : V :=
  difZ f p (c.velocity i)

/-- Covector function on the lane base. -/
abbrev Covector := Place → KV 4

/-- Total momentum in pocket coordinates. -/
def momentum (χ : Chirp) : Covector :=
  fun p => ![χ.tempo c, χ.freq * c.b.pocketUnit / 3,
    difZ χ.space p.2 (1, 0), difZ χ.space p.2 (0, 1)]

/-- Derivative shifted by the carrier momentum. -/
def der (P : Covector) (i : Fin 4)
    {V : Type} [AddCommGroup V] [SMul K V] [Prices V] [SMul KC V]
    (f : Place → V) (p : Place) : V :=
  c.dp i f p + (KC.I * (P p i : KC)) • f p

def pack (P : Covector) (f : Place → KM) (p : Place) : Bare.Jet :=
  (f p, fun i => c.der P i f p, fun i j => c.der P i (c.der P j f) p)

def gp (p : Place) : KMat 4 4 := c.b.gPocket (mid p)

def met (p : Place) : KM := (c.gp p).map (fun x => (x : KC))

def volume (p : Place) : KC := K.sqrt (-(c.gp p).det)

def spot : Place → Bare.Jet := c.pack 0 c.met

/-- Wave lane linearization, Λ in pocket units. -/
def lin (Λp : KC) (P : Covector) (f : Place → KM) (p : Place) : KM :=
  Bare.linear Λp (c.volume p) (c.spot p) (c.pack P f p)

def jet (f : Cyl → KM) (z : Cyl) : Bare.Jet :=
  (f z, fun i => dx c i f z, fun i j => dx c i (dx c j f) z)

end Chance

namespace Chirp
variable (χ : Chirp)

/-- Cylindrical phase including arbitrary stamp frequency. -/
def arg (stamp : K) (z : Cyl) : K :=
  (χ.tone * z.2.2.1.1 + χ.freq * z.2.1 + χ.space z.2.2.2) + stamp * z.1

/-- Modulated wave on the cylinder. -/
def wave (stamp : K) {V : Type} [SMul KC V] (f : Place → V) (z : Cyl) : V :=
  KC.phase (χ.arg stamp z) • f z.2.2

end Chirp

namespace Road
variable (R : Road)

/-- Strip outer edge effects: bed with x above half-center. -/
def Act (x : K) : Prop := R.c.Bed x ∧ Chance.fog (R.center / 2) x

/-- Traverse one turn in each fast coordinate starting at z. -/
def spin (z : Cyl) (s : Pair) : Cyl :=
  (z.1 + R.key.period * s.2, z.2.1 + 2 * K.pi * s.1, z.2.2)

variable (ℓ : R.r.Label)

def momentum : Chance.Covector := R.c.momentum (R.chirp ℓ)

def stamp : K := 2 * K.pi * R.hash ℓ / R.key.period

def arg : Cyl → K := (R.chirp ℓ).arg (R.stamp ℓ)

/-- A wave on the cylinder belonging to one label. -/
def stage {V : Type} [SMul KC V] : (Place → V) → Cyl → V :=
  (R.chirp ℓ).wave (R.stamp ℓ)

variable {V : Type} [AddCommGroup V] [Module K V] [Prices V] [Arcs V] [Cart V] [Module KC V]

/-- Demodulate a field on the cylinder, producing an amplitude at a specified label. -/
def band (f : Cyl → V) (p : Place) : V :=
  KC.phase (-R.arg ℓ (origin p)) •
    fourierCoeffZ (fun s => f (R.spin (origin p) s)) (R.pairFreq ℓ)

end Road

namespace Spool
variable (c : Chance)

@[simp] theorem eval_sky (z : Cyl) :
    eval c z.1 (sky z) (mid z.2.2) = z := by
  simp [eval, sky, mid, Chance.place, Ann.pocket]

theorem eval_line (θ : K) (a : KV 3) (u v : KV 4) (t : K) :
    eval c θ a (u + t • v) = eval c θ a u + t • eval c 0 0 v := by
  ext <;> simp [eval, Chance.place, Ann.pocket] <;> ring

theorem eval_step (θ : K) (a : KV 3) (u : KV 4) (i : Fin 4) (t : K) :
    eval c θ a (u + t • Pi.single i 1) = eval c θ a u + t • step c i :=
  eval_line ..

@[simp] theorem step_fst (i : Fin 4) : (step c i).1 = 0 := rfl

@[simp] theorem step_place (i : Fin 4) : (step c i).2.2 = c.velocity i := rfl

variable {V : Type} [AddCommGroup V] [SMul K V] [Prices V] [PriceGroup V]

theorem dx_eval (i : Fin 4) (f : Cyl → V) (θ : K) (a : KV 3) (u : KV 4) :
    dx c i f (eval c θ a u) = difZ (fun v => f (eval c θ a v)) u (Pi.single i 1) := by
  conv => rhs; rw [← difZ_line]; simp only [eval_step, difZ_line]
  rfl

theorem dx_place (i : Fin 4) (f : Place → V) (z : Cyl) :
    dx c i (fun w => f w.2.2) z = c.dp i f z.2.2 := by
  unfold dx Chance.dp
  conv => lhs; rw [← difZ_line]
  exact difZ_line

end Spool

namespace Chance
variable (c : Chance)

section
variable {V : Type} [AddCommGroup V] [SMul K V] [Prices V] [Module KC V]

@[simp] theorem der_zero_left (i : Fin 4) (f : Place → V) : c.der 0 i f = c.dp i f := by
  funext p; simp [der]

end

theorem jet_place (f : Place → KM) (z : Cyl) :
    c.jet (fun w => f w.2.2) z = c.pack 0 f z.2.2 := by
  have h (i : Fin 4) := funext (dx_place c i f)
  simp only [jet, pack, der_zero_left, h, dx_place]

theorem velocity_eq (i : Fin 4) :
    c.velocity i = ![((c.b.pocketUnit * c.b.red, 0), 0, 0), 0, (0, 1, 0), (0, 0, 1)] i := by
  fin_cases i <;> simp [velocity, eval0, place, Ann.pocket]

end Chance

namespace Chirp
variable (χ : Chirp)

theorem arg_eval (c : Chance) (s θ : K) (a : KV 3) (u : KV 4) :
    χ.arg s (eval c θ a u) = χ.phase c a u + s * θ := rfl

variable [ArcTheory]

omit [Request] [Design] [Forecast] in
theorem holAt_arg (s : K) {z : Cyl} (h : HolAt χ.space z.2.2.2) :
    HolAt (χ.arg s) z :=
  (((HolAt.const _).mul HolAt.id.snd.snd.fst.fst).add
    ((HolAt.const _).mul HolAt.id.snd.fst) |>.add
    (h.comp (x := z) HolAt.id.snd.snd.snd)).add ((HolAt.const _).mul HolAt.id.fst)

theorem dx_arg (c : Chance) (s : K) {z : Cyl} (h : HolAt χ.space z.2.2.2) (i : Fin 4) :
    dx c i (χ.arg s) z = c.momentum χ z.2.2 i := by
  have h₀ := HasDifZ.id (x := z) (v := step c i)
  unfold dx arg
  rw [((((HasDifZ.const χ.tone).mul h₀.snd.snd.fst.fst).add
    ((HasDifZ.const χ.freq).mul h₀.snd.fst)).add
    (h₀.snd.snd.snd.comp h) |>.add ((HasDifZ.const s).mul h₀.fst)).difZ]
  simp only [zero_mul, zero_add, step_fst, mul_zero, add_zero, step_place, Chance.velocity_eq]
  fin_cases i <;>
    simp [step, eval, Ann.pocket, Chance.momentum, tempo]
  · rw [show ((0,0) : Pair) = 0 from rfl, difZ_dir_zero, add_zero, mul_assoc]
  · rw [mul_div_assoc]

theorem momentum_eq (c : Chance) (a : KV 3) (u : KV 4)
    (h : HolAt χ.space (u 2, u 3)) :
    χ.momentum c u = c.momentum χ (c.place a u) := by
  funext i
  have e := χ.dx_arg c 0 (z := eval c 0 0 u) h i
  simp only [dx_eval, arg_eval, mul_zero, add_zero] at e
  exact e

theorem holAt_momentum (c : Chance) {p : Place} (h : HolAt χ.space p.2) :
    HolAt (c.momentum χ) p := by
  apply holAt_pi_iff.mpr
  intro i
  have hx (v : Pair) := (h.holAt_difZ_const v).comp HolAt.id.snd
  fin_cases i
  · exact .const (χ.tempo c)
  · exact .const (χ.freq * c.b.pocketUnit / 3)
  · exact hx (1, 0)
  · exact hx (0, 1)

theorem hol_momentum (c : Chance) {A : Set Pair} (h : Hol χ.space A)
    (ha : WideZ A) {B : Set Place} (hb : Set.MapsTo Prod.snd B A) :
    Hol (c.momentum χ) B := by
  apply hol_pi_iff.mpr
  intro i
  have hx (v : Pair) := (h.hol_difZ_const ha v).comp Hol.id.snd hb
  fin_cases i
  · exact .const (χ.tempo c)
  · exact .const (χ.freq * c.b.pocketUnit / 3)
  · exact hx (1, 0)
  · exact hx (0, 1)

end Chirp

section
variable [ArcTheory] {V : Type} [AddCommGroup V] [Module K V] [Prices V] [Arcs V] [Cart V]
  [Module KC V] [IsScalarTower K KC V] [SMulCommClass K KC V]

namespace Chance
variable (c : Chance) {f : Place → V} {P : Covector}

theorem holAt_der {p : Place} (hf : HolAt f p) (hP : HolAt P p) (i : Fin 4) :
    HolAt (c.der P i f) p :=
  (hf.holAt_difZ_const (c.velocity i)).add (((HolAt.const KC.I).mul
    ((hP.apply i).linear (Algebra.linearMap K KC))).smul' hf)

theorem hol_der {A : Set Place} (hf : Hol f A) (hP : Hol P A) (ha : WideZ A) (i : Fin 4) :
    Hol (c.der P i f) A :=
  (hf.hol_difZ_const ha (c.velocity i)).add (((Hol.const KC.I).mul
    ((hP.apply i).linear (Algebra.linearMap K KC))).smul' hf)

theorem hol_pack {A : Set Place} {g : Place → KM} (hg : Hol g A)
    (hP : Hol P A) (ha : WideZ A) : Hol (c.pack P g) A :=
  hg.pair ((hol_pi_iff.mpr (c.hol_der hg hP ha)).pair
    (hol_pi_iff.mpr fun i => hol_pi_iff.mpr fun j =>
      c.hol_der (c.hol_der hg hP ha j) hP ha i))

theorem holAt_pack {p : Place} {g : Place → KM} (hg : HolAt g p)
    (hP : HolAt P p) : HolAt (c.pack P g) p :=
  hg.pair ((holAt_pi_iff.mpr (c.holAt_der hg hP)).pair
    (holAt_pi_iff.mpr fun i => holAt_pi_iff.mpr fun j =>
      c.holAt_der (c.holAt_der hg hP j) hP i))

end Chance

namespace Chirp
open Filter
variable [ElemTheory] (χ : Chirp) (c : Chance) (s : K)
  {z : Cyl} {f : Place → V}
omit [Request] [Design] [Forecast] in
theorem holAt_factor (hs : HolAt χ.space z.2.2.2) :
    HolAt (fun w => KC.phase (χ.arg s w)) z :=
  (show HolAt KC.phase (χ.arg s z) by
    unfold HolAt; exact ⟨0, hol_phase _⟩).comp (χ.holAt_arg s hs)

omit [Request] [Design] [Forecast] in
theorem holAt_wave (hs : HolAt χ.space z.2.2.2) (hf : HolAt f z.2.2) :
    HolAt (χ.wave s f) z :=
  (χ.holAt_factor s hs).smul' (hf.comp (x := z) (f := fun w => w.2.2) HolAt.id.snd.snd)

theorem dx_wave (hs : HolAt χ.space z.2.2.2) (hf : HolAt f z.2.2) (i : Fin 4) :
    dx c i (χ.wave s f) z = χ.wave s (c.der (c.momentum χ) i f) z := by
  unfold dx wave
  have ha := ((χ.holAt_arg s hs).hasDifZ (step c i)).phase.difZ
  have hd := dx_place c i f z
  have hp := χ.dx_arg c s hs i
  unfold dx at hd hp
  rw [(χ.holAt_factor s hs).difZ_smul' (hf.comp (x := z) (f := fun w => w.2.2) HolAt.id.snd.snd),
    ha, hd, hp, mul_assoc, mul_smul, add_comm, ← smul_add]
  rfl

theorem jet_wave {g : Place → KM} (hs : HolAt χ.space z.2.2.2) (hg : HolAt g z.2.2) :
    c.jet (χ.wave s g) z = χ.wave s (c.pack (c.momentum χ) g) z := by
  have hd (j : Fin 4) :
      dx c j (χ.wave s g) =ᶠ[nhdsZ z] χ.wave s (c.der (c.momentum χ) j g) := by
    have hp := (LimZ.id (x := z)).snd.snd
    filter_upwards [hp.snd.tendsto.eventually hs.eventually,
      hp.tendsto.eventually hg.eventually] with w hw hgw
    exact χ.dx_wave c s hw hgw j
  refine Prod.ext rfl (Prod.ext (funext fun i => χ.dx_wave c s hs hg i)
    (funext fun i => funext fun j => ?_))
  exact (difZ_congr (hd j) _).trans (χ.dx_wave c s hs
    (c.holAt_der hg (χ.holAt_momentum c hs) j) i)

end Chirp
end

/-! ## Local linearity -/

namespace Chance
open Filter
variable (c : Chance)
variable {P P' : Covector} {p : Place}

section
variable {V : Type} [AddCommGroup V] [Module K V] [Prices V] [Arcs V] [Cart V]
  [Module KC V] {f g : Place → V}

theorem der_congr (e : f =ᶠ[nhdsZ p] g) (ep : P p = P' p) (i : Fin 4) :
    c.der P i f p = c.der P' i g p := by
  unfold der dp
  rw [ep, eq_of_eventuallyEq_nhdsZ e, difZ_congr e]

@[simp] theorem der_zero (i : Fin 4) : c.der P i (fun _ => (0 : V)) = fun _ => 0 := by
  funext p; simp [der, dp]

variable [ArcTheory]

theorem der_add (hf : HolAt f p) (hg : HolAt g p) (i : Fin 4) :
    c.der P i (fun x => f x + g x) p = c.der P i f p + c.der P i g p := by
  unfold der dp
  rw [hf.difZ_add hg, smul_add, add_add_add_comm]

theorem der_const_smul [IsScalarTower K KC V] [SMulCommClass K KC V]
    (hf : HolAt f p) (b : KC) (i : Fin 4) :
    c.der P i (fun x => b • f x) p = b • c.der P i f p := by
  unfold der dp
  rw [(HolAt.const b).difZ_smul' hf, smul_comm _ b, smul_add]
  simp

end

section
variable {f g : Place → KM}

theorem pack_congr (e : f =ᶠ[nhdsZ p] g) (ep : P =ᶠ[nhdsZ p] P') :
    c.pack P f p = c.pack P' g p := by
  have h := eq_of_eventuallyEq_nhdsZ ep
  refine Prod.ext (eq_of_eventuallyEq_nhdsZ e) (Prod.ext (funext (c.der_congr e h))
    (funext fun i => funext fun j => c.der_congr ?_ h i))
  filter_upwards [eventually_eventually_nhdsZ e, ep] with w hw hp
  exact c.der_congr hw hp j

@[simp] theorem pack_zero : c.pack P (fun _ => 0) p = 0 := by
  simp only [pack, der_zero]; rfl

variable [ArcTheory]

theorem pack_add (hf : HolAt f p) (hg : HolAt g p) (hP : HolAt P p) :
    c.pack P (fun x => f x + g x) p = c.pack P f p + c.pack P g p := by
  refine Prod.ext rfl (Prod.ext (funext (c.der_add hf hg))
    (funext fun i => funext fun j => (c.der_congr ?_ rfl i).trans
      (c.der_add (c.holAt_der hf hP j) (c.holAt_der hg hP j) i)))
  filter_upwards [hf.eventually, hg.eventually] with w hw hw'
  exact c.der_add hw hw' j

theorem pack_const_smul (hf : HolAt f p) (hP : HolAt P p) (b : KC) :
    c.pack P (fun x => b • f x) p = b • c.pack P f p := by
  refine Prod.ext rfl (Prod.ext (funext (c.der_const_smul hf b))
    (funext fun i => funext fun j => (c.der_congr ?_ rfl i).trans
      (c.der_const_smul (c.holAt_der hf hP j) b i)))
  filter_upwards [hf.eventually] with w hw
  exact c.der_const_smul hw b j

theorem pack_sum {ι : Type*} (t : Finset ι) (F : ι → Place → KM)
    (hf : ∀ i ∈ t, HolAt (F i) p) (hP : HolAt P p) :
    c.pack P (fun x => ∑ i ∈ t, F i x) p = ∑ i ∈ t, c.pack P (F i) p := by
  classical
  induction t using Finset.induction with
  | empty => simp
  | insert i t hi ih =>
      have hi' := hf i (Finset.mem_insert_self ..)
      have ht j (hj : j ∈ t) := hf j (Finset.mem_insert_of_mem hj)
      simp only [Finset.sum_insert hi]
      rw [c.pack_add hi' (HolAt.sum (f := fun x j => F j x) ht) hP, ih ht]

end

section
variable {z : Cyl} {f g : Cyl → KM}

theorem jet_congr (e : f =ᶠ[nhdsZ z] g) : c.jet f z = c.jet g z := by
  refine Prod.ext (eq_of_eventuallyEq_nhdsZ e)
    (Prod.ext (funext fun _ => difZ_congr e _)
      (funext fun i => funext fun j => difZ_congr ?_ _))
  filter_upwards [eventually_eventually_nhdsZ e] with w hw
  exact difZ_congr hw _

@[simp] theorem jet_const (g : KM) : c.jet (fun _ => g) z = (g, 0, 0) := by
  have h (i : Fin 4) : dx c i (fun _ => g) = fun _ => 0 := funext fun _ => difZ_const ..
  simp only [jet, h]
  simp only [dx, difZ_const]
  rfl

variable [ArcTheory]

theorem jet_add (hf : HolAt f z) (hg : HolAt g z) :
    c.jet (fun x => f x + g x) z = c.jet f z + c.jet g z := by
  refine Prod.ext rfl (Prod.ext (funext fun _ => hf.difZ_add hg _)
    (funext fun i => funext fun j => (difZ_congr ?_ _).trans
      ((hf.holAt_difZ_const _).difZ_add (hg.holAt_difZ_const _) _)))
  filter_upwards [hf.eventually, hg.eventually] with w hw hw'
  exact hw.difZ_add hw' _

theorem jet_const_smul (hf : HolAt f z) (b : KC) :
    c.jet (fun x => b • f x) z = b • c.jet f z := by
  have d {h : Cyl → KM} {w} (hh : HolAt h w) v :
      difZ (fun x => b • h x) w v = b • difZ h w v := by
    rw [(HolAt.const b).difZ_smul' hh]; simp
  refine Prod.ext rfl (Prod.ext (funext fun _ => d hf _)
    (funext fun i => funext fun j => (difZ_congr ?_ _).trans
      (d (hf.holAt_difZ_const _) _)))
  filter_upwards [hf.eventually] with w hw
  exact d hw _

theorem jet_sum {ι : Type*} (t : Finset ι) (F : ι → Cyl → KM)
    (hf : ∀ i ∈ t, HolAt (F i) z) :
    c.jet (fun x => ∑ i ∈ t, F i x) z = ∑ i ∈ t, c.jet (F i) z := by
  classical
  induction t using Finset.induction with
  | empty => simp
  | insert i t hi ih =>
      have hi' := hf i (Finset.mem_insert_self ..)
      have ht j (hj : j ∈ t) := hf j (Finset.mem_insert_of_mem hj)
      simp only [Finset.sum_insert hi]
      rw [c.jet_add hi' (HolAt.sum (f := fun x j => F j x) ht), ih ht]

end
end Chance

/-! ## Change of modulation -/

namespace Chance
open Filter
variable [ArcTheory] [ElemTheory] (c : Chance)
  {P P' : Covector} {p : Place} {σ : Place → K}

theorem der_phase {V : Type} [AddCommGroup V] [Module K V] [Prices V] [Arcs V] [Cart V]
    [Module KC V] [IsScalarTower K KC V] [SMulCommClass K KC V]
    {f : Place → V} (hf : HolAt f p) (hs : HolAt σ p) (i : Fin 4)
    (hd : P p i = P' p i + c.dp i σ p) :
    c.der P' i (fun x => KC.phase (σ x) • f x) p = KC.phase (σ p) • c.der P i f p := by
  have hp : HolAt KC.phase (σ p) := by
    unfold HolAt; exact ⟨0, hol_phase _⟩
  unfold der
  rw [hd]
  unfold dp
  rw [(hp.comp hs).difZ_smul' hf, (hs.hasDifZ _).phase.difZ]
  rw [mul_assoc, mul_smul, smul_comm (KC.I * (P' p i : KC)), ← smul_add, ← smul_add]
  rw [KC.ofK_add, mul_add, add_smul]
  congr 1
  abel

/-- Change of modulation for the entire amplitude jet. -/
theorem pack_phase {f : Place → KM} (hf : HolAt f p) (hP : HolAt P p) (hs : HolAt σ p)
    (hd : ∀ᶠ y in nhdsZ p, ∀ i, P y i = P' y i + c.dp i σ y) :
    c.pack P' (fun x => KC.phase (σ x) • f x) p = KC.phase (σ p) • c.pack P f p := by
  have hp := of_eventually_nhdsZ hd
  refine Prod.ext rfl (Prod.ext (funext fun i => c.der_phase hf hs i (hp i))
    (funext fun i => funext fun j => (c.der_congr ?_ rfl i).trans
      (c.der_phase (c.holAt_der hf hP j) hs i (hp i))))
  filter_upwards [hf.eventually, hs.eventually, hd] with y hy hys hyd
  exact c.der_phase hy hys j (hyd j)

end Chance

/-! ## Expansion of the quadratic symbol -/

namespace Chance
variable (c : Chance) {P : Covector} {p : Place}

/-- Splitting the second-order slot by powers of momentum. -/
theorem pack_dd [ArcTheory] {f : Place → KM} (hf : HolAt f p) (hP : HolAt P p)
    (i j : Fin 4) :
    (c.pack P f p).2.2 i j =
      c.dp i (c.dp j f) p +
      KC.I • ((P p i : KC) • c.dp j f p + (P p j : KC) • c.dp i f p +
        KC.ofK (c.dp i (fun x => P x j) p) • f p) -
      (P p i : KC) • (P p j : KC) • f p := by
  change c.der P i (fun x => c.dp j f x + (KC.I * (P x j : KC)) • f x) p = _
  unfold der dp
  have h : HolAt (fun x => (P x j : KC)) p := (hP.apply j).linear (Algebra.linearMap K KC)
  have hm := (HolAt.const KC.I).mul h
  have hd : difZ (fun x => (P x j : KC)) p (c.velocity i) =
      KC.ofK (difZ (fun x => P x j) p (c.velocity i)) :=
    (hP.apply j).difZ_linear (Algebra.linearMap K KC) _
  rw [(hf.holAt_difZ_const _).difZ_add (hm.smul' hf), hm.difZ_smul' hf,
    (HolAt.const KC.I).difZ_mul h, hd]
  simp only [difZ_const, zero_mul, zero_add, smul_add, mul_smul]
  rw [smul_comm (P p i : KC) KC.I, ← mul_smul KC.I KC.I, KC.I_mul_I, neg_one_smul]
  abel

/-! ## Translations -/

section
variable {V : Type} [AddCommGroup V] [Module K V] [Prices V] [Arcs V] [Cart V]

theorem dp_shift (i : Fin 4) (f : Place → V) (p q : Place) :
    c.dp i f (p + q) = c.dp i (fun x => f (x + q)) p := by
  unfold dp
  apply difZ_congr_line
  filter_upwards with t
  rw [add_right_comm p]

theorem dp_period {q : Place} {f : Place → V} (e : ∀ x, f (x + q) = f x) (i : Fin 4) (x) :
    c.dp i f (x + q) = c.dp i f x := by rw [dp_shift, funext e]

theorem der_shift [Module KC V] (i : Fin 4) (f : Place → V) (p q : Place) :
    c.der P i f (p + q) = c.der (fun x => P (x + q)) i (fun x => f (x + q)) p := by
  unfold der
  rw [dp_shift]

end

theorem pack_shift (f : Place → KM) (p q : Place) :
    c.pack P f (p + q) = c.pack (fun x => P (x + q)) (fun x => f (x + q)) p := by
  simp only [pack, der_shift]

end Chance

/-! ## Conjugation -/

omit [Request] [Design] [Forecast] in
private theorem difZ_invol {V X : Type}
    [AddCommGroup V] [Module K V] [Prices V] [Arcs V] [Cart V] [Add X] [SMul K X]
    (L : V →ₗ[K] V) (hi : ∀ y, L (L y) = y) (f : X → V) (x v : X) :
    difZ (fun y => L (f y)) x v = L (difZ f x v) := by
  by_cases h : ∃ b, HasDifZ f x v b
  · obtain ⟨b,hb⟩ := h
    rw [hb.difZ, (hb.linear L).difZ]
  · have h' : ¬ ∃ b, HasDifZ (fun y => L (f y)) x v b := by
      rintro ⟨b,hb⟩
      exact h ⟨L b, by simpa only [hi] using hb.linear L⟩
    simp only [difZ, dite_eq_right h, dite_eq_right h']

open scoped ComplexConjugate

namespace Chance

@[no_expose] private def starEntries : KM →ₗ[K] KM where
  toFun g := g.map conj
  map_add' _ _ := by ext1; simp
  map_smul' b g := by
    ext1 i j
    change conj (b • g i j) = b • conj (g i j)
    rw [Algebra.smul_def, Algebra.smul_def]
    change conj ((b : KC) * g i j) = _
    rw [map_mul, KC.conj_ofK]
    rfl
omit [Request] [Design] [Forecast] in
theorem difZ_conj {X : Type} [Add X] [SMul K X] (f : X → KM) (x v : X) :
    difZ (fun y => (f y).map conj) x v = (difZ f x v).map conj :=
  difZ_invol starEntries (fun _ => by ext1; simp [starEntries]) f x v

variable (c : Chance) (P : Covector)

theorem der_conj (i : Fin 4) (f : Place → KM) :
    c.der (-P) i (fun x => (f x).map conj) = fun x => (c.der P i f x).map conj := by
  funext x
  unfold der dp
  rw [difZ_conj]
  ext1
  simp

end Chance

/-! ## Derivative costs -/

namespace Spool

omit [Request] [Design] [Forecast] in
theorem price_difZ [ArcTheory] {A V : Type}
    [AddCommGroup A] [Module K A] [Prices A] [Arcs A] [Cart A]
    [AddCommGroup V] [Module K V] [Prices V] [Arcs V] [Cart V]
    {S : Set A} {f : A → V} {r fee : ℝ} {x v : A}
    (hf : Hol f S) (hp : ∀ y ∈ S, Price r (f y))
    (hv : ∀ t : K, High fee t → x + t • v ∈ S) :
    Price (r - fee) (difZ f x v) := by
  rw [sub_eq_add_neg]
  apply hf.price_difZ_scaled hp
  intro t ht
  rw [neg_neg, ← mul_smul]
  apply hv
  exact (High.mul_price (p := 0) ht (.mon fee)).mono (zero_add _).symm.le

end Spool

namespace Chance
variable [ArcTheory] (c : Chance) {A : Set Place} {r fee : ℝ} {P : Covector} {p : Place}

theorem price_der {V : Type} [AddCommGroup V] [Module K V] [Prices V] [Arcs V] [Cart V]
    [Module KC V] [PriceSMul KC V] {f : Place → V}
    (hf : Hol f A) (hr : ∀ x ∈ A, Price r (f x)) (hp : p ∈ A)
    (hP : Price (-fee) (P p)) (i : Fin 4)
    (hv : ∀ t : K, High fee t → p + t • c.velocity i ∈ A) :
    Price (r - fee) (c.der P i f p) :=
  (price_difZ hf hr hv).add (((Price.I.mul (hP.apply i).ofK).smul (hr p hp)).mono
    (by rw [zero_add, add_comm, ← sub_eq_add_neg]))

theorem count_pack {f : Place → KM}
    (ha : WideZ A) (hf : Hol f A) (hP : Hol P A)
    (hr : ∀ x ∈ A, Price r (f x)) (hfP : ∀ x ∈ A, Price (-fee) (P x))
    (hv : ∀ x ∈ A, ∀ (i : Fin 4) (t : K), High fee t → x + t • c.velocity i ∈ A)
    (hp : p ∈ A) : Bare.Count fee r (c.pack P f p) := by
  have h i x hx := c.price_der hf hr hx (hfP x hx) i (hv x hx i)
  refine ⟨hr _ hp, price_pi_iff.mpr (fun i => h i p hp),
    price_pi_iff.mpr (fun i => price_pi_iff.mpr fun j => ?_)⟩
  rw [two_mul, ← sub_sub]
  exact c.price_der (c.hol_der hf hP ha j) (h j) hp (hfP p hp) i (hv p hp i)

theorem count_jet {f : Cyl → KM} {S : Set Cyl} {z : Cyl}
    (hs : WideZ S) (hf : Hol f S) (hr : ∀ w ∈ S, Price r (f w))
    (hv : ∀ w ∈ S, ∀ (i : Fin 4) (t : K), High fee t → w + t • step c i ∈ S)
    (hz : z ∈ S) : Bare.Count fee r (c.jet f z) := by
  have h i w hw := price_difZ hf hr (hv w hw i)
  refine ⟨hr _ hz, price_pi_iff.mpr (fun i => h i z hz),
    price_pi_iff.mpr (fun i => price_pi_iff.mpr fun j => ?_)⟩
  rw [two_mul, ← sub_sub]
  exact price_difZ (hf.hol_difZ_const hs _) (h j) (hv z hz i)

end Chance

/-! ## Adding phases -/

namespace Register.Label
open J
variable {r : Register}

omit [Request] [Design] [Forecast] [Zoom] in
private theorem from_gens {A : Type} (w : Word A) (H : AddSubgroup (Word A))
    (h : ∀ a, w a ≠ 0 → Word.one a ∈ H) : w ∈ H := by
  simpa only [Word.dot_one] using
    (show w.dot Word.one ∈ H from
      H.sum_mem fun a ha => H.zsmul_mem (h a (Finsupp.mem_support_iff.mp ha)) _)

omit [Request] [Design] [Forecast] in
/-- Check an additive predicate on the generators in the support of a label. -/
theorem supported_induction (ℓ : r.Label) (P : r.Label → Prop)
    (zero : P 0)
    (add : ∀ ℓ ℓ', P ℓ → P ℓ' → P (ℓ + ℓ'))
    (neg : ∀ ℓ, P ℓ → P (-ℓ))
    (beam : ∀ l, ℓ.D l ≠ 0 → P (.beam l 1))
    (note : ∀ i, ℓ.E i ≠ 0 → P (.note i 1))
    (primary : ∀ j, ℓ.G j ≠ 0 → P (.primary j 1)) :
    P ℓ := by
  let H : AddSubgroup r.Label := { carrier := {x | P x}, zero_mem' := zero,
                                    add_mem' := add _ _, neg_mem' := neg _ }
  let d : Word r.Leaf →+ r.Label := AddMonoidHom.mk' (fun w => .mk w 0 0)
    (fun _ _ => by ext <;> simp)
  let e : Word r.Carrier →+ r.Label := AddMonoidHom.mk' (fun w => .mk 0 w 0)
    (fun _ _ => by ext <;> simp)
  let g : Word r.Glider →+ r.Label := AddMonoidHom.mk' (fun w => .mk 0 0 w)
    (fun _ _ => by ext <;> simp)
  rw [show ℓ = mk ℓ.D 0 0 + mk 0 ℓ.E 0 + mk 0 0 ℓ.G by ext <;> simp]
  exact add _ _ (add _ _ (from_gens _ (H.comap d) beam) (from_gens _ (H.comap e) note))
    (from_gens _ (H.comap g) primary)

end Register.Label

namespace Road
variable (R : Road) (ℓ ℓ' : R.r.Label)

theorem space_beam_one (l : R.r.Leaf) : R.space (.beam l 1) = (R.d l).space := by
  funext x; simp

theorem space_note_one (i : R.r.Carrier) : R.space (.note i 1) = (R.e i).space := by
  funext x; simp

theorem space_primary_one (j : R.r.Glider) : R.space (.primary j 1) = (R.g j).space := by
  funext x; simp

theorem chirp_beam_one (l : R.r.Leaf) : R.chirp (.beam l 1) = R.d l := by
  simp [chirp, space_beam_one]

theorem chirp_note_one (i : R.r.Carrier) : R.chirp (.note i 1) = (R.e i).chirp := by
  simp [chirp, space_note_one, Front.chirp]

theorem chirp_primary_one (j : R.r.Glider) : R.chirp (.primary j 1) = R.g j := by
  simp [chirp, space_primary_one]

theorem hol_space {S : Set Pair}
    (d : ∀ l, ℓ.D l ≠ 0 → Hol (R.d l).space S)
    (e : ∀ i, ℓ.E i ≠ 0 → Hol (R.e i).space S)
    (g : ∀ j, ℓ.G j ≠ 0 → Hol (R.g j).space S) :
    Hol (R.space ℓ) S := by
  refine ℓ.supported_induction (fun s => Hol (R.space s) S) ?_ ?_ ?_ ?_ ?_ ?_
  · rw [funext R.space_zero]; exact .const _
  · intro a b ha hb; rw [funext (R.space_add a b)]; exact ha.add hb
  · intro a ha; rw [funext (R.space_neg a)]; exact ha.neg
  · intro l hl; rw [R.space_beam_one]; exact d l hl
  · intro i hi; rw [R.space_note_one]; exact e i hi
  · intro j hj; rw [R.space_primary_one]; exact g j hj

theorem momentum_add [ArcTheory] {p : Place}
    (h : HolAt (R.space ℓ) p.2) (h' : HolAt (R.space ℓ') p.2) :
    R.momentum (ℓ + ℓ') p = R.momentum ℓ p + R.momentum ℓ' p := by
  simp only [momentum, Chance.momentum, Chirp.tempo, tone_add, chirp,
    freq_add, funext (R.space_add ℓ ℓ'), h.difZ_add h', add_mul, add_div]
  funext i; fin_cases i <;> rfl

@[simp] theorem momentum_zero : R.momentum 0 = 0 := by
  funext p
  simp only [momentum, Chance.momentum, Chirp.tempo, tone_zero, chirp, freq_zero,
    funext R.space_zero, difZ_const, zero_mul, zero_div]
  funext i; fin_cases i <;> rfl

@[simp] theorem momentum_neg : R.momentum (-ℓ) = -R.momentum ℓ := by
  funext p
  have hd v : difZ (fun x => -R.space ℓ x) p.2 v = -difZ (R.space ℓ) p.2 v :=
    difZ_invol (-LinearMap.id) (by intro; simp) ..
  simp only [Pi.neg_apply, momentum, Chance.momentum, Chirp.tempo, tone_neg, chirp, freq_neg,
    funext (R.space_neg ℓ), hd, neg_mul, neg_div]
  funext i; fin_cases i <;> rfl

/-- Total momentum as the linear sum of the individual momenta. -/
theorem momentum_eq_read [ArcTheory] (p : Place)
    (d : ∀ l, ℓ.D l ≠ 0 → HolAt (R.d l).space p.2)
    (e : ∀ i, ℓ.E i ≠ 0 → HolAt (R.e i).space p.2)
    (g : ∀ j, ℓ.G j ≠ 0 → HolAt (R.g j).space p.2) :
    R.momentum ℓ p = (R.ofChirp (fun χ => R.c.momentum χ p)).read ℓ := by
  refine (ℓ.supported_induction (fun s => HolAt (R.space s) p.2 ∧
    R.momentum s p = (R.ofChirp _).read s) ?_ ?_ ?_ ?_ ?_ ?_).2
  · refine ⟨?_, by simp⟩
    rw [funext R.space_zero]; exact .const _
  · rintro a b ⟨ha, ea⟩ ⟨hb, eb⟩
    rw [funext (R.space_add a b), R.momentum_add a b ha hb, ea, eb, Score.read_add]
    exact ⟨ha.add hb, rfl⟩
  · rintro a ⟨ha, ea⟩
    rw [funext (R.space_neg a), momentum_neg, Pi.neg_apply, ea, Score.read_neg]
    exact ⟨ha.neg, rfl⟩
  · intro l hl
    rw [R.space_beam_one, momentum, chirp_beam_one, Score.read_beam, one_smul]
    exact ⟨d _ hl, rfl⟩
  · intro i hi
    rw [R.space_note_one, momentum, chirp_note_one, Score.read_note, one_smul]
    exact ⟨e _ hi, rfl⟩
  · intro j hj
    rw [R.space_primary_one, momentum, chirp_primary_one, Score.read_primary, one_smul]
    exact ⟨g _ hj, rfl⟩

theorem arg_def (z : Cyl) :
    R.arg ℓ z = R.tone ℓ * z.2.2.1.1 + R.freq ℓ * z.2.1 + R.space ℓ z.2.2.2 + R.stamp ℓ * z.1 :=
  rfl

theorem arg_eval (θ : K) (a : KV 3) (u : KV 4) :
    R.arg ℓ (eval R.c θ a u) = R.phase ℓ a u + R.stamp ℓ * θ := by
  rw [arg, Chirp.arg_eval, chirp_phase]

theorem stage_def {V : Type} [SMul KC V] (f : Place → V) (z : Cyl) :
    R.stage ℓ f z = KC.phase (R.arg ℓ z) • f z.2.2 := rfl

theorem jet_stage [ArcTheory] [ElemTheory] {z : Cyl} {g : Place → KM}
    (hs : HolAt (R.space ℓ) z.2.2.2) (hg : HolAt g z.2.2) :
    R.c.jet (R.stage ℓ g) z = R.stage ℓ (R.c.pack (R.momentum ℓ) g) z :=
  (R.chirp ℓ).jet_wave R.c _ hs hg

theorem spin_zero (z : Cyl) : R.spin z 0 = z := by simp [spin]

theorem spin_add (z : Cyl) (s t : Pair) :
    R.spin z (s + t) = R.spin (R.spin z s) t := by simp [spin, mul_add, add_assoc]

namespace Keyed
variable {R} (h : R.Keyed)
include h

theorem arg_zero (z : Cyl) : R.arg 0 z = 0 := by
  simp [arg_def, stamp, hash, h.key.hash_zero]

variable (n m : R.r.Label)

theorem arg_add (z : Cyl) : R.arg (n + m) z = R.arg n z + R.arg m z := by
  simp only [arg_def, tone_add, freq_add, space_add, stamp, h.hash_add]
  ring

theorem arg_neg (z : Cyl) : R.arg (-n) z = -R.arg n z := by
  apply eq_neg_of_add_eq_zero_left
  rw [← h.arg_add, neg_add_cancel, h.arg_zero]

theorem stamp_period : R.stamp n * R.key.period = 2 * K.pi * R.hash n :=
  div_mul_cancel₀ _ (lt_of_lt_of_le zero_lt_one h.key.period).ne'

theorem arg_spin (z : Cyl) (s : Pair) :
    R.arg n (R.spin z s) = R.arg n z + 2 * K.pi * pairZ (R.pairFreq n) s := by
  simp only [arg_def, spin, pairZ_prod, pairFreq]
  rw [mul_add (R.stamp n), ← mul_assoc _ _ s.2, h.stamp_period]
  simp
  ring

theorem stage_spin {V : Type} [MulAction KC V] (f : Place → V) (z : Cyl) (s : Pair) :
    R.stage n f (R.spin z s) = waveZ (R.pairFreq n) s • R.stage n f z := by
  rw [stage_def, h.arg_spin, KC.phase_add, mul_comm, mul_smul]
  rfl

theorem exists_spin (z : Cyl) : ∃ s, R.spin (origin z.2.2) s = z := by
  have he := (lt_of_lt_of_le zero_lt_one h.key.period).ne'
  have he' := (mul_pos zero_lt_two K.pi_pos).ne'
  refine ⟨(z.2.1 / (2 * K.pi), z.1 / R.key.period), ?_⟩
  simp [spin, origin, mul_div_cancel₀ _ he, mul_div_cancel₀ _ he']

end Keyed
end Road

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.F
