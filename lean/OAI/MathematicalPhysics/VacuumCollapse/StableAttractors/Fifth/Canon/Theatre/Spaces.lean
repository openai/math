module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.FifthCanonEngineDefs
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.FifthCanonRay
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fifth.Canon.ForceDefs
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.FifthCanonSpectrum
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.FifthNilReckon
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.FifthNilLiftAPI
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.FifthPlotUniform
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ER.WaveEinsteinAlgebraAPI
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ladder.EpochPrice
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Accelerate
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcDominance
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Scale.FifthPlotCap
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.FifthPlotExtras
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcPowerComplete
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# Scenes: slow algebras with plots

Analytic interface to the force engine.

To obtain all plot estimates simultaneously (an external condition on
a single internal output), we run the algebraic construction over a
ring *of families*, not at a single point. It consists of fields on the
print patch depending on the input calculations, plotted under certain
changes of input and obeying uniform all-order slow symbol estimates.
We identify fields modulo negligible errors, or equivalently as tables
of asymptotic jets.

This is a complete space under the filtration by power prices
(`complete`). For this and many other arguments we exploit the
thickness of World. Indeed our symbol rate d is not below the
reciprocal-radius exponent there. Thus, given initial slope-d
symbol control throughout World, improvement of price or even
equality on all values gives the corresponding jet conclusion
for free (`pay_of_read`, `value_ext`).

We also build the nominal phase geometry and base sheets in this
algebra, and set up their relation to physical jets.
-/

@[expose] public section
noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fifth.Canon

set_option autoImplicit false

open scoped Accelerate Reckon.DualCache
set_option synthInstance.maxSize 512

open ER Scale
open Ring (inverse)
open Ep (K)

namespace Theatre

/--
Two settings for the print calculation, the second refining the
first. The data and bounds we want are different, but we want the
same constructions (space of plotted fields, rig, nominal solutions)
in both. Keep this distinction at type level: this lets us build on
the common theory in the lit case without case analyses.
-/
inductive Play
  | dim (h : ℝ)
  | lit

/-- Nominal single-amplitude budget. -/
def Play.h : Play → ℝ
  | .dim h => h
  | .lit => 0.006

def Extras : Play → Type
  | .dim _ => Base
  | .lit => Burst × Window

/-- One input, to which fields in our algebra may be applied.
Internal data; admissibility conditions below. -/
structure Packet (play : Play) where
  p : Polar
  u : Burst
  extras : Extras play

/-- Reference base. Actual base is `k.u.b`. They coincide in the lit setting. -/
def Packet.n : {play : Play} → Packet play → Base
  | .dim _, k => k.extras
  | .lit, k => k.u.b

def Packet.v (k : Packet .lit) : Burst := k.extras.1
def Packet.w (k : Packet .lit) : Window := k.extras.2

end Theatre

variable [Epoch] {play : Theatre.Play}

/-- Setting of the calculation. Here we also impose our standing
price-hierarchy assumptions (`Ladder`). -/
structure Theatre [Ladder] (play : Theatre.Play) where
  e : ℝ
  d : ℝ
  speeds : Speeds e d

variable [Ladder]

namespace Theatre
open scoped Dominance Price Reckon

section Scalars
variable {T : Theatre play}

/-! ## Inputs -/

def Adm : {s : Play} → Theatre s → ℋ (Packet s) → Prop
  | .dim h, T, k => Valid T.e T.d k.n k.p k.u h
  | .lit, T, k => Lit T.e T.d k.p k.u k.v k.w

structure Sample (T : Theatre play) where
  k : ℋ (Packet play)
  adm : T.Adm k

def MoveHelp (m : PlotKind) : {s : Play} → ℋ (ℝ → Packet s) → Prop
  | .dim _, _ => True
  | .lit, path =>
      Burst.Path m (fun t => (path t).p) (fun t => (path t).v) ∧
      ∀ t : ℋ ℝ, K.PlotDom m t → Ev ((path t).w = (path 1).w)

/-- Paths along which we need plots. The reference base and both eyes are
fixed. In the lit setting, also fixed are the varied base and the window. -/
structure Move (T : Theatre play) where
  m : PlotKind
  path : ℋ (ℝ → Packet play)
  adm : ∀ t : ℋ ℝ, K.PlotDom m t → T.Adm (path t)
  polar : Polar.Path m (fun t => (path t).p)
  fixed (t : ℋ ℝ) (ht : K.PlotDom m t) : Ev ((path t).n = (path 1).n)
  base (x : ℋ (X 4)) (hx : World x) :
    K.Plot m (fun t => (path t).u.b.pack x)
  single (j : Slot) (x : ℋ (X 4)) (hx : World x) :
    K.Plot m (fun t => (path t).u.stripped (path t).p {j} x)
  help : MoveHelp m path

/-- An admissible sample and a world point — complete input to a field. -/
structure Point (T : Theatre play) extends Sample T where
  x : ℋ (X 4)
  hx : World x

def Move.sample (q : T.Move) (t : ℋ ℝ) (ht : K.PlotDom q.m t) : T.Sample :=
  ⟨_, q.adm t ht⟩

def Sample.pt (r : T.Sample) {x : ℋ (X 4)} (hx : World x) : T.Point :=
  ⟨r, x, hx⟩

def Move.pt (q : T.Move) (t : ℋ ℝ) (ht : K.PlotDom q.m t)
    {x : ℋ (X 4)} (hx : World x) : T.Point :=
  ⟨q.sample t ht, x, hx⟩

theorem Sample.valid (r : T.Sample) : Valid T.e T.d r.k.n r.k.p r.k.u play.h := by
  cases play with
  | dim => exact r.adm
  | lit => exact Lit.valid r.adm

theorem Sample.lit {T : Theatre .lit} (r : T.Sample) :
    Lit T.e T.d r.k.p r.k.u r.k.v r.k.w := r.adm

theorem prices (T : Theatre play) : Ep.l ≤ T.d ∧ 100*T.d ≤ T.e ∧ T.e ≤ Ep.p :=
  ⟨T.speeds.slow, T.speeds.gap, T.speeds.hi⟩

theorem width (T : Theatre play) : 0.8 * Ep.l ≤ T.d := by price [T.prices]

/-! ## Lifting -/

/-- Internal field format. Dependence on all packet data allowed. -/
abbrev Track (play : Play) (E : Type) := Packet play → X 4 → E

section
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

def Plots (T : Theatre play) (f : ℋ (Track play E)) : Prop :=
  ∀ (q : T.Move) (x : ℋ (X 4)), World x →
    K.Plot q.m (fun t => f (q.path t) x)

def Smooth (T : Theatre play) (a : ℝ) (f : ℋ (Track play E)) : Prop :=
  ∀ p : T.Point, K.Sym T.d a (f p.k) p.x

/-- Eligible fields (scalar or vector); uniform price across samples. -/
structure Mild (T : Theatre play) (a : ℝ) (f : ℋ (Track play E)) : Prop where
  regular : T.Smooth a f
  plot : T.Plots f

end

variable {f g : ℋ (Track play ℂ)} {a b : ℝ}

lemma Mild.jet (h : T.Mild a f) (p : T.Point) :
    K.HasJet p.x (f p.k) (K.jet p.x (f p.k)) := hasJet_sym (h.regular p)

lemma Mild.const {z : ℋ ℂ} (h : K.Bd a z) : T.Mild a (fun _ _ => z) :=
  ⟨fun _ => Gauge.Sym.kconst h, fun _ _ _ => .const h.modt⟩

lemma Mild.add (h : T.Mild a f) (k : T.Mild b g) :
    T.Mild (max a b) (fun v x => f v x + g v x) :=
  ⟨fun p => ((h.regular p).kmono (le_max_left ..)).add
      ((k.regular p).kmono (le_max_right ..)),
   fun q x hx => (h.plot q x hx).add (k.plot q x hx)⟩

lemma Mild.mul (h : T.Mild a f) (k : T.Mild b g) :
    T.Mild (a+b) (fun v x => f v x * g v x) :=
  ⟨fun p => (h.regular p).kmul (k.regular p),
   fun q x hx => (h.plot q x hx).mul (k.plot q x hx)⟩

/-- The slow field ring, represented by jets. -/
def al (T : Theatre play) : Subalgebra ℚ (T.Point → Germ) where
  carrier := {tab | ∃ (f : ℋ (Track play ℂ)) (a : ℝ),
    T.Mild a f ∧ ∀ p, K.HasJet p.x (f p.k) (tab p)}
  algebraMap_mem' c := ⟨fun _ _ => algebraMap ℚ ℂ c, 0, .const (by dominance), fun _ => .rat c⟩
  add_mem' := by
    rintro _ _ ⟨f, a, h, hx⟩ ⟨g, b, k, hy⟩
    exact ⟨_, _, h.add k, fun p => (hx p).add (hy p)⟩
  mul_mem' := by
    rintro _ _ ⟨f, a, h, hx⟩ ⟨g, b, k, hy⟩
    exact ⟨_, _, h.mul k, fun p => (hx p).mul (hy p)⟩

/-- Our slow algebra of lifted scalars. New type with its own instances;
in particular, no need to infer through the function algebra all the time. -/
def R (T : Theatre play) : Type := T.al

instance : CommRing T.R := inferInstanceAs (CommRing T.al)
instance : Algebra ℚ T.R := inferInstanceAs (Algebra ℚ T.al)

variable {u v : T.R}

def Point.ev (p : T.Point) : T.R →+* Germ :=
  (Pi.evalRingHom (fun _ => Germ) p).comp T.al.val.toRingHom

theorem ext (h : ∀ p : T.Point, p.ev u = p.ev v) : u = v :=
  Subtype.ext (funext h)

/-- Admit a mild field to the algebra. -/
def Mild.take (h : T.Mild a f) : T.R :=
  ⟨fun p => K.jet p.x (f p.k), f, a, h, h.jet⟩

/-- A representative, via jet equality. Plot property is automatic; prices
in the algebra translate to symbol estimates for *any* representative. -/
def Rep (u : T.R) (f : ℋ (Track play ℂ)) : Prop :=
  ∀ p : T.Point, K.HasJet p.x (f p.k) (p.ev u)

lemma Mild.rep (h : T.Mild a f) : Rep h.take f := h.jet

/-- Choose a representative and a rough price; `R.rep`, `R.mild`. -/
def R.field (u : T.R) : ℋ (Track play ℂ) := u.2.choose

def R.bill (u : T.R) : ℝ := u.2.choose_spec.choose

lemma R.mild (u : T.R) : T.Mild u.bill u.field := u.2.choose_spec.choose_spec.1
lemma R.rep (u : T.R) : Rep u u.field := u.2.choose_spec.choose_spec.2

abbrev Wjet (T : Theatre play) : Worth Germ := K.jetWorth T.d

/-- Prices at all specified points. -/
def cost (s : Set T.Point) : Worth T.R where
  pay a u := ∀ p ∈ s, T.Wjet.pay a (p.ev u)
  mono' h a p hp := (h p hp).mono a
  zero' p _ := by rw [RingHom.map_zero]; exact .zero
  add' h k p hp := by rw [RingHom.map_add]; exact (h p hp).add (k p hp)
  mul' h k p hp := by rw [RingHom.map_mul]; exact (h p hp).mul (k p hp)
  rat' c _ _ := T.Wjet.rat' c

/-- Global price. -/
def W (T : Theatre play) : Worth T.R := cost Set.univ

lemma at_pt (h : T.W.pay a u) (p : T.Point) : T.Wjet.pay a (p.ev u) := h p trivial

lemma restrict (h : T.W.pay a u) (s : Set T.Point) : (cost s).pay a u :=
  fun p _ => at_pt h p

lemma Rep.pay_iff (h : Rep u f) : T.W.pay a u ↔ T.Smooth a f :=
  ⟨fun k p => (h p).jBd_iff.mp (at_pt k p),
   fun k p _ => (h p).jBd_iff.mpr (k p)⟩

lemma field_smooth (h : T.W.pay a u) : T.Smooth a u.field :=
  u.rep.pay_iff.mp h

lemma Mild.pay (h : T.Mild a f) : T.W.pay a h.take :=
  h.rep.pay_iff.mpr h.regular

lemma priced (u : T.R) : ∃ a, T.W.pay a u :=
  ⟨_, u.rep.pay_iff.mpr u.mild.regular⟩

/-! ## Values and transfer -/

def Point.read (p : T.Point) : T.R →+* K.A ℂ :=
  Jet.eval₀ (S := ℚ) |>.toRingHom.comp p.ev

/-- Representation at one point, value only. So we can identify a field,
at first only in values, by following a calculation outside the algebra. -/
structure Val (p : T.Point) (u : T.R) (z : ℋ ℂ) : Prop where
  modt : K.Modt z
  asc : K.asc z = p.read u

variable {p : T.Point} {z w : ℋ ℂ}

theorem val_of_jet {f : ℋ (X 4 → ℂ)} (h : K.HasJet p.x f (p.ev u)) :
    Val p u (f p.x) := ⟨h.modt [], h.val⟩

lemma Rep.val (h : Rep u f) (p : T.Point) : Val p u (f p.k p.x) := val_of_jet (h p)

lemma R.val (u : T.R) (p : T.Point) : Val p u (u.field p.k p.x) := u.rep.val p

omit [Epoch] [Ladder] in
theorem map_inv_unit {A B : Type} [CommRing A] [CommRing B] (φ : A →+* B) {x : A} (h : IsUnit x) :
    φ (inverse x) = inverse (φ x) :=
  (h.map φ).mul_left_cancel (by rw [← RingHom.map_mul, Ring.mul_inverse_cancel x h,
    Ring.mul_inverse_cancel _ (h.map φ), RingHom.map_one])

namespace Val

lemma bd_iff (h : Val p u z) : A.Bd a (p.read u) ↔ K.Bd a z := h.asc ▸ asc_bd h.modt
lemma lo_iff (h : Val p u z) : A.Lo a (p.read u) ↔ K.Lo a z := h.asc ▸ asc_lo h.modt
lemma eq_iff (h : Val p u z) : p.read u = 0 ↔ K.Negl z := h.asc ▸ asc_eq_zero h.modt

lemma bd (h : Val p u z) (hu : T.Wjet.pay a (p.ev u)) : K.Bd a z :=
  h.bd_iff.mp (JBd.val hu)

lemma close (h : Val p u z) (k : Val p u w) : K.Negl (z - w) :=
  (asc_eq h.modt k.modt).mp (h.asc.trans k.asc.symm)

lemma same (h : Val p u z) (k : Val p v w) (e : K.Negl (z-w)) : p.read u = p.read v := by
  rw [← h.asc, ← k.asc]
  exact (asc_eq h.modt k.modt).mpr e

lemma read_eq {x y : ℋ ℝ} (h : Val p u (Complex.ofReal x)) (k : Val p v (Complex.ofReal y))
    (e : K.Negl (x-y)) : p.read u = p.read v :=
  h.same k (by simp only [← Complex.ofReal_sub]; dominance)

lemma read_zero {y : ℋ ℝ} (h : Val p u (Complex.ofReal y)) (e : K.Negl y) :
    p.read u = p.read 0 :=
  (h.eq_iff.mpr (by dominance)).trans (RingHom.map_zero p.read).symm

lemma congr (h : Val p u z) (e : Ev (z = w)) : Val p u w :=
  ⟨h.modt.congr e, (asc_congr e).symm.trans h.asc⟩

lemma zero : Val p 0 0 := ⟨Negl.zero.modt, by rw [RingHom.map_zero, asc_zero]⟩
lemma one : Val p 1 1 := ⟨(K.const_bd _).modt, by rw [RingHom.map_one, asc_one]⟩

lemma rat (q : ℚ) : Val p (algebraMap ℚ _ q) (algebraMap ℚ _ q) := by
  apply val_of_jet (f := fun _ => algebraMap ℚ _ q)
  exact .rat q

lemma add (h : Val p u z) (k : Val p v w) : Val p (u+v) (z+w) :=
  ⟨h.modt.add k.modt, by rw [RingHom.map_add, asc_add h.modt k.modt, h.asc, k.asc]⟩

lemma sub (h : Val p u z) (k : Val p v w) : Val p (u-v) (z-w) :=
  ⟨h.modt.sub k.modt, by rw [RingHom.map_sub, asc_sub h.modt k.modt, h.asc, k.asc]⟩

lemma neg (h : Val p u z) : Val p (-u) (-z) :=
  ⟨h.modt.neg, by rw [RingHom.map_neg, asc_neg h.modt, h.asc]⟩

lemma mul (h : Val p u z) (k : Val p v w) : Val p (u*v) (z*w) :=
  ⟨h.modt.mul k.modt, by rw [RingHom.map_mul, asc_mul h.modt k.modt, h.asc, k.asc]⟩

lemma inv (h : Val p u z) (hu : IsUnit u) : Val p (inverse u) z⁻¹ := by
  have hz : ¬ K.Negl z := fun a => (hu.map p.read).ne_zero (h.eq_iff.mpr a)
  obtain ⟨a, ha⟩ := not_negl_iff.mp hz
  exact ⟨ha.inv.modt, by
    rw [asc_inv h.modt hz, h.asc, map_inv_unit p.read hu, Ring.inverse_eq_inv]⟩

end Val

/-- Allow polynomial expressions (real values). -/
def Point.real (p : T.Point) : PolyRel Cur ℝ T.R where
  rel _ z u := Val p u (z ‹Cur›)
  zero _ := Val.zero.congr (Ev.all (by simp))
  rat q := (Val.rat q).congr (Ev.all (by simp))
  add a b := (a.add b).congr (Ev.all (by simp))
  mul a b := (a.mul b).congr (Ev.all (by simp))

omit [Epoch] [Ladder] in
lemma jet_separates (d : ℝ) : (K.jetWorth (ι := Fin 4) d).Separates := by
  intro x h
  ext w
  exact A.eq_zero.mpr fun a => by
    have := h (a-w.length*d) w
    rwa [sub_add_cancel] at this

theorem separates (T : Theatre play) : T.W.Separates :=
  fun _ h => ext fun p => (RingHom.map_zero p.ev).symm ▸ jet_separates _ _ fun a => at_pt (h a) p

namespace Rep
lemma mul (h : Rep u f) (k : Rep v g) : Rep (u*v) (fun s x => f s x * g s x) :=
  fun p => by rw [RingHom.map_mul]; exact (h p).mul (k p)
lemma add (h : Rep u f) (k : Rep v g) : Rep (u+v) (fun s x => f s x + g s x) :=
  fun p => by rw [RingHom.map_add]; exact (h p).add (k p)
lemma zero : Rep (0 : T.R) (fun _ _ => 0) := fun _ => by rw [RingHom.map_zero]; exact .zero

lemma congr (h : Rep u f) (k : ∀ p : T.Point, Ev (f p.k p.x = g p.k p.x)) :
    Rep u g :=
  fun p => (h p).congr (p.hx.nearby_mem (fun _ hy => (k (p.pt hy)).mono fun e => e.symm))

end Rep

/-! ## Price upgrades and completeness -/

/-- Upgrade from values to jets using even a rough initial estimate. -/
theorem pay_of_read (h : ∀ p : T.Point, A.Bd a (p.read u)) : T.W.pay a u := by
  apply u.rep.pay_iff.mpr
  intro p
  exact p.hx.renew T.width
    (fun _ hy => u.mild.regular (p.pt hy))
    (fun _ hy => (u.val (p.pt hy)).bd_iff.mp (h _))

theorem value_ext (h : ∀ p : T.Point, p.read u = p.read v) : u = v :=
  sub_eq_zero.mp <| T.separates _ fun _ => pay_of_read fun p => by
    rw [RingHom.map_sub, h, sub_self]; exact .zero

omit [Ladder] in
theorem jet_unique_world {d : ℝ} {f g : ℋ (X 4 → ℂ)}
    (hd : 0.8 * Ep.l ≤ d)
    (hf : ∀ x : ℋ (X 4), World x → K.Sym d a f x)
    (hg : ∀ x : ℋ (X 4), World x → K.Sym d b g x)
    (close : ∀ x : ℋ (X 4), World x → K.Negl (f x - g x))
    {x : ℋ (X 4)} (hx : World x) :
    K.jet x f = K.jet x g := by
  apply sub_eq_zero.mp
  apply jet_separates d
  intro c
  apply ((hasJet_sym (hf x hx)).sub (hasJet_sym (hg x hx))).jBd_iff.mpr
  exact hx.renew hd
    (fun y hy => ((hf y hy).kmono (le_max_left ..)).sub
      ((hg y hy).kmono (le_max_right ..)))
    (fun y hy => close y hy c)

/-- Transfer to jets by values on the print world of a given sample. -/
theorem Sample.jet {f : ℋ (X 4 → ℂ)} (r : T.Sample)
    (hf : ∀ x : ℋ (X 4), World x → K.Sym T.d a f x)
    (hv : ∀ (x : ℋ (X 4)) (hx : World x), Val (r.pt hx) u (f x))
    {x : ℋ (X 4)} (hx : World x) :
    K.HasJet x f ((r.pt hx).ev u) := by
  have e : K.jet x f = (r.pt hx).ev u :=
    (jet_unique_world T.width hf (g := u.field r.k) (fun _ hy => u.mild.regular (r.pt hy))
      (fun y hy => (hv y hy).close (u.val _)) hx).trans (u.rep (r.pt hx)).eq
  rw [← e]
  exact hasJet_sym (hf x hx)

lemma upgrade_rep {f : ℋ (Track play ℂ)} {u : T.R}
    (hf : T.Smooth a f) (hv : ∀ p : T.Point, Val p u (f p.k p.x)) : Rep u f := by
  rintro ⟨r, x, hx⟩
  change K.HasJet x (f r.k) ((r.pt hx).ev u)
  exact r.jet (fun _ hy => hf (r.pt hy)) (fun _ hy => hv (r.pt hy)) hx

lemma Rep.plot (h : Rep u f) : T.Plots f :=
  fun q x hx => (u.mild.plot q x hx).congr_negl
    (fun t ht => (u.val (q.pt t ht hx)).close (h.val _))

omit [Ladder] in
private lemma world_of_close {x y : ℋ (X 4)} (hx : World x)
    (h : K.Fine (0.8 * Ep.l) (y-x)) : World y := by
  unfold World; dominance only [hx.bd, h.bd]

/-- Given approximations that stabilize at the values, take an internal
limit by saturation and smoothness reconstruction. This produces a mild
field; the price estimates at the values are exactly what we need. -/
theorem complete (T : Theatre play) : T.W.Complete where
  separates := T.separates
  converge u a d hd step := by
    let r (n : ℕ) : ℝ := a-n*d
    have anti : Antitone r := fun _ _ h =>
      sub_le_sub_left (mul_le_mul_of_nonneg_right (by exact_mod_cast h) hd.le) _
    have small (b : ℝ) : ∃ n, r n ≤ b := by
      obtain ⟨n, hn⟩ := exists_nat_gt ((a-b)/d)
      exact ⟨n, sub_le_comm.mp ((div_lt_iff₀ hd).mp hn).le⟩
    have uniform : ∃ c, ∀ n, T.Smooth c (u n).field := by
      obtain ⟨b, h⟩ := priced (u 0)
      refine ⟨max b (r 0), fun n => field_smooth ?_⟩
      induction n with
      | zero => exact h.mono (le_max_left ..)
      | succ n ih =>
        have := ((step n).mono ((anti (Nat.zero_le n)).trans (le_max_right b _))).add ih
        rwa [sub_add_cancel] at this
    obtain ⟨c, hc⟩ := uniform
    -- Internal pointwise rule; estimates at every admissible input.
    let v : ℋ (Track play ℂ) := fun k x =>
      (K.ball ℂ).iterLimit r (fun n => (u n).field k x)
    have hv (p : T.Point) (n : ℕ) :
        K.Bd (r n) (v p.k p.x - (u n).field p.k p.x) :=
      (K.isSat_ball ℂ).iterLimit_step (u := fun i => (u i).field p.k p.x)
        anti (fun i => (((u _).val p).sub ((u _).val p)).bd (at_pt (step i) p)) n
    -- Regularize in the space-time variable only.
    let g : ℋ (Track play ℂ) := fun k => K.recon (v k)
    have recn (p : T.Point) : K.Sym T.d c (g p.k) p.x ∧
        K.Negl (g p.k p.x - v p.k p.x) := by
      apply recon_of_approx (d₀ := 0.8 * Ep.l) (by price [T.prices]) (by price)
      intro b
      obtain ⟨n, hn⟩ := small b
      exact ⟨(u n).field p.k, fun y h =>
        let q := p.pt (world_of_close p.hx h)
        ⟨hc n q, (hv q n).mono hn⟩⟩
    have hg (p : T.Point) (n : ℕ) :
        K.Bd (r n) (g p.k p.x - (u n).field p.k p.x) :=
      (((recn p).2 _).add (hv p n)).congr (Ev.all (sub_add_sub_cancel ..))
    have slow : T.Mild c g := by
      refine ⟨fun p => (recn p).1, fun q x hx => Plot.of_approx fun b => ?_⟩
      obtain ⟨n, hn⟩ := small b
      exact ⟨_, (u n).mild.plot q x hx, fun t ht => (hg (q.pt t ht hx) n).mono hn⟩
    exact ⟨slow.take, fun n => pay_of_read fun p =>
      (((u n).val p).sub (slow.rep.val p)).bd_iff.mpr <|
        (hg p n).neg.congr (Ev.all (neg_sub ..))⟩

/-! ## Differential and constants -/

omit [Ladder] in
lemma plots_pds {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {m : PlotKind} {d : ℝ} {f : ℋ (ℝ → X 4 → E)}
    (h : ∀ t : ℋ ℝ, K.PlotDom m t → ∀ y : ℋ (X 4), World y → K.Sym d a (f t) y)
    (k : ∀ y : ℋ (X 4), World y → K.Plot m (fun t => f t y))
    {x : ℋ (X 4)} (hx : World x) (w : List (Fin 4)) :
    K.Plot m (fun t => pds w (f t) x) :=
  plot_local_pds (fs := f)
    (fun t ht y hy => h t ht y (world_of_close hx hy))
    (fun y hy => k y (world_of_close hx hy)) w

lemma Mild.pd (h : T.Mild a f) (i : Fin 4) : T.Mild (a+T.d) (fun k => pd i (f k)) :=
  ⟨fun p => (h.regular p).kpd i, fun q _ hx =>
    plots_pds (fun t ht _ hy => h.regular (q.pt t ht hy)) (h.plot q) hx [i]⟩

abbrev del : Diff (Fin 4) Germ := Diff.jet _ _

def step0 (i : Fin 4) (u : T.R) : T.R :=
  (u.mild.pd i).take

private lemma step_ev (p : T.Point) (i : Fin 4) (u : T.R) :
    p.ev (step0 i u) = del i (p.ev u) :=
  ((u.mild.pd i).rep p).unique ((u.rep p).pd i)

/-- Physical space-time partial derivatives on the algebra. Stay inside
because smooth symbol estimates allow us to differentiate plots (`plots_pds`). -/
def d0 (T : Theatre play) : Diff (Fin 4) T.R where
  D := step0
  add _ _ _ := ext fun _ => by simp only [RingHom.map_add, step_ev, del.add]
  mul _ _ _ := ext fun _ => by simp only [RingHom.map_add, RingHom.map_mul, step_ev, del.mul]
  swap i j _ := ext fun _ => by simp only [step_ev]; exact del.swap i j _

lemma Point.d0 (p : T.Point) (i : Fin 4) (u : T.R) :
    p.ev (T.d0 i u) = del i (p.ev u) := step_ev p i u

lemma Rep.pd (h : Rep u f) (i : Fin 4) :
    Rep (T.d0 i u) (fun k => pd i (f k)) :=
  fun p => (p.d0 i u).symm ▸ (h p).pd i

lemma slope0 (s : Set T.Point) : (cost s).Slope T.d T.d0 :=
  fun _ _ h i p hp => by rw [p.d0]; exact K.jetSlope _ (h p hp) i

lemma Rep.const_pd {z : ℋ (Packet play → ℂ)} (h : Rep u (fun k _ => z k))
    (i : Fin 4) : T.d0 i u = 0 := by
  apply ext
  intro p
  have e := (h p).unique (HasJet.const ((h p).modt []))
  rw [p.d0, e, RingHom.map_zero]
  exact Jet.diff_const i _

-- Pure price factors, including the frequency K itself.

lemma coin_slow (a : ℝ) : T.Mild a (fun _ _ => Complex.ofReal (K.val ^ a : ℝ)) :=
  .const (by dominance)

def coin (T : Theatre play) (a : ℝ) : T.R := (coin_slow a).take

lemma coin_rep (a : ℝ) : Rep (T.coin a) (fun _ _ => (K.val ^ a : ℝ)) :=
  (coin_slow a).rep

lemma coin_pay (T : Theatre play) (a : ℝ) : T.W.pay a (T.coin a) :=
  (coin_slow a).pay

lemma Point.coin (p : T.Point) (a : ℝ) : p.ev (T.coin a) = K.coin a := by
  have h := (K.pow_mag a).bd.modt
  unfold Scale.coin
  rw [← asc_ofReal h]
  exact (coin_rep a p).unique (.const (by dominance))

lemma coin_add (T : Theatre play) (a b : ℝ) : T.coin (a+b) = T.coin a * T.coin b :=
  ext fun p => by rw [RingHom.map_mul, p.coin, p.coin, p.coin, K.coin_add]

lemma coin_zero (T : Theatre play) : T.coin 0 = 1 :=
  ext fun p => by rw [RingHom.map_one, p.coin, K.coin_zero]

lemma K_rep (T : Theatre play) : Rep (T.coin 1) (fun _ _ => K.val) := by
  simpa only [Real.rpow_one] using coin_rep 1

/-! ## LF -/

-- Modulation scale and reciprocal; spatially constant in each sample.

lemma L_slow (T : Theatre play) : T.Mild T.e (fun k _ => Complex.ofReal k.p.L) :=
  ⟨fun p => Gauge.Sym.kconst (by dominance [p.valid.polar.freq]),
   fun q _ _ => q.polar.freq.ofReal⟩

lemma Li_slow (T : Theatre play) : T.Mild (-T.e) (fun k _ => Complex.ofReal k.p.L⁻¹) :=
  ⟨fun p => Gauge.Sym.kconst (by dominance [p.valid.polar.freq]),
   fun q _ _ => q.polar.inv.ofReal⟩

def L (T : Theatre play) : T.R := T.L_slow.take
def Li (T : Theatre play) : T.R := T.Li_slow.take

lemma L_rep (T : Theatre play) : Rep T.L (fun k _ => k.p.L) := T.L_slow.rep
lemma Li_rep (T : Theatre play) : Rep T.Li (fun k _ => Complex.ofReal k.p.L⁻¹) := T.Li_slow.rep

@[scoped reckon_rule] lemma L_pay (T : Theatre play) : T.W.pay T.e T.L := T.L_slow.pay
@[scoped reckon_rule] lemma Li_pay (T : Theatre play) : T.W.pay (-T.e) T.Li := T.Li_slow.pay

lemma L_mul (T : Theatre play) : T.L * T.Li = 1 := by
  refine ext fun p => ?_
  rw [RingHom.map_mul, RingHom.map_one]
  refine ((T.L_rep p).mul (T.Li_rep p)).unique (HasJet.one.congr ?_)
  apply p.valid.polar.freq.lo.ne_zero.mono
  intro _ h
  exact Filter.Eventually.of_forall fun _ => by
    dsimp only
    rw [← Complex.ofReal_mul, mul_inv_cancel₀ h, Complex.ofReal_one]

lemma Li_mul (T : Theatre play) : T.Li * T.L = 1 := (mul_comm ..).trans T.L_mul
lemma L_unit (T : Theatre play) : IsUnit T.L := .of_mul_eq_one _ T.L_mul

lemma Point.ev_Li_mul (p : T.Point) : p.ev T.Li * p.ev T.L = 1 := by
  rw [← RingHom.map_mul, Li_mul, RingHom.map_one]

lemma Point.ev_L_pay (p : T.Point) (c : ℝ) : (K.jetWorth c).pay T.e (p.ev T.L) :=
  (T.L_rep p).jBd_iff.mpr (Gauge.Sym.kconst (by dominance [p.valid.polar.freq]))

lemma Point.ev_Li_pay (p : T.Point) (c : ℝ) : (K.jetWorth c).pay (-T.e) (p.ev T.Li) :=
  (T.Li_rep p).jBd_iff.mpr (Gauge.Sym.kconst (by dominance [p.valid.polar.freq]))

def rescaled {R ι : Type} [CommRing R] (d : Diff ι R) (z : R)
    (h : ∀ i, d i z = 0) : Diff ι R where
  D i u := z * d i u
  add i x y := by rw [d.add, mul_add]
  mul i x y := by rw [d.mul]; ring
  swap i j x := by rw [d.mul, d.mul, h, h, d.swap, zero_mul, zero_mul]

/-- LF differential, i.e., physical differential divided by L. -/
def D (T : Theatre play) : Diff (Fin 4) T.R :=
  rescaled T.d0 T.Li (T.Li_rep.const_pd)

lemma D_eq (T : Theatre play) (i : Fin 4) (u : T.R) :
    T.D i u = T.Li * T.d0 i u := rfl

lemma d0_eq (T : Theatre play) (i : Fin 4) (u : T.R) :
    T.d0 i u = T.L * T.D i u := by rw [D_eq, ← mul_assoc, T.L_mul, one_mul]

lemma Rep.const_D {z : ℋ (Packet play → ℂ)} (h : Rep u (fun k _ => z k))
    (i : Fin 4) : T.D i u = 0 := by rw [D_eq, h.const_pd, mul_zero]

lemma slopeD (s : Set T.Point) : (cost s).Slope (T.d-T.e) T.D :=
  fun _ _ h i => ((restrict T.Li_pay s).mul (slope0 s h i)).mono (by price)

theorem deluxe (s : Set T.Point) : (cost s).Deluxe (T.d-T.e) T.D :=
  ⟨slopeD s, fun u => (priced u).imp fun _ h => restrict h s,
   ⟨⟨_, T.coin_zero, T.coin_add, fun a => restrict (T.coin_pay a) s, fun i a => (coin_rep a).const_D i⟩⟩⟩

/-! ## Inversion under a movement continuity condition

If a denominator is of unit size and along every plot it varies
strictly less than unit size, its reciprocal gives an inverse in the
field ring. Indeed its reciprocal is plotted by the local symbol
calculus at scale zero.
-/

/-- Smaller than order zero. -/
def Tiny (x : K.A ℂ) : Prop := ¬ A.Lo 0 x

namespace Tiny
omit [Epoch] [Ladder]

variable {x y : K.A ℂ}

lemma of_bd (h : A.Bd a x) (e : a < 0) : Tiny x := fun k => e.not_ge (k.le h)

lemma zero : Tiny 0 := fun h => h.ne_zero rfl

lemma neg (h : Tiny x) : Tiny (-x) := fun k => h (by simpa using k.neg)

lemma add (h : Tiny x) (k : Tiny y) : Tiny (x+y) := fun f => h (by simpa using f.add k.neg)

lemma mul (h : Tiny x) (k : A.Bd 0 y) : Tiny (x*y) :=
  let ⟨_, e, r⟩ := A.not_lo.mp h
  of_bd (r.mul k) (by simpa using e)

lemma mul' (h : Tiny x) (k : A.Bd 0 y) : Tiny (y*x) := mul_comm x y ▸ h.mul k

end Tiny

/-- Order zero, and residue fixed under movements. -/
structure Quiet (u : T.R) : Prop where
  pay : T.W.pay 0 u
  close (q : T.Move) (x : ℋ (X 4)) (hx : World x) (t : ℋ ℝ) (ht : K.PlotDom q.m t) :
    Tiny ((q.pt t ht hx).read u - (q.pt 1 .one hx).read u)

lemma read_bd (h : T.W.pay a u) (p : T.Point) : A.Bd a (p.read u) :=
  JBd.val (at_pt h p)

/-- Auxiliary zero-price ring, for polynomial operations on quiet fields.
The price argument is ignored. -/
def stillWorth (T : Theatre play) : Worth T.R where
  pay _ := Quiet
  mono' h _ := h
  rat' a := by
    refine ⟨T.W.rat' _, fun _ _ _ _ _ => ?_⟩
    have hr (p : T.Point) := (Val.rat (p := p) a).asc
    rw [← hr, ← hr, sub_self]
    exact Tiny.zero
  zero' := ⟨.zero, fun _ _ _ _ _ => by rw [RingHom.map_zero, RingHom.map_zero, sub_self]; exact Tiny.zero⟩
  add' h g := by
    refine ⟨h.pay.add g.pay, fun q x hx t ht => ?_⟩
    rw [RingHom.map_add, RingHom.map_add, add_sub_add_comm]
    exact (h.close q x hx t ht).add (g.close q x hx t ht)
  mul' h g := by
    refine ⟨(h.pay.mul g.pay).mono (by price), fun q x hx t ht => ?_⟩
    have e (a b c d : K.A ℂ) : a*b-c*d = (a-c)*b+c*(b-d) := by ring
    rw [RingHom.map_mul, RingHom.map_mul, e]
    exact ((h.close q x hx t ht).mul (read_bd g.pay _)).add
      ((g.close q x hx t ht).mul' (read_bd h.pay _))

lemma val_fine_iff {p' : T.Point} (h : Val p u z) (k : Val p' v w) :
    Tiny (p.read u - p'.read v) ↔ K.Fine 0 (z - w) := by
  rw [← h.asc, ← k.asc, ← asc_sub h.modt k.modt, Tiny, Fine, neg_zero,
    asc_lo (h.modt.sub k.modt)]

lemma quiet_of_pay (h : T.W.pay a u) (ha : a < 0) : Quiet u :=
  ⟨h.mono ha.le, fun _ _ _ _ _ => .of_bd ((read_bd h _).sub (read_bd h _)) ha⟩

lemma Quiet.add (h : Quiet u) (g : Quiet v) : Quiet (u+v) :=
  T.stillWorth.add' (a := 0) h g

/-- Inversion with moving denominators. -/
theorem Quiet.unit (h : Quiet u) (lo : ∀ p : T.Point, A.Lo 0 (p.read u)) :
    IsUnit u ∧ Quiet (inverse u) := by
  have hl (p : T.Point) : K.Lo 0 (u.field p.k p.x) := (u.val p).lo_iff.mp (lo p)
  have slow : T.Mild 0 (fun k x => (u.field k x)⁻¹) := by
    constructor
    · intro p
      exact ((field_smooth h.pay p).inv (hl p).dom (hl p).ne_zero).mono (by dominance)
    · intro q x hx
      exact (u.mild.plot q x hx).recip_of_fine
        ⟨(field_smooth h.pay (q.pt 1 .one hx)).kval, hl (q.pt 1 .one hx)⟩ (fun t ht =>
          (val_fine_iff (u.val (q.pt t ht hx)) (u.val (q.pt 1 .one hx))).mp
            (h.close q x hx t ht))
  let v := slow.take
  have e : u*v = 1 := by
    refine value_ext fun p => ?_
    rw [RingHom.map_one, ← ((u.val p).mul (slow.rep.val p)).asc,
      K.asc_congr ((hl p).ne_zero.mono fun h => mul_inv_cancel₀ h), asc_one]
  have hu := IsUnit.of_mul_eq_one _ e
  have read (p : T.Point) : p.read (inverse u) = (p.read u)⁻¹ := by
    rw [map_inv_unit _ hu, Ring.inverse_eq_inv]
  have bd (p : T.Point) : A.Bd 0 (p.read u)⁻¹ := by simpa using (lo p).inv
  refine ⟨hu, pay_of_read (fun p => (read p).symm ▸ bd p), fun q x hx t ht => ?_⟩
  rw [read, read, inv_sub_inv' (lo _).ne_zero (lo _).ne_zero, ← neg_sub]
  exact ((h.close q x hx t ht).neg.mul' (bd _)).mul (bd _)

end Scalars

/-! ## Vector helpers

Typically an input field `f` is introduced via the proof that it is mild;
e.g., `h : T.Mild a f`, in the real vector case:

* `h.takeR` the lifted field (often given a name).
* `h.payR` its global price a.
* `h.repR` its correspondence with f, on jets (often also repackaged
  using the name of the lift).
* `h.repR.val p` its value correspondence at point p; likewise
  `h.repR.rj p` the jet correspondence in the real-vector interface.
* Jet equality (e.g. the one in `h.repR`) suffices for transfer of
  prices with no loss.

We use suffix C instead of R for complex vectors; no suffix for scalars
(complex). Also `h.ofReal` for a real scalar input.
-/

variable {T : Theatre play} {p : T.Point} {a b : ℝ}

omit [Epoch] [Ladder] in
lemma toC {x : ℋ (X 4)} {f : ℋ (X 4 → ℝ)} (h : K.Sym a b f x) :
    K.Sym a b (fun y => Complex.ofReal (f y)) x :=
  zero_add b ▸ h.kmap (K.const_bd Complex.ofRealCLM)

/-- Fixed on all moves. -/
def ConstantPath (T : Theatre play) {E : Type} (f : ℋ (Packet play → E)) : Prop :=
  ∀ (q : T.Move) (t : ℋ ℝ), K.PlotDom q.m t → Ev (f (q.path t) = f (q.path 1))

namespace Mild
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {ι : Type} [Fintype ι]

lemma of_fixed {f : ℋ (Track play E)}
    (h : ∀ p : T.Point, K.Sym T.d a (f p.k) p.x) (k : T.ConstantPath f) : T.Mild a f :=
  ⟨h, fun q _ hx => (.congr (.const (h (q.pt 1 .one hx)).kval.modt)
    (fun t ht => (k q t ht).mono fun e => congrFun e.symm _))⟩

lemma apply {f : ℋ (Track play (ι → E))} (h : T.Mild a f) (i : ι) :
    T.Mild a (fun k x => f k x i) :=
  ⟨fun p => (h.regular p).apply i, fun q x hx => (h.plot q x hx).eval i⟩

lemma ofReal {f : ℋ (Track play ℝ)} (h : T.Mild a f) :
    T.Mild a (fun k x => Complex.ofReal (f k x)) :=
  ⟨fun p => toC (h.regular p), fun q x hx => (h.plot q x hx).ofReal⟩

end Mild

variable {ι : Type}

def ValR (p : T.Point) (u : ι → T.R) (z : ℋ (ι → ℝ)) : Prop :=
  ∀ i, Val p (u i) (z i)

def RepR (u : ι → T.R) (f : ℋ (Track play (ι → ℝ))) : Prop :=
  ∀ i, Rep (u i) (fun k x => f k x i)

def RepC (u : ι → T.R) (f : ℋ (Track play (ι → ℂ))) : Prop :=
  ∀ i, Rep (u i) (fun k x => f k x i)

section
variable {f : ℋ (Track play (ι → ℝ))} {u : ι → T.R}

lemma RepR.val (h : RepR u f) (p : T.Point) : ValR p u (f p.k p.x) :=
  fun i => (h i).val p

lemma RepR.rj (h : RepR u f) (p : T.Point) :
    K.RJ p.x (f p.k) (vecMap p.ev u) := fun i => h i p

variable [Fintype ι]

def Mild.takeR (h : T.Mild a f) : ι → T.R := fun i => (h.apply i).ofReal.take

lemma Mild.repR (h : T.Mild a f) : RepR h.takeR f :=
  fun i => (h.apply i).ofReal.rep

lemma Mild.payR (h : T.Mild a f) : T.W.vec a h.takeR :=
  fun i => (h.apply i).ofReal.pay

lemma RepR.pd (h : RepR u f) (i : Fin 4) :
    RepR (vecMap (T.d0 i) u) (fun k => pd i (f k)) :=
  fun j p => (p.d0 i (u j)).symm ▸ (h.rj p).pd i j

lemma RepR.pay_local (h : RepR u f) {s : Set T.Point}
    (cost : ∀ p ∈ s, K.Sym T.d a (f p.k) p.x) :
    (Theatre.cost s).vec a u :=
  fun i p hp => (h.rj p).sym_iff.mp (cost p hp) i

lemma RepR.pay (h : RepR u f)
    (cost : ∀ p : T.Point, K.Sym T.d a (f p.k) p.x) : T.W.vec a u :=
  h.pay_local (fun p _ => cost p)

end

namespace ValR
open ER.Extensions

variable {g : Ten T.R} {v w : Four T.R}
variable {g' : ℋ (Ten ℝ)} {v' w' : ℋ (Four ℝ)}

lemma bil (hg : ValR p g g') (hv : ValR p v v') (hw : ValR p w w') :
    Val p (Raw.bil g v w) (Complex.ofReal (Raw.bil g' v' w')) :=
  Raw.bil.polyrel p.real 0 0 0 @g' g hg @v' v hv @w' w hw

lemma mv (hg : ValR p g g') (hv : ValR p v v') :
    ValR p (Raw.mv g v) (Raw.mv g' v') :=
  Raw.mv.polyrel p.real 0 0 @g' g hg @v' v hv

lemma dot (hv : ValR p v v') (hw : ValR p w w') : Val p (v ⬝ᵥ w) (Complex.ofReal (v' ⬝ᵥ w')) :=
  dotProduct.polyrel p.real 0 0 @v' @w' v w hv hw

lemma det (hg : ValR p g g') : Val p (Raw.det g) (Complex.ofReal (Raw.det g')) :=
  Raw.det.polyrel p.real @g' g hg

end ValR

section CJ
omit [Epoch] [Ladder]
variable {x : ℋ (X 4)} {f g : ℋ (X 4 → ι → ℂ)} {j : ι → Germ}

lemma cj_smul (h : K.CJ x f j) {u : ℋ (X 4 → ℂ)} {r : Germ}
    (hu : K.HasJet x u r) :
    K.CJ x (fun y => u y • f y) (r • j) := fun i => hu.mul (h i)

lemma cj_congr (h : K.CJ x f j) (e : Ev (∀ y, f y = g y)) :
    K.CJ x g j := fun i =>
  (h i).congr (e.mono fun k => Filter.Eventually.of_forall fun y => congrFun (k y).symm i)

lemma cj_eq (h : K.CJ x f j) : Jc x f = j := funext fun i => (h i).eq

lemma cj_sym [Fintype ι] (h : K.CJ x f j) :
    (K.jetWorth a).vec b j ↔ K.Sym a b f x :=
  h.sym_iff.symm

end CJ

section
variable [Fintype ι] {u : ι → T.R} {f : ℋ (Track play (ι → ℂ))}

def Mild.takeC (h : T.Mild a f) : ι → T.R := fun i => (h.apply i).take

lemma Mild.repC (h : T.Mild a f) : RepC h.takeC f :=
  fun i => (h.apply i).rep

lemma Mild.payC (h : T.Mild a f) : T.W.vec a h.takeC :=
  fun i => (h.apply i).pay

omit [Fintype ι] in
lemma RepC.cj (h : RepC u f) (p : T.Point) :
    K.CJ p.x (f p.k) (vecMap p.ev u) := fun i => h i p

lemma RepC.mild (h : RepC u f) (k : T.W.vec a u) : T.Mild a f where
  regular p := (cj_sym (h.cj p)).mp fun i => at_pt (k i) p
  plot q x hx := Plot.pi (f := fun i t => f (q.path t) x i)
    (fun i => (h i).plot q x hx)

end

lemma RepR.quiet_fixed [Fintype ι] {u : ι → T.R} {f : ℋ (Track play (ι → ℝ))}
    (h : RepR u f) (k : T.W.vec 0 u) (hf : T.ConstantPath f) :
    T.stillWorth.vec 0 u := by
  intro i
  refine ⟨k i, fun q x hx t ht => ?_⟩
  apply (val_fine_iff (h.val _ i) (h.val _ i)).mpr
  exact Fine.zero.congr ((hf q t ht).mono fun e => by
    dsimp [Move.pt, Move.sample]; dsimp only at e; rw [e, sub_self])

/-!
# Rig geometry on scene algebra

The nominal rig is used directly in dirty calculations, and as nominal
part of the dual-number rig in the lit setting. Here we assemble the
backgrounds in both physical and LF units. This includes the denominator
and eikonal checks in the scene ring. Relative to the generic d-e slope in LF units, some
geometry, e.g., carrier covectors (not modulation covectors), allows
even cheaper differentiation (z-e); cf. `RepR.pay_z`.
-/

lemma Sample.ok (r : T.Sample) : Base.Ok r.k.n := r.valid.polar.reg.toOk
lemma Sample.eye (r : T.Sample) (j : Bool) : Sight.Ok (r.k.p.eye j) r.k.n :=
  r.valid.polar.eye j

lemma Move.eye (q : T.Move) (t : ℋ ℝ) (ht : K.PlotDom q.m t) (j : Bool) :
    Ev ((q.path t).p.eye j = (q.path 1).p.eye j) :=
  (q.polar.same t ht).mono fun h => congrFun h.1 j

/-! ## Sheets -/

def table (b : Base) : X 4 → Sheet ℝ := b.frozen.sheet b.g

lemma z_le (T : Theatre play) : Ep.z ≤ T.d := by price [T.prices]

lemma RepR.pay_z [Fintype ι] {u : ι → T.R} {f : ℋ (Track play (ι → ℝ))} (h : RepR u f) (i : Fin 4)
    (k : ∀ p : T.Point, K.Sym Ep.z 0 (f p.k) p.x) {s : Set T.Point} :
    (cost s).vec (Ep.z-T.e) (vecMap (T.D i) u) :=
  let c := (h.pd i).pay fun p => ((k p).kpd i).kcost T.z_le
  fun j => restrict ((T.Li_pay.mul (c j)).mono (by price)) s

omit [Ladder] in
lemma table_symm {n : ℋ Base} (h : Base.Sized n a) (x : ℋ (X 4)) (hx : World x) :
    K.Sym Ep.z a (table n) x := by
  apply Gauge.Sym.pi
  rintro (i|i|_|i)
  · exact (h.g x hx).apply i
  · exact (h.a x hx).apply i
  · exact h.lam x hx
  · exact (h.f x hx).apply i

lemma ref_table (T : Theatre play) : T.Mild 0 (fun k => table k.n) :=
  Mild.of_fixed
    (fun p => (table_symm p.ok.toSized p.x p.hx).kcost T.z_le)
    (fun q t ht => (q.fixed t ht).mono fun e => congrArg table e)

lemma actual_table (T : Theatre play) : T.Mild 0 (fun k => table k.u.b) where
  regular p := (table_symm p.valid.regular.toSized p.x p.hx).kcost T.z_le
  plot q x hx := by
    have h := q.base x hx
    refine Plot.pi (f := fun i t => table (q.path t).u.b x i) ?_
    rintro (i|i|_|i)
    · exact h.fst.fst.eval i
    · exact h.fst.snd.eval i
    · exact h.snd.snd.fst
    · exact h.snd.snd.snd.eval i

/-- Physical sheet of the reference base. `burst` is the analogue for
the actual base. (We use both in the dim setting. They are the same in the lit.) -/
def ref (T : Theatre play) : Sheet T.R := T.ref_table.takeR
def burst (T : Theatre play) : Sheet T.R := T.actual_table.takeR

/-- Nominal physical sheet. -/
structure Based (x : Sheet T.R) (f : ℋ (Packet play → Base)) : Prop where
  ok (r : T.Sample) : Base.Ok (f r.k)
  rep : RepR x (fun k => table (f k))
  quiet : T.stillWorth.vec 0 x.g

lemma reference (T : Theatre play) : Based T.ref (fun k => k.n) where
  ok r := r.ok
  rep := T.ref_table.repR
  quiet i :=
    (T.ref_table.repR.quiet_fixed T.ref_table.payR
      (fun q t ht => (q.fixed t ht).mono fun e => congrArg table e)) (.g i)

lemma nearby (T : Theatre play) : T.W.vec (-1) (T.burst.g - T.ref.g) := by
  intro i
  apply pay_of_read
  intro p
  apply (((T.actual_table.repR.val p) (.g i)).sub (T.reference.rep.val p (.g i))).bd_iff.mpr
  dsimp [table, Frozen.sheet, Sheet.mk]
  simp only [← Complex.ofReal_sub]
  change K.Bd (-1) (Complex.ofReal ((p.k.u.b.g p.x - p.k.n.g p.x) i))
  refine (p.valid.close _ p.hx).mono_left (.all ?_)
  intro
  rw [Complex.norm_real]
  exact norm_le_pi_norm _ _

lemma actual_base (T : Theatre play) : Based T.burst (fun k => k.u.b) where
  ok r := r.valid.regular.toOk
  rep := T.actual_table.repR
  quiet i := by
    have q := Quiet.add (quiet_of_pay (T.nearby i) (by price)) (T.reference.quiet i)
    rwa [Pi.sub_apply, sub_add_cancel] at q

namespace Based

variable {x : Sheet T.R} {f : ℋ (Packet play → Base)}
variable (h : Based x f)
include h

lemma g : RepR x.g (fun k => (f k).g) := fun i => h.rep (.g i)

lemma det_unit : IsUnit (Raw.det x.g) ∧ Quiet (inverse (Raw.det x.g)) := by
  have q : T.stillWorth.pay 0 (Raw.det x.g) := by reckon only [h.quiet]
  refine Quiet.unit q (fun p => (h.g.val p).det.lo_iff.mpr ?_)
  change K.Lo 0 (Complex.ofReal (tensor (f p.k).g p.x).det)
  dominance [(h.ok p.toSample).metric p.x p.hx]

lemma u_quiet : T.stillWorth.vec 0 x.u := by
  have k : T.stillWorth.pay 0 (inverse (Raw.det x.g)) := h.det_unit.2
  unfold Sheet.u
  reckon only [k, h.quiet]

lemma u_val (p : T.Point) : ValR p x.u (invTen ((f p.k).g p.x)) := by
  intro i
  have a := h.g.val p
  have aj : Val p (Raw.adj x.g i) (Complex.ofReal (Raw.adj ((f p.k).g p.x) i)) :=
    Raw.adj.polyrel p.real (fun [Cur] => (f p.k).g p.x) _ a i
  refine ((a.det.inv h.det_unit.1).mul aj).congr (.all ?_)
  intro
  dsimp only
  rw [Frozen.Lift.invTen_adj, Pi.smul_apply, smul_eq_mul,
    Complex.ofReal_mul, Complex.ofReal_inv]

lemma temporal_unit : IsUnit (unpack x.u 0 0) ∧ Quiet x.r := by
  apply Quiet.unit (h.u_quiet _)
  intro p
  apply (h.u_val p _).lo_iff.mpr
  change K.Lo 0 (Complex.ofReal (unpack (invTen ((f p.k).g p.x)) 0 0))
  simp only [invTen_unpack]
  change K.Lo 0 (Complex.ofReal ((tensor (f p.k).g p.x).inv 0 0))
  dominance [(h.ok p.toSample).temporal p.x p.hx]

lemma good : x.Good := ⟨h.det_unit.1, h.temporal_unit.1⟩

lemma funded : x.Funded T.W 0 := by
  have k : T.W.vec 0 x :=
    h.rep.pay fun p => (table_symm (h.ok p.toSample).toSized _ p.hx).kcost T.z_le
  exact ⟨h.good, fun i => k _, fun i => k _, by rw [mul_zero]; exact k _,
    fun i => by rw [mul_zero]; exact k _, fun i => (h.u_quiet i).pay, h.temporal_unit.2.pay⟩

end Based

section Generic
omit [Epoch] [Ladder]

variable {A : Type} [CommRing A] [Algebra ℚ A] {W : Worth A}

lemma inv_gap {x y : Sheet A} {d : ℝ}
    (hx : x.Funded W d) (hy : y.Funded W d) (h : W.vec a (x.g - y.g)) :
    W.vec a (x.u - y.u) := by
  let m (v : Ten A) : Matrix (Fin 4) (Fin 4) A := Matrix.of (unpack v)
  have hx' : m x.u * m x.g = 1 := Matrix.ext hx.toGood.inv.symm
  have hy' : m y.g * m y.u = 1 := Matrix.ext hy.toGood.inv
  have eq : m (x.u-y.u) = -(m x.u * m (x.g-y.g) * m y.u) := by
    change m x.u - m y.u = -(m x.u * (m x.g - m y.g) * m y.u)
    rw [mul_sub, sub_mul, hx', mul_assoc, hy', one_mul, mul_one, neg_sub]
  intro ij
  induction ij using Sym2.ind with
  | _ i j =>
    change W.pay a (m (x.u-y.u) i j)
    rw [eq]
    simp only [Matrix.neg_apply, Matrix.mul_apply, m, Matrix.of_apply]
    reckon

/-- Sheet scaling by powers; with z=L⁻¹, physical→LF. -/
def zoom (z : A) (x : Sheet A) : Sheet A :=
  Sheet.mk x.g (z • x.a) (z^2 * x.lam) ((z^2) • x.f)

lemma pow_pay {z : A} (h : W.pay a z) (n : ℕ) : W.pay (n*a) (z^n) :=
  Reckon.pow (P := (Reckon.idleSlope W).link) (y := z) h n

lemma square_pay {z : A} (hz : W.pay a z) : W.pay (2*a) (z^2) := by reckon

lemma zoom_budget {x : Sheet A} {d : ℝ} (hx : x.Budget W d a)
    {z : A} (hz : W.pay b z) : (zoom z x).Budget W (d+b) a :=
  ⟨hx.metric,
    (hx.aux.smul hz).mono (by price),
    ((square_pay hz).mul hx.lam).mono (by price),
    (hx.f.smul (square_pay hz)).mono (by price)⟩

lemma zoom_funded {x : Sheet A} {d : ℝ} (hx : x.Funded W d)
    {z : A} (hz : W.pay b z) : (zoom z x).Funded W (d+b) :=
  ⟨hx.toGood.g_congr rfl, hx.metric, fun i => (hz.mul (hx.aux i)).mono (by price),
    ((square_pay hz).mul hx.lam).mono (by price),
    fun i => ((square_pay hz).mul (hx.f i)).mono (by price), hx.u, hx.r⟩

end Generic

def lowBase (T : Theatre play) : Sheet T.R := zoom T.Li T.ref
def lowBurst (T : Theatre play) : Sheet T.R := zoom T.Li T.burst

lemma low_funded (T : Theatre play) : T.lowBase.Funded T.W (Ep.z-T.e) :=
  (zoom_funded T.reference.funded T.Li_pay).mono (by price)

/-! ## Frequencies -/

def beta (k : Packet play) (j : Bool) (x : X 4) : ℝ :=
  k.p.beta j ((k.p.eye j).Y x)

lemma Point.phi_reg (p : T.Point) (j : Bool) :
    K.Wander T.d (-T.d) (p.k.p.eye j).phi p.x :=
  ((p.eye j).phi_reg p.x p.hx).kpay T.z_le (by price)

lemma Point.beta_reg (p : T.Point) (j : Bool) :
    K.Wander T.d (-T.d) (beta p.k j) p.x :=
  ((p.eye j).Y_wander p.hx T.z_le).kthenD (p.valid.polar.drift j p.x p.hx)

lemma p_mild (T : Theatre play) (j : Bool) : T.Mild 0 (fun k => (k.p.eye j).cov) :=
  .of_fixed (fun p => ((p.eye j).cov_sym p.hx).kcost T.z_le)
    (fun q t ht => (q.eye t ht j).mono fun e => congrArg Sight.cov e)

lemma a_mild (T : Theatre play) (j : Bool) : T.Mild 0 (fun k => k.p.freq j) :=
  ⟨fun p => p.valid.polar.freq_sym p.hx j, fun q => q.polar.plot j⟩

/-- Carrier and modulation covectors, with the large scale factors left
out. (`P` the former, `A` the latter.) -/
def P (T : Theatre play) (j : Bool) : Four T.R := (T.p_mild j).takeR
def A (T : Theatre play) (j : Bool) : Four T.R := (T.a_mild j).takeR

lemma p_rep (T : Theatre play) (j : Bool) : RepR (T.P j) (fun k => (k.p.eye j).cov) :=
  (T.p_mild j).repR
lemma a_rep (T : Theatre play) (j : Bool) : RepR (T.A j) (fun k => k.p.freq j) :=
  (T.a_mild j).repR

lemma p_quiet (T : Theatre play) (j : Bool) : T.stillWorth.vec 0 (T.P j) :=
  (T.p_rep j).quiet_fixed (T.p_mild j).payR
    (fun q t ht => (q.eye t ht j).mono fun e => congrArg Sight.cov e)

lemma a_quiet (T : Theatre play) (j : Bool) : T.stillWorth.vec 0 (T.A j) := by
  intro i
  refine ⟨(T.a_mild j).payR i, fun q x hx t ht => ?_⟩
  apply (val_fine_iff ((T.a_rep j).val _ i) ((T.a_rep j).val _ i)).mpr
  refine (q.polar.close j x hx t ht).mono_left (.all ?_)
  intro
  rw [← Complex.ofReal_sub, Complex.norm_real]
  exact norm_le_pi_norm ((q.path t).p.freq j x - (q.path 1).p.freq j x) i

lemma RepR.grad_curl {v : Four T.R} {f : ℋ (Track play ℝ)}
    (h : RepR v (fun k => grad4 (f k)))
    (k : ∀ p : T.Point, UCAt ⊤ (f p.k) p.x) :
    T.D.CurlFree v := by
  intro i j
  rw [D_eq, D_eq]
  congr 1
  apply value_ext
  intro p
  have a (i j : Fin 4) : Val p (T.d0 i (v j))
      (Complex.ofReal (StableAttractors.pd i (grad4 (f p.k)) p.x j)) := (h.pd i).val p j
  rw [← (a i j).asc, ← (a j i).asc]
  refine asc_congr (((k p 2 le_top).and ((h.rj p).uc.diff le_top)).mono ?_)
  rintro _ ⟨hf, hg⟩
  dsimp only at *
  rw [← pd_apply i hg j, ← pd_apply j hg i]
  exact congrArg Complex.ofReal (pd_comm i j hf)

/-! ## Ray vector and resonances -/

/-- Tangent to carrier rays; raise index with the reference metric. -/
def V (T : Theatre play) (j : Bool) : Four T.R := Raw.mv T.ref.u (T.P j)

omit [Epoch] [Ladder] in
lemma vec_eq (n : Base) (s : Sight) (x : X 4) :
    Raw.mv (invTen (n.g x)) (s.cov x) = s.vec n x := by
  change Mat.mv (unpack _) _ = _
  rw [invTen_unpack]; rfl

lemma V_val (p : T.Point) (j : Bool) :
    ValR p (T.V j) ((p.k.p.eye j).vec p.k.n p.x) := by
  simp only [← vec_eq]
  exact (T.reference.u_val p).mv ((T.p_rep j).val p)

lemma V_rep (T : Theatre play) (j : Bool) :
    RepR (T.V j) (fun k => (k.p.eye j).vec k.n) := by
  intro i
  refine upgrade_rep (a := 0) (fun p => ?_) (fun p => V_val p j i)
  exact toC ((((p.eye j).vec_sym p.ok p.hx).apply i).kcost T.z_le)

lemma null (T : Theatre play) (j : Bool) : Raw.quad T.ref.u (T.P j) = 0 := by
  rw [Raw.quad, ← Raw.dot_mv]
  refine value_ext fun p => ?_
  exact (((T.p_rep j).val p).dot (V_val p j)).read_zero
    ((p.eye j).eikonal p.x p.hx)

lemma orthogonal (T : Theatre play) (j : Bool) :
    Raw.bil T.ref.u (T.A j) (T.P j) = 0 := by
  rw [← Raw.dot_mv, dotProduct_comm]
  refine value_ext fun p => ?_
  exact ((V_val p j).dot ((T.a_rep j).val p)).read_zero
    (p.valid.polar.transport p.hx j)

lemma pair_unit {v w : Four T.R} {v' w' : ℋ (Track play (X 4))}
    (hv : RepR v v') (hw : RepR w w')
    (qv : T.stillWorth.vec 0 v) (qw : T.stillWorth.vec 0 w)
    (lo : ∀ p : T.Point, K.Lo 0
      ((tensor p.k.n.g p.x).inv.bil (v' p.k p.x) (w' p.k p.x))) :
    IsUnit (Raw.bil T.ref.u v w) ∧ Quiet (inverse (Raw.bil T.ref.u v w)) := by
  have q : T.stillWorth.pay 0 (Raw.bil T.ref.u v w) := by
    reckon [T.reference.u_quiet]
  apply Quiet.unit q
  intro p
  apply ((T.reference.u_val p).bil (hv.val p) (hw.val p)).lo_iff.mpr
  change K.Lo 0 (Complex.ofReal (Mat.bil (unpack (invTen (p.k.n.g p.x))) _ _))
  simp only [invTen_unpack]
  change K.Lo 0 (Complex.ofReal ((tensor p.k.n.g p.x).inv.bil _ _))
  dominance [lo p]

lemma cross_unit (T : Theatre play) (j : Bool) :
    IsUnit (Raw.bil T.ref.u (T.P j) (T.P (!j))) ∧
      Quiet (inverse (Raw.bil T.ref.u (T.P j) (T.P (!j)))) := by
  have k := pair_unit (T.p_rep false) (T.p_rep true) (T.p_quiet _) (T.p_quiet _)
    (fun p => p.valid.polar.cross p.x p.hx)
  cases j
  · exact k
  · rw [Raw.bil_comm]
    exact k

lemma self_unit (T : Theatre play) (j : Bool) :
    IsUnit (Raw.quad T.ref.u (T.A j)) ∧ Quiet (inverse (Raw.quad T.ref.u (T.A j))) :=
  pair_unit (T.a_rep j) (T.a_rep j) (T.a_quiet _) (T.a_quiet _)
    (fun p => p.valid.polar.self j p.x p.hx)

lemma across_unit (T : Theatre play) (j : Bool) :
    IsUnit (Raw.bil T.ref.u (T.A j) (T.P (!j))) ∧
      Quiet (inverse (Raw.bil T.ref.u (T.A j) (T.P (!j)))) :=
  pair_unit (T.a_rep j) (T.p_rep _) (T.a_quiet _) (T.p_quiet _)
    (fun p => p.valid.polar.across j p.x p.hx)

/-! ## Assembling the rig -/

def ratio (T : Theatre play) : T.R := T.L * T.coin (-1)

lemma ratio_mul (T : Theatre play) : T.ratio * (T.Li * T.coin 1) = 1 := by
  rw [ratio, mul_mul_mul_comm, T.L_mul, ← T.coin_add, neg_add_cancel, T.coin_zero, one_mul]

lemma ratio_unit (T : Theatre play) : IsUnit T.ratio := .of_mul_eq_one _ T.ratio_mul

lemma ratio_inv (T : Theatre play) : inverse T.ratio = T.Li * T.coin 1 :=
  left_inv_eq_right_inv (Ring.inverse_mul_cancel _ T.ratio_unit) T.ratio_mul

lemma ratio_const (T : Theatre play) (i : Fin 4) : T.D i T.ratio = 0 := by
  rw [ratio, T.D.mul, T.L_rep.const_D, (coin_rep _).const_D, zero_mul, mul_zero, add_zero]

lemma i_slow (T : Theatre play) : T.Mild 0 (fun _ _ => Complex.I) := .const (K.const_bd _)
def i (T : Theatre play) : T.R := T.i_slow.take
lemma i_rep (T : Theatre play) : Rep T.i (fun _ _ => Complex.I) := T.i_slow.rep

lemma I_slow (T : Theatre play) (j : Bool) : T.Mild 0 (fun k _ => Helix.imag (k.p.positive j)) := by
  apply Mild.of_fixed
  · intro p
    apply Gauge.Sym.kconst
    refine (K.const_bd Complex.I).mono_left (.all ?_)
    intro
    unfold Helix.imag
    split <;> simp
  · intro q t ht
    exact (q.polar.same t ht).mono fun e => funext fun _ => congrArg Helix.imag (congrFun e.2 j)

def I (T : Theatre play) (j : Bool) : T.R := (T.I_slow j).take

lemma I_rep (T : Theatre play) (j : Bool) :
    Rep (T.I j) (fun k _ => Helix.imag (k.p.positive j)) :=
  (T.I_slow j).rep

/-- Nominal LF geometry. `ratio` is L/K and `I` the sign × i in the fast slot. -/
def rig (T : Theatre play) : Rig T.D where
  base := T.lowBase
  P := T.P
  a := T.A
  h := T.ratio
  i := T.i
  I := T.I
  P_closed j := (T.p_rep j).grad_curl (fun p => (p.phi_reg j).uc)
  a_closed j := (T.a_rep j).grad_curl (fun p => (p.beta_reg j).uc)
  const_h := T.ratio_const
  const_i := T.i_rep.const_D
  const_I j := (T.I_rep j).const_D
  i_sq := value_ext fun p =>
    (((T.i_rep.val p).mul (T.i_rep.val p)).congr
      (.all Complex.I_mul_I)).asc.symm.trans Val.one.neg.asc
  I_sq j := value_ext fun p =>
    ((((T.I_rep j).val p).mul ((T.I_rep j).val p)).congr
      (.all (by intro; unfold Helix.imag; split <;> simp))).asc.symm.trans Val.one.neg.asc
  unit_h := T.ratio_unit
  good := T.low_funded.toGood
  cross j := (T.cross_unit j).1
  self j := (T.self_unit j).1
  across j := (T.across_unit j).1

lemma imag_rep (T : Theatre play) (j : Slot) :
    Rep (T.rig.imag j) (fun k _ => Helix.imag (k.p.pos j)) := by
  have neg (b : Bool) : Helix.imag (!b) = -Helix.imag b := by cases b <;> simp [Helix.imag]
  rcases j with ⟨a, _|_⟩
  · simp only [Rig.imag, Bool.false_eq_true, ite_false, Polar.pos, Bool.false_beq, neg]
    exact fun p => by rw [RingHom.map_neg]; exact (T.I_rep a p).neg
  · simp only [Polar.pos, Bool.true_beq]
    exact T.I_rep a

omit [Epoch] [Ladder] in
lemma pay_zero {A : Type} [CommRing A] [Algebra ℚ A] {W : Worth A} {x : A}
    (h : x = 0) : W.pay a x := h.symm ▸ W.zero'

lemma sized (T : Theatre play) : T.rig.Sized T.e T.d T.W where
  base := T.low_funded.mono (by price [T.prices])
  P j := (T.p_mild j).payR
  a j := (T.a_mild j).payR
  i := T.i_slow.pay
  I j := (T.I_slow j).pay
  h := (T.L_pay.mul (T.coin_pay _)).mono (by price)
  inv_h := by
    change T.W.pay _ (inverse T.ratio)
    rw [T.ratio_inv]
    exact (T.Li_pay.mul (T.coin_pay _)).mono (by price)
  cross j := (T.cross_unit j).2.pay
  self j := (T.self_unit j).2.pay
  across j := (T.across_unit j).2.pay
  null j := pay_zero (T.null j)
  ortho j := pay_zero (T.orthogonal j)

lemma stage (T : Theatre play) : T.rig.Stage T.W T.e T.d T.lowBurst where
  nonneg := by price [T.prices]
  lt := by price [T.prices]
  hi := by price [T.prices]
  slope := slopeD Set.univ
  sized := T.sized
  funded := (zoom_funded T.actual_base.funded T.Li_pay).mono (by price [T.prices])
  close := inv_gap (x := T.burst) (y := T.ref) T.actual_base.funded T.reference.funded T.nearby

section
variable (T)

/-- Sharp part of the slot frequency: multiplier on the carrier covector.
L times this is K times the slot's signed imaginary unit. -/
def kappa (j : Slot) := inverse T.ratio * T.rig.imag j

lemma ratio_scale : T.L * inverse T.ratio = T.coin 1 := by
  rw [ratio_inv, ← mul_assoc, L_mul, one_mul]

lemma L_kappa (j : Slot) : T.L * T.kappa j = T.coin 1 * T.rig.imag j := by
  rw [kappa, ← mul_assoc, ratio_scale]

end

/-! ## Rays -/

section
variable {u : T.R} {f : ℋ (Track play ℂ)}

def Point.foot (p : T.Point) (j : Bool) : T.Point :=
  p.pt ((p.eye j).foot_world p.hx)

def RayClosed (s : Set T.Point) (j : Bool) : Prop :=
  ∀ p ∈ s, ∀ (y : ℋ (X 4)) (hy : Sight.Seg (p.k.p.eye j) p.x y), p.pt hy.1 ∈ s

def trF (j : Bool) (f : ℋ (Track play ℂ)) : ℋ (Track play ℂ) :=
  fun k => (k.p.eye j).trace (f k)

def primF (j : Bool) (f : ℋ (Track play ℂ)) : ℋ (Track play ℂ) :=
  fun k => (k.p.eye j).prim k.n (f k)

lemma Mild.trace (j : Bool) (h : T.Mild a f) : T.Mild a (trF j f) := by
  refine ⟨fun p => (p.eye j).trace_sym T.width p.hx (h.regular (p.foot j)), fun q x hx => ?_⟩
  apply (h.plot q _ ((q.sample 1 .one).eye j |>.foot_world hx)).congr
  intro t ht
  apply (q.eye t ht j).mono
  intro _ h
  dsimp [trF, Sight.trace, Move.sample]
  rw [h]

lemma Mild.prim (j : Bool) (h : T.Mild a f) :
    T.Mild (a - 0.8 * Ep.l) (primF j f) := by
  constructor
  · intro p
    exact (p.eye j).prim_sym p.ok T.width p.hx (fun _ hy => h.regular (p.pt hy.1))
  · intro q x hx
    apply (((q.sample 1 .one).eye j).prim_plot (q.sample 1 .one).ok
      (f := fun t => f (q.path t))
      (fun t ht _ hy => h.regular (q.pt t ht hy)) (h.plot q) hx).congr
    intro t ht
    apply ((q.eye t ht j).and (q.fixed t ht)).mono
    rintro _ ⟨e, b⟩
    dsimp [primF, Move.sample]
    rw [e, b]

def tr (j : Bool) (u : T.R) : T.R := (u.mild.trace j).take

lemma tr_rep (j : Bool) (u : T.R) : Rep (tr j u) (trF j u.field) :=
  (u.mild.trace j).rep

lemma Point.read_tr (p : T.Point) (j : Bool) (u : T.R) :
    p.read (tr j u) = (p.foot j).read u :=
  ((tr_rep j u).val p).asc.symm.trans (u.val (p.foot j)).asc

/-- Restriction to the foot on a given beam. -/
def trace (T : Theatre play) (j : Bool) : T.R →+* T.R where
  toFun := tr j
  map_one' := value_ext fun p => by rw [p.read_tr, RingHom.map_one, RingHom.map_one]
  map_zero' := value_ext fun p => by rw [p.read_tr, RingHom.map_zero, RingHom.map_zero]
  map_add' _ _ := value_ext fun p => by simp only [RingHom.map_add, p.read_tr]
  map_mul' _ _ := value_ext fun p => by simp only [RingHom.map_mul, p.read_tr]

lemma Point.read_trace (p : T.Point) (j : Bool) (u : T.R) :
    p.read (T.trace j u) = (p.foot j).read u := p.read_tr j u

lemma trace_trace (j : Bool) (u : T.R) : T.trace j (T.trace j u) = T.trace j u := by
  refine value_ext fun p => ?_
  rw [p.read_trace, p.read_trace, (p.foot j).read_trace,
      ← (u.val _).asc, ← (u.val _).asc]
  apply asc_congr
  exact ((p.eye j).foot_foot p.hx).mono fun e => congrArg (u.field p.k) e

lemma trace_pay (j : Bool) {s : Set T.Point} (hs : RayClosed s j)
    (h : (cost s).pay a u) : (cost s).pay a (T.trace j u) := by
  intro p hp
  apply (tr_rep j u p).jBd_iff.mpr
  exact (p.eye j).trace_sym T.width p.hx ((u.rep (p.foot j)).jBd_iff.mp
    (h _ (hs p hp _ ((p.eye j).seg_foot p.hx))))

lemma trace_seg (p : T.Point) (j : Bool) (h : T.trace j u = u)
    (hp : T.Wjet.pay a (p.ev u)) {y : ℋ (X 4)} (hy : Sight.Seg (p.k.p.eye j) p.x y) :
    T.Wjet.pay a ((p.pt hy.1).ev u) := by
  rw [← h] at hp ⊢
  apply (tr_rep j u _).jBd_iff.mpr
  exact (p.eye j).trace_seg T.width p.hx ((tr_rep j u p).jBd_iff.mp hp) hy

/-- LF ray derivative. -/
def travel (T : Theatre play) (j : Bool) (u : T.R) : T.R :=
  ∑ i, T.V j i * T.D i u

def alongF (j : Bool) (f : ℋ (Track play ℂ)) : ℋ (Track play ℂ) :=
  fun k => (k.p.eye j).alongD k.n (f k)

/-- Right inverse of `travel`, with zero trace. -/
def primitive (j : Bool) (u : T.R) : T.R := ((T.L*u).mild.prim j).take

lemma along (j : Bool) (hu : Rep u f) : Rep (T.L * T.travel j u) (alongF j f) := by
  intro p
  have e : T.L * T.travel j u = ∑ i, T.V j i * T.d0 i u := by
    unfold travel
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by rw [d0_eq, mul_left_comm]
  rw [e, map_sum]
  refine HasJet.sum Finset.univ (f := fun i y =>
    ((p.k.p.eye j).vec p.k.n y i) • pd i (f p.k) y) (fun i _ => ?_)
  rw [RingHom.map_mul]
  exact ((T.V_rep j i p).mul (hu.pd i p)).congr (.all <| Filter.Eventually.of_forall
    fun _ => (Complex.real_smul ..))

lemma travel_trace (j : Bool) (u : T.R) : T.travel j (T.trace j u) = 0 := by
  refine T.L_unit.mul_left_cancel ?_
  rw [mul_zero]
  refine value_ext fun p => ?_
  rw [RingHom.map_zero]
  exact ((along j (tr_rep j u)).val p).eq_iff.mpr
    ((p.eye j).along_trace p.ok p.hx (u.mild.regular (p.foot j)))

lemma travel_primitive (j : Bool) (u : T.R) : T.travel j (primitive j u) = u := by
  have k := (T.L*u).mild
  refine T.L_unit.mul_left_cancel (value_ext fun p => ?_)
  exact ((along j (k.prim j).rep).val p).same ((T.L*u).val p)
    ((p.eye j).along_prim p.ok (fun _ hy => k.regular (p.pt hy)) p.hx)

lemma trace_primitive (j : Bool) (u : T.R) : T.trace j (primitive j u) = 0 := by
  have k := (T.L*u).mild
  refine value_ext fun p => ?_
  rw [RingHom.map_zero, p.read_trace]
  exact (((k.prim j).rep.val (p.foot j)).congr
    ((p.eye j).trace_prim p.hx ((T.L*u).field p.k))).eq_iff.mpr Negl.zero

/-- Travel costs `b + (0.8*l - e)` along a ray; then input minus trace
costs `b` there. Use the ray primitive on physical representatives. -/
lemma return_pay (j : Bool) {s : Set T.Point} (hs : RayClosed s j)
    (k : (cost s).pay (b-T.e+0.8*Ep.l) (T.travel j u)) :
    (cost s).pay b (u - T.trace j u) := by
  have al := along j u.rep
  let f : ℋ (Track play ℂ) := alongF j u.field
  obtain ⟨a, ha⟩ := priced (T.L * T.travel j u)
  have hf : T.Mild a f := ⟨al.pay_iff.mp ha, al.plot⟩
  have e : (hf.prim j).take = u - T.trace j u :=
    value_ext fun p =>
      ((hf.prim j).rep.val p).same ((u.val p).sub ((tr_rep j u).val p))
        ((p.eye j).prim_along p.ok (fun _ hy => u.mild.regular (p.pt hy)) p.hx)
  rw [← e]
  intro p hp
  apply ((hf.prim j).rep p).jBd_iff.mpr
  have price := (restrict T.L_pay s).mul k
  exact ((p.eye j).prim_sym p.ok T.width p.hx (f := f p.k)
    (fun y hy => (al (p.pt hy.1)).jBd_iff.mp (price _ (hs p hp y hy)))).kmono (by price)

end

/-! ## Phases -/

section
omit [Epoch] [Ladder]

lemma ex_add (a b : ℝ) : ex (a+b) = ex a * ex b := by
  rw [ex, Complex.ofReal_add, mul_add, Complex.exp_add]
  rfl

lemma ex_zero : ex 0 = 1 := by simp [ex]

lemma ex_mul_neg (a : ℝ) : ex a * ex (-a) = 1 := by rw [← ex_add, add_neg_cancel, ex_zero]

lemma ex_neg_mul (a : ℝ) : ex (-a) * ex a = 1 := by rw [mul_comm, ex_mul_neg]

lemma pd_ex {f : X 4 → ℝ} {x : X 4} (h : DifferentiableAt ℝ f x) (i : Fin 4) :
    pd i (fun y => ex (f y)) x = ex (f x) * (Complex.I * pd i f x) :=
  pd_of i (((Complex.ofRealCLM.hasFDerivAt.comp x h.hasFDerivAt).const_mul Complex.I).cexp)

/-- Slow-phase contribution (only in the fast-modulated slot). -/
def bass (k : Packet play) (j : Slot) : X 4 → ℝ :=
  fun x => if j.2 then k.p.modPhase j.1 x else 0

end

def osc [Cur] (k : Packet play) (s : Chord) (x : X 4) : ℂ := ex (k.p.phase s x)
def oscInv [Cur] (k : Packet play) (s : Chord) (x : X 4) : ℂ := ex (-k.p.phase s x)

omit [Epoch] [Ladder] in
lemma phase_top [Cur] (q : Polar) (x : X 4) : q.phase Finset.univ x = q.total x := by
  have slot (a : Bool) : ∑ b : Bool,
      (q.carrier (a, b) x + if b then q.modPhase a x else 0) = q.modPhase a x := by
    rw [Fintype.sum_bool]
    rcases Bool.eq_false_or_eq_true (q.positive a) with h|h <;>
      simp [Polar.carrier, Polar.pos, h]
  simp only [Polar.phase, Fintype.sum_prod_type, slot]
  rw [Fintype.sum_bool, Polar.total, add_comm]

namespace Point

variable (p : T.Point)

lemma carrier_reg (j : Slot) : K.Wander 1 0 (p.k.p.carrier j) p.x := by
  have a : K.Bd 1 (if p.k.p.pos j then K.val else -K.val) := by
    refine (show K.Bd 1 K.val by dominance).mono_left (.all ?_)
    intro; split <;> simp
  exact ((p.phi_reg j.1).ksmul a).kpay (by price [T.prices]) (by price)

lemma mod_reg (j : Bool) : K.Wander 1 0 (p.k.p.modPhase j) p.x :=
  ((p.beta_reg j).ksmul p.valid.polar.freq.bd).kpay
    (by price [T.prices]) (by price [T.prices])

lemma bass_reg (j : Slot) : K.Wander 1 0 (bass p.k j) p.x := by
  rcases j with ⟨a, _|_⟩
  · exact Gauge.Drift.const _
  · exact p.mod_reg _

lemma phase_reg (s : Chord) : K.Wander 1 0 (p.k.p.phase s) p.x :=
  Gauge.Drift.sum s (fun j _ => (p.carrier_reg j).add (p.bass_reg j))

lemma osc_sym (s : Chord) : K.Sym 1 0 (osc p.k s) p.x :=
  (p.phase_reg s).kcis

lemma inv_sym (s : Chord) : K.Sym 1 0 (oscInv p.k s) p.x :=
  (p.phase_reg s).neg.kcis

def O (s : Chord) : Germ := K.jet p.x (osc p.k s)
def J (s : Chord) : Germ := K.jet p.x (oscInv p.k s)

lemma osc_jet (s : Chord) : K.HasJet p.x (osc p.k s) (p.O s) :=
  hasJet_sym (p.osc_sym s)

lemma inv_jet (s : Chord) : K.HasJet p.x (oscInv p.k s) (p.J s) :=
  hasJet_sym (p.inv_sym s)

lemma oj (s : Chord) : p.O s * p.J s = 1 :=
  ((p.osc_jet s).mul (p.inv_jet s)).unique (HasJet.one.congr
    (.all (Filter.Eventually.of_forall fun _ => ex_mul_neg _)))

lemma unit_o (s : Chord) : IsUnit (p.O s) := .of_mul_eq_one _ (p.oj s)

lemma prod_o (s : Chord) : (∏ j ∈ s, p.O {j}) = p.O s := by
  induction s using Finset.induction with
  | empty =>
    rw [Finset.prod_empty]
    refine HasJet.one.unique ((p.osc_jet ∅).congr (.all ?_))
    intro
    refine Filter.Eventually.of_forall fun _ => ?_
    simp [osc, Polar.phase, ex_zero]
  | insert j s h ih =>
    rw [Finset.prod_insert h, ih]
    refine ((p.osc_jet _).mul (p.osc_jet _)).unique ((p.osc_jet _).congr (.all ?_))
    intro
    refine Filter.Eventually.of_forall fun _ => ?_
    simp [osc, Polar.phase, h, ex_add]

end Point

/-- Correspondence of the LF twist and the physical phase:
`L * low.freq ↔ i * d bass`. Also `high_grad` with `high.freq` and full phase. -/
lemma low_grad (T : Theatre play) (j : Slot) (i : Fin 4) :
    Rep (T.L * T.rig.low.freq j i) (fun k x => Complex.I * pd i (bass k j) x) := by
  rcases j with ⟨a, _|_⟩
  · change Rep (T.L * 0) _
    rw [mul_zero]
    refine Rep.zero.congr (fun _ => .all ?_)
    intro
    change 0 = Complex.I * Complex.ofReal (pd i (fun _ => 0) _)
    rw [pd_const, Complex.ofReal_zero, mul_zero]
  · refine (T.L_rep.mul (T.i_rep.mul (T.a_rep a i))).congr ?_
    intro p
    apply ((p.beta_reg a).uc.diff le_top).mono
    intro _ h
    change (p.k.p.L : ℂ) * (Complex.I * pd i (beta p.k a) p.x) =
      Complex.I * pd i (fun y => p.k.p.L * beta p.k a y) p.x
    rw [pd_mul i (differentiableAt_const _) h, pd_const, zero_mul, zero_add, Complex.ofReal_mul]
    ring

lemma carrier_grad (T : Theatre play) (j : Slot) (i : Fin 4) :
    Rep (T.coin 1 * T.rig.imag j * T.P j.1 i)
      (fun k x => Complex.I * pd i (k.p.carrier j) x) := by
  refine ((T.K_rep.mul (T.imag_rep j)).mul (T.p_rep j.1 i)).congr ?_
  intro p
  apply ((p.phi_reg j.1).uc.diff le_top).mono
  intro _ h
  dsimp [Sight.cov, grad4] at *
  unfold Polar.carrier
  rw [pd_mul i (differentiableAt_const _) h, pd_const, zero_mul, zero_add, Complex.ofReal_mul]
  unfold Helix.imag
  split <;> push_cast <;> ring

omit [Epoch] [Ladder] in
lemma phase_single [Cur] (k : Packet play) (j : Slot) :
    k.p.phase {j} = fun y => k.p.carrier j y + bass k j y := by
  funext y
  simp only [Polar.phase, Finset.sum_singleton, bass]

lemma high_grad (T : Theatre play) (j : Slot) (i : Fin 4) :
    Rep (T.L * T.rig.high.freq j i)
      (fun k x => Complex.I * pd i (k.p.phase {j}) x) := by
  change Rep (T.L * (T.rig.low.freq j i +
    T.kappa j * T.P j.1 i)) _
  rw [mul_add, ← mul_assoc T.L, L_kappa, add_comm]
  refine ((T.carrier_grad j i).add (T.low_grad j i)).congr ?_
  intro p
  apply (((p.carrier_reg j).uc.diff le_top).and ((p.bass_reg j).uc.diff le_top)).mono
  rintro _ ⟨h, g⟩
  rw [phase_single, pd_add i h g, Complex.ofReal_add, mul_add]

namespace Point

variable (p : T.Point)

/-- Slot multiplier, LF-stripped → physical. -/
def multiplier (j : Slot) : Germ := p.O {j} * p.ev T.Li

lemma diff_mul (j : Slot) (i : Fin 4) :
    del i (p.multiplier j) =
      p.ev T.L * p.ev (T.rig.high.freq j i) * p.multiplier j := by
  have h : del i (p.O {j}) = p.O {j} * p.ev (T.L * T.rig.high.freq j i) := by
    refine ((p.osc_jet {j}).pd i).unique
      (((p.osc_jet {j}).mul (T.high_grad j i p)).congr ?_)
    exact p.hx.nearby_mem fun _ hy =>
      (((p.pt hy).phase_reg {j}).uc.diff le_top).mono fun hf => pd_ex hf i
  rw [multiplier, del.mul, h, ← p.d0, T.Li_rep.const_pd, RingHom.map_zero, RingHom.map_mul]
  ring

lemma unit_mul (j : Slot) : IsUnit (p.multiplier j) :=
  (p.unit_o _).mul ((IsUnit.of_mul_eq_one _ T.Li_mul).map p.ev)

lemma product_mul (s : Chord) : (∏ j ∈ s, p.multiplier j) =
    p.O s * p.ev T.Li ^ s.card := by
  simp only [multiplier, Finset.prod_mul_distrib, prod_o, Finset.prod_const]

end Point

/-! ## Singles -/

lemma raw_mild (T : Theatre play) (j : Slot) :
    T.Mild (-1+play.h) (fun k => k.u.stripped k.p {j}) :=
  ⟨fun p => p.valid.shape.single j p.x p.hx, fun q => q.single j⟩

/-- Nominal single, phase out, still physical size. -/
def raw (T : Theatre play) (j : Slot) : Ten T.R :=
  (T.raw_mild j).takeC

/-- Nominal LF single. -/
def single (T : Theatre play) (j : Slot) : Ten T.R := T.L • T.raw j

lemma raw_rep (T : Theatre play) (j : Slot) :
    RepC (T.raw j) (fun k => k.u.stripped k.p {j}) :=
  (T.raw_mild j).repC

lemma single_pay (T : Theatre play) (j : Slot) : T.W.vec (play.h+(T.e-1)) (T.single j) :=
  ((T.raw_mild j).payC.smul T.L_pay).mono (by price)

end Theatre

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fifth.Canon
