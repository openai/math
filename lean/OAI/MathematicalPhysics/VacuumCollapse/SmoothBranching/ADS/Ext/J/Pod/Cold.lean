module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.J.Pod.Cargo
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.J.Det.LowDegree
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.J.FieldWFBrackets

/-!
# Raw construction without loading

This file gives the unloaded raw junction construction
of ADS jbelt (`cold` or `Prism.brew`) and specifies its
properties, notably:

* `ColdTheory` contract; includes the inductive solution
  properties `Engine.Vault`.
* `Cold.Wallet`: loss accounting and Lipschitz prices for all
  the output coefficients.
* `Cold.Natural` laws, with `freeze` for computing
  steady coefficients of measurements from slowly varying ones.

We solve directly for a whole pair of raw fields on the belt
and read the outputs, rather than specializing to e.g. one-sided
wave sets or one script at a time.
Homogeneity, tariffs, support etc. allow isolating particular
pieces of this solution.

Internal contracts: `VaultTheory` and `NatureTheory`.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.J.Pod

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

open ZoomCalc
open scoped ZoomCalc.Tablet FastAdd ComplexConjugate

section
variable [Zoom] [Request] [Design] [Forecast]

variable {s : Stage} {b : Book}

/-- Unloaded solution for the junction. We give two notations for it,
with the pilot, shifts etc. packaged into a prism or not. -/
def Prism.brew (π : Prism s b) (r : Row b) : Tree Empty b :=
  (Drive.mk π r).kiln.solve s.shelves

/-- Unloaded solution. -/
def cold (s : Stage) (G : Rest) (b : Book) (ρ δ : b.Wave → K) (r : Row b) :
    Tree Empty b :=
  (Prism.mk (s := s) G ρ δ).brew r

namespace Cold

/-! ## Tariff

Cold tree prices: per wave pay `rent`. Per other token pay
`overhead`, or on slim terms just the same fee as per wave.
In that case the wages of the reset need only hold in the core.

There is a discounted wave rate in a better-gapped configuration;
use it on slow terms.
-/

structure Tariff (s : Stage) (b : Book) (d : Degree Empty)
    (m : Ink b.Wave) (τ T : ℝ) (U : Set K4) : Prop where
  wave : τ = rent s ∨ τ = discount s ∧ Slim d ∧ Keen s b m
  token : T = overhead s ∧ U = Set.univ ∨ Slim d ∧ T = τ ∧ U = Soft.core s

/-- Permitted changes of pilot and shifts. -/
structure Near (π π' : Prism s b) (d : Degree Empty) (z : ℝ) : Prop where
  pilot : Soft.ClosePilot π.G π'.G (z + overhead s)
  rho : Price (z + overhead s) (π.rho - π'.rho)
  delta : Price (z + overhead s) (π.delta - π'.delta)
  shift : d.grade .shift ≠ 0 →
    Price (z + overhead s + shiftWage s) (π.delta - π'.delta)

structure Wallet (π : Prism s b) (r : Row b) : Prop where
  paid (d m) (size : d.size ≤ s.shelves) {τ T U}
    (fee : Tariff s b d m τ T U) (W : Wage b) (p : W.Pays r U) :
    (π.brew r).Paid s U d m (W.sum s d m - chargeFee τ T d m)
  lip (d m) (size : d.size ≤ s.shelves) {τ T U}
    (fee : Tariff s b d m τ T U) (W : Wage b)
    {π' : Prism s b} {r' : Row b} {w' : ℝ} (z : ℝ)
    (v : π'.Valid) (v' : r'.Valid s w')
    (p : W.Pays r U) (p' : W.Pays r' U)
    (near : Near π π' d z) (diff : W.Pays (r - r') U z) :
    (π.brew r - π'.brew r').Paid s U d m (W.sum s d m - chargeFee τ T d m + z)

/-- Exact angular suppression in a balanced exposure up to the wave
counts kept without suppression by price. -/
def Angle (π : Prism s b) (r : Row b) : Prop :=
  r.DC → b.ReserveWF s → ∀ l, 0 < l → l ≤ s.fy s.b' →
    Soft.Thin s π.G l →
    (∃ z h, z ≤ s.bandN ∧ Soft.Awake l z h ∧ r.reset = penF s.α h) →
    ∀ d m i, d.size ≤ s.shelves → Slim d → b.Exposure s m →
      Soft.Pad l ((π.brew r).jump d m i)

/-! ## Naturality specifications -/

variable {b' : Book}

/-- Data agreeing on the waves involved in computing on this ink.
An inclusion must cover whole teams so it still matches the matching
tests and retained slots on the needed sub-inks. -/
structure Like (π : Prism s b) (r : Row b) (m : Ink b.Wave)
    (e : InBook b b') (π' : Prism s b') (r' : Row b') : Prop where
  respects : e.Respects
  whole (i) : e.Full (b.team i)
  pilot : π'.G = π.G
  rho (a) : a ∈ m → π'.rho (e.wave a.2) = π.rho a.2
  delta (a) : a ∈ m → π'.delta (e.wave a.2) = π.delta a.2
  strike (a) : a ∈ m → r'.strike (a.1, e.wave a.2) = r.strike a
  pace (a) : a ∈ m → r'.pace (e.wave a.2) = r.pace a.2
  reset : r'.reset = r.reset
  needle : r'.needle = r.needle
  thru : r'.thru = r.thru

structure Same (s : Stage) (T : Tree Empty b) (T' : Tree Empty b')
    (m : Ink b.Wave) (e : InBook b b') (d : Degree Empty) (i : Beat) : Prop where
  jump : T'.jump d (m.push e.wave) i = T.jump d m i
  pay (a) : T'.pay d (m.push e.wave) i (a.1, e.wave a.2) = T.pay d m i a
  ww {l l'} : Rot s b l → Rot s b' l' → (∀ a ∈ m, l' (e.wave a.2) = l a.2) →
    T'.ww d (m.push e.wave) i l' = T.ww d m i l

end Cold

variable {σ : Type}

/-- Conjugation, allowing a degree permutation for the loaded case. -/
structure Mirror (s : Stage) (T T' : Tree σ b) (d d' : Degree σ)
    (m : Ink b.Wave) (i : Beat) : Prop where
  jump : T'.jump d' m.flip (-i) = Soft.conjR (T.jump d m i)
  pay (a) : T'.pay d' m.flip (-i) (-a.1, a.2) = conj (T.pay d m i a)
  ww {l} : Rot s b l → T'.ww d' m.flip (-i) l = conj (T.ww d m i l)
  g (e) : T'.g e d' m.flip (-i) = bar (T.g e d m i)
  sec : T'.sec d' m.flip (-i) = conj (T.sec d m i)

/-- Homogeneous scaling. -/
structure Proportional (s : Stage) (T T' : Tree σ b) (d : Degree σ)
    (m : Ink b.Wave) (i : Beat) (z : KC) : Prop where
  read (x) : x.Allowed s → T'.read d m i x = z * T.read d m i x
  g (e) : T'.g e d m i = z • T.g e d m i
  sec : T'.sec d m i = z * T.sec d m i

namespace Cold

structure Reversal (s : Stage) (T T' : Tree Empty b)
    (d : Degree Empty) (m : Ink b.Wave) (i : Beat) : Prop where
  jump : T'.jump d m.flip (-i) = Soft.revR (T.jump d m i)
  pay (a) : T'.pay d m.flip (-i) (-a.1, a.2) = T.pay d m i a
  ww {l} : Rot s b l → T'.ww d m.flip (-i) l = T.ww d m i l
  g (e) : T'.g e d m.flip (-i) = revF (T.g e d m i)
  sec : T'.sec d m.flip (-i) = T.sec d m i

def Freezable (r : Row b) :=
  r.thru = 0 ∧ ∀ i, r.needle i ≠ 0 → i = 0

structure Natural (π : Prism s b) (r : Row b) (w : ℝ)
    (d : Degree Empty) (m : Ink b.Wave) (i : Beat) : Prop where
  reverse : Reversal s (π.brew r) (π.brew r.rev) d m i
  conjugate : Mirror s (π.brew r) (π.brew r.conjugate) d d m i
  scale (k : Scale b) : Lifts k.strike →
    Proportional s (π.brew r) (π.brew (k.act r)) d m i (k.prod d m)
  polynomial {r' : Row b} : r'.Valid s w → ∀ x, x.Allowed s →
    Det.LowDegree d.size (fun t : K => (π.brew (r + t • r')).read d m i x)
  freeze : Freezable r → d.grade .shift = 0 → ∀ t x, x.Allowed s →
    (π.brew (r.freeze s t)).read d m i x =
      hold s t (fun j => (π.brew r).read d m j x) i
  same {b' : Book} (e : InBook b b') {π' : Prism s b'} {r' : Row b'} {w' : ℝ} :
    π'.Valid → r'.Valid s w' → Like π r m e π' r' →
      Same s (π.brew r) (π'.brew r') m e d i

/-- Stability of legal inputs. -/
structure Actions (s : Stage) (b : Book) : Prop where
  zero {w} : Width s w → (0 : Row b).Valid s w
  add {r t : Row b} {w} : r.Valid s w → t.Valid s w → (r + t).Valid s w
  sub {r t : Row b} {w} : r.Valid s w → t.Valid s w → (r - t).Valid s w
  smul {r : Row b} {w} : r.Valid s w → ∀ z : KC, (z • r).Valid s w
  smulK {r : Row b} {w} : r.Valid s w → ∀ z : K, (z • r).Valid s w
  reverse {r : Row b} {w} : r.Valid s w → r.rev.Valid s w
  conjugate {r : Row b} {w} : r.Valid s w → r.conjugate.Valid s w
  scale {r : Row b} {w} : r.Valid s w → ∀ k : Scale b, Lifts k.strike → (k.act r).Valid s w
  freeze {r : Row b} {w} : r.Valid s w → Freezable r → ∀ t, (r.freeze s t).Valid s w

/-! ## Contract -/

structure Handbook (s : Stage) (b : Book) : Prop extends Actions s b where
  awake {w z h} : Soft.Awake w z h → NormalF h → w ≤ s.fy s.b' → z ≤ s.bandN →
    Tine s b 0 0 (penF s.α h) ∧ NormalF (penF s.α h)
  mono {r : Row b} {w w'} : r.Valid s w → Width s w' → w ≤ w' → r.Valid s w'

structure Sound (π : Prism s b) (r : Row b) (w : ℝ) : Prop
    extends Engine.Vault (Drive.mk π r).kiln w s.shelves, Wallet π r where
  natural (d m i) : d.size ≤ s.shelves → Natural π r w d m i
  angle : Angle π r

end Cold

end

/-- Cold construction and all its specifications. -/
class ColdTheory [Request] [Design] [Forecast] : Prop where
  handbook [Zoom] {s : Stage} {b : Book} :
    s.Valid → b.Valid s → Cold.Handbook s b
  sound [Zoom] {s : Stage} {b : Book} {π : Prism s b} {r : Row b} {w : ℝ} :
    π.Valid → r.Valid s w → Cold.Sound π r w

section
/-! ## Usage -/

variable [Zoom] [Request] [Design] [Forecast]
variable {s : Stage} {b : Book} {π : Prism s b} {r : Row b} {w : ℝ}

theorem Prism.Valid.sound [ColdTheory] (h : π.Valid) (v : r.Valid s w) :
    Cold.Sound π r w :=
  ColdTheory.sound h v

namespace Cold.Sound

variable (h : Sound π r w) {d : Degree Empty}
include h

theorem harvest (hd : d.size ≤ s.shelves) :
    (π.brew r).Harvest s r w d :=
  (h.barrel d hd).toHarvest

theorem plate (e d) : Plate s r w e d ((π.brew r).g e d) :=
  (h.cut _ le_rfl).fine e d

theorem jump_reset (hd : d.size ≤ s.shelves) (sl : Slim d) (i) :
    (π.brew r).jump d 0 i =
      if d = Degree.ofToken .reset ∧ i = 0 then
        -Soft.keep s 0 (Soft.mid s π.G 0 r.reset)
      else 0 := by
  refine (h.reset d i hd (Degree.dry_empty _) sl).trans ?_
  split_ifs <;> rfl

end Cold.Sound

namespace Cold.Tariff

variable {d : Degree Empty} {m : Ink b.Wave}

theorem all : Tariff s b d m (rent s) (overhead s) Set.univ :=
  ⟨.inl rfl, .inl ⟨rfl, rfl⟩⟩

theorem slim (h : Slim d) : Tariff s b d m (rent s) (rent s) (Soft.core s) :=
  ⟨.inl rfl, .inr ⟨h, rfl, rfl⟩⟩

theorem cheap (h : Slim d) (k : Keen s b m) :
    Tariff s b d m (discount s) (discount s) (Soft.core s) :=
  ⟨.inr ⟨rfl, h, k⟩, .inr ⟨h, rfl, rfl⟩⟩

end Cold.Tariff

namespace Proportional

variable {σ : Type} {T T' : Tree σ b} {d m i z}
variable (h : Proportional s T T' d m i z)
include h

theorem jump : T'.jump d m i = z • T.jump d m i :=
  funext fun a => h.read (.jump a) trivial

theorem pay (a) : T'.pay d m i a = z * T.pay d m i a :=
  h.read (.pay a) trivial

theorem ww {l} (hl : Rot s b l) : T'.ww d m i l = z * T.ww d m i l :=
  h.read (.ww l) hl

end Proportional

/-! ## Naturality with loads

The unloaded case is also the dry part of more general engines.
We record the exact hooks for extending the needed naturality laws
(conjugation and scaling the wave amplitudes).
-/

variable {σ : Type} [Finite σ]

/-- Extra assumptions concerning an engine through a cutoff.
These include that dry terms see no load of either kind. -/
structure Engine.Built (R : Engine σ s b) (w : ℝ) (n : ℕ) : Prop
    extends valid : Drive.Valid R.toDrive w, Engine.Vault R w n, Engine.Fitted R where
  cap : n ≤ s.shelves
  load_zero (d e) : d.size ≤ n → d.Dry → R.load (R.prior d) e d = 0
  ward_zero (d l e) : d.size ≤ n → d.Dry → Rot s b l → R.ward (R.run n) l e d = 0

/-- Dry part agrees with unloaded solve. -/
structure Copy (s : Stage) (T : Tree Empty b) (T' : Tree σ b) (d : Degree σ)
    (m : Ink b.Wave) (i : Beat) : Prop where
  read (x) : x.Allowed s → T'.read d m i x = T.read d.purePart m i x
  g (e) : T'.g e d m i = T.g e d.purePart m i
  sec : T'.sec d m i = T.sec d.purePart m i

/-- Scale only the strikes. -/
def Row.dye (r : Row b) (c : Atom b → KC) : Row b :=
  { r with strike := fun a => c a • r.strike a }

/-- Action to compare two runs. -/
inductive Hue (σ : Type) (b : Book)
  | mirror (p : σ → σ)
  | dye (c : Atom b → KC)

namespace Hue

def Works : Hue σ b → Prop
  | .mirror p => Function.Involutive p
  | .dye c => Lifts c

def index : Hue σ b → Degree σ → Degree σ
  | .mirror p, d => d ∘ Sum.map id p
  | .dye _, d => d

def atom : Hue σ b → Atom b → Atom b
  | .mirror _, a => (-a.1, a.2)
  | .dye _, a => a

def ink : Hue σ b → Ink b.Wave → Ink b.Wave
  | .mirror _, m => m.flip
  | .dye _, m => m

def note : Hue σ b → Beat → Beat
  | .mirror _, i => -i
  | .dye _, i => i

def act : Hue σ b → Ink b.Wave → KC → KC
  | .mirror _, _, x => conj x
  | .dye c, m, x => (m.map c).prod * x

variable (t : Hue σ b)

def Rate : Rate₂ (Tag σ) b :=
  fun _ _ m f g => ∀ i X, g (t.note i) X = t.act m (f i X)

def Paired (n : ℕ) (f g : Wick σ b) :=
  ∀ d, d.size ≤ n → ∀ m, t.Rate 0 d m (f d m) (g (t.index d) (t.ink m))

def Plates (f g : Ink b.Wave → Beat → MF) :=
  ∀ m i X j k, g (t.ink m) (t.note i) X j k = t.act m (f m i X j k)

def Holds (f g : Spool σ b) :=
  ∀ e d, t.Plates (f e d) (g e (t.index d))

def HoldsTo (n : ℕ) (f g : Spool σ b) :=
  ∀ e d, d.size ≤ n → t.Plates (f e d) (g e (t.index d))

end Hue

namespace Engine
variable (R : Engine σ s b)

abbrev tide (d : Degree σ) := fun m i => (R.casted 1 d m i).1

abbrev tideCorrection (d : Degree σ) :=
  R.mop (R.prior d) d (R.tide d)

end Engine

namespace Hue

/-- Comparing two engine runs: compatibility requirements on
loads and quiet corrections, only for actual runs through `n`.
When testing the correction at a grade, we can assume both runs
just before that step are related even at high grades (stub).
Through `n` we can assume it for all formal jet inputs. -/
structure Hook (t : Hue σ b) (R R' : Engine σ s b) (n : ℕ) : Prop where
  load (k) : k ≤ n → t.Holds (R.run k) (R'.run k) →
    t.HoldsTo n (R.load (R.run k)) (R'.load (R'.run k))
  ward : t.Holds (R.run n) (R'.run n) →
    ∀ l, Rot s b l → ∀ e d, d.size ≤ n → ∀ m i X j,
      R'.ward (R'.run n) l e (t.index d) (t.ink m) (t.note i) X j =
        t.act m (R.ward (R.run n) l e d m i X j)
  mop (d) : d.size ≤ n →
    let d' := t.index d
    let g := R.prior d
    let g' := R'.prior d'
    t.Holds g g' →
    (R.slate (g 1)).Pairs (t.Paired n) (R'.slate (g' 1)) →
    (R.slate (R.through 1)).Pairs (t.Paired n) (R'.slate (R'.through 1)) →
    t.HoldsTo n (R.load g) (R'.load g') →
    t.Plates (R.tide d) (R'.tide d') →
    t.Plates (R.tideCorrection d) (R'.tideCorrection d')

end Hue

/-- Laws shared by all engines; at a particular cap. -/
structure Engine.Twists (R : Engine σ s b) (n : ℕ) : Prop where
  dry (d m i) : d.size ≤ n → d.Dry → Copy s (R.brew R.row) (R.solve n) d m i
  mirror (p : σ → σ) : Function.Involutive p →
    ∀ {R' : Engine σ s b} {w'}, R'.Built w' n →
    R'.toPrism = R.toPrism → R'.row = R.row.conjugate →
    (Hue.mirror p).Hook R R' n →
    (Hue.mirror p).Holds (R.run n) (R'.run n) ∧
    ∀ d m i, d.size ≤ n →
      Mirror s (R.solve n) (R'.solve n) d ((Hue.mirror (b := b) p).index d) m i
  dye (c : Atom b → KC) : Lifts c →
    ∀ {R' : Engine σ s b} {w'}, R'.Built w' n →
    R'.toPrism = R.toPrism → R'.row = R.row.dye c →
    (Hue.dye c).Hook R R' n →
    ∀ d m i, d.size ≤ n →
      Proportional s (R.solve n) (R'.solve n) d m i (m.map c).prod

end

/-! ## Internal contracts -/

class VaultTheory [Request] [Design] [Forecast] : Prop where
  built [Zoom] {s : Stage} {b : Book} {R : Drive s b} {w} :
    R.Valid w → R.kiln.Built w s.shelves

class NatureTheory [Request] [Design] [Forecast] : Prop where
  actions [Zoom] {s : Stage} {b : Book} :
    s.Valid → b.Valid s → Cold.Actions s b
  natural [Zoom] {s : Stage} {b : Book} {π : Prism s b} {r : Row b} {w} :
    π.Valid → r.Valid s w → ∀ d m i, d.size ≤ s.shelves → Cold.Natural π r w d m i
  twists [Zoom] {s : Stage} {b : Book} {σ : Type} [Finite σ]
    {R : Engine σ s b} {w n} : R.Built w n → R.Twists n
  customs [Zoom] {s : Stage} {b : Book} {σ : Type} [Finite σ]
    {n : ℕ} {t : Hue σ b} : s.Valid → n ≤ s.shelves → t.Works →
      Customs s {d | d.size ≤ n} t.Rate

/-! ## Reindexing -/

variable {σ : Type}

namespace Degree

@[simp] theorem inject_zero :
    (inject 0 : Degree σ) = 0 :=
  funext (fun | .inl _ => rfl | .inr _ => rfl)

@[simp] theorem inject_add (d e : Degree Empty) :
    (inject (d + e) : Degree σ) = inject d + inject e :=
  funext (fun | .inl _ => rfl | .inr _ => rfl)

theorem inject_injective : Function.Injective (inject (σ := σ)) :=
  Function.LeftInverse.injective purePart_inject

@[simp] theorem inject_ofToken (a) :
    (inject (ofToken a) : Degree σ) = ofToken a := by
  funext i
  cases i with
  | inl j => exact congrFun ((grade_ofToken _).trans (grade_ofToken _).symm) j
  | inr j => exact (MI.basis_ne (by simp)).symm

variable [Finite σ]

theorem Dry.size_grade {d : Degree σ} (h : d.Dry) :
    d.grade.size = d.size := by
  let := Fintype.ofFinite σ
  have e : MI.letters (Tag σ) = Finset.univ := by ext; simp
  rw [MI.size, MI.size, e, Fintype.sum_sum_type]
  simp only [h _, Finset.sum_const_zero, add_zero]
  simp only [grade, Function.comp_apply,
    show MI.letters Token = Finset.univ by ext; simp]

@[simp] theorem size_inject (d : Degree Empty) :
    (inject d : Degree σ).size = d.size :=
  (dry_inject _).size_grade.symm.trans (dry_empty d).size_grade

theorem Dry.size_purePart {d : Degree σ} (h : d.Dry) :
    d.purePart.size = d.size :=
  (dry_empty _).size_grade.symm.trans h.size_grade

def face (σ : Type) [Finite σ] : Face (Tag Empty) (Tag σ) where
  idx := inject
  zero := inject_zero
  add := inject_add
  inj := inject_injective
  size := size_inject
  down h := ⟨_, ((dry_inject _).smaller h).inject_purePart⟩

end Degree

namespace Hue

variable [Zoom] {b : Book} (t : Hue σ b)

@[simp] theorem map_atom (m : Ink b.Wave) : m.map t.atom = t.ink m := by
  cases t with
  | mirror => rfl
  | dye => exact Multiset.map_id _

theorem atom_inj : Function.Injective t.atom := by
  cases t with
  | mirror =>
    rintro ⟨i, j⟩ ⟨k, l⟩ h
    simpa [atom] using h
  | dye => exact Function.injective_id

@[simp] theorem index_grade (d) : (t.index d).grade = d.grade := by
  cases t <;> rfl

@[simp] theorem index_zero : t.index 0 = 0 := by
  cases t <;> rfl

@[simp] theorem index_add (d e) : t.index (d + e) = t.index d + t.index e := by
  cases t <;> rfl

@[simp] theorem index_inject (d) :
    t.index (Degree.inject d) = d.inject := by
  funext i
  cases t <;> cases i <;> rfl

@[simp] theorem index_token (a) :
    t.index (Degree.ofToken a) = Degree.ofToken a := by
  rw [← Degree.inject_ofToken, index_inject]

theorem index_of_dry {d} (h : d.Dry) : t.index d = d := by
  rw [← h.inject_purePart, index_inject]

namespace Works

variable {t} (h : t.Works)
include h

theorem involutive : Function.Involutive t.index := by
  cases t with
  | mirror p =>
    intro d
    funext i
    cases i with
    | inl => rfl
    | inr i => exact congrArg (fun i => d (.inr i)) (h i)
  | dye => exact fun _ => rfl

theorem dry (d) : (t.index d).Dry ↔ d.Dry := by
  constructor
  · intro g
    rw [← h.involutive d, t.index_of_dry g]
    exact g
  · intro g; rwa [t.index_of_dry g]

variable [Finite σ]

theorem size (d) : (t.index d).size = d.size := by
  cases t with
  | mirror p =>
    have a : Function.Involutive (Sum.map (id (α := Token)) p) :=
      fun | .inl _ => rfl | .inr i => congrArg Sum.inr (h i)
    let := Fintype.ofFinite σ
    rw [MI.size, MI.size, show MI.letters (Tag σ) = Finset.univ by ext; simp]
    exact Equiv.sum_comp a.toPerm d
  | dye => rfl

def face : Face (Tag σ) (Tag σ) where
  idx := t.index
  zero := t.index_zero
  add := t.index_add
  inj := h.involutive.injective
  size := h.size
  down _ := ⟨_, h.involutive _⟩

variable [Request] [Design] [Forecast] {s : Stage}

theorem lens (d) : Pod.lens s (t.index d) = Pod.lens s d := by
  simp only [Pod.lens, h.size, h.dry]

end Works
end Hue

variable [Zoom] [Request] [Design] [Forecast] {s : Stage} {b : Book}

@[simp] theorem lens_inject [Finite σ] (d : Degree Empty) :
    lens s (d.inject : Degree σ) = lens s d := by
  simp only [lens, Degree.size_inject, Degree.dry_inject, Degree.dry_empty]

namespace Copy

variable {T : Tree Empty b} {T' : Tree σ b} {d m i}
variable (h : Copy s T T' d m i)
include h

theorem jump : T'.jump d m i = T.jump d.purePart m i :=
  funext fun a => h.read (.jump a) trivial

theorem pay (a) : T'.pay d m i a = T.pay d.purePart m i a :=
  h.read (.pay a) trivial

theorem ww {l} (hl : Rot s b l) : T'.ww d m i l = T.ww d.purePart m i l :=
  h.read (.ww l) hl

end Copy

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.J.Pod
