module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.J.SysWardCore
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.J.Ghost

/-!
# Extra multiset grading in a silent studio

For ADS `jbelt`, the low (silent) WKB studio needs to be
run on inputs with an extra grading by a huge *multiset*
alphabet. This lets the junction solve charge spectral tags
through nonlinearities; also recover exactly the multisets
in the Ward current.

Here we install that grading at the interface; in particular
we don't need to extend any internal studio elimination to
multiset arithmetic.

* Serialization by low-band phases in one extra spectator
  (`key`) from `Code`, with a separate angular spectator
  for variations (`phi`).
* `Proper` tests that pay by multiset. Applied to the
  serialized profile (`film`), these certify that we do
  get back outputs with multiset spectra, and that these
  pay the same tests.
* Contract `GhostTheory`, in particular giving
  `Draw.Law` on any qualified call: exact decoding and
  variation parameter; tape; covariance;
  conjugation (with antipodal multiset); wave premium and
  Lipschitz prices (**no loss** for summing over the huge
  alphabet in these per-multiset estimates).

When using arithmetic on deeply nested function types here,
one may occasionally want to set `synthInstance.maxSize`
locally.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.J

set_option autoImplicit false

@[expose] public section
noncomputable section

open ZoomCalc D

open scoped Classical ComplexConjugate ZoomCalc.Tablet

namespace Ghost

open D.Studio

variable [Zoom]

/-- Data (and outputs) have, in addition to their formal degree,
a multiset degree in signed letters from a possibly huge alphabet.
They have two versions on which we can impose joint tape constraints. -/
abbrev Card (s : Studio) (σ A V : Type) :=
  MI (s.Tag σ) → Ink A → Bool → Sky → K4 → V

structure Draw (s : Studio) (σ A : Type) where
  g : Card s σ A KM

/-! ## The call

We add two spectators, one to serialize the multisets and one
to take a Ward variation. In the sky we actually use for the
studio, we suppress the extra phase (coordinate 2).
-/

abbrev Axis := Fin 3 ⊕ Fin 2
abbrev Seats := Seat Bool Axis

def phi : Axis := .inr 0
def key : Axis := .inr 1

def sky (y : Axis → K) : Sky := fun i => y (.inl i)

def dial (a : Sky) (p t : K) : Axis → K :=
  Sum.elim a (fun j => if j = 0 then p else t)

@[simp] theorem sky_dial (a p t) : sky (dial a p t) = a := rfl
@[simp] theorem dial_phi (a p t) : dial a p t phi = p := rfl
@[simp] theorem dial_key (a p t) : dial a p t key = t := rfl

@[simp] theorem dial_sky (y : Axis → K) : dial (sky y) (y phi) (y key) = y := by
  funext k
  rcases k with i|j
  · rfl
  fin_cases j <;> rfl

theorem shift_phi_dial {β : Type} (b : β) (a p t h) :
    Ward.shift phi (b, dial a p t) h = (b, dial a (p+h) t) := by
  refine Prod.ext rfl ?_
  funext k
  simp only [Ward.shift, Pi.add_apply, Pi.single_apply]
  rcases k with i|j
  · simp [phi, dial]
  fin_cases j <;> simp [phi, dial]

def view (j : Seats) := still (sky j.2)

variable {R : Type} {A : Type} [Reps A R] [Tabular A]
variable {σ : Type} [Finite σ]

def twist (s : Studio) (l : Ink A → K) (m : Ink A) (y : Axis → K) : KC :=
  ph s.cap m (y key) * KC.phase (y phi * l m)

/-- Encode **one degree**. -/
def encode (s : Studio) (l : Ink A → K)
    {V : Type} [AddCommGroup V] [Module K V] [Prices V] [Arcs V] [Cart V] [SMul KC V]
    (f : Ink A → Bool → Sky → K4 → V) (j : Seats) (x : K4) : V :=
  ∫ᶻ m, twist s l m j.2 • f m j.1 (sky j.2) x ∂Ink.countZ A s.cap

def decode (s : Studio) (f : Seats → KC) (m : Ink A) (b : Bool) (a : Sky) : KC :=
  rd s.cap (fun t => f (b, dial a 0 t)) m

namespace Draw

variable {s : Studio} (r : Draw s σ A) (l : Ink A → K)

/-- Call on the encoded data. -/
def scene : s.Scene σ Bool Axis :=
  ⟨fun j =>
    ⟨view j, ⟨fun d => if d.size ≤ s.cap then encode s l (r.g d) j else 0⟩, 0⟩⟩

theorem scene_sky (j : Seats) : (r.scene l j).sky = view j := rfl

theorem scene_g (d) (j : Seats) :
    (r.scene l j).g d = if d.size ≤ s.cap then encode s l (r.g d) j else 0 :=
  rfl

/-- Correction in the effective density. -/
def corr : Card s σ A KM :=
  fun d m b a x => Matrix.of fun i k =>
    decode s (fun j => (r.scene 0 j).corr d x i k) m b a

/-- Correction in the current. -/
def fee : Card s σ A Ward.Vec :=
  fun d m b a x i => decode s (fun j => Ward.bonus (r.scene l) phi j d x i) m b a

variable {r} in
theorem corr_causal {r' : Draw s σ A} {d} (h : ∀ e < d, r.g e = r'.g e) :
    r.corr d = r'.corr d := by
  have hc (j : Seats) : (r.scene 0 j).corr d = (r'.scene 0 j).corr d :=
    Take.corr_causal rfl (fun e he => by rw [scene_g, scene_g, h e he]) rfl
  unfold corr; simp_rw [hc]

end Draw

/-! ## Tape

`Proper` is the multiset counterpart to `Deck`, with
`still` as the sky map on ordinary sky parameters. `film`
assembles such tests into an actual tape, charging a multiset
via its twist character in the spectators.
-/

abbrev Test (s : Studio) (σ A : Type) :=
  MI (s.Tag σ) → Ink A → Strip Bool (Fin 3) → Prop

def lens (j : Seat Bool (Fin 3)) := still j.2

structure Proper (s : Studio) (P : Test s σ A) : Prop where
  stable {d m} : d.size ≤ s.cap → m.card ≤ d.size → Hull.Stable (P d m)
  one : P 0 0 1
  zero {d} : d.size ≤ s.cap → ∀ m, P d m 0
  mul {d e m n f g} : MI.size (d+e) ≤ s.cap → m.card ≤ d.size → n.card ≤ e.size →
    P d m f → P e n g → P (d+e) (m+n) (f*g)
  signal {f} : f ∈ s.air.cue → P 0 0 (Track.signal lens f)
  echo {E d m f} : E ∈ s.air.move → d.size ≤ s.cap → m.card ≤ d.size →
    P d m f → P d m (Track.echo lens E f)
  translate : ∃ w, ∀ {d m f}, d.size ≤ s.cap → m.card ≤ d.size → P d m f →
    ∀ h : K4, Price w h → P d m (fun b z => f b (z.1,z.2+h))
  wave {i} : i ∈ s.wave → P (MI.basis (.inr i)) 0 1

def atom (s : Studio) (l : Ink A → K) (m : Ink A)
    (f : Strip Bool (Fin 3)) : Strip Bool Axis :=
  fun b z => twist s l m z.1 * f b (sky z.1,z.2)

def film (s : Studio) (l : Ink A → K) (P : Test s σ A) : Tape (s.Tag σ) Bool Axis :=
  fun d => Hull (fun g => ∃ m f, m.card ≤ d.size ∧ P d m f ∧ atom s l m f = g)

def Tested (s : Studio) (P : Test s σ A) (F : Card s σ A KM) : Prop :=
  ∀ ⦃d⦄, d.size ≤ s.cap → ∀ m i k, P d m (fun b z => F d m b z.1 z.2 i k)

/-! ## Qualifications -/

structure Well (s : Studio) : Prop where
  works : s.Works
  recordable : s.Recordable
  silent : s.Silent
  clear {β ρ : Type} [Finite ρ] {π : Seat β ρ → Sky} : Mild π → s.air.Clear π

structure Regular (s : Studio) (w : ℝ) {V S : Type} [Zero V] [Prices V] [Arcs V] [Reps V S]
    (F : Card s σ A V) : Prop where
  supp {d m} : d.size ≤ s.cap → d.size < m.card → F d m = 0
  uniform {d} : d.size ≤ s.cap →
    ∀ m b, UniformZ w (fun z : Sky × K4 => F d m b z.1 z.2)
  bounded {d} : d.size ≤ s.cap → ∃ q, Price q (F d)
  lifts {d} : d.size ≤ s.cap →
    ∀ b, Lifts (fun z : Ink A × Sky × K4 => F d z.1 b z.2.1 z.2.2)

structure Spin (s : Studio) (l : Ink A → K) : Prop where
  lifts : Lifts l
  add (m n) : l (m+n) = l m + l n
  price : Price (-s.room) l

structure FilterMask (c : Ink A → KC) : Prop where
  lifts : Lifts c
  zero : c 0 = 1
  add (m n) : c (m+n) = c m * c n

def Filters (s : Studio) (c : Ink A → KC) {V : Type} [SMul KC V]
    (F F' : Card s σ A V) : Prop :=
  ∀ ⦃d⦄, d.size ≤ s.cap → ∀ m, F' d m = c m • F d m

def Sym (s : Studio) (F : Card s σ A KM) : Prop :=
  ∀ ⦃d⦄, d.size ≤ s.cap → ∀ m b a x, (F d m b a x).IsSymm

def RealPair (s : Studio) (F : Card s σ A KM) : Prop :=
  ∀ ⦃d⦄, d.size ≤ s.cap → ∀ m b a x i k,
    conj (F d m b a x i k) = F (s.flip d) m.flip b a x i k

def Cov (s : Studio) (a a' : Sky) (e : Rotate.Iso) (F : Card s σ A KM) : Prop :=
  ∀ ⦃d⦄, d.size ≤ s.cap → ∀ m b, F d m b a = e.pull (F d m b a')

structure Draw.Fine {s : Studio} (r : Draw s σ A) : Prop
    extends Regular s s.room r.g where
  head (b a) : r.g 0 0 b a = s.venue (still a)
  sym : Sym s r.g

/-- Positive-degree price payment with a weight per multiset. -/
def Salary (s : Studio) (p : MI (s.Tag σ) → ℝ) (w : Ink A → ℝ) (extra : ℝ)
    {V : Type} [Prices V] (F : Card s σ A V) : Prop :=
  ∀ ⦃d⦄, d.size ≤ s.cap → d ≠ 0 → ∀ m, Price (p d + s.fee + w m + extra) (F d m)

/-! ## Contract -/

namespace Draw

variable {s : Studio} (r : Draw s σ A) (l : Ink A → K)

structure Archive (P : Test s σ A) : Prop where
  deck : s.Deck view (film s l P)
  script : (r.scene l).Script view (film s l P)
  corr : Tested s P r.corr
  fee {d} : d.size ≤ s.cap → ∀ m i, P d m (fun b z => r.fee l d m b z.1 z.2 i)

structure Receipt (p : MI (s.Tag σ) → ℝ) (w : Ink A → ℝ) (v : ℝ) : Prop where
  corr : Salary s p w (s.fee - 1000*s.w + v) r.corr
  fee : Salary s p w (v - 1000*s.w) (r.fee l)
  lip {r' : Draw s σ A} {e} : r'.Fine → Salary s p w 0 r'.g →
    Salary s p w e (fun d m b a => r.g d m b a - r'.g d m b a) →
    Salary s p w (s.fee - 1000*s.w + v + e) (fun d m b a => r.corr d m b a - r'.corr d m b a) ∧
    Salary s p w (v - 1000*s.w + e) (fun d m b a => r.fee l d m b a - r'.fee l d m b a)

structure Law : Prop where
  valid : Ward.Valid (r.scene l)
  scene_sym (j) : s.Symm (r.scene l j).g
  vary {d} : d.size ≤ s.cap → ∀ j x,
    Ward.dot phi j (fun k => (r.scene l k).g d x) =
      encode s l (fun m => (KC.I * (l m : KC)) • r.g d m) j x
  encode_corr {d} : d.size ≤ s.cap → ∀ j,
    (r.scene l j).corr d = encode s l (r.corr d) j
  encode_fee {d} : d.size ≤ s.cap → ∀ j,
    Ward.bonus (r.scene l) phi j d = encode s l (r.fee l d) j
  regular_corr : Regular s s.w r.corr
  regular_fee : Regular s s.w (r.fee l)
  no_wave {d} : d.size ≤ s.cap → s.count s.wave d = 0 → r.corr d = 0 ∧ r.fee l d = 0
  quiet {b a} :
    (∀ ⦃d⦄, d.size ≤ s.cap → ∀ ⦃m⦄, m ≠ 0 → r.g d m b a = 0) →
    ∀ ⦃d⦄, d.size ≤ s.cap → ∀ m, r.fee l d m b a = 0
  sym_corr : Sym s r.corr
  real_corr : RealPair s r.g → RealPair s r.corr
  real_fee : RealPair s r.g → (∀ m, l m.flip = -l m) →
    ∀ ⦃d⦄, d.size ≤ s.cap → ∀ m b a x i,
      conj (r.fee l d m b a x i) = r.fee l (s.flip d) m.flip b a x i
  cov {a a' e} : s.Sync (still a) (still a') e → Cov s a a' e r.g →
    Cov s a a' e r.corr ∧
    ∀ ⦃d⦄, d.size ≤ s.cap → ∀ m b, r.fee l d m b a = Ward.pull e (r.fee l d m b a')
  filters {r' : Draw s σ A} {c} : r'.Fine → FilterMask c → Filters s c r.g r'.g →
    Filters s c r.corr r'.corr ∧ Filters s c (r.fee l) (r'.fee l)
  receipt {p w v} : s.Budget p → (∀ m n, w (m+n) = w m + w n) →
    Salary s p w 0 r.g → s.Premium p v → r.Receipt l p w v
  archive {P} : Proper s P → Tested s P r.g → r.Archive l P

end Draw

/-- Joint liftability, with some uniform bound, for an indexed family. -/
structure Joint {Z T : Type} [Reps Z T] (s : Studio)
    {V S : Type} [Prices V] [Reps V S] (F : Z → Card s σ A V) : Prop where
  bounded {d} : d.size ≤ s.cap → ∃ q, ∀ z, Price q (F z d)
  lifts {d} : d.size ≤ s.cap → ∀ b,
    Lifts (fun u : Z × Ink A × Sky × K4 => F u.1 d u.2.1 b u.2.2.1 u.2.2.2)

theorem Spin.zero (s : Studio) : Spin s (0 : Ink A → K) where
  lifts := .const _
  add _ _ := (zero_add _).symm
  price := Price.zero

end Ghost

open Ghost in
class GhostTheory : Prop where
  law [Zoom] {R A : Type} [Reps A R] [Tabular A] {s : Studio} {σ : Type} [Finite σ]
    (ws : Well s) {r : Draw s σ A} (hr : r.Fine) {l} (hl : Spin s l) : r.Law l
  joint [Zoom] {R A : Type} [Reps A R] [Tabular A] {s : Studio} {σ : Type} [Finite σ]
    {Z T : Type} [Reps Z T] [Tabular Z]
    (ws : Well s) (r : Z → Draw s σ A) (hr : ∀ z, (r z).Fine) (hg : Joint s (fun z => (r z).g))
    (l : Z → Ink A → K) (hl : ∀ z, Spin s (l z))
    (h : Lifts (fun u : Z × Ink A => l u.1 u.2)) :
    Joint s (fun z => (r z).corr) ∧ Joint s (fun z => (r z).fee (l z))

namespace Ghost.Well
export GhostTheory (law joint)
end Ghost.Well

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.J
