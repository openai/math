module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Solo.Stage
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Solo.Cyan
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.EE.Formal
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.BTreeCore

/-!
# One packet at a time

On a fixed `Scene` and with fixed band parameters, we work on a
`Line` — the squarefree experiment at a fixed phase shift. A family
of lines to integrate over is a `Lane`. No support information outside
this packet or even outside our slab is needed here.

* A line has a wave field for each set of legs, symmetric, head equal
  to background, top zero. We can use an ordinary polynomial of
  metric fields and form the Einstein density on it, as in `EE.Formal`.
* In each proper nonempty degree there is an exact fixed-point equation
  (`virtualStep` or `nullStep`), using the full metric coefficient and
  source, not just lower-degree products. In particular the null step
  runs a chord integral and includes initial-data correction.
* We assume qualitative control on the fields after taking out their
  individual oscillations: liftability, definite width and some price.
  In return we will get much more precise estimates, including for families
  along a stencil.
* Even when a phase is the product of many individual carrier phases,
  we only need its differentiation rule, not unstripped width. For
  the full payment we ask also for width. We allow detuning: momentum
  conservation holds at reference frequencies.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Solo

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

open ZoomCalc
open scoped Matrix

open SW.Rosen (Vec2)

variable [Zoom]

/-- Parameters shared among lines of a packet (or even across
packets, e.g. with different detuning). -/
structure Band (σ : Type) where
  v : σ → Vec2 KC
  refHz : σ → KC
  gauge : Finset σ → K4 → SW.Vec KC

/-- Solution data on one line. The input is in TT coordinates,
including the actual amplitude and tapers in the seed. `hz` is
the detuned frequency and `tune` the frequency used to set up
the TT solve (e.g. detuned or reference). -/
structure Line (σ : Type) where
  hz : σ → KC
  tune : σ → KC
  theta : σ → K4 → KC
  k : σ → K4 → SW.Vec KC
  input : σ → K4 → SW.Lane KC
  Y : Finset σ → MF

variable {σ : Type} [Fintype σ]

def Proper (I : Finset σ) : Prop :=
  0 < I.card ∧ I.card < Fintype.card σ

def Virtual (I : Finset σ) : Prop :=
  2 ≤ I.card ∧ I.card + 2 ≤ Fintype.card σ

/-- Complement of one leg. -/
def rest (i : σ) : Finset σ := by
  classical
  exact {i}ᶜ

namespace Band

variable (b : Band σ) (c : Scene)

/-- Reference momentum. -/
def mom (z : K4) (i : σ) : SW.Vec KC :=
  c.mom (b.v i) (b.refHz i) z

def total (I : Finset σ) (z : K4) : SW.Vec KC :=
  Tree.mom (b.mom c z) I

def sq (I : Finset σ) (z : K4) : KC :=
  SW.sq (c.u z) (b.total c I z)

def iq (I : Finset σ) (z : K4) : KC :=
  (b.sq c I z)⁻¹

/-- Band assumptions include scene assumptions. -/
structure Good : Prop where
  scene : c.Good
  size : Fintype.card σ = 24 ∨ Fintype.card σ = 2
  v : ∀ i, Price (-c.g) (b.v i)
  refHz : ∀ i, Price (-c.g) (b.refHz i)
  refHz_low : ∀ i, Low c.g (b.refHz i)
  conserve : ∀ ⦃z⦄, z ∈ c.D → b.total c Finset.univ z = 0
  gauge : ∀ ⦃I⦄, Virtual I → c.Gold (b.gauge I)
  gauge_pair : ∀ ⦃I z⦄, Virtual I → z ∈ c.D → b.total c I z ⬝ᵥ b.gauge I z = 1
  iq : ∀ ⦃I⦄, Virtual I → c.Gold (b.iq c I)
  sq_ne : ∀ ⦃I z⦄, Virtual I → z ∈ c.D → b.sq c I z ≠ 0

end Band

namespace Scene

variable (c : Scene)

/-- Enhancement for complements in the transaction. -/
def enh (I : Finset σ) : KC :=
  if I.card = 23 then c.n else 1

def virtualStep (z : K4) (p v : SW.Vec KC) (iq : KC) (y f : KM) : KM :=
  c.taper z • (SW.cut p v y - (c.ν z)⁻¹ • SW.virtual (c.m z) p v iq f)

def drive (v : Vec2 KC) (l : KC) (f : MF) (z : K4) : SW.Lane KC :=
  c.n • c.omega v l z (f z)

def nullStep (v : Vec2 KC) (l : KC) (y f : MF) (z : K4) (a : SW.Lane KC) : KM :=
  let p := c.mom v l z
  let r := SW.Rosen.gauge l⁻¹
  c.render v z a + c.taper z • (
    SW.cut p r (y z) - (c.ν z)⁻¹ • SW.complement (c.m z) p r (f z) -
    c.render v z (c.average (fun x => c.label v x (y x)) z + c.take (c.drive v l f) z))

end Scene

namespace Line

variable (l : Line σ) (c : Scene) (b : Band σ)

/-- Unstripped metric. -/
def series : Series σ MF :=
  Series.squarefree l.Y

def vol : Series σ (K4 → KC) :=
  EE.Formal.vol l.series c.μ

def density : Series σ MF :=
  EE.Formal.density (Series.C c.Λ) (l.vol c) l.series

/-- Unstripped density coefficient. -/
def F (I : Finset σ) : MF :=
  l.density c (MI.mark I)

/-- Unstripped inverse-metric coefficient. -/
def up (I : Finset σ) : MF :=
  EE.Formal.upper l.series (MI.mark I)

def phase (I : Finset σ) (z : K4) : KC :=
  ∏ i ∈ I, l.theta i z

/-- Total phase of packet. -/
def payment : K4 → KC :=
  l.phase Finset.univ

def factor (I : Finset σ) (z : K4) : KC :=
  l.phase I z * c.enh I

/-- Stripped fields; density divided also by carrier frequency squared. -/
def y (I : Finset σ) (z : K4) : KM :=
  (l.factor c I z)⁻¹ • l.Y I z

def f (I : Finset σ) (z : K4) : KM :=
  (l.factor c I z * c.n ^ 2)⁻¹ • l.F c I z

def u (I : Finset σ) (z : K4) : KM :=
  (l.factor c I z)⁻¹ • l.up I z

/-- Complement fields stripped instead by the carrier opposite
to that of the missing leg. -/
def yOpp (i : σ) (z : K4) : KM :=
  l.payment z • l.y c (rest i) z

def fOpp (i : σ) (z : K4) : KM :=
  l.payment z • l.f c (rest i) z

/-- Momentum at the detuned frequency. -/
def detune (i : σ) (z : K4) : SW.Vec KC :=
  c.mom (b.v i) (l.hz i) z

/-- Assumptions on phases and frequencies. -/
structure Pitch : Prop where
  hz : ∀ i, Price (-c.g) (l.hz i)
  hz_low : ∀ i, Low c.g (l.hz i)
  hz_sub : ∀ i, Price (c.N - c.p) (l.hz i - b.refHz i)
  tune : ∀ i, Price (-c.g) (l.tune i)
  tune_low : ∀ i, Low c.g (l.tune i)
  tune_sub : ∀ i, Price (c.N - c.p) (l.tune i - b.refHz i)
  theta : ∀ i, ∀ ⦃z⦄, z ∈ c.D → ExactPrice 0 (l.theta i z)
  lifts : ∀ i, LiftsOn (l.theta i) c.D
  hol : ∀ i, ∀ ⦃z⦄, z ∈ c.D → HolAt (l.theta i) z
  diff : ∀ i, ∀ ⦃z⦄, z ∈ c.D → ∀ j,
    Cal.D j (l.theta i) z = KC.I * c.n * l.k i z j * l.theta i z
  k : ∀ i, Width c.D c.R c.w (l.k i)
  k_lifts : ∀ i, LiftsOn (l.k i) c.D
  detune : ∀ i, ∀ ⦃z⦄, z ∈ c.D → Price (2 * c.N) (l.k i z - l.detune c b i z)
  payment : Width c.D c.R c.p l.payment

/-- All line assumptions. -/
structure Good : Prop where
  band : b.Good c
  pitch : l.Pitch c b
  input : ∀ i, ∀ ⦃z⦄, z ∈ c.D → Price (-c.p) (l.input i z)
  input_lifts : ∀ i, LiftsOn (l.input i) c.D
  bg : ∀ ⦃z⦄, z ∈ c.D → l.Y ∅ z = c.bg z
  top : ∀ ⦃z⦄, z ∈ c.D → l.Y Finset.univ z = 0
  symm : ∀ I, ∀ ⦃z⦄, z ∈ c.D → (l.Y I z).IsSymm
  y : ∀ ⦃I⦄, Proper I → ∃ p, Quality c.D c.R c.w p (l.y c I)
  virtual : ∀ ⦃I z⦄, Virtual I → z ∈ c.D →
    l.y c I z = c.virtualStep z (b.total c I z) (b.gauge I z) (b.iq c I z)
      (l.y c I z) (l.f c I z)
  single : ∀ i, ∀ ⦃z⦄, z ∈ c.D →
    l.y c {i} z = c.nullStep (b.v i) (l.tune i) (l.y c {i}) (l.f c {i}) z (l.input i z)
  opp : Fintype.card σ = 24 → ∀ i, ∀ ⦃z⦄, z ∈ c.D →
    l.yOpp c i z = c.nullStep (b.v i) (-l.tune i) (l.yOpp c i) (l.fOpp c i) z 0

/-! ### Leading fields

* `build` predicts `y` up to (but not including) enhanced channels,
  i.e., background, singleton and virtual.
* `echo` predicts `yOpp` (so it includes the payment).
-/

def seed (z : K4) (i : σ) : KM :=
  c.render (b.v i) z (l.input i z)

def build (z : K4) : Finset σ → KM :=
  Tree.build (c.m z) (b.mom c z) (l.seed c b z)
    (Tree.channel Finset.univ) (fun I => b.gauge I z)

def call (i : σ) (z : K4) : SW.Lane KC :=
  c.omega (b.v i) (-b.refHz i) z
    ((l.payment z * c.ν z) • Tree.current (b.mom c z) (l.build c b z) (rest i))

def echo (i : σ) (z : K4) : KM :=
  c.render (b.v i) z (- c.take (l.call c b i) z)

/-- Longitudinal constancy condition used for source recovery.
Here the derivative value is `Cal.D`, i.e. `difZ` with spatial basis
direction; on the plateau we will also see existence there. -/
def Flat (A : Set K4) : Prop :=
  ∀ i, ∀ ⦃z⦄, z ∈ A → Cal.D 3 (l.input i) z = 0

/-- Leafwise scaling. -/
def scale (a : σ → KC) : Line σ where
  hz := l.hz
  tune := l.tune
  theta := l.theta
  k := l.k
  input i z := a i • l.input i z
  Y I z := (∏ i ∈ I, a i) • l.Y I z

end Line

/-! ## Two kinds of families -/

/-- Stencil assumptions. Band and line may vary, but not scene.
Individual phases need have no regularity in the stencil. -/
structure Inked {ι : Type} [Fintype ι] (s : Swatch ι) (c : Scene)
    (b : ι → Band σ) (l : ι → Line σ) : Prop where
  good : ∀ t, (l t).Good c (b t)
  v : ∀ i, Cyan s (-c.g) (fun t => (b t).v i)
  refHz : ∀ i, Cyan s (-c.g) (fun t => (b t).refHz i)
  refHz_inv : ∀ i, Cyan s (-c.g) (fun t => ((b t).refHz i)⁻¹)
  gauge : ∀ ⦃I z⦄, Virtual I → z ∈ c.D → Cyan s (-c.g) (fun t => (b t).gauge I z)
  iq : ∀ ⦃I z⦄, Virtual I → z ∈ c.D → Cyan s (-c.g) (fun t => (b t).iq c I z)
  hz : ∀ i, Cyan s (c.N - c.p) (fun t => (l t).hz i - (b t).refHz i)
  tune : ∀ i, Cyan s (c.N - c.p) (fun t => (l t).tune i - (b t).refHz i)
  tune_inv : ∀ i, Cyan s (-c.g) (fun t => ((l t).tune i)⁻¹)
  detune : ∀ i, ∀ ⦃z⦄, z ∈ c.D →
    Cyan s (2 * c.N) (fun t => (l t).k i z - (l t).detune c (b t) i z)
  payment : ∀ ⦃z⦄, z ∈ c.D → Cyan s 0 (fun t => (l t).payment z)
  input : ∀ i, ∀ ⦃z⦄, z ∈ c.D → Cyan s (-c.p) (fun t => (l t).input i z)

/-- Family for phase averaging. -/
structure Lane (σ : Type) where
  rad : K
  line : K → Line σ

namespace Lane

variable (L : Lane σ) (c : Scene) (b : Band σ)

def window : Set K :=
  Set.Icc (-L.rad) L.rad

def strip : Set (K × K4) :=
  L.window ×ˢ c.D

/-- Interval averaging, without division by length. -/
def avg {A : Type} [AddCommGroup A] [Module K A] [Prices A] [Arcs A] [Cart A]
    (f : K → A) : A :=
  ∫ᶻ t in (-L.rad)..L.rad, f t

/-- Phase mean of the full density coefficient divided by frequency squared. -/
def mean (z : K4) : KM :=
  L.avg fun t => (c.n ^ 2)⁻¹ • (L.line t).F c Finset.univ z

structure Good : Prop where
  pos : 0 < L.rad
  rad : Price (-c.g) L.rad
  good : ∀ ⦃t⦄, t ∈ L.window → (L.line t).Good c b
  hz : ∀ i, LiftsOn (fun x => (L.line x.1).hz i) (L.strip c)
  tune : ∀ i, LiftsOn (fun x => (L.line x.1).tune i) (L.strip c)
  theta : ∀ i, LiftsOn (fun x => (L.line x.1).theta i x.2) (L.strip c)
  k : ∀ i, LiftsOn (fun x => (L.line x.1).k i x.2) (L.strip c)
  input : ∀ i, LiftsOn (fun x => (L.line x.1).input i x.2) (L.strip c)
  Y : ∀ I, LiftsOn (fun x => (L.line x.1).Y I x.2) (L.strip c)

end Lane

def axis (s : K) : K4 :=
  put 0 s

/-- Stronger geometry for suppression of transverse derivatives. -/
structure Scene.Still (c : Scene) (z : K4) (j : Fin 4) : Prop where
  bg : Price (2 * c.N) (Cal.D j c.bg z)
  μ : Price (2 * c.N) (Cal.D j c.μ z)
  Γ : Price (2 * c.N) (Cal.D j c.Γ z)
  G : Price (2 * c.N) (Cal.D j c.G z)
  pol : Price (2 * c.N) (Cal.D j c.pol z)
  amp : Price (2 * c.N) (Cal.D j c.amp z)

/-- Relate a transverse derivative to a phase derivative along `a`.
In particular `a=0` needs no phase regularity. -/
def Shift {A : Type} [Sub A] [SMul K A] [Prices A] (p : ℝ)
    (t a : K) (f : K → A) (d : A) : Prop :=
  ∃ d', HasDifZ f t a d' ∧ Price p (d - d')

namespace Lane

variable (L : Lane σ)

def Shifts {A : Type} [Sub A] [SMul K A] [Prices A] [Arcs A]
    (p : ℝ) (z : K4) (j : Fin 4) (a : K) (f : K → K4 → A) : Prop :=
  ∀ ⦃t⦄, t ∈ Set.Ioo (-L.rad) L.rad → Shift p t a (fun u => f u z) (Cal.D j (f t) z)

/-- Rich averaging, including endpoints and shift estimates. -/
structure Rich (c : Scene) (b : Band σ) : Prop where
  good : L.Good c b
  left : ∀ i, ∀ ⦃z⦄, z ∈ c.D → (L.line (-L.rad)).y c {i} z = 0
  right : ∀ i, ∀ ⦃z⦄, z ∈ c.D → (L.line L.rad).y c {i} z = 0
  still : ∀ ⦃s j⦄, axis s ∈ c.D → j ≠ 3 → c.Still (axis s) j
  shifts : ∀ ⦃s j⦄, axis s ∈ c.D → j ≠ 3 → ∃ a, ∀ i,
    L.Shifts (2 * c.N) (axis s) j a (fun t => (L.line t).y c {i}) ∧
    (Fintype.card σ = 24 → L.Shifts (2 * c.N) (axis s) j a (fun t => (L.line t).yOpp c i))

end Lane

/-! ## Subdomains for recovery and leading terms -/

namespace Scene

variable (c : Scene)

def clean (z : K4) : Prop :=
  ∀ s ∈ c.chord z, c.taper (put z s) = 1

/-- Background density. -/
def nom : MF :=
  EE.Spot.density c.Λ c.μ c.bg

/-- Region to recover all equations at proper labels and apply
Bianchi at the full label. Need no chord plateau hypothesis. -/
structure Quiet (A : Set K4) (q : ℝ) : Prop where
  sub : A ⊆ c.D
  stable : Stable A c.R c.w
  taper : ∀ ⦃z⦄, z ∈ A → c.taper z = 1
  nom : ∀ ⦃z⦄, z ∈ A → Price q (c.nom z)

end Scene

/-- Width just longitudinally, at a given point. -/
def Long {A : Type} [Arcs A] (p : ℝ) (z : K4) (f : K4 → A) : Prop :=
  Hol (fun s => f (put z s)) (disc p (z 3))

/-! ## Elementary helpers -/

section Degrees

omit [Zoom]

variable {I : Finset σ}

theorem rest_eq [DecidableEq σ] (i : σ) : rest i = {i}ᶜ := by
  ext; simp [rest]

theorem rest_card (i : σ) : (rest i).card = Fintype.card σ - 1 := by
  classical
  rw [rest_eq, Finset.card_compl, Finset.card_singleton]

theorem proper_iff : Proper I ↔ I ≠ ∅ ∧ I ≠ Finset.univ := by
  rw [Proper, Finset.card_pos, Finset.nonempty_iff_ne_empty]
  refine and_congr Iff.rfl ⟨fun h e => ?_, fun e => ?_⟩
  · rw [e, Finset.card_univ] at h
    exact lt_irrefl _ h
  · rw [← Finset.card_univ]
    exact Finset.card_lt_card <|
      Finset.ssubset_iff_subset_ne.mpr ⟨Finset.subset_univ _, e⟩

theorem Proper.ne_empty (h : Proper I) : I ≠ ∅ :=
  (proper_iff.mp h).1

theorem Proper.ne_univ (h : Proper I) : I ≠ Finset.univ :=
  (proper_iff.mp h).2

theorem Virtual.proper (h : Virtual I) : Proper I := by
  unfold Proper; unfold Virtual at h; omega

theorem Proper.cases (h : Proper I) (hs : Fintype.card σ = 24 ∨ Fintype.card σ = 2) :
    Virtual I ∨ (∃ i, I = {i}) ∨ (Fintype.card σ = 24 ∧ ∃ i, I = rest i) := by
  classical
  by_cases v : Virtual I
  · exact Or.inl v
  by_cases hj : I.card = 1
  · exact Or.inr (Or.inl (Finset.card_eq_one.mp hj))
  unfold Proper at h
  unfold Virtual at v
  have hx : Iᶜ.card = 1 := by rw [Finset.card_compl]; omega
  obtain ⟨i, hi⟩ := Finset.card_eq_one.mp hx
  exact Or.inr (Or.inr ⟨by omega, i, by rw [rest_eq, ← hi, compl_compl]⟩)

end Degrees

variable {b : Band σ} {c : Scene} {l : Line σ} {z : K4}

namespace Band.Good

theorem singleton (h : b.Good c) (i : σ) : Proper {i} := by
  rw [Proper, Finset.card_singleton]
  have := h.size; omega

theorem proper_rest (h : b.Good c) (i : σ) : Proper (rest i) := by
  rw [Proper, rest_card]
  have := h.size; omega

end Band.Good

theorem Line.Good.scene (h : l.Good c b) : c.Good :=
  h.band.scene

omit [Fintype σ] in
theorem Scene.Good.enh_ne (h : c.Good) (I : Finset σ) : c.enh I ≠ 0 := by
  unfold Scene.enh
  split
  · exact h.n.ne_zero
  · exact one_ne_zero

namespace Line.Good

theorem phase (h : l.Good c b) (hz : z ∈ c.D) (I : Finset σ) : ExactPrice 0 (l.phase I z) := by
  classical
  unfold Line.phase
  induction I using Finset.induction_on with
  | empty => rw [Finset.prod_empty]; exact ExactPrice.one
  | @insert i I hi ih =>
    rw [Finset.prod_insert hi]
    simpa only [add_zero] using (h.pitch.theta i hz).mul ih

theorem payment (h : l.Good c b) (hz : z ∈ c.D) : ExactPrice 0 (l.payment z) :=
  h.phase hz _

theorem factor_ne (h : l.Good c b) (hz : z ∈ c.D) (I : Finset σ) :
    l.factor c I z ≠ 0 :=
  mul_ne_zero (h.phase hz I).ne_zero (h.scene.enh_ne I)

theorem factor_y (h : l.Good c b) (hz : z ∈ c.D) (I : Finset σ) :
    l.factor c I z • l.y c I z = l.Y I z :=
  smul_inv_smul₀ (h.factor_ne hz I) _

theorem factor_f (h : l.Good c b) (hz : z ∈ c.D) (I : Finset σ) :
    (l.factor c I z * c.n ^ 2) • l.f c I z = l.F c I z :=
  smul_inv_smul₀ (mul_ne_zero (h.factor_ne hz I) (pow_ne_zero _ h.scene.n.ne_zero)) _

theorem factor_u (h : l.Good c b) (hz : z ∈ c.D) (I : Finset σ) :
    l.factor c I z • l.u c I z = l.up I z :=
  smul_inv_smul₀ (h.factor_ne hz I) _

end Line.Good

namespace Lane.Good

variable {L : Lane σ}

theorem zero (h : L.Good c b) : 0 ∈ L.window :=
  ⟨neg_nonpos.mpr h.pos.le, h.pos.le⟩

theorem le (h : L.Good c b) : -L.rad ≤ L.rad :=
  le_trans h.zero.1 h.zero.2

theorem box_set (h : L.Good c b) : (boxZ (-L.rad) L.rad).set = L.window :=
  (boxZ_set_k ..).trans (Set.uIcc_of_le h.le)

theorem band (h : L.Good c b) : b.Good c :=
  (h.good h.zero).band

theorem scene (h : L.Good c b) : c.Good :=
  h.band.scene

end Lane.Good

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Solo
