module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.F.Fan.Cast
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.FareWind
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseFourierTheory
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseArcTheory
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseIntegrationAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseElementary
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.KHullTheory
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseIntegrationDisc

/-!
# Local postcard for final splitting

For optics after fan splitting (ADS `demit`, "Optical"). Keep on a
small disc at a time:

* a list of allowed axial indices as a function of word length;
* carrier phase at each index;
* a "leap": how a primitive in the axial variable inverts transport
  to leading order.

See `Card.Printed`. This allows specialization of the clock spectators
to zero while still using axial inversion with price control.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.F.Fan

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section

noncomputable section

open ZoomCalc E.Place T.Glide
open scoped Matrix

variable [Zoom]

/-- Axial phase dictionary on a Cartesian disc. Phases in radians. -/
structure Card where
  label : ℕ → Set K
  phase : K → K4 → K

namespace Card

/-- A function of the axial spectator, in radians. -/
abbrev Ink := K → KC

def coeff (f : Ink) (j : K) : KC :=
  fourierCoeffZ (fun u => f (2*K.pi*u)) j

structure Regular (f : Ink) : Prop where
  turn (ζ : K) {z} : Turn z → f (ζ+z) = f ζ
  lifts : Lifts f

structure Primitive (g f : Ink) : Prop extends Regular g where
  coeff {j} : IntK j → coeff g j = coeff f j / (KC.I * ↑j)

variable {A : Type} [Arcs A] (c : Card)

/-- Spectrum restriction and demodulated regularity. -/
structure Raw (k : ℕ) (X : A → K4) (s : Set A) (f : A → Ink) : Prop where
  regular : ∀ z ∈ s, Regular (f z)
  supp : ∀ z ∈ s, ∀ {j}, IntK j → coeff (f z) j ≠ 0 → j ∈ c.label k
  hol {j} : IntK j → Hol
    (fun z => KC.phase (- c.phase j (X z)) * coeff (f z) j) s

/-- Use with momentum parameters. -/
abbrev Paint {n : ℕ} (k : ℕ) (s : Set (K4 × KV n)) :=
  c.Raw k Prod.fst s

/-- Axial pitch factor. F is the triangular orthonormal frame in
pocket coordinates. -/
def pitch (l : Lamp) (b : Ann K) (F : KMat 4 4) : K :=
  l.h * 3 / (b.pocketUnit * F 1 1)

/-- Leap at one site. -/
def Leap (l : Lamp) (b : Ann K) (q : K4) (r d : ℝ) : Prop :=
  let X := b.pocketChart q
  ∀ {k} {f g : K4 → Ink},
    c.Raw k id (disc r X) f →
    (∀ z ∈ disc r X, Primitive (g z) (f z)) →
    ∀ {p}, (∀ z ∈ disc r X, ∀ ζ, Price p (f z ζ)) →
    ∀ ζ,
      Price (p+r+d) (g X ζ) ∧
      ∀ {F}, Lamp.Triad (b.gPocket q) F →
      ∀ {v}, Price 0 v →
      Price (p + 0.29*d)
        (pitch l b F • difZ (fun y => g y ζ) X (difZ b.pocketChart q (F *ᵥ v)) -
          (v 0 - v 3) • (f X ζ - coeff (f X) 0))

/-- Regular dictionary on a disc. -/
structure Coherent (cap : ℕ) (D : Set K4) : Prop where
  mono : Monotone c.label
  bound : ∃ p, ∀ k, ∀ j ∈ c.label k, Price p j
  zero : 0 ∈ c.label 0
  phase_bound : ∃ p, ∀ k, ∀ j ∈ c.label k, ∀ x ∈ D, Price p (c.phase j x)
  phase_zero : c.phase 0 = 0
  hol {k j} : j ∈ c.label k → Hol (c.phase j) D
  neg {k j} : j ∈ c.label k →
    -j ∈ c.label k ∧ c.phase (-j) = -c.phase j
  add {k m i j} : i ∈ c.label k → j ∈ c.label m → k+m ≤ cap →
    i+j ∈ c.label (k+m) ∧ c.phase (i+j) = c.phase i + c.phase j

/-- Coherence and leap throughout a disc. -/
structure Printed (cap : ℕ) (l : Lamp) (b : Ann K) (X : K4) (r d : ℝ) : Prop
    extends c.Coherent cap (disc r X) where
  leap {q} : q ∈ b.pocketBand → b.pocketChart q ∈ disc r X → c.Leap l b q r d

/-! ## Issuance at final splitting -/

section
variable [Request] [Design] [Forecast] (y : Slip)

/-- Allowance for calculations on the Ledger. -/
abbrev allowance := y.page.v 241.4

/-- Width parameter when depth has price p. -/
abbrev radius (p : ℝ) := p + 6 * d y

def pocketOver (b : Ann K) (D : Set K4) : Set K4 :=
  {q | q ∈ b.pocketBand ∧ b.pocketChart q ∈ D}

/-- A card c records the ledger at fixed time spectator τ,
and any coat (near the top of the belt).

The condition for the latter uses a whole band in pocket coordinates
containing **all** preimages of the disc in `pocketBand`.
As usual we take passive clock = 0. -/
structure Records (b : Ann K) (C : Cast) (t : Ledger) (τ : K) (X : K4) (p : ℝ) : Prop
    extends c.Printed (allowance y) C.lamp b X (radius y p) (d y) where
  width {k j} : j ∈ c.label k → Hol (fun z => KC.phase (c.phase j z))
    (disc (y.f * Design.c 75) X)
  ledger {m : MI Unit} {f} : m.size ≤ allowance y → t m f → ∀ v,
    c.Raw m.size id (disc (radius y p) X)
      (fun z ζ => f () (![τ, ζ, v], z))
  coat : 0.5e-10 * y.nextDial.Ldiam ≤ b.level X →
    ∀ {band f}, pocketOver b (disc (radius y p) X) ⊆ band →
      C.Coat y b band f → ∀ v,
      (∀ z ∈ disc (radius y p) X, Lifts (fun ζ => f 0 ![τ, ζ, v] z)) →
        c.Raw 1 id (disc (radius y p) X)
          (fun z ζ => f 0 ![τ, ζ, v] z)

/-- Cards recording the ledger across a belt. -/
def Issue (b : Ann K) (C : Cast) (t : Ledger) : Prop :=
  ∀ (τ : K) (X : K4),
    mon (0.273 * (y.f * dgamma y.page)) ≤ b.level X →
    b.level X ≤ 1e-9 * y.nextDial.Ldiam →
    ∀ p, ExactPrice p (b.level X) →
    ∃ c : Card, c.Records y b C t τ X p

end

/-! ## Toolkit -/

open scoped ComplexConjugate
open Set

section
variable {f g : Ink}

/-- Change to turns. -/
def beat (f : Ink) : Ink := fun u => f (2*K.pi*u)

lemma Regular.lifts_beat (hf : Regular f) : Lifts (beat f) :=
  hf.lifts.comp (.mul (.const _) .id) (fun _ _ => trivial)

private lemma nz : 2*K.pi ≠ 0 := (mul_pos zero_lt_two K.pi_pos).ne'

lemma Regular.periodic (hf : Regular f) : PeriodicZ (beat f) := by
  intro u v hv
  rw [beat, mul_add]
  exact hf.turn _ (by rw [Turn, mul_div_cancel_left₀ _ nz]; exact cartInt_k.mp hv)

lemma beat_div (f : Ink) (ζ) : beat f (ζ/(2*K.pi)) = f ζ := by
  rw [beat, mul_div_cancel₀ _ nz]

lemma Regular.of_beat (l : Lifts (beat f)) (p : PeriodicZ (beat f)) :
    Regular f where
  turn ζ z t := by
    rw [← beat_div f (ζ+z), ← beat_div f ζ, add_div, p _ _ (cartInt_k.mpr t)]
  lifts := by
    have e : Lifts (fun ζ : K => ζ/(2*K.pi)) := by
      simp only [div_eq_mul_inv]
      exact .mul .id (.const _)
    exact (l.comp e (fun _ _ => trivial)).congr fun ζ _ => beat_div f ζ

lemma Regular.add (hf : Regular f) (hg : Regular g) :
    Regular (fun ζ => f ζ + g ζ) where
  turn _ _ t := by rw [hf.turn _ t, hg.turn _ t]
  lifts := hf.lifts.add hg.lifts

lemma Regular.mul (hf : Regular f) (hg : Regular g) :
    Regular (fun ζ => f ζ * g ζ) where
  turn _ _ t := by rw [hf.turn _ t, hg.turn _ t]
  lifts := hf.lifts.mul hg.lifts

lemma Regular.conj (hf : Regular f) : Regular (fun ζ => conj (f ζ)) where
  turn _ _ t := by rw [hf.turn _ t]
  lifts := hf.lifts.conj

lemma Regular.const (c : KC) : Regular (fun _ => c) := ⟨fun _ _ _ => rfl, .const _⟩

lemma coeff_add (f g : Ink) (j) : coeff (fun ζ => f ζ + g ζ) j = coeff f j + coeff g j :=
  fourierCoeffZ_add (beat f) (beat g) j

lemma coeff_const_mul (b : KC) (f : Ink) (j) :
    coeff (fun ζ => b * f ζ) j = b * coeff f j := fourierCoeffZ_smul b (beat f) j

lemma coeff_conj (f : Ink) (j) : coeff (fun ζ => conj (f ζ)) j = conj (coeff f (-j)) := by
  unfold coeff
  rw [conj_fourierCoeffZ, neg_neg]

lemma coeff_zero (j) : coeff (fun _ => 0) j = 0 := fourierCoeffZ_zero j

variable [FourierTheory]

lemma Regular.unique (hf : Regular f) (hg : Regular g)
    (h : ∀ j, IntK j → coeff f j = coeff g j) : f = g := by
  funext ζ
  rw [← beat_div f ζ, ← beat_div g ζ]
  exact congrFun (fourierCoeffZ_inj hf.lifts_beat hf.periodic hg.lifts_beat hg.periodic
    (fun j hj => h j (cartInt_k.mp hj))) _

lemma Regular.lifts_coeff (hf : Regular f) : Lifts (coeff f) :=
  lifts_fourierCoeffZ hf.lifts_beat

lemma Regular.price_coeff (hf : Regular f) {p} (h : ∀ ζ, Price p (f ζ)) (j) :
    Price p (coeff f j) :=
  price_fourierCoeffZ (hf.lifts_beat.mono (subset_univ _)) (fun _ _ => h _) _

lemma coeff_const (c : KC) {j} (hj : IntK j) :
    coeff (fun _ => c) j = if j = 0 then c else 0 :=
  (fourierCoeffZ_const c (cartInt_k.mpr hj)).trans (by split_ifs <;> rfl)

lemma Regular.coeff_mul (hf : Regular f) (hg : Regular g)
    (sf : GridSupportZ (coeff f)) {j} (hj : IntK j) :
    coeff (fun ζ => f ζ * g ζ) j =
      ∫ᶻ i, coeff f i * coeff g (j-i) ∂gridZ :=
  fourierCoeffZ_mul hf.lifts_beat hf.periodic hg.lifts_beat hg.periodic sf
    (cartInt_k.mpr hj)

lemma arc_iff_coeff {f : K → Ink} (hf : ∀ t ∈ delta, Regular (f t)) :
    (∀ ζ, Arc (fun t => f t ζ)) ↔ ∀ j, IntK j → Arc (fun t => coeff (f t) j) := by
  have e := arc_iff_fourierCoeffZ (fun t ht => (hf t ht).lifts_beat)
    (fun t ht => (hf t ht).periodic)
  simp only [cartInt_k] at e
  refine Iff.trans ⟨fun h _ => h _, fun h ζ => ?_⟩ e
  exact (h (ζ/(2*K.pi))).congr fun _ _ => beat_div _ _

lemma hol_iff_coeff {s : Set A} {f : A → Ink} (hf : ∀ x ∈ s, Regular (f x)) :
    (∀ ζ, Hol (fun x => f x ζ) s) ↔ ∀ j, IntK j → Hol (fun x => coeff (f x) j) s :=
  ⟨fun h j hj _ ha m => (arc_iff_coeff (fun _ ht => hf _ (m ht))).1
    (fun ζ => h ζ ha m) j hj, fun h ζ _ ha m =>
    (arc_iff_coeff (fun _ ht => hf _ (m ht))).2 (fun j hj => h j hj ha m) ζ⟩

end

/-- Synthesis in radians. -/
def synth (g : K → KC) (ζ : K) : KC :=
  synthZ g (ζ/(2*K.pi))

lemma beat_synth (g) : beat (synth g) = synthZ g :=
  funext fun u => by rw [beat, synth, mul_div_cancel_left₀ _ nz]

lemma regular_synth [FourierTheory] {g} (l : LiftsOn g gridZ.set) (s : GridSupportZ g) :
    Regular (synth g) := by
  apply Regular.of_beat <;> rw [beat_synth]
  · exact lifts_synthZ l s
  · exact periodicZ_synthZ g

lemma coeff_synth [FourierTheory] {g} (l : LiftsOn g gridZ.set) (s : GridSupportZ g)
    {j} (hj : IntK j) : coeff (synth g) j = g j := by
  change fourierCoeffZ (beat (synth g)) j = _
  rw [beat_synth, fourierCoeffZ_synthZ l s (cartInt_k.mpr hj)]

lemma Regular.synth_coeff [FourierTheory] {f} (hf : Regular f) (s : GridSupportZ (coeff f)) :
    synth (coeff f) = f := by
  funext ζ
  have e : synthZ (coeff f) = beat f :=
    synthZ_fourierCoeffZ hf.lifts_beat hf.periodic s
  rw [synth, e, beat_div]

def antideriv (f : Ink) : Ink := synth fun j => coeff f j / (KC.I * ↑j)

lemma Regular.antideriv_spec [FourierTheory] {f} (hf : Regular f)
    (s : GridSupportZ (coeff f)) : Primitive (antideriv f) f := by
  let d := coeff (fun _ => 1)
  have hd : Lifts d := (Regular.const 1).lifts_coeff
  have nz : ∀ j ∈ gridZ.set, KC.I * ↑(j : K) + d j ≠ 0 := by
    intro j hj
    rw [show d _ = _ from coeff_const _ (cartInt_k.mp hj)]
    split_ifs with h
    · simp [h]
    · rw [add_zero]; exact mul_ne_zero KC.I_ne_zero (by simpa using h)
  have l : LiftsOn (fun j => coeff f j / (KC.I * ↑j)) gridZ.set := by
    refine ((((hf.lifts_coeff.mul ((LiftsOn.const 1).sub hd)).mono (subset_univ _)).div
      (((LiftsOn.const KC.I).mul LiftsOn.id.ofK).add (hd.mono (subset_univ _))) nz).congr ?_)
    intro j hj
    dsimp only
    rw [show d _ = _ from coeff_const _ (cartInt_k.mp hj)]
    split_ifs with h
    · simp [h]
    · simp
  have t : GridSupportZ (fun j => coeff f j / (KC.I * ↑j)) :=
    s.imp fun _ h i hi hn => h i hi (fun e => hn (by dsimp only; rw [e, zero_div]))
  exact ⟨regular_synth l t, fun hj => coeff_synth l t hj⟩

/-! ### Algebra -/

namespace Raw

variable {c} {X : A → K4} {s t : Set A} {k m cap : ℕ}
variable {f g : A → Ink} {D : Set K4}

lemma mono (hf : c.Raw k X s f) (h : t ⊆ s) : c.Raw k X t f where
  regular z hz := hf.regular z (h hz)
  supp z hz := hf.supp z (h hz)
  hol hj := (hf.hol hj).mono h

lemma congr (hf : c.Raw k X s f) (h : EqOn f g s) : c.Raw k X s g where
  regular _ hz := (h hz) ▸ hf.regular _ hz
  supp _ hz _ hj := (h hz) ▸ hf.supp _ hz hj
  hol hj := (hf.hol hj).congr fun _ hz => by dsimp only; rw [h hz]

lemma comp {B : Type} [Arcs B] {a : B → A} {t : Set B}
    (hf : c.Raw k X s f) (ha : Hol a t) (m : MapsTo a t s) :
    c.Raw k (fun z => X (a z)) t (fun z => f (a z)) where
  regular _ hz := hf.regular _ (m hz)
  supp _ hz := hf.supp _ (m hz)
  hol hj := (hf.hol hj).comp ha m

lemma coeff_zero_of (hf : c.Raw k X s f) {j} (hj : IntK j)
    (n : j ∉ c.label k) {z} (hz : z ∈ s) : coeff (f z) j = 0 :=
  not_ne_iff.mp fun h => n (hf.supp z hz hj h)

lemma widen (hf : c.Raw k X s f) (C : c.Coherent cap D) (h : k ≤ m) :
    c.Raw m X s f := {hf with supp := fun _ hz _ hj n => C.mono h (hf.supp _ hz hj n)}

lemma grid (hf : c.Raw k X s f) (C : c.Coherent cap D) {z} (hz : z ∈ s) :
    GridSupportZ (coeff (f z)) :=
  C.bound.imp fun _ h _ hj n => h _ _ (hf.supp _ hz (cartInt_k.mp hj) n)

lemma add (hf : c.Raw k X s f) (hg : c.Raw k X s g) :
    c.Raw k X s (fun z ζ => f z ζ + g z ζ) where
  regular z hz := (hf.regular z hz).add (hg.regular z hz)
  supp z hz j hj n := by
    by_contra h
    exact n (by
      rw [coeff_add, hf.coeff_zero_of hj h hz, hg.coeff_zero_of hj h hz, add_zero])
  hol hj := ((hf.hol hj).add (hg.hol hj)).congr fun _ _ => by
    dsimp only; rw [coeff_add, mul_add]

lemma zero : c.Raw k X s (fun _ _ => 0) where
  regular _ _ := .const _
  supp _ _ j _ n := (n (coeff_zero j)).elim
  hol _ := by simp only [coeff_zero, mul_zero]; exact .const _

lemma sum {ι : Type*} {f : A → K → ι → KC} {I : Finset ι}
    (h : ∀ i ∈ I, c.Raw k X s (fun z ζ => f z ζ i)) :
    c.Raw k X s (fun z ζ => ∑ i ∈ I, f z ζ i) := by
  classical
  induction I using Finset.induction_on with
  | empty => simp only [Finset.sum_empty]; exact zero
  | insert _ _ ne ih =>
    simp only [Finset.sum_insert ne]
    exact (h _ (Finset.mem_insert_self ..)).add
      (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

lemma scalar [FourierTheory] {a : A → KC} (C : c.Coherent cap D) (ha : Hol a s) :
    c.Raw k X s (fun z _ => a z) where
  regular _ _ := .const _
  supp _ _ j hj n := by
    rw [coeff_const _ hj] at n
    split_ifs at n with h
    · exact h.symm ▸ C.mono (Nat.zero_le k) C.zero
    · exact (n rfl).elim
  hol {j} hj := by
    simp only [coeff_const _ hj]
    by_cases e : j = 0
    · simpa [e, C.phase_zero]
    · simp only [ite_eq_right e, mul_zero]; exact .const _

lemma schur (hf : c.Raw k X s f) (m : K → A → KC)
    (hm : ∀ j, IntK j → Hol (m j) s)
    (hg : ∀ z ∈ s, Regular (g z))
    (e : ∀ z ∈ s, ∀ j, IntK j → coeff (g z) j = m j z * coeff (f z) j) :
    c.Raw k X s g where
  regular := hg
  supp z hz j hj n := hf.supp z hz hj fun h => n (by rw [e z hz j hj, h, mul_zero])
  hol {j} hj := ((hm j hj).mul (hf.hol hj)).congr fun z hz => by
    dsimp only; rw [e z hz j hj, mul_left_comm]

lemma scalar_mul {a : A → KC} (ha : Hol a s) (hf : c.Raw k X s f) :
    c.Raw k X s (fun z ζ => a z * f z ζ) :=
  hf.schur (fun _ => a) (fun _ _ => ha) (fun _ hz => .mul (.const _) (hf.regular _ hz))
    (fun _ _ _ _ => coeff_const_mul ..)

lemma neg (hf : c.Raw k X s f) : c.Raw k X s (fun z ζ => - f z ζ) := by
  simpa using hf.scalar_mul (.const (-1))

lemma sub (hf : c.Raw k X s f) (hg : c.Raw k X s g) :
    c.Raw k X s (fun z ζ => f z ζ - g z ζ) := by
  simp only [sub_eq_add_neg]
  exact hf.add hg.neg

lemma hol_mean (hf : c.Raw k X s f) (C : c.Coherent cap D) :
    Hol (fun z => coeff (f z) 0) s := by
  simpa [C.phase_zero] using hf.hol IntK.zero

lemma prim (hf : c.Raw k X s f) (h : ∀ z ∈ s, Primitive (g z) (f z)) :
    c.Raw k X s g :=
  hf.schur (fun j _ => (KC.I * ↑j)⁻¹) (fun _ _ => .const _) (fun z hz => (h z hz).toRegular)
    (fun z hz _ hj => by rw [(h z hz).coeff hj, div_eq_mul_inv, mul_comm])

lemma antideriv_spec [FourierTheory] (hf : c.Raw k X s f) (C : c.Coherent cap D)
    {z} (hz : z ∈ s) : Primitive (antideriv (f z)) (f z) :=
  (hf.regular z hz).antideriv_spec (hf.grid C hz)

lemma antideriv [FourierTheory] (hf : c.Raw k X s f) (C : c.Coherent cap D) :
    c.Raw k X s (fun z => antideriv (f z)) :=
  hf.prim fun _ hz => hf.antideriv_spec C hz

private lemma hol_conj {g : A → KC} (h : Hol g s) :
    Hol (fun z => conj (g z)) s :=
  h.linear (starLinearEquiv K (A := KC)).toLinearMap

lemma «conj» (hf : c.Raw k X s f) (C : c.Coherent cap D) :
    c.Raw k X s (fun z ζ => conj (f z ζ)) where
  regular z hz := (hf.regular z hz).conj
  supp z hz j hj n := by
    simpa only [neg_neg] using (C.neg (hf.supp z hz hj.neg
      (fun e => n (by rw [coeff_conj, e, map_zero])))).1
  hol {j} hj := (hol_conj (hf.hol hj.neg)).congr fun z hz => by
    dsimp only
    rw [coeff_conj, map_mul, KC.conj_phase]
    by_cases n : -j ∈ c.label k
    · rw [(C.neg (show j ∈ c.label k by simpa using (C.neg n).1)).2, Pi.neg_apply, neg_neg]
    · rw [hf.coeff_zero_of hj.neg n hz, map_zero, mul_zero, mul_zero]

lemma mul [FourierTheory] [IntegrationTheory] (hf : c.Raw k X s f) (hg : c.Raw m X s g)
    (C : c.Coherent cap D) (h : k+m ≤ cap) :
    c.Raw (k+m) X s (fun z ζ => f z ζ * g z ζ) where
  regular z hz := (hf.regular z hz).mul (hg.regular z hz)
  supp z hz j hj n := by
    rw [(hf.regular z hz).coeff_mul (hg.regular z hz) (hf.grid C hz) hj] at n
    by_contra no
    refine n ((integralZ_congr' (g := fun _ => 0) ?_).trans (integralZ_zero _))
    intro i hi
    have hi := cartInt_k.mp hi
    by_contra e
    obtain ⟨l,r⟩ := mul_ne_zero_iff.mp e
    exact no (by simpa using (C.add (hf.supp z hz hi l) (hg.supp z hz (hj.sub hi) r) h).1)
  hol {j} hj := by
    let F (z : A) i := KC.phase (- c.phase j (X z)) * (coeff (f z) i * coeff (g z) (j-i))
    refine (hol_integralZ (f := F) (μ := gridZ) ?_ ?_).congr ?_
    · intro i hi
      have hi := cartInt_k.mp hi
      refine ((hf.hol hi).mul (hg.hol (hj.sub hi))).congr ?_
      intro z hz
      dsimp only [F]
      rw [mul_mul_mul_comm, ← KC.phase_add]
      by_cases n : coeff (f z) i * coeff (g z) (j-i) = 0
      · rw [n, mul_zero, mul_zero]
      obtain ⟨l,r⟩ := mul_ne_zero_iff.mp n
      have e := (C.add (hf.supp z hz hi l) (hg.supp z hz (hj.sub hi) r) h).2
      rw [add_sub_cancel] at e
      rw [e, Pi.add_apply, neg_add]
    · intro z hz
      apply LiftsOn.integrable_gridZ
      · exact .mul (.const _) (.mul
          ((hf.regular z hz).lifts_coeff.mono (subset_univ _))
          ((hg.regular z hz).lifts_coeff.comp (.sub (.const _) .id) (fun _ _ => trivial)))
      · obtain ⟨p,hp⟩ := hf.grid C hz
        exact ⟨p, fun i hi n => hp i hi fun e => n (by simp [F,e])⟩
    · intro z hz
      dsimp only
      rw [(hf.regular z hz).coeff_mul (hg.regular z hz) (hf.grid C hz) hj]
      exact (map_integralZ gridZ _ (LinearMap.mul K KC _)).symm

lemma hol_coeff_of (hf : c.Raw k X s f)
    (h : ∀ j ∈ c.label k, Hol (fun z => KC.phase (c.phase j (X z))) s)
    (j) (hj : IntK j) : Hol (fun z => coeff (f z) j) s := by
  by_cases l : j ∈ c.label k
  · refine ((h j l).mul (hf.hol hj)).congr fun z _ => ?_
    dsimp only; rw [← mul_assoc, ← KC.phase_add, add_neg_cancel, KC.phase_zero, one_mul]
  · exact (Hol.const 0).congr fun _ hz => (hf.coeff_zero_of hj l hz).symm

lemma hol_of [FourierTheory] (hf : c.Raw k X s f)
    (h : ∀ j ∈ c.label k, Hol (fun z => KC.phase (c.phase j (X z))) s) (ζ) :
    Hol (fun z => f z ζ) s := (hol_iff_coeff hf.regular).2 (hf.hol_coeff_of h) ζ

lemma hol_pure [FourierTheory] {x : K4} (hf : c.Raw k (fun _ => x) s f)
    (ζ : K) : Hol (fun z => f z ζ) s :=
  hf.hol_of (fun _ _ => .const _) ζ

lemma of_flat [FourierTheory] [ArcTheory] {B : Type} [Arcs B] {t : Set B} {f : A × B → Ink}
    (h : ∀ b ∈ t, c.Raw k X s (fun a => f (a,b)))
    (v : ∀ a ∈ s, ∀ ζ, Hol (fun b => f (a,b) ζ) t) :
    c.Raw k (fun z => X z.1) (s ×ˢ t) f where
  regular _ hz := (h _ hz.2).regular _ hz.1
  supp _ hz := (h _ hz.2).supp _ hz.1
  hol {j} hj := hol_prod (fun a ha => (Hol.const (KC.phase (-c.phase j (X a)))).mul
    ((hol_iff_coeff (fun b hb => (h b hb).regular a ha)).1 (v a ha) _ hj))
    (fun _ hb => (h _ hb).hol hj)

/-! ### Local calculus

A thin-enough disc controls all phases simultaneously. On it, raw
coefficients are holomorphic before demodulation as well.
-/

variable [AddCommGroup A] [Module K A] [Prices A] [Cart A]
variable [ArcTheory] [ElemTheory]

lemma thin (hf : c.Raw k X s f) (C : c.Coherent cap D) (hX : Hol X s)
    (m : MapsTo X s D) {z} (hz : NearZ z s) :
    ∃ t, NearZ z t ∧ t ⊆ s ∧ ∀ j, IntK j → Hol (fun y => coeff (f y) j) t := by
  obtain ⟨p,hp⟩ := C.phase_bound
  obtain ⟨r,hr⟩ := hz
  let t := disc (max r (r-p)) z
  have ht : t ⊆ disc r z := disc_anti (le_max_left ..)
  have ht' := ht.trans hr
  refine ⟨t, .disc .., ht', (hf.mono ht').hol_coeff_of fun j l => ?_⟩
  have h := (C.hol l).comp hX m
  refine (hol_phase (c.phase j (X z))).comp (h.mono ht') fun y hy => ?_
  have a := (h.mono hr).high_sub_disc (fun _ ha => hp k j l _ (m (hr ha)))
    (ht hy) mem_disc_self (mem_disc.mp (disc_anti (le_max_right ..) hy))
  rwa [add_sub_cancel, sub_self] at a

variable [FourierTheory]

lemma holAt (hf : c.Raw k X s f) (C : c.Coherent cap D) (hX : Hol X s)
    (m : MapsTo X s D) {z} (hz : NearZ z s) (ζ) :
    HolAt (fun y => f y ζ) z :=
  let ⟨_,ht,sub,e⟩ := hf.thin C hX m hz
  ((hol_iff_coeff (hf.mono sub).regular).2 e ζ).atZ ht

variable [IntegrationTheory]

lemma dif_regular (hf : c.Raw k X s f) (C : c.Coherent cap D) (hX : Hol X s)
    (m : MapsTo X s D) {z} (hz : NearZ z s) (v : A) :
    Regular (fun ζ => difZ (fun y => f y ζ) z v) ∧
      ∀ j, IntK j → coeff (fun ζ => difZ (fun y => f y ζ) z v) j =
        difZ (fun y => coeff (f y) j) z v := by
  obtain ⟨t,ht,sub,h⟩ := hf.thin C hX m hz
  have gi : ∀ y ∈ t, IntegrableZ (coeff (f y)) gridZ :=
    fun _ hy => ((hf.regular _ (sub hy)).lifts_coeff.mono (subset_univ _)).integrable_gridZ
      (hf.grid C (sub hy))
  let G j := difZ (fun y => coeff (f y) j) z v
  have i : IntegrableZ G gridZ := integrableZ_difZ_hol (μ := gridZ)
    (fun j hj => h j (cartInt_k.mp hj)) gi ht v
  have e : (fun ζ => difZ (fun y => f y ζ) z v) = synth G := by
    funext ζ
    let u := ζ/(2*K.pi)
    have lift : Lifts (fun j => waveZ j u) := by
      simp only [waveZ, pairZ_k]
      exact (LiftsOn.id.mul (.const _)).wave
    have dd := hasDifZ_integralZ_hol (μ := gridZ)
      (fun j hj => (Hol.const (waveZ j u)).mul (h j (cartInt_k.mp hj)))
      (fun y hy => (gi y hy).mul_left (lift.mono (subset_univ _))) ht v
    refine ((dd.congr (g := fun y => f y ζ) ?_).difZ).trans ?_
    · filter_upwards [mem_nhdsZ.mpr hz] with y hy
      have e := congrFun ((hf.regular y hy).synth_coeff (hf.grid C hy)) ζ
      rwa [synth, synthZ_apply] at e
    · rw [synth, synthZ_apply]
      exact integralZ_congr fun j hj =>
        ((h j (cartInt_k.mp hj)).atZ ht).difZ_linear (LinearMap.mul K KC (waveZ j u)) v
  rw [e]
  exact ⟨regular_synth i.lifts i.grid_bound, fun _ => coeff_synth i.lifts i.grid_bound⟩

lemma coeff_dif (hf : c.Raw k X s f) (C : c.Coherent cap D) (hX : Hol X s)
    (m : MapsTo X s D) {z} (hz : NearZ z s) (v : A)
    {j} (hj : IntK j) (l : j ∈ c.label k) :
    let ph y := c.phase j (X y)
    let B y := KC.phase (-ph y) * coeff (f y) j
    KC.phase (-ph z) * coeff (fun ζ => difZ (fun y => f y ζ) z v) j =
      difZ B z v + KC.I * ↑(difZ ph z v) * B z := by
  intro ph B
  rw [(hf.dif_regular C hX m hz v).2 j hj]
  obtain ⟨_,ht,_,h⟩ := hf.thin C hX m hz
  have d := ((((C.hol l).comp hX m).atZ hz).hasDifZ v).neg.phase
  dsimp only [B, ph]
  rw [(d.mul (((h j hj).atZ ht).hasDifZ v)).difZ, KC.ofK_neg]
  ring

lemma dif (hf : c.Raw k X s f) (C : c.Coherent cap D) (hX : Hol X s)
    (m : MapsTo X s D) (w : WideZ s) (v : A) :
    c.Raw k X s (fun z ζ => difZ (fun y => f y ζ) z v) := by
  have zero : ∀ j, IntK j → j ∉ c.label k → ∀ z ∈ s,
      coeff (fun ζ => difZ (fun y => f y ζ) z v) j = 0 := by
    intro j hj n z hz
    rw [(hf.dif_regular C hX m (w.near hz) v).2 j hj]
    refine (difZ_congr (g := fun _ => 0) ?_ v).trans (difZ_const ..)
    filter_upwards [mem_nhdsZ.mpr (w.near hz)] with y hy
    exact hf.coeff_zero_of hj n hy
  refine ⟨fun _ hz => (hf.dif_regular C hX m (w.near hz) v).1,
    fun z hz j hj e => by_contra fun n => e (zero j hj n z hz), ?_⟩
  intro j hj
  by_cases l : j ∈ c.label k
  · let d := (((C.hol l).comp hX m).hol_difZ_const w v).linear (Algebra.linearMap K KC)
    exact (((hf.hol hj).hol_difZ_const w v).add
      (((Hol.const KC.I).mul d).mul (hf.hol hj))).congr
        fun _ hz => (hf.coeff_dif C hX m (w.near hz) v hj l).symm
  · exact (Hol.const 0).congr fun z hz => by dsimp only; rw [zero j hj l z hz, mul_zero]

end Raw

/-! ### Testing on hull atoms -/

section
open Hull Filter

variable [HullTheory]
variable {β Y R : Type} [AddCommGroup Y] [Module K Y] [Prices Y] [Arcs Y] [Cart Y]
  [Reps Y R] [AddCommGroup R] [Module ℝ R] [RepsCart Y R]

/-- Test an arbitrary twisted arc of values. The path and multiplier
needn't themselves be arcs; only the parameter `b` must be fixed. -/
lemma stable_arc_test [ArcTheory] [IntegrationTheory] (b : β) (y : K → Y) (w : K → KC) :
    Stable (fun f => Good f ∧ Arc (fun t => w t * f b (y t))) where
  good h := h.1
  zero := ⟨stable_good.zero, by simp only [Pi.zero_apply, mul_zero]; exact .const _⟩
  add h k := ⟨stable_good.add h.1 k.1, (h.2.add k.2).congr fun _ _ => (mul_add ..).symm⟩
  smul z h := ⟨stable_good.smul z h.1, ((Arc.const z).mul h.2).congr
    fun _ _ => mul_left_comm ..⟩
  limNet := by
    intro I l _ F f net h
    refine ⟨stable_good.limNet net (fun i => (h i).1), ?_⟩
    choose i g using fun n : ℕ => (net b n (-n)).exists
    refine arc_of_convs (fun n => (h (i n)).2) ?_
    intro t _ p
    obtain ⟨a,ha⟩ := exists_price (w t)
    obtain ⟨q,hq⟩ := exists_price (y t)
    filter_upwards [tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop (p-a)),
      tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop (-q))] with n hn hq'
    rw [← mul_sub]
    exact (ha.mul (g n _ (hq.mono (neg_le.mp hq')))).mono (sub_le_iff_le_add'.mp hn)
  integral := by
    intro I J _ μ _ F joint h
    refine ⟨stable_good.integral joint (fun i hi => (h i hi).1), ?_⟩
    refine (arc_integralZ_finite (μ := μ) (fun i hi => (h i hi).2)
      (fun t _ => .mul (.const _) ((joint b).comp (.pair .id (.const _))
        (fun _ hi => ⟨hi,trivial⟩)))).congr ?_
    intro t _
    exact (map_integralZ μ (fun i => F i b (y t)) (LinearMap.mul K KC (w t))).symm

lemma normal_coeff [IntegrationTheory] {X S : Type} [AddCommGroup X] [Module K X] [Prices X] [Arcs X] [Cart X]
    [Reps X S] [AddCommGroup S] [Module ℝ S] [RepsCart X S] {u : Y → K → X}
    (lu : Lifts (Function.uncurry u)) (j) :
    IsNormal (fun f (b : β) y => coeff (fun ζ => f b (u y ζ)) j) := by
  simp only [coeff, fourierCoeffZ_apply, smul_eq_mul]
  refine normal_kernel (unitZ : MeasureZ K) id ?_ ?_
  · intro _
    simp only [waveZ, pairZ_k]
    exact (LiftsOn.mul (.const _) LiftsOn.id.snd).wave
  · exact fun _ => lu.comp (.pair (.fst .id) (.mul (.const _) (.snd .id))) (fun _ _ => trivial)

lemma Raw.of_hull [ArcTheory] [IntegrationTheory] {c : Card} {k : ℕ} {x : A → K4} {s : Set A}
    {X S : Type} [AddCommGroup X] [Module K X] [Prices X] [Arcs X] [Cart X]
    [Reps X S] [AddCommGroup S] [Module ℝ S] [RepsCart X S]
    (b : β) (y : A → Y) {u : Y → K → X} (lu : Lifts (Function.uncurry u))
    {f : β → X → KC} {P} (h : Hull P f)
    (H : ∀ g, P g → Good g → c.Raw k x s (fun z ζ => g b (u (y z) ζ))) :
    c.Raw k x s (fun z ζ => f b (u (y z) ζ)) where
  regular z hz := {
    turn := fun ζ w hw =>
      (h.elim (stable_eqAt b _ b _) (fun g p l =>
        ⟨l, ((H g p l).regular z hz).turn ζ hw⟩)).2
    lifts := (h.lifts b).comp (lu.comp (.pair (.const _) .id) (fun _ _ => trivial))
      (fun _ _ => trivial) }
  supp z hz j hj n := by
    by_contra e
    exact n (h.mapElim (stable_zeroAt b (y z)) (normal_coeff lu j) (fun g p l =>
      ⟨(normal_coeff lu j).good l,(H g p l).coeff_zero_of hj e hz⟩)).2
  hol {j} hj a ha m :=
    (h.mapElim (stable_arc_test b (fun t => y (a t))
      (fun t => KC.phase (- c.phase j (x (a t))))) (normal_coeff lu j)
      (fun g p l => ⟨(normal_coeff lu j).good l,(H g p l).hol hj ha m⟩)).2

lemma stable_raw [ArcTheory] [IntegrationTheory] (c : Card) (k : ℕ) (x : A → K4) (s : Set A)
    {X S : Type} [AddCommGroup X] [Module K X] [Prices X] [Arcs X] [Cart X]
    [Reps X S] [AddCommGroup S] [Module ℝ S] [RepsCart X S]
    (b : β) (y : A → Y) {u : Y → K → X} (lu : Lifts (Function.uncurry u)) :
    Stable (fun f => Good f ∧ c.Raw k x s (fun z ζ => f b (u (y z) ζ))) :=
  let P (f : β → X → KC) := c.Raw k x s (fun z ζ => f b (u (y z) ζ))
  (stable (P := P)).congr fun _ =>
    ⟨fun h => ⟨h.good, Raw.of_hull b y lu h (fun _ g _ => g)⟩, fun h => mem h.2 h.1⟩

end

/-! ### Sufficient criterion for the leap -/

variable {c} {l : Lamp} {b : Ann K} {q : K4} {r d : ℝ}

lemma coeff_smul (a : K) (f : Ink) (j) :
    coeff (fun ζ => a • f ζ) j = a • coeff f j :=
  fourierCoeffZ_smul_k a (beat f) j

lemma coeff_sub (f g : Ink) (j) : coeff (fun ζ => f ζ - g ζ) j = coeff f j - coeff g j :=
  fourierCoeffZ_sub (beat f) (beat g) j

/-- Price recovery from coefficients. -/
def Sparse (L : Set K) (loss : ℝ) : Prop :=
  ∀ (f : Ink), Regular f →
    (∀ j, IntK j → coeff f j ≠ 0 → j ∈ L) →
    ∀ p, (∀ j ∈ L, IntK j → Price p (coeff f j)) →
      ∀ ζ, Price (p-loss) (f ζ)

/-- Width, sparsity, and velocity assumptions. -/
structure Ready (c : Card) (l : Lamp) (b : Ann K) (q : K4) (r d : ℝ) : Prop where
  pos : 0 ≤ d
  sparse k : Sparse (c.label k) (0.001*d)
  freq k j : j ∈ c.label k → j ≠ 0 → Low (-(r + 10*d)) j
  pay F v : Lamp.Triad (b.gPocket q) F → Price 0 v →
    let e := pitch l b F • difZ b.pocketChart q (F *ᵥ v)
    Price (-d) e ∧
    ∀ k j, j ∈ c.label k → j ≠ 0 →
      Price (0.3*d) (difZ (c.phase j) (b.pocketChart q) e / j - (v 0 - v 3))

lemma Sparse.point {k} {X : A → K4} {s} {f}
    {w} (S : Sparse (c.label k) w) (hf : c.Raw k X s f) {z} (hz : z ∈ s)
    {p} (h : ∀ j ∈ c.label k, IntK j → Price p (coeff (f z) j)) (ζ) :
    Price (p-w) (f z ζ) :=
  S _ (hf.regular z hz) (fun _ => hf.supp z hz) p h ζ

lemma Raw.smul {k} {X : A → K4} {s} {f} (a : K) (hf : c.Raw k X s f) :
    c.Raw k X s (fun z ζ => a • f z ζ) := by
  simp only [KC.smul_def]
  exact hf.scalar_mul (.const _)

variable {cap : ℕ} [ArcTheory] [ElemTheory] [FourierTheory] [IntegrationTheory]

lemma Ready.leap (R : c.Ready l b q r d)
    (C : c.Coherent cap (disc r (b.pocketChart q))) :
    c.Leap l b q r d := by
  unfold Leap
  intro X k f g hf prim p hp ζ
  have hg := hf.prim prim
  have hd := R.pos
  let n := p + (r + 10*d)
  have pf := fun z hz => (hf.regular z hz).price_coeff (hp z hz)
  have pg : ∀ z ∈ disc r X, ∀ j ∈ c.label k, IntK j → Price n (coeff (g z) j) := by
    intro z hz j hj i
    rw [(prim z hz).coeff i]
    by_cases e : j = 0
    · rw [e, KC.ofK_zero, mul_zero, div_zero]; exact .zero
    simpa only [zero_add, sub_neg_eq_add] using
      (pf z hz j).div (ExactPrice.I.low.mul (R.freq _ _ hj e).ofK)
  have x : X ∈ disc r X := mem_disc_self
  refine ⟨((R.sparse k).point hg x (pg X x) ζ).mono (by dsimp [n]; linarith), ?_⟩
  intro F hF v hv
  let e := pitch l b F • difZ b.pocketChart q (F *ᵥ v)
  let u := v 0 - v 3
  have ha := hg.holAt C .id (fun _ h => h) (.disc ..) ζ
  rw [← ha.difZ_dir_smul]
  have G := hg.dif C .id (fun _ h => h) (.disc ..) e
  have H := G.sub ((hf.sub (.scalar C (hf.hol_mean C))).smul u)
  refine ((R.sparse k).point H x (p := p + 0.3*d) ?_ ζ).mono (by linarith)
  intro j hj i
  rw [coeff_sub, coeff_smul, coeff_sub, coeff_const _ i]
  let B y := KC.phase (-c.phase j y) * coeff (g y) j
  let w := difZ (c.phase j) X e
  have de :
      coeff (fun ζ => difZ (fun y => g y ζ) X e) j =
        difZ B X e / KC.phase (-c.phase j X) + KC.I * ↑w * coeff (g X) j := by
    apply mul_left_cancel₀ (KC.phase_ne_zero (-c.phase j X))
    rw [mul_add, mul_div_cancel₀ _ (KC.phase_ne_zero _), mul_left_comm _ (KC.I * _)]
    exact hg.coeff_dif C .id (fun _ h => h) (.disc ..) e i hj
  rw [de, add_sub_assoc]
  obtain ⟨ep,slip⟩ := R.pay F v hF hv
  refine Price.add ?_ ?_
  · have hB : Hol B (disc r X) := hg.hol i
    have pB := hB.price_difZ_disc (fun z hz => (Price.phase _).mul (pg z hz j hj i)) x ep
    exact (pB.div (ExactPrice.phase _).low).mono (by dsimp [n]; linarith)
  · rw [(prim X x).coeff i]
    split_ifs with j0
    · subst j
      rw [sub_self, smul_zero, KC.ofK_zero, mul_zero, div_zero, mul_zero, sub_zero]
      exact .zero
    rw [sub_zero, KC.smul_def, ← mul_div_assoc, ← div_mul_eq_mul_div, mul_div_mul_left _ _ KC.I_ne_zero,
        ← sub_mul, ← KC.ofK_div, ← KC.ofK_sub, add_comm]
    exact (slip k j hj j0).ofK.mul (pf X x j)

end Card

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.F.Fan
