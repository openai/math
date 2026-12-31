module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.G.BellParlor
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.G.BellCatalog
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.G.GeoTorReel
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.KArith

/-!
# Phase scripts, prisms and tones
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.G

set_option autoImplicit false
set_option genSizeOf false

-- Proof module; keep a standard set of contract arguments.

set_option linter.unusedSectionVars false

@[expose] public section
noncomputable section
open scoped KArith RealArith

/-!
# Script algebra

The phases share a common algebraic structure: they are linear
in the transported coordinates and the entries of the lens matrix.
We collect coefficients, enabling the systematic estimation of
the phases and their derivatives, and diffraction correction.

The singular families occurring later also have such a description
(after a carrier normalization).
-/

section

open ZoomCalc Catalyst
open scoped Matrix

variable [Zoom]

namespace Bell

/-- Space of coefficients, and dually inputs. -/
abbrev Script := K × KV 3 × KMat 3 3

/-- Evaluation. -/
def latch : Script →ₗ[K] Script →ₗ[K] K :=
  LinearMap.mk₂ K (fun s x =>
    s.1 * x.1 + s.2.1 ⬝ᵥ x.2.1 + ∑ i, s.2.2 i ⬝ᵥ x.2.2 i)
    (by
      intros
      simp [add_mul, dotProduct, Finset.sum_add_distrib]
      rw [add_add_add_comm (_*_ : K), add_add_add_comm])
    (by
      intros
      simp [dotProduct, mul_assoc, ← Finset.mul_sum, mul_add])
    (by
      intros
      simp [mul_add, dotProduct, Finset.sum_add_distrib]
      rw [add_add_add_comm (_*_ : K), add_add_add_comm])
    (by
      intro c _ _
      simp only [Prod.smul_fst, Prod.smul_snd, dotProduct, Pi.smul_apply, Matrix.smul_apply,
        smul_eq_mul]
      rw [mul_add, mul_add]
      simp only [Finset.mul_sum]
      congr 1
      · congr 1
        · exact mul_left_comm _ _ _
        exact Finset.sum_congr rfl fun _ _ => mul_left_comm _ _ _
      exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => mul_left_comm _ _ _)

theorem latch_apply (s x) :
    latch s x = s.1 * x.1 + s.2.1 ⬝ᵥ x.2.1 + ∑ i, s.2.2 i ⬝ᵥ x.2.2 i := rfl

variable {p q : ℝ}

theorem price_latch {s x : Script} (h : Price p s) (k : Price q x) :
    Price (p+q) (latch s x) := by
  rw [latch_apply]; unfold dotProduct
  exact .add (.add (h.fst.mul k.fst)
    (.sum fun i _ => (h.snd.fst.apply i).mul (k.snd.fst.apply i)))
    (.sum fun i _ => .sum fun j _ => (h.snd.snd.entry i j).mul (k.snd.snd.entry i j))

theorem high_latch {s x : Script} (h : Price p s) (k : High q x) :
    High (p+q) (latch s x) := by
  obtain ⟨a, hq, k⟩ := k
  exact (price_latch h k).high (by rarith [hq])

variable {I I₀ : Type} [Reps I I₀] {P : Pad I}

theorem fringe_latch {s x : I → Script} (h : Fringe P p s) (k : Fringe P q x) :
    Fringe P (p+q) (fun i => latch (s i) (x i)) := by
  simp only [latch_apply, dotProduct]
  exact .add (.add (h.fst.mul k.fst)
    (.sum fun i _ => (h.snd.fst.apply i).mul (k.snd.fst.apply i)))
    (.sum fun i _ => .sum fun j _ => (h.snd.snd.entry i j).mul (k.snd.snd.entry i j))

/-! ## Script ingredients -/

def partit (L : K) (b : KV 3) : Script := (L, b, 0)

def curl (L : K) (b : KV 3) : Script :=
  (0, 0, Matrix.of fun i j => b i * b j / L)

variable (c : Catalyst K) (r : ℝ)

def slant (m : WSlot K) (L : K) : Script :=
  partit 0 ((L * mon (r*2)) • m.ell)

def bare (m : WSlot K) (L : K) (b : KV 3) : Script :=
  partit L b + slant r m L

/-- The principal triad shift. -/
def plain (m : WSlot K) (i : Fin 3) : Script :=
  bare r m (c.hz r m i) (incline c r m i)

def side (m : WSlot K) (i : Fin 3) : Script :=
  if i = 0 then (boxTime r m.index)⁻¹ • bare r m m.bandlet.2.1 m.bandlet.2.2 else 0

/-- Additional slot phase. -/
def early (m : WSlot K) (i : Fin 3) : Script :=
  side r m i + curl (c.hz r m i) (incline c r m i)

abbrev ν (m : WSlot K) : K := clockHz r (color m.chord)

/-- Difference between the clock phase used for ink and the
shifted clock phase of a slot (shifted minus unshifted). -/
def jitter (m : WSlot K) : Script := slant r m (ν r m)

def tails (l : Label K) : Script :=
  early c r l.slot l.leaf + l.clock • jitter r l.slot

/-- Full phase of a label. -/
def page (l : Label K) : Script :=
  (plain c r l.slot l.leaf + l.clock • partit (ν r l.slot) 0) + tails c r l

variable {c r}

theorem latch_partit (L b x) :
    latch (partit L b) x = L*x.1 + b ⬝ᵥ x.2.1 := by
  simp [latch_apply, partit, dotProduct]

theorem latch_curl (L b x) :
    latch (curl L b) x = diffraction L b x.2.2 := by
  simp [latch_apply, curl, diffraction, dotProduct, Matrix.mulVec, Finset.mul_sum,
    Finset.sum_div]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring

theorem latch_bare (r m L b x) :
    latch (bare r m L b) x = L*leanU r m.ell x.1 x.2.1 + b ⬝ᵥ x.2.1 := by
  rw [bare, map_add, LinearMap.add_apply, slant, latch_partit, latch_partit,
    smul_dotProduct, smul_eq_mul, leanU]
  ring

theorem latch_side (r m i x) :
    latch (side r m i) x = if i = 0 then
      m.launchPhase r (leanU r m.ell x.1 x.2.1) x.2.1 else 0 := by
  unfold side
  split
  · rw [map_smul, LinearMap.smul_apply, latch_bare, smul_eq_mul, WSlot.launchPhase,
      div_eq_inv_mul]
  · simp

theorem latch_base (c r m i x) :
    latch (plain c r m i) x + latch (early c r m i) x =
      c.phase r m i x.1 x.2.1 + soloDiff c r m i x.2.2 := by
  rw [plain, latch_bare, early, map_add, LinearMap.add_apply, latch_side, latch_curl,
    soloDiff, phase, WSlot.tiltPhase, incline, smul_dotProduct, smul_eq_mul]
  ring

theorem clock_eq (r m x) :
    m.slotClock r x.1 x.2.1 = ν r m * x.1 + latch (jitter r m) x := by
  rw [WSlot.slotClock, leanU, jitter, slant, latch_partit, smul_dotProduct, smul_eq_mul, ν]
  ring

theorem latch_page (c r l x) :
    latch (page c r l) x =
      c.labelPhase r l x.1 x.2.1 + soloDiff c r l.slot l.leaf x.2.2 := by
  simp only [page, tails, map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply]
  rw [add_add_add_comm, latch_base, latch_partit, zero_dotProduct, add_zero, ← smul_add,
    ← clock_eq, labelPhase, smul_eq_mul, add_right_comm]

end Bell

namespace Catalyst

open Bell

theorem price_partit {r L b} (h : Price r L) (k : Price r b) :
    Price r (partit L b) := h.pair (k.pair .zero)

theorem price_curl {u v L b} (h : Low u L) (k : Price v b) :
    Price (v+v-u) (curl L b) :=
  .pair .zero (.pair .zero (price_matrix_iff.mpr fun i j => ((k.apply i).mul (k.apply j)).div h))

theorem price_clockHz {r} (hr : 0 ≤ r) (p) :
    Price (-102/1000*r) (clockHz r p) := by
  refine (Price.mon _).mono ?_
  split <;> rarith [hr]

variable {c : Catalyst K} {beats : K} {r : ℝ}

namespace SlotFacts

variable {m : WSlot K} (h : c.SlotFacts beats r m)
include h

theorem pitch_pos : 0 < pitchRate m.index :=
  sigma_pos.trans (pitchRate_bounds h.index_lt).1

theorem pitch_hi : pitchRate m.index < 2*σG :=
  (pitchRate_bounds h.index_lt).2

theorem price_slant {u L} (k : Price u L) :
    Price (u + r*2) (slant r m L) :=
  price_partit .zero (by simpa only [add_zero] using
    (k.mul (Price.mon (r*2))).smul h.taste_price.fst)

theorem price_bare {u L b} (hr : 0 ≤ r) (k : Price u L) (j : Price u b) :
    Price u (bare r m L b) :=
  (price_partit k j).add ((h.price_slant k).mono (by rarith [hr]))

theorem price_side (hr : 0 ≤ r) (i) :
    Price (-(r*pitchRate m.index)) (side r m i) := by
  unfold side
  split
  · have b := h.price.snd.fst.snd
    exact ((ExactPrice.mon _).low.inv.smul (h.price_bare hr b.fst b.snd)).mono (by rarith)
  · exact .zero

theorem price_jitter (hr : 0 ≤ r) :
    Price (1898/1000*r) (jitter r m) :=
  (h.price_slant (price_clockHz hr _)).mono (by rarith)

theorem price_hz (hr : 0 ≤ r) (i) :
    Price (-1001/1000*r) (c.hz r m i) :=
  ((Price.mon _).mul (h.tone i)).mono (by rarith [hr])

variable [Theory]

theorem price_incline (i) :
    Price (-(r * pitchRate m.index)/2 - r/2) (incline c r m i) :=
  ((((Theory.triad.slope_price i).mul h.wave.sqrt).div h.alpha.low).smul h.taste_price.snd.fst).mono
    (by rarith)

theorem price_plain (hr : 0 ≤ r) (i) :
    Price (-1001/1000*r) (plain c r m i) :=
  h.price_bare hr (h.price_hz hr i) ((h.price_incline i).mono (by rarith [hr, hr*h.pitch_hi]))

theorem price_early (hr : 0 ≤ r) (i) :
    Price (-(r * pitchRate m.index)) (early c r m i) :=
  (h.price_side hr i).add ((price_curl (h.hz_low i) (h.price_incline i)).mono (by rarith))

end SlotFacts

namespace LabelFacts

variable [Theory] {l : Label K} (h : c.LabelFacts beats r l) (hr : 0 ≤ r)
include h hr

theorem price_tails :
    Price (-(r*pitchRate l.slot.index)) (tails c r l) :=
  (h.slotFacts.price_early hr _).add
    ((h.price.snd.snd.smul (h.slotFacts.price_jitter hr)).mono
      (by rarith [hr, hr * h.slotFacts.pitch_pos]))

theorem price_page :
    Price (-1001/1000*r) (page c r l) :=
  .add (.add (h.slotFacts.price_plain hr _) ((h.price.snd.snd.smul
    (price_partit (price_clockHz hr _) .zero)).mono (by rarith [hr])))
    ((h.price_tails hr).mono (by rarith [hr, hr * h.slotFacts.pitch_hi]))

end LabelFacts

end Catalyst

namespace Bell

variable {I I₀ J J₀ A B A₀ B₀ : Type}
  [Reps I I₀] [Reps J J₀] [Reps A A₀] [Reps B B₀]
  {P : Pad I} {Q : Pad J}

/-! ## Discrete data -/

namespace Discrete

theorem congr {f g : I → A} (h : Discrete P f) (k : Set.EqOn f g P.s) :
    Discrete P g :=
  ⟨h.lifts.congr k, fun _ hg _ ht => by
    rw [← k (hg.maps ht), ← k hg.zero, h.rigid hg _ ht]⟩

theorem add [AddCommGroup A] [AddCommGroup A₀] [RepsGroup A A₀]
    {f g : I → A} (h : Discrete P f) (k : Discrete P g) :
    Discrete P (fun i => f i + g i) :=
  ⟨h.lifts.add k.lifts, fun _ hx _ ht => by rw [h.rigid hx _ ht, k.rigid hx _ ht]⟩

theorem apply {T : Type} {f : I → T → A} (h : Discrete P f) (i : T) :
    Discrete P (fun x => f x i) :=
  ⟨h.lifts.apply _, fun _ hx _ ht => congrFun (h.rigid hx _ ht) i⟩

theorem pi {T : Type} {f : I → T → A} (h : ∀ i, Discrete P (fun x => f x i)) :
    Discrete P f :=
  ⟨.pi (fun i => (h i).lifts), fun _ hx _ ht => funext fun i => (h i).rigid hx _ ht⟩

theorem matrix {T S : Type} {f : I → Matrix T S A}
    (h : ∀ i j, Discrete P (fun x => f x i j)) :
    Discrete P f :=
  ⟨.matrix (fun i j => (h i j).lifts), fun _ hx _ ht => Matrix.ext fun i j => (h i j).rigid hx _ ht⟩

theorem smul [SMul A B] [SMul A₀ B₀] [RepsSMul A A₀ B B₀]
    {f : I → A} {g : I → B} (h : Discrete P f) (k : Discrete P g) :
    Discrete P (fun i => f i • g i) :=
  ⟨h.lifts.smul k.lifts, fun _ hx _ ht => by rw [h.rigid hx _ ht, k.rigid hx _ ht]⟩

theorem mul {f g : I → K} (h : Discrete P f) (k : Discrete P g) :
    Discrete P (fun i => f i * g i) :=
  h.smul k

theorem inv {f : I → K} (h : Discrete P f) (nz : ∀ i ∈ P.s, f i ≠ 0) :
    Discrete P (fun i => (f i)⁻¹) :=
  ⟨h.lifts.inv nz, fun _ hx _ ht => by rw [h.rigid hx _ ht]⟩

theorem div {f g : I → K} (h : Discrete P f) (k : Discrete P g) (nz : ∀ i ∈ P.s, g i ≠ 0) :
    Discrete P (fun i => f i / g i) :=
  (h.mul (k.inv nz)).congr (fun _ _ => (div_eq_mul_inv _ _).symm)

theorem sqrt {f : I → K} (h : Discrete P f) : Discrete P (fun i => K.sqrt (f i)) :=
  ⟨h.lifts.sqrt, fun _ hx _ ht => by rw [h.rigid hx _ ht]⟩

theorem curl {L b} (h : Discrete P L) (k : Discrete P b) (nz : ∀ i ∈ P.s, L i ≠ 0) :
    Discrete P (fun i => curl (L i) (b i)) :=
  .pair (.const _) (.pair (.const _) (.matrix fun _ _ =>
    ((k.apply _).mul (k.apply _)).div h nz))

theorem partit {L b} (h : Discrete P L) (k : Discrete P b) :
    Discrete P (fun i => partit (L i) (b i)) :=
  h.pair (k.pair (.const _))

theorem slant {m L} (h : Discrete P m) (k : Discrete P L) (r) :
    Discrete P (fun i => slant r (m i) (L i)) :=
  .partit (.const _) ((k.mul (.const _)).smul h.fst.snd.snd.fst)

theorem bare {m L b} (h : Discrete P m) (k : Discrete P L) (j : Discrete P b) (r) :
    Discrete P (fun i => bare r (m i) (L i) (b i)) :=
  (k.partit j).add (h.slant k _)

end Discrete

variable {T S : Type}

/-- Selector that is liftable with discrete output values, and
is constant on paths. -/
structure Frozen (P : Pad I) (f : I → T) : Prop where
  flags : Flags f P.s
  rigid ⦃g⦄ : P.Path g → ∀ t ∈ delta, f (g t) = f (g 0)

theorem Discrete.frozen {f : I → A} (h : Discrete P f)
    {g : A → T} {s} (k : Flags g s) (m : Set.MapsTo f P.s s) :
    Frozen P (fun i => g (f i)) :=
  ⟨k.comp h.lifts m, fun _ hx _ ht => congrArg _ (h.rigid hx _ ht)⟩

namespace Frozen

open Ultra

variable {f : I → T}

theorem const (t : T) : Frozen P (fun _ => t) :=
  ⟨⟨fun _ => t, fun _ _ _ _ => Ev.of_forall rfl⟩, fun _ _ _ _ => rfl⟩

theorem reindex (h : Frozen P f) {g} (k : Q.Map P g) :
    Frozen Q (fun i => f (g i)) :=
  ⟨h.flags.comp k.lift k.maps, fun _ hx => h.rigid (k.path hx)⟩

theorem post (h : Frozen P f) (g : T → S) :
    Frozen P (fun i => g (f i)) :=
  let ⟨r, hr⟩ := h.flags
  ⟨⟨g ∘ r, fun _ hi _ hx => (hr hi hx).mono (fun e => congrArg _ e)⟩,
    fun _ hx _ ht => congrArg g (h.rigid hx _ ht)⟩

theorem discrete (h : Frozen P f) (g : T → A) :
    Discrete P (fun i => g (f i)) :=
  ⟨h.flags.lift g, fun _ hx _ ht => congrArg _ (h.rigid hx _ ht)⟩

theorem split_discrete {g : I → A} (h : Frozen P f)
    (k : ∀ t, Discrete (P.cut {i | f i = t}) g) :
    Discrete P g :=
  ⟨h.flags.split fun t => (k t).lifts, fun _ hx => (k _).rigid (hx.cut (h.rigid hx))⟩

theorem select_discrete {g : I → T → A} (h : Frozen P f)
    (k : ∀ t, Discrete P (fun i => g i t)) :
    Discrete P (fun i => g i (f i)) :=
  h.split_discrete fun t => ((k t).reindex (.of_le Pad.cut_le)).congr
    (fun _ hi => congrArg _ hi.2.symm)

variable [Prices A] [Arcs A] {p : ℝ}

theorem split_fringe {g : I → A} (h : Frozen P f)
    (k : ∀ t, Fringe (P.cut {i | f i = t}) p g) :
    Fringe P p g where
  lift := h.flags.split fun t => (k t).lift
  price hi := (k _).price ⟨hi, rfl⟩
  arc hx := (k _).arc (hx.cut (h.rigid hx))

theorem select_fringe {g : I → T → A} (h : Frozen P f)
    (k : ∀ t, Fringe P p (fun i => g i t)) :
    Fringe P p (fun i => g i (f i)) :=
  h.split_fringe fun t => (k t).cut.congr (fun _ hi => congrArg _ hi.2.symm)

end Frozen

/-! ## Varying slots -/

variable (c : Catalyst K) (beats : K) (r : ℝ)

structure Roll (P : Pad I) (m : I → WSlot K) : Prop where
  kit : c.Kit beats r
  disc : Discrete P m
  mem ⦃i⦄ : i ∈ P.s → m i ∈ (c.slots beats).set

structure Books (P : Pad I) (l : I → Label K) : Prop where
  kit : c.Kit beats r
  disc : Discrete P l
  mem ⦃i⦄ : i ∈ P.s → l i ∈ (c.labels beats).set

variable {c beats r}

namespace Roll

variable {m : I → WSlot K} (h : Roll c beats r P m)
include h

theorem slot {i} (hi : i ∈ P.s) : c.SlotFacts beats r (m i) :=
  h.kit.slot (h.mem hi)

theorem reindex {f} (k : Q.Map P f) :
    Roll c beats r Q (fun i => m (f i)) :=
  ⟨h.kit, h.disc.reindex k, fun _ hi => h.mem (k.maps hi)⟩

theorem hz (i) : Discrete P (fun t => c.hz r (m t) i) :=
  .mul (.const _) ((h.disc.post h.kit.tone h.mem).apply i)

theorem alpha : Discrete P (fun t => c.alpha r (m t)) :=
  h.disc.post h.kit.alpha h.mem

theorem strength (k i) : Discrete P (fun t => c.strength r k (m t) i) :=
  (h.disc.post (h.kit.strength k) h.mem).apply i

theorem mark : Discrete P (fun t => (m t).mark r) :=
  h.disc.post h.kit.mark (Set.mapsTo_univ ..)

theorem wave : Discrete P (fun t => (m t).wavenumber r) :=
  h.disc.post h.kit.wave h.mem

theorem incline (i) : Discrete P (fun t => Bell.incline c r (m t) i) :=
  ((Discrete.mul (.const _) h.wave.sqrt).div h.alpha
    (fun _ hi => (h.slot hi).alpha.low.ne_zero)).smul h.disc.fst.snd.snd.snd.fst

theorem plain (i) : Discrete P (fun t => Bell.plain c r (m t) i) :=
  h.disc.bare (h.hz i) (h.incline i) _

variable [Theory]

theorem index : Frozen P (fun t => (m t).index) :=
  h.disc.frozen (Theory.boxes c beats).via_index h.mem

theorem act : Frozen P (fun t => (m t).act) :=
  h.index.post (fun n => show Act from if h : n < nAct then ⟨n, h⟩ else ⟨0, nAct_pos⟩)

theorem shelter (k : Concert) : Frozen P (fun t => k.shelter (m t)) := by
  cases k with
  | fine n w _ => exact h.index.post fun j => if j < n then none else w
  | _ => exact .const none

theorem hue : Frozen P (fun t => color (m t).chord) :=
  h.disc.fst.snd.fst.frozen Theory.triad.color_flags
    (fun _ hi => (mem_gridBoxZ_set_k.mp (h.slot hi).chord).1)

theorem plane (s) : Frozen P (fun t => (m t).plane s) :=
  h.hue.post fun p => (s, p)

theorem clock : Discrete P (fun t => ν r (m t)) :=
  h.hue.discrete _

theorem jitter : Discrete P (fun t => Bell.jitter r (m t)) :=
  h.disc.slant h.clock _

theorem side (i) : Discrete P (fun t => Bell.side r (m t) i) := by
  unfold Bell.side
  by_cases e : i = 0
  · simp only [ite_eq_left e]
    have b := h.disc.snd.fst.snd
    exact (h.index.discrete fun j => (boxTime r j)⁻¹).smul (h.disc.bare b.fst b.snd _)
  · simp only [ite_eq_right e]
    exact .const _

theorem early (i) : Discrete P (fun t => Bell.early c r (m t) i) :=
  (h.side i).add ((h.hz i).curl (h.incline i) fun _ hi => ((h.slot hi).hz_low i).ne_zero)

end Roll

namespace Books

variable {l : I → Label K} (h : Books c beats r P l)
include h

theorem label {i} (hi : i ∈ P.s) : c.LabelFacts beats r (l i) :=
  h.kit.label (h.mem hi)

theorem reindex {f} (k : Q.Map P f) :
    Books c beats r Q (fun i => l (f i)) :=
  ⟨h.kit, h.disc.reindex k, fun _ hi => h.mem (k.maps hi)⟩

theorem roll : Roll c beats r P (fun i => (l i).slot) :=
  ⟨h.kit, h.disc.fst, fun _ hi => (h.label hi).slot⟩

theorem weight (k) : Discrete P (fun t => c.labelWeight r k (l t)) :=
  h.disc.post (h.kit.weight k) h.mem

variable [Theory]

theorem leaf : Frozen P (fun t => (l t).leaf) :=
  h.disc.frozen (Theory.boxes c beats).via_leaf h.mem

theorem tails : Discrete P (fun t => Bell.tails c r (l t)) :=
  .add (h.leaf.select_discrete h.roll.early) (h.disc.snd.snd.smul h.roll.jitter)

theorem page : Discrete P (fun t => Bell.page c r (l t)) :=
  .add (.add (h.leaf.select_discrete h.roll.plain)
    (h.disc.snd.snd.smul (h.roll.clock.partit (.const _)))) h.tails

theorem fringe_page : Fringe P (-1001/1000*r) (fun t => Bell.page c r (l t)) :=
  h.page.fringe fun _ hi => (h.label hi).price_page h.kit.pos.le

end Books

end Bell

end

/-!
# Soundness of the phase dictionaries

Main regularity of ink and buffers; passage to larger dictionaries.

Our primary mesh for the phase geometry uses ordinary widths, on a
radially filled enlargement of Ice. The mesh on which profiles are used
is finer (near the conformal boundary there is a thinner radial
width). Also we transfer to optics simply by pullback.
-/

section

open ZoomCalc Bell Set AxK Profile
open scoped FastAdd FastOrder Matrix

variable [Zoom]
variable {I I₀ : Type} [Reps I I₀] {P : Pad I}

namespace Day

variable (d : Day)

/-- Input board for phases. -/
def socket (t : Tilt) (s : Bool) (x : KV 4) : Script :=
  let p := d.fleet.pen t
  (d.through p s x, p.y s x, lens d.g p s x)

def musicWall (x : KV 4) : Script :=
  (d.booth.u (d.booth.qWall x), d.booth.yWall x, 0)

variable (t : Tilt) (s : Bool)

theorem mono_eq (c r l x) :
    mono d.g (d.fleet.pen t) s d.booth.toTicks c r l x =
      latch (page c r l) (d.socket t s x) := (latch_page c r l (d.socket t s x)).symm

def overhang (c : Concert) (m : WSlot K) (j : Fin 2) : Script :=
  match c.shelter m with
  | none => 0
  | some i => dualCharge i j • early d.now 1 m i

def stanza (c : Concert) (m : WSlot K) (j : Fin 2) : Script :=
  plain d.now 1 m j.castSucc + d.overhang c m j

theorem mural_eq (c m x) :
    d.mural c s m x = fun j => latch (d.stanza c m j.2) (d.socket .flat s x) := by
  funext j
  rw [mural, cipherPair, Pi.add_apply, stanza, map_add, LinearMap.add_apply, plain, latch_bare]
  change _ + _ = d.cipher .. + _
  congr 1
  unfold overhang
  cases c.shelter m
  · simp
  · dsimp only
    rw [map_smul, LinearMap.smul_apply, early, map_add, LinearMap.add_apply, latch_side,
      latch_curl, smul_eq_mul, mul_comm]
    rfl

theorem clockPhase_eq (p x) :
    d.clockPhase p x = clockHz 1 p.2 * (d.socket .flat p.1 x).1 := rfl

theorem guestPhase_eq (l x) :
    d.guestPhase l s x = latch (page d.soon HG l) (d.socket .flat s x) :=
  d.mono_eq .flat ..

/-- Invariance of the dictionary fields from one input point
and leg to another. -/
theorem invariance (c l) {x y} {s u}
    (a : ∀ j, d.playing s j x ↔ d.playing u j y)
    (b : d.socket .flat s x = d.socket .flat u y) (p) :
    let A := d.stagePrism c l
    (x ∈ A.lit (s, p) ↔ y ∈ A.lit (u, p)) ∧
      (x ∈ A.hosting s ↔ y ∈ A.hosting u) ∧
      A.C (s, p) x = A.C (u, p) y ∧ A.Ψ s x = A.Ψ u y ∧
      (∀ m, A.ink (s, p) m x = A.ink (u, p) m y) ∧
      (∀ t, A.paint (s, p) t x = A.paint (u, p) t y) := by
  simp only [stagePrism, lamps, welcome, mem_ofPred, a, clockPhase_eq, muralPaint,
    mural_eq, b, iff_self, implies_true, and_self, true_and, and_true]
  split
  · rw [guestPhase_eq, guestPhase_eq, b]
  · rfl

end Day

namespace Bell

theorem near_stable {m : WSlot K} {x y : K} (h : High (1*(400*σG)) (y-x)) :
    m.Near 1 x → m.Near 1 y := by
  rintro ⟨i, hi, k⟩
  exact ⟨i, hi, by rw [← sub_add_cancel y x, add_sub_assoc, add_sub_assoc]; exact h.add k⟩

theorem near_period {m : WSlot K} {x n : K} (hn : IntK n) :
    m.Near 1 (x+n) ↔ m.Near 1 x := by
  constructor
  · rintro ⟨i, hi, k⟩
    exact ⟨i-n, hi.sub hn, by convert k using 1; abel⟩
  · rintro ⟨i, hi, k⟩
    exact ⟨i+n, hi.add hn, by convert k using 1; abel⟩

theorem price_dual (i j) : Price 0 (dualCharge i j) := by
  simp only [dualCharge]
  split_ifs <;> simp only [Pi.single_apply]
  all_goals split
  all_goals first | exact .zero | exact .one | exact Price.one.neg

end Bell

/-- Hood consequence of a pad map with ordinary source widths. -/
theorem Bell.hood_of_map {X X₀ Y Y₀ : Type} [Reps X X₀] [Reps Y Y₀]
    [AddCommGroup X] [Module K X] [Arcs X] [Prices X] [Cart X] [Arcs Y]
    {r S} {N : Mesh Y} {f : X → Y} (c : (Mesh.disc r S).Cozy)
    (m : (Mesh.disc r S).pad.Map N.pad f) (x) (hx : x ∈ S) :
    MapsTo f (disc r x) (N.hood (f x)) := by
  intro y hy
  obtain ⟨a, hra, p⟩ := mem_disc.mp hy
  have i : Price r ((mon (a-r))⁻¹ • (y-x)) :=
    ((ExactPrice.mon _).low.inv.smul p).mono (by rarith)
  have t : mon (a-r) ∈ delta := mem_delta.mpr ((Price.mon _).high (by rarith [hra]))
  simpa only [smul_smul, mul_inv_cancel₀ (mon_pos _).ne', one_smul, add_sub_cancel,
    zero_mul, zero_smul, add_zero] using
    (m.path (c.path hx (.line _ _) (mapsTo_line_disc x i))).plot.2 t

variable [Catalyst.Theory] [WindowTheory]
  [SpoolTheory] [PorchTheory] [ArcTheory] [ElemTheory]
  [IntegrationTheory] [GenericTheory]

namespace Day

abbrev Rolled (d : Day) (P : Pad I) := Roll d.now d.booth.beats 1 P

abbrev venue (d : Day) := (d.now.slots d.booth.beats).set

namespace Sound

variable {d : Day} (h : d.Sound)
include h

theorem opaline : d.booth.Windows := WindowTheory.rules h.ground.ticks

private theorem beat_zero : Price 0 d.booth.beats :=
  h.ground.frugal.data.apply 8

theorem bell_now : d.now.Kit d.booth.beats 1 :=
  Catalyst.Theory.kit h.now zero_lt_one (h.beat_zero.mono (by rarith)) h.opaline.beats_int

theorem bell_soon : d.soon.Kit d.booth.beats HG :=
  Catalyst.Theory.kit h.soon HG_pos (h.beat_zero.mono (by rarith)) h.opaline.beats_int

theorem bell_badge : ∃ b : Catalyst.Badge d.venue (-(1*(200*σG))),
    b.tag = d.tag ∧ b.read = d.readTag := by
  unfold tag readTag
  rw [tagPair, dite_eq_left h.bell_now.badge]
  exact ⟨_, rfl, rfl⟩

theorem tag_read {m} (hm : m ∈ d.venue) : d.readTag (d.tag m) = m := by
  obtain ⟨b, e, f⟩ := h.bell_badge
  rw [← f, ← e]; exact b.read_tag hm

private theorem has_chord (p : Bool) : ∃ j ∈ d.booth.ringZ, color j = p := by
  by_cases a : color 0 = p
  · exact ⟨0, h.opaline.ring.mpr ⟨.zero, le_rfl, by karith [h.ground.ticks.beats_ge]⟩, a⟩
  refine ⟨1, h.opaline.ring.mpr ⟨.one, zero_le_one, by karith [h.ground.ticks.beats_ge]⟩, ?_⟩
  rw [← zero_add (1 : K), Catalyst.Theory.triad.color_add_one IntK.zero]
  revert a; cases p <;> cases color 0 <;> simp

theorem bell_slot (p : Bool) : ∃ m ∈ d.venue, color m.chord = p := by
  have t : 0 ∈ Catalyst.tastes.set := by
    simp [Catalyst.tastes, gridBoxZ_set_prod, mem_gridBoxZ_set_pi, mem_gridBoxZ_set_k, IntK.zero]
  have b : 0 ∈ d.now.bandlets.set := by
    simp [Catalyst.bandlets, Catalyst.loBandlet, Catalyst.hiBandlet, gridBoxZ_set_prod,
      mem_gridBoxZ_set_pi, mem_gridBoxZ_set_k, IntK.zero, h.now.cap_pos.le]
  have s : 0 ∈ d.now.rows.set :=
    mem_gridBoxZ_set_k.mpr ⟨.zero, le_rfl, sub_nonneg.mpr h.now.mirrors_ge⟩
  have j : 0 ∈ d.now.dilations.set :=
    mem_gridBoxZ_set_k.mpr ⟨.zero, le_rfl, sub_nonneg.mpr h.now.count_ge⟩
  obtain ⟨i, hi, e⟩ := h.has_chord p
  refine ⟨((0, i, 0), 0, 0, 0, 0), (Catalyst.Theory.boxes _ _).slot.mpr ?_, e⟩
  exact ⟨⟨0, nAct_pos, (Nat.cast_zero).symm⟩, hi, t, b, s, j, .inl rfl⟩

theorem socket_star (t s) : Tor.Star d.lounge.pad σG (d.socket t s) :=
  (h.UStar t s).pair ((h.yStar t s).pair (h.lensStar t s))

theorem socket_shift (t s) : Tiles d.booth.trueSpace (d.socket t s) :=
  let k := h.makePlump.cushion t s
  fun _ hv x => Prod.ext (k.U_period hv x) (Prod.ext (k.y_period hv x) (k.lens_period hv x))

theorem socket_wall (s) {x} (hx : z x = 0) :
    d.socket .flat s x = d.musicWall x :=
  let k := h.makePlump.cushion .flat s
  Prod.ext (congrArg d.booth.u (h.makePlump.q_wall s hx)) (Prod.ext (k.y_wall hx) (k.lens_wall hx))

theorem opal_lounge (j a s) : d.lounge.Sat {x | d.booth.Opal j a (d.pencil.q s x)} := by
  intro x y hx hy
  have z : (d.pencil.q s y) ∈ disc σG (d.pencil.q s x) :=
    hood_of_map lounge_cozy
      (((h.QLight .flat s).apply 0).map (mapsTo_univ ..)) x hx hy
  apply h.opaline.opal_stable
  rw [div_eq_mul_inv]
  exact ((mem_disc.mp z).mul_price h.ground.frugal.pitch).mono (by rarith)

theorem playing_lounge (s j) : d.lounge.Sat {x | d.playing s j x} :=
  h.opal_lounge ..

theorem playing_shift {v} (hv : Slides d.booth.trueSpace v) (s j x) :
    d.playing s j (x+v) ↔ d.playing s j x := by
  obtain ⟨i, hi, e⟩ := shift_time hv
  have k : d.pencil.q s (x+v) = _ := h.q_shift .flat s hv x
  rw [playing, k, e]
  exact h.opaline.opal_period _ _ _ hi

private theorem prism_pull_eq {X : Type} (c l) (f g : X → KV 4)
    (k : ∀ x, Slides d.booth.trueSpace (f x - g x)) :
    (d.stagePrism c l).pull f = (d.stagePrism c l).pull g := by
  have a (x s j) : d.playing s j (f x) ↔ d.playing s j (g x) := by
    simpa only [add_sub_cancel] using h.playing_shift (k x) s j (g x)
  have b (x s) : d.socket .flat s (f x) = d.socket .flat s (g x) := by
    simpa only [add_sub_cancel] using h.socket_shift .flat s (k x) (g x)
  have i x s := d.invariance c l (a x s) (b x s)
  unfold Profile.Prism.pull
  congr 1
  · exact funext fun p => Set.ext fun x => (i x p.1 p.2).1
  · exact funext fun s => Set.ext fun x => (i x s true).2.1
  · exact funext fun p => funext fun x => (i x p.1 p.2).2.2.1
  · exact funext fun s => funext fun x => (i x s true).2.2.2.1
  · funext p m x
    exact (i x p.1 p.2).2.2.2.2.1 _
  · funext p t x
    exact (i x p.1 p.2).2.2.2.2.2 _

theorem stage_slide (c l) {v} (hv : Slides d.booth.trueSpace v) :
    (d.stagePrism c l).pull (·+v) = d.stagePrism c l :=
  h.prism_pull_eq c l _ (fun x => x) fun x => by rwa [add_sub_cancel_left]

theorem wall_slide (c l) {v} (hv : Slides d.booth.trueSpace v) :
    (d.wallPrism c l).pull (·+v) = d.wallPrism c l :=
  congrArg (fun a : Profile.Prism _ => a.wall id)
    (h.prism_pull_eq c l (fun x => atWall (x+v)) atWall fun x => by
      rwa [atWall_shift hv, add_sub_cancel_left])

theorem opt_slide (c l) {v} (hv : Slides d.booth.trueOpt v) :
    (d.optPrism c l).pull (·+v) = d.optPrism c l :=
  h.prism_pull_eq c l (fun x => d.booth.seat (x+v)) d.booth.seat (Ticks.slides_seat hv)

end Sound

end Day

namespace Bell

theorem mask_slow {r} (hr : 0 < r) (k : r * (500*σG) ≤ μG)
    {f} (a : Tor.Light P μG f) :
    Fringe P 0 (fun i => mask r (f i)) := by
  let h := Catalyst.Theory.mask hr
  have g : Fringe clockMesh.pad 0 (mask r) :=
    .mesh h.lifts (fun x _ => Price.one.of_le (h.mem x).1 (h.mem x).2)
      (fun x _ => (h.hol x).mono fun _ hy => mem_disc.mpr ((mem_disc.mp hy).mono k))
  exact g.comp (a.map (mapsTo_univ ..))

theorem Discrete.light {f : I → K} (h : Discrete P f) {r} :
    Tor.Light P r f :=
  Tor.Light.id.comp (h.map (Q := (Mesh.disc r univ).pad) (mapsTo_univ ..))

namespace Concert

variable {c : Concert}

theorem of_broad (h : c.broad = true) : c = .solo true := by cases c <;> simp_all [broad]

theorem broad_active {l m} (h : c.broad = true) (a : c.Active l m) :
    m = l.slot := by rw [of_broad h] at a; exact a.choose_spec

end Concert
end Bell

namespace Day.Sound

variable {d : Day} (h : d.Sound)
include h

theorem price_overhang (c) {m} (hm : m ∈ d.venue) (j) :
    Price (-pitchRate m.index) (d.overhang c m j) := by
  rw [overhang]
  split
  · exact .zero
  · rename_i i _
    simpa only [zero_add, one_mul] using
      (price_dual i j).smul ((h.bell_now.slot hm).price_early zero_le_one i)

theorem price_stanza (c) {m} (hm : m ∈ d.venue) (j) :
    Price (-2) (d.stanza c m j) :=
  let k := h.bell_now.slot hm
  .add ((k.price_plain zero_le_one _).mono (by rarith))
    ((h.price_overhang c hm _).mono (by rarith [k.pitch_hi]))

omit h in
theorem overhang_disc {m} (r : d.Rolled P m) (c j) :
    Discrete P (fun i => d.overhang c (m i) j) := by
  unfold overhang
  refine (r.shelter c).select_discrete (g := fun i o => match o with
    | none => 0
    | some t => dualCharge t j • early d.now 1 (m i) t) ?_
  rintro (_ | t)
  · exact .const _
  · exact .smul (.const _) (r.early t)

theorem mural_fringe {m x} (r : d.Rolled P m) (k : P.Map d.lounge.pad x) (c s) :
    Fringe P (-2) (fun i => d.mural c s (m i) (x i)) := by
  simp only [mural_eq]
  refine .pi fun j => ?_
  have a : Fringe P (-2) (fun i => d.stanza c (m i) j.2) :=
    ((r.plain _).add (overhang_disc r ..)).fringe fun _ hi => h.price_stanza c (r.mem hi) _
  exact (fringe_latch a ((h.socket_star .flat s).fringe.comp k)).mono (by rarith)

theorem mural_paint {l : I → Label K} {c} (v : d.Visible c P l) {t x}
    (a : P.Map clockMesh.pad t) (k : P.Map d.lounge.pad x) (s) :
    Fringe P (-3) (fun i => d.muralPaint c (l i) s (t i) (x i)) := by
  unfold muralPaint
  by_cases b : c.broad = true
  · simp only [ite_eq_left b]
    have cs : c.isSolo = true := by rw [Concert.of_broad b]; rfl
    exact (h.mural_fringe
      ⟨h.bell_now, v.discrete.fst, fun _ hi => (v.valid _ hi).solo cs⟩ k c s).mono (by rarith)
  simp only [ite_eq_right b]
  let μ := d.now.slots d.booth.beats
  have : μ.Finite := by unfold μ Catalyst.slots; infer_instance
  have r : d.Rolled (P.prod (.loose μ.set)) (fun p => p.2) :=
    ⟨h.bell_now, Discrete.id.reindex .right, fun _ hi => hi.2⟩
  have u := (Tor.Light.id.comp (a.comp .left)).sub r.mark.light
  have g := mask_slow (r := 1 * (7/10)) (by rarith) (by rarith) u
  have f := h.mural_fringe r (k.comp .left) c s
  exact ((g.smul f).integral (μ := μ) h.bell_now.slots_mass).mono (by rarith)

theorem paint_mask {c l m t} (hm : m ∈ d.venue) (a : c.Active l m)
    (p : c.broad = true ∨ m.Near 1 t) (s x) :
    d.muralPaint c l s t x = d.mural c s m x := by
  rw [muralPaint]
  split
  · rename_i b
    rw [Concert.broad_active b a]
  rename_i b
  have n := p.resolve_left b
  unfold Catalyst.slots
  rw [gridBoxZ_eq_single hm, h.bell_now.mask.protect n, one_smul]
  intro y hy ne
  rw [h.bell_now.protect_off hm hy ne.symm n, zero_smul]

theorem tuned_lounge (c l) : (d.stagePrism c l).Tuned d.lounge where
  lit p x y hx hy := by
    have a j : d.playing p.1 j y ↔ d.playing p.1 j x := h.playing_lounge p.1 j hx hy
    simp [stagePrism, lamps, a]
  hosting s _ _ hx hy :=
    and_congr_right' (h.playing_lounge s _ hx hy)
  disjoint := by
    rintro p t _ _ ⟨m, hm, rfl, _, a, n⟩ ⟨m', hm', rfl, _, a', n'⟩
    refine congrArg _ ?_
    by_cases b : c.broad = true
    · rw [Concert.broad_active b a, Concert.broad_active b a']
    · exact h.bell_now.unique hm hm' (n.resolve_left b) (n'.resolve_left b)
  stable p k t u _ hu := by
    have n : High (1*(400*σG)) (u-t) := (mem_disc.mp hu).mono (by rarith)
    have b (m : WSlot K) : m.Near 1 u ↔ m.Near 1 t :=
      ⟨near_stable n.sub_symm, near_stable n⟩
    simp [stagePrism, keyMask, b]
  repeat_mask p m n hn t := by simp [stagePrism, keyMask, near_period hn]
  repeat_paint p n hn t x _ := by
    change d.muralPaint c l p.1 (t+n) x = d.muralPaint c l p.1 t x
    rw [muralPaint, muralPaint]
    split
    · rfl
    apply integralZ_congr
    intro m _
    dsimp only
    rw [add_sub_right_comm]
    unfold Catalyst.protector
    rw [(Catalyst.Theory.mask (by rarith : (0:ℝ) < 1*(7/10))).periodic _ _ (cartInt_k.mpr hn)]
  ink := by
    rintro p _ t ⟨m, hm, rfl, _, a, n⟩ x _
    change d.muralPaint c l p.1 t x = d.mural c p.1 (d.readTag (d.tag m)) x
    rw [h.paint_mask hm a n, h.tag_read hm]

theorem sound_lounge {c l} (v : d.Visible c P l) :
    Profile.Sound P d.lounge (fun i => d.stagePrism c (l i)) where
  cozy := lounge_cozy
  cost := by show σG ≤ 1; rarith
  tuned _ _ := h.tuned_lounge ..
  rigid _ k _ ht := congrArg _ (v.discrete.rigid k _ ht)
  C p := (((Fringe.const (Catalyst.price_clockHz zero_le_one p.2)).mul
    (h.socket_star .flat p.1).fringe.fst).mono (by rarith)).right
  psi s := by
    simp only [stagePrism]
    by_cases b : c.guest = true
    · have g : Books d.soon d.booth.beats HG P l :=
        ⟨h.bell_soon, v.discrete, fun _ hi => (v.valid _ hi).guest b⟩
      simp only [ite_eq_left b, guestPhase_eq]
      exact (fringe_latch g.fringe_page.left (h.socket_star .flat s).fringe.right).mono (by rarith)
    · simp only [ite_eq_right b]; exact Fringe.zero
  paint p := h.mural_paint (v.reindex .left) Pad.Map.right.fst Pad.Map.right.snd p.1

/-! ## Apertures and the mirror -/

theorem bell_plain : d.booth.Plain where
  ticks := h.ground.ticks
  frugal := h.ground.frugal
  boost := h.good.ready.boost
  calm := h.good.low.boost
  small y hy :=
    (h.hues.boost y hy).trans ((pow_le_pow_left₀ h.ground.ticks.slack_pos.le
      h.ground.ticks.slack_le 6).trans (by karith))

variable {x y : KV 4}

theorem yard_in : Yard ⊆ d.parlor :=
  yard_subset_ice.trans h.parlor_ice

omit h in
theorem bellWall_zero (hx : x ∈ Yard) : z (atWall x) = 0 :=
  z_setZ ((by karith : (0:K) < 1/2).trans_le (srad_yard wallFee_pos hx).1)
    (by karith [piHalf_mem.1])

omit h in
theorem bellWall_near {r} (k : r < wallFee) (hx : x ∈ Yard) :
    High r (atWall x - x) := by
  rw [atWall, setZ, sub_zero, add_sub_cancel_left]
  exact ((price_z_yard hx).smul ((belt_yard wallFee_pos
    ⟨le_rfl, wallFee_pos.le⟩).fringe_dr.price hx)).high (by rarith [k])

omit h in
theorem bellWall_hood {r} (a : 0 ≤ r) (b : r < wallFee) (x) (hx : x ∈ Yard) :
    MapsTo atWall ((Mesh.wall r Yard).hood x) ((Mesh.wall r Yard).hood (atWall x)) := by
  intro y e
  have hy : y ∈ Yard := (belt_yard wallFee_pos ⟨a, b.le⟩).cozy.sub hx e
  constructor
  · exact (bellWall_near b hy).sub_trans (e.1.sub_trans (bellWall_near b hx).sub_symm)
  · rw [bellWall_zero hx, bellWall_zero hy, sub_zero, zero_div]; exact .zero

theorem play_wall (hx : x ∈ Yard) (s u j) :
    d.playing s j x ↔ d.playing u j (atWall x) := by
  have e : atWall x ∈ d.lounge.hood x := mem_disc.mpr
    (bellWall_near (by unfold wallFee; rarith) hx)
  refine (h.playing_lounge s j (h.yard_in hx) e).symm.trans ?_
  change d.playing s j (atWall x) ↔ _
  rw [playing, playing, h.makePlump.q_wall s (bellWall_zero hx), h.makePlump.q_wall u (bellWall_zero hx)]

theorem prism_mirror (c l) : (d.stagePrism c l).Mirror Yard atWall := by
  have k (x) (hx : x ∈ Yard) (s u : Bool) := d.invariance c l
    (fun j => (h.play_wall hx s s j).symm.trans (h.play_wall hx s u j))
    (by rw [h.socket_wall _ (bellWall_zero hx), h.socket_wall _ (bellWall_zero hx)])
  exact {
    lit := by
      intro x hx s u p
      simp [stagePrism, lamps, h.play_wall hx s u]
    hosting := fun x hx s u => and_congr_right' (h.play_wall hx s u _)
    mask := fun _ _ _ => rfl
    locks := fun _ _ _ => rfl
    C := fun x hx s u p => (k x hx s u p).2.2.1
    psi := fun x hx s u => (k x hx s u true).2.2.2.1
    paint := fun x hx s u p => (k x hx s u p).2.2.2.2.2 }

variable {c : Concert} {e : K}

omit h in
theorem rate_mem (ok : c.Ok) : c.rate ∈ Ico 0 wallFee :=
  ⟨sigma_pos.le.trans ok.rate.1, ok.rate.2.trans_lt (by unfold wallFee; rarith)⟩

theorem bell_mirror (ok : c.Ok) (l : I → Label K) :
    Mirror P (Mesh.wall c.rate Yard) (fun i => d.stagePrism c (l i)) atWall where
  map := map_atWall wallFee_pos ⟨(rate_mem ok).1, (rate_mem ok).2.le⟩
  hood := bellWall_hood (rate_mem ok).1 (rate_mem ok).2
  prism _ _ := h.prism_mirror ..

theorem big_e (he : e ∈ Icc d.ret 1) : e ∈ Icc (-1) 1 :=
  ⟨h.mem_parlor_ret.1.trans he.1, he.2⟩

theorem smaller_ice (ok : c.Ok) (he : e ∈ Icc d.ret 1) :
    Mesh.wall c.rate (d.booth.Ice e) ≤ d.lounge :=
  Mesh.cord_le_disc.trans (Mesh.disc_mono ok.rate.1
    ((ice_mono h.ground.ticks he.1).trans h.parlor_ice))

theorem smaller_yard (ok : c.Ok) : Mesh.wall c.rate Yard ≤ d.lounge :=
  Mesh.cord_le_disc.trans (Mesh.disc_mono ok.rate.1 h.yard_in)

theorem orchestra {l} (v : d.Visible c P l) : d.Orchestra c P l := by
  have a := h.sound_lounge v
  have r : c.rate ∈ Icc 0 wallFee := ⟨(rate_mem v.ok).1, (rate_mem v.ok).2.le⟩
  have fee : wallFee ≤ 1 := by unfold wallFee; rarith
  have y := a.restrict (h.smaller_yard v.ok) (belt_yard wallFee_pos r).cozy fee
  have i {e} (he : e ∈ Icc d.ret 1) := a.restrict (h.smaller_ice v.ok he)
    (belt_ice h.ground.ticks h.ground.frugal r (h.big_e he)).cozy fee
  have m := h.bell_mirror (P := P) v.ok l
  refine { mirror := m, yard := y, wall := y.wall m.map m.hood, ice := i, sea := ?_, reel := ?_ }
  · intro e he
    exact (i he).restrict ⟨sea_subset_ice, fun _ _ => .rfl⟩
      (belt_sea h.ground.ticks h.ground.frugal r (h.big_e he)).cozy fee
  · intro e he
    have b := abs_le.mpr (h.big_e he)
    have m := h.bell_plain.seat_map_ice b r.1
    have c := h.bell_plain.cozy b r.1
    exact (i he).pull m (hood_of_map c m) c (r.2.trans fee)

theorem bell_ray (t s) :
    Fringe d.lounge.pad 0 ((d.fleet.pen t).ray d.g s) :=
  (h.invStar.bell_mv (h.dqStar t s)).fringe

theorem bell_stem (s) :
    Fringe (Mesh.wall σG (d.booth.Ice d.ret)).pad 0 (d.stem s) := by
  refine Fringe.restrict (P := d.lounge.pad) ?_ (Mesh.pad_mono
    (Mesh.cord_le_disc.trans (Mesh.disc_mono le_rfl h.parlor_ice)))
  rw [stem]
  split
  · exact h.bell_ray .flat false
  exact h.parlor_skin.T

theorem stem_slide (s) : Tiles d.booth.trueSpace (d.stem s) := by
  rw [stem]
  split
  · exact fun _ hv => h.ray_shift .flat false hv
  exact fun _ hv => h.ground.T.tile (d.booth.space_true.trans hv)

end Day.Sound

/-! ## Expansion -/

namespace Bell

variable {c k : Concert} {l g : Label K} {m : WSlot K}

namespace Concert

theorem shelter_of_admit {i j} (a : c.Admit l m i)
    (b : c.shelter m = some j) : i = j := by
  cases c <;> simp [shelter] at b
  simp [Admit, not_lt.mpr b.1, b.2] at a
  exact a.symm

theorem admit_all (a : c.Active l m) (b : c.shelter m = none) (i) :
    c.Admit l m i := by
  obtain ⟨j, a⟩ := a
  cases c with
  | fine n w _ =>
    rcases a with h|rfl
    · exact .inl h
    · simp [shelter] at b; exact .inl b
  | _ => exact a

theorem pitch_all (a : c.Active l m) (b : c.shelter m = none) (i : m.index < nAct) :
    pitchRate m.index ≤ c.rate := by
  cases c with
  | fine n w _ =>
    have k : m.index < n := by
      obtain ⟨j, h|rfl⟩ := a
      · exact h
      simpa [shelter] using b
    exact (pitchRate_lt _).le.trans (pace_strict.monotone k)
  | _ => exact (pitchRate_bounds i).2.le.trans (show 2 * σG ≤ 3 * σG by rarith)

end Concert

namespace Unfold

open Bell.Concert

theorem guest (h : Unfold c l k g) (p : c.guest = true) :
    k.guest = true ∧ l = g := by
  cases h with
  | same e => exact ⟨p, e p⟩
  | fine_top => exact ⟨p, rfl⟩
  | _ => contradiction

theorem solo (h : Unfold c l k g) (p : k.isSolo = true) :
    c.isSolo = true ∧ l.slot = g.slot := by
  cases h with
  | same _ e => exact ⟨p, e p⟩
  | broaden => exact ⟨p, rfl⟩
  | _ => contradiction

theorem broad (h : Unfold c l k g) (p : c.broad = true) :
    k.broad = true := by cases h <;> first | exact p | contradiction

theorem keepAdmit (h : Unfold c l k g) {i} (a : c.Admit l m i) : k.Admit g m i := by
  cases h with
  | same _ e =>
    cases c with
    | solo => exact a.trans (e rfl)
    | _ => exact a
  | grow n => exact .inl ((a.resolve_right (by simp)).trans_le n)
  | _ => first | exact a | exact trivial

theorem active (h : Unfold c l k g) (a : c.Active l m) : k.Active g m :=
  ⟨_, h.keepAdmit a.choose_spec⟩

theorem shelter (h : Unfold c l k g) (a : c.Active l m) :
    c.shelter m = k.shelter m ∨ k.shelter m = none := by
  cases h with
  | grow n =>
    obtain ⟨i, a⟩ := a
    right
    rw [Concert.shelter, ite_eq_left ((a.resolve_right (by simp)).trans_le n)]
  | fine_top => exact .inr rfl
  | _ => exact .inl rfl

end Unfold

variable {X Y : Type} {M : Mesh X} {N : Mesh Y}
  {a b : Profile.Prism X}

theorem widen_pull (h : a.Widens b M) {f} (s : MapsTo f N.s M.s)
    (k : ∀ y ∈ N.s, MapsTo f (N.hood y) (M.hood (f y))) :
    (a.pull f).Widens (b.pull f) N where
  lit _ hx := h.lit _ (s hx)
  hosting _ hx := h.hosting _ (s hx)
  mask := h.mask
  locks := h.locks
  C _ hx := h.C _ (s hx)
  psi _ hx := h.psi _ (s hx)
  ink p m hm _ hx _ hy := h.ink p m hm _ (s hx) _ (k _ hx hy)

theorem widen_wall (h : a.Widens b M) {w} (s : MapsTo w M.s M.s)
    (k : ∀ x ∈ M.s, MapsTo w (M.hood x) (M.hood (w x))) :
    (a.wall w).Widens (b.wall w) M :=
  let f := widen_pull h s k
  { f with
    lit := fun _ hx _ i => ⟨i.1, f.lit _ hx _ i.2⟩
    hosting := fun _ hx _ i => ⟨i.1, f.hosting _ hx _ i.2⟩
    psi := fun _ hx _ i => f.psi _ hx _ i.2 }

end Bell

namespace Day.Sound

variable {d : Day} (h : d.Sound)
include h
variable {c k : Concert} {l g : Label K}

private theorem stanza_delta {m} (hm : m ∈ d.venue) (u : Unfold c l k g)
    (a : c.Active l m) (j) :
    Price (-k.rate) (d.stanza k m j - d.stanza c m j) := by
  rw [stanza, stanza, add_sub_add_left_eq_sub]
  rcases u.shelter a with e | e
  · rw [overhang, overhang, e, sub_self]
    exact .zero
  · exact ((h.price_overhang k hm j).sub (h.price_overhang c hm j)).mono (neg_le_neg
      (Concert.pitch_all (u.active a) e (h.bell_now.slot hm).index_lt))

private theorem widen_space (b : k.Ok) (u : Unfold c l k g)
    (S) (s : S ⊆ d.parlor) :
    (d.stagePrism c l).Widens (d.stagePrism k g) (Mesh.wall k.rate S) where
  lit := by
    rintro x _ p ⟨j, hi, e, a, v⟩
    exact ⟨j, hi, e, a, fun t => (u.solo t).2 ▸ v (u.solo t).1⟩
  hosting := by
    rintro x _ p ⟨t, v⟩
    exact ⟨(u.guest t).1, (u.guest t).2 ▸ v⟩
  mask := by
    rintro p _ t ⟨m, hm, rfl, e, a, i⟩
    exact ⟨m, hm, rfl, e, u.active a, i.imp_left u.broad⟩
  locks := by
    rintro p _ ⟨t, m, hm, rfl, _, a, _⟩ v hv
    simp only [stagePrism, keyLocks, h.tag_read hm] at hv ⊢
    rcases u.shelter a with e | e
    · rwa [e]
    · rw [e] at hv
      cases c.shelter m with
      | none => exact hv
      | some i =>
        change m.pair v = 0 at hv
        change m.soloKey i v = 0
        rw [WSlot.soloKey, hv, dotProduct_zero]
  C _ _ _ := rfl
  psi := by
    rintro x _ p ⟨t, _⟩
    simp only [stagePrism, ite_eq_left t, ite_eq_left (u.guest t).1, (u.guest t).2]
  ink := by
    rintro p _ ⟨t, m, hm, rfl, _, a, _⟩ x hx y hy
    rw [high_pi_iff]; intro i
    simp only [stagePrism, h.tag_read hm, Pi.sub_apply, mural_eq]
    rw [← LinearMap.sub_apply, ← map_sub, ← LinearMap.sub_apply
        (latch (d.stanza k m i.2)), ← map_sub, ← map_sub]
    have k := star_fast (h.socket_star .flat p.1) lounge_cozy (s hx) b.rate.1
      (mem_disc.mpr hy.1)
    exact (high_latch (h.stanza_delta hm u a i.2) (mem_disc.mp k)).mono (by rarith)

theorem expansion (b : k.Ok) (u : Unfold c l k g) :
    d.Expansion c l k g := by
  have y := h.widen_space b u _ h.yard_in
  have i := h.widen_space b u _ h.parlor_ice
  have r := (rate_mem b).1
  have t := (rate_mem b).2
  have e := abs_le.mpr h.mem_parlor_ret
  have m := h.bell_plain.seat_map_ice e r
  exact {
    yard := y
    wall := widen_wall y (map_atWall wallFee_pos ⟨r, t.le⟩).maps (bellWall_hood r t)
    ice := i
    reel := widen_pull i m.maps (hood_of_map (h.bell_plain.cozy e r) m) }

end Day.Sound

end

/-!
# Wall transmissions for the phase dictionaries

A current note is a sum of monochromatic inputs. It is **not** tested
as a profile by summing its pieces: at fine resolutions these would not
respect the clock mask or the rate budget. We work on the whole signal
of each admitted leaf. In stripped angles, the mask reads only the
clock and a small clock-jitter field; when the mask is on, the advance
recorded in the ink cancels the corresponding phase if needed to keep
within the budget.

A similar calculation works for a single monochromatic piece in a
broad solo. And the guest transmission uses the visitor angle.

This closes the Catalog portion of the Bell contract.
-/

open ZoomCalc Bell Set AxK Profile
open scoped FastAdd FastOrder Matrix

variable [Zoom] [Catalyst.Theory] [WindowTheory]
  [SpoolTheory] [PorchTheory] [ArcTheory] [ElemTheory]
  [IntegrationTheory] [GenericTheory] [Profile.Theory]
variable {I I₀ : Type} [Reps I I₀] {P : Pad I}

/-! ## Unprofiled wall waves -/

namespace Day.Sound

private theorem scalar_cozy : (Mesh.disc 0 (univ : Set K)).Cozy :=
  Mesh.cozy_disc (fun _ _ _ _ => trivial)

private theorem spin_hol {x : KV 4} {f : KV 4 → KV 4} (h : HolAt f x) (α β : K) :
    HolAt (fun y => rot (α * y 0 / β) (f y)) x := by
  have p : HolAt (fun y : KV 4 => α * y 0 / β) x := by
    simp only [div_eq_mul_inv]
    exact ((HolAt.const _).mul (HolAt.id.apply 0)).mul (.const _)
  have s := (fringe_sin.holAt scalar_cozy (mem_univ _)).comp p
  have c := (fringe_cos.holAt scalar_cozy (mem_univ _)).comp p
  rw [holAt_pi_iff]
  intro i
  fin_cases i
  · exact h.apply 0
  · exact (c.mul (h.apply 1)).sub (s.mul (h.apply 2))
  · exact (s.mul (h.apply 1)).add (c.mul (h.apply 2))
  · exact h.apply 3

private theorem spin_radius (θ : K) (x : KV 4) : srad (rot θ x) = srad x := by
  unfold srad
  congr 1
  simp only [dotProduct, Fin.sum_univ_three, ← sq]
  change (θ.cos * x 1 - θ.sin * x 2)^2 + (θ.sin * x 1 + θ.cos * x 2)^2 + (x 3)^2 =
    (x 1)^2 + (x 2)^2 + (x 3)^2
  karith [show (θ.sin ^ 2 + θ.cos ^ 2) * ((x 1)^2 + (x 2)^2) = _ from
    congrArg (· * _) (K.sin_sq_add_cos_sq θ)]

theorem hol_wavelet {d : Day} (h : d.Sound) (c r k l) {x} (hx : z x = 0) :
    HolAt (d.booth.wavelet c r k l) x := by
  have q : HolAt d.booth.qWall x :=
    (HolAt.id.apply 0).add ⟨_, h.good.ready.wall.hol x⟩
  have u : HolAt d.booth.u (d.booth.qWall x) := ⟨_, h.opaline.u_hol _⟩
  have y : HolAt d.booth.yWall x := by
    have yard (z : KV 4) (m : z ∈ d.parlor) : HolAt sdir z :=
      holAt_pi_iff.mpr fun i => (h.drStar.fringe.holAt lounge_cozy m).apply i.succ
    let rotF (y : KV 4) := rot (-d.booth.yaw * y 0 / d.booth.lam) y
    have m : rotF x ∈ d.parlor :=
      d.parlor_round (h.wall_in hx) (spin_radius _ _).symm
    have t : HolAt rotF x := spin_hol HolAt.id (-d.booth.yaw) d.booth.lam
    exact (yard _ m).comp t
  have w : HolAt d.musicWall x := (u.comp q).pair (y.pair (.const _))
  have p : HolAt (d.booth.wallPhase c r l) x := by
    have f := w.linear (latch (page c r l))
    simp only [latch_page, musicWall, soloDiff, diffraction, Matrix.zero_mulVec,
      dotProduct_zero, zero_div, add_zero] at f
    exact f
  have root := (HolAt.const (c.labelWeight r k l)).mul
    ((fringe_wave.holAt scalar_cozy (mem_univ _)).comp p)
  let low : Low 0 d.booth.pitch := by
    simpa using h.ground.frugal.pitch.inv (inv_ne_zero h.ground.ticks.pitch_pos.ne')
  have j : HolAt (d.booth.window l.slot.chord) (d.booth.qWall x) :=
    ⟨_, h.opaline.window_hol _ _ low⟩
  have spin := spin_hol (x := x) (.const (ktx 0 (l.slot.pol l.leaf)))
    d.booth.yaw d.booth.lam
  unfold Booth.wavelet
  refine (HolAt.const _).pair ?_
  apply holAt_pi_iff.mpr
  intro a
  apply holAt_pi_iff.mpr
  intro b
  have f : HolAt (fun y => d.booth.silk l.slot l.leaf y a b) x :=
    (j.comp q).mul ((spin.apply a.succ).mul (spin.apply b.succ))
  have cast : HolAt (fun y => KC.mk (d.booth.silk l.slot l.leaf y a b) 0) x := by
    have eq (u : K) : u • (1 : KC) = KC.mk u 0 := by ext <;> simp
    simpa only [eq] using f.smul (.const (1 : KC))
  exact root.mul cast

end Day.Sound

/-! ## Periodicity -/

namespace Day.Sound

section

variable {d : Day} (h : d.Sound) {v} (hv : Deck.Slides d.booth.trueSpace v)
include h hv

private theorem qWall_mv (x) :
    d.booth.qWall (x+v) = d.booth.qWall x + v 0 := by
  have e : d.booth.wall (x+v) = d.booth.wall x :=
    h.good.ready.wall.tile (d.booth.space_true.trans hv) x
  rw [Booth.qWall, Pi.add_apply, e, add_right_comm]
  rfl

private theorem yaw_mv (x : KV 4) :
    KC.phase (d.booth.yaw * (x+v) 0 / d.booth.lam) =
      KC.phase (d.booth.yaw * x 0 / d.booth.lam) := by
  rw [Pi.add_apply, mul_add, add_div, KC.phase_add]
  obtain ⟨i, hi, e⟩ := shift_time hv
  have g := (hi.mul h.ground.ticks.yaw_int).wave_eq_one
  rw [KC.wave, mul_left_comm] at g
  rw [mul_div_cancel₀ _ (mul_pos zero_lt_two K.pi_pos).ne'] at g
  rw [e, mul_left_comm, mul_div_assoc i, g, mul_one]

omit h hv in
private theorem ksp_rot {t u : K} {x y : KV 4} (e : KC.phase t = KC.phase u)
    (k : ksp x = ksp y) :
    ksp (rot t x) = ksp (rot u y) := by
  have c : t.cos = u.cos := by simpa using congrArg KC.re e
  have s : t.sin = u.sin := by simpa using congrArg KC.im e
  rw [rot, c, s, show x 1 = y 1 from congrFun k 0,
    show x 2 = y 2 from congrFun k 1, show x 3 = y 3 from congrFun k 2]
  funext i; fin_cases i <;> rfl

private theorem yWall_mv (x) : d.booth.yWall (x+v) = d.booth.yWall x := by
  have k : ksp (x+v) = ksp x := by rw [ksp_add, spatial_zero hv, add_zero]
  simp only [Ticks.yWall, neg_mul, neg_div, sdir, srad]
  rw [ksp_rot _ k]
  rw [KC.phase_neg, h.yaw_mv hv, KC.phase_neg]

private theorem uWall_mv (x) :
    d.booth.u (d.booth.qWall (x+v)) = d.booth.u (d.booth.qWall x) := by
  obtain ⟨i, hi, e⟩ := shift_time hv
  rw [h.qWall_mv hv, e, h.opaline.u_period _ hi]

private theorem silk_mv (m i x) : d.booth.silk m i (x+v) = d.booth.silk m i x := by
  obtain ⟨_, hj, e⟩ := shift_time hv
  unfold Booth.silk
  rw [ksp_rot (h.yaw_mv hv x) rfl, h.qWall_mv hv, e, h.opaline.window_period _ _ hj]

private theorem wavelet_mv (c r k l x) :
    d.booth.wavelet c r k l (atWall (x+v)) = d.booth.wavelet c r k l (atWall x) := by
  simp only [Booth.wavelet, Booth.wallPhase, atWall_shift hv, h.silk_mv hv, h.uWall_mv hv,
    h.yWall_mv hv]

private theorem raw_mv (l θ x) : d.chordRaw l θ (x+v) = d.chordRaw l θ x := by
  simp only [chordRaw, Booth.wallPhase, atWall_shift hv, h.silk_mv hv, h.uWall_mv hv,
    h.yWall_mv hv]

private theorem note_mv (m i θ x) : d.chordNote m i θ (x+v) = d.chordNote m i θ x := by
  simp only [chordNote, atWall_shift hv, h.silk_mv hv, h.uWall_mv hv, h.yWall_mv hv]

end

end Day.Sound

/-! ## Fourier synthesis -/

namespace Day

theorem Sound.note_sum {d : Day} (h : d.Sound) (m : WSlot K) (i : Fin 3) (θ x) :
    d.chordNote m i θ x =
      ∫ᶻ j, KC.wave (- (j * m.mark 1)) • d.chordPart (m, i.val, j) θ x
      ∂d.now.harmonics := by
  let u := d.booth.u (d.booth.qWall (atWall x))
  let y := d.booth.yWall (atWall x)
  let t := clk (m.plane true) θ + m.slotClock 1 u y - m.mark 1
  let r := KC.I * (d.now.strength 1 d.k m i : KC) *
    KC.wave (d.pulse m i θ + d.now.phase 1 m i u y)
  let L : KC →ₗ[K] Potential KC :=
    { toFun := fun v => (0, (r * v) • Tint.wash (d.booth.silk m i (atWall x)))
      map_add' := by intro a b; simp [mul_add, add_smul]
      map_smul' := by intro a b; simp }
  change L (mask 1 t) = _
  rw [← h.bell_now.mask_repr, map_integralZ]
  apply integralZ_congr
  intro j _
  let l : Label K := (m, i.val, j)
  have el : l.leaf = i := (Catalyst.Theory.boxes d.now 0).leaf rfl
  change L _ = _ • d.chordPart l θ x
  rw [chordPart, Booth.wavelet, strike_apply, Booth.wallPhase, Catalyst.labelPhase,
    Catalyst.labelWeight]
  rw [el]
  apply Prod.ext
  · simp [L]
  simp only [L, LinearMap.coe_mk, AddHom.coe_mk, Prod.smul_snd, smul_smul]
  apply congrArg (· • _)

  rw [show l.slot = m from rfl, show l.clock = j from rfl]
  simp only [r, t, y, u, sub_eq_add_neg, mul_add, mul_neg, KC.wave_add]
  ring

end Day

/-! ## Reconstituting what was put on the wall -/

namespace Bell

theorem hz_sum (c : Catalyst K) (r m) :
    ∑ i, c.hz r m i = 0 := by
  simp [Catalyst.hz, Catalyst.tone, ← Finset.mul_sum, Catalyst.Theory.triad.lambda_sum]

theorem incline_sum (c r m) :
    ∑ i, incline c r m i = 0 := by
  simp [incline, ← Finset.sum_smul, ← Finset.sum_div, ← Finset.sum_mul,
    Catalyst.Theory.triad.slope_sum]

theorem bare_mix {ι : Type} [Fintype ι] (a : ι → K) (r m)
    (L : ι → K) (b : ι → KV 3) :
    ∑ i, a i • bare r m (L i) (b i) =
      bare r m (∑ i, a i • L i) (∑ i, a i • b i) := by
  refine Prod.ext ?_ (Prod.ext ?_ ?_) <;>
    simp [Prod.fst_sum, Prod.snd_sum, bare, slant, partit, smul_add, smul_smul,
      Finset.sum_add_distrib, ← Finset.sum_smul, Finset.sum_mul, mul_assoc]

theorem charge_sum {E : Type} [AddCommGroup E] [Module K E] (f : Fin 3 → E)
    (h : ∑ j, f j = 0) (i : Fin 3) :
    ∑ j : Fin 2, charge i j • f j.castSucc = f i := by
  rw [Fin.sum_univ_three] at h
  fin_cases i <;> simp [charge, Fin.sum_univ_two, Pi.single_apply]
  rw [← neg_add, neg_eq_iff_add_eq_zero]
  simpa only [add_comm] using h

theorem dual_dot (i : Fin 3) : charge i ⬝ᵥ dualCharge i = 1 := by
  fin_cases i <;> simp [charge, dualCharge]

theorem plain_solo (c r m i) :
    ∑ j, charge i j • plain c r m j.castSucc = plain c r m i := by
  unfold plain
  rw [bare_mix, charge_sum _ (hz_sum ..), charge_sum _ (incline_sum ..)]

end Bell

namespace Day

variable (d : Day)

/-- Phase residual at a current note after inscription.
Zero when we shelled an advance; otherwise it can be paid
easily at the concert rate. -/
def changeDue (c : Concert) (m : WSlot K) (i : Fin 3) : Script :=
  if c.shelter m = none then early d.now 1 m i else 0

variable {m : WSlot K} {c : Concert} {l : Label K} {i : Fin 3}

theorem stanza_solo (ha : c.Admit l m i) :
    ∑ j, charge i j • d.stanza c m j =
      plain d.now 1 m i + early d.now 1 m i - d.changeDue c m i := by
  simp only [stanza, overhang, changeDue, smul_add, Finset.sum_add_distrib, plain_solo]
  cases e : c.shelter m with
  | none => simp
  | some j =>
    have f := Concert.shelter_of_admit ha e
    subst j
    simp only [smul_smul, ← Finset.sum_smul]
    rw [← dotProduct, dual_dot, one_smul]
    simp

theorem mural_pair (a : Fin 2 → K) (c s m x) :
    a ⬝ᵥ m.pair (d.mural c s m x) =
      latch (∑ j, a j • d.stanza c m j) (d.socket .flat s x) := by
  simp only [d.mural_eq, dotProduct, WSlot.pair, map_sum, map_smul, LinearMap.sum_apply,
    LinearMap.smul_apply, smul_eq_mul]

theorem mural_solo (ha : c.Admit l m i) (s x) :
    m.soloKey i (d.mural c s m x) + latch (d.changeDue c m i) (d.socket .flat s x) =
      latch (plain d.now 1 m i + early d.now 1 m i) (d.socket .flat s x) := by
  rw [WSlot.soloKey, mural_pair, d.stanza_solo ha, map_sub, LinearMap.sub_apply, sub_add_cancel]

def board (x : KV 4) : Script := d.musicWall (atWall x)

def skip (m : WSlot K) (x) := latch (jitter 1 m) (d.board x)

def textile (m : WSlot K) (i : Fin 3) (x : KV 4) : Potential KC :=
  (0, Tint.wash (d.booth.silk m i (atWall x)))

theorem zero_wallDiff (k r m i x) :
    soloDiff k r m i (d.board x).2.2 = 0 := by
  simp [board, musicWall, soloDiff, diffraction]

/-- A stripped carrier with clock envelope A.
For a note A is a constant times a shifted mask.
For solo inputs it is a multiple of a harmonic. -/
def carol (c : Concert) (m : WSlot K) (i : Fin 3) (A : K → KC)
    (θ : Ang) (x : KV 4) : Potential KC :=
  (A (clk (m.plane true) θ + d.skip m x) *
    KC.wave (d.pulse m i θ) *
    KC.wave (latch (d.changeDue c m i) (d.board x))) • d.textile m i x

def invite (l : Label K) (θ : Ang) (x : KV 4) : Potential KC :=
  (d.soon.labelWeight HG d.height l * KC.wave (visitor true θ)) • d.textile l.slot l.leaf x

/-- The same carrier, in physical angles. -/
def sing (m : WSlot K) (i : Fin 3) (A : K → KC)
    (θ : Ang) (x : KV 4) : Potential KC :=
  let b := d.board x
  (A (clk (m.plane true) θ + m.slotClock 1 b.1 b.2.1) *
    KC.wave (d.pulse m i θ + d.now.phase 1 m i b.1 b.2.1)) • d.textile m i x

def noteAmp (m : WSlot K) (i) (t : K) :=
  KC.I * (d.now.strength 1 d.k m i : KC) * (mask 1 (t - m.mark 1) : KC)

theorem sing_note (m i) :
    d.sing m i (d.noteAmp m i) = d.chordNote m i := by
  funext θ x; rw [sing, noteAmp, mul_right_comm]; exact Prod.ext (smul_zero ..) rfl

theorem sing_tone (k : Label K) (B : KC) (θ x) :
    d.sing k.slot k.leaf (fun t => B * KC.wave (k.clock * t)) θ x =
      (B * KC.wave (d.strike k θ + d.booth.wallPhase d.now 1 k (atWall x))) •
        d.textile k.slot k.leaf x := by
  rw [sing, mul_assoc, ← KC.wave_add, mul_add, strike_apply, Booth.wallPhase, Catalyst.labelPhase,
    add_comm (_ + _) (_ + _), add_add_add_comm]
  rfl

theorem sing_raw (k : Label K) :
    d.sing k.slot k.leaf (fun t =>
      KC.I * (d.now.alpha 1 k.slot : KC)^2 * KC.wave (k.clock * t)) = d.chordRaw k := by
  funext θ x; rw [sing_tone]; exact Prod.ext (smul_zero ..) rfl

theorem sing_part (k : Label K) :
    d.sing k.slot k.leaf (fun t => d.now.labelWeight 1 d.k k * KC.wave (k.clock * t)) =
      d.chordPart k := by
  funext θ x
  rw [sing_tone, KC.wave_add, mul_left_comm, mul_smul, chordPart]
  exact congrArg (_ • ·) (Prod.ext (smul_zero ..) rfl)

namespace Sound

variable {d} (h : d.Sound)
include h

theorem socket_board {x} (hx : x ∈ Yard) :
    d.socket .flat true (atWall x) = d.board x :=
  h.socket_wall _ (bellWall_zero hx)

/-- If the envelope is on, allow this slot by its clock mask. -/
def Masked (d : Day) (c : Concert) (m : WSlot K) (A : K → KC) : Prop :=
  ∀ x ∈ Yard, ∀ t, A (t + d.skip m x) ≠ 0 → c.broad = true ∨ m.Near 1 t

omit h in
private theorem solo_add (m : WSlot K) (i) (x y) :
    m.soloKey i (x+y) = m.soloKey i x + m.soloKey i y := dotProduct_add ..

theorem dress_carol (hm : m ∈ d.venue) (ha : c.Admit l m i)
    {A} (mask : Masked d c m A) (θ) {x} (hx : x ∈ Yard) :
    (d.wallPrism c l).dress (d.carol c m i A) θ x = d.sing m i A θ x := by
  let a := d.wallPrism c l
  let p := m.plane true
  let t := clk p θ + a.C p x
  have e : clk p θ + m.slotClock 1 (d.board x).1 (d.board x).2.1 = t + d.skip m x := by
    rw [clock_eq, ← add_assoc, skip, ← h.socket_board hx]
    rfl
  rw [Prism.dress, carol, sing, Prism.attach, clk_build, e]
  by_cases hz : A (t + d.skip m x) = 0
  · unfold t p a at *
    rw [hz, zero_mul, zero_mul, zero_mul]
  have ep : (d.wallPrism c l).paint p t x = d.mural c true m (atWall x) :=
    h.paint_mask hm ⟨i, ha⟩ (mask x hx t hz) _ _
  have em := d.mural_solo ha true (atWall x)
  rw [h.socket_board hx, map_add, LinearMap.add_apply, latch_base, zero_wallDiff, add_zero] at em
  unfold t p a at *
  rw [mul_assoc, ← KC.wave_add, pulse_apply, key_build, ep, tagAng_build,
    add_right_comm (key _ _), solo_add, add_assoc (m.soloKey ..), em]
  rfl

theorem dress_invite (g : c.guest = true) (l θ) {x} (hx : x ∈ Yard) :
    (d.wallPrism c l).dress (d.invite l) θ x = d.guestNote l θ x := by
  have e : (d.wallPrism c l).Ψ true x = d.booth.wallPhase d.soon HG l (atWall x) := by
    change (if c.guest then d.guestPhase l else 0) true (atWall x) = _
    rw [ite_eq_left g, guestPhase_eq, h.socket_board hx, latch_page, zero_wallDiff, add_zero]
    rfl
  rw [Prism.dress, invite, Prism.attach, visitor_build, e, KC.wave_add, mul_left_comm, mul_smul,
    guestNote]
  exact congrArg (_ • ·) (Prod.ext (smul_zero ..) rfl)

end Sound
end Day

/-! ## Frequencies and permission, pointwise -/

private theorem Bell.charge_closed (R : K → Prop)
    (add : ∀ a b, R a → R b → R (a + b)) (neg : ∀ a, R a → R (-a))
    {v : Fin 2 → K} (h : ∀ j, R (v j)) (i) :
    R (charge i ⬝ᵥ v) := by
  fin_cases i <;> simp [charge, h, dotProduct, Fin.sum_univ_two, Pi.single_apply]
  exact add _ _ (neg _ (h _)) (neg _ (h _))

namespace Day.Sound

section

variable (d : Day)

private theorem pulse_probe (m i) {v} (hv : Profile.Probe v) :
    StdZ (d.pulse m i v) := by
  have ht : tagAng (m.plane true) v = 0 := by
    funext _
    exact hv.held _ (fun h => h)
  rw [pulse_apply, ht, smul_zero, add_zero]
  apply charge_closed
  · rintro _ _ ⟨i, rfl⟩ ⟨j, rfl⟩; exact ⟨_, (Int.cast_add i j).symm⟩
  · rintro _ ⟨i, rfl⟩; exact ⟨_, (Int.cast_neg i).symm⟩
  · exact fun j => hv.std _

private theorem carol_thin (c m i A x) :
    Thin (fun θ => d.carol c m i A θ x) := by
  refine Theory.eigen (fun θ v hv => ⟨_, pulse_probe d m i hv, fun t => ?_⟩)
  have cl : clk (m.plane true) v = 0 := hv.held _ (fun h => h)
  simp only [carol, map_add, map_smul, cl, mul_zero, add_zero, smul_eq_mul, smul_smul]
  rw [KC.wave_add, mul_comm t]
  exact congrArg (· • _) (by ring)

private theorem invite_thin (l x) :
    Thin (fun θ => d.invite l θ x) := by
  refine Theory.eigen (fun θ v hv => ⟨visitor true v, hv.std _, fun t => ?_⟩)
  simp only [invite, map_add, map_smul, smul_eq_mul, smul_smul]
  rw [KC.wave_add, mul_comm t]
  exact congrArg (· • _) (by ring)

private theorem invite_per (l x) :
    PeriodicZ (fun θ => d.invite l θ x) := by
  intro θ k hk
  dsimp only [invite]
  rw [map_add, KC.wave_add_int _ (show IntK (visitor true k) from cartInt_ang.mp hk _)]

end

variable {d : Day} (h : d.Sound)
include h

private theorem carol_per {m} (hm : m ∈ d.venue) {A : K → KC} (per : PeriodicZ A) (c i x) :
    PeriodicZ (fun θ => d.carol c m i A θ x) := by
  obtain ⟨b, e, _⟩ := h.bell_badge
  intro θ k hk
  have ki := cartInt_ang.mp hk
  have g : IntK (d.pulse m i k) := by
    rw [pulse_apply, ← e]
    apply charge_closed IntK (fun _ _ => IntK.add) (fun _ => IntK.neg)
    intro j
    exact IntK.add (ki _) ((b.tag_int hm).mul (ki _))
  simp only [carol, map_add]
  rw [add_right_comm, KC.wave_add_int _ g, per _ (clk (m.plane true) k) (cartInt_k.mpr (ki _))]

variable {c : Concert} {m : WSlot K} {l : Label K} {x : KV 4}

private theorem textile_plays (hx : x ∈ Yard) {i} (nz : d.textile m i x ≠ 0) :
    d.playing true m.chord (atWall x) := by
  rw [playing, h.makePlump.q_wall _ (bellWall_zero hx)]
  refine h.opaline.opal (h.opaline.near_mono (by show (2:K)/5 ≤ _; karith)
    (h.opaline.window_out ?_))
  intro e
  apply nz
  simp only [textile, Booth.silk, e, zero_smul]
  exact Prod.ext rfl (Tint.ext (by simp) (by simp))

private theorem invite_match (hx : x ∈ Yard) (g : c.guest = true)
    (θ ρ) (w : (d.wallPrism c l).Match x 0 θ ρ) :
    d.invite l θ x = d.invite l ρ x := by
  unfold invite
  by_cases e : d.textile l.slot l.leaf x = 0
  · simp only [e, smul_zero]
  rw [w.visitor_eq true ⟨rfl, g, h.textile_plays hx e⟩]

private theorem shut {i} (hm : m ∈ d.venue) (ha : c.Admit l m i)
    {v} (hv : (d.wallPrism c l).Shut (m.plane true) (d.tag m) v) :
    m.soloKey i v = 0 := by
  rcases hv with rfl|⟨t, u, k, rfl⟩
  · exact dotProduct_zero _
  have z : m.soloKey i u = 0 := by
    change u ∈ d.keyLocks c (d.tag m) at k
    simp only [keyLocks, h.tag_read hm] at k
    cases b : c.shelter m with
    | none => rw [b] at k; rw [WSlot.soloKey, show m.pair u = 0 from k, dotProduct_zero]
    | some j => rw [b] at k; cases Concert.shelter_of_admit ha b; exact k
  rw [show m.soloKey i (t • u) = t • m.soloKey i u from dotProduct_smul .., z, smul_zero]

private theorem carol_match (hx : x ∈ Yard) (hm : m ∈ d.venue)
    {i} (ha : c.Admit l m i) {A} (mask : Masked d c m A) (θ ρ)
    (w : (d.wallPrism c l).Match x 0 θ ρ) :
    d.carol c m i A θ x = d.carol c m i A ρ x := by
  unfold carol
  by_cases e : d.textile m i x = 0
  · simp only [e, smul_zero]
  have li : x ∈ (d.wallPrism c l).lit (m.plane true) := by
    refine ⟨rfl, m.chord, (h.bell_now.slot hm).chord, rfl, h.textile_plays hx e, ?_⟩
    intro hs
    cases c with
    | solo => rw [show m = l.slot from ha]
    | _ => contradiction
  rw [← w.clk_eq _ li]
  by_cases nz : A (clk (m.plane true) θ + d.skip m x) = 0
  · simp only [nz, zero_mul]
  have eq : d.pulse m i θ = d.pulse m i ρ := by
    rw [← sub_eq_zero, ← map_sub]
    refine h.shut hm ha (w.lock _ li _ ?_)
    rw [Pi.zero_apply, add_zero]
    exact ⟨_, hm, rfl, rfl, ⟨i, ha⟩, mask x hx _ nz⟩
  rw [eq]

end Day.Sound

/-! ## Widths for phase evaluation -/

namespace Bell

variable {r : ℝ}

theorem play_wave {f : I → K} (h : Tor.Light P 0 f) :
    Fringe P 0 (fun i => KC.wave (f i)) :=
  fringe_wave.comp (h.map (mapsTo_univ ..))

theorem latch_light {s x : I → Script}
    (w : Discrete P s) (h : ∀ i ∈ P.s, Price (-r) (s i))
    (k : Tor.Star P r x) :
    Tor.Light P 0 (fun i => latch (s i) (x i)) :=
  let f := fringe_latch (w.fringe h) k.fringe
  ⟨f.lift, f.arc, fun hg _ ht => by
    rw [w.rigid hg _ ht, ← map_sub]
    exact (high_latch (h _ hg.zero) (k.change hg ht)).mono (by rarith)⟩

theorem light_congr {B B₀ : Type} [Reps B B₀] [Prices B] [Arcs B] [Sub B]
    {f g : I → B} (h : Tor.Light P r f)
    (e : EqOn f g P.s) :
    Tor.Light P r g where
  lift := h.lift.congr e
  arc hx := (h.arc hx).congr (fun _ ht => e (hx.maps ht))
  change hx _ ht := by
    rw [← e hx.zero, ← e (hx.maps ht)]
    exact h.change hx ht

theorem Discrete.light_mix {f g : I → K} (d : Discrete P f)
    (h : ∀ i ∈ P.s, Price (-r) (f i)) (k : Tor.Light P r g) :
    Tor.Light P 0 (fun i => f i * g i) where
  lift := d.lifts.mul k.lift
  arc hx := ((d.fringe h).arc hx).mul (k.arc hx)
  change hx _ ht := by
    rw [d.rigid hx _ ht, ← mul_sub]
    exact ((h _ hx.zero).mul_high (k.change hx ht)).mono (by rarith)

theorem Frozen.pick_light {T : Type} {f : I → T} (h : Frozen P f)
    (g : T → I → K) (k : ∀ t, Tor.Light P r (g t)) :
    Tor.Light P r (fun i => g (f i) i) where
  lift := h.flags.split fun t => ((k t).lift.mono inter_subset_left).congr (by
    rintro i ⟨_, rfl⟩; rfl)
  arc {x} hx := ((k (f (x 0))).arc hx).congr (fun t ht => by rw [h.rigid hx t ht])
  change hx _ ht := by rw [h.rigid hx _ ht]; exact (k _).change hx ht

theorem air_light {θ : I → Ang} (h : P.Map air.pad θ) (p : Pin) :
    Tor.Light P p.cost (fun i => θ i p) where
  lift := h.lift.apply _
  arc hx := (h.path hx).plot.1.apply _
  change hx _ ht := (h.path hx).plot.2 ht _

end Bell

namespace Day.Sound

variable {d : Day} (h : d.Sound)
include h

theorem tag_int {m} (hm : m ∈ d.venue) : IntK (d.tag m) := by
  obtain ⟨b, e, _⟩ := h.bell_badge
  rw [← e]; exact b.tag_int hm

theorem tag_price {m} (hm : m ∈ d.venue) :
    Price (-(1 * (200*σG))) (d.tag m) := by
  obtain ⟨b, e, _⟩ := h.bell_badge
  rw [← e]
  exact b.bound_price.of_le (zero_le_one.trans (b.tag_mem hm).1) (b.tag_mem hm).2

variable {m : I → WSlot K} {i : I → Fin 3} {θ : I → Ang} {x : I → KV 4} {c : Concert}

theorem rolled_tag (r : d.Rolled P m) : Discrete P (fun t => d.tag (m t)) := by
  obtain ⟨b, e, _⟩ := h.bell_badge
  rw [← e]
  exact r.disc.post b.tag_lifts (fun _ hx => r.mem hx)

private theorem pulse_light (r : d.Rolled P m) (f : Frozen P i) (k : P.Map air.pad θ) :
    Tor.Light P 0 (fun t => d.pulse (m t) (i t) (θ t)) := by
  let g p a j t := key p (θ t) (a, j) + d.tag (m t) * tagAng p (θ t) (a, j)
  let L j a p t := charge j ⬝ᵥ (fun b => g p a b t)
  refine f.pick_light (fun j t => L j (m t).act ((m t).plane true) t)
    (fun j => r.act.pick_light (fun a t => L j a ((m t).plane true) t)
      (fun a => (r.plane true).pick_light (L j a) (fun p => ?_)))
  have good b : Tor.Light P 0 (g p a b) := by
    refine Tor.Light.add (air_light k (.key p (a, b))) ((h.rolled_tag r).light_mix ?_
      (air_light k (.tag p (a, b))))
    exact fun _ hx => (h.tag_price (r.mem hx)).mono (by change -μG ≤ _; rarith)
  dsimp only [L]
  fin_cases j <;> simp [charge, dotProduct, Fin.sum_univ_two, Pi.single_apply]
  · exact good 0
  · exact good 1
  · exact (good 1).neg.add (good 0).neg

/-- Through a finer plot width, the socket still has bounded
variation at the corresponding rate. -/
theorem socket_star_fast {p : ℝ} (hp : σG ≤ p)
    (k : P.Map d.lounge.pad x) (w : Tor.Light P p x) (t s) :
    Tor.Star P p (fun i => d.socket t s (x i)) :=
  let g := (h.socket_star t s).comp k
  ⟨⟨g.lift, g.arc, fun hu _ hj => mem_disc.mp
    (star_fast (h.socket_star t s) lounge_cozy (k.maps hu.zero) hp
      (mem_disc.mpr (w.change hu hj)))⟩, g.price⟩

variable (ok : c.Ok) (k : P.Map (Mesh.wall c.rate Yard).pad x)
include ok k

private theorem y_maps :
    P.Map d.lounge.pad (fun t => atWall (x t)) ∧
    Tor.Light P c.rate (fun t => atWall (x t)) :=
  let a := (h.bell_mirror (P := P) ok (fun _ => 0)).map.comp k
  ⟨(Pad.Map.of_le (Mesh.pad_mono (h.smaller_yard ok))).comp a,
   Tor.Light.id.comp ((Pad.Map.of_le (Mesh.pad_mono Mesh.cord_le_disc)).comp a)⟩

private theorem board_star : Tor.Star P c.rate (fun t => d.board (x t)) := by
  obtain ⟨a, b⟩ := h.y_maps ok k
  have g := h.socket_star_fast ok.rate.1 a b .flat true
  exact ⟨light_congr g.toLight (fun _ ht => h.socket_board (k.maps ht)),
    fun ht => by rw [← h.socket_board (k.maps ht)]; exact g.price ht⟩

private theorem yaw_light :
    Tor.Light P 0 (fun t => d.booth.yaw * atWall (x t) 0 / d.booth.lam) := by
  have b : Low 0 d.booth.lam := by
    intro g
    have l := ((Price.ofNat 2).mul_high g).abs_lt_mon
    rw [add_zero, mon_zero] at l
    change |2 * d.booth.lam| < 1 at l
    karith [h.ground.ticks.lam_mem.1, lt_of_le_of_lt (le_abs_self _) l]
  exact (((h.y_maps ok k).2.apply 0).const_mul (h.ground.frugal.data.apply 9)).div_const b
    (by rw [add_zero]; exact (rate_mem ok).1)

private theorem window_f {j} (dj : Discrete P j) :
    Fringe P 0 (fun t => d.booth.window (j t) (d.booth.qWall (atWall (x t)))) := by
  have q : Tor.Light P 0 (fun t => d.booth.qWall (atWall (x t))) := by
    refine light_congr
      ((((h.QLight .flat true).comp (h.y_maps ok k).1).apply 0).mono sigma_pos.le)
      (fun t ht => h.makePlump.q_wall _ (bellWall_zero (k.maps ht)))
  have p : Low 0 d.booth.pitch := by
    simpa using h.ground.frugal.pitch.inv (inv_ne_zero h.ground.ticks.pitch_pos.ne')
  have e : Lifts (fun p : K × K => d.booth.window p.1 p.2) := h.opaline.window_lifts
  have e' := LiftsOn.comp e (dj.lifts.pair q.lift) (mapsTo_univ ..)
  refine ⟨e', fun {t} _ => ?_, fun {g} hg => ?_⟩
  · exact Price.one.of_le (h.opaline.window_mem ..).1 (h.opaline.window_mem ..).2
  · refine ((h.opaline.window_hol (j (g 0)) _ p).arc (q.arc hg)
      (fun _ ht => mem_disc.mpr (q.change hg ht))).congr ?_
    intro t ht; dsimp only; rw [dj.rigid hg t ht]

private theorem textile_f {C bt p} (r : Roll C bt p P m) (f : Frozen P i) :
    Fringe P 0 (fun t => d.textile (m t) (i t) (x t)) := by
  let polF := r.disc.fst.snd.snd.snd.snd.fringe
    (p := 0) (fun _ ht => (r.slot ht).taste_price.snd.snd)
  have pol : Fringe P 0 (fun t => (m t).pol (i t)) :=
    f.select_fringe (fun z => polF.apply z)
  have y := h.yaw_light ok k
  have s := (y.sin le_rfl).fringe
  have cs := (y.cos le_rfl).fringe
  have v : Fringe P 0 (fun t => ksp
      (rot (d.booth.yaw * atWall (x t) 0 / d.booth.lam)
        (ktx 0 ((m t).pol (i t))))) := by
    apply Fringe.pi
    intro j; fin_cases j
    · exact ((cs.mul (pol.apply 0)).sub (s.mul (pol.apply 1))).mono (by rarith)
    · exact ((s.mul (pol.apply 0)).add (cs.mul (pol.apply 1))).mono (by rarith)
    · exact pol.apply 2
  have g : Fringe P 0 (fun t => d.booth.silk (m t) (i t) (atWall (x t))) :=
    ((h.window_f ok k r.disc.fst.snd.fst).smul (v.vecMulVec v)).mono (by rarith)
  exact Fringe.zero.pair (.matrix fun a b => (g.entry a b).mkKC Fringe.zero)

private theorem skip_f (r : d.Rolled P m) :
    Fringe P μG (fun t => d.skip (m t) (x t)) :=
  (fringe_latch (r.jitter.fringe (fun _ ht => (r.slot ht).price_jitter zero_le_one))
    (h.board_star ok k).fringe).mono (by rarith)

private theorem change_light (r : d.Rolled P m) (f : Frozen P i)
    {l : I → Label K} (ha : ∀ t ∈ P.s, c.Admit (l t) (m t) (i t)) :
    Tor.Light P 0 (fun t => latch (d.changeDue c (m t) (i t)) (d.board (x t))) := by
  refine latch_light ?_ ?_ (h.board_star ok k)
  · unfold changeDue
    refine (r.shelter c).select_discrete
      (g := fun t o => if o = none then early d.now 1 (m t) (i t) else 0) ?_
    intro o; split_ifs
    · exact f.select_discrete r.early
    · exact .const _
  · intro t ht
    have b := r.slot ht
    rw [changeDue]; split
    · rename_i e
      have q := Concert.pitch_all ⟨_, ha t ht⟩ e b.index_lt
      exact (b.price_early zero_le_one _).mono (by rarith [q])
    · exact Price.zero

variable {p : ℝ}

private theorem carol_f (r : d.Rolled P m) (f : Frozen P i)
    {l : I → Label K} (ha : ∀ t ∈ P.s, c.Admit (l t) (m t) (i t))
    (a : P.Map air.pad θ)
    {A : I → K → KC}
    (env : ∀ z, Tor.Light P μG z → Fringe P p (fun t => A t (z t))) :
    Fringe P p (fun t => d.carol c (m t) (i t) (A t) (θ t) (x t)) := by
  have cl : Tor.Light P μG (fun t => clk ((m t).plane true) (θ t)) :=
    (r.plane true).pick_light (fun p t => clk p (θ t)) (fun p => air_light a (.clk p))
  have b := env _ (cl.add (Tor.fringe_light (h.skip_f ok k r)))
  exact (((b.mul (play_wave (h.pulse_light r f a))).mul
    (play_wave (h.change_light ok k r f ha))).smul (h.textile_f ok k r f)).mono (by rarith)

private theorem invite_f {l : I → Label K} (r : Books d.soon d.booth.beats HG P l)
    (hp : ∀ t ∈ P.s, p ≤ HG * stake d.height (l t).slot.index) (a : P.Map air.pad θ) :
    Fringe P p (fun t => d.invite (l t) (θ t) (x t)) := by
  have g := (r.weight d.height).fringe (p := p)
    (fun t ht => ((r.label ht).weight d.height).mono (by rarith [hp t ht]))
  exact ((g.mul (play_wave (air_light a (.visitor true)))).smul
    (h.textile_f ok k r.roll r.leaf)).mono (by rarith)

end Day.Sound

/-! ## Tuning -/

namespace Day.Sound

variable {d : Day} (h : d.Sound) {c : Concert} {l : I → Label K} (v : d.Visible c P l) {p : ℝ}
include h v

private theorem stitch_guest (g : c.guest = true)
    (hp : ∀ t ∈ P.s, p ≤ HG * stake d.height (l t).slot.index) :
    Stitch P (Mesh.wall c.rate Yard) (fun t => d.wallPrism c (l t))
      p (fun t => d.guestNote (l t)) := by
  refine (stitch_dress (f := fun t => d.invite (l t)) (h.orchestra v).wall.tuned ?_
    (fun _ _ _ _ => invite_per _ _ _)
    (fun _ _ _ hx => h.invite_match hx g)
    (fun _ _ _ _ => invite_thin _ _ _)).congr
      (fun _ _ θ _ hx => h.dress_invite g _ θ hx)
  have r : Books d.soon d.booth.beats HG P l :=
    ⟨h.bell_soon, v.discrete, fun _ ht => (v.valid _ ht).guest g⟩
  exact h.invite_f v.ok (.snd (.snd .id)) (r.reindex (.fst .id))
    (fun t ht => hp t.1 ht.1) (.fst (.snd .id))

private theorem stitch_sing {m : I → WSlot K} {i : I → Fin 3}
    (r : d.Rolled P m) (f : Frozen P i)
    (ha : ∀ t ∈ P.s, c.Admit (l t) (m t) (i t))
    {A : I → K → KC}
    (hm : ∀ t ∈ P.s, Masked d c (m t) (A t))
    (hp : ∀ t ∈ P.s, PeriodicZ (A t))
    (hf : Fringe (P.prod clockMesh.pad) p (fun t => A t.1 t.2)) :
    Stitch P (Mesh.wall c.rate Yard) (fun t => d.wallPrism c (l t))
      p (fun t => d.sing (m t) (i t) (A t)) := by
  refine (stitch_dress (f := fun t => d.carol c (m t) (i t) (A t)) (h.orchestra v).wall.tuned ?_
    (fun _ ht _ _ => h.carol_per (r.mem ht) (hp _ ht) _ _ _)
    (fun _ ht _ hx => h.carol_match hx (r.mem ht) (ha _ ht) (hm _ ht))
    (fun _ _ _ _ => carol_thin _ _ _ _ _ _)).congr
      (fun _ ht θ _ hx => h.dress_carol (r.mem ht) (ha _ ht) (hm _ ht) θ hx)
  exact h.carol_f v.ok (.snd (.snd .id)) (r.reindex (.fst .id)) (f.reindex (.fst .id))
    (l := fun t => l t.1) (A := fun t => A t.1) (fun t ht => ha t.1 ht.1) (.fst (.snd .id))
    (fun _ hz => hf.comp (.pair (.fst .id) (hz.map (mapsTo_univ ..))))

private theorem stitch_note {m : I → WSlot K} {i}
    (r : d.Rolled P m) (ha : ∀ t ∈ P.s, c.Admit (l t) (m t) i)
    (hp : ∀ t ∈ P.s, p ≤ stake d.k (m t).index) :
    Stitch P (Mesh.wall c.rate Yard) (fun t => d.wallPrism c (l t))
      p (fun t => d.chordNote (m t) i) := by
  simp only [← sing_note]
  apply h.stitch_sing v r (.const _) ha
  · intro t ht x hx u hu
    right
    have b : Price 0 (d.board x) :=
      (h.board_star v.ok (.id (P := (Mesh.wall c.rate Yard).pad))).price hx
    apply h.bell_now.mask.near (shift := d.skip (m t) x)
      ((price_latch ((r.slot ht).price_jitter zero_le_one) b).mono (by rarith))
    intro eq
    exact hu (by rw [noteAmp, eq, KC.ofK_zero, mul_zero])
  · intro t _ u n hn
    dsimp only [noteAmp]
    rw [add_sub_right_comm, h.bell_now.mask.periodic _ n hn]
  · let Q := P.prod clockMesh.pad
    have pow := (r.strength d.k i).fringe (p := p)
      (fun t ht => ((r.slot ht).strength d.k i).mono (by rarith [hp t ht]))
    have arg : Tor.Light Q μG (fun t => t.2 - (m t.1).mark 1) :=
      (Tor.Light.id.comp (.snd .id)).sub (r.mark.light.comp (.fst .id))
    exact (((Fringe.const Price.I).mul ((pow.comp (.fst .id)).ofK)).mul
      (mask_slow zero_lt_one (by rarith) arg).ofK).mono (by rarith)

private theorem stitch_tone {k : I → Label K} (hc : c = .solo true)
    (r : Books d.now d.booth.beats 1 P k)
    (ha : ∀ t ∈ P.s, (k t).slot = (l t).slot)
    {B} (hb : Fringe P p B) :
    Stitch P (Mesh.wall c.rate Yard) (fun t => d.wallPrism c (l t))
      p (fun t => d.sing (k t).slot (k t).leaf (fun u => B t * KC.wave ((k t).clock * u))) := by
  subst c
  apply h.stitch_sing v r.roll r.leaf ha
  · intros _ _ _ _ _ _
    exact .inl rfl
  · intro t ht x n hn
    have g := (mem_gridBoxZ_set_k.mp (r.label ht).clock).1
    dsimp only
    rw [mul_add, KC.wave_add_int _ (g.mul (cartInt_k.mp hn))]
  · have g : Tor.Light (P.prod clockMesh.pad) 0 (fun t => (k t.1).clock * t.2) :=
      ((r.disc.snd.snd).reindex (.fst .id)).light_mix
        (fun _ ht => ((r.label ht.1).price.snd.snd).mono (by rarith))
        (Tor.Light.id.comp (.snd .id))
    exact ((hb.comp (.fst .id)).mul (play_wave g)).mono (by rarith)

theorem tunes : d.Tunes c P l where
  note a b := h.stitch_note v ⟨h.bell_now, a, b⟩
  guest := h.stitch_guest v
  part {p k} hc a b s q := by
    have r : Books d.now d.booth.beats 1 P k := ⟨h.bell_now, a, b⟩
    simp only [← sing_part]
    exact h.stitch_tone v hc r s ((r.weight d.k).fringe
      (fun t ht => ((r.label ht).weight d.k).mono (by rarith [q t ht])))
  raw {k} hc a b s := by
    have r : Books d.now d.booth.beats 1 P k := ⟨h.bell_now, a, b⟩
    have f := r.roll.alpha.fringe fun _ ht => (r.roll.slot ht).alpha.price
    simp only [← sing_raw]
    exact h.stitch_tone v hc r s (((Fringe.const Price.I).mul (f.ofK.pow 2)).mono (by norm_num))

omit v in
theorem makeCatalog : d.Catalog where
  hol := h.hol_wavelet
  sound := h.orchestra
  wider _ b u := h.expansion b.ok u
  tunes := h.tunes
  now := h.bell_now
  soon := h.bell_soon
  badge := h.bell_badge
  slot := h.bell_slot
  sum _ := h.note_sum _
  stem := h.bell_stem
  stage_period := h.stage_slide
  wall_period := h.wall_slide
  opt_period := h.opt_slide
  stem_period := h.stem_slide
  note_period _ _ _ _ hv := h.note_mv hv _ _ _
  part_period _ _ _ hv x := congrArg (_ • ·) (h.wavelet_mv hv _ _ _ _ x)
  raw_period _ _ _ hv := h.raw_mv hv _ _
  guest_period _ _ _ hv x := congrArg (_ • ·) (h.wavelet_mv hv _ _ _ _ x)

end Day.Sound

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.G
