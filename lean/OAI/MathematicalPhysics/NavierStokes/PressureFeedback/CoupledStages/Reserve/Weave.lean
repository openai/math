module

public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.CoupledStages.Reserve.AngularPavingForEReserve
public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.NonlinearStack.ChamberCriterion
import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.PhaseKit
import OAI.Analysis.AsymptoticField.Tropical.NormRules
import OAI.Analysis.AsymptoticField.Ultrametric
import OAI.Analysis.AsymptoticField.Representatives
import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.Yard

/-!
# Weaving E slots from tiles

Paper III §RO. Each booth is assembled by summing the symbols
across its seats, localized to nested buffers. Read its leader
through the same seats.

* `garland`: aperture design for E wicks independently of banners.
* Once banner is settled, can supply the script's choices of signal
  data (carrier covector and dual, pulse amplitude).
* `band`: booths that can be used through the whole deployment.
* `Hears`: pointwise facts used to provide geometry permits; coupling of
  launch and activation for preceding strokes.
* `holds`: billing rule for these apertures.
* Main conclusions: `Weaving.good`, `Weaving.hear`.

At each angle of the angular design for a slot,
either there is a unique tile on stage (even allowing for
the outermost mask), or all the seats are dark. The static symbols
on stage can thus be read off tile by tile; we still aggregate over
all tiles to check regularity, billing and gates.
-/

open OAI.Analysis.AsymptoticField.SeparatedParameters
open scoped OAI.Analysis.AsymptoticField.Hyperfinite OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

noncomputable section
namespace PressureFeedback.CoupledStages.Reserve

open PressureFeedback NonlinearStack PolarPhase Analysis.AsymptoticField Set
open scoped FastCol Matrix Matrix.Norms.Elementwise

variable [Scale]

@[expose] public section

/-- Seat-specific data of one slot. -/
abbrev Strip (X : Type) := Seat → AsymptoticVector3 → X

/-- Seatwise script contribution to one slot. -/
structure Signal where
  k : Strip AsymptoticVector3
  r : Strip AsymptoticVector3
  amp : Strip 𝓡

namespace Layout

variable [p : Params] [HarmonicTransfer.Material.Farm]
variable (l : Layout) (b : Banner K 16) (i : ES)
variable {X : Type} {X₀ : ℕ → Type} [Model X X₀]
    [NormedAddCommGroup X] [NormedSpace 𝓡 X]

/-- Uniform spatial budget: at each seat. NI extends jointly on the table. -/
structure Smooth (f : Strip X) (A : ℝ) : Prop where
  ni : (l.table i).Joint b.W f
  reg : ∀ c ∈ l.seats i, RegularOn (f c) b.W
  jet : ∀ c ∈ l.seats i, ∀ x ∈ b.W, JetBound b.xdirs (f c) x A
  nn : 0 ≤ A

abbrev fee := p.B (E.row i).crew
abbrev cheap := p.B 329.15

/-- Costed sends: amplitude, covector, horizontal dual. Also a joint low price for
covector × amplitude (the booth checks product with a tick derivative). -/
structure Sends (s : Signal) : Prop where
  k : l.Smooth b i s.k (Real.exp (fee i))
  r : l.Smooth b i s.r (Real.exp (fee i))
  amp : l.Smooth b i s.amp (Real.exp cheap)
  pitch : ∀ c ∈ l.seats i, ∀ x ∈ b.W,
    LayerMatching.pitch b (embE i) (l.mode i c) x = s.k c x
  dual : ∀ c ∈ l.seats i, ∀ x ∈ b.W, s.k c x ⬝ᵥ s.r c x = 1 ∧ s.r c x 2 = 0
  cheap : ∀ c ∈ l.seats i, ∀ x ∈ b.W,
    ‖s.k c x‖ * ‖s.amp c x‖ ≤ Real.exp cheap
  support : ∀ c ∈ l.seats i, ∀ x ∈ b.W,
    s.amp c x ≠ 0 → i ≠ 0 ∧ x ∈ yard 6.01

end Layout

namespace Paver
section

variable (g : Paver) (l : Layout) (i : ES)

/-- Masks combined for one slot. -/
def mask (n : Fin 6) : Knurl K :=
  fun z => (l.table i).total (fun c => (g.tile i c).mask n z)

/-- Aperture design. -/
def garland : Wick K :=
  ⟨tick i, g.mask l i 1,
    fun z => (l.table i).total (fun c => (g.tile i c).mask 5 z • l.mode i c)⟩

/-- Aggregate a scalar coefficient with the innermost mask, e.g. for billing. -/
def mix (f : Strip 𝓡) : Knurl K :=
  fun z => (l.table i).total (fun c => (g.tile i c).mask 0 z * f c z.1)

/-- Zone of interest, extending to the whole buffer. -/
def Here (c : Seat) (z : Venue K) : Prop :=
  c ∈ l.seats i ∧ ‖(g.tile i c).mask 4 z‖ = 1

end

variable (g : Paver) (l : Layout) (s : ES → Signal)

/-- Booth for one slot. -/
def band (i : ES) : Booth K where
  tick := tick i
  reed.weak := !latch i
  reed.v z := (l.table i).total (fun c => (g.tile i c).shape z * (s i).amp c z.1)
  k z := (l.table i).total (fun c => (g.tile i c).mask 5 z • (s i).k c z.1)
  r z := (l.table i).total (fun c => (g.tile i c).mask 5 z • (s i).r c z.1)
  mask := g.mask l i 2
  buffer := g.mask l i 3
  small := 0

variable [p : Params] [HarmonicTransfer.Material.Farm]
variable (b : Banner K 16) (i : ES)
local notation "bo" => g.band l s

/-- At a seat, including its entire `Here` buffer: read the vector and tick slope.
Earlier latching strokes on the ancestor chain give *full* booth derivatives; earlier
non-latching strokes have closed wicks. -/
structure Hears (c : Seat) (z : Venue K) : Prop where
  stable {z'} : z' ∈ b.S → ‖b.cap (z' - z)‖ < 1 → g.Here l i c z'
  k : (bo i).k z = (s i).k c z.1
  dv : (bo i).dv z = (s i).amp c z.1 * (g.tile i c).slope z
  prior : ∀ k < i, latch k →
    g.Here l k (prior k c) z ∧ b.Active (embE k) z ∧
    (bo k).dv z = (s k).amp (prior k c) z.1
  apart : ∀ k < i, ¬ latch k → ¬ b.Active (embE k) z

/-- Seatwise multiplier correctness where needed (in-zone nonzero voice). -/
def Pays (x : AsymptoticVector3) (q : Knurl K) (a : Seat → 𝓡) : Prop :=
  ∀ c θ, g.Here l i c (x, θ) → (bo i).reed.v (x, θ) ≠ 0 → q (x, θ) = a c

/-- Seat stress weight from mean launch power times multiplier. -/
def share (i : ES) (x : AsymptoticVector3) (a : Seat → 𝓡) (c : Seat) :=
  a c * (s i).amp c x ^ 2 * g.mass i

/-- Whole-slot guarantee (‘holds’: seat-wise stress invoicing). -/
structure Heard : Prop where
  valid : (bo i).Valid b (embE i)
  price (h) : (bo i).Price b (Layout.fee i) Layout.cheap h
  opens {z} : z ∈ b.S →
    ((bo i).buffer z = 1 ∨ b.Active (embE i) z) →
    ∃ c, g.Here l i c z
  here {c z} : z ∈ b.S → g.Here l i c z → g.Hears l s b i c z
  mix {f A} : l.Smooth b i f A →
    b.Ratchet (embE i) (g.mix l i f) ∧ (∀ z ∈ b.S, ‖g.mix l i f z‖ ≤ A) ∧
      ∀ x ∈ b.W, g.Pays l s i x (g.mix l i f) (fun c => f c x)
  holds {w : World K} {u : Isle w 16} {x q a}
      {S : Seat → 𝓡 → AsymptoticMatrix3} :
    x ∈ b.W →
    u.Book (embE i) x b → u.amp (embE i) = (bo i).reed.v →
    b.Nice q → g.Pays l s i x q a →
    (∀ c θ, g.Here l i c (x, θ) → b.Active (embE i) (x, θ) →
      (bo i).reed.v (x, θ) ≠ 0 →
      u.Pays (embE i) (x, θ) u.start (S c)) →
    u.Bill (embE i) x (fun θ => q (x, θ))
      (fun t => (l.table i).total fun c => g.share s i x a c • S c t)

end Paver
end

/-! ## Implementation -/

variable {l : Layout} {g : Paver} {b : Banner K 16}
variable {i : ES} {c : Seat} {z : Venue K} {j : Fin 6}

lemma nz_unit {u : 𝓡} (e : ‖u‖ = 1) : u ≠ 0 :=
  norm_ne_zero_iff.mp (ne_zero_of_eq_one e)

variable [p : Params] [HarmonicTransfer.Material.Farm]

/-- Workspace requirements before the apertures enter service. -/
structure Stage (l : Layout) (g : Paver) (b : Banner K 16) : Prop where
  valid : l.Valid
  paves : l.Paves g
  plan : EP.plan.Uses b
  thick : b.Thick

namespace Stage

variable (h : Stage l g b)
include h

lemma tile (hc : c ∈ l.seats i) : l.SeatOK g b i c :=
  h.paves.tile h.plan i c hc

lemma tick_slot (i : ES) : b.slot (tick i) = embE i := by rw [h.plan.slot]; rfl

lemma support (hc : c ∈ l.seats i) : b.Here (embE i) (l.mode i c) := by
  rw [Banner.Here, h.plan.slot]
  exact h.valid.slot i c hc

/-! ## Occupancy -/

/-- This seat is occupied (weakest test). -/
structure Hit (_h : Stage l g b) (i : ES) (z : Venue K) (c : Seat) : Prop where
  mem : c ∈ l.seats i
  dom : z ∈ b.S
  outer : (g.tile i c).mask 5 z ≠ 0

lemma at_mask (hz : z ∈ b.S) (hc : c ∈ l.seats i) (m : (g.tile i c).mask j z ≠ 0) :
    h.Hit i z c := by
  refine ⟨hc, hz, ?_⟩
  rcases lt_or_eq_of_le (show j ≤ 5 from Fin.le_last _) with lt | rfl
  · exact ne_zero_of_eq_one ((h.tile hc).nest z j 5 lt m)
  · exact m

lemma at_shape (hz : z ∈ b.S) (hc : c ∈ l.seats i) (m : (g.tile i c).shape z ≠ 0) :
    h.Hit i z c :=
  h.at_mask hz hc (ne_zero_of_eq_one ((h.tile hc).active z m))

lemma at_here (hz : z ∈ b.S) (hc : g.Here l i c z) :
    h.Hit i z c := h.at_mask hz hc.1 (nz_unit hc.2)

structure Blank (h : Stage l g b) (i : ES) (z : Venue K) : Prop where
  dom : z ∈ b.S
  none {c : Seat} : ¬ h.Hit i z c

lemma branches (i : ES) (hz : z ∈ b.S) : (∃ c, h.Hit i z c) ∨ h.Blank i z :=
  or_iff_not_imp_left.mpr fun n => ⟨hz, not_exists.mp n _⟩

lemma mask_none (hz : z ∈ b.S) (hc : c ∈ l.seats i) (nh : ¬ h.Hit i z c) (j) :
    (g.tile i c).mask j z = 0 :=
  not_ne_iff.mp (fun m => nh (h.at_mask hz hc m))

lemma shape_none (hz : z ∈ b.S) (hc : c ∈ l.seats i) (nh : ¬ h.Hit i z c) :
    (g.tile i c).shape z = 0 :=
  not_ne_iff.mp (fun m => nh (h.at_shape hz hc m))

variable {h} {d : Seat}

lemma Hit.unique (u : h.Hit i z c) (v : h.Hit i z d) : c = d :=
  (h.tile u.mem).disjoint z u.outer _ v.mem v.outer

section
variable {X : Type} {X₀ : ℕ → Type} [Model X X₀]
  [NormedAddCommGroup X] [NormedSpace 𝓡 X] [ModelVectorSpace X X₀]
variable {f : Seat → X}

lemma Hit.total (u : h.Hit i z c)
    (hf : ∀ d ∈ l.seats i, ¬ h.Hit i z d → f d = 0) :
    (l.table i).total f = f c :=
  (l.table i).single u.mem (fun d hd ne => hf d hd (fun v => ne (v.unique u)))

lemma Blank.total (u : h.Blank i z)
    (hf : ∀ d ∈ l.seats i, ¬ h.Hit i z d → f d = 0) :
    (l.table i).total f = 0 :=
  (l.table i).eq_zero (fun d hd => hf d hd u.none)

end

lemma Hit.price (u : h.Hit i z c) (j) : ‖(g.tile i c).mask j z‖ ≤ 1 :=
  (((h.tile u.mem).mask j).jet z u.dom).norm

lemma Hit.mask (u : h.Hit i z c) (j) : g.mask l i j z = (g.tile i c).mask j z :=
  u.total fun _ hd n => h.mask_none u.dom hd n j

lemma Blank.mask (u : h.Blank i z) (j) : g.mask l i j z = 0 :=
  u.total fun _ hd n => h.mask_none u.dom hd n j

lemma Hit.mode (u : h.Hit i z c) (full : (g.tile i c).mask 5 z = 1) :
    (g.garland l i).mode z = l.mode i c := by
  simp only [Paver.garland]
  rw [u.total]
  · rw [full, one_smul]
  · exact fun _ hd n => by rw [h.mask_none u.dom hd n, zero_smul]

lemma Hit.nest (u : h.Hit i z c) (m : (g.tile i c).mask j z ≠ 0)
    (k : Fin 6) (lt : j < k) : (g.tile i c).mask k z = 1 :=
  (h.tile u.mem).nest z j k lt m

lemma Hit.here (u : h.Hit i z c) (m : (g.tile i c).mask j z ≠ 0) (lt : j < 4) :
    g.Here l i c z :=
  ⟨u.mem, by rw [u.nest m 4 lt, norm_one]⟩

lemma Hit.garland (u : h.Hit i z c) (m : (g.tile i c).mask 0 z ≠ 0) :
    (g.garland l i).lit z ∧ (g.garland l i).mode z = l.mode i c :=
  ⟨show ‖g.mask l i 1 z‖ = 1 by rw [u.mask, u.nest m 1 (by decide), norm_one],
   u.mode (u.nest m 5 (by decide))⟩

lemma Hit.shore (u : h.Hit i z c) : z.1 ∈ yard 6.05 :=
  (h.tile u.mem).shore z u.outer

variable (h)

lemma on_mask (hz : z ∈ b.S) (m : g.mask l i j z ≠ 0) :
    ∃ c, h.Hit i z c ∧ (g.tile i c).mask j z ≠ 0 := by
  rcases h.branches i hz with ⟨c, u⟩ | v
  · exact ⟨c, u, u.mask j ▸ m⟩
  · exact (m (v.mask j)).elim

lemma on_lit (hz : z ∈ b.S) (lit : (g.garland l i).lit z) :
    ∃ c, h.Hit i z c ∧ (g.tile i c).mask 1 z ≠ 0 ∧
      (g.garland l i).mode z = l.mode i c := by
  obtain ⟨c, u, m⟩ := h.on_mask (j := 1) hz (nz_unit lit)
  exact ⟨c, u, m, u.mode (u.nest m 5 (by decide))⟩

lemma light (hz : z ∈ b.S) (i j) : ‖g.mask l i j z‖ ≤ 1 := by
  rcases h.branches i hz with ⟨c, u⟩ | v
  · rw [u.mask]; exact u.price j
  · simp [v.mask]

/-! ## Latches -/

variable {h}

lemma Hit.prior (u : h.Hit i z c) {k} (lt : k < i) (lk : latch k) :
    h.Hit k z (prior k c) ∧
    (g.tile k (prior k c)).mask 0 z ≠ 0 ∧
    (k ≠ 0 → (g.tile k (prior k c)).slope z = 1) :=
  let ⟨m, s⟩ := (h.tile u.mem).laminar z u.outer k lt lk
  ⟨h.at_mask u.dom (h.valid.prior u.mem lt lk) (ne_zero_of_eq_one m), ne_zero_of_eq_one m, s⟩

lemma Hit.apart (u : h.Hit i z c) {k} (lt : k < i) (lk : ¬ latch k) :
    ¬ (g.garland l k).lit z := by
  intro lit
  obtain ⟨d, v, -⟩ := h.on_lit u.dom lit
  exact v.outer ((h.tile u.mem).weak z u.outer k lt lk d v.mem)

/-! ## Aggregation -/

variable (h)

lemma mask_foil (i j) : ∃ p, b.Foil (embE i).castSucc (g.mask l i j) p :=
  (l.table i).foil h.thick (h.paves.mask b.S i j) (fun _ hc => (h.tile hc).mask j)

lemma mode_foil (i) : ∃ p, b.Foil (embE i).castSucc (g.garland l i).mode p := by
  have ni : (l.table i).Joint b.S (fun c _ => l.mode i c) :=
    fun s => (h.valid.ni i s).comp NearlyInternalOn.id.fst (fun _ hy => hy.1)
  exact (l.table i).foil h.thick (f := fun c z => (g.tile i c).mask 5 z • l.mode i c)
    ((h.paves.mask b.S i 5).smul ni) (fun _ hc =>
      ((h.tile hc).mask 5).smul ((.const _ : b.Foil _ _ _).mono (h.valid.price _ _ hc).1.le))

lemma good (i) : (g.garland l i).Good b (embE i) := by
  obtain ⟨_, m⟩ := h.mask_foil i 1
  obtain ⟨_, q⟩ := h.mode_foil i
  refine ⟨h.tick_slot i, m.nice, (fun _ hz => h.light hz i 1), m.early, q.reg,
    fun k => (q.apply k).early, ?_, ?_, ?_⟩
  all_goals
    intro z hz lit
    obtain ⟨c, u, -, mode⟩ := h.on_lit hz lit
    rw [mode]
  · exact h.valid.integer i c u.mem
  · exact h.support u.mem
  · exact h.valid.tick i c u.mem

end Stage

/-- Workspace in service for a slot family. -/
structure Concert (l : Layout) (g : Paver) (b : Banner K 16) (s : ES → Signal) : Prop
    extends Stage l g b where
  ok : b.OK
  uses (i : ES) : (g.garland l i).Uses b (embE i)
  core : yard 6.05 ⊆ b.core
  send (i : ES) : l.Sends b i (s i)

variable {s : ES → Signal}

namespace Concert

variable (h : Concert l g b s)
include h

lemma active (hz : z ∈ b.S) :
    b.Active (embE i) z ↔ (g.garland l i).lit z :=
  Wick.SetUp.active ⟨h.good i, h.uses i⟩ hz

/-! ## Gates

Room for later seats only where all earlier latches are open. -/

lemma turn {n x θ θ'} (u : h.Hit i (x, θ) c) (t : b.Turn n x θ θ') :
    l.Agree i c θ θ' := by
  intro k lt lk
  obtain ⟨v, m, -⟩ := u.prior lt lk
  exact t.dot (h.uses k) (h.support v.mem) (fun _ => v.garland m)

lemma mask_gate (hc : c ∈ l.seats i) (j) : b.Gated ((g.tile i c).mask j) :=
  Banner.gated_of_turn h.ok fun _ x θ θ' t m =>
    (h.tile hc).stable j x θ θ' (h.turn (h.at_mask ⟨t.mem, trivial⟩ hc m) t)

lemma shape_gate (hc : c ∈ l.seats i) : b.Gated (g.tile i c).shape := by
  refine Banner.gated_of_turn h.ok ?_
  intro n x θ θ' t m
  have u := h.at_shape (z := (x, θ)) ⟨t.mem, trivial⟩ hc m
  refine (h.tile hc).shape_stable x θ θ' (h.turn u t) ?_
  exact t.dot (h.uses i) (h.support hc)
    (fun _ => u.garland (ne_zero_of_eq_one ((h.tile hc).active _ m)))

lemma ratchet (i j) : b.Ratchet (embE i) (g.mask l i j) :=
  let ⟨_, m⟩ := h.mask_foil i j
  ⟨m.nice, (fun z hz n a ga => (l.table i).congr fun _ hc => h.mask_gate hc j z hz n a ga),
   m.early⟩

/-! ## Spatial seat signals -/

variable {A : ℝ}
section
variable {X : Type} {X₀ : ℕ → Type} [Model X X₀]
  [NormedAddCommGroup X] [NormedSpace 𝓡 X] [ModelVectorSpace X X₀]
variable {f : Strip X}

omit h p [HarmonicTransfer.Material.Farm] [ModelVectorSpace X X₀] in
lemma joint (hf : l.Smooth b i f A) :
    (l.table i).Joint b.S (fun c z => f c z.1) :=
  hf.ni.comp NearlyInternalOn.id.fst (fun _ hz => hz.1)

omit h p [HarmonicTransfer.Material.Farm] [ModelVectorSpace X X₀] in
lemma spatial {n} (hf : l.Smooth b i f A) (hc : c ∈ l.seats i) :
    b.Foil n (fun z => f c z.1) A :=
  .spatial (hf.reg c hc) (hf.jet c hc)

/-- Mixed seat signal, arbitrary mask index. -/
def spool (l : Layout) (g : Paver) (i : ES) (j : Fin 6) (f : Strip X) (z : Venue K) : X :=
  (l.table i).total (fun c => (g.tile i c).mask j z • f c z.1)

lemma spool_foil (hf : l.Smooth b i f A) (j) :
    ∃ p, b.Foil (embE i).castSucc (spool l g i j f) p :=
  (l.table i).foil h.thick ((h.paves.mask b.S i j).smul (joint hf))
    (fun _ hc => ((h.tile hc).mask j).smul (spatial hf hc))

omit [ModelVectorSpace X X₀] in
lemma spool_gate (i j) (f : Strip X) (z) (hz : z ∈ b.S) (n a) (ga : z ∈ b.gate n a) :
    spool l g i j f (z.1, z.2 + a) = spool l g i j f z :=
  (l.table i).congr fun c hc =>
    congrArg (· • f c z.1) (h.mask_gate hc j z hz n a ga)

lemma spool_hit (u : h.Hit i z c) (j) (f : Strip X) :
    spool l g i j f z = (g.tile i c).mask j z • f c z.1 :=
  u.total fun _ hd n => by rw [h.mask_none u.dom hd n, zero_smul]

lemma spool_blank (v : h.Blank i z) (j) (f : Strip X) :
    spool l g i j f z = 0 :=
  v.total fun _ hd n => by rw [h.mask_none v.dom hd n, zero_smul]

lemma spool_price (hf : l.Smooth b i f A) (j) (hz : z ∈ b.S) :
    ‖spool l g i j f z‖ ≤ A := by
  rcases h.branches i hz with ⟨c, u⟩ | v
  · rw [h.spool_hit u, norm_smul]
    exact (mul_le_of_le_one_left (norm_nonneg _) (u.price j)).trans
      (hf.jet c u.mem _ hz.1).norm
  · rw [h.spool_blank v, norm_zero]
    exact hf.nn
end

lemma spool_ratchet {f : Strip AsymptoticVector3} (hf : l.Smooth b i f A) (j k) :
    b.Ratchet (embE i) (spool l g i j f · k) :=
  let ⟨_, q⟩ := h.spool_foil hf j
  ⟨(q.apply k).nice, (fun _ hz _ _ ga => congrFun (h.spool_gate i j f _ hz _ _ ga) k),
    (q.apply k).early⟩

local notation "bo" => g.band l s

/-! ## The voice -/

lemma foil (i) : ∃ p, b.Foil (embE i).succ (bo i).reed.v p :=
  (l.table i).foil h.thick (f := fun c z => (g.tile i c).shape z * (s i).amp c z.1)
    ((h.paves.shape b.S i).mul (joint (h.send i).amp)) fun _ hc =>
    (h.tile hc).shape.mul (spatial (h.send i).amp hc)

lemma nice (i) : b.Nice (bo i).reed.v := (h.foil i).choose_spec.nice

lemma launched (u : h.Hit i z c) :
    (bo i).reed.v z = (g.tile i c).shape z * (s i).amp c z.1 := by
  simp only [Paver.band]
  exact u.total fun _ hd n => by rw [h.shape_none u.dom hd n, zero_mul]

lemma silent (v : h.Blank i z) : (bo i).reed.v z = 0 := by
  simp only [Paver.band]
  exact v.total fun _ hd n => by rw [h.shape_none v.dom hd n, zero_mul]

lemma at_voice (hz : z ∈ b.S) (ne : (bo i).reed.v z ≠ 0) : ∃ c, h.Hit i z c :=
  (h.branches i hz).resolve_right (fun v => ne (h.silent v))

lemma voice_mask (u : h.Hit i z c) (ne : (bo i).reed.v z ≠ 0) :
    (g.tile i c).mask 0 z = 1 := by
  rw [h.launched u] at ne
  exact (h.tile u.mem).active z (left_ne_zero_of_mul ne)

open Banner

lemma sound (u : h.Hit i z c) :
    Sound (fun t => (bo i).reed.v (z + t • e (tick i)))
      ((s i).amp c z.1 * (g.tile i c).slope z) := by
  have a := h.tile u.mem
  refine ((a.sound z).scale _).congr fun t => ?_
  have v : h.Hit i (z + t • e (tick i)) c :=
    ⟨u.mem, travel u.dom _ _, by
      rw [Early.tick (a.mask 5).early u.dom (h.tick_slot i)]
      exact u.outer⟩
  rw [h.launched v, mul_comm]
  simp [e]

lemma mute (v : h.Blank i z) :
    Sound (fun t => (bo i).reed.v (z + t • e (tick i))) 0 := by
  refine Sound.zero.congr fun t => h.silent ⟨travel v.dom _ _, fun {c} u => ?_⟩
  have m := u.outer
  rw [Early.tick ((h.tile u.mem).mask 5).early v.dom (h.tick_slot i)] at m
  exact v.none ⟨u.mem, v.dom, m⟩

lemma dv (u : h.Hit i z c) :
    (bo i).dv z = (s i).amp c z.1 * (g.tile i c).slope z :=
  (h.sound u).deriv (h.nice i) u.dom

lemma voice (i) : b.Voice (embE i) (bo i).reed.v where
  toNice := h.nice i
  compact z hz no := by
    by_contra n
    obtain ⟨_, u⟩ := h.at_voice hz n
    exact no (h.core u.shore)
  gated z hz n a ga := by
    simp only [Paver.band]
    exact (l.table i).congr fun _ hc => by rw [h.shape_gate hc z hz n a ga]
  early := (h.foil i).choose_spec.early
  mean := by
    refine avg_zero_of_tick (h.nice i).reg.ni (h.tick_slot i) fun z hz => ?_
    rcases h.branches i hz with ⟨c, u⟩ | v
    · exact (h.sound u).mean
    · exact (h.mute v).mean

/-! ## Prices -/

lemma k_hit (u : h.Hit i z c) :
    (bo i).k z = (g.tile i c).mask 5 z • (s i).k c z.1 :=
  h.spool_hit u 5 _

lemma r_hit (u : h.Hit i z c) :
    (bo i).r z = (g.tile i c).mask 5 z • (s i).r c z.1 :=
  h.spool_hit u 5 _

lemma horizontal (i) (hz : z ∈ b.S) : (bo i).r z 2 = 0 := by
  rcases h.branches i hz with ⟨c, u⟩ | v
  · rw [h.r_hit u, Pi.smul_apply, ((h.send i).dual _ u.mem _ hz.1).2, smul_zero]
  · rw [show (bo i).r z = 0 from h.spool_blank v 5 (s i).r]; rfl

lemma chirp (i) (hz : z ∈ b.S) :
    ‖(bo i).k z‖ * ‖(bo i).dv z‖ ≤ Real.exp Layout.cheap := by
  rcases h.branches i hz with ⟨c, u⟩ | v
  · rw [h.k_hit u, h.dv u, norm_smul, norm_mul]
    trop [u.price 5, norm_le_of_abs_le ((h.tile u.mem).slope z),
      (h.send i).cheap _ u.mem _ hz.1]
  · rw [show (bo i).k z = 0 from h.spool_blank v 5 (s i).k, norm_zero, zero_mul]
    exact (Real.exp_pos _).le

lemma loud (i) (hz : z ∈ b.S) :
    ‖(bo i).reed.v z‖ ≤ Real.exp Layout.cheap := by
  rcases h.branches i hz with ⟨c, u⟩ | v
  · rw [h.launched u, norm_mul]
    exact (mul_le_of_le_one_left (norm_nonneg _) ((h.tile u.mem).shape.jet z hz).norm).trans
      ((h.send i).amp.jet _ u.mem _ hz.1).norm
  · rw [h.silent v, norm_zero]
    exact (Real.exp_pos _).le

lemma price [Separated p] (i r) :
    (bo i).Price b (Layout.fee i) Layout.cheap r where
  da := by
    rw [h.plan.da]
    change ‖unitAt (E.row i).da‖ ≤ _
    trop [E.rungs i]
  k := h.spool_price (h.send i).k 5
  r := h.spool_price (h.send i).r 5
  horizontal := h.horizontal i
  loud := h.loud i
  chirp := h.chirp i
  small := fun _ => by change ‖(0 : AsymptoticMatrix3)‖ ≤ _; rw [norm_zero]; exact (Real.exp_pos _).le
  block := fun _ _ _ => rfl

/-! ## Reading the booth -/

lemma k_here (hz : z ∈ b.S) (hc : g.Here l i c z) : (bo i).k z = (s i).k c z.1 := by
  have u := h.at_here hz hc
  rw [h.k_hit u, u.nest (nz_unit hc.2) 5 (by decide), one_smul]

lemma dual (hz : z ∈ b.S) (hc : g.Here l i c z) : (bo i).k z ⬝ᵥ (bo i).r z = 1 := by
  have u := h.at_here hz hc
  rw [h.k_here hz hc, h.r_hit u, u.nest (nz_unit hc.2) 5 (by decide), one_smul]
  exact ((h.send i).dual _ hc.1 _ hz.1).1

lemma hears (hz : z ∈ b.S) (hc : g.Here l i c z) :
    g.Hears l s b i c z where
  stable {y} _ ne := by
    have m := (h.tile hc.1).mask 4
    have e := h.thick.tiny m.nice (fun x hx => (m.jet x hx).norm) hz ne
    rw [add_sub_cancel, ← hc.2] at e
    exact ⟨hc.1, (um_eq_of_near e).trans hc.2⟩
  k := h.k_here hz hc
  dv := h.dv (h.at_here hz hc)
  prior k lt lk := by
    obtain ⟨v, m, S⟩ := (h.at_here hz hc).prior lt lk
    refine ⟨v.here m (by decide), (h.active hz).mpr (v.garland m).1, ?_⟩
    rw [h.dv v]
    by_cases a : (s k).amp (prior k c) z.1 = 0
    · rw [a, zero_mul]
    · rw [S ((h.send k).support _ v.mem _ hz.1 a).1, mul_one]
  apart k lt lk := (h.active hz).not.mpr ((h.at_here hz hc).apart lt lk)

lemma opens (hz : z ∈ b.S) (on : (bo i).buffer z = 1 ∨ b.Active (embE i) z) :
    ∃ c, g.Here l i c z := by
  rcases on with buf | act
  · obtain ⟨c, u, m⟩ := h.on_mask (j := 3) hz (ne_zero_of_eq_one buf)
    exact ⟨c, u.here m (by decide)⟩
  · obtain ⟨c, u, m, -⟩ := h.on_lit hz ((h.active hz).mp act)
    exact ⟨c, u.here m (by decide)⟩

lemma validates (i) : (bo i).Valid b (embE i) where
  slot := h.tick_slot i
  voice := h.voice i
  k := h.spool_ratchet (h.send i).k 5
  r := h.spool_ratchet (h.send i).r 5
  small := fun _ _ => .const 0
  mask := h.ratchet i 2
  buffer := (h.ratchet i 3).toNice
  light := fun hz => h.light hz i 2
  onMask := fun hz m =>
    let ⟨_, u, n⟩ := h.on_mask (j := 2) hz m
    (u.mask 3).trans (u.nest n 3 (by decide))
  onBuffer := by
    intro z hz buf no
    obtain ⟨_, hc⟩ := h.opens hz (.inl buf)
    have e := h.dual hz hc
    rw [no, zero_dotProduct] at e
    exact zero_ne_one e
  shield := fun hz act =>
    let ⟨_, u, m, _⟩ := h.on_lit hz ((h.active hz).mp act)
    (u.mask 2).trans (u.nest m 2 (by decide))
  dual := fun hz act =>
    let ⟨_, hc⟩ := h.opens hz (.inr act)
    h.dual hz hc
  mode := by
    intro z hz act
    obtain ⟨c, u, m, mode⟩ := h.on_lit hz ((h.active hz).mp act)
    refine ⟨l.mode i c, h.support u.mem, h.valid.tick i c u.mem, ?_, ?_⟩
    · intro a ha ne
      exact (h.uses i).mem.mpr ⟨ha, fun _ => by rw [mode]; exact ne⟩
    · rw [h.k_here hz (u.here m (by decide))]
      exact (h.send i).pitch _ u.mem _ hz.1

/-! ## Billing -/

variable {x : AsymptoticVector3}

lemma weight (hx : x ∈ b.W) (hc : c ∈ l.seats i) (a : Seat → 𝓡) :
    Isle.Weight (fun θ => a c * ((g.tile i c).shape (x, θ) * (s i).amp c x) ^ 2)
      (g.share s i x a c) := by
  unfold Paver.share
  by_cases no : (s i).amp c x = 0
  · simpa [no] using (Isle.Weight.const (I := K) 0)
  · obtain ⟨-, hy⟩ := (h.send i).support _ hc _ hx no
    have e : (fun θ => a c * ((g.tile i c).shape (x, θ) * (s i).amp c x) ^ 2)
        = fun θ => a c * (s i).amp c x ^ 2 * ((g.tile i c).shape (x, θ)) ^ 2 := by
      funext θ; ring
    rw [e]
    exact ((h.tile hc).weight x hy).scale _

lemma heard [Separated p] (i) : g.Heard l s b i where
  valid := h.validates i
  price := h.price i
  opens := h.opens
  here := h.hears
  mix {f A} hf := by
    obtain ⟨_, m⟩ := h.spool_foil hf 0
    refine ⟨⟨m.nice, h.spool_gate i 0 f, m.early⟩, fun _ hz => h.spool_price hf 0 hz, ?_⟩
    intro x hx c θ hc ne
    have u := h.at_here ⟨hx, trivial⟩ hc
    exact (h.spool_hit u 0 f).trans (by rw [h.voice_mask u ne, one_smul])
  holds {w u x q a S} hx bk launch nq pay hpay := by
    have dom (θ : K → 𝓡) : (x, θ) ∈ b.S := ⟨hx, trivial⟩
    have ni : NearlyInternalOn (fun θ => q (x, θ)) univ :=
      nq.reg.ni.comp ((NearlyInternalOn.const x).prod NearlyInternalOn.id) (fun _ _ => dom _)
    refine (l.table i).bill bk (v := a) (S := S)
      (piece := fun c θ => (g.tile i c).shape (x, θ) * (s i).amp c x)
      (weight := g.share s i x a) ni
      ((h.paves.mask b.S i 0).comp
        ((NearlyInternalOn.const x).prod NearlyInternalOn.id) (fun _ _ => dom _))
      ?_ ?_ ?_ (fun _ hc => h.weight hx hc a)
    · rw [launch]
      intro θ ne
      obtain ⟨c, u⟩ := h.at_voice (dom θ) ne
      exact ⟨c, ⟨u.mem, ne_zero_of_eq_one (h.voice_mask u ne)⟩,
        fun _ hy => (h.at_mask (dom θ) hy.1 hy.2).unique u⟩
    · rw [launch]
      intro c hc θ ne m
      have u := h.at_mask (dom θ) hc m
      have here := u.here m (by decide)
      exact ⟨h.voice_mask u ne, h.launched u, pay c θ here ne, fun _ =>
        hpay c θ here ((h.active u.dom).mpr (u.garland m).1) ne⟩
    · rw [launch]
      intro c hc θ n
      have u := h.at_shape (dom θ) hc (left_ne_zero_of_mul n)
      have ne : (bo i).reed.v (x, θ) ≠ 0 := by rw [h.launched u]; exact n
      exact ⟨ne_zero_of_eq_one (h.voice_mask u ne), ne⟩

end Concert

/-! ## EP venue -/

variable [Separated p] [YardLaws]

lemma thickness (y : b.W = yard 8) (u : EP.plan.Uses b) : b.Thick := by
  unfold Banner.Thick
  rw [y]
  intro x v hx hv
  refine YardLaws.add hx ?_
  rw [Real.exp_neg]
  refine Banner.xdirs_le (B := b) (Real.exp_pos _) (fun j => ?_) hv.le
  rw [u.dx]
  change _ ≤ ‖PolarPhase.spatial 407 412 j‖
  rw [norm_spatial]
  split <;> trop []

namespace Weaving

variable (vl : l.Valid) (vg : l.Paves g)
include vl vg

lemma setup (y : b.W = yard 8) (u : EP.plan.Uses b) : Stage l g b :=
  ⟨vl, vg, u, thickness y u⟩

/-- Apertures have good geometry before we even install gates. -/
public lemma good {b : Banner K 16} (y : b.W = yard 8) (u : EP.plan.Uses b)
    (i) : (g.garland l i).Good b (embE i) :=
  (setup vl vg y u).good i

/-- After gates are recognized and signals available: trust the booths. -/
public lemma hear {b : Banner K 16} (y : b.W = yard 8)
    (u : EP.plan.Uses b) (core : yard 6.05 ⊆ b.core) (ok : b.OK)
    (uses : ∀ i, (g.garland l i).Uses b (embE i))
    {s} (send : ∀ i, l.Sends b i (s i)) (i) :
    g.Heard l s b i :=
  Concert.heard ⟨setup vl vg y u, ok, uses, core, send⟩ i

end Weaving
end PressureFeedback.CoupledStages.Reserve

end

end OAI.MathematicalPhysics.NavierStokes
