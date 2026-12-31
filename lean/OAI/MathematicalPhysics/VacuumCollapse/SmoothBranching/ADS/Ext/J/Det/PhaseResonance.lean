module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.J.Det.PhaseHits
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseOscAPI

/-!
# Collision readout formula

ADS jfabric, "Variation of the symbol at an event".

This file specifies the leading phase sum of `Chimes` in terms of hits,
stationary Hessians, and the minority action symbol from the flat-space
recursion with the Penrose metric and polarizations.

In particular, this formula is local to a score. It does not require
a catalogue, gap structure for oscillator slots, exact balance or
even a choice of rotation indices. We always use the stripped phase
in coordinates X and s, and event equations for stationarity of that
phase. The chirp argument (implementation of `ChimeLaw`) only
uses this geometry.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.J.Det

set_option autoImplicit false

@[expose] public section

noncomputable section

open ZoomCalc Beam Hits
open scoped Matrix

namespace Resonance

/-! ## Minority action

Use a label type with an extra mark `none`, consistent with computations
of test variations; we only read coefficients on actual leaves here.
-/

variable {N : ℕ}

abbrev Leaf (N : ℕ) := Option (Quire N)

def all : Finset (Leaf N) := Finset.univ.map Function.Embedding.some

def minor : Set (Finset (Leaf N)) :=
  {I | Quire.count (Finset.eraseNone I) ≤ 2}

variable {R : Type} [Field R] [CharZero R]

/-- Light gauge vector, normalized by charge. -/
def gauge (P : Leaf N → Tree.V R) (I : Finset (Leaf N)) : Tree.V R :=
  Pi.single 1 (Tree.mom P I 1)⁻¹

def build (g : Tree.M R) (P : Leaf N → Tree.V R) (H : Leaf N → Tree.M R) :=
  Tree.build g P H minor (gauge P)

def partialAction (g : Tree.M R) (P : Leaf N → Tree.V R) (H : Leaf N → Tree.M R) :=
  Tree.action P (build g P H) all

variable [Zoom] (p : Plane) (w : Shape K N)

/-- Penrose metric at the event. -/
def cloth (e : Event K N) : KM :=
  p.rest.gc (slice p (point e))

def momenta (e : Event K N) : Leaf N → Tree.V KC
  | some i => momC p (w i) (point e) (e.V i)
  | none => 0

def polar (e : Event K N) : Leaf N → KM
  | some i => polarization p (w i) (point e) (e.V i)
  | none => 0

def tap (e : Event K N) : KC :=
  partialAction (cloth p e) (momenta p w e) (polar p w e)

end Resonance

/-! ### Elementary facts on leaves -/

namespace Resonance

variable {N : ℕ}

theorem card_all : (all (N := N)).card = 5 + N := by
  simp [all, Quire]

theorem none_notMem_all : none ∉ (all (N := N)) := by simp [all]

theorem some_mem_all (i : Quire N) : some i ∈ all := by simp [all]

theorem subset_all (I : Finset (Quire N)) :
    I.map Function.Embedding.some ⊆ all := by
  simp [all]

variable {I : Finset (Leaf N)}

theorem map_eraseNone (h : I ⊆ all) :
    (Finset.eraseNone I).map Function.Embedding.some = I := by
  rw [Finset.map_some_eraseNone, Finset.erase_eq_of_notMem]
  exact fun hn => none_notMem_all (h hn)

theorem card_eraseNone (h : I ⊆ all) :
    (Finset.eraseNone I).card = I.card :=
  (Finset.card_map ..).symm.trans (congrArg Finset.card (map_eraseNone h))

theorem map_mem_minor (I : Finset (Quire N)) :
    I.map Function.Embedding.some ∈ minor ↔ Quire.count I ≤ 2 := by
  simp [minor]

theorem lower : IsLowerSet (minor (N := N)) := by
  intro I J hJI hI
  refine le_trans (Finset.card_le_card ?_) hI
  intro i
  simp only [Finset.mem_filter, Finset.mem_eraseNone]
  exact And.imp_right (fun h => hJI h)

theorem compl (I : Finset (Leaf N)) : all \ I ∈ minor ↔ I ∉ minor := by
  simp only [minor, Quire.count, Finset.mem_eraseNone, Finset.mem_sdiff,
    some_mem_all, true_and, Set.mem_ofPred_eq]
  have e := Finset.card_filter_add_card_filter_not (s := Finset.univ)
    (fun i => some (.inl i) ∈ I)
  rw [Finset.card_univ, Fintype.card_fin] at e
  omega

/-- Under exact conservation, using the minority is a valid partial solution.
Only hardness on this lower set is needed as input. -/
theorem partialAction_eq_amp [Tree.Theory] {R : Type} [Field R] [CharZero R]
    {g : Tree.M R} {P : Leaf N → Tree.V R} {H : Leaf N → Tree.M R}
    (inputs : Tree.Inputs g P H all) (conserve : Tree.mom P all = 0)
    (hard : Tree.Hard g P all minor) :
    partialAction g P H = Tree.amp g P H all := by
  have shell : Tree.Shell g P H all := by
    refine ⟨inputs, conserve, ?_⟩
    intro I hI hc hn
    by_cases h : I ∈ minor
    · exact hard I hI h hn
    have card : 2 ≤ (all \ I).card := by
      have := hc.2
      rw [Finset.card_sdiff_of_subset hI]
      omega
    have nz := hard _ Finset.sdiff_subset ((compl I).mpr h) card
    have eq : Tree.mom P (all \ I) = -Tree.mom P I :=
      eq_neg_of_add_eq_zero_left ((Finset.sum_sdiff hI).trans conserve)
    rw [eq, Tree.sq, Tree.dot, Matrix.mulVec_neg, neg_dotProduct, dotProduct_neg, neg_neg] at nz
    exact nz
  have count : 3 ≤ (all (N := N)).card := by rw [card_all]; omega
  exact (shell.shellFacts count).partial_solution (inputs.inputFacts.field minor (gauge P))
    (Tree.build_empty ..) (fun i _ => Tree.build_singleton ..)
    lower (inputs.inputFacts.solve lower hard _) (fun I _ => by rw [compl]; exact em _)

variable [Zoom]

/-- Appreciable complex number. -/
def Bright (x : KC) : Prop := ∃ r : ℂ, Shadows x r ∧ r ≠ 0

theorem Bright.limited {x : KC} (h : Bright x) : Limited x :=
  let ⟨_, hx, _⟩ := h
  hx.limited

theorem Bright.exactPrice {x : KC} (h : Bright x) : ExactPrice 0 x :=
  let ⟨_, hx, nz⟩ := h
  hx.exactPrice nz

theorem Bright.ne {x : KC} (h : Bright x) : x ≠ 0 :=
  let ⟨_, hx, nz⟩ := h
  hx.ne_zero nz

theorem Bright.ofK {x : K} (h : Plane.Appreciable x) : Bright (x : KC) :=
  let ⟨_, hx, nz⟩ := h
  ⟨_, hx.ofK, Complex.ofReal_ne_zero.mpr nz⟩

variable {t : ℝ} {p : Plane} {w : Shape K N} {W : Shape ℝ N} {e : Event K N}

theorem mom_momenta (h : I ⊆ all) (p : Plane) (w : Shape K N) (e) :
    Tree.mom (momenta p w e) I =
      algebraMap K KC ∘ (∑ i ∈ Finset.eraseNone I, momentum p (w i) (point e) (e.V i)) := by
  conv_lhs => rw [← map_eraseNone h, Tree.mom, Finset.sum_map]
  funext i
  rw [Finset.sum_apply, Function.comp_apply, Finset.sum_apply, map_sum]
  rfl

theorem charge (f : Facts p w W)
    (h : I ⊆ all) (m : I ∈ minor) (n : I.Nonempty) (e) :
    Bright (Tree.mom (momenta p w e) I 1) := by
  rw [mom_momenta h, Function.comp_apply, Finset.sum_apply]
  simp only [momentum_one]
  apply Bright.ofK
  refine f.charge _ ?_ m
  rwa [← Finset.card_pos, card_eraseNone h, Finset.card_pos]

theorem unit_gauge (f : Facts p w W)
    (h : I ⊆ all) (m : I ∈ minor) (n : I.Nonempty) (e) :
    Tree.mom (momenta p w e) I ⬝ᵥ gauge (momenta p w e) I = 1 := by
  rw [gauge, dotProduct_single]
  exact mul_inv_cancel₀ (charge f h m n e).ne

theorem mass (f : Facts p w W)
    (h : I ⊆ all) (m : I ∈ minor) (n : 2 ≤ I.card)
    (ov : ∀ i, some i ∈ I → Shadows (e.V i ^ 2 - rad p (w i) (point e)) 0) :
    Bright (Tree.sq (cloth p e) (Tree.mom (momenta p w e) I)) := by
  have g : cloth p e = (p.metric (slice p (point e))).map (algebraMap K KC) := rfl
  rw [g, mom_momenta h, ← Tree.map_sq]
  apply Bright.ofK
  exact f.mass _ (by rwa [card_eraseNone h]) m (point e) e.V
    (fun i hi => ov i (Finset.mem_eraseNone.mp hi))

theorem inputs (hb : Laws p t)
    (spin : ∀ i, (w i).spin = 1 ∨ (w i).spin = -1) (e) :
    Tree.Inputs (cloth p e) (momenta p w e) (polar p w e) all where
  metric := hb.metric (point e)
  symm
    | none, h => (none_notMem_all h).elim
    | some i, _ => (hb.polar (spin i) (point e) (e.V i)).symm
  symbol
    | none, h => (none_notMem_all h).elim
    | some i, _ => hb.symbol (spin i) (point e) (e.V i)

theorem hard (f : Facts p w W)
    (h : I ⊆ all)
    (ov : ∀ i, some i ∈ I → Shadows (e.V i ^ 2 - rad p (w i) (point e)) 0) :
    Tree.Hard (cloth p e) (momenta p w e) I minor :=
  fun _ hJ m n => (mass f (hJ.trans h) m n (fun i hi => ov i (hJ hi))).ne

theorem mass_hit (f : Facts p w W)
    (h : I ⊆ all) (m : I ∈ minor) (n : 2 ≤ I.card)
    (hit : p.dome.Hit w e) :
    Bright (Tree.sq (cloth p e) (Tree.mom (momenta p w e) I)) := by
  apply mass f h m n
  intro i _
  rw [hit.oval, show rad p (w i) (point e) = p.dome.rad (w i) e.X e.s from rfl, sub_self]
  exact .zero

end Resonance

namespace Hits

variable [Zoom] {N : ℕ}

open Classical in
/-- The finite event index on a circuit. Intended on a window. -/
def catalog (p : Plane) (w : Shape K N) (c : K) : Finset (Event K N) :=
  if h : (events p w c).Finite then h.toFinset else ∅

theorem Window.mem {p : Plane} {w : Shape K N} {c : K} (f : Window p w c)
    {e} : e ∈ catalog p w c ↔ e ∈ events p w c := by
  rw [catalog, dite_eq_left f.finite, Set.Finite.mem_toFinset]

end Hits

/-! ## Leading contributions -/

namespace Resonance
variable [Request] [Design] [Forecast] [Zoom] {N : ℕ}

/-- Collision contribution. -/
def note (s : Stage) (a : Score N) (e : Event K N) : KC :=
  let p := s.toPlane
  let w := a.shape s
  ((s.A e.s * s.ρ e.s : K) : KC) *
    tap p w e *
    (∏ i, scone p (w i) (a i).level (point e) (e.V i)) *
    fresnelZ (Matrix.toLin' (second p w e)) *
    KC.phase (s.n * value p w e)

end Resonance

open Resonance

section
variable [Request] [Design] [Forecast]

@[instance_reducible] def chimeByHits : Chime where
  ping _ s {_} a c := ∑ e ∈ catalog s.toPlane (a.shape s) c, note s a e
  echo _ s R {_} a c := ∑ e ∈ catalog s.toPlane (a.shape s) c, note s a e * strike R (a.shape s) e

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.ADS.Ext.J.Det.chimeByHits

/-- Leading contributions and bounds used in the symbol calculation
and layout. -/
class Resonance [Stencil] [Chime] : Prop where
  sum_ping [Zoom] (s : Stage) {N : ℕ} (a : Score N) (c : K) :
    ping s a c = ∑ e ∈ catalog s.toPlane (a.shape s) c, note s a e
  sum_echo [Zoom] (s : Stage) (R : Response) {N : ℕ} (a : Score N) (c : K) :
    echo s R a c =
      ∑ e ∈ catalog s.toPlane (a.shape s) c, note s a e * strike R (a.shape s) e
  limited [Zoom] {s : Stage} {N : ℕ} {a : Score N} {c : K} :
    s.Valid → a.Plays s c → ∀ e ∈ catalog s.toPlane (a.shape s) c,
      Limited e ∧ Limited (tap s.toPlane (a.shape s) e) ∧ Limited (note s a e)
  echo_close_ray [Zoom] {s : Stage} {N : ℕ} {a : Score N} {c : K} {R S : Response} {p : ℝ} :
    s.Valid → a.Plays s c → (∀ x, Limited x → Price p (R x - S x)) →
    Price p (echo s R a c - echo s S a c)

end

namespace Hits

variable [Zoom] {p : Plane} {N : ℕ} {w : Shape K N} {e : Event K N}

theorem Station.morse (h : Station p w e) :
    MorseZ (Matrix.toLin' (second p w e)) :=
  MorseZ.of_matrix (second_symm ..) h.hessian.price h.det.exactPrice.low

theorem Calculus.pair {b t z}
    (h : Calculus p w t b) (hz : regular p w z) (v) :
    difZ (phi p w b) z v = pairZ (grad p w b z) v := by
  simp only [h.dif_phi hz, pairZ_pi, pairZ_k, dotProduct]

end Hits

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.J.Det
