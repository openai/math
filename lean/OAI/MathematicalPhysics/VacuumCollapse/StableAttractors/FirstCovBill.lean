module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.Beam.CovStatePrices
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.Cov.Source
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.StatPriceAPI
import Mathlib.Analysis.Real.Pi.Bounds
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcDominance
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcXLemmas
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.Beam.CovStateAPI
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.HalfCylinderAPI
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.RunAPI
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.Stat.WW
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Scale.BandT
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Torus.SobFourierCoeff

/-!
# The beam-state bill and separable atoms

Here we do the patch-level price estimates for building the radiation.
[V] D2, especially D2.2. We prove
estimates for operator compositions in an adaptive ensemble, not just at
one parameter.

* Two actions of a spool D on a state: `emit` (wave synthesis) and
  `aim` (apply generator). Keep these everywhere bilinear.
* `Bill`, `Cheap`: effective price of D for these actions, optionally
  with label contraction.
* Fixed base spool: `Clear.cheap` by slow variation and off-diagonal decay.
  Unit-order symbols give unit bounds on synthesis, `freq` cost for
  generator. Costs are in **exponents**, subpower loss OK: these are
  0 and 1.
* Spool updates: sums of separable atoms; physical-side factorizations
  plus vertex estimate (`Fee.bill`). `cheap_wash`, `bill_paint`,
  `cheap_paint`, `cheap_fixed`.
* Joint continuity.
* `album`: exact modulation of the slotwise noise.
  `loop`: Picard modulation about the base. Both charged by our estimates;
  see `Cable` namespace.
-/

@[expose] public section
noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors

set_option autoImplicit false

namespace First.Cov
open scoped Dominance StableAttractors.Price
open Torus Beam Gauge Filter Stat
open scoped ComplexConjugate Topology Accelerate
attribute [local instance] Run.curr
attribute [local instance] slot_nonempty

section
variable [Trial]

/-! ## Slot and state prices

Slot (`Port`) = lattice frequency in a box of radius `seats`, and polarization.
State (`Song`) = track of slot coefficients. `tick` = ε.
-/

def seats : ℕ := ⌈20 * spanR * freq⌉₊
abbrev Port := Slot seats
abbrev Song := Track seats
abbrev Wheel := Gen seats
abbrev RollOut := X 4 → Tay.MX ℂ

def tick : ℝ := freq⁻¹

end

section
variable [Run]

lemma auditorium : Room N 1 seats where
  pos := by norm_num
  bd := by
    have h : N.Bd 1 (20 * spanR * freq + 1) := by dominance only [nfreq, sail.bd]
    exact h.mono_left (by evt []; unfold seats; price)

end

def WhiteMode (m : Mode) : Prop := m = .pos ∨ m = .neg

lemma WhiteMode.ns {m : Mode} (h : WhiteMode m) : m ≠ .sup := by rcases h with rfl | rfl <;> decide

section

variable [Run]
variable {P A B : ℋ Type} [∀ [Cur], Fintype A] [∀ [Cur], Fintype B]

/-- Price for state coefficients. -/
def TP (m : Mode) (e : ℝ) (f : ℋ (P → A → B → Song)) : Prop := SPrice N 1 m e f

namespace TP

variable {m : Mode} {e e' : ℝ} {f g : ℋ (P → A → B → Song)}

lemma state (h : TP m e f) : SPrice N 1 m e f := h

lemma up (h : TP m e f) (he : e ≤ e') : TP m e' f := h.state.up he

lemma congr (h : TP m e f) (he : Ev (f = g)) : TP m e g := h.state.congr (by evt [he]; rw [he])

lemma add (h : TP m e f) (h' : TP m e g) : TP m e (fun p i j => f p i j + g p i j) :=
  (h.state.add h'.state).congr (by evt []; funext p i j x; simp)

lemma sub (h : TP m e f) (h' : TP m e g) : TP m e (fun p i j => f p i j - g p i j) :=
  (h.state.sub h'.state).congr (by evt []; funext p i j x; simp)

lemma zero : TP m e (fun (_ : P) (_ : A) (_ : B) => 0) :=
  PriceT.zero.congr (by evt []; funext p i j x; simp)

lemma mul_real (h : TP m e f) (r : ℝ) : TP m e (fun p i j => r • f p i j) :=
  (h.state.mul_real r).congr (by evt []; funext p i j; rw [map_smul])

lemma sum {ι : ℋ Type} [∀ [Cur], Nonempty ι]
    {s : ℋ (Finset ι)} {z : ℋ (ι → P → A → B → Song)}
    (hs : N.Bd e' (Nat.cast (R := ℝ) s.card))
    (h : ∀ k : ℋ ι, Ev (k ∈ s) → TP m e (z k)) :
    TP m (e' + e) (fun p i j => ∑ k ∈ s, z k p i j) :=
  (PriceT.finsetSum (u := fun k p i j => chorus (z k p i j)) hs h).congr
    (by evt []; funext p i j x; simp)

variable [∀ [Cur], Nonempty P] [∀ [Cur], Nonempty A] [∀ [Cur], Nonempty B]

lemma cont (h : TP m e f) : Ev (∀ p i j, Continuous (f p i j)) := h.state.to_cont

lemma duh (h : TP m e f) (hm : WhiteMode m)
    {g : ℋ Wheel} (hg : Powered N 1 g) :
    TP m e (fun p i j => march g 0 (f p i j)) :=
  h.state.march auditorium.pos auditorium.bd hm.ns hg (by evt []; rw [abs_zero]; positivity)

lemma mix (h : TP m e f) (hm : WhiteMode m)
    {k : ℋ Wheel} (hk : Pulse N 1 k) (hb : ∀ t : ℋ ℝ, N.Bd e' (op (k t))) :
    TP m (e' + e) (fun p i j t => act (k t) (f p i j t)) := by
  have hns : m ≠ .slab := by rcases hm with rfl | rfl <;> decide
  exact sPrice_of_sing auditorium hns
    (fun p i j => hk.act auditorium (score_of_band (h.state.band p i j) auditorium.pos))
    (fun t => tone_sing_act (h.state.sing hns t) hm.ns (hb t))

end TP
end

/-! ## The two actions of a spool -/

/-- Examine the spool at fixed frequency. -/
def swatch (D : Spool) (ξ : X 3) := tile (fun z => D (z, ξ))

section
open ContinuousLinearMap

/-- Synthesis symbol component. -/
def buff (k : Polar) : Dye →L[ℝ] Tay.MX ℂ :=
  proj k ∘L snd .. ∘L snd ..

def sound (k : Polar) : Dye →L[ℝ] Audio :=
  (fst ..).smulRight (fun j => if k = j then -Complex.I else 0)

def twist (k : Polar) : Dye →L[ℝ] Audio :=
  (pi fun j => Complex.ofRealCLM ∘L proj j) ∘L proj k ∘L fst .. ∘L snd ..

end

section
variable [Trial]

/-- Readout of the generator symbol: -i h/ε on the diagonal, plus K. -/
def lever (k : Polar) : Dye →L[ℝ] Audio :=
  freq • sound k + twist k

section
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedSpace ℂ E]
  [IsScalarTower ℝ ℂ E]

/-- Sample at slot frequency, project to an output, modulate onto the carrier frequency. -/
def spoolRow (L : Polar → Dye →L[ℝ] E) : Spool →ₗ[ℝ] (Port → X 4 → E) :=
  .pi fun i => .pi fun z => phase i z •
    ((L i.2).toLinearMap ∘ₗ LinearMap.proj (torCell z, η tick i))

lemma spoolRow_spec (L : Polar → Dye →L[ℝ] E) (D : Spool) (i : Port) (z : X 4) :
    spoolRow L D i z = phase i z • L i.2 (swatch D (η tick i) z) := rfl

lemma spoolRow_per (L : Polar → Dye →L[ℝ] E) (D : Spool) (i : Port) :
    Per (spoolRow L D i) := by
  intro k z
  rw [spoolRow_spec, spoolRow_spec, (phase_cper i).2, swatch, tile_per]

end

abbrev emitterRow := spoolRow buff
abbrev cog := spoolRow lever

lemma emitter_zero (D : Spool) (i : Port) (z : X 4)
    (h : D (torCell z, η tick i) = 0) : emitterRow D i z = 0 := by
  rw [spoolRow_spec buff, show swatch D (η tick i) z = 0 from h,
    ContinuousLinearMap.map_zero, smul_zero]

/-- Metric emission (synthesis) by a spool. -/
def emit : Spool →ₗ[ℝ] Song →ₗ[ℝ] RollOut where
  toFun D := castRow (emitterRow D)
  map_add' D D' := by
    apply LinearMap.ext; intro r; funext z
    simp only [LinearMap.map_add, LinearMap.add_apply, castRow_run, Pi.add_apply,
      smul_add, Finset.sum_add_distrib]
  map_smul' c D := by
    apply LinearMap.ext; intro r; funext z
    simp only [LinearMap.map_smul, LinearMap.smul_apply, RingHom.id_apply, castRow_run,
      Pi.smul_apply, smul_comm _ c, Finset.smul_sum]

lemma emit_apply (D : Spool) (r : Song) (z : X 4) :
    emit D r z = ∑ i, r (z 0) i • emitterRow D i z :=
  congrFun (castRow_run _ _) z

/-- Generator, extended linearly (skew projection of `listen` applied to
`cog`, the carrier times generator symbol). -/
def drive : Spool →ₗ[ℝ] Wheel where
  toFun D := skew (fun t i => listen seats (cog D i) t)
  map_add' D D' := by
    funext t i j; simp [skew]; ring
  map_smul' c D := by
    funext t i j; simp [skew, Complex.real_smul]; ring

lemma drive_skew (D : Spool) (t : ℝ) (i j : Port) :
    conj (drive D t i j) = -drive D t j i :=
  skew_id ..

lemma drive_spatial {D : Spool} (h : ∀ i, CPer (cog D i)) :
    drive D = skew (spatial (cog D)) := by
  refine congrArg skew (funext fun t => funext fun i => ?_)
  rw [listen_apply _ (h i)]
  rfl

lemma drive_eq {D : Spool} (h : ∀ i, CPer (cog D i)) : drive D = D.gen tick := by
  rw [drive_spatial h]
  refine congrArg (skew <| spatial ·) ?_
  funext i z
  rw [spoolRow_spec lever, row]
  congr 1
  funext j
  let d := swatch D (η tick i) z
  have e : freq • d.1 • (if i.2 = j then -Complex.I else 0) =
      if i.2 = j then -Complex.I / (tick : ℂ) * d.1 else 0 := by
    rw [Complex.real_smul, Complex.real_smul, tick, Complex.ofReal_inv, div_inv_eq_mul]
    split <;> ring
  exact congrArg (· + (d.2.1 i.2 j : ℂ)) e

/-- Generator action on a state. -/
def aim : Spool →ₗ[ℝ] Song →ₗ[ℝ] Song := by
  refine LinearMap.mk₂ ℝ (fun D r t => actL (drive D t) (r t)) ?_ ?_ ?_ ?_ <;>
    intros <;> funext t <;>
    simp only [LinearMap.map_add, LinearMap.map_smul, Pi.add_apply, Pi.smul_apply,
      ContinuousLinearMap.map_add, ContinuousLinearMap.map_smul, add_apply, smul_apply]

lemma aim_apply (D : Spool) (r : Song) (t : ℝ) : aim D r t = act (drive D t) (r t) :=
  actL_apply ..

end

/-! ## Bills -/

section
variable [Run]
variable {P A I : ℋ Type} [∀ [Cur], Fintype A] [∀ [Cur], Fintype I]

/-- A bill of q for D. Gives both actions on white states (price e) at
e+q (synthesis) or e+q+1 (generator).

Matrix of spools, contracting with white states on label I. Index P is
the parameter (prices adaptive over P). We use this for two purposes:
scalar action on arbitrary labels, and, for response, a matrix from a
metric insertion contracting one label with the noise. -/
def Bill (q : ℝ) (D : ℋ (P → A → I → Spool)) : Prop :=
  ∀ ⦃B : ℋ Type⦄ [∀ [Cur], Fintype B] [∀ [Cur], Nonempty B] {m : Mode} {e : ℝ}
    {r : ℋ (P → I → B → Song)},
    Few N B → WhiteMode m → TP m e r →
    PriceT N 1 1 m (e + q) (fun p i j => ∑ k, emit (D p i k) (r p k j)) ∧
    TP m (e + q + 1) (fun p i j => ∑ k, aim (D p i k) (r p k j))

namespace Bill

variable {q q' : ℝ} {D D' : ℋ (P → A → I → Spool)}

lemma congr (h : Bill q D) (he : Ev (D = D')) : Bill q D' := by
  intro B _ _ m e r hB hm hr
  obtain ⟨hc, hg⟩ := h hB hm hr
  exact ⟨hc.congr (by evt [he]; rw [he]), hg.congr (by evt [he]; rw [he])⟩

lemma up (h : Bill q D) (hq : q ≤ q') : Bill q' D := by
  intro B _ _ m e r hB hm hr
  obtain ⟨hc, hg⟩ := h hB hm hr
  exact ⟨hc.up (by price), hg.up (by price)⟩

lemma add (h : Bill q D) (h' : Bill q D') :
    Bill q (fun p i j => D p i j + D' p i j) := by
  intro B _ _ m e r hB hm hr
  obtain ⟨hc, hg⟩ := h hB hm hr
  obtain ⟨hc', hg'⟩ := h' hB hm hr
  simp only [LinearMap.map_add, LinearMap.add_apply, Finset.sum_add_distrib]
  exact ⟨hc.add hc', hg.add hg'⟩

lemma sum {ι : ℋ Type} [∀ [Cur], Nonempty ι] {s : ℋ (Finset ι)}
    {D : ℋ (ι → P → A → I → Spool)}
    (hs : N.Bd q' (Nat.cast (R := ℝ) s.card))
    (h : ∀ a : ℋ ι, Ev (a ∈ s) → Bill q (D a)) :
    Bill (q'+q) (fun p i j => ∑ a ∈ s, D a p i j) := by
  intro B _ _ m e r hB hm hr
  constructor
  · have H := PriceT.finsetSum (u := fun a p i j => ∑ k, emit (D a p i k) (r p k j)) hs
      (fun a ha => (h a ha hB hm hr).1)
    refine (H.up (by price)).congr ?_
    evt []
    funext p i j z
    simp only [map_sum, Finset.sum_apply, LinearMap.sum_apply]
    rw [Finset.sum_comm]
  · have H := TP.sum (z := fun a p i j => ∑ k, aim (D a p i k) (r p k j)) hs
      (fun a ha => (h a ha hB hm hr).2)
    refine (H.up (by price)).congr ?_
    evt []
    funext p i j
    simp only [map_sum, LinearMap.sum_apply]
    rw [Finset.sum_comm]

end Bill

open Classical

def gate {E : Type} [Zero E] {J : Type} (i j : J) (x : E) : E := if i = j then x else 0

omit [Run] in
lemma gate_map {E F : Type} [Zero E] [Zero F] {J : Type} (i j : J) (x : E)
    {f : E → F} (hf : f 0 = 0) :
    f (gate i j x) = gate i j (f x) := by unfold gate; split; rfl; exact hf

omit [Run] in
lemma gate_diag {E F G : Type}
    [AddCommMonoid E] [AddCommMonoid F] [AddCommMonoid G]
    [Module ℝ E] [Module ℝ F] [Module ℝ G]
    {J : Type} [Fintype J] (g : E →ₗ[ℝ] F →ₗ[ℝ] G) (i : J) (x : E) (y : J → F) :
    ∑ k, g (gate i k x) (y k) = g x (y i) := by
  simp [gate, apply_ite, ite_apply]

omit [Run] in
lemma gate_sum {A I E F : Type} [Fintype A] [Fintype I] [AddCommMonoid E]
    [AddCommMonoid F] [Module ℝ E] [Module ℝ F] (g : A × I → E →ₗ[ℝ] F) (f : I → E) (a : A) :
    ∑ u, g u (gate u.1 a (f u.2)) = ∑ i, g (a, i) (f i) := by
  rw [Fintype.sum_prod_type, Finset.sum_comm]
  simp [gate, apply_ite]

lemma TP.gates {e : ℝ} {r : ℋ (P → I → Song)}
    (h : TP .pos e (fun p i (_ : Unit) => r p i)) :
    TP .pos e (fun p (j : A × I) (k : A) => gate j.1 k (r p j.2)) :=
  ((h.state.amp (.inl rfl) A).reindex (.all (fun [_] => Prod.swap_injective))
    (.all (fun [_] => Prod.mk_right_injective ()))).congr
      (by evt []; funext p j k; exact (gate_map _ _ _ (map_zero _)).symm)

lemma noise_gates {e a b : ℝ} {r : ℋ (P → I → Met)}
    (h : Price a b .pos e (fun p i (_ : Unit) => r p i)) :
    Price a b .pos e (fun p (j : A × I) (k : A) => gate j.1 k (r p j.2)) :=
  (h.amp (.inl rfl) A).reindex
    (.all (fun [_] => Prod.swap_injective)) (.all (fun [_] => Prod.mk_right_injective ()))

/-- Partial contraction for response. Despite speaking of contracting one label,
here we can leave part (B) of that label as output. -/
lemma Bill.collect {B : ℋ Type} [∀ [Cur], Fintype B] [∀ [Cur], Nonempty B]
    {q e : ℝ} {D : ℋ (P → A → B × I → Spool)} (h : Bill q D) (hB : Few N B)
    {r : ℋ (P → I → Song)} (hr : TP .pos e (fun p i (_ : Unit) => r p i)) :
    PriceT N 1 1 .pos (e+q) (fun p j k => ∑ i, emit (D p j (k, i)) (r p i)) ∧
    TP .pos (e+q+1) (fun p j k => ∑ i, aim (D p j (k, i)) (r p i)) := by
  obtain ⟨hc, hg⟩ := h hB (.inl rfl) hr.gates
  refine ⟨hc.congr ?_, hg.congr ?_⟩
  · evt []; funext p j k; exact gate_sum (fun u => emit (D p j u)) _ _
  · evt []; funext p j k; exact gate_sum (fun u => aim (D p j u)) _ _

/-- Effective price for a scalar (not matrix-indexed) spool family: via
the same Bill with the spool placed on the diagonal. See `Cheap.play`. -/
def Cheap (q : ℝ) (D : ℋ (P → Spool)) : Prop :=
  ∀ ⦃J : ℋ Type⦄ [∀ [Cur], Fintype J] [∀ [Cur], Nonempty J],
    Few N J → Bill q (fun p (i j : J) => gate i j (D p))

namespace Cheap

variable {q q' : ℝ} {D D' : ℋ (P → Spool)}

lemma up (h : Cheap q D) (hq : q ≤ q') : Cheap q' D :=
  fun ⦃_⦄ _ _ hJ => (h hJ).up hq

lemma add (h : Cheap q D) (h' : Cheap q D') :
    Cheap q (fun p => D p + D' p) := fun ⦃_⦄ _ _ hJ =>
  ((h hJ).add (h' hJ)).congr (by evt []; funext p i j; unfold gate; split <;> simp)

lemma sum {ι : ℋ Type} [∀ [Cur], Nonempty ι] {s : ℋ (Finset ι)} {D : ℋ (ι → P → Spool)}
    (hs : N.Bd q' (Nat.cast (R := ℝ) s.card))
    (h : ∀ a : ℋ ι, Ev (a ∈ s) → Cheap q (D a)) :
    Cheap (q'+q) (fun p => ∑ a ∈ s, D a p) := by
  intro J _ _ hJ
  refine (Bill.sum (D := fun a p (i j : J) => gate i j (D a p)) hs
    (fun a ha => h a ha hJ)).congr ?_
  evt []
  funext p i j
  by_cases hij : i = j <;> simp [gate, hij]

lemma congr (h : Cheap q D) (he : Ev (D = D')) : Cheap q D' :=
  fun ⦃_⦄ _ _ hJ => (h hJ).congr (by evt [he]; rw [he])

variable [∀ [Cur], Nonempty A] [∀ [Cur], Nonempty I]

lemma play (h : Cheap q D) {e : ℝ} {m : Mode} {r : ℋ (P → A → I → Song)}
    (hA : Few N A) (hI : Few N I) (hm : WhiteMode m) (hr : TP m e r) :
    PriceT N 1 1 m (e + q) (fun p i j => emit (D p) (r p i j)) ∧
    TP m (e + q + 1) (fun p i j => aim (D p) (r p i j)) := by
  simpa only [gate_diag] using h hA hI hm hr

end Cheap

variable [∀ [Cur], Nonempty P] [∀ [Cur], Nonempty I] [∀ [Cur], Nonempty A]

/-! ## Reading and initializing state prices

* Start from an operator norm bound; feed into a white bound with either
  orientation, noise as input (positive white price) or output (negative white).
* Positive white gives operator norm (at each parameter and time).
* Thus the Cheap estimate feeds back into an operator norm bound on the
  generator: test on basis vectors (`pluck`). Moreover at bill 0
  it gives also the regularity to use the propagator estimates (`Powered`).
-/

lemma tp_start (P : ℋ Type) [∀ [Cur], Nonempty P] {e : ℝ}
    {v : ℋ (A → Port → ℂ)} (h : N.Bd e (op v)) :
    TP .pos e (fun (_ : P) i (_ : Unit) _ => v i) ∧
    TP .neg e (fun (_ : P) (_ : Unit) i _ => v i) := by
  have hs (i : ℋ A) : Score N 1 (fun _ => v i) := by
    have hr : Soft N e (v i) :=
      fit_cost h (by evt []; exact ⟨rss_nonneg _, rss_row ..⟩)
    exact hr.score auditorium.pos
  have hg (x : ℋ (A → ℝ)) (hx : Ev (rss x ≤ 1)) :
      N.Bd e (mass fun y => ∑ i, x i • sing (v i) y) := by
    refine fit_cost h ?_
    evt [hx]
    refine ⟨Real.sqrt_nonneg _, ?_⟩
    let w i := (x i : ℂ)
    rw [show (fun y => ∑ i, x i • sing (v i) y) = sing (act v w) from ?_]
    · refine (mass_sing _).trans ((rss_act v w).trans ?_)
      apply mul_le_of_le_one_right (op_nonneg v)
      simpa [w, rss] using hx
    · rw [show act v w = ∑ i, w i • v i by funext; simp [act]]
      funext y; simp [w]
  obtain ⟨h₁, h₂⟩ := ToneS.entry (P := P) (u := fun i => sing (v i))
    (by evt []; exact fun _ => sing_cper _) hg
  exact ⟨sPrice_of_sing auditorium (by decide) (fun _ i _ => hs i) (fun _ => h₁),
    sPrice_of_sing auditorium (by decide) (fun _ _ i => hs i) (fun _ => h₂)⟩

omit [Run] in
private lemma ports_pos : 0 < ports := by unfold ports; positivity

omit [Run] in
private lemma sample_hear (m : ℕ) : Sample (fun f : X 3 → Audio => (ports⁻¹ : ℂ) • hear m f) where
  add hf hg := by rw [hear_add hf.1 hg.1, smul_add]
  smul _ _ := by rw [hear_smul, smul_comm]
  bound hf := by
    rename_i f
    change rss (fun i => (ports⁻¹ : ℂ) • hear m f i) ≤ _
    rw [rss_smul, norm_inv, Complex.norm_real, Real.norm_of_nonneg ports_pos.le]
    exact (inv_mul_le_iff₀ ports_pos).mpr (rss_hear hf.1)

omit [∀ [Cur], Nonempty P] [∀ [Cur], Nonempty A] in
lemma TP.read_op {e : ℝ} {v : ℋ (P → A → Unit → Song)}
    (h : TP .pos e v) (p : ℋ P) (t : ℋ ℝ) :
    N.Bd e (op fun i => v p i () t) := by
  let test : ℋ ((X 3 → Audio) → Port → ℂ) :=
    fun f => (ports⁻¹ : ℂ) • hear seats f
  have hw := (h.state.sing (by decide) t).pos rfl auditorium.few test
    (Ev.all (sample_hear seats))
  have hh : N.Bd e (ports⁻¹ * op fun i => v p i () t) := by
    intro c hc
    evt [hw c hc] with hw
    have htt := (op_restrict_out _ (Prod.mk_right_injective ())).trans
      (hw.op_le p)
    simp only [test, hear_sing] at htt
    rw [Real.norm_of_nonneg (mul_nonneg (inv_nonneg.mpr ports_pos.le) (op_nonneg _))]
    change op ((ports⁻¹ : ℂ) • _) ≤ _ at htt
    rwa [op_smul, norm_inv, Complex.norm_real, Real.norm_of_nonneg ports_pos.le] at htt
  dominance only [hh, ports_pos]

structure Active (q : ℝ) (D : ℋ Spool) : Prop where
  pulse : Pulse N 1 (drive D)
  bd (t : ℋ ℝ) : N.Bd (q+1) (op (drive D t))

lemma Active.powered {D : ℋ Spool} (h : Active 0 D) : Powered N 1 (drive D) :=
  h.pulse.powered auditorium (Ev.all (drive_skew D)) fun t => (h.bd t).mono (by price)

def pluck [Trial] (i : Port) : Song := fun _ j => if i = j then 1 else 0

lemma tp_pluck : TP .pos 0 (fun (_ : P) i (_ : Unit) => pluck i) := by
  exact (tp_start P (v := fun i => pluck i 0) <| fit_cost (N.const_bd (1 : ℝ)) <| by
    evt []
    refine ⟨op_nonneg _, op_le zero_le_one fun x => ?_⟩
    rw [show act (fun i => pluck i 0) x = x by ext; simp [act, pluck], one_mul]).1

lemma Cheap.active {q : ℝ} {D : ℋ (P → Spool)} (h : Cheap q D)
    (p : ℋ P) : Active q (D p) := by
  have ht : TP .pos (q+1)
      (fun p i (_ : Unit) t => drive (D p) t i) := by
    refine ((h.play auditorium.few (Few.const Unit) (.inl rfl) tp_pluck).2.up (by price)).congr ?_
    evt []
    funext a i j t k
    rw [aim_apply]
    simp [act, pluck]
  exact ⟨fun i => score_of_band (ht.state.band p i ()) auditorium.pos, ht.read_op p⟩

lemma Cheap.power {D : ℋ Spool} (h : Cheap 0 (fun (_ : P) => D)) :
    Powered N 1 (drive D) :=
  (h.active Classical.ofNonempty).powered

lemma Cheap.carrier {q : ℝ} {D : ℋ (P → Spool)} (h : Cheap q D) :
    PriceT N 1 1 .pos q (fun p i (_ : Unit) => emitterRow (D p) i) := by
  refine ((h.play auditorium.few (Few.const Unit) (.inl rfl) tp_pluck).1.up (by price)).congr ?_
  evt []
  funext p i j z
  simp [emit_apply, pluck]

end

/-! ## The slow symbol -/

lemma zone_inside [Run] (k : ℕ) :
    Ev (∀ z ∈ tsupport (Roll.zone k), ‖z‖ < Real.pi) := by
  evt [Roll.zone_spec k] with h
  exact fun z hz => (h.2.1 z hz).norm_le.trans_lt (by linarith only [Real.pi_gt_three])

section
variable [Run]

lemma tick_mag : N.Mag (-1) tick := by unfold tick; dominance only [nfreq]

lemma high_band (i : ℋ Port) (hi : ¬N.Lo 1 (wt (k i))) :
    Ev (η tick i ∉ band (8*spanR)) := by
  exact Ev.not_iff.mpr fun h => by
    have hv := (sail.mul 8 (by norm_num)).hard h
    have h₀ : Ev (‖lat (k i)‖ ≤ wt (k i)) := .all (norm_le_br _)
    unfold η at hv
    apply hi
    dominance only [h₀, hv, tick_mag]

/-- Unit size spool with physical spacetime dependence slow (after tiling). -/
structure Clear (D : ℋ Spool) : Prop where
  sym (ξ : ℋ (X 3)) (z : ℋ (X 4)) : N.g.Sym ⊤ (swatch D ξ) z 1 1
  supp : Ev (∀ p, D p ≠ 0 → p.2 ∈ band (8 * spanR))

lemma Clear.of_woven {D : ℋ Spool} (h : Ev (Woven D))
    (hs : ∀ p : ℋ Phase, N.g.Sym ⊤ D p 1 1) : Clear D where
  sym ξ z := by
    refine sym_tile ?_ (thenSym (fits_pair Fits.id (Fits.const ξ)) (hs _))
    evt [h, zone_inside 1] with h hz
    intro x hx
    exact hz x (h _ (tsupport_comp_subset_preimage _ (continuous_id.prodMk continuous_const) hx)).1
  supp := h.mono fun hw _ hp => (hw _ (subset_tsupport _ hp)).2

lemma Ready.clear {s : ℋ Stage} (hs : Ready s) (i : ℋ ℤ) : Clear (Cov.dye s i) := by
  have h := hs.dye i
  exact Clear.of_woven (wound_woven h) (fun p => (h.2 p).mono (by dominance only [nfreq]))

lemma lever_sym (j : Polar) {n : ℕ} {f : ℋ (X n → Dye)} {x : ℋ (X n)} {s : ℋ ℝ}
    (hf : N.g.Sym ⊤ f x 1 s) :
    N.g.Sym ⊤ (fun y => lever j (f y)) x 1 (freq * s) :=
  ((Sym.const (show N.g.Dom freq freq from .refl)).smul (hf.clm (sound j))).add
    ((hf.clm (twist j)).mono (by dominance only [nfreq]))

namespace Clear
variable {D : ℋ Spool} (h : Clear D)

lemma voiced {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedSpace ℂ E]
    [IsScalarTower ℝ ℂ E] {q : ℝ} {L : ℋ (Polar → Dye →L[ℝ] E)}
    (hL : ∀ (j : Polar) (ξ : ℋ (X 3)) (z : ℋ (X 4)),
      N.g.Sym ⊤ (fun x => L j (swatch D ξ x)) z 1 (N.val ^ q)) :
    Voiced N (spoolRow L D) q where
  per := Ev.all (spoolRow_per L D)
  sym i z := by
    obtain ⟨j, hj⟩ := Ev.exists_const i.2
    refine (hL j (η tick i) z).congr (hj.mono fun hj => .of_forall fun x => ?_)
    dsimp only
    rw [spoolRow_spec, smul_comm, remod, hj]

include h

lemma emitter_voice : Voiced N (emitterRow D) 0 :=
  voiced fun j ξ z => ((h.sym ξ z).clm (buff j)).mono (by dominance only)

lemma cog_voice : Voiced N (cog D) 1 :=
  voiced fun j ξ z => (lever_sym j (h.sym ξ z)).mono (by dominance only [nfreq])

lemma exact_drive : Ev (drive D = D.gen tick) :=
  h.cog_voice.cper.mono fun hc => drive_eq hc

lemma emitter_high : High N 1 (emitterRow D) := by
  intro i hi z
  refine Scale.Negl.zero.congr ?_
  evt [h.supp, high_band i hi] with h h'
  exact Eq.symm (emitter_zero D i z (by_contra fun hz => h' (h (torCell z, _) hz)))

/-- Price of a fixed slow spool, by off-diagonal decay (`Voiced`). -/
lemma cheap (P : ℋ Type) [∀ [Cur], Nonempty P] : Cheap 0 (fun (_ : P) => D) := by
  intro J _ _ hJ B _ _ m e r hB hm hr
  simp only [gate_diag]
  constructor
  · exact hr.state.castRow auditorium.pos auditorium.bd hm.ns h.emitter_voice
      (.inr ⟨rfl, h.emitter_high⟩)
  · obtain ⟨hp, ho⟩ := h.cog_voice.carrier auditorium
    refine ((hr.mix hm hp ho).up (by price)).congr ?_
    evt [h.cog_voice.cper] with h
    funext p i j
    rw [← drive_spatial h]
    exact funext fun t => (aim_apply ..).symm

end Clear

lemma Ready.cheap {s : ℋ Stage} (hs : Ready s)
    (P : ℋ Type) [∀ [Cur], Nonempty P] (i : ℋ ℤ) :
    Cheap 0 (fun (_ : P) => Cov.dye s i) :=
  (hs.clear i).cheap P

end

/-! ## Physical-side factorization for a separable spool

An atom (`stitch b φ`) has fixed profile b in frequency times real
physical multiplier φ.

The carrier row (`emitterRow` or `cog`) factors as scalar multiple of
a `peal` row: phase times some v (the latter read from b alone).
Thus synthesis by an atom directly factors (`emit_stitch`).
For the generator, v = `chord b` acts block diagonally by frequency;
the two halves of the skew projection use

* v, Fourier synthesis, φ (tiled), Fourier analysis;
* Fourier synthesis, φ (tiled), Fourier analysis, v adjoint.

See `aim_stitch`. We'll use this form so that in the adaptive and
contracting estimates, only φ varies.
-/

/-- Constant in cylinder variables. -/
def steadySpool (b : X 3 → Dye) : Spool := fun p => b p.2

section
variable [Trial]

/-- Fourier multiplier synthesis. -/
def peal {E : Type} [SMul ℂ E] (v : Port → E) (i : Port) (z : X 4) : E :=
  phase i z • v i

def idNotes (i : Port) : Audio := fun j => if i.2 = j then 1 else 0

lemma peal_id : peal idNotes = plain := by
  funext i z j; simp [peal, idNotes, plain]

def laced {E : Type} [SMul ℝ E] [SMul ℂ E]
    (v : Port → E) (f : X 4 → ℝ) (i : Port) (z : X 4) : E :=
  f z • peal v i z

section
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedSpace ℂ E]
  [IsScalarTower ℝ ℂ E]

lemma spoolRow_stitch (L : Polar → Dye →L[ℝ] E) (b : X 3 → Dye) (φ : X 4 → ℝ) :
    spoolRow L (stitch b φ) = laced (fun i => L i.2 (b (η tick i))) (tile φ) := by
  funext i z
  rw [spoolRow_spec, laced, peal, smul_comm (tile φ z), ← map_smul _ (tile φ z)]
  rfl

lemma laced_cast (v : Port → E) (f : X 4 → ℝ) (r : Song) (z : X 4) :
    castRow (laced v f) r z = f z • castRow (peal v) r z := by
  simp only [castRow_run, Finset.smul_sum, laced, smul_comm _ (f z)]

end

lemma laced_cper (v : Port → Audio) {f : X 4 → ℝ} (h : CPer f) (i : Port) :
    CPer (laced v f i) := by
  refine ⟨h.1.smul ((phase_cper i).1.smul continuous_const), fun k x => ?_⟩
  rw [laced, laced, peal, peal, h.2, (phase_cper i).2]

/-- Spatial Fourier coefficients of a scalar multiplier at fixed time. -/
def equalizer (f : X 4 → ℝ) (t : ℝ) : D 3 :=
  fc fun y => (f (X.cons t y) : ℂ)

omit [Trial] in
lemma equalizer_conj (f : X 4 → ℝ) (t : ℝ) (k l : Z 3) :
    conj (equalizer f t (k - l)) = equalizer f t (l - k) := by
  simpa [conjD, equalizer] using
    (congrFun (fc_conj (fun y => (f (X.cons t y) : ℂ))).symm (l - k))

lemma laced_spatial (v : Port → Audio) (f : X 4 → ℝ) (t : ℝ) (i j : Port) :
    spatial (laced v f) t i j = v i j.2 * equalizer f t (k j - k i) := by
  rw [spatial, show (fun y => laced v f i (X.cons t y) j.2) =
      fun y => v i j.2 • (wave (lat (k i)) y * (f (X.cons t y) : ℂ))
    by funext y; simp [laced, peal, phase, Complex.real_smul]; ring]
  rw [fc_smul, fc_wave_mul]
  rfl

lemma laced_act (v : Port → Audio) {f : X 4 → ℝ} (hf : CPer f) (r : Song)
    (h : CPer (fun z => f z • castRow (peal v) r z)) (t : ℝ) :
    act (spatial (laced v f) t) (r t) =
      listen seats (fun z => f z • castRow (peal v) r z) t := by
  rw [listen_apply _ h]
  refine (hear_play (T := seats) (fun i => (laced_cper v hf i).1) t (r t)).symm.trans ?_
  exact congrArg _ (funext fun x => by rw [← castRow_cons, laced_cast]; rfl)

/-- Adjoint block-diagonal action. -/
def dub (v : Port → Audio) : Song →ₗ[ℝ] Song where
  toFun r t j := ∑ a, conj (v j a) * r t (j.1, a)
  map_add' r s := by funext t j; simp [mul_add, Finset.sum_add_distrib]
  map_smul' c r := by funext t j; simp [Finset.smul_sum, mul_left_comm _ (c : ℂ)]

def reversed (v : Port → Audio) (i : Port) : Audio := fun j => conj (v (i.1, j) i.2)

lemma chorus_dub (v : Port → Audio) (r : Song) :
    chorus (dub v r) = castRow (peal (reversed v)) r := by
  funext z j
  change sing (dub v r (z 0)) (X.tail z) j = _
  simp only [sing_apply, castRow_run, Fintype.sum_prod_type (α₂ := Polar),
    dub, LinearMap.coe_mk, AddHom.coe_mk, Finset.sum_mul, Finset.sum_apply]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun a _ => ?_
  rw [peal, Pi.smul_apply, Pi.smul_apply, reversed, phase, k, smul_eq_mul, smul_eq_mul]
  ring

lemma laced_adjoint (v : Port → Audio) {f : X 4 → ℝ} (hf : CPer f) (r : Song)
    (h : CPer (fun z => f z • chorus r z)) (t : ℝ) :
    act (fun i j => conj (spatial (laced v f) t j i)) (r t) =
      dub v (listen seats (fun z => f z • chorus r z)) t := by
  have l : listen seats (fun z => f z • chorus r z) t =
      act (spatial (laced idNotes f) t) (r t) := by
    symm
    simpa only [peal_id] using! laced_act idNotes hf r (by rw [peal_id]; exact h) t
  funext j
  simp only [dub, LinearMap.coe_mk, AddHom.coe_mk, l, act, Finset.mul_sum]
  rw [Finset.sum_comm (f := fun a i => conj (v j a) * (r t i * spatial (laced idNotes f) t i (j.1, a)))]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp [laced_spatial, equalizer_conj, idNotes, k]
  ring

lemma emit_stitch (b : X 3 → Dye) (φ : X 4 → ℝ) (r : Song) (z : X 4) :
    emit (stitch b φ) r z = tile φ z • castRow (emitterRow (steadySpool b)) r z := by
  change castRow (emitterRow _) r z = _
  rw [spoolRow_stitch buff, laced_cast]
  rfl

def chord (b : X 3 → Dye) (i : Port) : Audio := lever i.2 (b (η tick i))

lemma chord_peal (b : X 3 → Dye) : peal (chord b) = cog (steadySpool b) := rfl

lemma drive_stitch (b : X 3 → Dye) {φ : X 4 → ℝ} (h : CPer (tile φ)) :
    drive (stitch b φ) = skew (spatial (laced (chord b) (tile φ))) := by
  have e : cog (stitch b φ) = laced (chord b) (tile φ) := spoolRow_stitch ..
  rw [drive_spatial (by rw [e]; exact laced_cper _ h), e]

/-- Physical-space formula used for generator action estimates. -/
lemma aim_stitch (b : X 3 → Dye) {φ : X 4 → ℝ} (h : CPer (tile φ)) (r : Song)
    (h₁ : CPer (fun z => tile φ z • castRow (peal (chord b)) r z))
    (h₂ : CPer (fun z => tile φ z • chorus r z)) :
    aim (stitch b φ) r =
      (1/2 : ℝ) •
        (listen seats (fun z => tile φ z • castRow (peal (chord b)) r z) -
         dub (chord b) (listen seats (fun z => tile φ z • chorus r z))) := by
  funext t
  rw [aim_apply, drive_stitch b h, Pi.smul_apply, Pi.sub_apply,
    ← laced_act _ h r h₁, ← laced_adjoint _ h r h₂]
  funext j
  rw [Pi.smul_apply, Pi.sub_apply, act, act, act, ← Finset.sum_sub_distrib, Finset.smul_sum]
  exact Finset.sum_congr rfl fun i _ => by rw [skew, Complex.real_smul]; push_cast; ring

end

lemma _root_.OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Gauge.Dom.entry {G : Gauge} {s : ℋ ℝ} {E : Type} [SeminormedAddCommGroup E]
    {ι : Type} [Fintype ι] {x : ℋ (ι → E)} (h : G.Dom x s) (i : ℋ ι) : G.Dom (x i) s :=
  h.mono_left (Ev.all (norm_le_pi_norm ..))

section
variable [Run]

lemma reversed_voice {v : ℋ (Port → Audio)} {q : ℝ} (h : Voiced N (peal v) q) :
    Voiced N (peal (reversed v)) q where
  per := by evt []; intro i k z; rw [peal, peal, (phase_cper i).2]
  sym i z := by
    simp only [peal, smul_comm (conj _), remod]
    refine Sym.const (Dom.pi fun j => ?_)
    have g := (h.sym (i.1, j) z).val
    simp only [peal, smul_comm (conj _), remod] at g
    exact (g.entry i.2).clm Complex.conjCLE.toContinuousLinearMap

/-! ## Paying for atoms -/

variable {P A I : ℋ Type} [∀ [Cur], Fintype A] [∀ [Cur], Fintype I]

/-- The vertex estimate needed for a spacetime multiplier in `Bill`. -/
structure Fee (q : ℝ) (φ : ℋ (P → A → I → X 4 → ℝ)) : Prop where
  cper : Ev (∀ p i k, CPer (φ p i k))
  act {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {B : ℋ Type} [∀ [Cur], Fintype B] [∀ [Cur], Nonempty B]
    {m : Mode} {e a : ℝ} {r : ℋ (P → I → B → X 4 → E)} :
    Few N B → WhiteMode m → (a = 0 ∨ a = 1) → PriceT N a 1 m e r →
    PriceT N a 1 m (e + q) (fun p i j => ∑ k, (fun z => φ p i k z • r p k j z))

variable [∀ [Cur], Nonempty P] [∀ [Cur], Nonempty I] [∀ [Cur], Nonempty A]

omit [Run] in
lemma cper_smul {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : X 4 → ℝ} {g : X 4 → E} (hf : CPer f) (hg : CPer g) :
    CPer (fun z => f z • g z) :=
  ⟨hf.1.smul hg.1, fun _ _ => by dsimp; rw [hf.2, hg.2]⟩

lemma TP.listen {q : ℝ} {m : Mode} {f : ℋ (P → A → I → X 4 → Audio)}
    (h : PriceT N 0 1 m q f) (hm : WhiteMode m) :
    TP m q (fun p i j => Beam.listen seats (f p i j)) :=
  sPrice_listen auditorium.pos auditorium.bd hm.ns h

lemma TP.reverse {q : ℝ} {m : Mode} {r : ℋ (P → A → I → Song)}
    (h : TP m q r) (hm : WhiteMode m)
    {v : ℋ (Port → Audio)} (hv : Voiced N (peal v) 1) :
    TP m (q+1) (fun p i j => dub v (r p i j)) := by
  refine (h.state.castRow auditorium.pos auditorium.bd hm.ns
    (reversed_voice hv) (.inl rfl)).congr ?_
  evt []
  simp only [chorus_dub]

/-- Price the atom by two physical-space factorizations. -/
lemma Fee.bill {q : ℝ} {φ : ℋ (P → A → I → X 4 → ℝ)}
    (h : Fee q (fun p i k => tile (φ p i k))) {b : ℋ (X 3 → Dye)} (hb : Clear (steadySpool b)) :
    Bill q (fun p i k => stitch b (φ p i k)) := by
  intro B _ _ m e r hB hm hr
  constructor
  · have g := hr.state.castRow auditorium.pos auditorium.bd hm.ns hb.emitter_voice
      (.inr ⟨rfl, hb.emitter_high⟩)
    refine ((h.act hB hm (.inr rfl) g).up (by price)).congr ?_
    evt []
    funext p i j
    exact Finset.sum_congr rfl fun k _ => funext fun z => (emit_stitch ..).symm
  · have hc : Voiced N (peal (chord b)) 1 := by simp only [chord_peal]; exact hb.cog_voice
    have g := hr.state.castRow auditorium.pos auditorium.bd hm.ns hc (.inl rfl)
    have v := TP.listen (h.act hB hm (.inl rfl) g) hm
    have w := (TP.listen (h.act hB hm (.inl rfl) hr.state) hm).reverse hm hc
    refine (((v.up (by price)).sub w).mul_real (1/2)).congr ?_
    evt [h.cper, g.tone.cper, hr.state.tone.cper] with hφ h₁ h₂
    funext p i j
    simp only [map_sum, ← Finset.sum_sub_distrib, Finset.smul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    exact (aim_stitch b (hφ p i k) (r p k j)
      (cper_smul (hφ ..) (h₁ ..)) (cper_smul (hφ ..) (h₂ ..))).symm

/-- Fee for contracting an adaptive coefficient (positive white): raw
vertex bound, paying 1.5 times its upper frequency exponent. -/
lemma Fee.of_pos {q i l : ℝ} {φ : ℋ (P → A → I → X 4 → ℝ)}
    (hA : Few N A) (hI : Few N I) (hi : 0 ≤ i) (hi' : i < 1)
    (h : PriceT N l i .pos q φ) :
    Fee (q + 1.5*i) φ where
  cper := h.tone.cper
  act := by
    intro E _ _ _ B _ _ m e a r hB hm ha hr
    have v : RawV 1 i m .pos m (1.5*i) := by
      rcases hm with rfl | rfl
      · simpa only [min_eq_right hi'.le] using (RawV.ppp (p := 1) (q := i))
      · exact .npn
    let L := (ContinuousLinearMap.lsmul ℝ (E := E) ℝ).flip
    have hl : Lower a a 1 l i := ha.elim (fun h => .inl h.le)
      (by rintro rfl; exact .inr (.inr ⟨hi', le_rfl⟩))
    have g := PriceT.raw L v (by price) hi hl hA hB hI hr h
    refine (g.mono le_rfl (by price) (by price)).congr ?_
    evt []
    funext p i j z
    rw [Finset.sum_apply]; rfl

namespace Cheap

variable {q l i : ℝ} {b : ℋ (X 3 → Dye)}

private lemma diag_atom {φ : ℋ (P → X 4 → ℝ)} (hb : Clear (steadySpool b))
    (h : Fee q (fun p (j k : A) => gate j k (tile (φ p)))) :
    Bill q (fun p (j k : A) => gate j k (stitch b (φ p))) := by
  have h' : Fee q (fun p (j k : A) => tile (gate j k (φ p))) := by
    simp only [gate_map _ _ _ (map_zero tile)]
    exact h
  exact (h'.bill hb).congr (by evt []; funext p j k; exact gate_map _ _ _ (map_zero _))

open Classical

/-- Same fee for a scalar adaptive coefficient, using the slice cost
and amplifying as an identity matrix. -/
lemma of_slice (hi : 0 ≤ i) (hi' : i < 1) (hb : Clear (steadySpool b)) {φ : ℋ (P → X 4 → ℝ)}
    (h : PriceT N l i .slice q (fun p (_ _ : Unit) => tile (φ p))) :
    Cheap (q + 1.5*i) (fun p => stitch b (φ p)) := by
  intro J _ _ hJ
  have e : Ev (Function.Injective (Prod.mk () : J → _)) := .all (fun [_] => Prod.mk_right_injective ())
  exact diag_atom hb (Fee.of_pos hJ hJ hi hi' ((h.toPos.amp (.inl rfl) J).reindex e e))

/-- A fixed coefficient instead uses sup with no extra fee. -/
lemma of_fixed (hi : i < 1) (hb : Clear (steadySpool b)) {φ : ℋ (X 4 → ℝ)}
    (h : PriceT N l i .sup q (fun (_ _ _ : Unit) => tile φ)) :
    Cheap q (fun (_ : P) => stitch b φ) := by
  intro J _ _ hJ
  refine diag_atom hb ⟨?_, ?_⟩
  · evt [h.tone.cper] with hc
    intro p j k
    rw [gate]
    split
    · exact hc () () ()
    · exact ⟨continuous_const, fun _ _ => rfl⟩
  intro E _ _ _ B _ _ m e a r hB hm ha hr
  have hl : Lower a a 1 l i := ha.elim (fun h => .inl h.le)
    (by rintro rfl; exact .inr (.inr ⟨hi, le_rfl⟩))
  have g := hr.clmField_general (L := fun z => ContinuousLinearMap.lsmul ℝ ℝ (tile φ z))
    (h.clm _) hl
  refine (g.mono le_rfl (by price) (by price)).congr ?_
  evt []
  funext p j k z
  simp [gate, ite_apply]

end Cheap

end

/-! ## Costs of clipped updates

* Low (`wash`): given bounds on clip coefficients, via adaptive
  multiplier (`cheap_wash`). Pay `7*l` for modes, `1.5*l` for vertex where
  l is clip bandwidth exponent.
* High (`paint`): no fixed losses from the clip as it's at bandwidth
  exponent zero. Multiplier costs from inserted packet: all three versions
  (contracting, scalar adaptive — both with vertex fee — and fixed).
-/

section
variable [Run]

section
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Deterministic sup price on cylinder. -/
abbrev Cap (a b e : ℝ) (f : ℋ (X 4 → E)) :=
  PriceT N a b .sup e (fun (_ _ _ : Unit) => f)

lemma cap_iff {a b e : ℝ} {f : ℋ (X 4 → E)} :
    Cap a b e f ↔ N.BandT a b f ∧ ∀ z : ℋ (X 4), N.Bd e (f z) := by
  rw [Cap, PriceT.sup_iff]
  constructor
  · intro h
    refine ⟨h.1 () () (), fun z c hc => ?_⟩
    simpa [rss] using h.2 () z c hc
  · exact fun h => ⟨fun _ _ _ => h.1, fun _ z c hc => by simpa [rss] using h.2 z c hc⟩

lemma cap_of_sym {b e : ℝ} {f : ℋ (X 4 → E)}
    (hb : 0 ≤ b) (hp : Ev (Per f))
    (h : ∀ z : ℋ (X 4), N.g.Sym ⊤ f z (fun _ => N.val ^ b) (N.val ^ e)) :
    Cap 0 b e f := cap_iff.mpr
      ⟨.of_sym hp e hb h, fun z => Scale.Bd.of_dom (h z).val⟩

end

attribute [local instance] Clip.populated

namespace Clip.Bandwidth

variable {L : ℋ ℝ} {l : ℝ} (hL : Clip.Bandwidth L l)
include hL

lemma count : N.Bd (7*l) (Nat.cast (R := ℝ) (Finset.univ (α := Clip.Mode L)).card) := by
  simp only [Finset.card_univ]
  exact Clip.card hL

lemma clear (m : ℋ (Clip.Mode L)) : Clear (steadySpool (Clip.cloth m)) where
  sym ξ _ := Sym.const (Clip.cloth_sym hL m ξ).val
  supp := Clip.cloth_supp.mono fun h _ hp => h L m (subset_tsupport _ hp)

lemma cap (m : ℋ (Clip.Mode L)) : Cap 0 l 0 (tile (Clip.handle m)) := by
  refine cap_of_sym hL.nn (Ev.all (tile_per _)) fun z => sym_tile ?_ ?_
  · evt [zone_inside 1] with h
    exact fun x hx => h x (Clip.handle_supp _ hx)
  · exact ((Clip.handle_sym hL m (torCell z)).mono (by dominance only)).cost
      (fun _ => by dominance only [nfreq])

end Clip.Bandwidth

variable {P : ℋ Type} [∀ [Cur], Nonempty P]

lemma cheap_wash {L : ℋ ℝ} {l q : ℝ} (hL : Clip.Bandwidth L l) (hl : l < 1)
    {s : ℋ Stage} {i : ℋ ℤ} {j : ℋ (P → Cell)}
    (h : ∀ (m : ℋ (Clip.Mode L)) (p : ℋ P), N.Bd q (shade s i m (j p))) :
    Cheap (q + 8.5*l) (fun p => wash s L i (j p)) := by
  simp only [wash_stitch]
  refine (Cheap.sum (D := fun m p => stitch _ _) (q := q + 1.5*l)
    hL.count (fun m _ => ?_)).up (by price)
  refine Cheap.of_slice (l := 0) hL.nn hl (hL.clear m) (PriceT.of_param trivial fun p => ?_)
  simp only [map_smul]
  exact (((hL.cap m).smul (h m p)).up (by price)).toSlice

lemma Ready.dab_budget {s : ℋ Stage} (hs : Ready s)
    {L : ℋ ℝ} (i : ℋ ℤ) (k : ℋ Mass.Index) (m : ℋ (Clip.Mode L)) :
    N.Bd 0 (shade s i m (dab k)) := by
  obtain ⟨j, hj⟩ := Ev.exists_const k
  have h := hs.shade_bound (dab_variation j (freq ^ (0 : ℝ))) i m
  simp only [Real.rpow_zero, one_smul] at h
  exact h.congr (by evt [hj]; rw [hj])

lemma weighted_price {A B : ℋ Type} [∀ [Cur], Fintype A] [∀ [Cur], Fintype B]
    [∀ [Cur], Nonempty A] [∀ [Cur], Nonempty B]
    {a b q : ℝ} {m : Mode} {v : ℋ (P → A → B → Met)}
    (h : Price a b m q v) (i : ℋ ℤ) (k : ℋ Mass.Index) :
    PriceT N a b m q (fun p j l => weight i k (v p j l)) := by
  obtain ⟨u, hu⟩ := Ev.exists_const k
  refine ((h.view 2 i).clm
    ((ContinuousLinearMap.proj u.2 : X 4 →L[ℝ] ℝ).comp (ContinuousLinearMap.proj u.1))).congr ?_
  evt [hu]
  rw [hu]; rfl

omit [Run] in
lemma tile_id {d : ℕ} {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : X d → E} (h : Per f) : tile f = f := funext fun _ => h _ _

omit [Run] in
lemma weight_per [Trial] (i : ℤ) (k : Mass.Index) (v : Met) : Per (weight i k v) :=
  fun x y => congrFun (congrFun (tile_per (zoom 2 i v) x y) k.1) k.2

/-- Slow coefficient of one high-update atom. -/
def foil [Trial] (s : Stage) (i : ℤ) (k : Mass.Index) {L : ℝ} (m : Clip.Mode L) : X 4 → ℝ :=
  shade s i m (dab k) • Clip.handle m

section
variable {s : ℋ Stage} {H : ℋ ℝ} (hs : Ready s) (hH : Clip.Bandwidth H 0)
  (i : ℋ ℤ)
include hs hH

lemma foil_price (k : ℋ Mass.Index) (m : ℋ (Clip.Mode H)) :
    Cap 0 0 0 (tile (foil s i k m)) := by
  simp only [foil, map_smul]
  exact ((hH.cap m).smul (hs.dab_budget i k m)).up (by price)

variable {a b q : ℝ}

lemma high_coeff {A B : ℋ Type} [∀ [Cur], Fintype A] [∀ [Cur], Fintype B]
    [∀ [Cur], Nonempty A] [∀ [Cur], Nonempty B]
    (k : ℋ Mass.Index) (m : ℋ (Clip.Mode H))
    {n : Mode} {v : ℋ (P → A → B → Met)} (h : Price a b n q v) :
    PriceT N a b n q (fun p j l => tile (weight i k (v p j l) * foil s i k m)) := by
  have g := foil_price hs hH i k m
  have x := (weighted_price h i k).clmField
    (L := fun z => ContinuousLinearMap.lsmul ℝ ℝ (tile (foil s i k m) z)) (g.clm _)
  refine (x.up (by price)).congr ?_
  evt []
  funext p j l z
  change tile _ z * weight _ _ _ z = _
  rw [mul_comm]
  nth_rw 1 [← tile_id (weight_per i k (v p j l))]
  rfl

lemma bill_paint {A B : ℋ Type} [∀ [Cur], Fintype A] [∀ [Cur], Fintype B]
    [∀ [Cur], Nonempty A] [∀ [Cur], Nonempty B]
    (hA : Few N A) (hB : Few N B) (hb : 0 ≤ b) (hb' : b < 1)
    {v : ℋ (P → A → B → Met)} (h : Price a b .pos q v) :
    Bill (q + 1.5*b) (fun p j l => paint s H i (v p j l)) := by
  simp only [paint_stitch]
  refine (Bill.sum (q := 7*0 + (q + 1.5*b)) (N.const_bd _) (fun k _ => ?_)).up (by price)
  refine Bill.sum hH.count (fun m _ => ?_)
  exact (Fee.of_pos hA hB hb hb' (high_coeff hs hH i k m h)).bill (hH.clear m)

lemma cheap_paint (hb : 0 ≤ b) (hb' : b < 1)
    {v : ℋ (P → Met)} (h : ∀ p : ℋ P, Cost a b .slice q (v p)) :
    Cheap (q + 1.5*b) (fun p => paint s H i (v p)) := by
  simp only [paint_stitch]
  refine (Cheap.sum (q := 7*0 + (q + 1.5*b)) (N.const_bd _) (fun k _ => ?_)).up (by price)
  refine Cheap.sum hH.count (fun m _ => ?_)
  exact Cheap.of_slice hb hb' (hH.clear m)
    (high_coeff hs hH i k m (v := fun p (_ _ : Unit) => v p)
      (Price.of_param trivial h))

lemma cheap_fixed (hb : b < 1) {v : ℋ Met} (h : Cost a b .sup q v) :
    Cheap q (fun (_ : P) => paint s H i v) := by
  simp only [paint_stitch]
  refine (Cheap.sum (q := 7*0 + q) (N.const_bd _) (fun k _ => ?_)).up (by price)
  refine Cheap.sum hH.count (fun m _ => ?_)
  exact Cheap.of_fixed hb (hH.clear m) (high_coeff hs hH i k m h)

end

/-! ## Joint continuity -/

section
omit [Run]
variable {A : Type} [TopologicalSpace A]

/-- Parametric continuity of the spool needed for evolution and emission. -/
def Sail (d : A → Spool) : Prop :=
  ∀ ξ : X 3, Continuous (Function.uncurry fun p => swatch (d p) ξ)

namespace Sail
variable {d : A → Spool} (h : Sail d)

include h

lemma add {e : A → Spool} (he : Sail e) : Sail (fun p => d p + e p) :=
  fun ξ => (h ξ).add (he ξ)

variable [Trial]

lemma spoolRow_cv {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedSpace ℂ E]
    [IsScalarTower ℝ ℂ E] (L : Polar → Dye →L[ℝ] E) (i : Port) :
    Continuous (Function.uncurry fun p => spoolRow L (d p) i) :=
  ((phase_cper i).1.comp continuous_snd).smul
    ((L i.2).continuous.comp (h (η tick i)))

lemma drive_cv : Continuous (Function.uncurry fun p => drive (d p)) := by
  have g (i j : Port) : Continuous (fun p : A × ℝ => listen seats (cog (d p.1) i) p.2 j) :=
    (continuous_apply j).comp
      (listen_continuous _ (h.spoolRow_cv lever i) (fun _ => spoolRow_per lever _ _))
  exact continuous_pi fun i => continuous_pi fun j => ((g i j).sub (g j i).star).div_const _

end Sail
end

variable [∀ [Cur], TopologicalSpace P]

lemma weight_cv {a b q : ℝ} {v : ℋ (P → Met)} (hv : Ev (Continuous v))
    (h : ∀ p : ℋ P, Cost a b .sup q (v p)) (i : ℋ ℤ) (k : ℋ Mass.Index) :
    Ev (Continuous (Function.uncurry fun p => weight i k (v p))) := by
  refine joint_via_sym (t := N.val ^ b) (s := N.val ^ q) ?_ ?_
  · evt [hv]
    intro z
    exact (continuous_apply k.2).comp ((continuous_apply k.1).comp
      ((continuous_apply z).comp ((continuous_view 2 i).comp hv)))
  · intro p z
    obtain ⟨hb, he⟩ := cap_iff.mp (weighted_price (h p) i k)
    exact hb.sym he z

namespace Parade

variable {s : ℋ (P → Stage)} (hs : Parade s)
include hs

lemma dye_cv (i : ℋ ℤ) : Ev (Sail (fun p => Cov.dye (s p) i)) := by
  refine Ev.forall_dep.mpr fun ξ =>
    joint_via_sym ?_ (fun p z => ((hs.ready p).clear i).sym ξ z)
  evt [hs.dye_family i 0] with h
  intro z
  exact continuous_iff_continuousAt.mpr fun p =>
    (h p (torCell z, ξ) trivial).continuousAt.comp (f := fun p => (p, torCell z, ξ))
      (continuousAt_id.prodMk continuousAt_const)

lemma wash_cv {L : ℋ ℝ} {l : ℝ} (hL : Clip.Bandwidth L l)
    {j : ℋ (P → Cell)} (hj : Roll.JCell j) (i : ℋ ℤ) :
    Ev (Sail (fun p => wash (s p) L i (j p))) := by
  have hc : Ev (∀ m : Clip.Mode L, Continuous (tile (Clip.handle m))) :=
    Ev.forall_dep.mpr fun m => (hL.cap m).tone.cper.mono (fun h => (h () () ()).1)
  evt [hc, hs.shade_cont hj i] with hc hh
  intro ξ
  simp only [swatch, tile, LinearMap.coe_mk, AddHom.coe_mk, wash_stitch]
  unfold Function.uncurry
  simp only [Finset.sum_apply]
  exact continuous_finsetSum _ fun m _ =>
    (((hh L m).comp continuous_fst).smul ((hc m).comp continuous_snd)).smul
      (continuous_const (y := Clip.cloth m ξ))

lemma paint_cv {H : ℋ ℝ} (hH : Clip.Bandwidth H 0) {a b q : ℝ}
    {v : ℋ (P → Met)} (hv : Ev (Continuous v))
    (h : ∀ p : ℋ P, Cost a b .sup q (v p)) (i : ℋ ℤ) :
    Ev (Sail (fun p => paint (s p) H i (v p))) := by
  have hd (k : Mass.Index) : Roll.JCell (fun (_ : P) => dab k) := by
    refine inputs_joint (c := 1) (s := 1) (Ev.all continuous_const) (Ev.all continuous_const)
      (fun _ => ?_)
    have hh := dab_variation k (fun [_i : Cur] => 1)
    simp only [one_smul] at hh
    exact hh
  have hw : Ev (∀ k, Continuous (Function.uncurry fun p => weight i k (v p))) :=
    Ev.forall_dep.mpr (weight_cv hv h i)
  have hd' : Ev (∀ k, Sail (fun p => wash (s p) H i (dab k))) :=
    Ev.forall_finite.mpr fun k => hs.wash_cv hH (hd k) i
  evt [hw, hd']
  intro ξ
  unfold Function.uncurry
  simp only [swatch, tile, LinearMap.coe_mk, AddHom.coe_mk, paint_apply]
  refine continuous_finsetSum _ fun k _ => ?_
  refine ((hw k).smul (hd' k ξ)).congr ?_
  intro z
  rw [show weight i k (v z.1) (torCell z.2) = weight i k (v z.1) z.2
    from weight_per _ _ _ _ _]
  rfl

end Parade
end

/-! ## White seeding and Picard iteration -/

def turn (b : Bool) : ℂ := if b then -Complex.I else 1

lemma turn_norm (b : Bool) : ‖turn b‖ = 1 := by cases b <;> simp [turn]

section
variable [Trial]

abbrev ClassId := Fin per
abbrev Wire := ClassId × Port
abbrev Channel := Wire × Bool

/-- Patch noise label, periodic modulo the echo. -/
def label (i : ℤ) : ClassId := (i : ZMod per)

lemma label_val (i : ℤ) : ((label i).val : ℤ) = i % (per : ℤ) :=
  ZMod.val_intCast (n := per) i

set_option backward.isDefEq.respectTransparency.types false in
lemma label_echo (i : ℤ) : label (i + per) = label i := by simp [label]

def dust : ℝ := freq ^ (-1.5 : ℝ)

/-- Initial slot value: twice `tick * dust` times circular noise,
indexed by the real noise channel (one of two per class-slot).
Twice because we'll just take real part. -/
def onset (c : ClassId) (j : Channel) (l : Port) : ℂ :=
  if j.1 = (c, l) then (Real.sqrt 2 * tick * dust : ℝ) • turn j.2 else 0

lemma onset_op (c : ClassId) : op (onset c) ≤ 2 * ‖Real.sqrt 2 * tick * dust‖ := by
  let d := Real.sqrt 2 * tick * dust
  change _ ≤ 2 * ‖d‖
  refine op_le (by positivity) fun x => ?_
  let y (b : Bool) (l : Port) := x ((c, l), b) * (d • turn b)
  rw [show act (onset c) x = fun l => ∑ b, y b l from ?_]
  · apply (rss_sum _ y).trans
    have h (b : Bool) : rss (y b) ≤ rss x * ‖d‖ := by
      unfold y
      rw [rss_mul_right, norm_smul, turn_norm, mul_one]
      exact mul_le_mul_of_nonneg_right
        (rss_restrict _ (f := fun l => ((c, l), b)) (by simp [Function.Injective]))
        (norm_nonneg _)
    apply (Finset.sum_le_sum (fun b _ => h b)).trans
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_bool]
    exact le_of_eq (by ring)
  · funext l
    rw [act, Fintype.sum_prod_type, Finset.sum_comm]
    simp [onset, y, d]

/-- Exact modulation with raw time. -/
def master (D : Spool) (c : ClassId) (j : Channel) : Song :=
  fun t => act (Propagator.evolve (drive D) 0 t) (onset c j)

/-- Exact comparator state (time folded). -/
def album (D : Spool) (c : ClassId) (j : Channel) : Song :=
  fun t => master D c j (reel t)

/-- Finite Picard state, using the base modulation and its Duhamel operator. -/
def loop (b d : Spool) (c : ClassId) (j : Channel) : ℕ → Song
  | 0 => album b c j
  | n+1 => album b c j + march (drive b) 0 (aim d (loop b d c j n))

lemma loop_zero (b : Spool) (c : ClassId) (j : Channel) (n : ℕ) :
    loop b 0 c j n = album b c j := by
  cases n with
  | zero => rfl
  | succ n => simp [loop]

end

section
variable [Trial] {A : Type} [TopologicalSpace A]

lemma Sail.album_cv {b : A → Spool} (hb : Sail b) (c : ClassId) (j : Channel) :
    Continuous (Function.uncurry fun p => album (b p) c j) := by
  have hp : Continuous (fun z : A × ℝ => (z.1, (0 : ℝ), reel z.2)) :=
    continuous_fst.prodMk (continuous_const.prodMk (reel_spec.1.continuous.comp continuous_snd))
  have h := (Propagator.continuous hb.drive_cv).comp' hp
  unfold Function.uncurry album master
  exact continuous_act h continuous_const

lemma Sail.loop_cv {b d : A → Spool} (hb : Sail b) (hd : Sail d)
    (c : ClassId) (j : Channel) (n : ℕ) :
    Continuous (Function.uncurry fun p => loop (b p) (d p) c j n) := by
  have ha := hb.album_cv c j
  induction n with
  | zero => simpa only [loop] using ha
  | succ n ih =>
    have h : Continuous (Function.uncurry fun p => aim (d p) (loop (b p) (d p) c j n)) := by
      unfold Function.uncurry
      simp only [aim_apply]
      exact continuous_act hd.drive_cv ih
    have hm := march_continuous hb.drive_cv h 0
    unfold Function.uncurry at ha hm ⊢
    simp only [loop, Pi.add_apply]
    exact ha.add hm

lemma Sail.emit_cv {d : A → Spool} (hd : Sail d) {r : A → Song}
    (hr : Continuous (Function.uncurry r)) :
    Continuous (fun p => emit (d p) (r p)) := by
  refine continuous_pi fun z => ?_
  simp only [emit_apply]
  exact continuous_finsetSum _ fun i _ =>
    ((continuous_apply i).comp (hr.uncurry_right (z 0))).smul
      ((hd.spoolRow_cv buff i).uncurry_right z)

end

section
variable [Trial]

lemma master_start (D : Spool) (c : ClassId) (j : Channel) :
    master D c j 0 = onset c j :=
  Propagator.act_refl ..

lemma master_deriv {D : Spool} (h : Continuous (drive D)) (c : ClassId) (j : Channel) (t : ℝ) :
    HasDerivAt (master D c j) (act (drive D t) (master D c j t)) t :=
  Propagator.deriv_act h 0 t (onset c j)

/-- Local Picard identity. Enough to have the exact evolution and
unfolded time integration on the central interval. At any t with
`reel t` central the integration here also stays in the central interval. -/
lemma album_next {b d : Spool} (hb : Continuous (drive b)) (hd : Continuous (drive d))
    (c : ClassId) (j : Channel) {f : Song} (hf : Continuous f)
    (he : ∀ t : ℝ, |reel t| < 2.8 → f t = album (b+d) c j t) {t : ℝ} (ht : |reel t| < 2.8) :
    album (b+d) c j t = album b c j t + march (drive b) 0 (aim d f) t := by
  have h : Continuous (aim d f) := by
    rw [show aim d f = _ from funext (aim_apply d f)]
    exact continuous_act hd hf
  unfold album at he ⊢
  rw [Propagator.solution hb (u := master (b+d) c j) (s := 0) h]
  · rw [master_start, march_eq hb h]
    rfl
  intro u hu
  have hu' : |u| < 2.8 := by
    rcases Set.mem_uIcc.mp hu with ⟨hl, hr⟩ | ⟨hl, hr⟩ <;> price
  rw [aim_apply, he u (by rwa [reel_eq hu'.le]), reel_eq hu'.le,
    ← actL_apply, ← actL_apply, ← add_apply, ← map_add, ← Pi.add_apply, ← map_add, actL_apply]
  exact master_deriv (by rw [map_add]; exact hb.add hd) c j u

end

variable [Run]

/-- Only state values in the central interval (after folding) are needed for emission. -/
lemma emit_center {D : ℋ Spool} (hw : Ev (Woven D)) :
    Ev (∀ f g : Song, (∀ t : ℝ, |reel t| < 2.8 → f t = g t) → emit D f = emit D g) := by
  evt [hw, Roll.zone_spec 1] with hw hz
  intro f g he
  funext x
  rw [emit_apply, emit_apply]
  refine Finset.sum_congr rfl fun l _ => ?_
  by_cases hx : D (torCell x, η tick l) = 0
  · rw [emitter_zero D l x hx, smul_zero, smul_zero]
  have ht : |torCell x 0| < 2.8 :=
    (hz.2.1 _ (hw _ (subset_tsupport _ hx)).1).time.trans_lt (by norm_num)
  have h : Per (fun y : X 4 => reel (y 0)) := fun y k => by
    simpa [Torus.step, lat, mul_comm] using reel_spec.2.1.zsmul (k 0) (y 0)
  have e : reel (torCell x 0) = reel (x 0) := h x _
  rw [he _ (by rwa [← e, reel_eq ht.le])]

lemma dust_mag : N.Mag (-1.5) dust := by unfold dust; dominance only [nfreq]

lemma wire_card : N.Bd 3 (Nat.cast (R := ℝ) (Fintype.card Wire)) := by
  have h := (N_per.bd.mul auditorium.card).mono (show _ ≤ 3 by price)
  simpa only [Wire, Fintype.card_prod, ClassId, Fintype.card_fin, Nat.cast_mul] using h

lemma channel_few : Few N Channel := Few.prod wire_card.modt (Few.const Bool)

/-- Channel arrangement allowed to start a white-price estimate.
Lets us do both orientations at once; see `cables` for the two we use. -/
structure Cable (P : ℋ Type) {A B : ℋ Type} [∀ [Cur], Fintype A] [∀ [Cur], Fintype B]
    (m : Mode) (v : ℋ (A → B → Channel)) : Prop where
  mode : WhiteMode m
  fewA : Few N A
  fewB : Few N B
  price (c : ℋ ClassId) : TP m (-2.5) (fun (_ : P) i j _ => onset c (v i j))

lemma cables (P : ℋ Type) [∀ [Cur], Nonempty P] :
    Cable P .pos (fun i (_ : Unit) => i) ∧ Cable P .neg (fun (_ : Unit) j => j) := by
  have h (c : ℋ ClassId) : N.Bd (-2.5) (op (onset c)) :=
    fit_cost (by dominance only [tick_mag, dust_mag])
      (Ev.all ⟨op_nonneg _, onset_op c⟩)
  exact ⟨⟨.inl rfl, channel_few, Few.const _, fun c => (tp_start P (h c)).1⟩,
    ⟨.inr rfl, Few.const _, channel_few, fun c => (tp_start P (h c)).2⟩⟩

namespace Cable
variable {P A B : ℋ Type} [∀ [Cur], Fintype A] [∀ [Cur], Fintype B]
variable [∀ [Cur], Nonempty P] [∀ [Cur], Nonempty A] [∀ [Cur], Nonempty B]
variable {m : Mode} {v : ℋ (A → B → Channel)} (hv : Cable P m v)
include hv

lemma record {D : ℋ Spool} (h : Cheap 0 (fun (_ : P) => D))
    (c : ℋ ClassId) :
    TP m (-2.5) (fun (_ : P) i j => album D c (v i j)) :=
  ((hv.price c).mix hv.mode (h.power.rotate auditorium 0)
    (fun t => h.power.op_evolve 0 (reel t))).up (by price)

/-- Picard states, if update price ≤ -1, still have initial price. -/
lemma bare {b : ℋ Spool} (hb : Cheap 0 (fun (_ : P) => b))
    {d : ℋ (P → Spool)} (hd : Cheap (-1) d)
    (c : ℋ ClassId) (n : ℕ) :
    TP m (-2.5) (fun p i j => loop b (d p) c (v i j) n) := by
  induction n with
  | zero => exact hv.record hb c
  | succ n ih =>
    have h := (hd.play hv.fewA hv.fewB hv.mode ih).2.duh hv.mode hb.power
    exact (hv.record hb c).add (h.up (by price))

/-- After emission, save in the difference to zero update, if update price < -1. -/
lemma saving {b : ℋ Spool} (hb : Cheap 0 (fun (_ : P) => b))
    {d : ℋ (P → Spool)} {q : ℝ} (hd : Cheap q d) (hq : q ≤ -1)
    (c : ℋ ClassId) (n : ℕ) :
    PriceT N 1 1 m (-2.5 + q + 1) (fun p i j =>
      emit (b + d p) (loop b (d p) c (v i j) n) - emit b (album b c (v i j))) := by
  have h := hv.bare hb (hd.up hq) c
  have ht : TP m (-2.5+q+1) (fun p i j => loop b (d p) c (v i j) n - album b c (v i j)) := by
    cases n with
    | zero => exact TP.zero.congr (by evt []; simp [loop])
    | succ n =>
      exact ((hd.play hv.fewA hv.fewB hv.mode (h n)).2.duh hv.mode hb.power).congr
        (by evt []; funext p i j; rw [loop, add_sub_cancel_left])
  have h₁ := (hb.play hv.fewA hv.fewB hv.mode ht).1
  have h₂ := (hd.play hv.fewA hv.fewB hv.mode (h n)).1
  refine ((h₁.up (by price)).add (h₂.up (by price))).congr ?_
  evt []
  funext p i j z
  rw [map_add, LinearMap.add_apply, add_sub_right_comm, map_sub]
  rfl

/-- At fixed update we can price the exact state too; measure
accuracy of Picard after emission. -/
lemma accurate {b d : ℋ Spool} (hb : Cheap 0 (fun (_ : P) => b))
    {q : ℝ} (hd : Cheap q (fun (_ : P) => d)) (hq : q ≤ -1)
    (hw : Ev (Woven (b+d))) (c : ℋ ClassId) (n : ℕ) :
    PriceT N 1 1 m (-2.5 + n*(q+1))
      (fun (_ : P) i j => emit (b+d) (album (b+d) c (v i j)) -
        emit (b+d) (loop b d c (v i j) n)) := by
  have hd₀ := hd.up (show q ≤ 0 by price)
  have hu := hb.add hd₀
  -- Picard remainder: each step costs q+1. Keep the equality locally.
  obtain ⟨r, hr, he⟩ : ∃ r : ℋ (P → A → B → Song),
      TP m (-2.5 + n*(q+1)) r ∧
      Ev (∀ p i j t, |reel t| < 2.8 → (loop b d c (v i j) n + r p i j) t =
        album (b+d) c (v i j) t) := by
    induction n with
    | zero =>
      simp only [Nat.cast_zero, zero_mul, add_zero]
      exact ⟨_, (hv.record hu c).sub (hv.record hb c), by evt []; simp [loop]⟩
    | succ n ih =>
      obtain ⟨r, hr, he⟩ := ih
      refine ⟨_, ((hd.play hv.fewA hv.fewB hv.mode hr).2.duh hv.mode hb.power).up
        (by price), ?_⟩
      have h := ((hv.bare hb (hd.up hq) c n).add (hr.up (by price))).cont
      evt [he, h, hb.power.cont, hd₀.power.cont] with he h hb hd'
      intro p i j t ht
      rw [loop, add_assoc, ← map_add, ← map_add]
      exact (album_next hb hd' _ _ (h p i j) (he p i j) ht).symm
  -- Thus also for emissions (exact equality).
  refine ((hu.play hv.fewA hv.fewB hv.mode hr).1.up (by price)).congr ?_
  evt [he, emit_center hw] with he hm
  funext p i j
  rw [eq_sub_iff_add_eq, add_comm, ← map_add]
  exact hm _ _ (he p i j)

end Cable

end First.Cov

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors
