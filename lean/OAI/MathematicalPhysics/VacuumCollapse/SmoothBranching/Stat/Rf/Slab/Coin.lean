module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stat.Rf.Slab.Tones
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stat.WickMaskAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.StatRfBasic
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.MicroFourierUltra
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stat.Rf.EnergyOpenAPI

/-!
# Paying in open prices

Basic currency for Rf3–8. Allowances (`Slab.Allowance`) applied to
open prices (`Stat.Wick`).

* `Paid`, a localized bound for an array in a given orientation,
  allowing an extra open parameter. Price controlled (moderate, and
  tiny unless the designated condition holds and the designated fee
  suffices). These estimates are particularly useful for dealing
  with leakage outside a frequency range.
* Rules to calculate with these bounds. In particular, dyadic
  summation, wiring, and how to pay for tiny columns on a common
  support of moderate cardinality.
* `Stage`: system and histories for batch estimates.
* `Scored`, paying over times and dyads (looking on a wide annulus).
  Either for a family of trajectories itself, or after taking a
  normalized response.
* Paying for response via normal form corrections or by paying for
  propagated impulses.
* Transmission through evolution and potential terms. In particular
  `Stage.Active.win` and `Stage.Active.advance`.
* Statement `VertexRule` of the interaction estimates for Q and C.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stat.Rf.Slab

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section

noncomputable section

section
open scoped FilterAll MGrow

open Micro Ultra
open Freq (N)

/-- Arrays: open parameter P, label A, spatial slot X. -/
abbrev Tray (P A X : Type) := P → A → Arr X

abbrev Table (P A I : Type) := Tray P A (Port I)

abbrev Current (P A I : Type) := ℝ → Table P A I

section
variable {P A X Y Z : Type}

/-- Support in the spatial slot. -/
def On (S : Set X) (u : Tray P A X) : Prop := ∀ p i, Supported S (u p i)

/-- Through the spatial slot, leaving the parameter and label unchanged. -/
def push (L : P → Op X Y) (u : Tray P A X) : Tray P A Y :=
  fun p i => L p (u p i)

/-- Through a fixed operator. -/
abbrev send (L : Op X Y) (u : Tray P A X) : Tray P A Y :=
  push (fun _ => L) u

/-- Probe on a wide annulus. -/
abbrev look {I : Type} (p : ℝ) (u : Table P A I) : Table P A I :=
  send (spy p) u

variable (L : P → Op X Y)

theorem push_zero : push (A := A) L 0 = 0 :=
  funext₂ fun _ _ => map_zero _

theorem push_add (u v : Tray P A X) :
    push L (u + v) = push L u + push L v :=
  funext₂ fun _ _ => map_add ..

theorem push_sub (u v : Tray P A X) :
    push L (u - v) = push L u - push L v :=
  funext₂ fun _ _ => map_sub ..

theorem push_smul (a : ℝ) (u : Tray P A X) :
    push L (a • u) = a • push L u :=
  funext₂ fun p i => LinearMap.map_smul_of_tower (L p) a (u p i)

theorem push_sum {ι : Type} (s : Finset ι) (f : ι → Tray P A X) :
    push L (∑ i ∈ s, f i) = ∑ i ∈ s, push L (f i) := by
  funext p i
  simp only [push, Finset.sum_apply, map_sum]

theorem On.mono {S T : Set X} {u : Tray P A X} (h : On S u) (k : S ⊆ T) : On T u :=
  fun p i => (h p i).mono k

theorem On.proj {S : Set X} {u : Tray P A X} (h : On S u) : send (projOp S) u = u :=
  funext₂ fun p i => (h p i).proj

theorem on_proj (S : Set X) (u : Tray P A X) : On S (send (projOp S) u) :=
  fun _ _ => supported_projOp S _

def labelPair (u : Tray P A X) (p : P) (k : A × X) : ℂ :=
  u p k.1 k.2

/-- Wire the inputs of a binary operation. -/
def joinWire {B C D : Type} [Fintype D] (w : Wire A B C D)
    (v : Arr X → Arr Y → Arr Z) (u : Tray P A X) (u' : Tray P B Y) : Tray P C Z :=
  fun p => w.run (fun i j => v (u p i) (u' p j))

end

/-! ## Open orientation -/

/-- Orientation of the slots. -/
structure Face (A : Hy Type) where
  mask : Family (Mask A)
  spatial : Bool

section

variable {P A : Hy Type} {X Y Z : Type}

def Face.white (A : Hy Type) : Face A := ⟨Stat.mask false, true⟩

/-- The actual orientation with spatial slot adjoined. -/
abbrev Face.full (a : Face A) : Family (Mask (A × X)) :=
  a.mask.prod (Stat.mask a.spatial)

variable [Freq]

/-- Paid at frequency condition L, fee f. -/
def Paid (m : Mode) (a : Face A) (u : Family (Tray P A X)) :=
  GA m.budget (facGauge a.full) (labelPair u)

variable {m : Mode} {a : Face A} {L M : Prop} {f g : Hy ℝ}
  {u v : Family (Tray P A X)}

namespace Paid

theorem trans (h : Paid m a u L f) (k : L → M ∧ f ≲[m.budget] g) :
    Paid m a u M g :=
  Allow.trans h k

theorem pay (h : Paid m a u L f) (k : f ≲[m.budget] g) :
    Paid m a u L g :=
  h.trans fun hl => ⟨hl, k⟩

theorem loc (h : Paid m a u L f) (k : L → M) :
    Paid m a u M f :=
  h.trans fun hl => ⟨k hl, .rfl⟩

theorem force (h : Paid m a u L f) (k : ¬Paid m a u M g) :
    L :=
  Allow.force h k

theorem congr (h : Paid m a u L f) (k : Ev (u = v)) :
    Paid m a v L f :=
  Allow.congr h (k.mono fun e => congrArg labelPair e)

theorem of_open (h : Open m.budget a.full (labelPair u) f) (hf : f ≲[poly] 1) (hl : L) :
    Paid m a u L f :=
  ⟨_, .refl hf hl, h⟩

theorem out (h : Paid m a u L f) (hf : 1 ≲[poly] f) :
    Open m.budget a.full (labelPair u) f :=
  Allow.bound h hf

theorem boost [Later] {m' : Mode} (h : Paid m a u L f)
    (k : L → M ∧ f ≺[m.budget] g) :
    Paid m' a u M g :=
  Allow.boost h m.le_poly k

variable [MaskTheory]

theorem zero : Paid (P := P) (X := X) m a 0 L f :=
  Allow.zero (fac_evValid _)

theorem add (h : Paid m a u L f) (k : Paid m a v L f) :
    Paid m a (u + v) L f :=
  Allow.add (fac_evValid _) h k

theorem sub (h : Paid m a u L f) (k : Paid m a v L f) :
    Paid m a (u - v) L f :=
  Allow.sub (fac_evValid _) h k

theorem smul (h : Paid m a u L f) {r : Hy ℝ} (hr : r ≲[poly] 1) :
    Paid m a (r • u) L (r * f) :=
  (Allow.smul (fac_evValid _) (.refl hr trivial) h).loc And.right

theorem smul_unit (h : Paid m a u L f) {r : Hy ℝ} (hr : r ≲[m.budget] 1) :
    Paid m a (r • u) L f :=
  Allow.smul_unit (fac_evValid _) hr h

theorem sum_dyads [Later] {x : Family (ℝ → Tray P A X)}
    (h : ∀ p : Tone, Paid m a (x p.p) L (m.reduce p f)) :
    Paid m a (∑ p ∈ dyads N, x p) L f := by
  refine (Allow.sum_dyads (v := fun p => labelPair (x p)) (fac_evValid _) h).congr ?_
  exact .of_forall (funext₂ fun b i => by simp only [Finset.sum_apply, labelPair])

open Set in
theorem mvt [Later] {s t : Hy ℝ} {r : Hy (ℝ → ℝ)}
    {x y : Family (ℝ → Tray P A X)}
    (hr : Ev (ClockOn s t r))
    (hd : Ev (∀ p i, PathDerivOn (Icc s t) (fun w => x w p i) (fun w => r w • y w p i)))
    (hy : ∀ w : Hy ℝ, Ev (w ∈ Icc s t) → Paid m a (y w) L f) :
    Paid m a (x t - x s) L f := by
  refine Allow.mvt (x := fun w => labelPair (x w)) (v := fun w => labelPair (y w))
    m.le_poly (fac_evValid _) (.of_forall <| MaskTheory.isClosed_fac _) hr ?_ hy
  exact hd.mono fun h _ hw =>
    slopeTo_pi fun p => slopeTo_pi fun i => slopeTo_of_deriv (h p i.1 i.2 _ hw)

/-! ### Spatial operator -/

theorem param (h : Paid m a u L f)
    {T : Family (P → Op X Y)}
    (ht : OpenOp m.budget (!a.spatial) T g) (hg : g ≲[poly] 1) :
    Paid m a (push T u) L (g * f) := by
  obtain ⟨x, hx, h⟩ := h
  exact ⟨_, ((Control.refl hg trivial).mul hx).trans (fun l => ⟨l.2, .rfl⟩), Open.map h ht⟩

theorem param_unit (h : Paid m a u L f)
    {T : Family (P → Op X Y)} (ht : OpenOp m.budget (!a.spatial) T 1) :
    Paid m a (push T u) L f :=
  (h.param ht .rfl).pay (.of_ev_eq (.of_forall <| one_mul _))

theorem map (h : Paid m a u L f)
    {T : Hy (Op X Y)} (ht : OBd m.budget 1 1 T 1) :
    Paid m a (send T u) L f :=
  h.param_unit (.const ht)

/-! ### Columns -/

theorem col (h : Paid m a u L f) (j : Family P) (i : Family A) :
    Allow m.budget (OBall m.budget 1 (u j i)) L f :=
  Allow.map h fun _ h => ((Open.fix h j).slice i).ball

theorem coarse [Later] (h : Paid m a u L f) (j : Family P) (i : Family A) :
    OBall poly 1 (u j i) 1 :=
  Allow.coarse (h.col j i) m.le_poly

theorem dust [Later] (h : Paid m a u L f) (hl : ¬L) (j : Family P) (i : Family A) :
    Dust (u j i) :=
  Allow.tiny (h.col j i) m.le_poly hl

end Paid

/-! ## Paying tiny errors -/

def Slim (S : Family (Set A)) : Prop :=
  ∃ s : Family (Finset A), s.card ≲[poly] 1 ∧ Ev (S ⊆ s)

theorem Slim.sub {S T : Family (Set A)} (h : Slim S) (e : Ev (T ⊆ S)) : Slim T :=
  let ⟨s, hs, k⟩ := h
  ⟨s, hs, filter_all _i => (¡e).trans ¡k⟩

theorem Slim.prod {S : Family (Set A)} {T : Family (Set P)}
    (h : Slim S) (k : Slim T) : Slim (S ×ˢ T) := by
  obtain ⟨s, hs, h⟩ := h
  obtain ⟨t, ht, k⟩ := k
  refine ⟨s ×ˢ t, ?_, ?_⟩
  · simp only [Finset.card_product, Nat.cast_mul]
    exact hs.mul_left ht
  · filter_upwards [h, k] with _ h k
    exact fun _ hi => Finset.mem_product.mpr ⟨h hi.1, k hi.2⟩

variable {I : Type}

theorem Slim.fball [Fintype I] {r : Hy ℝ} (hr : Ev (1 ≤ r)) (hb : r ≲[poly] 1) :
    Slim (fball (I := I) r) :=
  ⟨_, card_fball_poly hr hb, .of_forall (by simp)⟩

theorem slim_cap [Fintype I] : Slim (cap (I := I) N) :=
  Slim.fball (Freq.huge.one_lt.mono fun h =>
    one_le_mul_of_one_le_of_one_le (by norm_num) (one_le_pow₀ h.le))
    (by fgrow [Freq.tame.1])

theorem Tone.slim [Fintype I] (p : Tone) : Slim (zone (I := I) p.p) := by
  refine (Slim.fball ?_ ?_).sub (.of_forall fun h => ann_subset_fball _ _ h)
  · exact p.one.mono (one_le_mul_of_one_le_of_one_le (by norm_num))
  · exact .mul_left (.const _) p.tame.1

/-- Label types that are testable and polynomially finite.
We keep this independent of explicit enumerations: using a label type
in several places needn't require tracking a particular `Fintype`. -/
class Light (A : Hy Type) : Prop where
  test : Testable A
  slim : Slim (A := A) Set.univ

namespace Light

theorem of_card [∀ [UIdx], Fintype A] [Testable A] (h : Fintype.card A ≲[poly] 1) : Light A :=
  ⟨inferInstance, Finset.univ, by simpa only [Finset.card_univ], .of_forall (by simp)⟩

theorem card (A : Hy Type) [Light A] [∀ [UIdx], Fintype A] :
    Fintype.card A ≲[poly] 1 := by
  obtain ⟨s, hs, h⟩ := slim (A := A)
  refine (Budget.Bound.of_ev_eq (h.mono fun k => ?_)).trans hs
  rw [← Finset.card_univ, Finset.eq_univ_of_forall fun i => k (Set.mem_univ i)]

instance : Light Unit :=
  .of_card (.const _)

instance [Light A] [Light P] : Light (A × P) where
  test := by
    have := test (A := A)
    have := test (A := P)
    infer_instance
  slim := (slim.prod slim).sub (.of_forall (fun _ => ⟨trivial, trivial⟩))

end Light

scoped instance (priority := 450) [Light A] (b : Grade) : Light (b.lbl A) := by
  cases b <;> unfold Grade.lbl <;> exact inferInstance

scoped instance (priority := 450) [Light A] (b : Side) : Light (b.lbl A) := by
  cases b <;> unfold Side.lbl <;> exact inferInstance

/-- Tiny columns with a common slim spatial support are free in every orientation.
This step uses finiteness of the slots, *not* of the parameter. -/
theorem Paid.free [MaskTheory] [Testable P] [Light A] {S : Hy (Set X)}
    (hs : Slim S) (hu : Ev (On S u))
    (h : ∀ (p : Family P) (i : Family A), u p i ≋ 0) :
    Paid m a u L f := by
  have := Light.test (A := A)
  obtain ⟨c, hc, hn, he⟩ := uniform_scalar_const (J := P × A × X)
    (fun k => ‖labelPair u k.1 k.2‖) 1
    (fun k => ((h k.1 k.2.1).norm k.2.2).little)
  obtain ⟨s, hcard, hsup⟩ := (Light.slim (A := A)).prod hs
  refine Allow.ofTiny ((hc.elim Tiny.of_zero id).mul_left hcard) (.of_ball ?_)
  filter_upwards [hu, hn, he, hsup] with _ hu hn he hsup
  exact MaskTheory.crude s hn
    (fun p i hi => hu p i.1 i.2 fun hm => hi (hsup ⟨trivial, hm⟩))
    (fun p i => he (p, i))

/-! ## Wiring -/

/-- Scales in pricing: positive of polynomial growth. -/
def Scale (p : Hy ℝ) : Prop := Ev (0 < p) ∧ p ≲[poly] 1

theorem Tone.scale (p : Tone) : Scale p.p := ⟨p.pos, p.tame.1⟩

variable {p q r : Hy ℝ} {s : Seat}

theorem Scale.max' (hp : Scale p) (hq : Scale q) : Scale (max p q) :=
  ⟨hp.1.mono fun h => h.trans_le (le_max_left ..), hp.2.max hq.2⟩

theorem Scale.volume (hp : Scale p) : bern p ≲[poly] 1 := by
  unfold bern
  fgrow [hp.1, hp.2]

theorem Seat.safe (s : Seat) (hp : Scale p) (hq : Scale q) (hr : Scale r) :
    Scale (s.scale p q r) := by
  cases s
  · exact hp
  · exact hq
  · exact hr
  · exact hp.max' hq

private theorem bern_min (hp : Scale p) (hq : Scale q) :
    bern (min p q) ≲[sharp] bern p ∧ bern (min p q) ≲[sharp] bern q := by
  mgrow [hp.1, hq.1] unfolding [bern]

private theorem can_left (hp : Scale p) (hq : Scale q) (hr : Scale r)
    {x y z : Bool} (h : y ≠ z) : CanPay sharp p q r x y z (bern p) := by
  by_cases h' : x = y
  · exact .inl ⟨h', h, (bern_min hp hq).1⟩
  exact .inr (.inr ⟨by cases x <;> cases y <;> cases z <;> simp_all, h', (bern_min hr hp).2⟩)

theorem Seat.Valid.canPay {x y z : Bool} (hs : s.Valid x y z)
    (hp : Scale p) (hq : Scale q) (hr : Scale r) :
    CanPay sharp p q r x y z (bern (s.scale p q r)) := by
  cases s
  · exact can_left hp hq hr hs
  · exact (can_left hq hr hp (Ne.symm hs)).roll.roll
  · exact (can_left hr hp hq hs).roll
  · change CanPay sharp p q r x y z (bern (max p q))
    rcases hs with h | h
    · exact (can_left hq hr hp h.symm).roll.roll.trans (by mgrow [hp.1, hq.1] unfolding [bern])
    · exact (can_left hp hq hr h).trans (by mgrow [hp.1, hq.1] unfolding [bern])

variable {B C D : Hy Type}

/-- A wire orientation together with justification for paying volume
on the chosen seat. -/
structure Plug (s : Seat) (a : Face A) (b : Face B) (c : Face C)
    (w : Family (Wire A B C D)) : Prop where
  orient : Ev (w.Oriented a.mask b.mask c.mask a.spatial b.spatial)
  valid : s.Valid (!a.spatial) (!b.spatial) c.spatial

theorem Paid.wire [MaskTheory] [Later] [∀ [UIdx], Fintype D]
    {b : Face B} {c : Face C} {v : Family (Tray P B Y)}
    {w : Family (Wire A B C D)} {T : Hy (Vertex X Y Z)} {cost : Hy ℝ}
    (hu : Paid m a u L f) (hv : Paid m b v M g)
    (hw : Plug s a b c w) (hp : Scale p) (hq : Scale q) (hr : Scale r)
    (ht : MaskPrice sharp p q r T cost) (hc : cost ≲[poly] 1) :
    Paid m c (joinWire w (fun x y => fire T x y) u v) (L ∧ M)
      (vertexPay cost (s.scale p q r) f g) := by
  obtain ⟨d, hd, hu⟩ := hu
  obtain ⟨e, he, hv⟩ := hv
  have hz := (ht.pay (hw.valid.canPay hp hq hr)).mono m.ge_sharp
  have hz' := ((Control.refl (hc.mul_left (s.safe hp hq hr).volume) trivial).mul hd).mul he
  exact ⟨_, hz'.trans (fun h => ⟨⟨h.1.2, h.2⟩, .rfl⟩), Open.wire hu hv hz hw.orient⟩

/-! ## Summing entries over labels -/

namespace Light

variable [∀ [UIdx], Fintype A] [Light A]

theorem entries {R : Hy ℝ → Hy ℝ → Prop} [hr : GRel R poly] {r : Hy ℝ}
    {v : Family (A → ℂ)} (h : ∀ i : Family A, R ‖v i‖ r) : R ‖∑ i, v i‖ r := by
  have := test (A := A)
  refine GRel.post (GRel.norm_hsum_const fun i _ => h i) ?_
  simp only [Finset.card_univ]
  exact (card A).mul_left .rfl

variable {v : Family (A → Arr X)}

theorem modSum (h : ∀ i : Family A, ModArr (v i)) :
    ModArr (∑ i, v i) := by
  intro k
  simp only [Finset.sum_apply]
  exact entries (fun i => h i k)

theorem tinySum (h : ∀ i : Family A, v i ≋ 0) : ∑ i, v i ≋ 0 := by
  refine Fuzz.zero_iff.mpr fun k => ?_
  simp only [Finset.sum_apply]
  exact (entries (R := poly.Little) (v := fun i => v i k)
    (fun i => ((h i).norm k).little)).elim Tiny.of_zero id

end Light

attribute [irreducible] Paid

end

/-! ## The stage for deterministic estimates -/

open Set

variable {I : Type} {X : Indices}

/-- Choice of propagator to use. -/
inductive Track
  | lin
  | pert (f : Flavor)

/-- We can estimate sources directly or their (normalized) responses. -/
inductive Probe
  | raw
  | response (g : Track)

def Probe.isResponse : Probe → Bool
  | raw => false
  | response _ => true

def Track.gen (g : Track) (s : Sys I X) (N : ℝ) (r : ℝ → FSeq 3 I) :
    ℝ → FOp 3 I I :=
  match g with
  | .lin => s.lin N
  | .pert f => s.gen N f r

def Probe.op (q : Probe) (m : Mode) (s : Sys I X) (N : ℝ) (r : ℝ → FSeq 3 I) :
    TrajOp (Port I) (Port I) :=
  match q with
  | .raw => LinearMap.id
  | .response g => collect (g.gen s N r) (m.rate N) (m.factor N)

section

variable {P A : Type}

def Runs (N T : ℝ) (u : Current P A I) : Prop :=
  (∀ p i, ContinuousOn (fun t => u t p i) (Icc 0 T)) ∧
  ∀ t ∈ Icc 0 T, On (cap N) (u t)

def Tempo (s : Sys I X) (N T : ℝ) (u v : Current P A I) : Prop :=
  ∀ p i, PathDerivOn (Icc 0 T) (fun t => u t p i)
    (fun t => s.lin N t (u t p i) + v t p i)

/-- Observation kernel at dyad o and time t. -/
def inspect (K : P → TrajOp (Port I) (Port I)) (o t : ℝ) (u : Current P A I) :
    Table P A I :=
  look o (fun p i => K p (fun s => u s p i) t)

variable (K : P → TrajOp (Port I) (Port I)) (o t : ℝ)

theorem inspect_zero : inspect (A := A) K o t 0 = 0 := by
  have e : (fun p (_ : A) => K p 0 t) = 0 :=
    funext₂ fun p _ => congrFun (map_zero (K p)) t
  exact (congrArg (look o) e).trans (push_zero _)

theorem inspect_add (u v : Current P A I) :
    inspect K o t (u + v) = inspect K o t u + inspect K o t v :=
  (congrArg (look o) (funext₂ fun p i => congrFun (map_add (K p)
    (fun s => u s p i) (fun s => v s p i)) t)).trans (push_add ..)

theorem inspect_smul (x : ℝ) (u : Current P A I) :
    inspect K o t (x • u) = x • inspect K o t u :=
  (congrArg (look o) (funext₂ fun p i => congrFun
    (LinearMap.map_smul_of_tower (K p) x (fun s => u s p i)) t)).trans (push_smul ..)

theorem inspect_sum {ι : Type} (s : Finset ι) (u : ι → Current P A I) :
    inspect K o t (∑ j ∈ s, u j) = ∑ j ∈ s, inspect K o t (u j) :=
  map_sum (⟨⟨inspect K o t, inspect_zero ..⟩, inspect_add K o t⟩ :
    Current P A I →+ Table P A I) u s

end

theorem Probe.op_congr {s : Sys I X} {N T : ℝ} {r : ℝ → FSeq 3 I}
    (q : Probe) (m : Mode)
    (hk : ∀ g : Track, FGenOn (Icc 0 T) (cap N) (g.gen s N r))
    {u v : ℝ → FSeq 3 I} (e : EqOn u v (Icc 0 T)) :
    EqOn (q.op m s N r u) (q.op m s N r v) (Icc 0 T) := by
  intro t ht
  cases q
  · exact e ht
  · exact collect_congr _ _ (hk _) (left_mem_Icc.mpr (ht.1.trans ht.2)) e ht

variable [Engine] [Freq]

structure Stage (I : Type) [Fintype I] (X : Indices) (P : Hy Type) where
  s : Hy (Sys I X)
  good : Good s
  T : Hy ℝ
  time : Ev (T ∈ Icc 0 1)
  r : Family (P → ℝ → FSeq 3 I)
  history : Ev (∀ p, Admissible N (radius N) T (r p))
  base : Ev (GenBase N s)

variable [Fintype I] {P A : Hy Type}
variable (σ : Stage I X P)

namespace Stage

def During (t : Hy ℝ) : Prop :=
  Ev (t ∈ Icc 0 σ.T)

theorem start : σ.During 0 :=
  σ.time.mono fun h => left_mem_Icc.mpr h.1

theorem During.day {σ : Stage I X P} {t : Hy ℝ} (ht : σ.During t) :
    Ev (t ∈ Icc 0 1) :=
  filter_all _i => Icc_subset_Icc_right (¡σ.time).2 ¡ht

theorem During.early {σ : Stage I X P} {t : Hy ℝ} (ht : σ.During t)
    {u : Hy ℝ} (hu : Ev (u ∈ Icc 0 t)) : σ.During u :=
  filter_all _i => Icc_subset_Icc_right (¡ht).2 ¡hu

theorem adm (p : Family P) : Ev (Admissible N (radius N) σ.T (σ.r p)) :=
  σ.history.mono fun h => h p

theorem gen :
    Ev (∀ p (g : Track), FGenOn (Icc 0 σ.T) (cap N) (g.gen σ.s N (σ.r p))) := by
  filter_upwards [σ.history, σ.base, Freq.huge.one_lt] with _ hr hs hn p g
  cases g
  · exact hs.lin_fgen hn.le isPreconnected_Icc
  · exact hs.gen_fgen hn.le _ isPreconnected_Icc (hr p).continuousOn

end Stage

/-! ## Probes and rates -/

def Won (m : Mode) (q : Probe) (a : Face A)
    (u : Family (Current P A I)) (o : Tone) (L : Prop) (f : Hy ℝ) : Prop :=
  ∀ t : Hy ℝ, σ.During t →
    Paid m a (inspect (fun p => q.op m σ.s N (σ.r p)) o.p t u) L f

/-- Winning over all dyads, at the given rate. -/
def Scored (m : Mode) (q : Probe) (a : Face A)
    (u : Family (Current P A I)) (α : RateCard) : Prop :=
  ∀ o : Tone, Won σ m q a u o (α.onBand o) (α.fee o)

abbrev Rated (m : Mode) :=
  Scored (A := A) σ m Probe.raw

variable {σ} {m : Mode} {q : Probe} {a : Face A} {u v : Family (Current P A I)}
    {o : Tone} {L M : Prop} {f g : Hy ℝ} {α β : RateCard}

namespace Won

theorem check (h : Won σ m q a u o L f)
    {t : Hy ℝ} (ht : σ.During t) :
    Paid m a (inspect (fun p => q.op m σ.s N (σ.r p)) o.p t u) L f :=
  h _ ht

theorem raw (h : Won σ m .raw a u o L f)
    {t : Hy ℝ} (ht : σ.During t) : Paid m a (look o.p (u t)) L f :=
  h _ ht

theorem trans (h : Won σ m q a u o L f)
    (k : L → M ∧ f ≲[m.budget] g) :
    Won σ m q a u o M g :=
  fun _ ht => (h _ ht).trans k

theorem force (h : Won σ m q a u o L f) (k : ¬ Won σ m q a u o M g) :
    L :=
  by_contra fun hl => k (h.trans fun hl' => (hl hl').elim)

theorem congr (h : Won σ m q a u o L f)
    (e : Ev (∀ s ∈ Icc 0 σ.T, u s = v s)) :
    Won σ m q a v o L f := by
  intro t ht
  apply (h _ ht).congr
  filter_upwards [σ.gen, e, ht] with _ hk e ht
  exact congrArg (look _) (funext₂ fun p i =>
    q.op_congr m (hk p) (fun _ hs => congrFun (congrFun (e _ hs) p) i) ht)

variable [MaskTheory]

theorem zero : Won σ m q a 0 o L f :=
  fun _ _ => Paid.zero.congr (.of_forall (inspect_zero ..).symm)

theorem add (h : Won σ m q a u o L f) (k : Won σ m q a v o L f) :
    Won σ m q a (u + v) o L f :=
  fun _ ht => ((h _ ht).add (k _ ht)).congr (.of_forall (inspect_add ..).symm)

theorem smul (h : Won σ m q a u o L f) (x : ℝ) :
    Won σ m q a (x • u) o L f :=
  fun _ ht => ((h _ ht).smul_unit (.const x)).congr (.of_forall (inspect_smul ..).symm)

theorem sum_dyads [Later] {x : Family (ℝ → Current P A I)}
    (h : ∀ p : Tone, Won σ m q a (x p.p) o L (m.reduce p f)) :
    Won σ m q a (∑ p ∈ dyads N, x p) o L f := by
  intro t ht
  refine Paid.congr ?_ (.of_forall (inspect_sum ..).symm)
  exact Paid.sum_dyads (fun p => h p _ ht)

end Won

namespace Scored

theorem win (h : Scored σ m q a u α) (p : Tone) :
    Won σ m q a u p (α.onBand p) (α.fee p) :=
  h p

theorem read (h : Rated σ m a u α) (p : Tone) {t : Hy ℝ} (ht : σ.During t) :
    Paid m a (look p.p (u t)) (α.onBand p) (α.fee p) :=
  (h p).raw ht

theorem gives (h : Scored σ m q a u α)
    (k : α.Gives m.budget β) : Scored σ m q a u β :=
  fun p => (h p).trans (k p)

theorem congr (h : Scored σ m q a u α) (e : Ev (∀ s ∈ Icc 0 σ.T, u s = v s)) :
    Scored σ m q a v α :=
  fun p => (h p).congr e

theorem boost [Later] {m' : Mode} (h : Rated σ m a u α)
    (k : ∀ p : Tone, α.onBand p → β.onBand p ∧ α.fee p ≺[m.budget] β.fee p) :
    Rated σ m' a u β :=
  fun p _ ht => (h.read p ht).boost (k p)

variable [MaskTheory]

theorem zero : Scored σ m q a 0 α :=
  fun _ => Won.zero

theorem add (h : Scored σ m q a u α) (k : Scored σ m q a v α) :
    Scored σ m q a (u + v) α :=
  fun p => (h p).add (k p)

theorem smul (h : Scored σ m q a u α) (x : ℝ) :
    Scored σ m q a (x • u) α :=
  fun p => (h p).smul x

end Scored

/-! ## Band estimates -/

omit [Engine] [Fintype I] in
theorem Paid.band [MaskTheory] {v : Family (Table P A I)}
    (h : Paid m a (look o.p v) L f) :
    Paid m a (send (lpBand o.p) v) L f :=
  (h.map ((Pass.band o.one).obd _ _)).congr
    (o.one.mono fun ho => funext₂ fun _ _ => lpBand_spy ho _)

namespace Scored

variable [MaskTheory]

theorem band (h : Rated σ m a u α) (p : Tone) {t : Hy ℝ} (ht : σ.During t) :
    Paid m a (send (lpBand p.p) (u t)) (α.onBand p) (α.fee p) :=
  (h.read p ht).band

/-- Even full columns are moderate (if supported within the Galerkin cap). -/
theorem coarse [Later] (h : Rated σ m a u α)
    {t : Hy ℝ} (ht : σ.During t) (j : Family P) (i : Family A)
    (hs : Ev (Capped N (u t j i))) :
    OBall poly 1 (u t j i) 1 := by
  have hall (p : Hy ℝ) (hp : Dyad p) : OBall poly 1 (lpBand p (u t j i)) 1 :=
    (h.band ⟨p, hp⟩ ht).coarse j i
  have k := RBall.hsum_const (s := dyads N) (f := fun p => lpBand p (u t j i)) hall
  refine (k.trans ?_).congr ?_
  · exact (dyads_card.mono subpow_le_poly).mul_left .rfl
  exact filter_all _k => sum_dyads_lpBand (¡Freq.huge.one_lt).le ¡hs

end Scored

/-- Increasing a rate by the response multiplier: used for velocities. -/
def RateCard.velocity (α : RateCard) (m : Mode) : RateCard :=
  { α with rate := fun N p => m.factor N * α.rate N p }

/-- Input to a vertex estimate. The velocity is needed for the gain option. -/
structure Feed (σ : Stage I X P) (m : Mode) (gain : Bool) (a : Face A)
    (u : Family (Current P A I)) (α : RateCard) : Prop where
  runs : Ev (Runs N σ.T u)
  scored : Rated σ m a u α
  velocity : gain = true → ∃ v : Family (Current P A I),
    Ev (Tempo σ.s N σ.T u v) ∧ Rated σ m a v (α.velocity m)

namespace Feed

variable {g : Bool}

theorem plain (hr : Ev (Runs N σ.T u)) (hu : Rated σ m a u α) :
    Feed σ m false a u α :=
  ⟨hr, hu, by rintro ⟨⟩⟩

theorem mod [MaskTheory] [Later] (h : Feed σ m g a u α)
    {t : Hy ℝ} (ht : σ.During t) (j : Family P) (i : Family A) :
    ModArr (u t j i) := by
  have hu := h.scored.coarse ht j i (filter_all _k => (¡h.runs).2 t ¡ht j i)
  intro k
  simpa only [Wt.one_apply, one_mul] using hu.coord k

end Feed

/-! ## How to pay for a response

Via propagated shots and an optional correction. We apply
`ClockOn.mvt` with the gauge of the open price; in particular,
no continuity on the residual of the correction is required.
-/

section Bridge
omit [Engine] [Freq] [Fintype I]

variable {P A : Type} (G : P → ℝ → FOp 3 I I)
  (o t : ℝ)

/-- Propagate and look. -/
def shot (s : ℝ) (u : Table P A I) :=
  look o (push (fun p => prop (G p) t s) u)

theorem shot_self (u : Table P A I) :
    shot G o t t u = look o u :=
  congrArg (look o) (funext₂ fun p _ => by
    unfold push
    beta_reduce
    rw [prop_self, LinearMap.id_apply])

private def bridgeView (r d : ℝ) (u w : Current P A I) : Current P A I :=
  fun s => look o (fun p i => bridge (G p) r d t (fun v => u v p i) (fun v => w v p i) s)

private theorem bridge_eq (r d : ℝ) (u w : Current P A I) :
    inspect (fun p => collect (G p) r d) o t u =
      ((bridgeView G o t r d u w t - bridgeView G o t r d u w 0) -
        decay r t 0 • shot G o t 0 (d • w 0)) + look o (d • w t) := by
  funext p i
  simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, bridgeView, look, send, push,
    shot, bridge_end, bridge_start, map_neg, LinearMap.map_smul_of_tower]
  rw [sub_neg_eq_add, add_sub_cancel_right, map_sub, LinearMap.map_smul_of_tower, sub_add_cancel]
  rfl

/-- Continuity of each column. -/
def Live (T : ℝ) (u : Current P A I) : Prop :=
  ∀ p i, ContinuousOn (fun t => u t p i) (Icc 0 T)

/-- Correction w, remainder source e for u. -/
def Fix (T : ℝ) (u w e : Current P A I) : Prop :=
  ∀ p i, PathDerivOn (Icc 0 T) (fun s => w s p i)
    (fun s => G p s (w s p i) + u s p i - e s p i)

theorem fix_zero (T : ℝ) (u : Current P A I) : Fix G T u 0 u := by
  intro p i
  exact (PathDerivOn.zero _).congr_deriv (fun _ _ =>
    by simp only [Pi.zero_apply, map_zero, zero_add, sub_self])

private theorem bridge_der {N T t r d : ℝ} {u w e : Current P A I}
    (ht : t ∈ Icc 0 T)
    (hg : ∀ p, FGenOn (Icc 0 T) (cap N) (G p))
    (hu : Live T u) (hw : Fix G T u w e)
    (p : P) (i : A) :
    PathDerivOn (Icc 0 t) (fun s => bridgeView G o t r d u w s p i)
      (fun s => tick r d t s •
        (shot G o t s (e s) - shot G o t s (r • w s)) p i) := by
  have h := bridge_deriv (r := r) (m := d) (L := fun s => e s p i)
    (hg p) (left_mem_Icc.mpr (ht.1.trans ht.2)) ht (hu p i) (hw p i)
  simp only [Pi.sub_apply, shot, look, send, push, Pi.smul_apply, ← map_sub,
    ← LinearMap.map_smul_of_tower (spy o)]
  exact fun k s hs => (h.mono (Icc_subset_Icc_right ht.2) k s hs).const_mul _

end Bridge

abbrev Stage.G (σ : Stage I X P) (g : Track) :
    Family (P → ℝ → FOp 3 I I) :=
  fun p => g.gen σ.s N (σ.r p)

/-- Pay for all impulses. -/
def Shots (σ : Stage I X P) (m : Mode) (g : Track) (a : Face A)
    (u : Family (Current P A I)) (o : Tone) (L : Prop) (f : Hy ℝ) : Prop :=
  ∀ (t : Hy ℝ), σ.During t → ∀ (s : Hy ℝ), Ev (s ∈ Icc 0 t) →
    Paid m a (shot (σ.G g) o.p t s (u s)) L f

variable {g : Track}

theorem Shots.raw (h : Shots σ m g a u o L f) :
    Won σ m .raw a u o L f :=
  fun t ht => (h t ht t ((ht.day).mono fun h => right_mem_Icc.mpr h.1)).congr
    (.of_forall (shot_self ..))

variable [MaskTheory]

theorem Shots.zero : Shots σ m g a 0 o L f := by
  intro t _ s _
  exact Paid.zero.congr (.of_forall ((congrArg (look _) (push_zero _)).trans
    (push_zero _)).symm)

private theorem Shots.rate {w : Family (Current P A I)}
    (h : Shots σ m g a (m.factor N • w) o L f) :
    Shots σ m g a (m.rate N • w) o L f := by
  cases m
  · simp only [Mode.rate, zero_smul]
    exact .zero
  exact h

variable [Later]

/-- To pay for the normalized response, choose a correction; pay
for its shots scaled by the factor and the shots of the residual. -/
theorem won_fix {w e : Family (Current P A I)}
    (hu : Ev (Live σ.T u))
    (hw : Ev (Fix (σ.G g) σ.T u w e))
    (hx : Shots σ m g a (m.factor N • w) o L f)
    (he : Shots σ m g a e o L f) :
    Won σ m (.response g) a u o L f := by
  intro t ht
  let x : Family (Current P A I) :=
    bridgeView (σ.G g) o.p t (m.rate N) (m.factor N) u w
  let y : Family (Current P A I) :=
    fun s => shot (σ.G g) o.p t s (e s) - shot (σ.G g) o.p t s (m.rate N • w s)
  have hc : Ev (ClockOn 0 t (tick (m.rate N) (m.factor N) t)) :=
    filter_all _i => m.clock ¡Freq.huge.pos _ ¡ht.day
  have hstep : Paid m a (x t - x 0) L f := by
    refine Paid.mvt (y := y) hc ?_ fun s hs =>
      (he t ht s hs).sub (hx.rate t ht s hs)
    exact filter_all _k =>
      bridge_der _ o.p ¡ht (fun p => (¡σ.gen) p g) ¡hu ¡hw
  have hd : decay (m.rate N) t 0 ≲[m.budget] 1 :=
    .of_le (.of_forall (decay_pos ..).le)
      (filter_all _i => decay_le ¡m.rate_nn (¡ht).1)
  have hfirst := hx t ht 0 (ht.day.mono fun h => left_mem_Icc.mpr h.1)
  exact ((hstep.sub (hfirst.smul_unit hd)).add (hx.raw.raw ht)).congr
    (.of_forall (bridge_eq ..).symm)

/-- To win in either probe it suffices to pay for all shots. -/
theorem won_shots (hu : Ev (Live σ.T u))
    (h : ∀ g : Track, Shots σ m g a u o L f) :
    Won σ m q a u o L f := by
  cases q with
  | raw => exact (h .lin).raw
  | response g =>
    refine won_fix (w := 0) hu (.of_forall (fix_zero _ _ _)) ?_ (h g)
    simp only [smul_zero]
    exact .zero

/-! ## Transmission through the slab

We now interface with energy estimates. In either mode, on a stage
active for that mode:

* we can propagate an array and look at it on an upper-bounded dyad
  with no loss in the estimate;
* for zoned input and arbitrary observation frequency, if the input
  condition forces its frequency upper-bounded then we can likewise
  propagate, getting nearness of output to input as well;
* for the insertion operator on zoned inputs we have the analogous
  estimates allowing a factor `Mode.factor`.

This is where it matters that the parameters are clustered (or even
there's a single parameter) to get open price bounds for propagators.

For the second statement for example: suppose we didn't get the
estimate. Then the frequency condition on the input must hold and the
two frequencies must be near, by tiny leakage (or tiny input) and the
fact that tiny columns at the observation frequency are free.
Thus the first statement applies. The first itself only needs good
open estimates on propagation from an input frequency ball, by
leakage.
-/

namespace Paid

omit [Engine]

variable {T : Family (P → FOp 3 I I)} {v : Family (Table P A I)}

omit [Fintype I] [Later] in
theorem see (h : Paid m a v L f) (p : Hy ℝ) :
    Paid m a (look p v) L f :=
  h.map (oBd_projOp ..)

variable [Light A] [Testable P] {S : Hy (Set (Port I))} {f' : Hy ℝ}

private theorem far (h : Paid m a v L f)
    (hb : ∀ p : Family P, KeepsBands (T p))
    (hs : BandsApart (J := I) S (zone o.p)) :
    Paid m a (look o.p (push (fun p => T p ∘ₗ projOp S) v)) M f' :=
  free o.slim (.of_forall <| on_proj _ _) fun p i =>
    ((hb p).across hs |>.ap_one (h.coarse p i)).to_fuzz

private theorem bypass (h : Paid m a v L f)
    (hb : ∀ p : Family P, KeepsBands (T p))
    (hs : BandsApart (J := I) Sᶜ (zone o.p))
    (ht : OpenOp m.budget (!a.spatial) (fun p => T p ∘ₗ projOp S) 1) :
    Paid m a (look o.p (push T v)) L f := by
  refine (((h.param_unit ht).see o.p).add (h.far hb hs)).congr (.of_forall (funext₂ fun p i => ?_))
  simp only [Pi.add_apply, look, send, push, LinearMap.comp_apply, ← map_add, projOp_add_compl]

private theorem jump (h : Paid m a v L f)
    {p : Tone} (hv : Ev (On (zone p.p) v))
    (hb : ∀ j : Family P, KeepsBands (T j))
    (hf : ¬ p.Near o) :
    Paid m a (look o.p (push T v)) M f' :=
  (h.far hb (Tone.apart hf)).congr (hv.mono fun hv =>
    congrArg (fun x => look o.p (push T x)) hv.proj)

end Paid

namespace Stage

abbrev go (σ : Stage I X P) (g : Track) (t s : Hy ℝ) : Family (P → FOp 3 I I) :=
  fun p => prop (σ.G g p) t s

variable {t s : Hy ℝ} [EnergyAPI]

omit [MaskTheory] in
theorem go_bounds (ht : σ.During t) (hs : Ev (s ∈ Icc 0 t))
    (g : Track) (p : Family P) :
    PropBounds (σ.go g t s p) := by
  cases g
  · exact EnergyAPI.prop_lin σ.good ht.day hs
  · exact EnergyAPI.prop_gen σ.good _ (σ.adm p) ht hs

variable {z : Family (Table P A I)} {p : Tone}

/-- To estimate at observation dyad o it suffices to work under
the local condition and nearness hypothesis. -/
theorem travel [Testable P] [Light A] {f' : Hy ℝ}
    (ht : σ.During t) (hs : Ev (s ∈ Icc 0 t))
    (hu : Ev (On (zone p.p) z))
    (h : Paid m a z L f)
    (k : L → p.Near o → Paid m a (shot (σ.G g) o.p t s z) M f') :
    Paid m a (shot (σ.G g) o.p t s z) M f' := by
  have hb := go_bounds ht hs g
  by_cases hl : L
  · by_cases hn : p.Near o
    · exact k hl hn
    exact h.jump hu (fun j => (hb j).bands) hn
  refine Paid.free o.slim (.of_forall <| on_proj _ _) fun j i => ?_
  have hout := (((hb j).l2.mono (m.ge_sharp.trans m.le_poly)).ap_right
    (h.dust hl j i)).proj (zone o.p)
  simp only [one_mul] at hout
  exact hout.to_fuzz

variable [∀ [UIdx], Nonempty P]

theorem go_solo (ht : σ.During t) (hs : Ev (s ∈ Icc 0 t))
    (h : Ev (Subsingleton P)) (g : Track) (rev : Bool) :
    OpenOp sharp rev (σ.go g t s) 1 := by
  let i : Family P := Classical.ofNonempty
  exact (OpenOp.const (go_bounds ht hs g i).l2).congr
    (h.mono fun k => funext fun j => congrArg (σ.go g t s) (@Subsingleton.elim P k i j))

def Grouped (σ : Stage I X P) (d : Hy ℝ) : Prop :=
  Ev (Cluster N (radius N) σ.T d (range σ.r))

/-- Condition on the batch for operating in the given mode. -/
def Active (σ : Stage I X P) : Mode → Prop
  | .loose => ∃ d : Hy ℝ, Ev (1 ≤ d) ∧ 1 ≺ₛ d ∧ σ.Grouped d
  | .tight => Ev (Subsingleton P)

omit [MaskTheory] [Later] [EnergyAPI] [∀ [UIdx], Nonempty P] in
theorem Active.loose (h : σ.Active m) : σ.Active .loose := by
  cases m
  · exact h
  · change Ev (Subsingleton P) at h
    refine ⟨N, Freq.huge.one_lt.mono fun h => h.le, Freq.large, ?_⟩
    unfold Grouped
    filter_upwards [h, σ.history, radius_pos, Freq.huge.pos] with _ h hx hr hn
    constructor
    · rintro _ ⟨i, rfl⟩
      exact hx i
    rintro _ ⟨i, rfl⟩ _ ⟨j, rfl⟩ t _
    rw [Subsingleton.elim i j, sub_self]
    exact Ball.zero.mono (by positivity)

end Stage

/-- Inflation for clustered propagation. -/
abbrev inflation (N : ℝ) := Real.exp (radius N ^ 2)

omit [Engine] [MaskTheory] in
theorem inflation_log {s : ℝ} (hs : 0 < s) :
    inflation N ≺[sharp] Real.log N ^ s :=
  exp_radius_log 2 (.of_ev_eq (.of_forall (Real.rpow_two _).symm)) hs

omit [Engine] [MaskTheory] [Later] in
theorem inflation_ge : Ev (1 ≤ inflation N) :=
  .of_forall <| Real.one_le_exp (sq_nonneg _)

omit [Engine] [MaskTheory] in
theorem inflation_soft : inflation N ≲ₛ 1 := by
  have h := (inflation_log zero_lt_one).bound.mono sharp_le
  simp only [Real.rpow_one] at h
  exact h.trans log_soft.1

variable [∀ [UIdx], Nonempty P] [Light A] [EnergyAPI] [OpenEnergyAPI]
  {t s : Hy ℝ} {z : Family (Table P A I)} {p : Tone}

namespace Stage

omit [MaskTheory] [EnergyAPI] in
theorem Grouped.go {d : Hy ℝ} (hd : σ.Grouped d) (hd₁ : Ev (1 ≤ d))
    (ht : σ.During t) (hs : Ev (s ∈ Icc 0 t)) (f : Flavor)
    {r : Hy ℝ} (hr : r ≲[sharp] d * N) (rev : Bool) :
    OpenOp sharp rev (fun j => σ.go (.pert f) t s j ∘ₗ projOp (fball r)) (inflation N) :=
  OpenEnergyAPI.prop_gen σ.good f (hd₁.mono fun h => le_trans (by norm_num) h)
    hd ht hs hr rev

namespace Active

/-- Propagation at upper observation preserves paid estimates. -/
theorem carry (ha : σ.Active m) (ht : σ.During t) (hs : Ev (s ∈ Icc 0 t))
    (ho : o.Upper) (h : Paid m a z L f) :
    Paid m a (shot (σ.G g) o.p t s z) L f := by
  cases g with
  | lin => exact (h.map ((EnergyAPI.prop_lin σ.good ht.day hs).l2.mono m.ge_sharp)).see o.p
  | pert fl =>
    cases m with
    | tight => exact (h.param_unit (go_solo ht hs ha (.pert fl) _)).see o.p
    | loose =>
      obtain ⟨d, hd₁, hdg, hd⟩ := ha
      refine h.bypass (fun j => (go_bounds ht hs (.pert fl) j).bands)
        ?_ (((hd.go hd₁ ht hs fl .rfl _).mono sharp_le).trans inflation_soft)
      have sep : 2048 * o.p ≺ₛ d * N := by
        mgrow [ho, o.pos, hdg, Freq.huge.pos] unfolding [Tone.Upper]
      have hb : BandsApart (I := I) (J := I) (fball (2048 * o.p)) (fball (d * N))ᶜ :=
        bandsApart_fball (filter_all _i =>
            mul_nonneg (zero_le_one.trans ¡hd₁) (¡Freq.huge.pos).le)
          (fun h => sep (h.mono sharp_le))
          (by mgrow [hdg, Freq.large])
      exact fun i hi j hj => hb.symm i hi j (hj.mono fun h => ann_subset_fball _ _ h)

theorem carry_zone (ha : σ.Active m) (ht : σ.During t) (hs : Ev (s ∈ Icc 0 t))
    (hz : Ev (On (zone p.p) z))
    (h : Paid m a z L f) (hl : L → p.Upper) :
    Paid m a (shot (σ.G g) o.p t s z) (L ∧ p.Near o) f :=
  travel ht hs hz h fun l hn => (ha.carry ht hs ((hl l).mono hn) h).loc fun l => ⟨l, hn⟩

/-- From zoned source estimates to wins. Here the frequency condition
for the source must imply its frequency is upper. -/
theorem win (ha : σ.Active m)
    (hc : Ev (Live σ.T u))
    (hsupp : Ev (∀ t ∈ Icc 0 σ.T, On (zone p.p) (u t)))
    (h : ∀ t : Hy ℝ, σ.During t → Paid m a (u t) L f) (hl : L → p.Upper) :
    Won σ m q a u o (L ∧ p.Near o) f := by
  refine won_shots hc fun _ _ ht s hs =>
    ha.carry_zone ht hs ?_ (h s (ht.early hs)) hl
  exact filter_all _i => (¡hsupp) _ ¡(ht.early hs)

/-- To win a response at an upper observation, it suffices to pay for
a scaled correction and its residual. -/
theorem advance (ha : σ.Active m)
    {w e : Family (Current P A I)}
    (hc : Ev (Live σ.T u))
    (hw : Ev (Fix (σ.G g) σ.T u w e))
    (hx : ∀ t : Hy ℝ, σ.During t → Paid m a (m.factor N • w t) L f)
    (he : ∀ t : Hy ℝ, σ.During t → Paid m a (e t) L f)
    (ho : o.Upper) :
    Won σ m (.response g) a u o L f :=
  won_fix hc hw (fun _ ht s hs => ha.carry ht hs ho (hx s (ht.early hs)))
    (fun _ ht s hs => ha.carry ht hs ho (he s (ht.early hs)))

end Active

/-! ## Inserting the potential -/

abbrev ins (σ : Stage I X P) (fl : Flavor) (t : Hy ℝ) : Family (P → FOp 3 I I) :=
  fun j => σ.s.ins N fl t (σ.r j t)

private abbrev tax (N p : ℝ) := radius N / N * (2048 * p)

omit [Engine] [Later] [MaskTheory] [EnergyAPI] [OpenEnergyAPI] in
private theorem tax_upper (m : Mode) (hp : p.Upper) :
    tax N p.p ≲[m.budget] m.factor N := by
  have h : tax N p.p ≲ₛ 1 := by
    mgrow [hp, radius_soft.1, Freq.huge.pos] unfolding [tax, Tone.Upper]
  cases m
  · exact h
  · have h' : tax N p.p ≺ₛ Mode.tight.factor N := by
      show _ ≺ₛ N ^ (0.70 : ℝ)
      mgrow [h, Freq.large, Freq.huge.pos]
    exact sharp.of_bound h'.strict.bound

omit [Light A] [EnergyAPI] in
theorem grow (ht : σ.During t) (fl : Flavor)
    (hz : Ev (On (zone p.p) z)) (h : Paid m a z L f) (hl : L → p.Upper) :
    Paid m a (push (σ.ins fl t) z) L (m.factor N * f) := by
  have he := OpenEnergyAPI.ins σ.good fl t (v := fun j => σ.r j t)
    (fun j => insInput_of (σ.adm j) ht) (2048 * p.p) (!a.spatial)
  have hg : tax N p.p ≲[poly] 1 := by
    mgrow [radius_soft.1.mono subpow_le_poly, Freq.tame.2, p.tame.1] unfolding [tax]
  refine ((h.param (he.mono m.ge_sharp) hg).trans
    (fun l => ⟨l, (tax_upper m (hl l)).mul .rfl⟩)).congr ?_
  exact hz.mono fun hz => congrArg (push (σ.ins fl t))
    (hz.mono (ann_subset_fball ..)).proj

omit [Light A] [EnergyAPI] in
/-- A factor on the input pays for the insertion. -/
theorem pay_ins (ht : σ.During t) (fl : Flavor)
    (hz : Ev (On (zone p.p) z))
    (h : Paid m a (m.factor N • z) L f) (hp : p.Upper) :
    Paid m a (push (σ.ins fl t) z) L f := by
  have h' : Paid m a z L ((m.factor N)⁻¹ * f) :=
    (h.smul m.tame.inv.1).congr (m.tame.nz.mono fun hn => inv_smul_smul₀ hn z)
  exact (grow ht fl hz h' (fun _ => hp)).pay
    (.of_ev_eq (m.tame.nz.mono fun hn => mul_inv_cancel_left₀ hn _))

/-- Loose estimate for inserting and looking. -/
theorem grow_loose (ht : σ.During t) (fl : Flavor)
    (hz : Ev (On (zone p.p) z))
    (h : Paid .loose a z L f) (hl : L → p.Upper) (o : Tone) :
    Paid .loose a (look o.p (push (σ.ins fl t) z)) (L ∧ p.Near o) f := by
  by_cases hn : p.Near o
  · exact ((grow ht fl hz h hl).see o.p).trans
      fun l => ⟨⟨l, hn⟩, .of_ev_eq (.of_forall (one_mul _))⟩
  · exact h.jump hz (fun j =>
      EnergyAPI.ins_leak σ.good fl t (insInput_of (σ.adm j) ht)) hn

end Stage

end

/-! ## Vertex rule interface

A `Tally` is what we want from a vertex interaction. This is a
`Scored` bound with a cut, so we can continue by taking linear
combinations before the cutoff.

`qLine` and `cLine` describe the interactions: in each case, the
arrays are wired on the final binary vertex. For `cLine`, we won't
need to allow contractions between slots one and two.

`VertexRule` works in either mode, on active stages.
-/

open Micro Ultra Set
open Freq (N)

variable {I : Type} {X : Indices}

section
variable {P A B C D W : Type}

def Cut.trim (c : Cut) (N : ℝ) (u : Current P A I) : Current P A I :=
  fun t => send (c.op N) (u t)

variable [Fintype W] (s : Sys I X) (N : ℝ)

def qLine (wire : Wire A B C W) (u : Current P A I) (v : Current P B I) :
    Current P C I :=
  fun t => joinWire wire (fun x y => s.q N t x y) (u t) (v t)

def cLine (wire : Wire (A × B) C D W) (u : Current P A I)
    (v : Current P B I) (w : Current P C I) : Current P D I :=
  fun t j => wire.run (fun i k => s.c N t (u t j i.1) (v t j i.2) (w t j k))

end

variable [Engine] [Freq] [Fintype I] {P A : Hy Type}

def Tally (σ : Stage I X P) (m : Mode) (q : Probe) (out : Cut)
    (a : Face A) (u : Family (Current P A I)) (α : RateCard) : Prop :=
  Scored σ m q a (out.trim N u) α

namespace Tally

variable {σ : Stage I X P} {m : Mode} {q : Probe} {out : Cut}
  {a : Face A} {u v : Family (Current P A I)} {α β : RateCard}

theorem scored (h : Tally σ m q out a u α) :
    Scored σ m q a (out.trim N u) α := h

theorem full (h : Tally σ m q .full a u α) : Scored σ m q a u α := h

theorem gives (h : Tally σ m q out a u α) (k : α.Gives m.budget β) :
    Tally σ m q out a u β :=
  h.scored.gives k

/-- Replace with arrays equal pointwise. -/
theorem congr (h : Tally σ m q out a u α) (e : ∀ [UIdx], ∀ t j, u t j = v t j) :
    Tally σ m q out a v α :=
  h.scored.congr (.of_forall fun _ _ => congrArg (send _) (funext (e _)))

variable [MaskTheory]

theorem zero : Tally σ m q out a 0 α :=
  Scored.zero.congr (.of_forall fun _ _ => (push_zero ..).symm)

theorem add (h : Tally σ m q out a u α) (k : Tally σ m q out a v α) :
    Tally σ m q out a (u + v) α :=
  (h.scored.add k.scored).congr (.of_forall fun _ _ => (push_add ..).symm)

theorem smul (h : Tally σ m q out a u α) (x : ℝ) :
    Tally σ m q out a (x • u) α :=
  (h.scored.smul x).congr (.of_forall fun _ _ => (push_smul ..).symm)

theorem gather {J : Type} [Fintype J]
    {w : Family (J → Current P A I)} (h : ∀ i, Tally σ m q out a (w i) α)
    (e : ∀ [UIdx], ∀ t j, u t j = ∑ i, w i t j) :
    Tally σ m q out a u α := by
  classical
  have aux (s : Finset J) : Tally σ m q out a (∑ i ∈ s, w i) α := by
    induction s using Finset.induction with
    | empty => simpa only [Finset.sum_empty] using zero
    | @insert i s hi hs =>
      simp only [Finset.sum_insert hi]
      exact (h i).add hs
  exact (aux Finset.univ).congr fun t j => by simp only [Finset.sum_apply, e]

end Tally

/-- Intermediate orientation in the cubic rule, with spatial bit y. -/
def Face.mid {B : Hy Type} (a : Face A) (b : Face B) (y : Bool) : Face (A × B) :=
  ⟨a.mask.prod b.mask, y⟩

class VertexRule : Prop where
  /-- Q with possible gain on responses if paying for velocities too. -/
  quadratic [Freq] [Later] {I : Type} [Fintype I] {X : Indices}
    {P A B C W : Hy Type} [∀ [UIdx], Nonempty P] [Light C] [Light W]
    [∀ [UIdx], Fintype W]
    {σ : Stage I X P} {m : Mode} (ha : σ.Active m)
    (q : Probe) {gain : Bool} {l r out : Cut} {s : Seat}
    {α β γ : RateCard} (deal : QDeal m gain l r out s α β γ)
    (hg : gain = true → q.isResponse = true)
    {a : Face A} {b : Face B} {u : Family (Current P A I)} {v : Family (Current P B I)}
    (hu : Feed σ m gain a u α) (hv : Feed σ m gain b v β)
    (c : Face C) (wire : Family (Wire A B C W)) (hp : Plug s a b c wire) :
    Tally σ m q out c (qLine σ.s N wire (l.trim N u) (r.trim N v)) γ

  /-- Cubic, wired on the second vertex. -/
  cubic [Freq] [Later] {I : Type} [Fintype I] {X : Indices}
    {P A B C D W : Hy Type} [∀ [UIdx], Nonempty P] [Light D] [Light W]
    [∀ [UIdx], Fintype W]
    {σ : Stage I X P} {m : Mode} (ha : σ.Active m)
    (q : Probe) {out : Cut} {s t : Seat}
    {α β γ δ : RateCard} (deal : CDeal m out s t α β γ δ)
    {a : Face A} {b : Face B} {c : Face C}
    {u : Family (Current P A I)} {v : Family (Current P B I)} {w : Family (Current P C I)}
    (hu : Feed σ m false a u α) (hv : Feed σ m false b v β) (hw : Feed σ m false c w γ)
    (y : Bool) (hs : s.Valid (!a.spatial) (!b.spatial) y)
    (d : Face D) (wire : Family (Wire (A × B) C D W)) (hp : Plug t (a.mid b y) c d wire) :
    Tally σ m q out d (cLine σ.s N wire u v w) δ

namespace Stage.Active

export VertexRule (quadratic cubic)

end Stage.Active

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stat.Rf.Slab
