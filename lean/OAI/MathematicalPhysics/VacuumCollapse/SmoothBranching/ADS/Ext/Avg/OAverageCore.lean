module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.BJetBasic
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.BRawRules
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.OpticK.Defs

/-!
# Optical averaging procedure

This is the optical companion to vacuum WKB elimination in the compact
exterior construction. We follow the Hamiltonian normalisation method of
ADS (bchirp, particularly “Optical equation”, and breact; see also its
finvoke discussion). It is important to transport the Hamiltonian shell by
*canonical* maps. Their homogeneity is also important. As in the vacuum
part, we work not just with an asymptotic expansion of individual terms,
but solve accurately through any required order.

Our version of the step uses a continuous canonical homotopy, integrating
infinitesimal generators, rather than carrying out a sequence of canonical
changes order by order. This is convenient notably because of the very
simple **equation** it leads to. All calculations are in K at a fixed zoom.
We use auxiliary clocks and formal series, with actual shifted fields as
in the vacuum calculation. This file introduces the procedure and some
abstractions for its prerequisites; we record the unconditional causality
in the series indices.

## Equations

One averaging step is along one axis of the oscillator elimination. Let
`H` be the current Hamiltonian. Let `m` denote mean in the shifts along
that axis, and `o` its complement. Write `A = m H`, `F = o H`. We want

    Hₜ = A + (1 - t) F + Vₜ
    ∂ₜ Hₜ + {Gₜ, Hₜ} = 0.

Here `G` is purely oscillatory (`m Gₜ = 0`), `V` has only the mean,
`V₀ = 0`. Then the time-dependent Hamilton flow of `G` from time 0 to 1
will transport the initial `H` to the corrected mean `A + V₁`. We are
allowed (as well as high-order errors) a cutoff χ; the equation should
hold where the cutoff is one. Upon taking the mean and oscillatory parts we
set

    ∂ₜ Vₜ = (1 - t) m {F, Gₜ}
    {A + Vₜ, Gₜ} + χ (F + (1 - t) o {F, Gₜ}) = 0.

Thus the correction to averaging is at least quadratic.

Take positive-degree series inputs (only the mean has a zeroth order part).
The homotopy time dependence can then be polynomial at each order; we
compute with coefficients of `t^ℓ`. We use Picard iteration, the basic
update being to subtract an approximate primitive `J` of the LHS in the
second equation.

## Multiplier

Additionally we allow a final multiplication of the corrected mean
`A + V₁` by one minus the **trace** of `V₁`, i.e. by

    1 - (1/8) M : ∂²_pp V₁.

This `M` can just be zero. The trace is a trick related to the multiplier
in breact (“Removing the normal derivative”). For `Q` the full
momentum square (no factor 1/2) with respect to a metric `M`, consider

    W ↦ W - (trace of W) Q.

On functions homogeneous of degree two, this operation sends multiples
of `Q` to multiples of `Q²`, by Euler's formula. This improvement of the
normal jet will be used with the optical dictionary.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Avg

set_option autoImplicit false

@[expose] public section

noncomputable section

open ZoomCalc
open OpticK (Phase)

variable [Zoom]

/-- Synonym for optical profiles, for use regardless of the type of shifts. -/
abbrev Wave (Θ : Type) := Θ × Phase 4 → KC

section Waves

variable {Θ : Type}

/-- Position derivative (shifts frozen). -/
def dx (j : Fin 4) (H : Wave Θ) : Wave Θ :=
  fun (θ, z) => OpticK.dx (freeze H θ) z j

/-- Momentum derivative. -/
def dp (j : Fin 4) (H : Wave Θ) : Wave Θ :=
  fun (θ, z) => OpticK.dp (freeze H θ) z j

/-- Bracket, with shifts frozen. -/
def br (H G : Wave Θ) : Wave Θ :=
  fun (θ, z) => OpticK.brC (freeze H θ) (freeze G θ) z

/-- One eighth of a momentum Hessian contraction. -/
def trace (M : Fin 4 → Fin 4 → OH) (H : OH) : OH :=
  fun z => (8 : KC)⁻¹ *
    ∑ i, ∑ j, M i j z * OpticK.dp (fun y => OpticK.dp H y j) z i

end Waves

/-! ## One axis -/

/-- Parameters for one averaging step.

* χ: a cutoff, usually identically one on the desired cone. Used to taper
out near incidence where needed. Can be constant.
* M: matrix for trace adjustment (can be zero).
* J: approximate primitive, a preconditioner for the Hamilton field of
the unperturbed Hamiltonian. Affects neither the intended equation nor
the output formula from the generator.
-/
structure Device (i : Type) where
  χ : OH
  M : Fin 4 → Fin 4 → OH
  J : OP i → OP i

section One

variable {σ i : Type}

/-- Difference operator on homotopy time coefficients, giving coefficients
for multiplication by `(1 - t)`. -/
def diff {A : Type} [Sub A] (G : ℕ → A) : ℕ → A
| 0 => G 0
| ℓ + 1 => G (ℓ + 1) - G ℓ

variable [Finite i]

def meanS (H : Series σ (OP i)) : Series σ OH :=
  H.map Clock.mean

def oscS (H : Series σ (OP i)) : Series σ (OP i) :=
  H.map Clock.osc

variable [Finite σ]

def brS {Θ : Type} (H G : Series σ (Wave Θ)) : Series σ (Wave Θ) :=
  ⟨fun n => ∑ e ∈ n.split, br (H e.1) (G e.2)⟩

/-- Coefficient of `t^(ℓ + 1)` in `V`, from the first equation. -/
def flux (H : Series σ (OP i)) (G : ℕ → Series σ (OP i)) (ℓ : ℕ) : Series σ OH :=
  ((ℓ : KC) + 1)⁻¹ • meanS (brS (oscS H) (diff G ℓ))

/-- `V` at time 1. In the intended use the degree in time for a
given coefficient will be at most the total degree `size`. -/
def gain (H : Series σ (OP i)) (G : ℕ → Series σ (OP i)) : Series σ OH :=
  ⟨fun n => ∑ ℓ ∈ Finset.range n.size, flux H G ℓ n⟩

namespace Device

/-- LHS in the second equation (coefficient of `t^ℓ`). -/
def fault (D : Device i) (H : Series σ (OP i)) (G : ℕ → Series σ (OP i)) (ℓ : ℕ) :
    Series σ (OP i) :=
  brS ((meanS H).map inert) (G ℓ) +
  (∑ j ∈ Finset.range ℓ, brS ((flux H G j).map inert) (G (ℓ - 1 - j))) +
  ((if ℓ = 0 then oscS H else 0) + oscS (brS (oscS H) (diff G ℓ))).map
    (fun f => inert D.χ * f)

/-- Output given generator. -/
def result (D : Device i) (H : Series σ (OP i)) (G : ℕ → Series σ (OP i)) : Series σ OH :=
  (1 - (gain H G).map (trace D.M)) * (meanS H + gain H G)

/-- Picard step. -/
def update (D : Device i) (H : Series σ (OP i)) (G : ℕ → Series σ (OP i)) (ℓ : ℕ) :
    Series σ (OP i) :=
  G ℓ - (D.fault H G ℓ).map D.J

@[no_expose] def trial (D : Device i) (H : Series σ (OP i)) (k : ℕ) : ℕ → Series σ (OP i) :=
  (D.update H)^[k] 0

theorem trial_zero (D : Device i) (H : Series σ (OP i)) :
    D.trial H 0 = 0 := by unfold trial; exact Function.iterate_zero_apply _ _

theorem trial_succ (D : Device i) (H : Series σ (OP i)) (k : ℕ) :
    D.trial H (k + 1) = D.update H (D.trial H k) :=
  Function.iterate_succ_apply' _ _ _

/-- Solved generator. Pointwise limit where convergent. -/
@[no_expose]
def gen (D : Device i) (H : Series σ (OP i)) (ℓ : ℕ) : Series σ (OP i) :=
  ⟨fun n x => Classical.epsilon (Convs fun k => D.trial H k ℓ n x)⟩

theorem gen_at (D : Device i) (H : Series σ (OP i)) (ℓ : ℕ) (n : MI σ) (x : Clock i × Phase 4) :
    D.gen H ℓ n x = Classical.epsilon (Convs fun k => D.trial H k ℓ n x) := by unfold gen; rfl

/-- One step of optical averaging. -/
@[no_expose]
def turn (D : Device i) (H : Series σ (OP i)) : Series σ OH :=
  D.result H (D.gen H)

theorem turn_eq (D : Device i) (H : Series σ (OP i)) :
    D.turn H = D.result H (D.gen H) := by unfold turn; rfl

end Device

end One

/-! ## Cutting a stack -/

section Stack

variable {α : Type}

/-- Parameters for optical averaging along each axis.
In practice apply to the Hamiltonian of the metric after all the vacuum
oscillators have been solved for, and go from fast to slow. -/
structure Rig (ι : α → Type) where
  dev (a : α) : Clocks ι → Device (ι a)

variable {ι : α → Type} {σ : Type} [LinearOrder α]

def focusS (a : α) (H : Series σ (GO ι)) (θ : Clocks ι) : Series σ (OP (ι a)) :=
  ⟨fun n => Clocks.focus a (H n) θ⟩

namespace Rig

variable [∀ a, Finite (ι a)] [Finite σ]

/-- One axis in the averaging (using all the shifts). -/
def step (L : Rig ι) (a : α) (H : Series σ (GO ι)) : Series σ (GO ι) :=
  ⟨fun n (θ, z) => (L.dev a θ).turn (focusS a H θ) n z⟩

variable [Finite α]

/-- Effective Hamiltonian at a cut. -/
def cut (L : Rig ι) (H : Series σ (GO ι)) (s : Set α) : Series σ (GO ι) :=
  Clocks.fold L.step s H

theorem cut_empty (L : Rig ι) (H : Series σ (GO ι)) :
    L.cut H ∅ = H :=
  Clocks.fold_empty _ _

theorem cut_Iic (L : Rig ι) (H : Series σ (GO ι)) (a : α) :
    L.cut H (Set.Iic a) = L.step a (L.cut H (Set.Iio a)) :=
  Clocks.fold_Iic ..

end Rig

end Stack

/-! ## Causality

All algorithms descend to restrictions of the wave degrees to a downset.
No regularity or convergence assumptions.
-/

section Agreement

variable {σ : Type} {S : Set (MI σ)}

open Series

omit [Zoom] in
private theorem agree_map {R R' : Type} (f : R → R') {a b : Series σ R}
    (h : Agree S a b) : Agree S (a.map f) (b.map f) :=
  fun _ hn => congrArg f (h hn)

omit [Zoom] in
private theorem agree_sum {ι R : Type} [AddCommMonoid R] {f g : ι → Series σ R}
    {s : Finset ι} (h : ∀ i, Agree S (f i) (g i)) :
    Agree S (∑ i ∈ s, f i) (∑ i ∈ s, g i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [Series.Agree]
  | insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi]
    exact (h i).add ih

variable [Finite σ]

theorem agree_brS {Θ : Type} (hs : MI.Down S)
    {A A' B B' : Series σ (Wave Θ)} (ha : Agree S A A') (hb : Agree S B B') :
    Agree S (brS A B) (brS A' B') := by
  intro n hn
  refine Finset.sum_congr rfl (fun e he => ?_)
  rw [ha (hs.mem hn (MI.fst_le he)), hb (hs.mem hn (MI.snd_le he))]

section

variable {i : Type} [Finite i] {D : Device i}
variable {H H' : Series σ (OP i)} {G G' : ℕ → Series σ (OP i)}

omit [Finite σ] [Finite i] in
private theorem agree_diff (hg : ∀ ℓ, Agree S (G ℓ) (G' ℓ)) : ∀ ℓ, Agree S (diff G ℓ) (diff G' ℓ)
| 0 => by simpa [diff] using hg 0
| ℓ + 1 => by simpa [diff] using (hg (ℓ + 1)).sub (hg ℓ)

theorem agree_flux (hs : MI.Down S) (hh : Agree S H H') (hg : ∀ ℓ, Agree S (G ℓ) (G' ℓ))
    (ℓ : ℕ) : Agree S (flux H G ℓ) (flux H' G' ℓ) :=
  fun _ hn => congrArg (_ • ·) ((agree_map _ (agree_brS hs (agree_map _ hh) (agree_diff hg ℓ))) hn)

theorem agree_gain (hs : MI.Down S) (hh : Agree S H H') (hg : ∀ ℓ, Agree S (G ℓ) (G' ℓ)) :
    Agree S (gain H G) (gain H' G') :=
  fun _ hn => by simp only [gain]; exact Finset.sum_congr rfl fun ℓ _ => agree_flux hs hh hg ℓ hn

namespace Device

theorem agree_fault (hs : MI.Down S) (hh : Agree S H H') (hg : ∀ ℓ, Agree S (G ℓ) (G' ℓ))
    (ℓ : ℕ) : Agree S (D.fault H G ℓ) (D.fault H' G' ℓ) := by
  unfold fault
  apply Agree.add
  · apply Agree.add
    · exact agree_brS hs (agree_map _ (agree_map _ hh)) (hg _)
    · exact agree_sum fun j => agree_brS hs (agree_map _ (agree_flux hs hh hg j)) (hg _)
  · apply agree_map
    apply Agree.add
    · split
      · exact agree_map _ hh
      · intro; intros; rfl
    · exact agree_map _ (agree_brS hs (agree_map _ hh) (agree_diff hg _))

theorem agree_trial (hs : MI.Down S) (hh : Agree S H H') (k : ℕ) :
    ∀ ℓ, Agree S (D.trial H k ℓ) (D.trial H' k ℓ) := by
  induction k with
  | zero => rw [trial_zero, trial_zero]; intros; exact fun _ _ => rfl
  | succ k ih =>
    rw [trial_succ, trial_succ]
    exact fun ℓ => (ih ℓ).sub (agree_map _ (agree_fault hs hh ih ℓ))

theorem agree_gen (hs : MI.Down S) (hh : Agree S H H') (ℓ : ℕ) :
    Agree S (D.gen H ℓ) (D.gen H' ℓ) := by
  intro n hn
  funext x
  have h : (fun k => D.trial H k ℓ n x) = fun k => D.trial H' k ℓ n x :=
    funext fun k => congrFun (agree_trial hs hh k ℓ hn) x
  exact congrArg (fun seq : ℕ → KC => Classical.epsilon (Convs seq)) h

theorem agree_result (hs : MI.Down S) (hh : Agree S H H') (hg : ∀ ℓ, Agree S (G ℓ) (G' ℓ)) :
    Agree S (D.result H G) (D.result H' G') := by
  unfold result
  exact Agree.mul hs (Agree.sub (fun _ _ => rfl) (agree_map _ (agree_gain hs hh hg)))
    ((agree_map _ hh).add (agree_gain hs hh hg))

theorem agree_turn (hs : MI.Down S) (hh : Agree S H H') :
    Agree S (D.turn H) (D.turn H') :=
  agree_result hs hh (agree_gen hs hh)

end Device

end

namespace Rig

variable {α : Type} {ι : α → Type} [LinearOrder α] [∀ a, Finite (ι a)] {L : Rig ι}
  {H H' : Series σ (GO ι)}

theorem agree_step (hs : MI.Down S) (hh : Agree S H H') (a : α) :
    Agree S (L.step a H) (L.step a H') := by
  intro n hn
  funext ⟨θ, z⟩
  have e : Agree S (focusS a H θ) (focusS a H' θ) :=
    fun _ hm => congrArg (fun f => Clocks.focus a f θ) (hh hm)
  exact congrFun (Device.agree_turn hs e hn) z

theorem agree_cut [Finite α] (hs : MI.Down S) (hh : Agree S H H') (s : Set α) :
    Agree S (L.cut H s) (L.cut H' s) := by
  unfold cut
  induction s using Clocks.setInduction with
  | empty => simpa only [Clocks.fold_empty] using hh
  | insertMax a s h ih =>
    rw [Clocks.fold_insert _ _ h, Clocks.fold_insert _ _ h]
    exact agree_step hs ih a

end Rig

end Agreement

/-! ## Primitive estimates

We use a guard: a class of “good” profiles including the oscillatory
ones generated by the grammar. For good profiles we need that `J` really
is an approximate inverse. We package the estimate in a form convenient
also for difference bounds. Prices here are on some phase domain Ω, for
all shifts. The oscillatory property is also local to Ω.
-/

open Raw (PriceOn Above)
open Set

abbrev Port := Set (Phase 4)

/-- Shifts and a phase point in `Ω`. -/
abbrev over {Θ : Type} (Ω : Port) : Set (Θ × Phase 4) := Prod.snd ⁻¹' Ω

def Wide {X : Type} [Sub X] [Prices X] (w : ℝ) (S : Set X) : Prop :=
  ∀ x ∈ S, disc w x ⊆ S

/- `wt` is another valuation test comparable to price. It allows working in
a Fourier norm for the Neumann iteration. -/

/-- A guard on profiles with one clock. In estimating the primitive on the
generator, we allow using a restricted support (`zone`); importantly we can
carry out this part of the calculation *off* an innermost incidence cone.
-/
structure Guard (i : Type) where
  zone : Port
  good : OP i → Prop
  wt : ℝ → OP i → Prop

namespace Guard

variable {i : Type} [Finite i]

/-- Hard profiles for the guard: purely oscillatory and respecting support. -/
structure Hard (B : Guard i) (Ω : Port) (F : OP i) : Prop where
  mean : EqOn (Clock.mean F) 0 Ω
  support : EqOn F 0 (over (Ω \ B.zone))

structure Admit (B : Guard i) (Ω : Port) (F : OP i) : Prop where
  good : B.good F
  hard : B.Hard Ω F

/--
Primitive estimate for the device `D` on a guard, with background
Hamiltonian `Q`.

Motivation for `improve`:

* On an admitted profile `F`, the step `F - J {Q,F}` should improve
  weight by `ε`.
* `J` should be linear on the relevant profiles, bounded from price to
  weight with cost `w`.

Here the primitive is applied only to data (`G`, `H`) arising in iteration.
-/
structure Secures (B : Guard i) (Ω : Port) (w ε : ℝ)
    (D : Device i) (Q : OH) : Prop where
  χ_price : PriceOn Ω (-w) D.χ
  m_price : ∀ i j, PriceOn Ω (-w) (D.M i j)
  /-- Room outside the zone -/
  wide : Wide w (Ω \ B.zone)
  χ : EqOn D.χ 0 (Ω \ B.zone)
  good_zero : B.good 0
  good_sub {F G} : B.good F → B.good G → B.good (F - G)
  wt_sub {F G p} : B.wt p F → B.wt p G → B.wt p (F - G)
  wt_mono {p q : ℝ} {F} : p ≤ q → B.wt q F → B.wt p F
  wt_of {p F} : Above Ω p F → B.wt p F
  of_wt {p F} : B.wt p F → Above Ω (p - w) F
  zero : EqOn (D.J 0) 0 (over Ω)
  preserves {F} : B.Admit Ω F → B.Hard Ω (D.J F)
  detects {F} : B.Admit Ω F → EqOn (D.J F) 0 (over Ω) → EqOn F 0 (over Ω)
  improve {F G H p} : B.Admit Ω F → B.Admit Ω G → B.Admit Ω H →
    B.wt p F → Above Ω (p + ε + w) (G - H - br (inert Q) F) →
    B.wt (p + ε) (F - D.J G + D.J H)

variable {B : Guard i} {Ω : Port} {F G : OP i}

theorem Hard.zero : B.Hard Ω 0 where
  mean := by rw [Clock.mean_zero]; exact fun _ _ => rfl
  support := fun _ _ => rfl

theorem Hard.sub (hf : B.Hard Ω F) (hg : B.Hard Ω G) : B.Hard Ω (F - G) where
  mean := by
    rw [Clock.mean_sub]
    intro z hz
    rw [Pi.sub_apply, hf.mean hz, hg.mean hz, sub_self]; rfl
  support := by
    intro x hx
    rw [Pi.sub_apply, hf.support hx, hg.support hx, sub_self]; rfl

namespace Secures

variable {D : Device i} {Q : OH} {w ε p : ℝ}
variable (s : B.Secures Ω w ε D Q)
include s

theorem admit_zero : B.Admit Ω 0 := ⟨s.good_zero, .zero⟩

theorem admit_sub (hf : B.Admit Ω F) (hg : B.Admit Ω G) : B.Admit Ω (F - G) :=
  ⟨s.good_sub hf.good hg.good, hf.hard.sub hg.hard⟩

theorem wt_zero : B.wt p 0 := s.wt_of .zero

theorem wt_add (hf : B.wt p F) (hg : B.wt p G) : B.wt p (F + G) := by
  simpa only [zero_sub, sub_neg_eq_add] using s.wt_sub hf (s.wt_sub s.wt_zero hg)

theorem wt_congr (hf : B.wt p F) (h : EqOn F G (over Ω)) : B.wt p G := by
  have h₀ : B.wt p (F - G) := s.wt_of fun _ hx => by
    rw [Pi.sub_apply, h hx, sub_self]; exact Price.zero
  simpa only [sub_sub_cancel] using s.wt_sub hf h₀

theorem improve_to {t : ℝ} {H : OP i} (hf : B.Admit Ω F) (hg : B.Admit Ω G) (hh : B.Admit Ω H)
    (hf' : B.wt p F) (ht : t ≤ p + ε) (h : Above Ω (t + w) (G - H - br (inert Q) F)) :
    B.wt t (F - D.J G + D.J H) := by
  have h₁ := s.improve hf hg hh (s.wt_mono (sub_le_iff_le_add.mpr ht) hf')
  rw [sub_add_cancel] at h₁
  exact h₁ h

theorem weaken {w' ε' : ℝ} (hw : w ≤ w') (hε : ε' ≤ ε) :
    B.Secures Ω w' ε' D Q :=
  { s with
    χ_price := s.χ_price.mono (neg_le_neg hw)
    m_price := fun i j => (s.m_price i j).mono (neg_le_neg hw)
    wide := fun x hx => (disc_anti hw).trans (s.wide x hx)
    of_wt := fun hf => (s.of_wt hf).mono (by gcongr)
    improve := fun hf hg hh hf' h => s.improve_to hf hg hh hf' (by gcongr) (h.mono (by gcongr)) }

/-- Inverse bound for admitted profiles. -/
theorem inverse (hε : 0 < ε) (hf : B.Admit Ω F) (hb : ∃ b, Above Ω b F)
    (hp : Above Ω p (br (inert Q) F)) :
    Above Ω (p - w - w) F := by
  apply s.of_wt
  refine Raw.bootstrap (fun t => B.wt t F) hε (hb.imp fun _ h => s.wt_of h) ?_
  intro t ht
  have h := s.improve_to hf hf hf ht (min_le_right (p - w) _)
  rw [sub_self, zero_sub, sub_add_cancel] at h
  exact h (hp.neg.mono (le_sub_iff_add_le.mp (min_le_left ..)))

end Secures

end Guard

/-! ## Closure hypotheses -/

/-- Liftability and analytic width on a domain. -/
structure Well {X R Y S : Type} [Sub X] [Prices X] [Arcs X] [Arcs Y] [Reps X R] [Reps Y S]
    (w : ℝ) (U : Set X) (f : X → Y) : Prop where
  lifts : LiftsOn f U
  hol : ∀ x ∈ U, Hol f (disc w x)

/--
A family of domains, a grading of families of profiles, a degree downset,
and pricing parameters.

* β indexes cases or parameters. All closures can use price bounds and
  convergence that are uniform even in β.
* σ indexes wave tags.
* Θ: the shifts (one axis, or the full clock stack).
-/
structure Frame (β σ Θ : Type) where
  Ω : β → Port
  G : MI σ → (β → Wave Θ) → Prop
  degrees : Set (MI σ)
  /-- Crude working cost -/
  w : ℝ
  /-- Primitive gain -/
  ε : ℝ

namespace Frame

variable {β σ Θ : Type}

open Filter

/-- Regularity and closure hypotheses on the grading.
Just a differential algebra with convergence, no price on representations. -/
structure Master {R : Type} [Sub Θ] [Prices Θ] [Arcs Θ] [Reps Θ R] (A : Frame β σ Θ) :
    Prop where
  ε_pos : 0 < A.ε
  ε_le : A.ε ≤ A.w
  down : MI.Down A.degrees
  wide (b) : Wide A.w (A.Ω b)

  zero {n} : n ∈ A.degrees → A.G n 0
  one : A.G 0 1
  add {n f g} : n ∈ A.degrees → A.G n f → A.G n g → A.G n (f + g)
  smul {n f} : n ∈ A.degrees → A.G n f → ∀ c : KC, A.G n (c • f)

  mul {n m : MI σ} {f g} : n + m ∈ A.degrees → A.G n f → A.G m g → A.G (n + m) (f * g)
  deriv_x {n f} : n ∈ A.degrees → A.G n f → ∀ j, A.G n (fun b => dx j (f b))
  deriv_p {n f} : n ∈ A.degrees → A.G n f → ∀ j, A.G n (fun b => dp j (f b))
  limit {n} {g : β → Wave Θ} {f : ℕ → β → Wave Θ} :
    n ∈ A.degrees → (∀ k, A.G n (f k)) →
    (∀ p, ∀ᶠ k in atTop, ∀ b, Above (A.Ω b) p (f k b - g b)) →
    A.G n g

  bound {n f} : n ∈ A.degrees → A.G n f → ∃ p, ∀ b, Above (A.Ω b) p (f b)
  well {n f} : n ∈ A.degrees → A.G n f → ∀ b, Well A.w (over (A.Ω b)) (f b)

/-- Starting assumptions for averaging: grammatical Hamiltonian,
starting in degree zero with the given `Q`. (In a metric application
`Q` is built from an unperturbed metric.) -/
structure Start (A : Frame β σ Θ) (Q : β → OH)
    (H : β → Series σ (Wave Θ)) : Prop where
  ok : ∀ n ∈ A.degrees, A.G n (fun b => H b n)
  lead : ∀ b, EqOn (H b 0) (inert (Q b)) (over (A.Ω b))

  price : ∀ b, PriceOn (A.Ω b) (-A.w) (Q b)

/-- Hypotheses for averaging, single axis.
We require the grading to be closed under all the primitives `J`, and under
the mean. -/
structure Single {i : Type} [Finite i] (A : Frame β σ (Clock i)) (D : β → Device i)
    (B : β → Guard i) (Q : β → OH) : Prop where
  master : A.Master
  secure : ∀ b, (B b).Secures (A.Ω b) A.w A.ε (D b) (Q b)
  good {n f} : n ∈ A.degrees → A.G n f → ∀ b, (B b).good (f b)
  χ : A.G 0 (fun b => inert (D b).χ)
  M (j k : Fin 4) : A.G 0 (fun b => inert ((D b).M j k))
  J {n f} : n ∈ A.degrees → A.G n f → A.G n (fun b => (D b).J (f b))
  mean {n f} : n ∈ A.degrees → A.G n f → A.G n (fun b => inert (Clock.mean (f b)))

end Frame

section

variable {β σ α : Type} {ι : α → Type}

abbrev Guards (ι : α → Type) := (a : α) → Clocks ι → Guard (ι a)

def primitive [DecidableEq α] (a : α) (D : Clocks ι → Device (ι a)) : GO ι → GO ι :=
  Clocks.act a (fun θ => (D θ).J)

variable [LinearOrder α] [∀ a, Finite (ι a)]

/-- The hypotheses along an axis in a stack, now phrased as closure on
those profiles independent of faster shifts. -/
structure Frame.At (A : Frame β σ (Clocks ι)) (a : α)
    (D : β → Clocks ι → Device (ι a)) (B : β → Clocks ι → Guard (ι a))
    (Q : β → OH) : Prop where
  /-- Devices depend only on slower-clock shifts -/
  stable (b θ θ') : (∀ c, a < c → θ c = θ' c) → D b θ = D b θ'
  secure : ∀ b θ, (B b θ).Secures (A.Ω b) A.w A.ε (D b θ) (Q b)
  good {n f} : n ∈ A.degrees → A.G n f → (∀ b, Clocks.Free (Iio a) (f b)) →
    ∀ b θ, (B b θ).good (Clocks.focus a (f b) θ)
  χ : A.G 0 (fun b (θ, z) => (D b θ).χ z)
  M (j k : Fin 4) : A.G 0 (fun b (θ, z) => (D b θ).M j k z)
  J {n f} : n ∈ A.degrees → A.G n f → (∀ b, Clocks.Free (Iio a) (f b)) →
    A.G n (fun b => primitive a (D b) (f b))
  mean {n f} : n ∈ A.degrees → A.G n f → (∀ b, Clocks.Free (Iio a) (f b)) →
    A.G n (fun b => Clocks.mean a (f b))

/-- Hypotheses for averaging through a stack (`Rig.cut`). -/
structure Frame.Armed [Finite α] (A : Frame β σ (Clocks ι)) (L : β → Rig ι)
    (B : β → Guards ι) (Q : β → OH) : Prop where
  master : A.Master
  axis (a : α) : A.At a (fun b => (L b).dev a) (fun b => B b a) Q

end

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Avg
