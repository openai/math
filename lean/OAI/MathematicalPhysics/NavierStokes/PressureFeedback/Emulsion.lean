module

public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.VorticityClearance.Ticket
public import OAI.Analysis.AsymptoticField.CompactKernelFamilies
public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.StressInverse.ProbeBudget
public import OAI.Analysis.AsymptoticField.MovingDomain.CompositionBounds


open OAI.Analysis.AsymptoticField SeparatedParameters
open SpatialIntegral
open scoped MovingDomain OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section
namespace PressureFeedback.VorticityClearance

open Analysis.AsymptoticField MovingDomain NonlinearStack Set
open scoped FastCol Matrix Matrix.Norms.Elementwise

/-! ## Aperture calculus, one slice

`Optics` grants the calculus of `Good` and the kernel theorem
for any `Ticket` and `Width`; the former is about the banner,
the latter about the workspace and vertical rate.
-/

section
variable [Scale] [Params] {I : Type} [Fintype I] [DecidableEq I] {J : ℕ}

section
variable (b : Banner I J) (W : Set AsymptoticVector3) (Z : ℝ)

/-- Input for the kernel theorem. -/
structure ClearPane (Y : Field I AsymptoticVector3) : Prop where
  good : Good b W Z Y
  change (σ) : IsChange W (Y σ)
  rigged : Rigged b W Z Y

variable {E : Type} {E₀ : ℕ → Type} [Model E E₀] [NormedAddCommGroup E]
  [NormedSpace 𝓡 E]

structure KernelReceipt (Y : Field I AsymptoticVector3) (K : Set AsymptoticVector3) (f : Field I E)
    {F : Type} {F₀ : ℕ → Type} [Model F F₀] [NormedAddCommGroup F] [NormedSpace 𝓡 F]
    (T : (AsymptoticVector3 → E) → AsymptoticVector3 → F) : Prop where
  pull : Good b W Z (fun σ x => T (MovingDomain.denPush W (Y σ) (f σ)) (Y σ x))

  watcher {y σ} (hd : ∀ x ∈ K, (rate 380)⁻¹ ≤ ‖y - Y σ x‖) (τ) :
    T (MovingDomain.denPush W (Y τ) (f τ)) y = T (MovingDomain.denPush W (Y σ) (f σ)) y

/-- Consequences of a value bound. -/
structure SeatBound (f : Field I E) (A : ℝ) : Prop where
  seatJet : ∀ x ∈ W, ∀ θ, JetBound (seatDirs I Z) (seat b f) (x, θ) A
  jet (σ) : ∀ x ∈ W, JetBound (lineDirs Z) (f σ) x A

/-- Consequences of `Good`. -/
structure SeatRules (f : Field I E) : Prop where
  seat_reg : RegularOn (seat b f) (W ×ˢ univ)
  joint : RegularOn (fun p => f p.1 p.2) (univ ×ˢ W)
  reg (σ) : RegularOn (f σ) W
  cd (v) : Good b W Z (fun σ => dirDerivWithin univ v (f σ))
  improve {A} : 0 ≤ A → (∀ σ, ∀ x ∈ W, ‖f σ x‖ ≤ A) → SeatBound b W Z f A
  shift {Z'} {u : Field I AsymptoticVector3} (hw : Width b W Z') (hz : Z ≤ Z') (hu : Good b W Z' u)
      (ht : ∀ σ, ∀ x ∈ W, ‖u σ x‖ < (rate 485)⁻¹)
      (hv : ∀ σ, ∀ x ∈ W, ‖u σ x 2‖ < Z⁻¹) :
    Good b W Z' (fun σ x => f σ (x + u σ x))

  kernel {Y K} (hy : ClearPane b W Z Y) (hi : MovingDomain.Inset W K)
    (hs : ∀ σ, MovingDomain.Inside W K (f σ))
      {F : Type} {F₀ : ℕ → Type} [Model F F₀] [NormedAddCommGroup F] [NormedSpace 𝓡 F]
      [ModelVectorSpace F F₀] [FiniteDimensional 𝓡 F] {m : ℕ}
        {T : (AsymptoticVector3 → E) → AsymptoticVector3 → F}
      (hop : MovingDomain.CargoOp m T) :
    KernelReceipt b W Z Y K f T

variable (E)

/-- Calculus on the seat sheet. -/
structure SeatBook : Prop where
  rules {f : Field I E} : Good b W Z f → SeatRules b W Z f
  base {g : AsymptoticVector3 → E} {A} :
    RegularOn g W → (∀ x ∈ W, JetBound (rowDirs Z) g x A) →
    Good b W Z (fun _ => g)
  ci {a c} {f : 𝓡 → Field I E} {A : ℝ} :
    NearlyInternalOn (fun p => f p.1 p.2.1 p.2.2) (uIcc a c ×ˢ (univ ×ˢ W)) →
    (∀ s ∈ uIcc a c, Good b W Z (f s)) →
    (∀ s ∈ uIcc a c, ∀ σ, ∀ x ∈ W, ‖f s σ x‖ ≤ A) →
    Good b W Z (fun σ x => intervalIntegral a c fun s => f s σ x)
  approx {f : Field I E} :
    (∀ ε : ℝ, 0 < ε → ∃ g, Good b W Z g ∧ ∀ σ, ∀ x ∈ W, ‖f σ x - g σ x‖ ≤ ε) →
    Good b W Z f

end

/-- Calculus on slices under the width conditions. -/
structure Eyepiece (b : Banner I J) (W : Set AsymptoticVector3) (Z : ℝ) : Prop where
  ticket : Ticket b
  width : Width b W Z
  sheet : (desk I W Z).OK
  book {E : Type} {E₀ : ℕ → Type} [Model E E₀] [NormedAddCommGroup E] [NormedSpace 𝓡 E]
      [ModelVectorSpace E E₀] [FiniteDimensional 𝓡 E] : SeatBook b W Z E
  sharpen {f : Field I AsymptoticVector3} {K Z' A} :
    Good b W Z f → MovingDomain.Inset W K → (∀ σ, MovingDomain.Inside W K (f σ)) →
    Width b W Z' →
    (∀ x ∈ W, ∀ s : 𝓡, ‖s‖ ≤ Z'⁻¹ → JetBound {s • asymptoticUnitVec 2} (f 0) x A) →
    Good b W Z' f

class Optics : Prop where
  lens {I : Type} [Fintype I] [DecidableEq I] {J : ℕ} {b : Banner I J} {W Z} :
    Ticket b → Width b W Z → Eyepiece b W Z

end

/-!
## Reel calculus

`Emulsion` gives aperture ledgers, on a fixed workspace;
`Recorder` grants the regularity calculus of `Fresh`.
-/

section
variable [Scale]

/-- Through time, fixed workspace. -/
structure Emulsion where
  W : Set AsymptoticVector3
  c : MovingDomain.Clock
  Z : 𝓡 → ℝ

variable [Params] {I : Type} [Fintype I] [DecidableEq I] {J : ℕ}

namespace Emulsion
variable (e : Emulsion)

def page (h : ℝ) : MovingDomain.Ledger AsymptoticVector3 where
  clock := e.c
  cap t := StressInverse.cap h (e.Z t)
  dom := e.c.dom ×ˢ e.W

abbrev L := e.page H
abbrev lines := e.page (rate 485)

structure OK (b : Banner I J) : Prop where
  ticket : Ticket b
  yaw (k) : ‖b.da k‖ = angularRate
  clock : e.c.OK
  width : ∀ t ∈ e.c.dom, Width b e.W (e.Z t)
  same {t s} : t ∈ e.c.dom → e.c.same t s → e.Z s = e.Z t
  upper : ∃ C, ∀ t ∈ e.c.dom, e.Z t ≤ C

end Emulsion

section

variable (b : Banner I J) (e : Emulsion)
variable {E : Type} {E₀ : ℕ → Type} [Model E E₀] [NormedAddCommGroup E]
  [NormedSpace 𝓡 E]

structure ReelRules (f : Reel I E) : Prop where
  joint : RegularOn (fun p => f p.1 p.2) (univ ×ˢ e.L.dom)
  reg (σ) : RegularOn (f σ) e.L.dom
  filed (σ) : MovingDomain.HasLineExtensionBound e.lines (f σ)
  cd (v) : Fresh b e.L (fun σ => dirDerivWithin univ v (f σ))
  good : ∀ t ∈ e.c.dom, Good b e.W (e.Z t) (still f t)

variable (E)

structure ReelBook : Prop where
  rules {f : Reel I E} : Fresh b e.L f → ReelRules b e f
  build {f : Reel I E} {A} :
    NearlyInternalOn (fun p => f p.1 p.2) (univ ×ˢ e.L.dom) →
    (∀ σ, MovingDomain.Timely e.L (f σ) A) →
    (∀ t ∈ e.c.dom, Good b e.W (e.Z t) (still f t)) →
    Fresh b e.L f
  base {g} : MovingDomain.HasLineExtensionBound e.L g → Fresh b e.L (fun _ => g : Reel I E)
  still {g : Field I E} : (∀ t ∈ e.c.dom, Good b e.W (e.Z t) g) →
    Fresh b e.L (fun σ p => g σ p.2)
  prim {f : Reel I E} : Fresh b e.L f → (∀ t s, e.Z t = e.Z s) →
    e.c.dom.OrdConnected → ∀ t ∈ e.c.dom,
      Fresh b e.L (fun σ p => intervalIntegral t p.1 fun s => f σ (s, p.2))

end

structure Recording (b : Banner I J) (e : Emulsion) : Prop where
  ok : e.OK b
  lens : ∀ t ∈ e.c.dom, Eyepiece b e.W (e.Z t)
  ledger : e.L.OK
  lines : e.lines.OK
  turn : (Ledger.turn e.L b.da).OK
  book {E : Type} {E₀ : ℕ → Type} [Model E E₀] [NormedAddCommGroup E] [NormedSpace 𝓡 E]
      [ModelVectorSpace E E₀] [FiniteDimensional 𝓡 E] : ReelBook b e E

class Recorder : Prop where
  record {I : Type} [Fintype I] [DecidableEq I] {J : ℕ}
      {b : Banner I J} {e : Emulsion} :
    e.OK b → Recording b e

end

/-!
## Algebra tactic for clearance regularity

`spool` proves `Good` or `Fresh` by reducing to the Loan `jets` calculus,
without separately proving periodicity or aperture conditions:
`spool [hf,hg]` to synthesize regularity from the indicated proofs at
the leaves.

We do this by testing on all sheets of a certain sort. To force tag
identities, we can even test along an experiment that *jumps* between
two points per the tag — the readings have to agree, just by continuity.
-/

variable [Scale]
variable {E : Type} {E₀ : ℕ → Type} [Model E E₀] [NormedAddCommGroup E] [NormedSpace 𝓡 E]

section

open Filter Topology

private theorem jump {Y : Type} (g : Y → E) (v w : Y) :
    MovingDomain.HasLineExtensionBound MovingDomain.solo
      (fun t => g (if t = 0 then v else w)) ↔ g v = g w := by
  constructor
  · rintro ⟨_, h⟩
    have r := h.reg_slit.continuousOn.continuousAt
      (MovingDomain.isOpen_slit.mem_nhds MovingDomain.zero_mem_slit)
    have t : Tendsto (fun t : 𝓡 => g (if t = 0 then v else w)) (𝓝[≠] 0) (𝓝 (g v)) := by
      simpa using r.tendsto.mono_left (nhdsWithin_le_nhds (s := {0}ᶜ))
    apply tendsto_nhds_unique_of_eventuallyEq t tendsto_const_nhds
    filter_upwards [self_mem_nhdsWithin] with t ht
    rw [ite_eq_right (show t ≠ 0 from ht)]
  · intro e
    have : (fun t : 𝓡 => g (if t = 0 then v else w)) = fun _ => g w := by
      ext
      split
      · exact e
      · rfl
    rw [this]
    exact (LineExtensionBound.const ..).filed

end

/-- Family of field regularity conditions, across all outputs. -/
abbrev ReelClass (I A : Type) :=
  ∀ {F : Type} {F₀ : ℕ → Type} [Model F F₀] [NormedAddCommGroup F] [NormedSpace 𝓡 F],
    (Yaw I → A → F) → Prop

/-- Every trial (sheet of sample inputs) that takes `P`-regular fields
to filed readings also takes this field to a filed reading. -/
abbrev Tested {I A : Type} (P : ReelClass I A) (f : Yaw I → A → E) :=
  ∀ {X : Type} {X₀ : ℕ → Type} [Model X X₀] [NormedAddCommGroup X] [NormedSpace 𝓡 X]
    (S : MovingDomain.Sheet X) (σ : X → Yaw I) (x : X → A),
    (∀ {F : Type} {F₀ : ℕ → Type} [Model F F₀] [NormedAddCommGroup F] [NormedSpace 𝓡 F]
      {g : Yaw I → A → F}, P g → MovingDomain.HasLineExtensionBound S (fun q => g (σ q) (x q))) →
    MovingDomain.HasLineExtensionBound S (fun q => f (σ q) (x q))

private theorem Tested.eq {I A : Type} {P : ReelClass I A} {f : Yaw I → A → E}
    (h : Tested P f) {x : A} {v w}
    (all : ∀ {F : Type} {F₀ : ℕ → Type} [Model F F₀] [NormedAddCommGroup F] [NormedSpace 𝓡 F]
      {g : Yaw I → A → F}, P g → g v x = g w x) :
    f v x = f w x := by
  apply (jump (f · x) _ _).mp
  apply h MovingDomain.solo _ (fun _ => x)
  intro _ _ _ _ _ g hg
  exact (jump (g · x) _ _).mpr (all hg)

variable {I : Type} [Fintype I] [DecidableEq I] {J : ℕ} {b : Banner I J}

theorem Good.test [Params] {W Z} {f : Field I E} (h : Tested (Good b W Z) f) :
    Good b W Z f :=
  ⟨.of_flick (fun _ hx _ _ a => h.eq fun hg => hg.tag.flick hx a),
    h _ (fun z => z.2 - b.theta z.1) Prod.fst (fun hg => hg.filed)⟩

theorem Fresh.test {L} {f : Reel I E} (h : Tested (Fresh b L) f) :
    Fresh b L f :=
  ⟨.of_flick (fun _ _ hx _ _ a => h.eq fun hg => hg.tag.flick hx a),
    h (Ledger.turn L b.da).sheet (fun p => p.2.2 - b.theta p.2.1) (fun p => (p.1, p.2.1))
      (fun hg => hg.filed)⟩

end PressureFeedback.VorticityClearance

end

public meta section
namespace PressureFeedback.VorticityClearance

open Lean

/-- Prove Good or Fresh via Loan `jets`. Each hint is a proof of Good or Fresh
at a subexpression; `fun i => ...` allowed. -/
macro &"spool" " [" hs:term,* "]" : tactic => do
  let read ← `(ident| to_sheet)
  let hints ← hs.getElems.mapM fun (h : Term) => do
    if let `(fun $binders* => $proof) := h then
      `(fun $binders* => MovingDomain.HasLineExtensionBound.loan ($read $proof))
    else
      `(MovingDomain.HasLineExtensionBound.loan ($read $h))
  `(tactic|
    ((with_reducible first | apply Good.test | apply Fresh.test)
     intro _ _ _ _ _ _ _ _ $read:ident
     apply MovingDomain.LineExtensionBound.filed
     jets only [$hints,*]))

end PressureFeedback.VorticityClearance

end

/-!
## Basic rules on P fields

Restriction, congruence, taking sections.
-/

@[expose] public noncomputable section
namespace PressureFeedback.VorticityClearance

open Analysis.AsymptoticField MovingDomain NonlinearStack Set
open scoped FastCol Matrix Matrix.Norms.Elementwise

section
variable [Scale]
variable {I : Type} {J : ℕ} {E : Type}

section

variable (b : Banner I J)

theorem slice_seat (σ) (f : Field I E) : b.slice σ (seat b f) = f σ := by
  funext x
  simp [Banner.slice, seat]

theorem seat_slice (f : Banner.Z I → E) : seat b (fun σ => b.slice σ f) = f := by
  funext z
  simp [seat, Banner.slice]

theorem sect_roll (σ) (f : Reel I E) : b.sect σ (roll b f) = f σ := by
  funext p
  simp [Banner.sect, sample, roll]

theorem roll_sect (f : SymbolAlgebra.Pt I → E) : roll b (fun σ => b.sect σ f) = f := by
  funext p
  simp [roll, Banner.sect, sample]

end

variable [Fintype I] [DecidableEq I] {b : Banner I J}
variable {E₀ : ℕ → Type} [Model E E₀] [NormedAddCommGroup E] [NormedSpace 𝓡 E]

namespace Good

variable [Params] {W W' : Set AsymptoticVector3} {Z Z' : ℝ} {f g : Field I E}

theorem congr (h : Good b W Z f) (eq : ∀ σ, EqOn (g σ) (f σ) W) : Good b W Z g :=
  ⟨h.tag.congr (fun _ hz => eq _ hz.1), h.filed.congr (fun _ hz => eq _ hz.1)⟩

theorem mono (h : Good b W Z f) (hw : W' ⊆ W) (hz : 0 < Z) (hle : Z ≤ Z') :
    Good b W' Z' f := by
  refine ⟨h.tag.mono hw, h.filed.restrict ⟨fun _ hz => ⟨hw hz.1, hz.2⟩, ?_⟩⟩
  rintro _ _ _ ⟨⟨h₁, h₂⟩, h₃⟩
  exact ⟨⟨h₁, h₂.trans_le (inv_anti₀ hz hle)⟩, h₃⟩

theorem bound (h : Good b W Z f) : ∃ A, 0 ≤ A ∧ ∀ σ, ∀ x ∈ W, ‖f σ x‖ ≤ A := by
  obtain ⟨A, hA⟩ := h.filed
  refine ⟨A, hA.nonneg, fun σ x hx => ?_⟩
  rw [← slice_seat b σ f]
  exact hA.bound ⟨hx, trivial⟩

theorem const (u : E) : Good b W Z (fun _ _ => u) := by spool []

variable [ModelVectorSpace E E₀]

theorem add (hf : Good b W Z f) (hg : Good b W Z g) :
    Good b W Z (fun σ x => f σ x + g σ x) := by
  spool [hf, hg]

theorem sub (hf : Good b W Z f) (hg : Good b W Z g) :
    Good b W Z (fun σ x => f σ x - g σ x) := by
  spool [hf, hg]

theorem const_smul (h : Good b W Z f) (c : 𝓡) : Good b W Z (fun σ x => c • f σ x) := by
  spool [h]

end Good

omit [DecidableEq I] in
theorem turn_sub {L M : MovingDomain.Ledger AsymptoticVector3}
    (hd : L.dom ⊆ M.dom)
    (hw : ∀ p ∈ L.dom, L.clock.width p.1 ⊆ M.clock.width p.1)
    (hp : ∀ p ∈ L.dom, Ledger.pet L p.1 ⊆ (Ledger.pet M) p.1) (da : I → 𝓡) :
    (Ledger.turn L da).sheet.Sub (Ledger.turn M da).sheet where
  dom _ h := hd h
  dir := by
    rintro p hm v (h | h)
    · exact .inl ⟨h.1, hw _ hm h.2⟩
    · refine .inr ⟨h.1, ?_⟩
      have e : v.2 ∈ (Ledger.pet (Ledger.turn L da)) p.1 := h.2
      obtain ⟨e₁, e₂⟩ := Ledger.mem_pet_turn.mp e
      show v.2 ∈ (Ledger.pet (Ledger.turn M da)) p.1
      exact Ledger.mem_pet_turn.mpr ⟨hp _ hm e₁, e₂⟩

namespace Fresh

variable {L M : MovingDomain.Ledger AsymptoticVector3} {f g : Reel I E}

theorem congr (h : Fresh b L f) (eq : ∀ σ, EqOn (g σ) (f σ) L.dom) : Fresh b L g :=
  ⟨h.tag.congr (fun _ hz => eq _ hz), h.filed.congr (fun _ hz => eq _ hz)⟩

theorem mono (h : Fresh b M f) (hd : L.dom ⊆ M.dom)
    (hw : ∀ p ∈ L.dom, L.clock.width p.1 ⊆ M.clock.width p.1)
    (hp : ∀ p ∈ L.dom, Ledger.pet L p.1 ⊆ (Ledger.pet M) p.1) :
    Fresh b L f :=
  ⟨h.tag.mono hd, h.filed.restrict (turn_sub hd hw hp _)⟩

theorem const (u : E) : Fresh b L (fun _ _ => u) := by spool []

variable [ModelVectorSpace E E₀]

theorem add (hf : Fresh b L f) (hg : Fresh b L g) :
    Fresh b L (fun σ x => f σ x + g σ x) := by
  spool [hf, hg]

theorem sub (hf : Fresh b L f) (hg : Fresh b L g) :
    Fresh b L (fun σ x => f σ x - g σ x) := by
  spool [hf, hg]

theorem const_smul (h : Fresh b L f) (c : 𝓡) : Fresh b L (fun σ x => c • f σ x) := by
  spool [h]

end Fresh

end

section
variable [Scale]

lemma frame_fresh {I : Type} [Fintype I] [DecidableEq I] {m : ℕ}
    {b : Banner I m} {L : MovingDomain.Ledger AsymptoticVector3} {f : Reel I AsymptoticVector3}
    (o : IsOpen L.dom) (hr : ∀ σ, RegularOn (f σ) L.dom)
    (hc : ∀ v, Fresh b L (fun σ => dirDerivWithin univ v (f σ))) :
    Fresh b L (fun σ => MovingDomain.frame (f σ)) := by
  have fr : Fresh b L (fun σ p => Matrix.of
    (fun i j => dirDerivWithin univ (0, asymptoticUnitVec j) (f σ) p i)) := by
    spool [fun j => hc (0, asymptoticUnitVec j)]
  exact fr.congr fun σ p hp => Matrix.ext (MovingDomain.frame_apply ((hr σ).regAt (o.mem_nhds hp)))

end

end PressureFeedback.VorticityClearance

/-! ## Static filing through the label/angle caps -/

namespace PressureFeedback.NonlinearStack.Banner

open Analysis.AsymptoticField MovingDomain Set
open scoped FastCol

variable [Scale] {I : Type} [Fintype I] {J : ℕ}

abbrev seatPlate (b : Banner I J) :=
  MovingDomain.plate b.S {z | ‖b.cap z‖ < 1}

theorem Nice.filed [DecidableEq I] {b : Banner I J}
    {f} (hn : b.Nice f) (h : b.OK) : MovingDomain.HasLineExtensionBound b.seatPlate f := by
  obtain ⟨x, hx⟩ := h.ne
  obtain ⟨C, hj⟩ := hn.jet
  have ok : b.seatPlate.OK :=
    MovingDomain.plate_ok_cap b.cap_linear fun _ hz _
      hv => ⟨h.w_add hz.1 (max_lt_iff.mp hv).1, trivial⟩
  exact ⟨C, MovingDomain.lineExtensionBound_plate_of_cjet ok (MovingDomain.cap_dilates b.cap_linear)
    (hj (x, 0) ⟨hx, trivial⟩).nonneg hn.reg
    (fun _ hz => (hj _ hz).mono_set fun v hv => show ‖b.cap v‖ ≤ 1 from le_of_lt hv)⟩

omit [Fintype I] in
lemma TagSlice.of_approx [DecidableEq I] {b : Banner I J} {E : Type}
    [NormedAddCommGroup E] [IsUltrametricDist E] {W} {f : Z I → E}
    (h : ∀ ε : ℝ, 0 < ε → ∃ g, b.TagSlice W g ∧ ∀ z ∈ W ×ˢ univ, ‖f z - g z‖ ≤ ε) :
    b.TagSlice W f := by
  refine .of_flick fun x hx θ τ a => sub_eq_zero.mp (norm_le_zero_iff.mp ?_)
  refine le_of_forall_gt_imp_ge_of_dense fun ε he => ?_
  obtain ⟨g, hg, p⟩ := h ε he
  refine um_trans' (p _ ⟨hx, trivial⟩) ?_
  rw [hg.flick hx a]
  exact p _ ⟨hx, trivial⟩

end PressureFeedback.NonlinearStack.Banner

/-!
## Temporal tests on reels

* The temporal price is identical before or after setting any offset,
  when taking the worst over angles or offsets.
* Therefore it improves the price of a fresh reel.
* Uniform limits remain fresh if these prices are bounded.
-/

namespace PressureFeedback.VorticityClearance

open Analysis.AsymptoticField MovingDomain NonlinearStack Set
open scoped FastCol

variable [Scale] {E : Type} {E₀ : ℕ → Type} [Model E E₀]
  [NormedAddCommGroup E] [NormedSpace 𝓡 E]
variable {A : ℝ}

variable {I : Type} [Fintype I] {J : ℕ}
variable {b : Banner I J} {L : MovingDomain.Ledger AsymptoticVector3} {f : Reel I E}

omit [Fintype I] in
theorem timely_roll_iff :
    MovingDomain.Timely (Ledger.turn L b.da) (roll b f) A ↔ ∀ σ, MovingDomain.Timely L (f σ) A := by
  refine ⟨?_, fun h p hp => h (p.2.2 - b.theta p.2.1) _ hp⟩
  intro h σ p hp
  rw [← sect_roll b σ f]
  exact h (p.1, p.2, b.theta p.2 + σ) hp

theorem timely_of_lineExtensionBound_roll
    (hf : MovingDomain.LineExtensionBound (Ledger.turn L b.da) (roll b f) A)
    (h : (Ledger.turn L b.da).OK) :
    ∀ σ, MovingDomain.Timely L (f σ) A :=
  timely_roll_iff.mp (hf.timely h)

namespace Fresh

variable [DecidableEq I]

theorem bound (hf : Fresh b L f) (h : (Ledger.turn L b.da).OK) :
    ∃ A, 0 ≤ A ∧ ∀ σ, MovingDomain.Timely L (f σ) A := by
  obtain ⟨A, ha⟩ := hf.filed
  exact ⟨A, ha.nonneg, timely_of_lineExtensionBound_roll ha h⟩

variable [ModelVectorSpace E E₀] [FiniteDimensional 𝓡 E]

theorem improve (hf : Fresh b L f) (h : (Ledger.turn L b.da).OK)
    (ha : 0 ≤ A) (ht : ∀ σ, MovingDomain.Timely L (f σ) A) :
    MovingDomain.LineExtensionBound (Ledger.turn L b.da) (roll b f) A :=
  hf.filed.improve h ha (timely_roll_iff.mpr ht)

/-- Uniform closure under bounded temporal prices. -/
theorem of_approx (h : (Ledger.turn L b.da).OK)
    (ha : ∀ ε : ℝ, 0 < ε → ∃ g, Fresh b L g ∧
      (∀ σ, MovingDomain.Timely L (g σ) A) ∧ ∀ σ, ∀ p ∈ L.dom, ‖f σ p - g σ p‖ ≤ ε) :
    Fresh b L f where
  tag := by
    have : IsUltrametricDist E := ModelVectorSpace.ultraDist
    refine Banner.tag_iff_each.mpr fun t => .of_approx fun ε he => ?_
    obtain ⟨g, hg, -, hp⟩ := ha ε he
    exact ⟨_, Banner.tag_iff_each.mp hg.tag t, fun _ hz => hp _ _ hz.1⟩
  filed := by
    refine ⟨max A 0, LineExtensionBound.of_approx (fun ε he => ?_)⟩
    obtain ⟨g, hg, ht, he'⟩ := ha ε he
    refine ⟨roll b g, (hg.improve h (le_max_right A 0) ?_).mono
      (le_add_of_nonneg_right he.le), fun _ hp => he' _ _ hp⟩
    exact fun σ p hp w hw => (ht σ p hp w hw).mono (le_max_left ..)

end Fresh

end PressureFeedback.VorticityClearance

end

end OAI.MathematicalPhysics.NavierStokes
