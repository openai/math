module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.BLogicAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.BRawTheory
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.DSL.Core
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.BTune
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.Tape

/-!
# Using a WKB system in station solves

See ADS D. Here: interface for the vacuum equations.

The *studio* has a clock stack (WKB tiers), the ops that eliminate them,
and a whole system of pulses. It takes a slow metric and a pulse program,
returns a metric on all clocks (restored waves), an effective equation on
spacetime, and approximations of the latter that discard higher powers of
program appearances. The results have to

* meet prices;
* preserve qualitative information ("tape"): qualitative frequency,
  width, support criteria;
* be compatible with many calls (e.g., inserting a ghost shift in the input).

The studio is abstract, and all certification hypotheses will be separate
predicates. Here we focus on a *fixed* studio, including the same tier
layout throughout.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D

set_option autoImplicit false

@[expose] public section
noncomputable section

section
open ZoomCalc
open scoped Classical ComplexConjugate

variable [Zoom]
variable {σ β ρ : Type}

/-- Passive skies (rotation coordinates 0,1; extra phase 2). -/
abbrev Sky := Fin 3 → K

/-- Affine use of spectators. -/
def Mild [Finite ρ] (π : β × (ρ → K) → Sky) : Prop :=
  ∀ b i, ∃ c : K, ∃ v : ρ → K, Price 0 v ∧
    ∀ t, π (b,t) i = c + ∑ j ∈ MI.letters ρ, t j * v j

set_option genSizeOf false in
set_option genInjectivity false in
/-- A WKB studio.

All solves are in formal series, up to total degree `cap`. The studio has
a fixed part of the grading alphabet (`Stamp`); an extra user alphabet
is allowed. The *wave stamps* can occur owing to the launched pulses,
even without program (`txn` designates a subset of them);
*marker stamps* are for appearances of the program.

The program is an array of spacetime fields (`Slot → K4 → KC`).
The WKB solver is `loom`, with through-wave data given by the program
via `seed`.

Width `room` is for spacetime data, `w` for the whole solver.
`fee` is a price reserve, `cost` a price schedule for the waves.
`air` is the basis of the qualitative information; it only involves
spacetime fields, not WKB profiles.
-/
structure Studio where
  tune : Tune
  Λ : KC
  cap : ℕ
  room : ℝ
  w : ℝ
  fee : ℝ
  Stamp : Type
  [finiteStamp : Finite Stamp]
  flipStamp : Stamp → Stamp
  wave : Set Stamp
  cost : Stamp → ℝ
  txn : Set Stamp
  Slot : Type
  [finiteSlot : Finite Slot]
  flipSlot : Slot → Slot
  stamp : Slot → Stamp
  air : Track Sky
  venue : Sky → MF
  loom : Sky → Logic.Loom tune.key
  seed {σ : Type} [Finite σ] : Sky → (Slot → K4 → KC) → Logic.Threads (σ ⊕ Stamp) tune.key

attribute [instance] Studio.finiteStamp Studio.finiteSlot

namespace Studio

variable (s : Studio)

/-! ## Grading -/

abbrev Tag (σ : Type) := σ ⊕ s.Stamp
abbrev Program := s.Slot → K4 → KC

def Silent : Prop := IsEmpty s.Slot

def flipTag : s.Tag σ → s.Tag σ :=
  Sum.map id s.flipStamp

def flip (d : MI (s.Tag σ)) : MI (s.Tag σ) :=
  fun i => d (s.flipTag i)

def marker : Set s.Stamp := Set.range s.stamp

section

variable [Finite σ]

def count (A : Set s.Stamp) : MI (s.Tag σ) → ℕ :=
  MI.weight (Sum.elim (fun _ => 0) (fun i => if i ∈ A then 1 else 0))

def Keep (d : MI (s.Tag σ)) : Prop := s.count s.marker d ≤ 1

/-- Degree domain for actual calculations. -/
def domain (σ : Type) [Finite σ] : Set (MI (s.Tag σ)) := {d | d.size ≤ s.cap}

/-- Degree domain for sharp calculations. -/
def thin (σ : Type) [Finite σ] : Set (MI (s.Tag σ)) :=
  {d | d.size ≤ s.cap ∧ s.Keep d}

end

/-! ## Call

The metric input has the **full** grading (e.g., a marker stamp
can also appear via the metric). For evaluation on just an
ordinary metric, see `single`.
-/

structure Take (σ : Type) where
  sky : Sky
  g : Series (s.Tag σ) MF
  f : s.Program

namespace Take

variable {s} (t : s.Take σ)

def loom : Logic.Loom s.tune.key := s.loom t.sky

/-- Input metric, in meter format (clock-independent). -/
def meter : Logic.Meter (s.Tag σ) s.tune.key :=
  ⟨fun d => inert (t.g d)⟩

variable [Finite σ]

def seed : Logic.Threads (s.Tag σ) s.tune.key :=
  s.seed t.sky t.f

/-- Wave solves. -/
def y : Logic.Threads (s.Tag σ) s.tune.key :=
  t.loom.solve t.meter t.seed

/-- Restored metric. -/
def h : Logic.Meter (s.Tag σ) s.tune.key :=
  t.loom.fabric t.meter t.seed

/-- Density of the restored metric. -/
def dens : Logic.Meter (s.Tag σ) s.tune.key :=
  Logic.dens s.Λ t.h

def corrGM : Logic.Meter (s.Tag σ) s.tune.key :=
  t.loom.corr t.meter t.seed

/-- Effective density. -/
def eff : Series (s.Tag σ) MF :=
  ⟨fun d => freeze (Clocks.before Set.univ (t.dens d)) 0⟩

/-- The bare Einstein density. -/
def bare : Series (s.Tag σ) MF :=
  ⟨fun d => freeze (Logic.dens s.Λ t.meter d) 0⟩

/-- The strictly causal correction; on the qualified domain, we have
`eff = bare + corr`. -/
def corr : Series (s.Tag σ) MF :=
  ⟨fun d => freeze (t.corrGM d) 0⟩

/-- Surrogate correction; keep only marker count ≤1. -/
def bill : Series (s.Tag σ) MF :=
  ⟨fun d => if s.Keep d then t.corr d else 0⟩

/-- Evaluated metric. -/
def g0 : MF := t.g.eval s.cap

/-- Evaluated effective density. -/
def F : MF := t.eff.eval s.cap

/-- With the surrogate correction. -/
def F1 : MF := (t.bare + t.bill).eval s.cap

/-- Evaluation after restoration. -/
def E : GM s.tune.key := t.dens.eval s.cap

/-- Recovery property on a patch. If the effective density is small,
so is the restored density. Plus an improved Bianchi estimate.
This property will need more than just working WKB solves. -/
def Rec (U : Set K4) (hi gain : ℝ) : Prop :=
  ∀ p, Raw.PriceOn U p t.F →
    Raw.PriceOn U (min hi (p + gain)) (Raw.div t.g0 t.F) ∧ Raw.Above U (min p hi) t.E

end Take

/-- Ordinary call; background plus input deviation in one user tag. -/
def single (a : Sky) (g : MF) (f : s.Program) : s.Take Unit :=
  ⟨a, Series.single 0 (s.venue a) +
    Series.single (MI.basis (.inl ())) (g - s.venue a), f⟩

/-! ## Working studios -/

/-- Fixed studios satisfy this without any hypothesis on calls. -/
structure Specs : Prop where
  cap_pos : 0 < s.cap
  room_nonneg : 0 ≤ s.room
  w_pos : 0 < s.w
  room_le : s.room ≤ s.w
  fee_bound : 10000*s.w ≤ s.fee
  txn_wave : s.txn ⊆ s.wave
  not_wave (i : s.Slot) : s.stamp i ∉ s.wave
  flipStamp_twice : Function.Involutive s.flipStamp
  flipSlot_twice : Function.Involutive s.flipSlot
  flip_wave (i) : s.flipStamp i ∈ s.wave ↔ i ∈ s.wave
  flip_txn (i) : s.flipStamp i ∈ s.txn ↔ i ∈ s.txn
  cost_flipStamp (i) : s.cost (s.flipStamp i) = s.cost i
  stamp_flipSlot (i) : s.stamp (s.flipSlot i) = s.flipStamp (s.stamp i)
  loom_Λ (a) : (s.loom a).Λ = s.Λ
  price_Λ : Price (-s.w) s.Λ
  conj_Λ : conj s.Λ = s.Λ
  venue_background (a x) : Logic.Background s.w (s.venue a x)
  venue_real (a x i j) : conj (s.venue a x i j) = s.venue a x i j
  venue_uniform (a) : UniformZ s.room (s.venue a)
  venue_joint {β ρ : Type} [Finite ρ] {π : β × (ρ → K) → Sky} (h : Mild π) (b) :
    UniformZ s.room (fun z : Perch ρ => s.venue (π (b,z.1)) z.2)
  venue_cue (i j) : (fun a x => s.venue a x i j) ∈ s.air.cue
  det_cue : (fun a x => (s.venue a x).det⁻¹) ∈ s.air.cue
  vol_cue : (fun a x => KC.sqrt (-(s.venue a x).det)) ∈ s.air.cue

section

variable [Finite σ]

/-- Positive-degree price budget, before adding the reserve. -/
structure Budget (p : MI (s.Tag σ) → ℝ) : Prop where
  add {d e} : MI.size (d + e) ≤ s.cap → d ≠ 0 → e ≠ 0 →
    p (d + e) ≤ p d + p e
  wave {i} : i ∈ s.wave → p (MI.basis (.inr i)) + 2*s.fee ≤ s.cost i

def tariff (p : MI (s.Tag σ) → ℝ) : Logic.Tariff (s.Tag σ) where
  D := s.domain σ
  p d := p d + s.fee
  reserve := s.fee

/-- Positive-degree payments. -/
def Pays {R : Type} [Prices R] (p : MI (s.Tag σ) → ℝ) (extra : ℝ)
    (f : Series (s.Tag σ) R) : Prop :=
  ∀ ⦃d⦄, d.size ≤ s.cap → d ≠ 0 → Price (p d + s.fee + extra) (f d)

variable {X : Type}

/-- Symmetric matrix coefficients. -/
def Symm (f : Series (s.Tag σ) (X → KM)) : Prop :=
  ∀ ⦃d⦄, d.size ≤ s.cap → ∀ x, (f d x).IsSymm

/-- Conjugation pairing of matrix coefficients. -/
def Paired (f f' : Series (s.Tag σ) (X → KM)) : Prop :=
  ∀ ⦃d⦄, d.size ≤ s.cap → ∀ x i j, conj (f d x i j) = f' (s.flip d) x i j

def PairedProgram (f f' : s.Program) : Prop :=
  ∀ i x, conj (f i x) = f' (s.flipSlot i) x

namespace Take

variable {s} (t t' : s.Take σ) (p : MI (s.Tag σ) → ℝ)

/-- Qualification of inputs (no symmetry or reality required). -/
structure Fine : Prop where
  head : t.g 0 = s.venue t.sky
  g_uniform {d} : d.size ≤ s.cap → UniformZ s.room (t.g d)
  f_uniform (i) : UniformZ s.room (t.f i)
  g_bounded {d} : d.size ≤ s.cap → ∃ p, Price p (t.g d)
  f_bounded (i) : ∃ p, Price p (t.f i)

/-- Funding hypothesis. -/
structure Paid : Prop where
  budget : s.Budget p
  g {d} : d.size ≤ s.cap → d ≠ 0 → Price (p d + s.fee) (t.g d)
  f (i) : Price (p (MI.basis (.inr (s.stamp i))) + s.fee) (t.f i)

/-- Additional strength in the difference measured by a budget. -/
structure Shift (extra : ℝ) : Prop where
  sky : t.sky = t'.sky
  g : s.Pays p extra (t.g - t'.g)
  f (i) : Price (p (MI.basis (.inr (s.stamp i))) + s.fee + extra) (t.f i - t'.f i)

/-- Conjugate inputs (can have `t = t'`). -/
structure Pair : Prop where
  sky : t.sky = t'.sky
  g : s.Paired t.g t'.g
  f : s.PairedProgram t.f t'.f

structure SymmOut : Prop where
  y (a) : s.Symm (t.y a)
  h : s.Symm t.h
  dens : s.Symm t.dens
  eff : s.Symm t.eff
  bare : s.Symm t.bare
  corr : s.Symm t.corr

structure PairOut : Prop where
  y (a) : s.Paired (t.y a) (t'.y a)
  h : s.Paired t.h t'.h
  dens : s.Paired t.dens t'.dens
  eff : s.Paired t.eff t'.eff
  bare : s.Paired t.bare t'.bare
  corr : s.Paired t.corr t'.corr

end Take

end

/-! ## Scenes on tape

The tape refers to actual fields jointly analytic in spectators.
The WKB grammar lives between calls and tape. Importantly, it can be
chosen common to *all* qualified calls. Multiple-use and ghost
displacements will use this.
-/

abbrev Seat (β ρ : Type) := β × (ρ → K)

structure Scene (σ β ρ : Type) where
  run : Seat β ρ → s.Take σ

instance : CoeFun (s.Scene σ β ρ) (fun _ => Seat β ρ → s.Take σ) := ⟨Scene.run⟩

/-- Matrix entries on the tape. -/
def OnTape (P : Tape σ β ρ) (d : MI σ) (g : Seat β ρ → MF) : Prop :=
  ∀ i j, P d (fun b z => g (b,z.1) z.2 i j)

section

variable [Finite σ] [Finite ρ]

/-- Qualification of a tape, for the indicated sky map. No
width assumption on the tape itself is needed here. -/
structure Deck (π : Seat β ρ → Sky) (P : Tape (s.Tag σ) β ρ) : Prop where
  mild : Mild π
  sound : s.air.Sound π (s.domain σ) P
  wave {i} : i ∈ s.wave → P (MI.basis (.inr i)) 1

namespace Scene

variable {s} (r : s.Scene σ β ρ)

structure Fine : Prop where
  head (i) : (r i).g 0 = s.venue (r i).sky
  g_uniform {d} : d.size ≤ s.cap →
    ∀ b, UniformZ s.room (fun z : Perch ρ => (r (b,z.1)).g d z.2)
  f_uniform (j b) : UniformZ s.room (fun z : Perch ρ => (r (b,z.1)).f j z.2)
  g_bounded {d} : d.size ≤ s.cap → ∃ p, ∀ i, Price p ((r i).g d)
  f_bounded (j) : ∃ p, ∀ i, Price p ((r i).f j)

/-- Scene as inputs, paying the tape. -/
structure Script (π : Seat β ρ → Sky) (P : Tape (s.Tag σ) β ρ) : Prop where
  fine : r.Fine
  sky (i) : (r i).sky = π i
  g {d} : d.size ≤ s.cap → OnTape P d (fun i => (r i).g d)
  f (j) : P (MI.basis (.inr (s.stamp j))) (fun b z => (r (b,z.1)).f j z.2)

end Scene

end

abbrev Frame (σ β ρ : Type) := Logic.Frame (s.Tag σ) (Seat β ρ) s.tune.key

/-- Full WKB frame at a sky map, not trying to preserve any tape.
`joint` requires joint width even in spectators. -/
structure Session [Finite σ] [Finite ρ] (π : Seat β ρ → Sky) (F : s.Frame σ β ρ) : Prop where
  degrees : F.D = s.domain σ
  w : F.w = s.w
  joint {d f} : d ∈ F.D → F.G d f → ∀ b, UniformZ s.w (DSL.Sheet.gather f b)
  ready (r : s.Scene σ β ρ) : r.Fine → (∀ i, (r i).sky = π i) →
    Logic.Ready F (fun i => (r i).loom) (fun i => (r i).meter) (fun i => (r i).seed)

/-- Studio certification for actual calculations. -/
structure Works : Prop extends s.Specs where
  session (σ : Type) {β ρ : Type} [Finite σ] [Finite ρ] {π : Seat β ρ → Sky} :
    Mild π → ∃ F : s.Frame σ β ρ, s.Session π F
  seed_pays {σ : Type} [Finite σ] {t : s.Take σ} {p} :
    t.Fine → t.Paid p → ∀ a, s.Pays p s.w (t.seed a)
  seed_lip {σ : Type} [Finite σ] {t t' : s.Take σ} {p e} :
    t.Fine → t'.Fine → t.Paid p → t'.Paid p → t.Shift t' p e →
    ∀ a, s.Pays p (e + s.w) (t.seed a - t'.seed a)
  seed_no_wave {σ : Type} [Finite σ] {t : s.Take σ} {d} :
    t.Fine → d.size ≤ s.cap → s.count s.wave d = 0 → ∀ a, t.seed a d = 0
  seed_no_marker {σ : Type} [Finite σ] {t t' : s.Take σ} {d} :
    t.Fine → t'.Fine → t.sky = t'.sky → d.size ≤ s.cap → s.count s.marker d = 0 →
    ∀ a, t.seed a d = t'.seed a d
  seed_blank {σ : Type} [Finite σ] {t : s.Take σ} {d} :
    t.Fine → t.f = 0 → d.size ≤ s.cap → 0 < s.count s.marker d →
    ∀ a, t.seed a d = 0
  symm {σ : Type} [Finite σ] {t : s.Take σ} :
    t.Fine → s.Symm t.g → t.SymmOut
  pair {σ : Type} [Finite σ] {t t' : s.Take σ} :
    t.Fine → t'.Fine → t.Pair t' → t.PairOut t'

abbrev Grammar (σ β ρ : Type) := DSL.Grammar (s.Tag σ) β s.tune.key ρ

section

variable [Finite σ] [Finite ρ]

/-- Intermediary grammar recording solves up to a domain D.
In `lower` the clock mean lands on the tape; `unaltered` is the
special case where the sheet ignores the clocks. -/
structure Record (π : Seat β ρ → Sky) (P : Tape (s.Tag σ) β ρ)
    (D : Set (MI (s.Tag σ))) (G : s.Grammar σ β ρ) : Prop where
  sound : DSL.Sound D ∅ G
  master : Logic.Master D G.sliced s.w
  uniform {d f} : d ∈ D → G d f → ∀ b, UniformZ s.w (f b)
  lift {d f} : d ∈ D → P d f → (∀ b, UniformZ s.room (f b)) →
    G d (fun b p => f b p.2)
  lower {d f} : d ∈ D → G.sliced d f →
    P d (fun b z => Clocks.before Set.univ (f (b,z.1)) (0,z.2))
  unaltered {d} {f : Strip β ρ} :
    d ∈ D → G d (fun b p => f b p.2) → P d f
  meter {r : s.Scene σ β ρ} :
    r.Script π P → Logic.Fits D G.sliced (fun i => (r i).meter)
  y {r : s.Scene σ β ρ} {d} :
    r.Script π P → d ∈ D → ∀ a, Logic.OK G.sliced d (fun i => (r i).y a d)

end

/-- Footprint transfer at one degree.

When all the tape at that degree is insensitive at two seats over the
same sky at a point, the intermediary grammar is too. In applications,
the count bound will enable using an *unpaid* transmission through every
transaction packet to build this grammar. -/
def Holds (π : Seat β ρ → Sky) (P : Tape (s.Tag σ) β ρ) (d : MI (s.Tag σ))
    (G : s.Grammar σ β ρ) : Prop :=
  ∀ ⦃i j⦄, π i = π j → ∀ x,
    (∀ ⦃f⦄, P d f → f i.1 (i.2,x) = f j.1 (j.2,x)) →
    ∀ ⦃f⦄, G.sliced d f → ∀ θ, f i (θ,x) = f j (θ,x)

/-- Certification for thin calculations. -/
structure Recordable : Prop where
  thin {σ β ρ : Type} [Finite σ] [Finite ρ] {π} {P : Tape (s.Tag σ) β ρ} :
    s.Deck π P → ∃ G, s.Record π P (s.thin σ) G

/-- Stronger certification on small downsets (for a silent studio). -/
structure Frozen : Prop where
  box {σ β ρ : Type} [Finite σ] [Finite ρ] {π} {P : Tape (s.Tag σ) β ρ}
      {d : MI (s.Tag σ)} :
    s.Deck π P → d.size ≤ s.cap → s.count s.txn d ≤ 22 →
    ∃ G, s.Record π P {d' | d' ≤ d} G ∧ s.Holds π P d G

/-! ## Elementary grading -/

@[simp] theorem flip_zero : s.flip (0 : MI (s.Tag σ)) = 0 := rfl

@[simp] theorem flip_add (d e : MI (s.Tag σ)) :
    s.flip (d + e) = s.flip d + s.flip e := rfl

theorem flip_mono {d e : MI (s.Tag σ)} (h : d ≤ e) :
    s.flip d ≤ s.flip e :=
  fun i => h (s.flipTag i)

section

variable [Finite σ] (A : Set s.Stamp)

@[simp] theorem count_zero : s.count A (0 : MI (s.Tag σ)) = 0 := MI.weight_zero _

@[simp] theorem count_add (d e : MI (s.Tag σ)) :
    s.count A (d + e) = s.count A d + s.count A e :=
  MI.weight_add ..

@[simp] theorem count_basis_inl (i : σ) :
    s.count A (MI.basis (.inl i)) = 0 :=
  MI.weight_basis ..

theorem count_basis_inr (i : s.Stamp) :
    s.count (σ := σ) A (MI.basis (.inr i)) = if i ∈ A then 1 else 0 :=
  MI.weight_basis ..

theorem count_mono {d e : MI (s.Tag σ)} (h : d ≤ e) :
    s.count A d ≤ s.count A e := by
  exact (Nat.le_add_left _ (s.count A (e-d))).trans_eq
    (by rw [← count_add, tsub_add_cancel_of_le h])

theorem count_le_size (d : MI (s.Tag σ)) :
    s.count A d ≤ d.size := by
  induction d using MI.induction with
  | zero => rw [count_zero]; exact Nat.zero_le _
  | step d i ih =>
    rw [count_add, MI.size_add, MI.size_basis]
    apply Nat.add_le_add ih
    cases i with
    | inl => rw [count_basis_inl]; exact Nat.zero_le _
    | inr => rw [count_basis_inr]; split <;> decide

theorem count_pos {d : MI (s.Tag σ)} :
    0 < s.count A d ↔ ∃ i ∈ A, 0 < d (.inr i) := by
  constructor
  · contrapose!
    intro h
    rw [Nat.le_zero]
    apply Finset.sum_eq_zero
    intro i _
    cases i with
    | inl => exact smul_zero _
    | inr i =>
      by_cases hi : i ∈ A
      · rw [Nat.eq_zero_of_le_zero (h i hi), zero_smul]
      · simp only [Sum.elim_inr, ite_eq_right hi, smul_zero]
  · rintro ⟨i, hi, hd⟩
    have h := s.count_mono A (MI.basis_le_iff.mpr hd)
    rw [count_basis_inr, ite_eq_left hi] at h
    exact h

@[simp] theorem keep_zero : s.Keep (0 : MI (s.Tag σ)) :=
  (s.count_zero _).le.trans (Nat.zero_le _)

@[simp] theorem keep_basis (i : s.Tag σ) : s.Keep (MI.basis i) :=
  (s.count_le_size _ _).trans_eq (MI.size_basis i)

theorem down_domain : MI.Down (s.domain σ) := MI.down_size s.cap

variable {s}

theorem Keep.mono {d e : MI (s.Tag σ)} (h : s.Keep d) (he : e ≤ d) :
    s.Keep e :=
  (s.count_mono _ he).trans h

theorem down_thin (s : Studio) : MI.Down (s.thin σ) where
  zero := ⟨s.down_domain.zero, s.keep_zero⟩
  mem h he := ⟨s.down_domain.mem h.1 he, h.2.mono he⟩

end

namespace Specs

variable {s} (ws : s.Specs)
include ws

theorem flipTag_twice : Function.Involutive (s.flipTag (σ := σ)) := by
  rintro (i|i)
  · rfl
  · exact congrArg Sum.inr (ws.flipStamp_twice i)

theorem flip_twice : Function.Involutive (s.flip (σ := σ)) :=
  fun d => funext fun i => congrArg d (ws.flipTag_twice i)

theorem flip_basis (i : s.Tag σ) :
    s.flip (MI.basis i) = MI.basis (s.flipTag i) := by
  funext j
  simp only [flip, MI.basis_apply, ws.flipTag_twice.eq_iff]

theorem flip_marker (i : s.Stamp) :
    s.flipStamp i ∈ s.marker ↔ i ∈ s.marker := by
  constructor
  · rintro ⟨j, hj⟩
    exact ⟨s.flipSlot j, by rw [ws.stamp_flipSlot, hj, ws.flipStamp_twice]⟩
  · rintro ⟨j, rfl⟩
    exact ⟨s.flipSlot j, ws.stamp_flipSlot j⟩

variable [Finite σ]

theorem size_flip (d : MI (s.Tag σ)) : (s.flip d).size = d.size := by
  induction d using MI.induction with
  | zero => rw [flip_zero]
  | step d i ih => rw [flip_add, ws.flip_basis, MI.size_add, MI.size_add, ih, MI.size_basis,
      MI.size_basis]

theorem count_flip {A : Set s.Stamp} (hA : ∀ i, s.flipStamp i ∈ A ↔ i ∈ A)
    (d : MI (s.Tag σ)) :
    s.count A (s.flip d) = s.count A d := by
  induction d using MI.induction with
  | zero => rw [flip_zero]
  | step d i ih =>
    rw [flip_add, ws.flip_basis, count_add, count_add, ih]
    cases i with
    | inl => rfl
    | inr i =>
      simp only [flipTag, Sum.map_inr, count_basis_inr, hA]

theorem keep_flip (d : MI (s.Tag σ)) :
    s.Keep (s.flip d) ↔ s.Keep d := by
  unfold Keep
  rw [ws.count_flip ws.flip_marker]

end Specs

namespace Silent

variable {s} (hs : s.Silent)
include hs

theorem eq_zero (f : s.Program) : f = 0 := funext fun i => (hs.false i).elim

theorem marker : s.marker = ∅ :=
  Set.eq_empty_of_forall_notMem fun _ ⟨i, _⟩ => hs.false i

variable [Finite σ]

theorem count_marker (d : MI (s.Tag σ)) : s.count s.marker d = 0 :=
  Nat.eq_zero_of_not_pos (by simp [s.count_pos, hs.marker])

theorem keep (d : MI (s.Tag σ)) : s.Keep d :=
  (hs.count_marker d).le.trans (Nat.zero_le _)

theorem thin : s.thin σ = s.domain σ :=
  Set.ext fun d => ⟨And.left, fun h => ⟨h,hs.keep d⟩⟩

end Silent

/-! ## Unconditional identities and triangularity -/

namespace Take

variable {s} (t : s.Take σ)

theorem meter_apply (d : MI (s.Tag σ)) : t.meter d = inert (t.g d) := rfl

variable [Finite σ]

theorem h_stitch : t.h = Logic.stitch t.meter t.y := rfl

@[simp] theorem y_zero (a) : t.y a 0 = 0 := t.loom.solve_zero _ _ _

@[simp] theorem h_zero : t.h 0 = t.meter 0 := t.loom.fabric_zero ..

@[simp] theorem corrGM_zero : t.corrGM 0 = 0 := t.loom.corr_zero ..

theorem corr_apply (d) : t.corr d = freeze (t.corrGM d) 0 := rfl

@[simp] theorem corr_zero : t.corr 0 = 0 := by
  rw [corr_apply, corrGM_zero]
  rfl

theorem eff_apply (d) : t.eff d = freeze (Clocks.before Set.univ (t.dens d)) 0 := rfl

theorem bare_apply (d) : t.bare d = freeze (Logic.dens s.Λ t.meter d) 0 := rfl

theorem bill_keep {d} (hd : s.Keep d) : t.bill d = t.corr d := ite_eq_left hd

theorem bill_kill {d} (hd : ¬ s.Keep d) : t.bill d = 0 := ite_eq_right hd

@[simp] theorem bill_zero : t.bill 0 = 0 := (t.bill_keep s.keep_zero).trans t.corr_zero

theorem bill_silent (hs : s.Silent) : t.bill = t.corr :=
  Series.ext fun _ => t.bill_keep (hs.keep _)

variable {t} {t' : s.Take σ} {d : MI (s.Tag σ)}

theorem bare_congr (hg : ∀ e ≤ d, t.g e = t'.g e) : t.bare d = t'.bare d := by
  have hm : ∀ e ≤ d, t.meter e = t'.meter e := fun e he => congrArg inert (hg e he)
  rw [bare_apply, bare_apply, Logic.dens_causal _ hm]

section

variable (ha : t.sky = t'.sky) (hg : ∀ e < d, t.g e = t'.g e)
include ha hg

theorem y_congr (hs : ∀ e ≤ d, ∀ a, t.seed a e = t'.seed a e) (a) :
    t.y a d = t'.y a d := by
  rw [y, y, show t.loom = t'.loom from congrArg s.loom ha]
  exact t'.loom.solve_causal (fun e he => congrArg inert (hg e he)) hs a

theorem corr_congr (hs : ∀ e < d, ∀ a, t.seed a e = t'.seed a e) :
    t.corr d = t'.corr d := by
  have hm : ∀ e < d, t.meter e = t'.meter e := fun e he => congrArg inert (hg e he)
  rw [corr_apply, corr_apply, corrGM, corrGM, show t.loom = t'.loom from congrArg s.loom ha,
    t'.loom.corr_causal hm hs]

variable (hf : t.f = t'.f)
include hf

theorem y_causal (a) : t.y a d = t'.y a d :=
  y_congr ha hg (fun _ _ _ => by rw [seed, seed, ha, hf]) a

theorem corr_causal : t.corr d = t'.corr d :=
  corr_congr ha hg fun _ _ _ => by rw [seed, seed, ha, hf]

theorem bill_causal : t.bill d = t'.bill d := by
  by_cases h : s.Keep d
  · rw [bill_keep _ h, bill_keep _ h, corr_causal ha hg hf]
  · rw [bill_kill _ h, bill_kill _ h]

end

theorem h_congr (ha : t.sky = t'.sky) (hg : ∀ e ≤ d, t.g e = t'.g e)
    (hs : ∀ e ≤ d, ∀ a, t.seed a e = t'.seed a e) :
    t.h d = t'.h d := by
  rw [h_stitch, h_stitch]
  exact Logic.stitch_congr (congrArg inert (hg d le_rfl)) (y_congr ha (fun e he => hg e he.le) hs)

theorem eff_congr (ha : t.sky = t'.sky) (hg : ∀ e ≤ d, t.g e = t'.g e)
    (hs : ∀ e ≤ d, ∀ a, t.seed a e = t'.seed a e) :
    t.eff d = t'.eff d := by
  have hm : ∀ e ≤ d, t.h e = t'.h e :=
    fun _ he => h_congr ha (fun i hi => hg i (hi.trans he)) (fun i hi => hs i (hi.trans he))
  rw [eff_apply, eff_apply, dens, dens, Logic.dens_causal _ hm]

end Take

section

variable (a : Sky) (g : MF) (f : s.Program)

@[simp] theorem single_sky : (s.single a g f).sky = a := rfl

@[simp] theorem single_f : (s.single a g f).f = f := rfl

@[simp] theorem single_head : (s.single a g f).g 0 = s.venue a := by
  rw [single]
  simp only [Series.add_apply, Series.single_same, Series.single_ne (Ne.symm (MI.basis_ne_zero _)),
    add_zero]

@[simp] theorem single_entry :
    (s.single a g f).g (MI.basis (.inl ())) = g - s.venue a := by
  rw [single]
  simp only [Series.add_apply, Series.single_same, Series.single_ne (MI.basis_ne_zero _), zero_add]

theorem single_other {d} (hd : d ≠ 0) (he : d ≠ MI.basis (.inl ())) :
    (s.single a g f).g d = 0 := by
  rw [single]
  simp only [Series.add_apply, Series.single_ne hd, Series.single_ne he, add_zero]

theorem single_g0 (hc : 0 < s.cap) : (s.single a g f).g0 = g := by
  simp [single, Take.g0, Series.eval_single, show 1 ≤ s.cap from hc]

end

/-! ## Specializing the session -/

section

variable {A B C R S T : Type} [AddCommGroup A] [Sub B]
  [Prices A] [Prices B] [Arcs A] [Arcs B] [Arcs C]
  [Reps A R] [Reps B S] [Reps C T] {w : ℝ}

theorem uniform_inert {f : B → C} (h : UniformZ w f) : UniformZ w (inert (θ := A) f) where
  lifts := by
    obtain ⟨g, hg⟩ := h.lifts
    exact ⟨fun z => g z.2, fun _ _ _ hx => hg (Set.mem_univ _) hx.snd⟩
  hol z _ hf hd := h.hol z.2 hf.snd (fun _ ht => High.snd (hd ht))

theorem uniform_freeze [PriceGroup A] {f : A × B → C} (h : UniformZ w f) (a : A) :
    UniformZ w (freeze f a) where
  lifts := by
    obtain ⟨g, hg⟩ := h.lifts
    exact ⟨fun z => g (rep a, z), fun _ _ _ hx => hg (Set.mem_univ _) ((Reads.rep a).pair hx)⟩
  hol z _ hf hd := h.hol (a,z) ((Arc.const a).pair hf)
    (fun _ ht => high_prod_iff.mpr
      ⟨show High w (a-a) by rw [sub_self]; exact High.zero, hd ht⟩)

end

variable {s}

def Take.solo (t : s.Take σ) : s.Scene σ Unit Empty := ⟨fun _ => t⟩

section

variable [Finite σ]

theorem Scene.Fine.at_seat [Finite ρ] {r : s.Scene σ β ρ} (h : r.Fine) (i) :
    (r i).Fine where
  head := h.head i
  g_uniform hd := uniform_freeze (h.g_uniform hd i.1) i.2
  f_uniform j := uniform_freeze (h.f_uniform j i.1) i.2
  g_bounded hd := let ⟨p,hp⟩ := h.g_bounded hd; ⟨p,hp i⟩
  f_bounded j := let ⟨p,hp⟩ := h.f_bounded j; ⟨p,hp i⟩

theorem Take.Fine.solo {t : s.Take σ} (h : t.Fine) : t.solo.Fine where
  head _ := h.head
  g_uniform hd _ := uniform_inert (h.g_uniform hd)
  f_uniform j _ := uniform_inert (h.f_uniform j)
  g_bounded hd := let ⟨p,hp⟩ := h.g_bounded hd; ⟨p,fun _ => hp⟩
  f_bounded j := let ⟨p,hp⟩ := h.f_bounded j; ⟨p,fun _ => hp⟩

theorem Session.mem_iff [Finite ρ] {F : s.Frame σ β ρ} {π d} (h : s.Session π F) :
    d ∈ F.D ↔ d.size ≤ s.cap := by rw [h.degrees]; rfl

abbrev SoloFrame (s : Studio) (σ : Type) := s.Frame σ Unit Empty
abbrev SoloSession (s : Studio) (a : Sky) (F : s.SoloFrame σ) :=
  s.Session (fun _ => a) F

theorem Works.solo (ws : s.Works) (σ : Type) [Finite σ] (a : Sky) :
    ∃ F : s.SoloFrame σ, s.SoloSession a F := by
  apply ws.session σ
  intro _ i
  exact ⟨a i,0,Price.zero,fun _ => by simp⟩

theorem Session.ready_solo {t : s.Take σ} {F : s.SoloFrame σ}
    (h : s.SoloSession t.sky F) (ht : t.Fine) :
    Logic.Ready F (fun _ => t.loom) (fun _ => t.meter) (fun _ => t.seed) :=
  h.ready _ ht.solo (fun _ => rfl)

end

namespace Works

variable [Logic.Theory] [Finite σ] (ws : s.Works) {t : s.Take σ} (ht : t.Fine)
include ws ht

theorem eff_eq {d} (hd : d.size ≤ s.cap) :
    t.eff d = t.bare d + t.corr d := by
  obtain ⟨F,hF⟩ := ws.solo σ t.sky
  have h := (hF.ready_solo ht).correct.effective (hF.mem_iff.mpr hd) ((),0)
  change Clocks.before Set.univ (Logic.dens t.loom.Λ t.h d) =
    Logic.dens t.loom.Λ t.meter d + t.corrGM d at h
  rw [show t.loom.Λ = s.Λ from ws.loom_Λ _] at h
  rw [Take.eff_apply, Take.dens, h]
  rfl

theorem F_eq : t.F = (t.bare + t.corr).eval s.cap :=
  Finset.sum_congr rfl fun _ hd => ws.eff_eq ht (MI.mem_cap.mp hd)

theorem F1_sub : t.F1 - t.F = (t.bill - t.corr).eval s.cap := by
  rw [ws.F_eq ht, Take.F1, ← Series.eval_sub, add_sub_add_left_eq_sub]

theorem F1_silent (hs : s.Silent) : t.F1 = t.F := by
  rw [Take.F1, ws.F_eq ht, t.bill_silent hs]

end Works

/-- The evaluation-based effective field is exactly the mean
of the evaluation-based restored density. -/
theorem Take.F_mean [Finite σ] (t : s.Take σ) :
    t.F = freeze (Clocks.before Set.univ t.E) 0 := by
  funext x
  rw [F, E, Series.eval, Series.eval, Clocks.before_sum]
  simp only [freeze, Finset.sum_apply, eff_apply]

/-! ## Tape payoffs -/

section

variable [Finite σ] [Finite ρ]
  {π : Seat β ρ → Sky}
  {P : Tape (s.Tag σ) β ρ} {D : Set (MI (s.Tag σ))} {G : s.Grammar σ β ρ}

namespace Record
omit [Finite ρ]

variable (R : s.Record π P D G) {r : s.Scene σ β ρ}
include R

theorem lower_ok {d f} (hd : d ∈ D) (hf : Logic.OK G.sliced d f) :
    OnTape P d (fun i => freeze (Clocks.before Set.univ (f i)) 0) := by
  intro j k
  simp only [freeze, Clocks.before_apply_apply]
  exact R.lower hd (hf j k)

theorem const (z : KC) : G.sliced 0 (fun _ _ => z) :=
  R.sound.toAlg.coeffs.const z

variable (hr : r.Script π P)
include hr

theorem h : Logic.Fits D G.sliced (fun i => (r i).h) := by
  refine (R.meter hr).extend (fun _ => Take.h_zero _) ?_
  intro d hd
  let := Fintype.ofFinite s.tune.Note
  have e : (fun i => (r i).h d) =
      (fun i => (r i).meter d) + ∑ a, fun i => (r i).y a d := by
    funext i
    rw [Take.h_stitch, Logic.stitch_apply, Pi.add_apply, Finset.sum_apply]
  rw [e]
  exact R.master.ok_add hd ((R.meter hr).ok hd)
    (R.master.ok_sum hd (fun a _ => R.y hr hd a))

variable {d : MI (s.Tag σ)}

theorem dens (hd : d ∈ D) : Logic.OK G.sliced d (fun i => (r i).dens d) :=
  R.master.ok_dens (fun _ => s.Λ) (R.const _) (R.h hr) hd

theorem eff (hd : d ∈ D) : OnTape P d (fun i => (r i).eff d) :=
  R.lower_ok hd (R.dens hr hd)

theorem bare (hd : d ∈ D) : OnTape P d (fun i => (r i).bare d) := by
  have e : ∀ i, Clocks.before Set.univ (Logic.dens s.Λ (r i).meter d) =
      Logic.dens s.Λ (r i).meter d :=
    fun _ => (Logic.dens_free s.Λ (fun _ _ => Clocks.free_inert _)).before_eq
  have low := R.lower_ok hd
    (R.master.ok_dens (fun _ => s.Λ) (R.const _) (R.meter hr) hd)
  simp only [e] at low
  exact low

theorem corr (ws : s.Specs) (hd : d ∈ D) : OnTape P d (fun i => (r i).corr d) := by
  have cq := R.master.ok_sub hd
    (R.master.ok_quad (fun _ => s.Λ) (R.const _) (R.h hr) hd)
    (R.master.ok_quad (fun _ => s.Λ) (R.const _) (R.meter hr) hd)
  have low := R.lower_ok hd cq
  simp only [Pi.sub_apply, Clocks.before_sub] at low
  have e (i) : (r i).loom.Λ = s.Λ := ws.loom_Λ _
  simp only [Take.corr_apply, Take.corrGM, Logic.Loom.corr_apply, e]
  exact low

end Record

namespace Recordable

variable (R : s.Recordable) (deck : s.Deck π P)
  {r : s.Scene σ β ρ} (hr : r.Script π P) {d : MI (s.Tag σ)}
include R deck hr

theorem eff (hd : d ∈ s.thin σ) : OnTape P d (fun i => (r i).eff d) :=
  let ⟨_,G⟩ := R.thin deck; G.eff hr hd

theorem corr (ws : s.Specs) (hd : d ∈ s.thin σ) : OnTape P d (fun i => (r i).corr d) :=
  let ⟨_,G⟩ := R.thin deck; G.corr hr ws hd

theorem bill (ws : s.Specs) (hd : d.size ≤ s.cap) : OnTape P d (fun i => (r i).bill d) := by
  by_cases hk : s.Keep d
  · simp only [Take.bill_keep _ hk]
    exact R.corr deck hr ws ⟨hd,hk⟩
  · simp only [Take.bill_kill _ hk]
    exact fun _ _ => (deck.sound.stable (show d ∈ s.domain σ from hd)).zero

end Recordable
end

/-! ## Price payoffs -/

section

variable [Finite σ]

namespace Take

variable (t t' : s.Take σ) (p : MI (s.Tag σ) → ℝ)

/-- Positive price payoffs for a call. -/
structure Payoff : Prop where
  y (a) : s.Pays p 0 (t.y a)
  h : s.Pays p 0 t.h
  dens : s.Pays p (-(500*s.w)) t.dens
  corr : s.Pays p (s.fee - 500*s.w) t.corr
  bill : s.Pays p (s.fee - 500*s.w) t.bill

/-- Payoffs for an increment. -/
structure Diff (e : ℝ) : Prop where
  y (a) : s.Pays p e (t.y a - t'.y a)
  h : s.Pays p e (t.h - t'.h)
  dens : s.Pays p (e - 500*s.w) (t.dens - t'.dens)
  corr : s.Pays p (s.fee - 500*s.w + e) (t.corr - t'.corr)
  bill : s.Pays p (s.fee - 500*s.w + e) (t.bill - t'.bill)

end Take

theorem Budget.valid {p : MI (s.Tag σ) → ℝ} (b : s.Budget p) (ws : s.Specs) :
    (s.tariff p).Valid s.w where
  down := s.down_domain
  add he hd hm := by
    dsimp only [tariff]
    calc
      _ ≤ _ := add_le_add_left (add_le_add_left (b.add he hd hm) _) _
      _ = _ := by ac_rfl
  width := ws.w_pos
  bound := ws.fee_bound

variable {t t' : s.Take σ} {p : MI (s.Tag σ) → ℝ} {e : ℝ}

theorem Take.pays_bill (hc : s.Pays p e t.corr) : s.Pays p e t.bill := by
  intro d hd hne
  by_cases hk : s.Keep d
  · rw [bill_keep _ hk]; exact hc hd hne
  rw [bill_kill _ hk]; exact Price.zero

theorem Take.pays_bill_sub (hc : s.Pays p e (t.corr - t'.corr)) :
    s.Pays p e (t.bill - t'.bill) := by
  intro d hd hne
  rw [Series.sub_apply]
  by_cases hk : s.Keep d
  · rw [bill_keep _ hk, bill_keep _ hk]; exact hc hd hne
  rw [bill_kill _ hk, bill_kill _ hk, sub_self]; exact Price.zero

/-- Funding a seat in a full session; only the parameters and
engine qualifications are required. -/
theorem Works.funds (ws : s.Works) (ht : t.Fine) (pay : t.Paid p)
    {F : s.Frame σ β ρ}
    (degrees : F.D = s.domain σ) (w : F.w = s.w)
    {L} (eng : Logic.Works F L) (i) :
    Logic.Funds F i (s.tariff p) t.meter t.seed where
  valid := w.symm ▸ pay.budget.valid ws.toSpecs
  sub := degrees.ge
  paid _ hd hne := by
    rw [add_zero]
    exact fun z => (pay.g hd hne).apply z.2
  weighed _ hd hne a := by
    apply (eng.contracts i a).of_pay
    rw [add_zero, w]
    exact ws.seed_pays ht pay a hd hne

namespace Works

variable [Logic.Theory] (ws : s.Works)
include ws

theorem payoff (ht : t.Fine) (pay : t.Paid p) : t.Payoff p := by
  obtain ⟨_,sess⟩ := ws.solo σ t.sky
  have ready := sess.ready_solo ht
  have res := ready.correct.bound (ws.funds ht pay sess.degrees sess.w ready.works ((),0))
  have hc := res.corr
  rw [sess.w] at hc
  have low : s.Pays p (s.fee - 500*s.w) t.corr :=
    fun _ hd hne x => (hc hd hne).apply (0,x)
  exact {
    y := res.solve
    h := res.fabric
    dens := by
      have low := res.dens
      rw [sess.w, show t.loom.Λ = s.Λ from ws.loom_Λ _] at low
      exact low
    corr := low
    bill := Take.pays_bill low }

theorem lip (ht : t.Fine) (ht' : t'.Fine) (pay : t.Paid p) (pay' : t'.Paid p)
    (shift : t.Shift t' p e) : t.Diff t' p e := by
  obtain ⟨F,sess⟩ := ws.solo σ t.sky
  have ready := sess.ready_solo ht
  have sess' : s.SoloSession t'.sky F := shift.sky ▸ sess
  have el : t'.loom = t.loom := congrArg s.loom shift.sky.symm
  have ready' := sess'.ready_solo ht'
  rw [el] at ready'
  have he : t.meter 0 = t'.meter 0 := by
    rw [Take.meter_apply, Take.meter_apply, ht.head, ht'.head, shift.sky]
  let i : Seat Unit Empty := ((),0)
  have hw : Logic.Weighed F i (s.tariff p) e (t.seed - t'.seed) := by
    intro d hd hne a
    apply (ready.works.contracts i a).of_pay
    rw [sess.w, add_assoc]
    exact ws.seed_lip ht ht' pay pay' shift a hd hne
  have res := ready.correct.lip ready'
    (ws.funds ht pay sess.degrees sess.w ready.works i)
    (ws.funds ht' pay' sess.degrees sess.w ready.works i)
    (by rw [he, sub_self]; exact Price.zero)
    (fun _ hd hne z => (shift.g hd hne).apply z.2)
    hw
  have hc := res.corr
  rw [sess.w] at hc
  have low : s.Pays p (s.fee - 500*s.w + e) (t.corr - t'.corr) := by
    intro d hd hne
    rw [Series.sub_apply, Take.corr_apply, Take.corr_apply, Take.corrGM, Take.corrGM, el]
    exact fun x => (hc hd hne).apply (0,x)
  exact {
    y := by
      intro a
      rw [Take.y, Take.y, el]
      exact res.solve a
    h := by rw [Take.h, Take.h, el]; exact res.fabric
    dens := by
      rw [Take.dens, Take.dens, Take.h, Take.h, el]
      have low := res.dens
      rw [sess.w, show t.loom.Λ = s.Λ from ws.loom_Λ _] at low
      exact low
    corr := low
    bill := Take.pays_bill_sub low }

end Works
end

/-! ## Width payoffs (coarse, not using tape) -/

section

variable [Finite σ]

/-- Width of the raw and effective fields. -/
structure Take.Upright (t : s.Take σ) : Prop where
  y {d} : d.size ≤ s.cap → ∀ a, UniformZ s.w (t.y a d)
  h {d} : d.size ≤ s.cap → UniformZ s.w (t.h d)
  dens {d} : d.size ≤ s.cap → UniformZ s.w (t.dens d)
  eff {d} : d.size ≤ s.cap → UniformZ s.w (t.eff d)
  corr {d} : d.size ≤ s.cap → UniformZ s.w (t.corr d)

variable [RawTheory] [Logic.Theory]

theorem Works.upright (ws : s.Works) {t : s.Take σ} (ht : t.Fine) : t.Upright := by
  obtain ⟨F,sess⟩ := ws.solo σ t.sky
  have ready := sess.ready_solo ht
  have trans {d : MI (s.Tag σ)} {f} (hd : d.size ≤ s.cap)
      (hf : d ∈ F.D → Logic.OK F.G d (fun _ => f)) :
      UniformZ s.w f :=
    let hd' := sess.mem_iff.mpr hd
    RawTheory.uniform_matrix.mpr fun i j =>
      sess.w ▸ ready.works.master.uniform hd' (hf hd' i j) ((),0)
  have dense {d} (hd : d.size ≤ s.cap) : UniformZ s.w (t.dens d) := by
    rw [Take.dens, ← show t.loom.Λ = s.Λ from ws.loom_Λ _]
    exact trans hd ready.correct.dens_ok
  exact {
    y := fun hd a => trans hd (fun h => (ready.correct.solve_ok.yok h a).ok)
    h := fun hd => trans hd ready.correct.fabric_ok
    dens := dense
    eff := fun hd => uniform_freeze (RawTheory.before (dense hd) _) _
    corr := fun hd => uniform_freeze (trans hd ready.correct.corr_ok) _ }

variable [Finite ρ]

def JointRaw (s : Studio) (f : Seat β ρ → GM s.tune.key) : Prop :=
  ∀ b, UniformZ s.w (fun z : DSL.Site s.tune.key ρ => f (b,z.2.1) (z.1,z.2.2))

def Joint (s : Studio) (f : Seat β ρ → MF) : Prop :=
  ∀ b, UniformZ s.w (fun z : Perch ρ => f (b,z.1) z.2)

structure Scene.Upright (r : s.Scene σ β ρ) : Prop where
  y {d} : d.size ≤ s.cap → ∀ a, s.JointRaw (fun i => (r i).y a d)
  h {d} : d.size ≤ s.cap → s.JointRaw (fun i => (r i).h d)
  dens {d} : d.size ≤ s.cap → s.JointRaw (fun i => (r i).dens d)
  eff {d} : d.size ≤ s.cap → s.Joint (fun i => (r i).eff d)
  corr {d} : d.size ≤ s.cap → s.Joint (fun i => (r i).corr d)

theorem Works.joint (ws : s.Works) {r : s.Scene σ β ρ} (hf : r.Fine)
    (hm : Mild (fun i => (r i).sky)) :
    r.Upright := by
  obtain ⟨F,sess⟩ := ws.session σ hm
  have ready := sess.ready _ hf (fun _ => rfl)
  have trans {d : MI (s.Tag σ)} {f} (hd : d.size ≤ s.cap)
      (hg : d ∈ F.D → Logic.OK F.G d f) :
      s.JointRaw f :=
    let hd' := sess.mem_iff.mpr hd
    fun b => RawTheory.uniform_matrix.mpr fun i j => sess.joint hd' (hg hd' i j) b
  have corr {d} (hd : d.size ≤ s.cap) : s.Joint (fun i => (r i).corr d) :=
    fun b => uniform_freeze (trans hd ready.correct.corr_ok b) _
  have eql : ∀ i, (r i).loom.Λ = s.Λ := fun i => ws.loom_Λ _
  exact {
    y := fun hd a => trans hd (fun h => (ready.correct.solve_ok.yok h a).ok)
    h := fun hd => trans hd ready.correct.fabric_ok
    dens := by
      intro d hd
      apply trans hd
      intro h
      have h' := ready.correct.dens_ok h
      simp only [eql] at h'
      exact h'
    corr := corr
    eff := by
      intro d hd
      have hb := trans hd (ready.works.master.ok_dens _ ready.works.lambda ready.ground.fits)
      simp only [eql] at hb
      have eb i := ws.eff_eq (hf.at_seat i) hd
      simp only [eb]
      exact fun b => RawTheory.add (uniform_freeze (hb b) _) (corr hd b) }

end

section

variable [RawTheory] [Finite σ] {t t' : s.Take σ} {p : MI (s.Tag σ) → ℝ} {e : ℝ}

theorem Take.Payoff.eff (res : t.Payoff p) (up : t.Upright) :
    s.Pays p (-(500*s.w)) t.eff :=
  fun _ hd hn x => (RawTheory.before_price (up.dens hd) (res.dens hd hn) _).apply (0,x)

theorem Take.Diff.eff (res : t.Diff t' p e) (up : t.Upright) (up' : t'.Upright) :
    s.Pays p (e - 500*s.w) (t.eff - t'.eff) := by
  intro d hd hn
  have h := RawTheory.before_price ((up.dens hd).sub (up'.dens hd)) (res.dens hd hn) Set.univ
  rw [Clocks.before_sub] at h
  exact fun x => h.apply (0,x)

end

/-! ## Symmetry and conjugation at evaluation -/

section

variable [Finite σ] {X : Type} {f f' g g' : Series (s.Tag σ) (X → KM)}

theorem Symm.add (hf : s.Symm f) (hg : s.Symm g) : s.Symm (f + g) :=
  fun _ hd x => (hf hd x).add (hg hd x)

theorem Symm.eval (hf : s.Symm f) (x) : (f.eval s.cap x).IsSymm := by
  rw [Series.eval, Finset.sum_apply]
  unfold Matrix.IsSymm
  rw [Matrix.transpose_sum]
  exact Finset.sum_congr rfl fun _ hd => hf (MI.mem_cap.mp hd) x

theorem Paired.add (hf : s.Paired f f') (hg : s.Paired g g') :
    s.Paired (f + g) (f' + g') :=
  fun _ hd x i j =>
    (map_add _ _ _).trans (congrArg₂ (· + ·) (hf hd x i j) (hg hd x i j))

theorem Paired.eval (hf : s.Paired f f') (ws : s.Specs) (x i j) :
    conj (f.eval s.cap x i j) = f'.eval s.cap x i j := by
  simp only [Series.eval, Finset.sum_apply, Matrix.sum_apply, map_sum]
  have hfwd (d : MI (s.Tag σ)) (hd : d ∈ MI.cap s.cap) : s.flip d ∈ MI.cap s.cap := by
    rw [MI.mem_cap, ws.size_flip]
    exact MI.mem_cap.mp hd
  exact Finset.sum_nbij' _ _ hfwd hfwd (fun d _ => ws.flip_twice d)
    (fun d _ => ws.flip_twice d) (fun _ hd => hf (MI.mem_cap.mp hd) x i j)

variable {t t' : s.Take σ}

theorem Take.SymmOut.bill (out : t.SymmOut) : s.Symm t.bill := by
  intro d hd
  by_cases h : s.Keep d
  · rw [bill_keep _ h]; exact out.corr hd
  rw [bill_kill _ h]
  exact fun _ => Matrix.isSymm_zero

theorem Take.PairOut.bill (out : t.PairOut t') (ws : s.Specs) :
    s.Paired t.bill t'.bill := by
  intro d hd
  by_cases h : s.Keep d
  · rw [bill_keep _ h, bill_keep _ ((ws.keep_flip _).mpr h)]
    exact out.corr hd
  · rw [bill_kill _ h, bill_kill _ ((ws.keep_flip _).not.mpr h)]
    exact fun _ _ _ => map_zero _

end

/-! ## Single-call helpers -/

section

variable {a : Sky} {g g' : MF} {f f' : s.Program}
variable {p : MI (s.Tag Unit) → ℝ}

theorem Specs.venue_price (ws : s.Specs) (a : Sky) : Price (-s.w) (s.venue a) :=
  fun x => (ws.venue_background a x).price

theorem Specs.fine_single [RawTheory] (ws : s.Specs)
    (gu : UniformZ s.room g) (gb : ∃ q, Price q g)
    (fu : ∀ i, UniformZ s.room (f i)) (fb : ∀ i, ∃ q, Price q (f i)) :
    (s.single a g f).Fine where
  head := s.single_head ..
  g_uniform {d} _ := by
    by_cases hd : d = 0
    · rw [hd, single_head]; exact ws.venue_uniform a
    by_cases he : d = MI.basis (.inl ())
    · rw [he, single_entry]; exact gu.sub (ws.venue_uniform a)
    rw [single_other _ _ _ _ hd he]
    exact RawTheory.of_const 0
  g_bounded {d} _ := by
    by_cases hd : d = 0
    · rw [hd, single_head]
      exact ⟨_, ws.venue_price a⟩
    by_cases he : d = MI.basis (.inl ())
    · rw [he, single_entry]
      obtain ⟨_,h⟩ := gb
      exact ⟨_, (h.mono (min_le_left _ _)).sub ((ws.venue_price a).mono (min_le_right _ _))⟩
    rw [single_other _ _ _ _ hd he]
    exact ⟨0, Price.zero⟩
  f_uniform := fu
  f_bounded := fb

theorem paid_single (b : s.Budget p)
    (hg : Price (p (MI.basis (.inl ())) + s.fee) (g - s.venue a))
    (hf : ∀ i, Price (p (MI.basis (.inr (s.stamp i))) + s.fee) (f i)) :
    (s.single a g f).Paid p where
  budget := b
  g {d} _ hd := by
    by_cases he : d = MI.basis (.inl ())
    · rw [he, single_entry]
      exact hg
    rw [single_other _ _ _ _ hd he]
    exact Price.zero
  f := hf

theorem shift_single {e : ℝ}
    (hg : Price (p (MI.basis (.inl ())) + s.fee + e) (g - g'))
    (hf : ∀ i, Price (p (MI.basis (.inr (s.stamp i))) + s.fee + e) (f i - f' i)) :
    (s.single a g f).Shift (s.single a g' f') p e where
  sky := rfl
  g := by
    intro d _ hd
    rw [Series.sub_apply]
    by_cases he : d = MI.basis (.inl ())
    · rw [he, single_entry, single_entry, sub_sub_sub_cancel_right]
      exact hg
    rw [single_other _ _ _ _ hd he, single_other _ _ _ _ hd he, sub_self]
    exact Price.zero
  f := hf

theorem Specs.symm_single (ws : s.Specs) (hg : ∀ x, (g x).IsSymm) :
    s.Symm (s.single a g f).g := by
  intro d _ x
  by_cases hd : d = 0
  · rw [hd, single_head]; exact (ws.venue_background a x).symmetric
  by_cases he : d = MI.basis (.inl ())
  · rw [he, single_entry]; exact (hg x).sub (ws.venue_background a x).symmetric
  rw [single_other _ _ _ _ hd he]
  exact Matrix.isSymm_zero

theorem Specs.pair_single (ws : s.Specs) (hg : ∀ x i j, conj (g x i j) = g' x i j)
    (hf : s.PairedProgram f f') :
    (s.single a g f).Pair (s.single a g' f') where
  sky := rfl
  g := by
    intro d _ x i j
    have flip : s.flip (MI.basis (.inl ())) = MI.basis (.inl ()) := ws.flip_basis _
    by_cases hd : d = 0
    · rw [hd, flip_zero, single_head, single_head]
      exact ws.venue_real ..
    by_cases he : d = MI.basis (.inl ())
    · rw [he, flip, single_entry, single_entry, Pi.sub_apply, Pi.sub_apply, Matrix.sub_apply,
        Matrix.sub_apply, map_sub, hg, ws.venue_real]
    have hd' : s.flip d ≠ 0 := ws.flip_twice.injective.ne hd
    have he' : s.flip d ≠ MI.basis (.inl ()) := by
      rw [← flip]
      exact ws.flip_twice.injective.ne he
    rw [single_other _ _ _ _ hd he, single_other _ _ _ _ hd' he']
    exact map_zero _
  f := hf

end

end Studio
end

section
namespace Studio

open ZoomCalc

/-! ## Premium for waves

Effective corrections (and waves) are family estimates: taking
the *difference* of two corrections also enjoys a premium from
the wave prices. We allow an extra single width-cost here.
-/

def Premium [Zoom] (s : Studio) {σ : Type} (p : MI (s.Tag σ) → ℝ) (v : ℝ) : Prop :=
  ∀ ⦃i⦄, i ∈ s.wave → p (MI.basis (.inr i)) + 2*s.fee + v ≤ s.cost i

class BonusTheory : Prop where
  no_wave [Zoom] {s : Studio} (ws : s.Works) {σ : Type} [Finite σ]
    {t : s.Take σ} (ht : t.Fine)
    {d} (hd : d.size ≤ s.cap) (hz : s.count s.wave d = 0) :
    (∀ a, t.y a d = 0) ∧ t.corr d = 0
  bonus [Zoom] {s : Studio} (ws : s.Works) {σ : Type} [Finite σ]
    {t : s.Take σ} (ht : t.Fine)
    {p v} (pay : t.Paid p) (hv : s.Premium p v) :
    (∀ a, s.Pays p v (t.y a)) ∧
    s.Pays p (s.fee - 500*s.w + v) t.corr
  bonus_lip [Zoom] {s : Studio} (ws : s.Works) {σ : Type} [Finite σ]
    {t t' : s.Take σ} (ht : t.Fine) (ht' : t'.Fine)
    {p e v} (pay : t.Paid p) (pay' : t'.Paid p)
    (shift : t.Shift t' p e) (hv : s.Premium p v) :
    (∀ a, s.Pays p (v + e - s.w) (t.y a - t'.y a)) ∧
    s.Pays p (s.fee - 500*s.w + v + e - s.w) (t.corr - t'.corr)

namespace Works
export BonusTheory (no_wave bonus bonus_lip)
end Works

end Studio
end

namespace Studio

open ZoomCalc

variable [Zoom] {s : Studio}

/-- A single-call bare term has no stamps: the input only has the user tag. -/
theorem Specs.bare_single [RawTheory] (ws : s.Specs)
    (A : Set s.Stamp) (a : Sky) (g : MF) (f : s.Program)
    {d : MI (s.Tag Unit)} (hd : 0 < s.count A d) :
    (s.single a g f).bare d = 0 := by
  classical
  let Blank : Logic.WebRule (s.Tag Unit) Unit s.tune.key :=
    fun u => ∀ n, 0 < s.count A n → u () n = 0
  have ne (n : MI (s.Tag Unit)) (h : 0 < s.count A n) : n ≠ 0 := by
    rintro rfl; exact h.ne (s.count_zero A).symm
  have coeff (u) : Blank (fun _ => Series.C u) :=
    fun n h => (Series.C_apply _ _).trans (ite_eq_right (ne n h))
  have web : Logic.Web Set.univ Blank := {
    zero := fun _ _ => rfl
    one := fun n h => (Series.one_apply n).trans (ite_eq_right (ne n h))
    half := coeff _
    add := fun hu hv n h => (Series.add_apply _ _ _).trans
      ((congrArg₂ (· + ·) (hu n h) (hv n h)).trans (add_zero _))
    neg := fun hu n h => (Series.neg_apply _ _).trans
      ((congrArg Neg.neg (hu n h)).trans neg_zero)
    mul := by
      intro u v hu hv n h
      rw [Pi.mul_apply, Series.mul_apply]
      apply Finset.sum_eq_zero
      intro k hk
      rw [← MI.mem_split.mp hk, count_add] at h
      rcases Nat.add_pos_iff_pos_or_pos.mp h with h | h
      · rw [hu _ h, zero_mul]
      rw [hv _ h, mul_zero]
    dx := by
      intro u hu i n h
      change dx i (u () n) = 0
      rw [hu n h]
      exact zero_of_price fun p => (sub_zero p) ▸
        RawTheory.dx_price (RawTheory.of_const 0) Price.zero i
    lim := by
      intro u v hu hv n h
      symm
      apply eq_of_price
      intro p
      obtain ⟨k,hk⟩ := (hv n trivial p).exists
      exact (hu k n h) ▸ hk.apply ()
  }
  have input : Logic.WebInput Blank (fun _ => (s.single a g f).meter) := {
    entries := by
      intro i j n h
      have ne' : n ≠ MI.basis (.inl ()) := by
        rintro rfl; exact h.ne (s.count_basis_inl A _).symm
      funext z
      rw [Logic.entry_apply, Take.meter_apply, single_other _ _ _ _ (ne _ h) ne']
      rfl
    det := coeff _
    vol := coeff _ }
  have nz (_ : Unit) (z) : ((s.single a g f).meter 0 z).det ≠ 0 := by
    rw [Take.meter_apply, single_head]
    have neg := (ws.venue_background a z.2).negative
    intro hz
    change (s.venue a z.2).det = 0 at hz
    rw [hz, KC.zero_re] at neg
    exact lt_irrefl _ neg
  funext x
  apply Matrix.ext; intro i j
  exact congrFun (web.dens_entries input nz (Λ := fun _ => s.Λ) (coeff _) i j d hd) (0,x)

end Studio

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D
