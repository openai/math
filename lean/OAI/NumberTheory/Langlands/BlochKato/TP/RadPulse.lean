module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Color
public import OAI.NumberTheory.Langlands.BlochKato.TP.Spectrum.Trunc
public import OAI.NumberTheory.Langlands.BlochKato.TP.Shape.Profiles
public import OAI.NumberTheory.Langlands.BlochKato.TP.Shape.Elementary

/-!
# Pulse groups and sensors

Colors in the through-one ring, modulo measurements in the quiet
(zero-frequency, no-cost) subring. Use `Color.of B.quiet`, `Color.map`, etc.

A regular shape gives sensors (subrings of controlled budget and depth)
and hence corresponding pulse subgroups. Membership means all cells
of one, equivalently every, representative label are in the given cone.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP

variable {R U : Type} [CommRing R] [AddCommGroup U] [Lattice U]
variable {S : Type} {B : Budget R U}

namespace Budget

/-- Quiet through-one elements. -/
def quiet (B : Budget R U) : Subring B.Trunc where
  carrier := {x | x.val ∈ B.box 0 ∧ ∀ a : ℝ, 0 < a → B.Below a x.val}
  zero_mem' := ⟨(B.box 0).zero_mem, fun _ _ => map_zero _⟩
  one_mem' := ⟨B.one_mem, fun _ ha => B.cut_one ha⟩
  add_mem' := by
    intro x y hx hy
    refine ⟨(B.box 0).add_mem hx.1 hy.1, fun a ha => ?_⟩
    rw [Spectrum.Below, Spectrum.Trunc.val_add, map_add, (hx.2 a ha).eq, (hy.2 a ha).eq]
  neg_mem' := by
    intro x hx
    refine ⟨(B.box 0).neg_mem hx.1, fun a ha => ?_⟩
    rw [Spectrum.Below, Spectrum.Trunc.val_neg, map_neg, (hx.2 a ha).eq]
  mul_mem' := by
    intro x y hx hy
    have h (a : ℝ) (ha : 0 < a) : B.Below a (x.val * y.val) := by
      simpa only [add_halves] using (hx.2 _ (half_pos ha)).mul (hy.2 _ (half_pos ha))
    change _ ∧ _
    rw [Spectrum.Trunc.val_mul, (h 1 one_pos).eq]
    exact ⟨by simpa only [add_zero] using B.mul_mem hx.1 hy.1, h⟩

theorem mem_quiet {x : B.Trunc} :
    x ∈ B.quiet ↔ x.val ∈ B.box 0 ∧ ∀ a : ℝ, 0 < a → B.Below a x.val :=
  Iff.rfl

/-- Label measurable in the quiet subring. -/
abbrev Quiet (B : Budget R U) {α : Type*} (x : Label B.Trunc α) : Prop :=
  Label.Meas B.quiet x

end Budget

/-- Pulse group of a budget. -/
abbrev Pulse (B : Budget R U) (G : Type*) [AddCommGroup G] := Color B.quiet G

variable [Module ℝ U] [AddCommGroup S] [Lattice S] [Module ℝ S]

namespace Shape

/-- Sensor subring. For regular shapes, no closure is needed. -/
def sensor (X : Shape B S) (a : U) (s : S) : Subring B.Trunc :=
  Subring.closure {x | x.val ∈ X.cone .unit a s}

/-- A label fits the sensor test. -/
def Fits (X : Shape B S) (a : U) (s : S) {α : Type*} (x : Label B.Trunc α) : Prop :=
  ∀ i, (Label.cell x i).val ∈ X.cone .unit a s

/-- Pulse subgroup at a given pole and depth. -/
def pulse (X : Shape B S) (G : Type*) [AddCommGroup G] (a : U) (s : S) :
    AddSubgroup (Pulse B G) :=
  Color.part B.quiet (X.sensor a s) G

end Shape

/-- Plain budget test on pulses. -/
abbrev Budget.pulse (B : Budget R U) (G : Type*) [AddCommGroup G] (a : U) :
    AddSubgroup (Pulse B G) :=
  (Shape.flat B ℝ).pulse G a 0

variable {X : Shape B S} {a b : U} {s t : S}
variable {G : Type*} [AddCommGroup G]

namespace Shape

variable {T : Type} [AddCommGroup T] [Lattice T] [Module ℝ T] {Y : Shape B T} {v : T}

theorem sensor_le (h : X.cone .unit a s ≤ Y.cone .unit b v) :
    X.sensor a s ≤ Y.sensor b v :=
  Subring.closure_mono fun _ hx => h hx

theorem pulse_le (h : X.cone .unit a s ≤ Y.cone .unit b v) :
    X.pulse G a s ≤ Y.pulse G b v :=
  Color.part_mono (sensor_le h)

theorem pulse_eq (h : X.cone .unit a s = Y.cone .unit b v) :
    X.pulse G a s = Y.pulse G b v :=
  le_antisymm (pulse_le h.le) (pulse_le h.ge)

end Shape

variable [IsOrderedAddMonoid U] [PosSMulMono ℝ U] [IsOrderedAddMonoid S] [PosSMulMono ℝ S]

namespace Shape.Regular

variable (h : X.Regular)
include h

theorem quiet_cone {x : B.Trunc} (hx : x ∈ B.quiet) (a : U) (s : S) :
    x.val ∈ X.cone .unit a s := by
  refine h.below_mem_family hx.2 ?_ (zero_smul ℝ s).le 1 one_pos
  simpa only [zero_smul] using hx.1

theorem mem_sensor {x : B.Trunc} :
    x ∈ X.sensor a s ↔ x.val ∈ X.cone .unit a s := by
  refine ⟨fun hx => ?_, fun hx => Subring.subset_closure hx⟩
  refine Subring.closure_induction (p := fun x _ => x.val ∈ X.cone .unit a s)

    (fun _ h => h) (AddSubgroup.zero_mem _) (h.quiet_cone B.quiet.one_mem _ _)
    (fun _ _ _ _ => AddSubgroup.add_mem _)
    (fun _ _ => AddSubgroup.neg_mem _) ?_ hx
  intro _ _ _ _ hx hy
  rw [Spectrum.Trunc.val_mul, ← B.slice_upto 1 one_pos]
  exact h.slice_mem_family _ (h.mul_mem_cone hx hy)

theorem quiet_le_sensor (a : U) (s : S) : B.quiet ≤ X.sensor a s :=
  fun _ hx => h.mem_sensor.mpr (h.quiet_cone hx ..)

theorem fits {α : Type*} {x : Label B.Trunc α} :
    X.Fits a s x ↔ Label.Meas (X.sensor a s) x :=
  forall_congr' fun _ => h.mem_sensor.symm

theorem of_mem_pulse {x : Label B.Trunc G} :
    Color.of B.quiet x ∈ X.pulse G a s ↔ X.Fits a s x :=
  (Color.of_mem_part (h.quiet_le_sensor ..)).trans h.fits.symm

theorem pulse_le_budget (G : Type*) [AddCommGroup G] (a : U) (s : S) :
    X.pulse G a s ≤ B.pulse G a := by
  refine pulse_le ?_
  rw [cone, cone, flat_family]
  exact h.family_le ..

theorem pulse_nonpos (ht : t ≤ 0) (a : U) :
    X.pulse G a t = B.pulse G a := by
  refine pulse_eq ?_
  rw [h.cone_nonpos ht, cone, flat_family]

theorem pulse_pos (a : U) (s : S) :
    X.pulse G a s⁺ = X.pulse G a s :=
  pulse_eq (h.cone_pos ..)

theorem pulse_mono (ha : a ≤ b) (ht : t ≤ s) :
    X.pulse G a s ≤ X.pulse G b t :=
  pulse_le (h.cone_mono le_rfl ha ht)

theorem pulse_closed {d : U} {e : S} (hd : 0 ≤ d) (he : 0 ≤ e) {x : Pulse B G}
    (hx : ∀ ε : ℝ, 0 < ε → x ∈ X.pulse G (a + ε • d) (s - ε • e)) :
    x ∈ X.pulse G a s := by
  obtain ⟨x,rfl⟩ := Color.of_surjective _ x
  exact h.of_mem_pulse.mpr fun i =>
    h.cone_closed hd he fun ε hε => h.of_mem_pulse.mp (hx ε hε) i

theorem meet_pulse {Y : Shape B S} (k : Y.Regular) (a : U) (s : S) :
    (X.meet Y).pulse G a s = X.pulse G a s ⊓ Y.pulse G a s := by
  ext x
  obtain ⟨x,rfl⟩ := Color.of_surjective _ x
  rw [AddSubgroup.mem_inf, (h.meet k).of_mem_pulse, h.of_mem_pulse, k.of_mem_pulse]
  simp only [Fits, cone, meet_family, AddSubgroup.mem_inf, forall_and]

end Shape.Regular

namespace Budget

open Shape

theorem of_mem_pulse (hc : B.Closed) {x : Label B.Trunc G} :
    Color.of B.quiet x ∈ B.pulse G a ↔
      ∀ i, (Label.cell x i).val ∈ B.family .unit (fun r => r • a) := by
  rw [pulse, (flat_regular hc).of_mem_pulse]
  simp only [Fits, cone, flat_family]

theorem pulse_mono (hc : B.Closed) (ha : a ≤ b) :
    B.pulse G a ≤ B.pulse G b :=
  (flat_regular hc).pulse_mono ha le_rfl

end Budget

namespace Shape

theorem meetAll_pulse (hc : B.Closed) {ι : Sort*} {X : ι → Shape B S}
    (hX : ∀ i, (X i).Regular) (a : U) (s : S) :
    (meetAll X).pulse G a s = B.pulse G a ⊓ ⨅ i, (X i).pulse G a s := by
  ext x
  obtain ⟨x,rfl⟩ := Color.of_surjective _ x
  rw [AddSubgroup.mem_inf, AddSubgroup.mem_iInf, (meetAll_regular hc hX).of_mem_pulse,
    Budget.of_mem_pulse hc]
  simp only [(hX _).of_mem_pulse, Fits, cone, meetAll_family, AddSubgroup.mem_inf,
    AddSubgroup.mem_iInf, forall_and]
  exact and_congr Iff.rfl forall_comm

end Shape

end OAI.NumberTheory.Langlands.BlochKato.TP
