module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.FastAdd
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.F.GliderBook
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.F.SolveFees

/-!
# Launches

At the emission solve we may pin glider primaries, set seam traces for
inside waves, and shoot transaction legs. Records the free data at these
launches, their regulation and funding. They prescribe an input at each
degree/sector; the negative launches are conjugate.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.F.Wave

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

open ZoomCalc T.Glide Spool
open scoped Matrix FastAdd

variable [Request] [Design] [Forecast] [Zoom]

open Fees
variable (f : Gateway)

abbrev Screen := Fin 2 → KC

@[ext]
structure Rail where
  pin : f.Glider → K → KC
  trace : f.Inside → Slice → Screen
  shoot : f.Leaf → Slice → Screen

def fund (t : Token f.c) : ℝ := t.gross - f.c.f * ADS.c 50

namespace Rail

abbrev Path := K → Rail f

variable {f} (a : Rail f)

structure Valid : Prop where
  pin (i) : Glider.Beats f.c (a.pin i)
  trace (i) : f.road.TraceAt (.inr i) (a.trace i)
  shoot (l) : f.road.LaunchAt (f.c.m.v 241.35) l (a.shoot l)
  still {l} : (f.token l).det → ∀ p q x, a.shoot l (p, x) = a.shoot l (q, x)
  lift_pin : Lifts (Function.uncurry a.pin)
  lift_trace : Lifts (Function.uncurry a.trace)
  lift_shoot : Lifts (Function.uncurry a.shoot)

structure Funded : Prop extends a.Valid where
  pin_price : Price (fund f .pin) a.pin
  trace_price : Price (fund f .trace) a.trace
  shoot_price (l) : Price (fund f (f.token l)) (a.shoot l)

structure Ready (p : Path f) : Prop where
  funded (τ) : (p τ).Funded
  lift_pin : Lifts fun z : K × _ × _ => (p z.1).pin z.2.1 z.2.2
  lift_trace : Lifts fun z : K × _ × _ => (p z.1).trace z.2.1 z.2.2
  lift_shoot : Lifts fun z : K × _ × _ => (p z.1).shoot z.2.1 z.2.2
  pin (τ) : Hol (fun s => (p s).pin) (disc 0 τ)
  trace (τ) : Hol (fun s => (p s).trace) (disc 0 τ)
  shoot (τ) : Hol (fun s => (p s).shoot) (disc 0 τ)

theorem Funded.ready {a : Rail f} (h : a.Funded) : Ready (fun _ => a) where
  funded _ := h
  lift_pin := h.lift_pin.comp (f := Prod.snd) (.snd .id) (fun _ _ => trivial)
  lift_trace := h.lift_trace.comp (f := Prod.snd) (.snd .id) (fun _ _ => trivial)
  lift_shoot := h.lift_shoot.comp (f := Prod.snd) (.snd .id) (fun _ _ => trivial)
  pin _ := by intro _ _ _; exact .const _
  trace _ := by intro _ _ _; exact .const _
  shoot _ := by intro _ _ _; exact .const _

section Map

variable {L A V : Type} [Zero V] [Star V]
  (g : A → ℤ → L) (v : A → V)

open Classical in
/-- Put `v` at the positive generators, `star v` at the negatives. -/
def write (ℓ : L) : V :=
  if h : ∃ i, ℓ = g i 1 then v h.choose
  else if h : ∃ i, ℓ = g i (-1) then star (v h.choose)
  else 0

omit [Request] [Design] [Forecast] [Zoom] in
theorem write_zero {ℓ : L}
    (hp : ∀ i, ℓ ≠ g i 1) (hn : ∀ i, ℓ ≠ g i (-1)) : write g v ℓ = 0 := by
  classical
  rw [write, dite_eq_right (not_exists.mpr hp), dite_eq_right (not_exists.mpr hn)]

omit [Request] [Design] [Forecast] [Zoom] in
theorem write_apply (inj : ∀ {i j n m}, m ≠ 0 → g i n = g j m → i = j ∧ n = m)
    (i : A) (n : ℤ) :
    write g v (g i n) =
      if n = 1 then v i else if n = -1 then star (v i) else 0 := by
  classical
  unfold write
  split
  · rename_i h
    obtain ⟨hi, hn⟩ := inj one_ne_zero h.choose_spec
    rw [ite_eq_left hn, ← hi]
  rename_i hp
  rw [ite_eq_right (fun h => hp ⟨i, congrArg (g i) h⟩)]
  split
  · rename_i h
    obtain ⟨hi, hn⟩ := inj (by decide) h.choose_spec
    rw [ite_eq_left hn, ← hi]
  · rename_i h
    rw [ite_eq_right (fun he => h ⟨i, congrArg (g i) he⟩)]

omit [Request] [Design] [Forecast] [Zoom] in
theorem write_ne (vs : star (0 : V) = 0) {ℓ : L} (h : write g v ℓ ≠ 0) :
    ∃ i, (ℓ = g i 1 ∨ ℓ = g i (-1)) ∧ v i ≠ 0 := by
  classical
  unfold write at h
  split at h
  · rename_i hp; exact ⟨_, .inl hp.choose_spec, h⟩
  split at h
  · rename_i hn
    exact ⟨_, .inr hn.choose_spec, fun e => h (e ▸ vs)⟩
  · exact (h rfl).elim

end Map

open Classical
variable {σ : Type} (d : Index f.c σ)

def railTrace (i : f.Carrier) : Slice → Screen :=
  Sum.elim (fun _ => 0) a.trace i

/-- Inputs at a degree and label, for D and E solvers. -/
def ed (ℓ : f.register.Label) : Slice → Screen :=
  write Register.Label.beam
    (fun l => if d = token (f.token l) then a.shoot l else 0) ℓ +
  write Register.Label.note
    (fun i => if d = token .trace then a.railTrace i else 0) ℓ

/-- Inputs at a degree and label, for glider solver. -/
def gl (ℓ : f.register.Label) : K → KC :=
  write Register.Label.primary
    (fun j => if d = token .pin then a.pin j else 0) ℓ

theorem ed_beam (l : f.Leaf) (n : ℤ) :
    a.ed d (.beam l n) =
      if d = token (f.token l) then
        (if n = 1 then a.shoot l else if n = -1 then star (a.shoot l) else 0)
      else 0 := by
  have off (m : ℤ) (hm : m ≠ 0) (i : f.Carrier) :
      Register.Label.beam l n ≠ .note i m := by
    intro e
    have h := congrArg Register.Label.E e.symm
    change Finsupp.single i m = 0 at h
    exact hm (Finsupp.single_eq_zero.mp h)
  rw [ed, write_zero Register.Label.note _ (off _ one_ne_zero) (off _ (by decide)),
    add_zero, write_apply]
  · by_cases h : d = token (f.token l) <;> simp [h]
  · intro i j k m hm e
    exact ((Finsupp.single_eq_single_iff i j k m).mp
      (congrArg Register.Label.D e)).resolve_right fun h => hm h.2

theorem ed_note (i : f.Carrier) (n : ℤ) :
    a.ed d (.note i n) =
      if d = token .trace then
        (if n = 1 then a.railTrace i else if n = -1 then star (a.railTrace i) else 0)
      else 0 := by
  have off (m : ℤ) (hm : m ≠ 0) (l : f.Leaf) :
      Register.Label.note i n ≠ .beam l m := by
    intro e
    have h := congrArg Register.Label.D e.symm
    change Finsupp.single l m = 0 at h
    exact hm (Finsupp.single_eq_zero.mp h)
  rw [ed, write_zero Register.Label.beam _ (off _ one_ne_zero) (off _ (by decide)),
    zero_add, write_apply]
  · by_cases h : d = token .trace <;> simp [h]
  · intro i j k m hm e
    exact ((Finsupp.single_eq_single_iff i j k m).mp
      (congrArg Register.Label.E e)).resolve_right fun h => hm h.2

theorem gl_primary (j : f.Glider) (n : ℤ) :
    a.gl d (.primary j n) =
      if d = token .pin then
        (if n = 1 then a.pin j else if n = -1 then star (a.pin j) else 0)
      else 0 := by
  rw [gl, write_apply]
  · by_cases h : d = token .pin <;> simp [h]
  · intro i j k m hm e
    exact ((Finsupp.single_eq_single_iff i j k m).mp
      (congrArg Register.Label.G e)).resolve_right fun h => hm h.2

variable {a d} {ℓ : f.register.Label}

theorem ed_ne (h : a.ed d ℓ ≠ 0) :
    (∃ l, d = token (f.token l) ∧ (ℓ = .beam l 1 ∨ ℓ = .beam l (-1)) ∧
      a.shoot l ≠ 0) ∨
    (∃ i, d = token .trace ∧ (ℓ = .note (.inr i) 1 ∨ ℓ = .note (.inr i) (-1)) ∧
      a.trace i ≠ 0) := by
  unfold ed at h
  have aux {x y : Slice → Screen} (g : x + y ≠ 0) : x ≠ 0 ∨ y ≠ 0 := by
    rcases eq_or_ne x 0 with he|he
    · exact .inr (by rwa [he, zero_add] at g)
    · exact .inl he
  rcases aux h with hb | hn
  · obtain ⟨l, e, hl⟩ := write_ne _ _ (by simp) hb
    left
    split at hl
    · exact ⟨l, by assumption, e, hl⟩
    exact (hl rfl).elim
  · obtain ⟨i, e, hi⟩ := write_ne _ _ (by simp) hn
    right
    split at hi
    · cases i
      · exact (hi rfl).elim
      · exact ⟨_, by assumption, e, hi⟩
    exact (hi rfl).elim

theorem gl_ne (h : a.gl d ℓ ≠ 0) :
    ∃ j, d = token .pin ∧ (ℓ = .primary j 1 ∨ ℓ = .primary j (-1)) ∧
      a.pin j ≠ 0 := by
  unfold gl at h
  obtain ⟨j, e, hj⟩ := write_ne _ _ (by simp) h
  split at hj
  · exact ⟨j, by assumption, e, hj⟩
  exact (hj rfl).elim

end Rail

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.F.Wave
