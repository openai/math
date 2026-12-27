module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Absolute.Eco
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Refinement.Frame

/-!
# Finite boxes with moving endpoints

Stage of a Timepiece experiment. Here is the category of states of a block,
allowing live (active) axes — intervals of finite width — and loose axes.
This is just syntax for some of the folios used in Absolute.
The corresponding values in the measured category will be in `Drama`.

In an arrow of states, a live axis stays live, and its two endpoints
translate (not necessarily by the same amount). Thus we get both restrictions
to prefixes and inclusions from tails, in one poset.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Timepiece.Escapement

open P2 Absolute SharedCat
open scoped Classical

variable {p : Nat.Primes}

/-- A live (boxed) or loose axis. -/
@[ext] structure Rim (p : Nat.Primes) where
  pole : RefinedPole p
  live : Prop
  depth : Duration p
  nonneg : 0 ≤ depth
  good : ¬live → 0 ≤ mass pole

namespace Rim

variable (r s : Rim p)

def wd : ℝ := if r.live then mass r.depth else mass r.pole

theorem wd_live (h : r.live) : r.wd = mass r.depth := _root_.ite_eq_left h
theorem wd_dead (h : ¬r.live) : r.wd = mass r.pole := _root_.ite_eq_right h

theorem wd_nonneg : 0 ≤ r.wd := by
  unfold wd
  split
  · exact map_nonneg _ r.nonneg
  · exact r.good ‹_›

def lower : RefinedPole p := r.pole - RefinedPole.ofDuration r.depth

structure LE : Prop where
  pole : r.pole ≤ s.pole
  live : r.live → s.live
  lower : r.live → r.lower ≤ s.lower

instance : Preorder (Rim p) where
  le := LE
  le_refl _ := ⟨le_rfl, id, fun _ => le_rfl⟩
  le_trans _ _ _ h k := ⟨h.pole.trans k.pole, k.live ∘ h.live,
    fun hr => (h.lower hr).trans (k.lower (h.live hr))⟩

def base (R : Realization) (p : Nat.Primes) : Rim p :=
  ⟨ordinary (RefinedPole p) R.ref, False, 0, le_rfl,
    fun _ => Refinement.refine_ref_nonneg R p⟩

variable (R : Realization) (p : Nat.Primes)

@[simp] theorem pole_base : (base R p).pole = ordinary (RefinedPole p) R.ref := rfl
@[simp] theorem live_base : ¬(base R p).live := id
@[simp] theorem depth_base : (base R p).depth = 0 := rfl

@[simp] theorem wd_base : (base R p).wd = R.b := by
  rw [wd_dead _ (live_base R p), pole_base]
  exact (RefinesPole.mass_ordinary _).trans R.width_ref

end Rim

@[ext] structure State (p : Nat.Primes) (I : Type) where
  rim : I → Rim p
  seam : SeamTuple I Seam
  good : ∀ i, ¬(rim i).live → ∀ j, seam i j = 0

namespace State

variable {I : Type}
variable (s t : State p I)

abbrev Live (i : I) : Prop := (s.rim i).live
def AllLive : Prop := ∀ i, s.Live i

structure LE : Prop where
  rim (i : I) : s.rim i ≤ t.rim i
  seam : s.seam ≤ t.seam

instance : Preorder (State p I) where
  le := LE
  le_refl _ := ⟨fun _ => le_rfl, le_rfl⟩
  le_trans _ _ _ h k := ⟨fun i => (h.rim i).trans (k.rim i), h.seam.trans k.seam⟩

theorem Live.mono {s t : State p I} {i} (hs : s.Live i) (h : s ≤ t) : t.Live i :=
  (h.rim i).live hs

theorem AllLive.mono {s t : State p I} (hs : s.AllLive) (h : s ≤ t) : t.AllLive :=
  fun i => (hs i).mono h

def rect (r : I → Rim p) : State p I := ⟨r, 0, fun _ _ _ => rfl⟩

@[simp] theorem rim_rect (r : I → Rim p) : (rect r).rim = r := rfl
@[simp] theorem seam_rect (r : I → Rim p) : (rect r).seam = 0 := rfl
@[simp] theorem live_rect (r : I → Rim p) (i) : (rect r).Live i ↔ (r i).live := .rfl

theorem rect_mono : Monotone (rect (p := p) (I := I)) :=
  fun _ _ h => ⟨h, le_rfl⟩

section
variable (R : Realization) (p : Nat.Primes) (I : Type)

def base : State p I := rect (fun _ => Rim.base R p)

@[simp] theorem rim_base (i) : (base R p I).rim i = Rim.base R p := rfl
@[simp] theorem live_base (i) : ¬(base R p I).Live i := id
@[simp] theorem seam_base : (base R p I).seam = 0 := rfl

end

def tw : T I p := ⟨fun i => (s.rim i).pole, s.seam⟩
def box : Absolute.Box I p := ⟨{i | s.Live i}, fun i => ⟨_, (s.rim i).nonneg⟩⟩

@[simp] theorem mem_box_active (i) : i ∈ s.box.active ↔ s.Live i := Iff.rfl

@[simp] theorem box_d (i) : (s.box.d i : Duration p) = (s.rim i).depth := rfl
@[simp] theorem tw_pole (i) : s.tw.pole i = (s.rim i).pole := rfl
@[simp] theorem tw_seam : s.tw.seam = s.seam := rfl

theorem tw_mono : Monotone (tw (p := p) (I := I)) :=
  fun _ _ h => ⟨fun i => (h.rim i).pole, h.seam⟩

theorem tw_good : Good s.box.active s.tw :=
  ⟨fun {_} h => (s.rim _).good h, fun {_} h => s.good _ h⟩

variable [Fintype I]

abbrev folio (s : State p I) : Folio (T I p) := s.box.page s.tw

theorem folio_mono : Monotone (folio (p := p) (I := I)) := by
  intro s t h
  refine ⟨tw_mono h, fun e he => ?_⟩
  obtain ⟨i, hi, rfl⟩ := s.box.mem_pins.mp he
  change s.Live i at hi
  refine ⟨_, t.box.pin_mem (hi.mono h), ?_⟩
  change s.tw - _ ≤ t.tw - _
  rw [coe_pin, coe_pin]
  refine ⟨fun j => ?_, by simpa using h.seam⟩
  by_cases he : j = i
  · subst j; simpa [Rim.lower] using (h.rim i).lower hi
  · simpa [he] using (h.rim j).pole

end State

/-- Normalization of the wet axis: one unit on any axis has the same size. -/
@[ext] structure Wet (R : Realization) (p : Nat.Primes) where
  val : Duration p
  nonneg : 0 ≤ val
  mass_val : mass val = R.b

attribute [simp] Wet.mass_val

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Timepiece.Escapement
