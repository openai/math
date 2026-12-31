module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E.Engine.Screen
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E.Engine.ArraySeat

/-!
# Basic closures for ceremony tests (auxiliary scan families)
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E.Engine.Ceremony

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

open ZoomCalc Place Aurora
open scoped ArrayFast
attribute [local instance 1001] AddCommGroup.toAddCommMonoid

variable [Request] [Design] [Forecast] [Size] [Zoom] [Socket]
variable {b : Book} {j : Jar b}

variable {m : Menu}

namespace sound

variable {c : Ceremony m} {y z : K → Film m}

theorem zero : c.sound 0 := by
  intro s hs
  simp only [Pi.zero_apply, seat_zero]
  exact .zero

theorem add (hy : c.sound y) (hz : c.sound z) : c.sound (y+z) := by
  intro s hs
  simp only [Pi.add_apply,seat_add]
  exact (hy s hs).add (hz s hs)

theorem sub (hy : c.sound y) (hz : c.sound z) : c.sound (y-z) := by
  intro s hs
  simp only [Pi.sub_apply,seat_sub]
  exact (hy s hs).sub (hz s hs)

end sound

namespace matrix

variable {c : Ceremony m} {y z : K → packet m}

theorem zero : c.matrix 0 := fun _ _ => sound.zero

theorem add (hy : c.matrix y) (hz : c.matrix z) : c.matrix (y+z) :=
  fun i j => (hy i j).add (hz i j)

theorem sub (hy : c.matrix y) (hz : c.matrix z) : c.matrix (y-z) :=
  fun i j => (hy i j).sub (hz i j)

end matrix

namespace Valid

variable {s : Show j} {c : Ceremony b.page} (hc : c.Valid s)
include hc

theorem sound_congr {y z} (h : c.sound y) (e : Set.EqOn y z c.wash.set) :
    c.sound z :=
  fun p hp => (h p hp).congr (hc.valid.scans hp) fun _ ht _ _ =>
    by rw [e ((hc.wash hp) ▸ ht)]

theorem congr {y z} (h : c.matrix y) (e : Set.EqOn y z c.wash.set) : c.matrix z :=
  fun i j => hc.sound_congr (h i j) fun _ ht => by rw [e ht]

theorem sound_smul {a y} (ha : c.wash.ok a) (hy : c.sound y) :
    c.sound (fun t => a t • y t) := by
  intro p hp
  simp only [seat_smul]
  exact (hy p hp).smul (by rwa [hc.wash hp])

theorem smul {a y} (ha : c.wash.ok a) (hy : c.matrix y) :
    c.matrix (fun t => a t • y t) :=
  fun i j => hc.sound_smul ha (hy i j)

theorem center {y} (hy : c.sound y) (d) : c.wash.ok fun t => seat (y t) d 0 := by
  obtain ⟨p,hp,rfl⟩ := hc.cover d
  rw [←hc.wash hp]
  refine (hy p hp 0 .zero).congr fun t ht => ?_
  dsimp only
  rw [(hc.valid.scans hp).turn_zero ht,hc.path hp t,hc.valid.dye_zero hp t ht,one_mul]

variable [FourierTheory]

theorem plain {f : K → Air → K4 → KC} (h : ∀ a x, c.wash.ok fun t => f t a x) :
    c.sound (fun t z => f t z.1 z.2.2) := by
  intro p hp l hl
  have hs := hc.valid.scans hp
  by_cases e : l = 0
  · subst l
    let d := p.path 0
    have hh := h d.1 d.2.2
    rw [←hc.wash hp] at hh
    refine hh.congr fun t ht => ?_
    dsimp only [seat]
    rw [hs.turn_zero ht,hc.valid.dye_zero hp t ht,hc.path hp t,one_mul,
        fourierCoeffZ_const _ hl,ite_eq_left rfl]
  refine (Wash.ok.const 0).congr fun t ht => ?_
  obtain ⟨L,hL⟩ := hs.rev ht
  dsimp only [seat]
  rw [fourierCoeffZ_const _ ((hs.lat ht l).mpr hl),hL,
      ite_eq_right (by simpa using e),mul_zero]

theorem inert {f : K → Air → MF} (h : ∀ a x i j, c.wash.ok fun t => f t a x i j) :
    c.matrix (fun t a z => f t a z.2) :=
  fun i j => hc.plain (fun a x => h a x i j)

variable [RailTheory] [ArcTheory]

theorem mean [GenericTheory] [IntegrationTheory] {y}
    (hy : ∀ t ∈ c.wash.set, Lifts (Function.uncurry (y t))) (h : c.matrix y) :
    c.matrix (fun t a z => Clock.mean (y t a) z.2) := by
  refine hc.inert (f := fun t a => Clock.mean (y t a)) fun a x i j => ?_
  refine (Wash.ok.integral_finite (μ := unitZ)
    (fun θ _ => hc.center (h i j) (a,θ,x))
    (fun t ht => (lifts_seat_angle ((hy t ht).entry i j) a x 0).mono (Set.subset_univ _))).congr ?_
  intro t ht
  dsimp only
  rw [← Clock.mode_DC, Clock.mode_entry]
  simpa only [chi_zero,fourierCoeffZ_zero_index] using!
    (mode_seat ((hy t ht).entry i j) a 0 x).symm

/-- Soundness by approximation. One can approximate at one site at a
time (all oscillator positions in the period box). Rates can depend
on family parameter. -/
theorem approx {z}
    (hz : ∀ t ∈ c.wash.set, Lifts (z t))
    (ha : ∀ d, ∃ y : ℕ → K → Film b.page, (∀ n : ℕ, c.sound (y n)) ∧
      (∀ t ∈ c.wash.set, ∀ n, Lifts (y n t)) ∧
      ∀ t ∈ c.wash.set, ∀ p, ∀ᶠ n in Filter.atTop, ∀ θ ∈ unitZ.set,
        Price p (y n t (atSlot d θ) - z t (atSlot d θ))) :
    c.sound z := by
  intro s' hs'
  obtain ⟨y,h,hy,hl⟩ := ha (s'.path 0)
  refine Scan.Tunes.lim (fun n => h n s' hs') ?_
  intro t ht l _ p
  rw [hc.wash hs'] at ht
  filter_upwards [hl t ht p] with n hn
  rw [hc.path hs' t, ←Pi.sub_apply, ←Pi.sub_apply, ←seat_sub]
  exact price_seat ((hy t ht n).sub (hz t ht)) hn _

theorem lim {y : ℕ → K → packet b.page} {z : K → packet b.page}
    (hy : ∀ t ∈ c.wash.set, ∀ n, Lifts (Function.uncurry (y n t)))
    (hz : ∀ t ∈ c.wash.set, Lifts (Function.uncurry (z t)))
    (hl : ∀ t ∈ c.wash.set, ∀ a, Convs (fun n => y n t a) (z t a))
    (h : ∀ n, c.matrix (y n)) :
    c.matrix z := by
  intro i j
  refine hc.approx (fun t ht => (hz t ht).entry i j) fun d =>
    ⟨_,fun n => h n i j, fun t ht n => (hy t ht n).entry i j, fun t ht p => ?_⟩
  filter_upwards [hl t ht d.1 p] with n hn
  exact fun θ _ => hn (atSlot d θ).2 i j

end Valid

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E.Engine.Ceremony
