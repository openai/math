module

public import OAI.Analysis.AsymptoticField.GaugeSpace.DifferentialLayer.LayerNaturality
import OAI.Analysis.AsymptoticField.GaugeSpace.DifferentialAlgebra

/-!
# Working in stack units

Work with `s.Structure`, converting layer quantities to/from
"physical" units: that is, stack units with no wavelength scaling.
Comparison for derivatives, and hence e.g. for momentum,
is on fields satisfying prefix-locality.

We also deduce locality properties independently of any equations
of motion (launch sums, stress).
-/

open OAI.Analysis.AsymptoticField.GaugeSpace

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section

namespace PressureFeedback.DifferentialLayer

open Matrix

variable {A : Type} {J : ℕ}

section

variable {P Q : A → Prop}

theorem VPred.mono {v} (h : DifferentialLayer.VPred P v)
    (k : ∀ ⦃x⦄, P x → Q x) : DifferentialLayer.VPred Q v :=
  fun i => k (h i)

theorem MPred.mono {M} (h : DifferentialLayer.MPred P M)
    (k : ∀ ⦃x⦄, P x → Q x) : DifferentialLayer.MPred Q M :=
  fun i j => k (h i j)

theorem SPred.mono {X} (h : DifferentialLayer.SPred P X)
    (k : ∀ ⦃x⦄, P x → Q x) : DifferentialLayer.SPred Q X :=
  ⟨VPred.mono h.1 k, k h.2⟩

theorem DPred.mono {F} (h : DifferentialLayer.DPred P F)
    (k : ∀ ⦃x⦄, P x → Q x) : DifferentialLayer.DPred Q F :=
  ⟨MPred.mono h.1 k, MPred.mono h.2 k⟩

end

variable [CommRing A]

section

variable {s : DifferentialLayer.Stack A J} {j : Fin (J + 2)}

theorem VPred.pref {v} (h : DifferentialLayer.VPred (s.compactAt j) v) :
    DifferentialLayer.VPred (s.pref j) v :=
  fun i => (h i).1

theorem VPred.core {v} (h : DifferentialLayer.VPred (s.compactAt j) v) :
    DifferentialLayer.VPred s.core v :=
  fun i => (h i).2

theorem MPred.pref {M} (h : DifferentialLayer.MPred (s.compactAt j) M) :
    DifferentialLayer.MPred (s.pref j) M :=
  fun i k => (h i k).1

theorem MPred.core {M} (h : DifferentialLayer.MPred (s.compactAt j) M) :
    DifferentialLayer.MPred s.core M :=
  fun i k => (h i k).2

theorem SPred.pref {X} (h : DifferentialLayer.SPred (s.compactAt j) X) :
    DifferentialLayer.SPred (s.pref j) X :=
  ⟨VPred.pref h.1, h.2.1⟩

theorem SPred.core {X} (h : DifferentialLayer.SPred (s.compactAt j) X) :
    DifferentialLayer.SPred s.core X :=
  ⟨VPred.core h.1, h.2.2⟩

theorem VPred.compact {v} (hp : DifferentialLayer.VPred (s.pref j) v)
    (hc : DifferentialLayer.VPred s.core v) :
    DifferentialLayer.VPred (s.compactAt j) v :=
  fun i => ⟨hp i, hc i⟩

theorem MPred.compact {M} (hp : DifferentialLayer.MPred (s.pref j) M)
    (hc : DifferentialLayer.MPred s.core M) :
    DifferentialLayer.MPred (s.compactAt j) M :=
  fun i k => ⟨hp i k, hc i k⟩

theorem SPred.compact {X} (hp : DifferentialLayer.SPred (s.pref j) X)
    (hc : DifferentialLayer.SPred s.core X) :
    DifferentialLayer.SPred (s.compactAt j) X :=
  ⟨VPred.compact hp.1 hc.1, hp.2, hc.2⟩

end

namespace Stack

/-- Dummy cell with no scaling and no angles. -/
def physical (s : DifferentialLayer.Stack A J) : DifferentialLayer.Cell A where
  d := s.dx
  b _ := 0
  avg := .id _
  dt := s.dt
  init := s.init
  prim := s.prim

theorem scale_supplied (s : DifferentialLayer.Stack A J) (i : Fin (J + 1)) (z) :
    s.ei i.castSucc ^ 2 • s.stress z i.succ = s.supplied z i := by
  rw [DifferentialLayer.Stack.stress, DifferentialLayer.Stack.supplied,
    DifferentialLayer.Stack.ratio, ← mul_smul, ← mul_pow]

variable (s : DifferentialLayer.Stack A J)

theorem launchAt_succ (z) (i : Fin (J + 1)) :
    s.launchAt z i.succ = s.launchAt z i.castSucc + s.ell i.castSucc • z.m i :=
  Fin.induction_succ ..

variable [Algebra ℚ A] [TopologicalSpace A]

theorem traj_zero (z Y) : s.traj z Y 0 = Y := rfl

theorem traj_succ (z Y) (i : Fin (J + 1)) :
    s.traj z Y i.succ = s.traj z Y i.castSucc +
      s.ell i.castSucc • ((s.cell i).displ (z.F i.castSucc) (z.X i).1).1 :=
  Fin.induction_succ ..

namespace Structure

variable {s} (h : s.Structure)
include h

/-! ## Laws -/

theorem dt_prim (x : A) : s.dt (s.prim x) = x := by
  rw [← h.dt 0, ← h.prim 0]
  exact (h.laws 0).dt_prim x

theorem prim_dt (x : A) : s.prim (s.dt x) = x - s.init x := by
  rw [← h.prim 0, ← h.dt 0, ← h.init 0]
  exact (h.laws 0).prim_dt x

theorem physical_laws : (Stack.physical s).Laws where
  avg_one := rfl
  avg_mul_avg _ _ := rfl
  dd := h.xx
  bb _ _ _ := rfl
  d_avg _ _ := rfl
  b_avg _ _ := rfl
  avg_b _ _ := rfl
  dt_prim := Structure.dt_prim h
  prim_dt := Structure.prim_dt h
  dt_d := h.tx
  dt_b _ _ := map_zero s.dt
  dt_avg _ := rfl
  prim_d := h.px
  prim_b _ _ := map_zero s.prim
  prim_avg _ := rfl

theorem init_eq {x} (hx : s.dt x = 0) : s.init x = x :=
  (Structure.physical_laws h).init_of_dt hx

theorem init_prim (x) : s.init (s.prim x) = 0 :=
  (Structure.physical_laws h).init_prim x

theorem prim_mul {x} (hx : s.dt x = 0) (y) : s.prim (x * y) = x * s.prim y :=
  (Structure.physical_laws h).prim_mul hx y

theorem inv' (j) : s.ei j * s.ell j = 1 :=
  (mul_comm ..).trans (h.inv _)

theorem dx (i : Fin (J + 1)) (k) {x} (hx : s.pref i.succ x) :
    s.dx k x = s.ei i.castSucc * (s.cell i).d k x := by
  rw [h.d i k hx, ← mul_assoc, Structure.inv' h, one_mul]

/-! ## Invariant predicates in stack units -/

theorem pref_succ (i : Fin (J + 1)) {x} (hx : s.pref i.castSucc x) :
    s.pref i.succ x :=
  ((h.shorter i _).1 hx).1

theorem slow (i : Fin (J + 1)) {x} (hx : s.pref i.castSucc x) :
    (s.cell i).slow x :=
  ((h.shorter i _).1 hx).2

theorem pref_mono {j k} (hle : j ≤ k) {x} : s.pref j x → s.pref k x :=
  (show Monotone s.pref from Fin.monotone_iff_le_succ.mpr fun i _ => Structure.pref_succ h i) hle x

theorem pref_inv (j) : (Stack.physical s).Inv1 (s.pref j) := by
  obtain ⟨i, hp, hi⟩ : ∃ i : Fin (J + 1), (s.cell i).Inv1 (s.pref j) ∧ j ≤ i.succ := by
    cases j using Fin.cases with
    | zero => exact ⟨0, h.left 0, Fin.zero_le _⟩
    | succ i => exact ⟨i, h.pref _, le_rfl⟩
  exact { hp with
    avg := fun _ hx => hx
    d := fun k {x} hx => by
      change s.pref j (s.dx k x)
      rw [Structure.dx h i k (Structure.pref_mono h hi hx)]
      exact hp.mul ((h.ei _).pref _) (hp.d k hx)
    b := fun _ _ _ => hp.zero
    dt := by simpa only [physical, h.dt] using hp.dt
    prim := by simpa only [physical, h.prim] using hp.prim
    init := by simpa only [physical, h.init] using hp.init
  }

theorem core_dt {x} : s.core x → s.core (s.dt x) := by
  rw [← h.dt 0]
  exact (h.core 0).dt (a := x)

theorem pref_init (j) {x} : s.pref j x → s.pref j (s.init x) :=
  (Structure.pref_inv h j).init (a := x)

theorem compact_inv (j) : (Stack.physical s).Inv (s.compactAt j) := by
  have p := Structure.pref_inv h j
  have q := h.core 0
  refine {
    zero := ⟨p.zero, q.zero⟩
    add := fun _ _ a b => ⟨p.add a.1 b.1, q.add a.2 b.2⟩
    neg := fun _ a => ⟨p.neg a.1, q.neg a.2⟩
    mul := fun _ _ a b => ⟨p.mul a.1 b.1, q.mul a.2 b.2⟩
    rat := fun r _ a => ⟨p.rat r a.1, q.rat r a.2⟩
    closed := p.closed.inter q.closed
    d := fun k _ a => ⟨p.d k a.1, ?_⟩
    b := fun _ _ _ => ⟨p.zero, q.zero⟩
    dt := fun _ a => ⟨p.dt a.1, Structure.core_dt h a.2⟩
    prim := fun _ a => ⟨p.prim a.1, ?_⟩
    init := fun _ a => ⟨p.init a.1, ?_⟩
    avg := fun _ a => a
  }
  · change s.core (s.dx k _)
    rw [Structure.dx h (Fin.last _) k (Structure.pref_mono h (Fin.le_last _) a.1)]
    exact q.mul_left _ ((h.core _).d _ a.2)
  · simpa only [physical, h.prim] using q.prim a.2
  · simpa only [physical, h.init] using q.init a.2

/-- When all fields are in the last prefix, even core alone has
invariance in stack units. -/
theorem core_ideal (hall : ∀ x, s.pref (Fin.last _) x) :
    (Stack.physical s).Ideal s.core := by
  have H := Structure.compact_inv h (Fin.last _)
  have heq : s.compactAt (Fin.last _) = s.core := by
    ext x
    simp [DifferentialLayer.Stack.compactAt, hall]
  rw [heq] at H
  exact ⟨H, (h.core 0).mul_right⟩

theorem compact_mul {j a b} (ha : s.pref j a) (hb : s.compactAt j b) :
    s.compactAt j (a * b) :=
  ⟨(Structure.pref_inv h j).mul ha hb.1, (h.core 0).mul_left _ hb.2⟩

theorem compact_succ (i : Fin (J + 1)) {x} (hx : s.compactAt i.castSucc x) :
    s.compactAt i.succ x :=
  ⟨Structure.pref_succ h i hx.1, hx.2⟩

/-! ## Constants -/

theorem const_d (i) (k) {x} (hx : s.Const x) : (s.cell i).d k x = 0 := by
  rw [h.d i _ (hx.pref _), hx.dx, mul_zero]

theorem const_slow (i) {x} (hx : s.Const x) : (s.cell i).slow x :=
  Structure.slow h i (hx.pref _)

theorem const_mul {x y} (hx : s.Const x) (hy : s.Const y) : s.Const (x * y) where
  pref j := (Structure.pref_inv h j).mul (hx.pref _) (hy.pref _)
  dx _ := by simp [Derivation.leibniz, hx.dx, hy.dx]
  dt := by simp [Derivation.leibniz, hx.dt, hy.dt]

theorem const_one : s.Const 1 where
  pref j := (Structure.pref_inv h j).one
  dx _ := by simp
  dt := by simp

theorem const_pow {x} (hx : s.Const x) (n : ℕ) : s.Const (x ^ n) := by
  induction n with
  | zero => simpa using Structure.const_one h
  | succ n ih => simpa [pow_succ] using Structure.const_mul h ih hx

theorem ratio (i) : s.Const (s.ratio i) :=
  Structure.const_mul h (h.ei _) (h.ell _)

theorem init_smul {x} (hx : s.Const x) (v : DifferentialLayer.Vec A) :
    s.init ∘ (x • v) = x • (s.init ∘ v) := by
  funext i
  change s.init (x * v i) = x * s.init (v i)
  rw [map_mul, Structure.init_eq h hx.dt]

/-! ## Locality consequences -/

theorem stress_loc {z} (hz : s.Region z) (j) :
    DifferentialLayer.MPred (s.compactAt j) (s.stress z j) :=
  fun k l => Structure.compact_mul h ((Structure.const_pow h (h.ell j) _).pref _) (hz.S j k l)

theorem supplied_loc {z} (hz : s.Region z) (i) :
    DifferentialLayer.MPred (s.compactAt i.succ) (s.supplied z i) :=
  fun k l => Structure.compact_mul h
    ((Structure.const_pow h (Structure.ratio h i) _).pref _) (hz.S i.succ k l)

theorem launch_loc {z} (hz : s.Local z) (j) :
    DifferentialLayer.VPred (s.compactAt j) (s.launchAt z j) := by
  induction j using Fin.induction with
  | zero => exact (Structure.compact_inv h 0).zeroV
  | succ i ih =>
    rw [launchAt_succ]
    exact (Structure.compact_inv h i.succ).addV (VPred.mono ih (fun _ => Structure.compact_succ h i))
      (fun k => Structure.compact_mul h ((h.ell _).pref _) (hz.m i k))

theorem pref_velocity {j} {Y} (hy : DifferentialLayer.VPred (s.pref j) Y) :
    DifferentialLayer.VPred (s.pref j) (s.velocity Y) :=
  (Structure.pref_inv h j).velocity hy

theorem pref_jac {j} {Y} (hy : DifferentialLayer.VPred (s.pref j) Y) :
    DifferentialLayer.MPred (s.pref j) (DifferentialLayer.jacobian s.dx Y) :=
  (Structure.pref_inv h j).jacobian hy

theorem pref_deform {j} {Y} (hy : DifferentialLayer.VPred (s.pref j) Y) :
    DifferentialLayer.DPred (s.pref j) (s.deform Y) :=
  (Structure.pref_inv h j).deform hy

theorem pref_force {j F S} (hf : DifferentialLayer.MPred (s.pref j) F)
    (hs : DifferentialLayer.MPred (s.pref j) S) :
      DifferentialLayer.VPred (s.pref j) (DifferentialLayer.force s.dx F S) :=
  (Structure.pref_inv h j).force hf hs

/-! ## Conversion between unit systems -/

theorem ei_ell_smul (j) {M : Type} [MulAction A M] (x : M) :
    s.ei j • s.ell j • x = x := by rw [← mul_smul, Structure.inv' h, one_smul]

theorem ell_ei_smul (j) {M : Type} [MulAction A M] (x : M) :
    s.ell j • s.ei j • x = x := by rw [← mul_smul, h.inv, one_smul]

theorem scale_stress (j) (z) :
    s.ei j ^ 2 • s.stress z j = z.S j := by
  rw [DifferentialLayer.Stack.stress, ← mul_smul, ← mul_pow, Structure.inv' h, one_pow, one_smul]

variable (i : Fin (J + 1))

theorem cell_velocity (Y) :
    (s.cell i).velocity (s.ei i.castSucc • Y) = s.ei i.castSucc • s.velocity Y := by
  ext
  simp [DifferentialLayer.Cell.velocity, DifferentialLayer.Stack.velocity,
    h.dt, Derivation.leibniz, (h.ei _).dt]

theorem cell_d (k) {x} (hx : s.pref i.succ x) :
    (s.cell i).d k (s.ei i.castSucc * x) = s.dx k x := by
  rw [Derivation.leibniz, Structure.const_d h i k (h.ei _), smul_zero, add_zero, smul_eq_mul]
  exact (Structure.dx h i k hx).symm

theorem cell_jac {Y} (hy : DifferentialLayer.VPred (s.pref i.succ) Y) :
    DifferentialLayer.jacobian (s.cell i).d (s.ei i.castSucc • Y) =
      DifferentialLayer.jacobian s.dx Y := by
  ext k l
  exact Structure.cell_d h i l (hy k)

theorem cell_deform {Y} (hy : DifferentialLayer.VPred (s.pref i.succ) Y) :
    (s.cell i).deform (s.ei i.castSucc • Y) = s.deform Y := by
  rw [DifferentialLayer.Cell.deform, Structure.cell_velocity h,
    Structure.cell_jac h i hy, Structure.cell_jac h i (Structure.pref_velocity h hy)]
  rfl

theorem cell_volume {Y} (hy : DifferentialLayer.VPred (s.pref i.succ) Y) :
    (s.cell i).Volume (s.ei i.castSucc • Y) ↔ (DifferentialLayer.jacobian s.dx Y).det = 1 := by
  rw [DifferentialLayer.Cell.Volume, Structure.cell_jac h i hy]

theorem cell_force (F) {S} (hs : DifferentialLayer.MPred (s.pref i.succ) S) :
    DifferentialLayer.force (s.cell i).d F (s.ei i.castSucc ^ 2 • S) =
      s.ei i.castSucc • DifferentialLayer.force s.dx F S := by
  unfold DifferentialLayer.force
  rw [← Matrix.mulVec_smul]
  congr 1
  ext k
  simp only [DifferentialLayer.div, Matrix.smul_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun r _ => ?_
  rw [sq, mul_assoc, Derivation.leibniz, Structure.const_d h i r
    (h.ei _), Structure.cell_d h i r (hs k l),
    smul_zero, add_zero, smul_eq_mul, mul_left_comm]

theorem cell_prim (v : DifferentialLayer.Vec A) :
    (s.cell i).prim ∘ (s.ei i.castSucc • v) = s.ei i.castSucc • (s.prim ∘ v) := by
  rw [h.prim]
  exact funext fun _ => Structure.prim_mul h (h.ei _).dt _

theorem cell_divergence {v} (hv : DifferentialLayer.VPred (s.pref i.succ) v) :
    DifferentialLayer.divergence (s.cell i).d
      (s.ei i.castSucc • v) = DifferentialLayer.divergence s.dx v :=
  Finset.sum_congr rfl fun k _ => Structure.cell_d h i k (hv k)

theorem cell_curl {v} (hv : DifferentialLayer.VPred (s.pref i.succ) v) :
    DifferentialLayer.curl (s.cell i).d (s.ei i.castSucc • v) = DifferentialLayer.curl s.dx v := by
  simp [DifferentialLayer.curl, Structure.cell_d h i _ (hv _)]

theorem cell_momentum {Y S r} (hy : DifferentialLayer.VPred (s.pref i.succ) Y)
    (hs : DifferentialLayer.MPred (s.pref i.succ) S)
      (hr : DifferentialLayer.VPred (s.pref i.succ) r) :
    (s.cell i).Momentum (s.ei i.castSucc • Y)
        (s.ei i.castSucc ^ 2 • S) (s.ei i.castSucc • r) ↔ s.Momentum Y S r := by
  rw [DifferentialLayer.Cell.Momentum, Structure.cell_velocity h, Structure.cell_jac h i hy,
    DifferentialLayer.Mom, Structure.cell_force h i _ hs, Structure.cell_prim h,
    Matrix.mulVec_smul, ← smul_add, ← smul_sub, Structure.cell_curl h i]
  · rfl
  · have hp := Structure.pref_inv h i.succ
    have hf := Structure.pref_jac h hy
    exact hp.subV
      (hp.addV (hp.mulVec (DifferentialLayer.Cell.Inv.transpose hf) (Structure.pref_velocity h hy))
        (hp.h (Structure.pref_force h hf hs)))
      hr

end Structure
end Stack
end PressureFeedback.DifferentialLayer

end

end OAI.MathematicalPhysics.NavierStokes
