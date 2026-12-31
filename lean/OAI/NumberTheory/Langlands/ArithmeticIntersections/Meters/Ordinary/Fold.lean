module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters.DialWeight
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters.OrdinaryRate
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters.Button
public import OAI.NumberTheory.Langlands.Digit.OrdinaryAPI

/-!
# Ordinary samples
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters

variable {rawFog : UFrame ℕ} [RawFree rawFog] {stockN : Counts} [StackBook stockN]

open Lab _root_.Filter Measurements Selection Lantern Stack _root_.OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters.Rack Photo Epoch Digit Drawer
open scoped SG _root_.Topology NNReal

namespace Ordinary

variable {T : PlaceTower} {o : OrdFrame} {p : Nat.Primes} {A B : Lab o.kit}
variable {E : Finset Nat.Primes} {sch : Story.Schedule}

variable {D : o.replica} {U V : OShell p (fun n => D.seq n)}

abbrev drum (o : OrdFrame) := (1 : DialWeight o).drum

@[instance_reducible] def crown (o : OrdFrame) : Crown o.U o.proto where
  home := rfl
  belt := (drum o 1).ordinary

lemma on (o : OrdFrame) : (crown o).On :=
  (1 : DialWeight o).on _ (drum o 1).ordinary_calibrated


abbrev fac (n : ℕ) : ℝ := n.factorial
lemma fp (n) : 0 < fac n := by unfold fac; positivity

variable [VerticalSystem]

def fold (i : Name o p) : Photo p i.D.obj.lab :=
  fun j s => Button.press i.ok (fac j.n) (red s) j.m (i.U j.n) j.ear.r

def Leaf (U : OShell p (fun n => D.seq n)) (x : Photo p D.obj.lab) : Prop :=
  ∀ᶠ j in sky o.U p, ∀ s, Button.Trace (fac j.n) (red s) j.m (U j.n) (x j s)

variable [PeriodAPI] [PacketAPI] [Digit.RowAPI]

lemma soft (i : Name o p) : (fold i).Soft o.U :=
  .of_forall fun _ _ => Button.tame (mul_nonneg (by positivity) (red_pos _).le)

lemma filed (i : Name o p) : (fold i).Filed :=
  ⟨fun m n s a => Button.press i.ok (fac n) (red s) m (i.U n) a.r,
    fun _ _ _ => Button.written,fun _ _ => rfl⟩


variable [∀ n, PPower p (D.seq n)]

lemma raw (hu : (o.digit p D).valid U) :
    ∀ᶠ j in sky o.U p, ∀ s,
      Button.Raw (fac j.n) (red s) j.m (U j.n) (fold ⟨D,U⟩ j s) := by
  obtain ⟨a,b,k⟩ := hu
  filter_upwards [(sky_n _ p).eventually k,
    (sky_M o.U p).eventually (eventually_ge_atTop (-a))] with j hj gj s
  apply Button.on ⟨inferInstance,a,b,k⟩ hj.1
  apply Button.stable hj.1 hj.2
  change 0 ≤ fac j.n * _ + fac j.n * _
  rw [← mul_add]
  exact mul_nonneg (fp _).le (by linarith)

lemma leaf (hu : (o.digit p D).valid U) : Leaf U (fold ⟨D,U⟩) :=
  (raw hu).mono fun _ h s => (h s).trace


local notation "g" n:max => physical (p : ℕ) (D.seq n)

omit [VerticalSystem] [PacketAPI] [Digit.RowAPI] in
lemma distance (hu : (o.digit p D).valid U) (hv : (o.digit p D).valid V) :
    Tendsto (fun n => (g n).dSq (U n) (V n) / fac n ^ 2 / o.R n)
      o.U.f (𝓝 ((o.digit p D).dSq U V)) := by
  refine (Scale.tendsto_dSq hu hv).congr fun n => ?_
  rw [div_div]
  congr 1
  change fac n ^ 3 * (o.M n:ℝ) = fac n ^ 2 * (fac n * (o.M n:ℝ))
  ring

omit [RowAPI] in
lemma Leaf.meter {x y} (hu : (o.digit p D).valid U) (hv : (o.digit p D).valid V)
    (hx : Leaf U x) (hy : Leaf V y) :
    Metered (crown o) (sky o.U p) x y ((o.digit p D).dSq U V) := by
  apply Crown.meter (on o) le_rfl (distance hu hv)
  filter_upwards [hx,hy] with j hj kj s
  exact ⟨(hj s).curve (fp _) (red_pos _) (kj s),
    ((g j.n).dSq_comm _ _) ▸ (kj s).curve (fp _) (red_pos _) (hj s)⟩


omit [VerticalSystem] [PacketAPI] [Digit.RowAPI] in
lemma spread (hu : (o.digit p D).valid U) (z : ℝ) :
    Tendsto (fun n => ((g n).dSq (U n) (g n).std / fac n ^ 2 -
      2*z*((g n).cost (U n) / fac n) + z^2 * (g n).mass) / o.R n)
      o.U.f (𝓝 ((o.digit p D).dSq U (o.digit p D).std - 2*z*(o.digit p D).cost U +
        z^2 * o.labScale.rate D.obj.lab)) := by
  have tc : Tendsto (fun n => (g n).cost (U n) / fac n / o.R n)
      o.U.f (𝓝 ((o.digit p D).cost U)) := by
    refine (Scale.tendsto_cost hu).congr fun n => ?_
    rw [div_div]
    congr 1
    change fac n ^ 2 * (o.M n:ℝ) = fac n * (fac n * (o.M n:ℝ))
    ring
  have tm : Tendsto (fun n => (g n).mass / o.R n)
      o.U.f (𝓝 (o.labScale.rate D.obj.lab)) := by
    simp only [mass_physical]
    exact o.labScale.tendsto_rate D.obj.lab
  refine (((distance hu Scale.valid_std).sub (tc.const_mul _)).add
    (tm.const_mul _)).congr fun n => ?_
  rw [add_div,sub_div,mul_div_assoc (2*z),mul_div_assoc (z^2)]
  rfl

lemma score (i : Name o p) (z : ℝ) :
    Metered (crown o) (sky o.U p) (fold i) (fever p _ z)
      ((samples o).sq i - 2*z*(samples o).lon i + z^2 * o.labScale.rate i.D.obj.lab) := by
  have hz : ∀ᶠ j in sky o.U p, 0 ≤ (j.m:ℝ)+z :=

    ((sky_M o.U p).eventually (eventually_ge_atTop (-z))).mono fun _ h => by linarith
  by_cases h : i.ok
  · simp only [samples,h,ite_true]
    let := h.1
    apply Crown.meter (on o) le_rfl (spread h.2 z)
    filter_upwards [hz,leaf h.2] with j hj kj s
    exact (kj s).spread (fp _) (red_pos _) (Button.trace_heat (fp _) (red_pos _) hj)
  simp only [samples,h,ite_false,mul_zero,sub_zero,zero_add]
  have tm := (o.labScale.tendsto_rate i.D.obj.lab).const_mul (z^2)
  apply Crown.meter (on o) le_rfl (v := fun n => z^2*Real.log (Nat.card (i.D.seq n)))
  · simp only [mul_div_assoc]; exact tm
  filter_upwards [hz] with j hj s
  rw [fold, Button.off h]
  have hm : 0 ≤ j.m * red s := mul_nonneg (by positivity) (red_pos _).le
  rw [show _ * (z^2 * _) = Real.log (Nat.card (i.D.seq j.n)) *
    (j.m*red s - (j.m+z)*red s)^2 by ring]
  constructor
  · exact heat_letter_curve _ (i.D.seq j.n) hm (reds_nonneg hj s)
  rw [sub_sq_comm]
  exact heat_letter_curve _ (i.D.seq j.n) (reds_nonneg hj s) hm

end Ordinary
end OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters
