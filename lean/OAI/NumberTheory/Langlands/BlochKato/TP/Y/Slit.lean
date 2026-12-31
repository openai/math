module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Pad.Excellent
public import OAI.NumberTheory.Langlands.BlochKato.TP.Pad.Rest
import OAI.NumberTheory.Langlands.BlochKato.TP.RayOps
public import OAI.NumberTheory.Langlands.BlochKato.TP.Y.Lamp

/-!
# A uniform slit on a unit-reference axis

TP Y7. Width of the cheap switch-gap band can be chosen in terms of
a fee bound and the bin count alone.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Y

open Pad

variable {P R : Type} [AddCommGroup P] [Lattice P] [Module ℝ P]
  {A : Chart P} {w : Widths} [CommRing R] {B : Budget R (Cost P)}
  {E : Point} [Module E.R R]
variable (h : Excellent A w B E) {i : Axis} (hw : w.refWidth i = 1)

include h hw

theorem dark_box_neg (a : Cost P) (ha : 1 + A.gw i a < 0) :
    B.inside.box a = ⊥ := by
  have v : B.ribbon .unit 0 a = ⊥ := by
    apply h.negative (i := i)
    intro r hr
    rw [Chart.breadth, A.wide_zero, hw, mul_one]
    exact lt_of_le_of_lt (add_le_add_left hr.2 _) ha
  rw [B.ribbon_zero_left] at v
  refine bot_unique fun x hx => ?_
  have : x.val ∈ B.wire .unit a := ⟨x.val_mem,hx⟩
  rw [v] at this
  exact AddSubgroup.mem_bot.mpr (Spectrum.Trunc.ext this)

theorem narrow_cost {d : ℝ} (hd : 0 ≤ d) {I : Band} (hi : 1 / 4 ≤ I.lo) :
    E.dime (B.wire I (d • A.unit i)) ≤
      (I.hi - I.lo) * ((1 + 4*d) * 4) := by
  have hp : I.Pos := lt_of_lt_of_le (by norm_num) hi
  let f (r : ℝ) := (1 + r⁻¹*d)*r⁻¹
  have eq (r : ℝ) (hr : r ∈ I.range) : A.density w 0 (d • A.unit i) r = f r := by
    have p := hp.pos hr
    rw [Chart.density, A.vol_eq_rest w {i}]
    have re : A.rest w {i} (0 + r⁻¹ • (d • A.unit i)) = A.rest w {i} 0 := by
      refine A.rest_congr _ fun j hj => ?_
      simp [Chart.wide, Chart.gw_unit, Finset.mem_singleton.not.mp hj]
    rw [re, A.rest_zero]
    simp [Chart.wide, Chart.gw_unit, f, -Widths.refWidth, hw, max_eq_left
      (show 0 ≤ 1 + r⁻¹*d by positivity)]
  rw [← B.ribbon_zero_left, h.mass hp, Band.integral_congr eq, ← I.integral_const]
  have c : ContinuousOn (fun r : ℝ => r⁻¹) I.range :=
    continuousOn_id.inv₀ (fun _ hr => (hp.pos hr).ne')
  refine Band.integral_mono
    ((continuousOn_const.add (c.mul continuousOn_const)).mul c)
    continuousOn_const fun r hr => ?_
  have p := hp.pos hr
  have b : r⁻¹ ≤ 4 := (inv_le_iff_one_le_mul₀ p).mpr (by linarith [hr.1])
  change (1 + r⁻¹*d)*r⁻¹ ≤ (1 + 4*d)*4
  gcongr

open Bins Cap

structure Notch (g : ℕ) (d : ℝ) where
  δ : ℝ
  pos : 0 < δ
  le : δ ≤ 1/2
  bound : (thresholds g).card * (2 * (Fintype.card Vec * (δ * ((1 + 4*d)*4)))) ≤ 1

omit h hw in
theorem Notch.exists (g : ℕ) (d : ℝ) : Nonempty (Notch g d) := by
  let t : ℝ := (thresholds g).card * (2 * (Fintype.card Vec * ((1 + 4*d)*4)))
  have p : 0 < |t| + 2 := by positivity
  refine ⟨⟨1 / (|t|+2), by positivity, ?_, ?_⟩⟩
  · exact one_div_le_one_div_of_le (by norm_num)
      (le_add_of_nonneg_left (abs_nonneg _))
  · calc
      _ = t / (|t|+2) := by dsimp only [t]; ring
      _ ≤ 1 := (div_le_one p).mpr (by linarith [le_abs_self t])

theorem Notch.cheap {g : ℕ} {d : ℝ} (n : Notch g d) (hd : 0 ≤ d) :
    Lamp.Cheap E B (d • A.unit i) g n.δ := by
  refine ⟨n.pos.le, ?_⟩
  have m := narrow_cost h hw (d := 0) le_rfl (I := mid) le_rfl
  rw [zero_smul] at m
  change E.dime (B.wire mid 0) ≤ (1/2-1/4)*((1+4*0)*4) at m
  rw [show (5:ℝ)=4+1 by norm_num]
  refine add_le_add (by linarith) (le_trans ?_ n.bound)
  gcongr
  simpa using narrow_cost h hw hd (I := slit n.δ n.pos.le) (by norm_num [slit])

end OAI.NumberTheory.Langlands.BlochKato.TP.Y
