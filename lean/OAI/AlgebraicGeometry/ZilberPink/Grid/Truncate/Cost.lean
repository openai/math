module

public import OAI.AlgebraicGeometry.ZilberPink.Grid.Truncate.Interval
import OAI.AlgebraicGeometry.ZilberPink.Grid.Active.Absolute
import OAI.NumberTheory.Transcendence.PeriodBounds.Arena.CalculusProofs
import OAI.NumberTheory.Transcendence.PeriodBounds.LawsProofs

/-!
Hot test after clipping.

This follows the Hodge grid (§§L1–3) and wire calculus (§F) of the Zilber–Pink
manuscript and uses the formalization of *Arithmetic estimates*.
-/

@[expose] public noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink.Grid.Clip
open OAI.NumberTheory.Transcendence.PeriodBounds

attribute [local instance] OAI.NumberTheory.Transcendence.PeriodBounds.Arena.Facts.holds
open Arena StateSpace Tuning
open scoped Alphabet
attribute [local instance] OAI.NumberTheory.Transcendence.PeriodBounds.StateLaws.holds

open OAI.NumberTheory.Transcendence.Schanuel.Circuit

variable (e : Engine)
def due (x y : R e) := √((x.D y).toReal)

private def up (x : R e) (K : DigitBand (Unit × Bool)) := e.arena.shift (x.restrict K) (1/4)

private lemma upLower (x : R e) (K) : Lower (1/2) (up e x K) := by
  rw [show (1:ℝ)/2 = ScaleCap.l + 1/4 by norm_num [ScaleCap]]
  exact ((caps_restrict K x).shift _).lower

private lemma disperse : ∃ c : ℕ, ∀ (e : Engine) (x : P e) (y : R e), OK x → OK y → ∀ K,
    displacement id (up e y K) (x.restrict K) ≤ c + due e (leftFin x) y := by
  obtain ⟨n,h⟩ := halfbound
  obtain ⟨c,r⟩ := exists_nat_ge √(n:ℝ)
  refine ⟨c,fun e x y hx hy K => ?_⟩
  let z := leftFin x
  have h₁ : defect id (up e y K) (up e z K) ≤ (z.D y).toReal := by
    rw [up,up,defect_shift]
    apply (ENNReal.ofReal_le_iff_le_toReal (Ds_lt_top le_rfl (leftOK x hx).1 hy.1).ne).mp
    simpa [Arena.D,z] using D_restrict_le 0 z y K
  have h₂ : defect id (up e z K) (x.restrict K) ≤ n := by
    have eq : up e z K = (x.sliceHigh half).restrict K := by
      unfold z
      rw [up,leftFin,restrict_rebase wh.symm,shift_shift]
      norm_num [ScaleCap,Therm.top,half]
    rw [eq]
    exact h e x hx K
  refine le_trans ?_ (add_le_add_left r _)
  rw [add_comm]
  unfold due
  apply le_of_sq_le_sq _ (by positivity)
  rw [add_sq,Real.sq_sqrt (by positivity),Real.sq_sqrt (by positivity)]
  refine le_trans ?_ (add_le_add_left (le_add_of_nonneg_right (by positivity)) _)
  have ds := displacement_sq_le id (upLower e y K) (caps_restrict K x).upper (by norm_num [Therm.unit])
  rw [show 2 * (Therm.unit.u - 1/2) = 1 by norm_num [Therm.unit],one_mul] at ds
  exact ds.trans ((defect_comp id (AddMonoidHom.id _) _ _ _).trans (add_le_add h₁ h₂))

private lemma jump {X : Type} [AddCommGroup X] (a x y : e.arena X) :
    displacement id a x ≤ displacement id a y + 2 * dist y x := by
  apply (dist_triangle4 _ (run (shear id) (pack a y)) (pack a y) _).trans
  rw [dist_run,dist_pack_left,dist_pack_left,dist_comm x y]
  exact le_of_eq (by unfold displacement; ring)

private lemma mux_dial (j : ℕ) (x : P e) : Activity.mux e j x = x.dial (j * Real.log 2) := by
  rw [Activity.mux,dial,dialMatrix,tick_nat,Real.exp_nat_mul,Real.exp_log (by norm_num)]
  congr 1
  ext i j
  simp [Matrix.diagonal_apply,Matrix.one_apply,show Digit.val=2 from rfl]

def slash (j : ℕ) (i : Bool) := (stripe e i).dial (j * Real.log 2)

def total (j : ℕ) (y : R e) :=
  due e (slash e j true) y + due e (slash e j false) y + due e (stem e) y

private lemma charges : ∃ c : ℕ, ∀ e j K y, OK y →
    Activity.charge e j K (up e y (K.all _)) ≤ c + total e j y := by
  obtain ⟨n,p⟩ := disperse
  obtain ⟨m,q⟩ := lamp_step
  refine ⟨n+n+n+2*m,fun e j K y hy => ?_⟩
  let k := K.all (Unit × Bool)
  have a (i) :
      displacement id (up e y k) ((Activity.mux e j (beacon e i)).restrict k) ≤
        n + due e (slash e j i) y := by
    rw [mux_dial,slash,stripe]
    let w := j * Real.log 2
    have h := left_act (beacon e i) (g := dialMatrix _ w) (by
      unfold dialMatrix
      rw [Matrix.det_smul]
      convert mul_ne_zero (pow_ne_zero _ (Real.exp_pos w).ne') ((Matrix.det_one (n := Unit × Bool) (R := ℝ)).trans_ne one_ne_zero))
    change leftFin ((beacon e i).dial w) = (leftFin (beacon e i)).dial w at h
    unfold w at h
    rw [← h]
    exact p _ _ _ ⟨localized_dial _ (beaconOK e i).1,Maxwell.dial (beaconOK e i).2 _⟩ hy _
  refine (add_le_add (add_le_add (a true) (a false))
    ((jump e _ _ _).trans (add_le_add (p e _ _ (lampOK e) hy k)
      (mul_le_mul_of_nonneg_left (q e k) (by norm_num))))).trans ?_
  rw [total,stem]
  push_cast
  exact le_of_eq (by ring)

open Filter Topology

theorem hot : ∃ P : ℕ, ∀ (e : Engine) (j : ℕ) (β : ℝ) (_ : 0 ≤ β)
    (_ : j * Real.log 2 ≤ 2 * e.k^β)
    (C : Region) (_ : C.hi ≤ 0)
    (_ : (-(C.lo:ℝ) + C.len) * Real.log 2 ≤ (1 - β) * Real.log e.k)
    (y : R e), OK y →
    ScaleCap.u * width (Labels (C.all (Unit × Bool))) - e.arena.length (y.restrict (C.all _)) ≤
      √(Real.log e.k) * (P + 8 * total e j y) := by
  obtain ⟨N,h⟩ := Activity.absolute
  obtain ⟨m,hc⟩ := charges
  refine ⟨N+8*m, fun e j β b v C hi cl y hy => ?_⟩
  let B := C.all (Unit × Bool)
  choose K kn crop bound using h e j β b v C hi cl
  let f n := (K n).all (Unit × Bool)
  have k : Tendsto f atTop atTop :=
    tendsto_atTop.2 fun X => X.eventually_radial.mono fun n h => h.trans (kn n)
  -- cf. PeriodBounds CuspComparison/Thin
  have g : Tendsto (fun n => (AmbientSpace.embed ScaleCap (y.restrict (f n))).restrict B)
      atTop (𝓝 (y.restrict B)) := by
    rw [tendsto_iff_dist_tendsto_zero]
    exact squeeze_zero (fun _ => dist_nonneg)
      (fun _ => AmbientSpace.dist_restrict B (AmbientSpace.embed_lives _) y.lives)
      (tendsto_iff_dist_tendsto_zero.mp ((tendsto_restrict y).comp k))
  apply le_of_tendsto (tendsto_const_nhds.sub ((e.arena.continuous_length.tendsto _).comp g))
  refine .of_forall fun n => ?_
  have a := bound n _ (Lower.mono (upLower e y (f n)) (by norm_num))
  have d : DigitBand.crop (crop n) (up e y (f n)) =
      e.arena.shift ((AmbientSpace.embed ScaleCap (y.restrict (f n))).restrict B) (1/4) := by
    have le : B ≤ f n := crop n
    rw [AmbientSpace.restrict_le_embed le]
    unfold up DigitBand.crop
    rw [Arena.gradeK_shift,Arena.gradeQ_shift]
  rw [d,length_shift] at a
  refine le_trans ?_ (a.trans ?_)
  · dsimp only [ScaleCap,Function.comp_apply,B]
    exact le_of_eq (by ring)
  · push_cast
    exact mul_le_mul_of_nonneg_left (by linarith only [hc e j (K n) y hy]) (by positivity)

end OAI.AlgebraicGeometry.ZilberPink.Grid.Clip
