module

public import OAI.Analysis.AsymptoticField.Trajectory.Definition
public import OAI.Analysis.AsymptoticField.Flow.Lyap
import OAI.Analysis.AsymptoticField.Trajectory.Basic
import OAI.Analysis.AsymptoticField.MVT
import OAI.Analysis.AsymptoticField.Chain
import OAI.Analysis.AsymptoticField.DirectionalJets
import OAI.Analysis.AsymptoticField.JetScale
import OAI.Analysis.AsymptoticField.Tropical.NormRules

/-!
# Stability in moving coordinates

Push a curve with a tangent along it; in the case of a Trail, leave
the log gauge fixed. We transfer errors pointwise: for a position,
just pay the transport error of the chart itself, plus the chart's
spatial differential times the original error. For the tangent,
the spatial differential of the transport error plays the parallel
role. Here we have in addition a term involving two spatial
derivatives of the chart and the *position* error.

No need for globally defined inverse coordinates. We use only
spatial regularity of both vector fields; see `Flow.Lyap` for
the key commutation calculation.

Two levels of results:
* push along an approximate change of frames and transfer Calm;
* exact moving frame (`Tether`): deduce stability against small
  velocity errors.
-/

open OAI.Analysis.AsymptoticField.Flow
open scoped OAI.Analysis.NormEstimates

namespace OAI.Analysis.AsymptoticField

@[expose] public noncomputable section
namespace Trajectory

open Set Filter
open scoped FastCol

variable [Scale]

namespace Push

abbrev Field := 𝓡 → AsymptoticVector3 → AsymptoticVector3

/-- Spatial Jacobian applied to a tangent vector. -/
abbrev J (g : Field) (t) (x h : AsymptoticVector3) := dirDerivWithin univ h (g t) x

/-- Transport error, spacetime change of coordinates
`(t, x) → (t, g t x)` from field `u` to field `v`. -/
def discrepancy (g u v : Field) (t : 𝓡) (x : AsymptoticVector3) :=
  dirDerivWithin univ (1, u t x) (Function.uncurry g) (t, x) - v t (g t x)

/-- Forward and backward derivative costs at a point. -/
structure Jacobian (g : Field) (t : 𝓡) (x : AsymptoticVector3) (P : ℝ) : Prop where
  one_le : 1 ≤ P
  forward (h) : ‖J g t x h‖ ≤ P * ‖h‖
  backward (h) : ‖h‖ ≤ P * ‖J g t x h‖
  second (h k : AsymptoticVector3) : ‖dirDerivWithin univ h
    (dirDerivWithin univ k (g t)) x‖ ≤ P * ‖h‖ * ‖k‖

/-- Pointwise transfer cost. -/
structure Error (g u v : Field) (t : 𝓡) (x : AsymptoticVector3) (B : ℝ) : Prop where
  du : RegularAt (u t) x
  dv : RegularAt (v t) (g t x)
  value : ‖discrepancy g u v t x‖ ≤ B
  diff (h : AsymptoticVector3) : ‖dirDerivWithin univ h (discrepancy g u v t) x‖ ≤ B * ‖h‖

abbrev cost (P ε B : ℝ) := max B (P * ε) * P

/-- The chart should be regular along the curve. -/
def Regular (g : Field) (I : Set 𝓡) (x : 𝓡 → AsymptoticVector3) :=
  ∃ U, IsOpen U ∧ RegularOn (Function.uncurry g) U ∧ ∀ t ∈ I, (t, x t) ∈ U

end Push

open Push

/-- Moving coordinates of a position. -/
def CCurve.map (x : CCurve AsymptoticVector3) (g : Field) : CCurve AsymptoticVector3 where
  val t := g t (x t)
  d t := dirDerivWithin univ (1, x.d t) (Function.uncurry g) (t, x t)

/-- Moving coordinates of a tangent along x. -/
def CCurve.push (x : CCurve AsymptoticVector3) (g : Field)
    (y : CCurve AsymptoticVector3) : CCurve AsymptoticVector3 where
  val t := J g t (x t) (y t)
  d t := dirDerivWithin univ ((1, x.d t), y.d t)
    (fun p => J g p.1.1 p.1.2 p.2) ((t, x t), y t)

/-- Trail in moving coordinates. -/
def CTrail.map (p : CTrail) (g : Field) : CTrail where
  x := p.x.map g
  y := p.x.push g p.y
  h := p.h

section

variable {I : Set 𝓡} {x y : CCurve AsymptoticVector3} {p : CTrail} {g u v : Field}
  {P ε B M : ℝ} {t : 𝓡}

theorem Push.Regular.at_point (r : Regular g I x) (ht : t ∈ I) :
    RegularAt (Function.uncurry g) (t, x t) := by
  obtain ⟨_, ho, h, hm⟩ := r
  exact h.regAt (ho.mem_nhds (hm t ht))

/-! ## Regularity of pushforward curves -/

section
variable {X Y : Type} {X₀ Y₀ : ℕ → Type} [Model X X₀] [Model Y Y₀]
  [NormedAddCommGroup X] [NormedAddCommGroup Y] [NormedSpace 𝓡 X] [NormedSpace 𝓡 Y]

private theorem trace_comp {f : X → Y} {a : CCurve X} (ha : a.Reg I)
    {U} (ho : IsOpen U) (hf : RegularOn f U) (hs : ∀ t ∈ I, a t ∈ U) :
    CCurve.Reg ⟨fun t => f (a t), fun t => dirDerivWithin univ (a.d t) f (a t)⟩ I := by
  refine ⟨hf.ni.comp ha.ni hs, ?_, fun t ht => ?_⟩
  · exact (hf.cdir ho).ni.comp (ha.ni.prod ha.ni_d) fun t ht => ⟨hs t ht, trivial⟩
  · exact ((hf.regAt (ho.mem_nhds (hs t ht))).cdat _).along (ha.deriv t ht)

private theorem trace_prod {a : CCurve X} {b : CCurve Y} (ha : a.Reg I) (hb : b.Reg I) :
    CCurve.Reg ⟨fun t => (a t, b t), fun t => (a.d t, b.d t)⟩ I :=
  ⟨ha.ni.prod hb.ni, ha.ni_d.prod hb.ni_d, fun t ht => (ha.deriv t ht).prodMk (hb.deriv t ht)⟩

private theorem trace_time : CCurve.Reg ⟨id, fun _ => (1 : 𝓡)⟩ I :=
  ⟨.id, .const _, fun t _ => hasDerivWithinAt_id t I⟩

end

theorem CCurve.Reg.map (hx : x.Reg I) (r : Push.Regular g I x) :
    (x.map g).Reg I := by
  obtain ⟨_, ho, h, hm⟩ := r
  exact trace_comp (trace_prod trace_time hx) ho h hm

theorem CCurve.Reg.push (hx : x.Reg I) (r : Push.Regular g I x) (hy : y.Reg I) :
    (x.push g y).Reg I := by
  obtain ⟨_, ho, h, hm⟩ := r
  exact trace_comp (trace_prod (trace_prod trace_time hx) hy)
    (ho.prod isOpen_univ) (Material.reg_tangent ho h) fun t ht => ⟨hm t ht, trivial⟩

/-! ## Error identities -/

namespace Push
open Material

theorem map_err_eq (r : RegularAt (Function.uncurry g) (t, x t)) :
    (x.map g).d t - v t (x.map g t) =
      discrepancy g u v t (x t) + J g t (x t) (x.d t - u t (x t)) := by
  change dirDerivWithin univ (1, x.d t) _ _ - _ = _
  rw [Material.dirDerivWithin_drift (u t) r]
  exact add_sub_right_comm ..

theorem push_err_eq (r : RegularAt (Function.uncurry g) (t, x t))
    (du : RegularAt (u t) (x t)) (dv : RegularAt (v t) (g t (x t)))
    (l : 𝓡) :
    (x.push g y).d t + l • x.push g y t - clin v (x.map g) t (x.push g y t) =
      dirDerivWithin univ (y t) (discrepancy g u v t) (x t)
      + J g t (x t) (y.d t + l • y t - clin u x t (y t))
      + dirDerivWithin univ (x.d t - u t (x t)) (dirDerivWithin univ (y t) (g t)) (x t) := by
  have e : dirDerivWithin univ (y t) (discrepancy g u v t) (x t) =
      dirDerivWithin univ (y t) (rate t (u t) g) (x t) -
      clin v (x.map g) t (x.push g y t) := by
    rw [clin_eq_dirDerivWithin]
    exact (((Material.rate_regular r du).cdat _).sub
      (((slice r).cdat _).after (v t) dv)).eqn
  rw [e, show (x.push g y).d t = _ from (Material.cdat_tangent r du (y t) _ _).eqn,
    clin_eq_dirDerivWithin u, J, add_sub_right_comm (y.d t),
      dirDerivWithin_add_dir, dirDerivWithin_smul_dir,
    show dirDerivWithin univ (y t) (g t) (x t) = x.push g y t from rfl]
  abel

theorem push_err_le (r : RegularAt (Function.uncurry g) (t, x t))
    (j : Jacobian g t (x t) P) (e : Error g u v t (x t) B)
    (ex : ‖x.d t - u t (x t)‖ ≤ ε) {l : 𝓡}
    (ey : ‖y.d t + l • y t - clin u x t (y t)‖ ≤ ε * ‖y t‖) :
    ‖(x.push g y).d t + l • x.push g y t - clin v (x.map g) t (x.push g y t)‖ ≤
      cost P ε B * ‖x.push g y t‖ := by
  rw [push_err_eq r e.du e.dv]
  have hb : ‖y t‖ ≤ P * ‖x.push g y t‖ := j.backward _
  have hn := (norm_nonneg _).trans e.value
  unfold cost
  refine um_add (um_add ?_ ?_) ?_
  · exact (e.diff _).trans (by trop [hb, j.one_le, hn, ex])
  · exact (j.forward _).trans (by trop [hb, j.one_le, hn, ex, ey])
  · exact (j.second _ _).trans (by trop [hb, j.one_le, hn, ex])

end Push

/-! ## Estimates in moving coordinates -/

theorem CCurve.Tracks.map (hx : x.Tracks I ε u) (r : Push.Regular g I x)
    (j : ∀ t ∈ I, Jacobian g t (x t) P) (e : ∀ t ∈ I, Error g u v t (x t) B) :
    (x.map g).Tracks I (cost P ε B) v := by
  refine ⟨hx.toReg.map r, fun t ht => ?_⟩
  rw [map_err_eq (u := u) (r.at_point ht)]
  have d := (e t ht).value
  have a := (j t ht).one_le
  unfold cost
  refine um_add ?_ ?_
  · trop [d, a, hx.err t ht]
  · exact ((j t ht).forward _).trans (by trop [d, a, hx.err t ht])

theorem CCurve.Linearizes.push (hy : y.Linearizes I ε (clin u x))
    (hx : x.Tracks I ε u) (r : Push.Regular g I x)
    (j : ∀ t ∈ I, Jacobian g t (x t) P) (e : ∀ t ∈ I, Error g u v t (x t) B) :
    (x.push g y).Linearizes I (cost P ε B) (clin v (x.map g)) := by
  refine ⟨hx.toReg.push r hy.toReg, fun t ht => ?_⟩
  simpa only [zero_smul, add_zero] using push_err_le (l := 0) (y := y) (r.at_point ht)
    (j t ht) (e t ht) (hx.err t ht) (by rw [zero_smul, add_zero]; exact hy.err t ht)

theorem CCurve.Tracks.calm_of_map (hx : x.Tracks I ε u) (i : I.OrdConnected)
    (r : Push.Regular g I x) (j : ∀ t ∈ I, Jacobian g t (x t) P)
    (e : ∀ t ∈ I, Error g u v t (x t) B)
    (c : (x.map g).Calm I (cost P ε B) v M) :
    x.Calm I ε u (P ^ 2 * M) := by
  intro s hs t ht y hy
  have sub := i.uIcc_subset hs ht
  have r' : Push.Regular g (uIcc s t) x := by
    obtain ⟨_, ho, h, hm⟩ := r
    exact ⟨_, ho, h, fun t ht => hm t (sub ht)⟩
  have key := c s hs t ht _ (hy.push (hx.mono sub) r'
    (fun t ht => j t (sub ht)) (fun t ht => e t (sub ht)))
  have a : ‖x.push g y s‖ ≤ P * ‖y s‖ := (j s hs).forward _
  have b : ‖y t‖ ≤ P * ‖x.push g y t‖ := (j t ht).backward _
  -- Wrap the mapped estimate with the Jacobian bounds. Handle
  -- zero first as we didn't require nonnegativity of M.
  rcases (norm_nonneg (x.push g y s)).eq_or_lt with he | he
  · have d : ‖y s‖ ≤ P * ‖x.push g y s‖ := (j s hs).backward _
    rw [← he, mul_zero] at key d
    rw [le_antisymm d (norm_nonneg _), mul_zero]
    trop [b, (j t ht).one_le, key]
  · have hm : 0 ≤ M := nonneg_of_mul_nonneg_left ((norm_nonneg _).trans key) he
    trop [key, a, b, hm, (j t ht).one_le]

theorem CTrail.Along.map (hp : p.Along I ε u) (r : Push.Regular g I p.x)
    (j : ∀ t ∈ I, Jacobian g t (p.x t) P) (e : ∀ t ∈ I, Error g u v t (p.x t) B) :
    (p.map g).Along I (cost P ε B) v := by
  refine ⟨hp.track.map r j e, hp.track.toReg.push r hp.y_reg, hp.h_reg, ?_, ?_⟩
  · intro t ht h
    have a : ‖p.y t‖ ≤ P * ‖(p.map g).y t‖ := (j t ht).backward _
    rw [h, norm_zero, mul_zero, norm_le_zero_iff] at a
    exact hp.ne t ht a
  · exact fun t ht => push_err_le (r.at_point ht) (j t ht) (e t ht)
      (hp.track.err t ht) (hp.err t ht)

end

/-! ## Stability from a tether

With zero velocity, a small relative derivative can't amplify.
Thus an exact moving frame gives stability for both the frame velocity
and any nearby velocity.
-/

theorem CCurve.calm_zero {a b : 𝓡} (x : CCurve AsymptoticVector3)
    {ε : ℝ} (h : 0 ≤ ε) (gap : ε * ‖a - b‖ < 1) :
    x.Calm (uIcc a b) ε 0 1 := by
  intro s hs t ht y hy
  have gap' : ε * ‖t - s‖ < 1 := by
    rw [norm_sub_rev] at gap
    exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left
      (norm_le_norm_of_abs_le_abs (abs_sub_le_of_uIcc_subset_uIcc (uIcc_subset_uIcc hs ht))) h) gap
  rw [one_mul]
  exact (hy.ni.small_gronwall hy.deriv
    (fun r hr => by simpa [clin] using hy.err r hr) h gap').1

namespace Tether

open scoped Topology

variable {G u v : 𝓡 → AsymptoticVector3 → AsymptoticVector3}
  {S : Set (𝓡 × AsymptoticVector3)} {P ε : ℝ}
variable {x : CCurve AsymptoticVector3} {a b : 𝓡}
variable {t : 𝓡} {z : AsymptoticVector3}

theorem regular {I : Set 𝓡} (c : Tether G u S P) (hs : ∀ t ∈ I, (t, x t) ∈ S) :
    Push.Regular G I x :=
  let ⟨_, ho, sub, r⟩ := c.reg
  ⟨_, ho, r, fun t ht => sub (hs t ht)⟩

theorem jacobian (c : Tether G u S P) (hz : (t, z) ∈ S) :
    Jacobian G t z P :=
  ⟨c.one_le, c.forward hz, c.backward hz, c.second hz⟩

theorem error (c : Tether G u S P) (hz : (t, z) ∈ S) :
    Error G u 0 t z 0 := by
  have e : discrepancy G u 0 t =ᶠ[𝓝 z] (fun _ => 0) := by
    filter_upwards [c.advect hz] with y hy
    rw [discrepancy, Pi.zero_apply, Pi.zero_apply, sub_zero]
    exact hy
  refine ⟨c.space hz, RegularAt.const _, by rw [e.eq_of_nhds, norm_zero], fun h => ?_⟩
  rw [← cds_singleton, cds_congr_nhds e, cds_singleton, dirDerivWithin_const, norm_zero, zero_mul]

theorem map_d (c : Tether G u S P) (ht : (t, x t) ∈ S) :
    (x.map G).d t = dirDerivWithin univ (x.d t - u t (x t)) (G t) (x t) := by
  obtain ⟨_, ho, sub, r⟩ := c.reg
  exact (Material.dirDerivWithin_drift (u t) (r.regAt (ho.mem_nhds (sub ht))) _).trans
    (by rw [Material.rate, (c.advect ht).self_of_nhds, zero_add])

theorem drift
    (c : Tether G u S P)
    (hx : x.Tracks (uIcc a b) ε v)
    (hs : ∀ t ∈ uIcc a b, (t, x t) ∈ S)
    (hu : ∀ t ∈ uIcc a b, VGap u v ε t (x t)) :
    ‖G a (x a) - G b (x b)‖ ≤ P * ε * ‖a - b‖ := by
  have m := hx.toReg.map (c.regular hs)
  rw [norm_sub_rev, norm_sub_rev a, mul_comm (P * ε)]
  refine m.ni.norm_sub_le' m.deriv (fun t ht => ?_)
  rw [c.map_d (hs t ht)]
  exact (c.forward (hs t ht) _).trans (mul_le_mul_of_nonneg_left
    (um_trans' (hx.err t ht) (hu t ht).1) (zero_le_one.trans c.one_le))

theorem calm
    (c : Tether G u S P)
    (hx : x.Tracks (uIcc a b) ε v)
    (hs : ∀ t ∈ uIcc a b, (t, x t) ∈ S)
    (hu : ∀ t ∈ uIcc a b, VGap u v ε t (x t))
    (small : P ^ 2 * ε * ‖a - b‖ < 1) :
    x.Calm (uIcc a b) ε v (P ^ 2) := by
  have hP := zero_le_one.trans c.one_le
  have hε := (norm_nonneg _).trans (hu _ left_mem_uIcc).1
  have hu' := hx.vgap (fun t ht => (hu t ht).symm)
  rw [← mul_one (P ^ 2)]
  refine (hu'.calm_of_map ordConnected_uIcc (c.regular hs)
    (fun t ht => c.jacobian (hs t ht)) (fun t ht => c.error (hs t ht)) ?_).vgap hu
  rw [show cost P ε 0 = P ^ 2 * ε by
    rw [cost, max_eq_right (mul_nonneg hP hε)]
    ring]
  exact CCurve.calm_zero _ (mul_nonneg (sq_nonneg _) hε) small

end Tether

/-! ## Constructing a tether from a velocity and its flow -/

open Function Metric
open scoped Topology

private lemma first {f : AsymptoticVector3 → AsymptoticVector3} {x : AsymptoticVector3} {C : ℝ}
    (j : JetBound (closedBall 0 C⁻¹) f x C) (hc : 1 ≤ C) (v) :
    ‖dirDerivWithin univ v f x‖ ≤ C ^ 3 * ‖v‖ := by
  refine (j.dirDerivWithin_ball (inv_pos.mpr (zero_lt_one.trans_le hc)) v).norm.trans ?_
  rw [div_inv_eq_mul, ← sq, mul_comm _ ‖v‖]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hc (by decide)) (norm_nonneg _)

/-- Use the inverse flow g as moving coordinates, on a common domain.
Works also on an exterior annulus with better chart bounds. -/
theorem Tether.of_chart
    {f g u : 𝓡 → AsymptoticVector3 → AsymptoticVector3}
      {I : Set 𝓡} {U : Set AsymptoticVector3} {C : ℝ} {S}
    (oi : IsOpen I) (ou : IsOpen U) (sub : S ⊆ I ×ˢ U)
    (hc : 1 ≤ C)
    (reg : RegularOn (uncurry g) (I ×ˢ U))
    (jf : ∀ t ∈ I, ∀ x ∈ U, JetBound (closedBall 0 C⁻¹) (uncurry f) (t, x) C)
    (jg : ∀ t ∈ I, ∀ x ∈ U, JetBound (closedBall 0 C⁻¹) (uncurry g) (t, x) C)
    (space : ∀ t ∈ I, ∀ x ∈ U, RegularAt (u t) x)
    (inv : ∀ t ∈ I, MapsTo (f t) U U ∧ MapsTo (g t) U U ∧ InvOn (g t) (f t) U U)
    (ode : ∀ t ∈ I, ∀ x ∈ U, HasDerivAt (fun s => f s x) (u t (f t x)) t) :
    Tether g u S (C ^ 3) := by
  have h := Lyap.from_inv oi ou reg space
    (fun t ht =>
      let k := inv t ht
      ⟨k.2.2.bijOn k.1 k.2.1, k.2.2.1⟩)
    ode
  have hp := inv_pos.mpr (zero_lt_one.trans_le hc)
  have slice : MapsTo (fun y : AsymptoticVector3 => ((0 : 𝓡), y))
    (closedBall 0 C⁻¹) (closedBall 0 C⁻¹) :=
    fun _ hy => by simpa [mem_closedBall_zero_iff] using hy
  have j {t x} (ht : t ∈ I) (hx : x ∈ U) : JetBound (closedBall 0 C⁻¹) (g t) x C :=
    (jg t ht x hx).right slice
  refine ⟨one_le_pow₀ hc, ⟨_, oi.prod ou, sub, reg⟩, ?_,
    fun _ _ hx => h.space (sub hx), ?_, ?_, ?_⟩
  · exact fun _ _ hx => h.advects (sub hx)
  · intro t x hx
    exact first (j (sub hx).1 (sub hx).2) hc
  · intro t x hx v
    obtain ⟨ht, hx⟩ := sub hx
    have j := j ht hx
    have k : JetBound _ (f t) _ _ := (jf _ ht _ ((inv _ ht).2.1 hx)).right slice
    have left : dirDerivWithin univ (dirDerivWithin univ v (g t) x) (f t) (g t x) = v := by
      rw [← k.reg.cdr.dirDerivWithin_after j.reg.cdr]
      have e : (fun y => f t (g t y)) =ᶠ[𝓝 x] fun y => y :=
        eventually_of_mem (ou.mem_nhds hx) fun _ hy => (inv _ ht).2.2.2 hy
      exact (cds_congr_nhds e [v]).trans (dirDerivWithin_id_univ _)
    exact (congrArg norm left.symm).trans_le (first k hc _)
  · intro t x hx v w
    have j := j (sub hx).1 (sub hx).2
    exact ((j.dirDerivWithin_ball hp w).dirDerivWithin_ball hp v).norm.trans_eq (by
      simp only [div_inv_eq_mul]
      ring)

end Trajectory

end

end OAI.Analysis.AsymptoticField
