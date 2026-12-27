module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.LocalEps.Output
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.LocalEps.Resonance
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.LocalEps.Coord.ToneCompare
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.LocalEps.Coord.BaseChange
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.LocalEps.EB.Comparison
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.LocalEps.Seq
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.LocalEps.GlowJoin

/-!
# Calibration by Tate shifting
-/

public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.LocalEps

open Function (Injective Surjective Bijective)
open Common Common.Hodge Module
open scoped TensorProduct BSD.ModuleTop
variable {p : Nat.Primes} {K : Base p} {b : K} {D : ColumnDisc K b}
  {V : CRep ℚ_[p] (Gp p)}

variable [Module.Finite ℚ_[p] V] [IsModuleTopology ℚ_[p] V]
  {ι : Type}

/-- Setup of a single Tone comparison. -/
structure Tuning (n : ℕ) (d : Basis ι ℚ_[p] (DR (base p) V)) (w : ι → ℤ)
    (u : Basis ι ℚ_[p] V.H1)
    (v : Basis ι ℚ_[p] (V.tateTwist p n).H1) : Prop where
  dr : IsDR (base p) V
  bk : IsBK d w u
  twist : IsBK (V := V.tateTwist p n) (d.map (DR.twist (base p) V n))
    (fun i => w i + n) v
  weights : ∀ i, 0 ≤ w i
  pos : 1 ≤ n
  regular : Regular V 1
  twist_regular : Regular (V.tateTwist p n) 1

namespace Tuning

variable {n : ℕ} {d : Basis ι ℚ_[p] (DR (base p) V)} {w : ι → ℤ}
    {u : Basis ι ℚ_[p] V.H1}
    {v : Basis ι ℚ_[p] (V.tateTwist p n).H1}
    (h : Tuning n d w u v)

include h

lemma positive_weight (i) : 0 < w i + n :=
  add_pos_of_nonneg_of_pos (h.weights i) (by have := h.pos; omega)

lemma positive : Positive (V.tateTwist p n) where
  dr := h.dr.twist n
  fil := by
    let b := d.map (DR.twist (base p) V n)
    refine bot_unique fun x hx => b.repr.injective ?_
    rw [map_zero]
    ext i
    exact (h.twist.adapted 0 x).mp hx i (h.positive_weight i)

lemma bk_zero (i) (hi : w i = 0) :
    bkExp (base p) V (Tangent.mk (base p) V (d i)) = 0 := by
  rw [← h.bk.nonpos i hi.le,
    (Tangent.mk_eq_zero ..).mpr (bkDual (base p) V (u i)).property,map_zero]

variable (c : Coord V) (D)

lemma sound (h₀ : Subsingleton (c.cube (1 : K) 0).H0) (i)
    (z : (c.cube (1 : K) 0).H1)
    (hz : c.etEquiv 0 (by simp) z = c.etLift K (u i)) :
    Tray.Sounds
      ((c.twist n).trayAt D ((p.val : K)^n) ((p.val : D.R)^n) (by simp))
      (c.trayOne D) (c.tone n D.w) (c.tone n 0) (w i)
      ((c.twist n).exp _ (1 ⊗ₜ DR.twist (base p) V n (d i))) z := by
  let e := c.etEquiv (0 : K) (by simp)
  by_cases hi : w i = 0
  swap
  · have hi' : 0 < w i := (h.weights i).lt_of_ne (Ne.symm hi)
    have hx : c.exp 1 (1 ⊗ₜ d i) = z :=
      e.injective ((c.et_exp K _).trans
        ((congrArg (c.etLift K) (h.bk.pos i hi')).trans hz.symm))
    rw [Tray.Sounds, _root_.ite_eq_right hi]
    exact (c.tone_exp n 1 _).trans hx
  have hz' : (c.etEquiv 0 (by simp)).symm (c.etLift K (u i)) = z := by
    rw [← hz,LinearEquiv.symm_apply_apply]
  have hx : c.exp (1 : K) (1 ⊗ₜ d i) = 0 := by
    exact e.injective ((c.et_exp K _).trans (((congrArg (c.etLift K)
      (h.bk_zero i hi)).trans (map_zero _)).trans (map_zero e).symm))
  rw [← h.bk.nonpos i hi.le] at hx ⊢
  rw [← hz']
  exact Tray.sounds_zero _ _ _ _ _ _
    ((c.twist n).cubeMap D.bot.toAlgHom D.bot.cont (by simp) D.bot_w)
    (c.cubeMap D.bot.toAlgHom D.bot.cont (map_one _) D.bot_w)
    hi rfl rfl ((c.tone_exp n 1 _).trans hx) (c.tone_div n D h.dr h₀ (u i))

variable [Fintype ι]
    (l : Lamp p) (H : (c.twist n).Shines l.b)

lemma card :
    Fintype.card ι = finrank ℚ_[p] V :=
  (finrank_eq_card_basis d).symm.trans h.dr.finrank_eq

lemma top_bij : Bijective (c.tone n l.b).h1 :=
  ((c.tone_arrow n l.b l.D.b_small h.dr h.bk.adapted
    (fun i k => l.fees_b n w (i,k))).quasi
      (fun ik => isUnit_iff_ne_zero.mpr (l.fees_b n w ik))).bij1

/-- Along the diagonal column: the `t^n` arrow transfers the gap at scaled twist
to the untwisted gap, up to the fee. -/
lemma diagonal (hc : c.Bright l.b)
    (ha : ClearAt (V.tateTwist p n) ((p.val : l.K)^n))
    (x : Basis ι l.K (Font (V.tateTwist p n) l.K)) (y : Basis ι l.K ((c.twist n).Vert l.b))
    (hx : ∀ i, x i = 1 ⊗ₜ DR.twist (base p) V n (d i))
    (z : Basis ι l.K (c.cube (1:l.K) 0).H1)
    (hz : ∀ i, c.etEquiv 0 (by simp) (z i) = c.etLift l.K (u i))
    (t : Basis ι l.K (c.cube 1 l.b).H1)
    (ht : ∀ i, (c.tone n l.b).h1 (H.high _ y i) = t i) :
    c.charge l.D 1 z t =
      H.beam l.D ha x y + toll p n w - n * Fintype.card ι * pitch p (ell p l.b) := by
  unfold Coord.Shines.beam
  rw [← (c.twist n).gap_trayAt _ _ ((p.val : l.D.R)^n) (by simp), ← c.gap_trayOne]
  have hb := hc.ready l.D (clear_one h.regular)
  refine Tray.gap_fee l n w h.weights h.pos
    ((c.twist n).trayAt l.D ((p.val : l.K)^n) ((p.val : l.D.R)^n) (by simp)) (c.trayOne l.D) ?_ ?_
    (c.tone n l.D.w) (c.tone n 0) (c.tone n l.b)
    (c.cubeMap_tone n l.D.bot.toAlgHom l.D.bot.cont l.D.bot_w)
    (c.cubeMap_tone n l.D.top.toAlgHom l.D.top.cont l.D.top_w)
    (c.tone_arrow n _ l.D.small h.dr h.bk.adapted (fun i k => l.fees_w n w (i,k)))
    (H.low ha x) z (H.high ((p.val : l.K)^n) y) t ?_ ht
  · rw [Coord.trayAt_eq]
    exact H.ready l.D ha
  · rw [Coord.trayOne,Coord.trayAt_eq]; exact hb
  · intro i
    rw [H.low_apply,hx]
    exact h.sound l.D c hb.bp.1 i _ (hz i)

omit h [Fintype ι] [Module.Finite ℚ_[p] V] in
private lemma font_basis :
    ∃ x : Basis ι l.K (Font (V.tateTwist p n) l.K),
      ∀ i, x i = 1 ⊗ₜ DR.twist (base p) V n (d i) :=
  ⟨(d.map (DR.twist (base p) V n)).baseChange l.K,
    fun i => by rw [Basis.baseChange_apply,Basis.map_apply]⟩

omit [Fintype ι] in
private lemma low_frame
    (hr : ClearAt (V.tateTwist p n) (1 : l.K))
    (x : Basis ι l.K (Font (V.tateTwist p n) l.K))
    (hx : ∀ i, x i = 1 ⊗ₜ DR.twist (base p) V n (d i)) (i) :
    (c.twist n).etEquiv 0 (by simp) (H.low hr x i) = (c.twist n).etLift l.K (v i) := by
  have e := h.twist.pos i (h.positive_weight i)
  rw [Basis.map_apply] at e
  rw [H.low_apply,hx]
  exact ((c.twist n).et_exp l.K _).trans (congrArg ((c.twist n).etLift l.K) e)

private lemma top_frame (y : Basis ι l.K ((c.twist n).Vert l.b)) :
    ∃ t : Basis ι l.K (c.cube 1 l.b).H1,
      (∀ i, (c.tone n l.b).h1 (H.high _ y i) = t i) ∧
      (∀ i, c.toneVert n l.b le_rfl ((c.twist n).proj 1 l.b (H.high 1 y i)) = c.proj 1 l.b (t i)) := by
  have e : ∃ t : Basis ι l.K (c.cube 1 l.b).H1, ∀ i, (c.tone n l.b).h1 (H.high _ y i) = t i :=
    ⟨(H.high _ y).map (LinearEquiv.ofBijective _ (h.top_bij c l)),
      fun i => by rw [Basis.map_apply]; rfl⟩
  obtain ⟨t,ht⟩ := e
  refine ⟨t,ht,fun i => ?_⟩
  rw [← ht,c.proj_tone,H.proj_high,H.proj_high]

omit h in
private lemma combine {n d ell dep low turn high toll de de' g : ℝ}
    (h : low = turn + toll - n * d * ell)
    (e : turn - high = de - de' + g * n) :
    low - high + n*d*dep = de - de' + n*(g + d*(dep-ell)) + toll := by
  linear_combination h + e

include H in
/-- Frame version of the finite-parameter price calculation.
Uses the diagonal and the twist's horizontal affine law. -/
lemma frames (hc : c.Bright l.b) :
    ∃ (z : Basis ι l.K (c.cube (1:l.K) 0).H1)
      (z' : Basis ι l.K ((c.twist n).cube (1:l.K) 0).H1)
      (t : Basis ι l.K (c.cube 1 l.b).H1)
      (t' : Basis ι l.K ((c.twist n).cube 1 l.b).H1),
      (∀ i, c.etEquiv 0 (by simp) (z i) = c.etLift l.K (u i)) ∧
      (∀ i, (c.twist n).etEquiv 0 (by simp) (z' i) = (c.twist n).etLift l.K (v i)) ∧
      (∀ i, c.toneVert n l.b le_rfl ((c.twist n).proj 1 l.b (t' i)) = c.proj 1 l.b (t i)) ∧
      c.charge l.D 1 z t - (c.twist n).charge l.D 1 z' t' +
          n * Fintype.card c.ι * (Band.d.val * B.depth p) =
        (delta V 1 : ℝ) - delta (V.tateTwist p n) 1 +
          n * speed (V.tateTwist p n) l + toll p n w := by
  obtain ⟨ha,ea⟩ := Tone.twist_regular (K := l.K) V n h.regular
  have hr : ClearAt _ (1 : l.K) := clear_one h.twist_regular
  obtain ⟨x,hx⟩ := font_basis (d := d) (n := n) l
  obtain ⟨y⟩ := H.vert_basis h.card
  obtain ⟨z,hz⟩ := c.et_frames l.K u
  obtain ⟨t,ht,ht'⟩ := h.top_frame c l H y
  refine ⟨z,H.low hr x,t,H.high 1 y,hz,h.low_frame c l H hr x hx,ht',?_⟩
  have he := h.diagonal c l H hc ha x y hx z hz t ht
  rw [h.card] at he
  have hf := H.beam_diff l.D x y ha hr
  rw [ea,deltaAt_one,pitch_pow,pitch_p,mul_one,pitch_one,sub_zero] at hf
  rw [← finrank_eq_card_basis c.b]
  exact combine he hf

open Filter Topology

omit h in
private lemma bound {g cost d d' s toll u v ε : ℝ}
    (h : g + cost = d - d' + s + toll)
    (e : |g - (u - v - cost)| ≤ ε / 2) (he : 0 < ε) :
    dist s ((u-d)-(v-d')-toll) < ε := by
  rw [Real.dist_eq, show s - _ = g - (u - v - cost) by linarith]
  exact e.trans_lt (half_lt_self he)

variable (T : V.ZLattice p)

/-- Calibration as an actual limit; comes via the EB price comparison.
This is where the two terms of `Lamp.correction` originate.
-/
lemma calibration :
    Tendsto ((n : ℝ) • speed (V.tateTwist p n)) atTop
      (𝓝 ((T.tau u - (delta V 1 : ℝ)) -
        (((T.tateTwist n).tau v : ℝ) - delta (V.tateTwist p n) 1) - toll p n w)) := by
  obtain ⟨c,hc⟩ := Coord.exists_mates T
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  filter_upwards [
    (Lamp.tendsto p).eventually (EB.comparison c T hc n u v (ε/2) (half_pos hε)),
    c.eventually_bright hc.integral,
    (c.twist n).eventually_shines (hc.integral.twist n) h.positive] with l e g H
  obtain ⟨z,z',t,t',hz,hz',ht,fee⟩ := h.frames c l H g
  have a := g.ready l.D (clear_one h.regular)
  have b := H.ready l.D (clear_one h.twist_regular)
  exact bound fee (e l.K l.b l.radius l.D z z' t t' a.bp b.bp a.tp b.tp hz hz' ht) hε

lemma tone :
    ((T.tateTwist n).tau v : ℝ) - delta (V.tateTwist p n) 1 =
      T.tau u - (delta V 1 : ℝ) - n * velocity (V.tateTwist p n) - toll p n w := by
  have a := Lamp.limit_eq p _ _ (h.calibration T)
  rw [map_smul,smul_eq_mul] at a
  rw [velocity,a]
  ring

end Tuning

lemma makeSlope (p : Nat.Primes) : Nonempty (Slope p) := by
  exact ⟨{
    s := velocity
    join := fun _ _ m => m.velocity_join
    seq := fun f g => velocity_seq f g
    tone := fun _ _ _ n T _ _ d w u v h hu hv hw hn hr hrn =>
      (show Tuning n d w u v from ⟨h,hu,hv,hw,hn,hr,hrn⟩).tone T
  }⟩

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.LocalEps
