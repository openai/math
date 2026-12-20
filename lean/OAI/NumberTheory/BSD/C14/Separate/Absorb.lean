module

public import OAI.NumberTheory.BSD.C14.Separate.Select
public import OAI.NumberTheory.BSD.C14.Separate.Quant
public import OAI.NumberTheory.BSD.C14.Separate.Challenges

/-!
# From stable price inputs to absorption by a level cut
-/

public section
noncomputable section
namespace OAI.NumberTheory.BSD.C14.Separate
open ShaFiniteness HeckeWeil.AR

variable {σ : Type*} {B : Bank σ} {S T : Finset (Addr σ)} {x z : B.X} {g : Gate}

/-- Clip `x` before taking external sum. -/
lemma clip_external (hd : Disjoint S T)
    (hz : B.On S z) (hx : B.On T x) (a b : ℝ) :
    cadd z (clip x a b) = cadd z x ⊓ shift z b ⊔ shift z a := by
  rw [clip,
    B.sup_ext hd hz (hx.inf (B.on_anchor _ b)) (B.on_anchor _ a),
    B.inf_ext hd hz hx (B.on_anchor _ b), cadd_anchor, cadd_anchor]

lemma move_clip_external (hd : Disjoint S T)
    (hz : B.On S z) (hx : B.On T x) (he : B.act g z = z) (a b : ℝ) :
    move B g (cadd z (clip x a b)) ≤ move B g (cadd z x) := by
  rw [move, move, clip_external hd hz hx, B.act_sup, B.act_inf,
    B.act_shift, B.act_shift, he]
  exact (d1_sup_right_le ..).trans (d1_inf_right_le ..)

lemma dist_clip_external (hd : Disjoint S T)
    (hz : B.On S z) (hx : B.On T x) (he : B.act g z = z) (a b : ℝ) :
    dist (cadd z (clip x a b)) (B.act g (cadd z (clip x a b))) ≤
      dist (cadd z x) (B.act g (cadd z x)) := by
  rw [clip_external hd hz hx, B.act_sup, B.act_inf,
    B.act_shift, B.act_shift, he]
  exact (dist_sup_right_le ..).trans (dist_inf_right_le ..)

private def ramp (x : B.X) (w t : ℝ) : B.X :=
  clip (shift (dil w x) (1-w*t)) 0 1

private lemma d1_ramp {w t r : ℝ} (hw : 0 < w) (hwr : 1 ≤ w*r)
    (ht : Regular x r t) :
    d1 (cadd z (ind (cut x t))) (cadd z (ramp x w t)) ≤ 1000*r := by
  have hlo : ind (cut x t) ≤ ramp x w t := by
    refine le_iff_cut.mpr fun a => ?_
    rw [cut_ind, ramp, cut_clip, cut_shift, cut_dil hw]
    split_ifs <;> try exact le_rfl
    exact antitone_cut _ ((div_le_iff₀ hw).mpr (by linarith))
  have hhi : ramp x w t ≤ ind (cut x (t-r)) := by
    refine le_iff_cut.mpr fun a => ?_
    rw [cut_ind, ramp, cut_clip, cut_shift, cut_dil hw]
    split_ifs <;> try exact le_rfl
    exact antitone_cut _ ((le_div_iff₀ hw).mpr (by linarith))
  rw [d1_of_le (cadd_mono le_rfl hlo), len_cadd, len_cadd, len_ind]
  have := len_mono hhi
  rw [len_ind] at this
  unfold Regular tail at ht
  linarith only [this,ht]

private lemma dist_sq_bound (he : B.act g z = z)
    (hx : z ≤ x) (hx' : x ≤ shift z 1) :
    dist x (B.act g x)^2 ≤ move B g x := by
  have hy := B.act_mono g hx
  have hy' := B.act_mono g hx'
  rw [B.act_shift, he] at hy'
  rw [he] at hy
  rw [move, d1_eq_sub, ← dist_inf_sup]
  have h := dist_sq_le_of_le (inf_le_left.trans le_sup_left)
    ((sup_le hx' hy').trans (shift_mono _ (le_inf hx hy)))
  rwa [one_mul] at h

private lemma transfer (hd : Disjoint S T)
    (hz : B.On S z) (hx : B.On T x) (he : B.act g z = z)
    {w t r : ℝ} (hw : 0 < w) (hwr : 1 ≤ w*r) (ht : Regular x r t) :
    let v := cadd (dil w z) (ind (cut x t))
    dist v (B.act g v)^2 ≤ w * move B g (cadd x z) + 2 * (1000*r) := by
  have fix : B.act g (dil w z) = dil w z := by rw [B.act_dil, he]
  apply (dist_sq_bound fix ?_ ?_).trans
  · apply (move_le _ _ _ (cadd (dil w z) (ramp x w t))).trans
    gcongr
    · apply (move_clip_external hd (hz.dil w) ((hx.dil w).shift _) fix ..).trans
      rw [cadd_shift_right, ← dil_cadd, cadd_comm z x, move, move,
        B.act_shift, B.act_dil, d1_shift, d1_dil hw.le]
    · exact d1_ramp hw hwr ht
  · simpa using cadd_mono (show dil w z ≤ _ from le_rfl) (ind_nonneg (cut x t))
  · rw [← cadd_anchor]
    exact cadd_mono le_rfl (inCap_ind _).2

lemma Market.absorbs {u : Param} {s : Seed} {V : Type*} (M : Market B V)
    (m : Gauge B) (hs : s.Active u) (e : Separator u B)
    {p : V → B.X} (hp : Input B e.I p)
    {t : ℝ} (ht : Regular (M.price e.I p) (1/u.X) t)
    (he : e.X = cut (M.price e.I p) t)
    (h : ∀ c : Probe u, Disjoint e.I c.J → ∀ v,
      move B (c.gate e.y) (cadd (p v) (c.score s m)) ≤ 3 * τ u) :
    e.Absorbs m.toMeter := by
  intro J hd α r hr hr' f
  let c : Probe u := ⟨J, α, r, hr, hr', f⟩
  have hm := M.move_external hp hd (c.score_on s m) (c.neutral s m) (c.on e.sub) (h c hd)
  let w := u.X * s.β
  have hw : 0 < w := mul_pos u.X_pos s.β_pos
  have hwr : 1 ≤ w * (1/u.X) := by unfold w; money only
  have fix : B.act (c.gate e.y) (c.score s m) = _ := c.act_fix s m (hd.mono_left e.sub) _
  have eq : dil w (c.score s m) = dil u.X (m.read r) := by
    rw [Probe.score, normRead, dil_dil hw.le (inv_nonneg.mpr s.β_pos.le)]
    rw [show w * s.β⁻¹ = u.X by simp [w, s.β_pos.ne']]
  dsimp only
  rw [he, ← eq]
  apply le_of_sq_le_sq _ (Real.rpow_nonneg u.X_pos.le _)
  apply (transfer (disjoint_bits.mpr hd.symm) (c.score_on s m) (M.supp hp) fix hw hwr ht).trans
  apply (add_le_add (mul_le_mul_of_nonneg_left hm hw.le) le_rfl).trans
  unfold w
  money only [hs]

end OAI.NumberTheory.BSD.C14.Separate
