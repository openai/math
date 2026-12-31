module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.FacetLock
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.FacetEaves
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.AxK.ExteriorEllAxialKAPI
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseSupNorm
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.KArith

/-!
# The two separator graphs

`peak`, the top graph suggested by the layers of pencils, and
`cut`, slightly modified for some extra room (*below* the pole).
See ADS `rgeo`, `Eaves`. We give some elementary range,
representation and symmetry properties.

Also, by working at sufficiently small scale both become very
gentle when viewed in unscaled coordinates. These estimates hold
globally thanks to our choice of extension near small radius.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.Wallet

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section

noncomputable section

open scoped KArith

open Ultra ZoomCalc
open AxK Zinc

section
variable [Zoom]

open OfScientific in
theorem digit {m : ℕ} {s : Bool} {e : ℕ} :
    Reads (ofScientific m s e : K) (fun [_] => (ofScientific m s e : ℝ)) := by
  have h := Reads.real (ofScientific m s e)
  erw [NNRatCast.toOfScientific_def, map_nnratCast] at h
  exact h

theorem models_lat [AxK.Theory] : Models (lat (A := K)) lat := by
  intro x hx y ry
  exact (ry.apply 3).div ((Reads.ofNat 2).max (model_srad hx ry))
    (by positivity)

variable [Grain] [Peaks]

theorem peak_shell {x : KV 4} (hx : 2 ≤ srad x) :
    peak x = Peaks.peakK (sdir x 2) := by
  change Peaks.peakK (x 3 / max 2 (srad x)) = Peaks.peakK (_⁻¹ * x 3)
  rw [max_eq_right hx, div_eq_inv_mul]

variable [Peaks.OK]

theorem models_peakK : Models Peaks.peakK Peaks.peakR := by
  intro z _ z' rz
  have h := rz.abs
  have h₁ := Peaks.OK.mid.models (Set.mem_univ _) h
  have h₂ := Peaks.OK.wall.models (Set.mem_univ _) h
  exact (h₁.max h₂).max (.real _)

variable [AxK.Theory]

theorem models_peak : Models peak (fun x => Peaks.peakR (lat x)) := by
  intro x hx y h
  exact models_peakK (Set.mem_univ _) (models_lat hx h)

theorem models_cut : Models cut cutRaw := by
  intro x hx y h
  have hp := Reads.real Grain.p
  have hp' : K.real Grain.p ≠ 0 := (map_ne_zero _).mpr Grain.pos.ne'
  have u := (Reads.one.sub ((models_lat hx h).pow 2)).div (hp.pow 2) (pow_ne_zero _ hp')
  unfold cut cutRaw shape
  refine Reads.add (.mul (.sub digit (digit.mul (.real _))) (.sub .one ?_))
    (.mul (.sub (models_peak hx h) (hp.pow 30)) ?_)
  all_goals exact Reads.zero.max (.min .one
    ((u.sub (digit.pow 2)).div (.sub (digit.pow 2) (digit.pow 2)) (by karith)))

theorem lifts_cut : Lifts cut := ⟨_, models_cut⟩

end

/-! ## Range and variation in the raw coordinates -/

private theorem lat_abs (x : V 4) : |lat x| ≤ 1 := by
  unfold lat
  have t : |x 3| ≤ Hall.radius x :=
    (norm_le_pi_norm (Hall.spatialPart x) 2).trans (norm_le_rad _)
  rw [abs_div, abs_of_pos (show 0 < max 2 (Hall.radius x) by positivity)]
  exact (div_le_one (by positivity)).mpr (t.trans (le_max_right ..))

private theorem radius_sub (x y : V 4) :
    |Hall.radius x - Hall.radius y| ≤ 2 * ‖x - y‖ := by
  apply ((abs_rad_sub_rad_le (Hall.spatialPart x) (Hall.spatialPart y)).trans (rad_le _)).trans
  apply mul_le_mul _ _ (norm_nonneg _) (by karith)
  · exact (Real.sqrt_le_left (by karith)).mpr (by karith)
  · exact (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr (fun i => norm_le_pi_norm (x-y) i.succ)

private theorem lat_sub (x y : V 4) :
    |lat x - lat y| ≤ 2 * ‖x - y‖ := by
  let r (z : V 4) := max 2 (Hall.radius z)
  have h (z) : 2 ≤ r z := le_max_left ..
  have h' (z) : 0 < r z := lt_of_lt_of_le (by karith) (h z)
  have e (z) : lat z * r z = z 3 := div_mul_cancel₀ _ (h' z).ne'
  have hr : |r x - r y| ≤ 2 * ‖x-y‖ :=
    (abs_max_sub_max_le_max ..).trans
      (max_le (by rw [sub_self, abs_zero]; positivity) (radius_sub x y))
  calc
    _ ≤ |lat x - lat y| * r x / 2 :=
      (le_div_iff₀ (by karith)).mpr (mul_le_mul_of_nonneg_left (h x) (abs_nonneg _))
    _ ≤ (‖x-y‖ + 1 * (2 * ‖x-y‖)) / 2 := by
      apply div_le_div_of_nonneg_right _ (by karith)
      rw [← abs_of_pos (h' x), ← abs_mul,
        show (lat x - lat y) * r x = x 3 - y 3 - lat y * (r x - r y) by
          rw [← e x, ← e y]; karith]
      apply (abs_sub _ _).trans
      rw [abs_mul]
      exact add_le_add (norm_le_pi_norm (x-y) 3)
        (mul_le_mul (lat_abs y) hr (abs_nonneg _) zero_le_one)
    _ ≤ _ := by karith [norm_nonneg (x-y)]

variable [Grain]

private theorem tiny_p : Grain.p ≤ 0.000001 :=
  Grain.tiny.trans (by karith)

private theorem tiny_ep : Grain.ep ≤ 0.000001 :=
  (mul_le_of_le_one_left Grain.pos.le
    (Real.sqrt_le_one.mpr (tiny_p.trans (by karith)))).trans tiny_p

private theorem p30 : Grain.p ^ 30 ≤ 0.1 * Grain.ep := by
  have p := Grain.pos
  have t := tiny_p
  have t' : Grain.p ≤ √Grain.p := Real.le_sqrt_of_sq_le
    (by rw [sq]; exact mul_le_of_le_one_left p.le (t.trans (by karith)))
  calc
    _ ≤ Grain.p ^ 3 :=
      pow_le_pow_of_le_one p.le (t.trans (by karith)) (by decide)
    _ = Grain.p * (Grain.p * Grain.p) := by karith
    _ ≤ _ := mul_le_mul (t.trans (by karith)) (mul_le_mul_of_nonneg_right t' p.le)
      (by positivity) (by karith)

private def flap (x : V 4) :=
  max 0 (min 1 (((1 - lat x^2) / Grain.p^2 - 0.39^2) / (0.42^2 - 0.39^2)))

private theorem flap_l (x) : 0 ≤ flap x := le_max_left ..
private theorem flap_u (x) : flap x ≤ 1 := max_le zero_le_one (min_le_left ..)

omit [Grain] in
private theorem lat_sq_sub (x y : V 4) :
    |lat x ^ 2 - lat y ^ 2| ≤ (1+1) * |lat x-lat y| := by
  rw [sq_sub_sq, abs_mul]
  apply mul_le_mul_of_nonneg_right _ (abs_nonneg _)
  exact (abs_add_le ..).trans (add_le_add (lat_abs x) (lat_abs y))

private theorem flap_lat (x y : V 4) :
    |flap x - flap y| ≤ 100 * |lat x - lat y| / Grain.p^2 := by
  have t : 0 ≤ 100 * |lat x - lat y| / Grain.p^2 := by positivity
  have c : (0:ℝ) < 0.42^2 - 0.39^2 := by karith
  refine (abs_max_sub_max_le_max ..).trans (max_le (by simpa using t) ?_)
  refine (abs_min_sub_min_le_max ..).trans (max_le (by simpa using t) ?_)
  rw [← sub_div, sub_sub_sub_cancel_right, ← sub_div, sub_sub_sub_cancel_left,
    abs_div, abs_of_pos c, abs_div, abs_sq,
    abs_sub_comm, div_right_comm]
  exact div_le_div_of_nonneg_right
    ((div_le_div_of_nonneg_right (lat_sq_sub x y) c.le).trans
      (by apply (div_le_iff₀ c).mpr; karith [abs_nonneg (lat x-lat y)]))
    (sq_nonneg _)

private theorem flap_sub (x y : V 4) :
    |flap x - flap y| ≤ 200 * ‖x-y‖ / Grain.p^2 := by
  apply (flap_lat x y).trans
  exact div_le_div_of_nonneg_right (by karith [lat_sub x y]) (sq_nonneg _)
private def flat := 0.116 - 0.32 * Grain.ep

private theorem flat_l : 0.115 ≤ flat := by
  unfold flat
  karith [tiny_ep]

variable [Peaks]

private theorem peak_high (z) : flat ≤ Peaks.peakR z - Grain.p^30 := by
  have t : 0.116 + 0.46 * Grain.ep ≤ Peaks.peakR z := le_max_right ..
  unfold flat
  karith [t,p30, Grain.ep_pos]

private theorem raw_eq (x : V 4) :
    cutRaw x = flat + (Peaks.peakR (lat x) - Grain.p^30 - flat) * flap x := by
  change flat * (1 - flap x) + _ * flap x = _
  karith

private theorem raw_l (x : V 4) : flat ≤ cutRaw x := by
  rw [raw_eq]
  exact le_add_of_nonneg_right (mul_nonneg (sub_nonneg.mpr (peak_high _)) (flap_l _))

private theorem raw_u (x : V 4) : cutRaw x ≤ Peaks.peakR (lat x) - Grain.p^30 := by
  rw [raw_eq]
  exact add_le_of_le_sub_left (mul_le_of_le_one_right (sub_nonneg.mpr (peak_high _)) (flap_u _))

private theorem raw_peak (x : V 4) : cutRaw x ≤ Peaks.peakR (lat x) :=
  (raw_u x).trans (sub_le_self _ (pow_nonneg Grain.pos.le _))

private theorem roof_bound [Peaks.OK] (z) : Peaks.peakR z ≤ 0.24 :=
  max_le (max_le (Peaks.OK.mid.upper _) (Peaks.OK.wall.upper _))
    (by karith [tiny_ep])

private theorem peak_u [Peaks.OK] (z) : Peaks.peakR z ≤ 0.245 :=
  (roof_bound _).trans (by karith)

private theorem raw_diff [Peaks.OK] (x y : V 4) :
    |cutRaw x - cutRaw y| ≤ |flap x - flap y| + |Peaks.peakR (lat x) - Peaks.peakR (lat y)| := by
  let g z := Peaks.peakR (lat z) - Grain.p^30 - flat
  have g1 : |g x| ≤ 1 := by
    rw [abs_of_nonneg (sub_nonneg.mpr (peak_high _))]
    karith [flat_l, peak_u (lat x), pow_nonneg Grain.pos.le 30]
  have e : cutRaw x - cutRaw y =
      g x * (flap x - flap y) + (Peaks.peakR (lat x) - Peaks.peakR (lat y)) * flap y := by
    rw [raw_eq, raw_eq]
    unfold g
    karith
  rw [e]
  apply (abs_add_le ..).trans
  rw [abs_mul, abs_mul, abs_of_nonneg (flap_l _)]
  exact add_le_add (mul_le_of_le_one_left (abs_nonneg _) g1)
    (mul_le_of_le_one_right (abs_nonneg _) (flap_u _))

section
variable [Request] [Design] [Forecast] [Block] [Margin] [Fine]

private theorem raw_table (x y : V 4) :
    Margin.ceiling * (|flap x - flap y| + |Peaks.peakR (lat x) - Peaks.peakR (lat y)|) ≤
      0.01 * ‖x-y‖ := by
  obtain ⟨C,u,t,h⟩ := Fine.small
  have m := Margin.pos.le
  have t' := (le_mul_of_one_le_left m u).trans t
  have t'' : C * Margin.ceiling ≤ 0.000001 :=
    t.trans ((pow_le_pow_of_le_one Grain.pos.le (tiny_p.trans (by karith))
      (show 1 ≤ 3 by decide)).trans (by rw [pow_one]; exact tiny_p))
  have f : Margin.ceiling * |flap x - flap y| ≤ 0.005 * ‖x-y‖ := calc
    _ ≤ Grain.p^3 * (200 * ‖x-y‖ / Grain.p^2) :=
      mul_le_mul t' (flap_sub x y) (abs_nonneg _) (pow_nonneg Grain.pos.le _)
    _ = Grain.p * 200 * ‖x-y‖ := by
      rw [show Grain.p ^ 3 = Grain.p * Grain.p ^ 2 by karith, mul_assoc,
        mul_div_cancel₀ _ (pow_ne_zero _ Grain.pos.ne'), mul_assoc]
    _ ≤ _ := mul_le_mul_of_nonneg_right (by karith [tiny_p]) (norm_nonneg _)
  have g : Margin.ceiling * |Peaks.peakR (lat x) - Peaks.peakR (lat y)| ≤ 0.005 * ‖x-y‖ := by
    apply (mul_le_mul_of_nonneg_left (h ..) m).trans
    rw [← mul_assoc, mul_comm _ C]
    exact (mul_le_mul t'' (lat_sub x y) (abs_nonneg _) (by karith)).trans
      (by karith [norm_nonneg (x-y)])
  karith [f,g]

private theorem raw_peak_lip (x y : V 4) :
    Margin.ceiling * |Peaks.peakR (lat x) - Peaks.peakR (lat y)| ≤ 0.01 * ‖x-y‖ :=
  le_trans (mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (abs_nonneg _))
    Margin.pos.le) (raw_table x y)

private theorem raw_cut_lip [Peaks.OK] (x y : V 4) :
    Margin.ceiling * |cutRaw x - cutRaw y| ≤ 0.01 * ‖x-y‖ :=
  (mul_le_mul_of_nonneg_left (raw_diff x y) Margin.pos.le).trans (raw_table x y)

end

/-! ## Symmetry -/

variable [Zoom]

private theorem peak_cut_congr {x y : KV 4} (h : |y 3| = |x 3|) (r : srad y = srad x) :
    peak y = peak x ∧ cut y = cut x := by
  have l : |lat y| = |lat x| := by
    change |y 3 / max 2 (srad y)| = |x 3 / max 2 (srad x)|
    rw [abs_div, abs_div, h, r]
  have e : Peaks.peakK (lat y) = Peaks.peakK (lat x) := by unfold Peaks.peakK; rw [l]
  refine ⟨e, ?_⟩
  unfold cut shape
  rw [e, ← sq_abs (lat y), l, sq_abs]

variable [AxK.Theory]

theorem peak_cut_time (t x) : peak (shiftT t x) = peak x ∧ cut (shiftT t x) = cut x :=
  peak_cut_congr rfl (srad_shiftT t x)

theorem peak_cut_rot (z x) : peak (rot z x) = peak x ∧ cut (rot z x) = cut x :=
  peak_cut_congr rfl (srad_rot z x)

theorem peak_cut_rev (x) : peak (rev x) = peak x ∧ cut (rev x) = cut x :=
  peak_cut_congr (abs_neg (x 3)) (srad_rev x)

/-! ## Range and variation -/

variable [Peaks.OK]

omit [AxK.Theory] in
theorem peakK_high {x y : K} {t} (h : High t (x - y)) :
    High t (Peaks.peakK x - Peaks.peakK y) := by
  obtain ⟨A,hA⟩ := Peaks.OK.mid.lips
  obtain ⟨B,hB⟩ := Peaks.OK.wall.lips
  let C := |A|+|B|
  have hi : High t (K.real C * |x - y|) := by
    simpa using (Price.real C).mul_high h.abs
  refine hi.of_abs_le (le_trans ?_ (le_abs_self _))
  have p z := models_peakK (Set.mem_univ _) (.rep z)
  apply ((p x).sub (p y)).abs.le ((Reads.real _).mul ((Reads.rep x).sub (.rep y)).abs)
  refine .of_forall ?_
  intro
  unfold Peaks.peakR
  apply (abs_max_sub_max_le_abs ..).trans
  apply (abs_max_sub_max_le_max ..).trans
  have cA : A ≤ C := le_trans (le_abs_self A) (le_add_of_nonneg_right (abs_nonneg _))
  have cB : B ≤ C := le_trans (le_abs_self B) (le_add_of_nonneg_left (abs_nonneg _))
  have c : 0 ≤ C := by unfold C; positivity
  exact max_le
    ((hA ..).trans (mul_le_mul cA (abs_abs_sub_abs_le_abs_sub ..) (abs_nonneg _) c))
    ((hB ..).trans (mul_le_mul cB (abs_abs_sub_abs_le_abs_sub ..) (abs_nonneg _) c))

omit [AxK.Theory] in
theorem peak_delta {x y : KV 4} (h : High 0 (lat x - lat y)) :
    High 0 (peak x - peak y) := peakK_high h

theorem cut_delta {x y : KV 4} (h : High 0 (lat x - lat y)) :
    High 0 (cut x - cut y) := by
  let C := 100 / Grain.p^2
  have hi : High 0 (K.real C * |lat x - lat y|) := by
    simpa using (Price.real C).mul_high h.abs
  refine (hi.add (peak_delta h).abs).of_abs_le (le_trans ?_ (le_abs_self _))
  have c z := models_cut (Set.mem_univ _) (.rep z)
  have p z := models_peak (Set.mem_univ _) (.rep z)
  have l z := models_lat (Set.mem_univ _) (.rep z)
  apply ((c x).sub (c y)).abs.le
    (((Reads.real _).mul ((l x).sub (l y)).abs).add ((p x).sub (p y)).abs)
  refine .of_forall ?_
  intro
  apply (raw_diff ..).trans
  gcongr
  dsimp only [C]
  rw [div_mul_eq_mul_div]
  exact flap_lat ..

theorem peak_le (x : KV 4) : peak x ≤ 0.24 :=
  (models_peak (Set.mem_univ _) (.rep x)).le digit (.of_forall (roof_bound _))

theorem cut_le (x : KV 4) : cut x ≤ peak x - K.real Grain.p ^ 30 :=
  (models_cut (Set.mem_univ _) (.rep x)).le
    ((models_peak (Set.mem_univ _) (.rep x)).sub ((Reads.real _).pow 30))
    (.of_forall (raw_u _))

theorem cut_ge (x : KV 4) : 0.116 - 0.32 * K.real Grain.ep ≤ cut x :=
  (digit.sub (digit.mul (Reads.real Grain.ep))).le
    (models_cut (Set.mem_univ _) (.rep x))
    (.of_forall (raw_l _))

theorem cut_range (x : KV 4) : cut x ∈ Set.Icc 0.115 0.245 :=
  have r := models_cut (Set.mem_univ _) (.rep x)
  ⟨digit.le r (.of_forall (flat_l.trans (raw_l _))),
   r.le digit (.of_forall ((raw_peak _).trans (peak_u _)))⟩

theorem peak_range (x : KV 4) : peak x ∈ Set.Icc 0.115 0.245 :=
  have r := models_peak (Set.mem_univ _) (.rep x)
  ⟨digit.le r (.of_forall (flat_l.trans ((raw_l _).trans (raw_peak _)))),
   r.le digit (.of_forall (peak_u _))⟩

variable [Request] [Design] [Forecast] [Block] [Margin] [Fine]
variable {b : Silo.Brochure} (small : b.hall.s ≤ K.real Margin.ceiling)

include small

theorem cut_profile : Profile b cut where
  range := cut_range
  lip x y := by
    have w (z) := models_cut (Set.mem_univ _) (.rep z)
    apply (mul_le_mul_of_nonneg_right small (abs_nonneg _)).trans
    exact ((Reads.real _).mul ((w x).sub (w y)).abs).le
      (digit.mul ((Reads.rep x).sub (.rep y)).size) (.of_forall (raw_cut_lip ..))
  lifts := lifts_cut
  time t x := (peak_cut_time t x).2
  rot z x := (peak_cut_rot z x).2
  rev x := (peak_cut_rev x).2

theorem peak_profile : Profile b peak where
  range := peak_range
  lip x y := by
    have w (z) := models_peak (Set.mem_univ _) (.rep z)
    apply (mul_le_mul_of_nonneg_right small (abs_nonneg _)).trans
    exact ((Reads.real _).mul ((w x).sub (w y)).abs).le
      (digit.mul ((Reads.rep x).sub (.rep y)).size) (.of_forall (raw_peak_lip ..))
  lifts := ⟨_,models_peak⟩
  time t x := (peak_cut_time t x).1
  rot z x := (peak_cut_rot z x).1
  rev x := (peak_cut_rev x).1

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.Wallet
