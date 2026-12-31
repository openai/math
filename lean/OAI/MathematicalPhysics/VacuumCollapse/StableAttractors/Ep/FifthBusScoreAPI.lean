module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.FifthBusScore
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.FifthCircuitExecution
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.EpochLadder
import all OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.FifthBusScore -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.FourthViewBlurPower -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.View.FourthViewBasic -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Scale.CalcBounds -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Price -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ladder.EpochRatePrice -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.FifthBeamSafeOps -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.FifthCircuitTapeOps

-- internal

/-!
# The score scale

Sup bounds, lowered approximants, and elementary properties of `Score`.
-/

public section
noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep

set_option autoImplicit false

open scoped Price

open Fifth

variable [Epoch]
variable {x x' y c d : ℝ} {f g : ℋ HTrace}

-- begin internal

/-! Profile lemmas: for lowerings in cap, show decay weights are
harmless across the blur aperture; get profile cap, rapidity and
vanishing properties for the result. -/

private abbrev soft (y : ℝ) : ℋ (Profile → Profile) :=
  K.blur .omni (K.val ^ (a-y))

private lemma radPos (y : ℝ) : Ev (0 < K.val ^ (a-y)) :=
  .all (Real.rpow_pos_of_pos K.pos _)

private lemma radius (y : ℝ) : K.Mag (-(y-a)) (K.val ^ (a-y)) := by
  rw [neg_sub]
  exact K.pow_mag _

private lemma access_decay (hy : a ≤ y) (n : ℕ) :
    (K.decayView (X 3) n).Access (K.decayView (X 3) n)
      (BlurWindow.omni.reads (K.val ^ (a-y))) := by
  intro u _ v hv
  refine ⟨trivial, ?_⟩
  refine .of_const (C := 2 ^ n) ?_
  evt [hv, radPos y] with hv hr
  change ‖((1 + ‖v‖)^n)⁻¹‖ ≤ 2^n * |((1 + ‖u‖)^n)⁻¹|
  rw [Real.norm_of_nonneg (by positivity), abs_of_nonneg (by positivity)]
  rw [BlurWindow.omni_reads hr.le] at hv
  have h : ‖v-u‖ ≤ 1 := (show dist v u ≤ _ from hv).trans
    (Real.rpow_le_one_of_one_le_of_nonpos K.one_lt.le (sub_nonpos.mpr hy))
  rw [← inv_pow, ← inv_pow, ← mul_pow]
  refine pow_le_pow_left₀ (by positivity) ?_ _
  have h' : ‖u‖ ≤ ‖v‖ + 1 := by
    simpa using (norm_sub_le v (v-u)).trans (add_le_add_right h _)
  rw [← one_div, ← div_eq_mul_inv]
  exact (div_le_div_iff₀ (by positivity) (by positivity)).mpr
    (by linarith only [h', norm_nonneg v])

private lemma soft_rapid {u : ℋ Profile} (hu : K.Rapid x c u) (hy : a ≤ y) :
    K.Rapid (y-a) c (soft y u) :=
  .of_decay fun n =>
    (hu.decay n).low.blur_band K.blurry_omni (radPos y) (radius y).lo (access_decay hy n)

private lemma soft_vanish {u : ℋ Profile} (hu : K.Rapid x c u) (hy : a ≤ y)
    (h : K.Vanish u) : K.Vanish (soft y u) :=
  .of_pays fun b => (soft_rapid (hu.renew (h.pays b)) hy).pays

omit [Epoch] in
private lemma cont {u : ℋ Profile} (hu : K.Rapid x c u) : Ev (Continuous u) :=
  (hu.band.low.continuousOn_reads (View.all_access (R := fun _ => Set.univ)) 0 trivial).mono
    fun h => continuousOn_univ.mp h

private lemma soft_sim {u v : ℋ Profile} (hu : K.Rapid x c u) (hv : K.Rapid x' d v)
    (hy : a ≤ y) (h : K.Similar u v) :
    K.Similar (soft y u) (soft y v) := by
  have huv := (hu.mono (le_max_left x x') (min_le_left c d)).sub
    (hv.mono (le_max_right ..) (min_le_right ..))
  apply (soft_vanish huv hy h).congr
  evt [cont hu, cont hv] with h₁ h₂
  exact funext fun _ => K.blur_sub BlurWindow.omni_valid h₁.continuousOn h₂.continuousOn

private lemma soft_star {u : ℋ Profile} (hu : K.Rapid x c u) (y : ℝ) :
    Ev (soft y (star u) = star (soft y u)) := by
  evt [cont hu] with h
  exact funext fun _ => K.blur_clm BlurWindow.omni_valid h.continuousOn
    ((starAddEquiv (R := ER.Ten ℂ)).toAddMonoidHom.toRealLinearMap continuous_star)

-- end internal

/-! ## Lowering -/

theorem trLow_smul [Cur] (y r : ℝ) (f : HTrace) :
    trLow y (r • f) = r • trLow y f := /-impl-/ by
  funext n x
  simp only [trLow, Scale.blur, Pi.smul_apply]
  simp_rw [smul_comm _ r, MeasureTheory.integral_smul]

theorem trLow_add (hf : TraceOK x c f) (hg : TraceOK x' d g) (y : ℝ) :
    Ev (trLow y (f+g) = trLow y f + trLow y g) := /-impl-/ by
  suffices hh : Ev (∀ n, soft y (f n + g n) = soft y (f n) + soft y (g n)) from
    hh.mono fun he => funext he
  apply Ev.forall_iff.mpr
  intro n
  evt [cont (hf.safe.rapid n), cont (hg.safe.rapid n)] with h₁ h₂
  exact funext fun _ => K.blur_add BlurWindow.omni_valid h₁.continuousOn h₂.continuousOn

theorem trLow_ok (hf : TraceOK x c f) (hy : a ≤ y) :
    TraceOK y c (trLow y f) := /-impl-/
  ⟨⟨fun n => soft_rapid (hf.safe.rapid n) hy,
    fun n hn => soft_vanish (hf.safe.rapid n) hy (hf.safe.tight n hn)⟩,
   fun n =>
    (soft_sim (hf.safe.rapid n) (hf.safe.rapid (-n)).star hy (hf.real n)).trans
      (.of_eq (soft_star (hf.safe.rapid (-n)) y))⟩

theorem trLow_below (hf : TraceOK x c f) (hy : x < y) (hy' : a < y) :
    K.TrSimilar (trLow y f) f := /-impl-/ by
  intro n
  have ht := (hf.safe.rapid n).band.cap.blur_error K.blurry_omni (radPos y)
    (max_lt (sub_lt_sub_right hy _) (sub_pos.mpr hy')) (radius y).bd View.all_access
  exact .of_pays fun b => View.bd_all.mp (ht.bd (-b))

theorem trLow_zero [Cur] (y : ℝ) : trLow y 0 = 0 := by
  simpa using trLow_smul y 0 0

theorem trLow_similar (hf : TraceOK x c f) (hg : TraceOK x' d g)
    (h : K.TrSimilar f g) (hy : a ≤ y) :
    K.TrSimilar (trLow y f) (trLow y g) := /-impl-/
  fun n => soft_sim (hf.safe.rapid n) (hg.safe.rapid n) hy (h n)

/-! ## Score -/

namespace Score

theorem ok (hf : Score x c f) : TraceOK x c f := ⟨hf.safe, hf.real⟩

theorem trPays (hf : Score x c f) : K.TrPays c f := /-impl-/
  hf.ok.pays

theorem congr (hf : Score x c f) (h : Ev (f = g)) : Score x c g := /-impl-/
  ⟨hf.safe.congr h, hf.real.congr h,
   fun y hy => (hf.high y hy).congr (h.mono (by intro _ he; rw [he]))⟩

theorem mono (hf : Score x c f) (h : d ≤ c) : Score x d f := /-impl-/
  ⟨hf.safe.mono le_rfl h, hf.real, fun y hy => (hf.high y hy).mono (by gcongr)⟩

theorem widen (hf : Score x c f) (h : x ≤ x') : Score x' c f := /-impl-/
  ⟨(hf.ok.mono h le_rfl).safe, hf.real, hf.high⟩

theorem zero : Score x c 0 := /-impl-/
  ⟨.zero, .zero, fun y _ => by simp only [trLow_zero, sub_self]; exact .zero⟩

theorem smul (hf : Score x c f) {r : ℋ ℝ} (hr : K.Bd d r) :
    Score x (c-d) (r • f) := /-impl-/ by
  refine ⟨hf.safe.smul hr, (hf.ok.smul hr).real, fun y hy => ?_⟩
  rw [sub_add_eq_add_sub]
  simp only [trLow_smul, ← smul_sub]
  exact (hf.high y hy).smul hr

theorem neg (hf : Score x c f) : Score x c (-f) := /-impl-/ by
  simpa using hf.smul (K.const_bd (-1 : ℝ))

theorem add (hf : Score x c f) (hg : Score x c g) :
    Score x c (f+g) := /-impl-/ by
  refine ⟨hf.safe.add hg.safe, hf.real.add hg.real, fun y hy => ?_⟩
  apply ((hf.high y hy).add (hg.high y hy)).congr
  evt [trLow_add hf.ok hg.ok y] with h
  rw [h]
  abel

theorem sub (hf : Score x c f) (hg : Score x c g) :
    Score x c (f-g) := /-impl-/ by
  simpa only [sub_eq_add_neg] using hf.add hg.neg

/-- Sup and score costs agree up to a constant on a bounded cap. -/
theorem of_ok [Ladder] (hf : TraceOK x c f) (hx : x ≤ 0.051) :
    Score x (c-0.1*s) f := /-impl-/ by
  refine ⟨hf.safe.mono le_rfl (by price), hf.real, fun y hy => ?_⟩
  have hay : a < y := by price
  obtain h | h := lt_or_ge x y
  · exact (trLow_below hf h hay).symm.pays _
  · exact (hf.pays.sub (trLow_ok hf hay.le).pays).mono (by price)

theorem small [Ladder] (hf : TraceOK x c f) (hx : x < 4*q) :
    Score x c f := /-impl-/
  ⟨hf.safe, hf.real, fun y hy => (trLow_below hf (hx.trans_le hy) (by price)).symm.pays _⟩

/-- Transfer the score to a new representative, pre-certified for its cap. -/
theorem transfer [Ladder] (hf : Score x c f) (hg : TraceOK x' d g)
    (h : K.TrSimilar f g) :
    Score x' c g := /-impl-/
  ⟨(hg.renew (hf.trPays.of_similar h)).safe, hg.real, fun y hy =>
    (hf.high y hy).of_similar (h.sub (trLow_similar hf.ok hg h (by price)))⟩

end Score

/-! ## Drive fundamental -/

theorem dLow_smul [Cur] (r : ℝ) (f : HTrace) : dLow (r • f) = r • dLow f := /-impl-/
  congrFun (trLow_smul _ r f) 1

theorem dLow_add (hf : TraceOK x c f) (hg : TraceOK x' d g) :
    Ev (dLow (f+g) = dLow f + dLow g) := /-impl-/
  (trLow_add hf hg _).mono fun h => congrFun h 1

theorem dLow_rapid [Ladder] (hf : TraceOK x c f) :
    K.Rapid (6*q-a) c (dLow f) := /-impl-/
  (trLow_ok hf (by price : a ≤ 6*q)).safe.rapid 1

theorem Score.dLow_pays [Ladder] (hf : Score x c f) :
    K.Pays (c+2*q*s) (f 1 - dLow f) := /-impl-/ by
  rw [show 2*q*s = s*(6*q-4*q) by ring]
  exact hf.high _ (by price : 4*q ≤ 6*q) 1

theorem dLow_below [Ladder] (hf : TraceOK x c f) (hx : x < 6*q) :
    K.Similar (dLow f) (f 1) := /-impl-/
  trLow_below hf hx (by price) 1

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep
