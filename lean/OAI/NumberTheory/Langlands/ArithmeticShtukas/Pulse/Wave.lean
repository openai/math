module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Horizontal.HorizAPI
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Pulse.Cube
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Pulse.House
import OAI.NumberTheory.Langlands.CAT0RadialCalculus
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Pulse.CubeOps
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Pulse.Good
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Pulse.Mask
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Pulse.Booth.Pass
import OAI.NumberTheory.Langlands.SceneBounds
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Pulse.Size
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Pulse.TurnPath
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Pulse.WatchOps

/-!
# Horizontal pulses
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Pulse

open EN Lab ArithmeticIntersections Meters LatticeModifications Period Real _root_.Filter

variable {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] {E : GField}
  {A : Lab finiteKit} {s : Scene ι E κ} {z : Watch s.Λ A}

open TimeGroup

namespace Arena

open Langlands

abbrev wind (s : Scene ι E κ) (g : TimeGroup Gal(E/ℚ)) : Scene ι E κ :=
  (s.recolor g.2⁻¹).translate (fun _ => g.1.toAdd)

abbrev wave (D : Arena E) (s : Scene ι E κ) (z : Watch s.Λ A) (g : TimeGroup Gal(E/ℚ)) :=
  D.sit (wind s g) z

variable {g g' : TimeGroup Gal(E/ℚ)} (hz : s.Wide z)
include hz

lemma wind_fed : (wind s g).Fed z := (hz _).translate _

variable [Panel] {D : Arena E} [D.Good] (k : D.Installed)
include k

lemma ripple {δ : ℝ} (e : g.2 = g'.2) (d : |g.1.toAdd - g'.1.toAdd| ≤ δ) :
    dist (D.wave s z g) (D.wave s z g') ≤ edge κ D.w δ := by
  have f := wind_fed (g := g) hz
  refine Ticket.dist (Z := (wind s g').S) ?_ f le_rfl ?_ (D.seated (k.seats _) f)
    (D.seated (k.seats (wind s g')) (wind_fed hz))
  · simp [Sheet.Near, wind, Scene.translate, Scene.change, Sheet.translate,e,d]
  · simp [Sheet.len, wind, Scene.translate, Scene.change, Sheet.translate,e]

lemma wave_continuous : Continuous (D.wave s z) := by
  refine continuous_iff_continuousAt.mpr fun g => Metric.tendsto_nhds.mpr fun ε he => ?_
  obtain ⟨δ,hδ,w⟩ := small_edge κ D.w he
  filter_upwards [continuous_snd.continuousAt.eventually
      (show ∀ᶠ x in nhds g.2, x = g.2 by simp [nhds_discrete]),
    Metric.tendsto_nhds.mp continuous_fst.toAdd.continuousAt _ hδ] with g' e d
  rw [Real.dist_eq] at d
  exact (ripple hz k e d.le).trans_lt w

lemma wave_cheap (g : TimeGroup Gal(E/ℚ)) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ t in atTop, ∃ y, dist (D.wave s z (g * tauBack t)) y ≤ ε ∧ D.W.height y ≤ ε := by
  obtain ⟨b,hb⟩ := (Set.finite_range s.S.hi).bddAbove
  obtain ⟨d,sz⟩ := (s.recolor g.2⁻¹).size z
  obtain ⟨C,c,K⟩ := k s.key (κ := κ)
  obtain ⟨L,_,h⟩ := rehearsal κ D he 0
  have e := tendsto_exp_neg_atTop_nhds_zero.const_mul (L*C*d*exp (b + g.1.toAdd))
  rw [mul_zero] at e
  filter_upwards [e.eventually (ge_mem_nhds he)] with t le
  have f := wind_fed hz (g := g * tauBack t)
  have sz' : (wind s (g * tauBack t)).Size z d := by
    apply Scene.Size.translate
    change (s.recolor (g.2 * 1)⁻¹).Size z d
    rw [mul_one]
    exact sz
  have bf : (wind s (g * tauBack t)).Before (b + g.1.toAdd + -t) := by
    rw [add_assoc]
    exact fun i => add_le_add_left (hb (Set.mem_range_self i)) _
  obtain ⟨r,a,q⟩ := h c (K (wind s _) rfl (Scene.free_univ _)) f bf sz'
  erw [row_zero,dist_comm] at a
  rw [exp_add, ← mul_assoc] at q
  exact ⟨_,a,q.trans (EReal.coe_le_coe le)⟩

lemma wind_echo {j : Post E} (hj : s.Good j.2) {t T δ d : ℝ} (ht : 0 < T)
    (w : |Digit.logP j.1.val - t| ≤ δ)
    (dep : ∀ i, T ≤ Digit.logP j.1.val * exp (s.S.lo i + (g.1.toAdd + -t)))
    (tok : D.Token (wind s (Horizontal.lag E g j.2 t)) j z T d) :
    dist (D.send j T (D.wave s z g)) (D.send j T (D.wave s z (Horizontal.lag E g j.2 t))) ≤
      T * (edge κ D.w δ + 2 * √(2*d)) := by
  let l := Horizontal.lag E g j.2 t
  let h : TimeGroup Gal(E/ℚ) :=
    (Multiplicative.ofAdd (l.1.toAdd + Digit.logP j.1.val), g.2)
  have f := wind_fed hz (g := l)
  have f' := wind_fed hz (g := h)
  have r : (wind s l).Good j.2 := ⟨hj.unram,hj.splits⟩
  rw [mul_add]
  apply (dist_triangle _ (D.send j T (D.wave s z h)) _).trans
  apply add_le_add
  · apply ((D.W.sun j).dist_le ..).trans
    rw [dist_dilate _ _ ht.le]
    refine mul_le_mul_of_nonneg_left (ripple hz k rfl ?_) ht.le
    rw [abs_sub_comm]
    change |g.1.toAdd + -t + _ - g.1.toAdd| ≤ δ
    ring_nf at w ⊢; exact w
  · rw [dist_comm,mul_comm, mul_assoc]
    refine (D.seated (k.seats _) f).echo (Z := (wind s h).S) f (k.seats _) r ht tok
      (D.seated (k.seats (wind s h)) f') f' (k.seats _) ?_
    refine fun {_ _ _} => (D.booth j r).pass ht.le ?_
    refine rotate_path _ _ _ (r.frSplit D.P) ?_
      (fun i => (add_assoc (s.S.lo i) _ _).symm)
      (fun i => (add_assoc (s.S.hi i) _ _).symm) dep
    intro i
    change s.L.perm _ (s.L.perm g.2⁻¹ (s.S.color i)) =
      s.L.perm (g.2 * _)⁻¹ (s.S.color i)
    rw [mul_inv_rev,inv_inv,map_mul]
    rfl

omit [Panel] [D.Good] in
lemma wave_almost (a : D.Acoustic) (g : TimeGroup Gal(E/ℚ)) {d ε : ℝ}
    (hd : 0 < d) (he : 0 < ε) :
    ∀ᶠ t in atTop, Almost ε fun j T =>
      |Digit.logP j.1.val - t| ≤ 1 →
      s.Good j.2 ∧ D.Token (wind s (Horizontal.lag E g j.2 t)) j z T d := by
  let e := ε / Fintype.card Gal(E/ℚ)
  have ee : 0 < e := by unfold e; positivity
  have u (σ : Gal(E/ℚ)) :
      ∀ᶠ t in atTop, D.Echoes ((s.recolor σ).translate (fun _ => g.1.toAdd + -t)) z d (t+1) e := by
    obtain ⟨b,hb⟩ := (Set.finite_range s.S.hi).bddAbove
    obtain ⟨C,c,K⟩ := k s.key (κ := κ)
    obtain ⟨L,_,h⟩ := a (hz σ) hd 0
    have le := ((tendsto_pow_mul_exp_neg_atTop_nhds_zero 1).add
      (tendsto_exp_neg_atTop_nhds_zero.const_mul 2)).const_mul (L*C*exp (b+g.1.toAdd))
    rw [mul_zero,add_zero,mul_zero] at le
    filter_upwards [le.eventually (ge_mem_nhds ee), eventually_ge_atTop 0] with t m ht
    let s' := (s.recolor σ).translate (fun _ => g.1.toAdd + -t)
    have bf : s'.Before (b + g.1.toAdd + -t) := by
      rw [add_assoc]; exact fun i => add_le_add_left (hb (Set.mem_range_self i)) _
    have q := h (t+1) (by positivity) c bf (K s' rfl (s'.free_univ))
    -- cube zero
    have r : D.Echoes s' z d (t+1) (L*C*(t+1+1)*exp (b+g.1.toAdd + -t)) := by
      unfold Scene.cube at q; rw [roll_zero] at q
      unfold Scene.translate Sheet.translate at q
      rw [add_zero,add_zero] at q
      exact q
    apply Almost.mono r
    rw [exp_add]
    exact le_trans (le_of_eq (by ring)) m
  obtain ⟨B,bad⟩ := ((eventually_cofinite.mp s.good).image logPrime).bddAbove
  filter_upwards [eventually_gt_atTop (B+1), eventually_all.mpr u] with t ht q
  have h := Almost.all_finset Finset.univ (fun σ _ => q σ)
  have sume : ∑ _σ : Gal(E/ℚ), e = ε := by
    simp [e, mul_div_cancel₀ _ (show (Fintype.card Gal(E/ℚ) : ℝ) ≠ 0 by positivity)]
  rw [sume] at h
  apply h.mp
  intro j T _ q d
  have g : ∀ v : AbovePrime E j.1, s.Good v := by
    by_contra n
    have : Digit.logP j.1.val ≤ B := bad (Set.mem_image_of_mem _ n)
    linarith [(abs_le.mp d).1]
  exact ⟨g _,q _ (Finset.mem_univ _) ⟨(g _).unram,(g _).splits⟩ (by linarith [(abs_le.mp d).2])⟩

end Arena

open Arena

lemma House.horizontal {B : Base} {N : Sky finiteKit B.R} [Panel]
    (H : House B N E) [H.D.Good] (k : H.D.Installed) (a : H.D.Acoustic)
    {hor : Region N} (law : Horizontal B N E hor) (hz : s.Wide z) :
    hor _ (H.D.sit s z) := by
  have init : H.D.wave s z 1 = H.D.sit s z := by
    unfold wave wind Scene.translate Scene.recolor Sheet.translate Sheet.recolor
    change H.D.sit ⟨_,_,⟨s.L.perm (1⁻¹) ∘ _, _ + 0, _ + 0⟩⟩ z = _
    rw [add_zero,add_zero,inv_one,map_one]
    rfl
  rw [← init]
  refine law.wave (x := H.D.wave s z)
    ⟨wave_continuous hz k, ?_, fun g _ => wave_cheap hz k g, ?_⟩ 1
  · intro ε he
    obtain ⟨δ,hδ,e⟩ := small_edge κ H.D.w he
    refine ⟨δ,hδ,fun g h hh =>
      (ripple hz k (g' := g * tauBack h) (mul_one g.2).symm ?_).trans e.le⟩
    change |g.1.toAdd - (g.1.toAdd + -h)| ≤ δ
    simpa using hh.le
  obtain ⟨b,l⟩ := (Set.finite_range s.S.lo).bddBelow
  refine ⟨exp (b-1),exp_pos _,?_⟩
  intro g η he
  obtain ⟨δ,hδ,w⟩ := small_edge κ H.D.w (half_pos he)
  refine ⟨min 1 δ,by positivity, ?_⟩
  intro ε hε
  let d := (η/4)^2 / 2
  let r := exp (b-1) * scale g
  have hr : 0 < r := mul_pos (exp_pos _) (scale_pos _)
  filter_upwards [wave_almost hz k a g (show 0 < d by unfold d; positivity)
    (mul_pos hr hε)] with t q W h
  choose v xv using fun i : W => (h i i.property).2
  apply le_of_mul_le_mul_left _ hr
  rw [← W.sum_attach,Finset.mul_sum]
  refine q.via W.attach (fun i => ⟨i, v i⟩)
    (fun i _ i' _ e => Subtype.ext (congrArg Sigma.fst e)) _ ?_
  intro i _
  let p : Nat.Primes := i
  have len := Digit.logP_pos p.val
  have e : r * deltaPrime p =
      Digit.logP p.val * exp ((b-1)+g.1.toAdd + -Digit.logP p.val) := by
    unfold r scale deltaPrime
    rw [exp_add,exp_add,exp_neg,Digit.exp_logP]
    change _ * (Digit.logP p.val / _) = _
    ring
  have ht : 0 < r * deltaPrime p := e.symm ▸ mul_pos len (exp_pos _)
  refine ⟨ht, fun token => (xv i).not_ge ((div_le_iff₀ ht).mpr ?_)⟩
  have ⟨hw,w'⟩ := le_min_iff.mp (h i i.property).1.le
  obtain ⟨hj,tok⟩ := token hw
  refine (wind_echo hz k (j := ⟨p,v i⟩) hj ht w' ?_ tok).trans ?_
  · intro i
    rw [e]
    apply mul_le_mul_of_nonneg_left _ len.le
    apply exp_le_exp.mpr
    have : |Digit.logP p.val - t| ≤ 1 := hw
    linarith [(abs_le.mp this).1,l (Set.mem_range_self i)]
  · rw [mul_comm η]
    apply mul_le_mul_of_nonneg_left _ ht.le
    rw [show 2 * d = (η/4)^2 by unfold d; ring, sqrt_sq (by positivity)]
    linarith

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Pulse
