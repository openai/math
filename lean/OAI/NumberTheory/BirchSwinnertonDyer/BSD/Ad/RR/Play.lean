module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.RR.Transpose

/-! # Spray orchestra -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.RR
open Set Filter Topology Metric RS
open scoped Classical

variable {X : Type} [MetricSpace X] [Surface X]

open Laurent Note
open Real (exp)
variable {p : Gauge X} {x y : X} {f : X → ℂ} {z w : ℂ}
variable {ι : Type} {H : Config X ι}

variable {N L M k : ℕ}


namespace Rig
variable [Fintype ι] [CompactSpace X]
variable (g : Rig p H) {α ε : ℝ}

/-- Root parameters. -/
private def pitch {k : ℕ} (u : Fin k) :=
  Complex.exp (((u.val:ℝ)/k:ℝ) * (2*Real.pi*Complex.I))

private lemma norm_pitch (u : Fin k) : ‖pitch u‖ = 1 := by
  rw [pitch,Complex.norm_exp]
  norm_num

private lemma pitch_pow (u : Fin k) : pitch u ^ k = 1 := by
  rw [pitch,← Complex.exp_nat_mul]
  push_cast
  rw [← mul_assoc,mul_div_cancel₀ _ (by exact_mod_cast (Nat.ne_of_gt (Nat.zero_lt_of_lt u.isLt))),
    Complex.exp_nat_mul_two_pi_mul_I]

private lemma pitch_inj : Function.Injective (pitch (k:=k)) := by
  intro i j e
  obtain ⟨n,hn⟩ := Complex.exp_eq_exp_iff_exists_int.mp e
  rw [← add_mul] at hn
  have h := mul_right_cancel₀
    (mul_ne_zero (mul_ne_zero (by norm_num) (by exact_mod_cast Real.pi_ne_zero))
      Complex.I_ne_zero) hn
  have h' : (i.val:ℝ)/k = (j.val:ℝ)/k+n := by exact_mod_cast h
  have hk : (0:ℝ) < k := by exact_mod_cast (Nat.zero_lt_of_lt i.isLt)
  have hr (u : Fin k) : (u.val:ℝ)/k ∈ Ico 0 1 :=
    ⟨by positivity,(div_lt_one hk).mpr (by exact_mod_cast u.isLt)⟩
  have hi := hr i
  have hj := hr j
  have : (-1:ℝ) < n ∧ (n:ℝ) < 1 := by constructor <;> linarith [hi.1,hi.2,hj.1,hj.2]
  have : (-1:ℤ) < n ∧ n < 1 := by exact_mod_cast this
  rw [show n=0 by omega, Int.cast_zero, add_zero,div_left_inj' hk.ne'] at h'
  exact Fin.ext (by exact_mod_cast h')

private def toneAt (r : ℝ) (k : ℕ) (u : Fin k) := (r:ℂ) * pitch u

private def mult (r : ℝ) (k : ℕ) (z : ℂ) :=
  (r:ℂ)/k * ((z/r)^k - 1)

section
variable {r : ℝ}

private lemma tone_inj (hr : 0 < r) : Function.Injective (toneAt r k) := fun _ _ e =>
  pitch_inj (mul_left_cancel₀ (by exact_mod_cast hr.ne') e)

private lemma norm_tone (hr : 0 < r) (u : Fin k) : ‖toneAt r k u‖ = r := by
  simp [toneAt,norm_pitch,abs_of_pos hr]

private lemma mult_zero (hr : 0 < r) (u : Fin k) : mult r k (toneAt r k u) = 0 := by
  rw [mult,toneAt,mul_div_cancel_left₀ _ (by exact_mod_cast hr.ne'),pitch_pow,sub_self,mul_zero]

private lemma mult_der (hr : 0 < r) (hk : 0 < k) (u : Fin k) :
    ‖deriv (mult r k) (toneAt r k u)‖ = 1 := by
  have h := ((((hasDerivAt_id' (toneAt r k u)).div_const (r:ℂ)).pow k).sub_const 1).const_mul ((r:ℂ)/k)
  have hd : deriv (mult r k) (toneAt r k u) = _ := h.deriv
  have hr' : (r:ℂ) ≠ 0 := by exact_mod_cast hr.ne'
  rw [hd]
  rw [toneAt,mul_div_cancel_left₀ _ hr']
  simp [norm_pitch,abs_of_pos hr]
  field_simp

omit [Fintype ι] [CompactSpace X] in
private lemma gate_mult {ℓ : ℕ} {A C : ℝ}
    (hr : 0 < r) (hr' : r ≤ 1) (hk : 0 < k) (hn : k*ℓ ≤ N) (hC : 2*max (A/r) 1 ≤ C)
    (h : g.Gate f ℓ A) :
    g.Gate (mult r k ∘ f) N (exp (C*k)) := by
  have hr0 : (r:ℂ) ≠ 0 := by exact_mod_cast hr.ne'
  constructor
  · intro i
    have hd : Depth (g.center i) (-(ℓ:ℤ)) (fun y => f y / r) := by
      simpa using! (h.start i).div (sharp_const hr0)
    have hle : -(N:ℤ) ≤ k * (-(ℓ:ℤ)) := by rw [mul_neg,neg_le_neg_iff]; exact_mod_cast hn
    exact (((hd.pow k).weaken hle).sub ((depth_const 1).weaken (by omega))).smul _
  · intro x hx
    refine (holAt_complex.mpr ?_).comp (h.hol x hx)
    exact analyticAt_const.mul (((analyticAt_id.div analyticAt_const hr0).pow _).sub analyticAt_const)
  · intro x hx
    let B := max (A/r) 1
    have hB : 1 ≤ B := le_max_right ..
    have hle : ‖f x/r‖ ≤ B := by
      rw [norm_div,Complex.norm_real,Real.norm_of_nonneg hr.le]
      exact le_trans (div_le_div_of_nonneg_right (h.bound x hx) hr.le) (le_max_left ..)
    have hB0 := zero_le_one.trans hB
    rw [Function.comp_apply,mult,norm_mul,norm_div,Complex.norm_real,Real.norm_of_nonneg hr.le,
      Complex.norm_natCast, ← pow_exp]
    have : (1:ℝ) ≤ k := by exact_mod_cast hk
    refine (mul_le_of_le_one_left (norm_nonneg _) ((div_le_one (by positivity)).mpr
      (hr'.trans this))).trans ?_
    calc
      _ ≤ ‖(f x/r)^k‖ + ‖(1:ℂ)‖ := norm_sub_le ..
      _ ≤ B^k + B^k := by
          rw [norm_pow,norm_one]
          exact add_le_add (pow_le_pow_left₀ (norm_nonneg _) hle _) (one_le_pow₀ hB)
      _ ≤ (2*B)^k := by rw [mul_pow,← two_mul]; gcongr; exact le_self_pow₀ (by norm_num) hk.ne'
      _ ≤ _ := pow_le_pow_left₀ (by positivity) (hC.trans (by linarith [Real.add_one_le_exp C])) _

end

variable [GoodMetric X] [ConnectedSpace X]

/-- One instrument works near x for all sizes. -/
private lemma play_near (ha : 0 < α) (hr : exp (2*α) < g.R) (he : 0 < ε)
    (j : ι) (hx : x ∈ H.outside) :
    ∃ U ∈ 𝓝 x, ∃ I : Instrument g.pane α ε,
      ∀ᶠ C : ℝ in atTop, ∀ k N : ℕ, 0 < k → C*k < N → ∀ y ∈ U ∩ H.outside,
        Transposes g.pane N (I.ask k y) (I.echo k y) (exp (C*k)) := by
  have hc : g.center j ∉ H.outside := fun h =>
    H.mem_outside.mp h j (H.hole j).center_inside
  obtain ⟨s,hs⟩ := spray_exists H.compact_outside hc hx
  obtain ⟨b,hb,hb',hlaunch⟩ := g.launch s ha hr he
  let r := min b 1
  have hpos : 0 < r := lt_min hb one_pos
  obtain ⟨I,hask,hecho⟩ := hlaunch (toneAt r) fun _ u =>
    (norm_tone hpos u).le.trans (min_le_left ..)
  have hsmall k (u : Fin k) : ‖toneAt r k u‖ < s.r :=
    (norm_tone hpos u).trans_lt (lt_of_le_of_lt (min_le_left ..) hb')
  obtain ⟨d,hd,hd'⟩ := exists_between (norm_pos_iff.mpr hs)
  obtain ⟨m,hm⟩ := s.branch.mer (g.center j)
  let ℓ := (-m).toNat
  have hbase i : Depth (g.center i) (-(ℓ:ℤ)) s.f := by
    by_cases hie : g.center i = g.center j
    · rw [hie]; exact hm.weaken (by unfold ℓ; omega)
    exact (s.branch.hol _ hie).depth.weaken (by omega)
  obtain ⟨A,hA⟩ := H.compact_outside.exists_bound_of_continuousOn (f:=s.f)
    (fun y hy => (s.branch.hol _ (ne_of_mem_of_not_mem hy hc)).continuousAt.continuousWithinAt)
  let B := (A+A)/d
  refine ⟨_,(s.g_hol x hx).continuousAt.norm.eventually (le_mem_nhds hd'), I,?_⟩
  filter_upwards [eventually_ge_atTop (ℓ:ℝ),eventually_ge_atTop (2*max (B/r) 1)]
    with C hC hC' k N hk hn y hy
  obtain ⟨hdy,hy⟩ := hy
  change d ≤ ‖s.g y‖ at hdy
  have hg := norm_pos_iff.mp (hd.trans_le hdy)
  let F z := (s.f z - s.f y)/s.g y
  have hF : g.Gate F ℓ B := by
    constructor
    · intro i
      simpa using! ((hbase i).sub ((depth_const (s.f y)).weaken (by omega))).div (sharp_const hg)
    · intro z hz
      exact ((s.branch.hol _ (hz j)).sub holAt_const).div holAt_const hg
    · intro z hz
      unfold F
      rw [norm_div]
      have hle := (norm_sub_le ..).trans (add_le_add (hA z hz) (hA y hy))
      exact div_le_div₀ ((norm_nonneg _).trans hle) hle hd hdy
  have hn' : k*ℓ ≤ N := by
    have : (ℓ:ℝ)*k ≤ N := (mul_le_mul_of_nonneg_right hC (by positivity)).trans hn.le
    rw [mul_comm]; exact_mod_cast this
  have hm := g.gate_mult hpos (min_le_right ..) hk hn' hC' hF
  let path z := s.m (y,z)
  have hp z (hz : ‖z‖ < s.r) : F (path z) = z := by
    unfold F path
    rw [s.lift hy hz,add_sub_cancel_left,mul_div_cancel_left₀ _ hg]
  have eval u : F (I.ask k y u) = toneAt r k u := by rw [hask]; exact hp _ (hsmall _ _)
  have hC0 := (Nat.cast_nonneg _).trans hC
  refine hm.transposes (Real.one_le_exp (by positivity)) (toneAt r k) path _ _
    (fun u => (I.near k y hy u).1) ?_ (fun u => (hask _ _ _).symm)
    (fun u => (s.bi hy (hsmall _ u)).right)
    (fun u i n => by rw [hecho]; rfl)
    (fun u => by rw [Function.comp_apply,eval,mult_zero hpos])
    (fun u => ?_)
  · intro u v e
    apply tone_inj hpos
    rw [← eval,← eval,e]
  · have e : (mult r k ∘ F) ∘ path =ᶠ[𝓝 (toneAt r k u)] mult r k := by
      filter_upwards [continuousAt_id.norm.eventually (gt_mem_nhds (hsmall _ u))]
        with z hz using congrArg (mult r k) (hp z hz)
    rw [e.deriv_eq,mult_der hpos hk]

lemma plays [Nonempty ι] : Plays g.pane := by
  obtain ⟨α,ha,hr⟩ := small_rate g.gt 2
  refine ⟨α,ha,fun ε he => ?_⟩
  let j : ι := Classical.ofNonempty
  choose U hU I h using fun x : H.outside => g.play_near ha hr he j x.2
  obtain ⟨t,ht⟩ := H.compact_outside.elim_nhds_subcover'
    (fun x hx => U ⟨x,hx⟩) (fun x hx => hU ⟨x,hx⟩)
  obtain ⟨C,hC⟩ := (eventually_all.mpr fun x : t => h x).exists
  let e := Fintype.equivFin t
  refine ⟨C,_,fun i => I (e.symm i),fun k N hk hn y hy => ?_⟩
  obtain ⟨x,hx,hxy⟩ := mem_iUnion₂.mp (ht hy)
  exact ⟨e ⟨x,hx⟩,by simpa using hC ⟨x,hx⟩ k N hk hn y ⟨hxy,hy⟩⟩

end Rig

variable [GoodMetric X] [CompactSpace X] [ConnectedSpace X] [Fintype ι] [Nonempty ι]

lemma score_plays (H : Config X ι) : ∃ g, Portable H g ∧ ∃ P : Pane H g, Plays P := by
  obtain ⟨_,⟨g⟩⟩ := rig_exists H
  exact ⟨_,g.portable,_,g.plays⟩

omit [Fintype ι] in
lemma score_slides (H : Config X ι) : Slides H := by
  let j : ι := Classical.ofNonempty
  exact slides H.compact_outside (c:=(H.hole j).center)
    (fun h => H.mem_outside.mp h j (H.hole j).center_inside)

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.RR
