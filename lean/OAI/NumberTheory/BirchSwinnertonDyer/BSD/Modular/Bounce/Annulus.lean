module
public import Mathlib.Analysis.Complex.AbsMax
public import Mathlib.Analysis.Complex.CanonicalDecomposition

/-!
# Leading coefficient estimates with suppression on a patch

A function analytic on a closed disk near unit size has sup bound M.
If in addition there is a better bound in some interior patch,
the leading Taylor coefficient enjoys a better bound fixing the patch.
We use a two-constants argument by max modulus on an annulus
and the Blaschke factor.

For algebraicity from a self-match on the unit disk.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Modular.Bounce
open Filter Metric Set
open scoped Topology
variable {f g : ℂ → ℂ} {k : ℕ} {b : ℂ}

def Lead (f : ℂ → ℂ) (k : ℕ) (b : ℂ) : Prop :=
  ∃ g : ℂ → ℂ, AnalyticAt ℂ g 0 ∧ g 0 = b ∧ f =ᶠ[𝓝 0] fun z => z^k * g z

lemma Lead.mul (h : Lead f k b) (ha : AnalyticAt ℂ g 0) (he : g 0 = 1) :
    Lead (fun z => f z * g z) k b := by
  obtain ⟨u,hu,h0,eq⟩ := h
  refine ⟨fun z => u z * g z, hu.mul ha, by simp [he,h0], ?_⟩
  filter_upwards [eq] with z ez
  rw [ez, mul_assoc]

lemma Lead.factor {S} (h : Lead f k b) (ha : AnalyticOnNhd ℂ f S) :
    ∃ g : ℂ → ℂ, AnalyticOnNhd ℂ g S ∧ g 0 = b ∧ ∀ z, f z = z^k * g z := by
  obtain ⟨u,hu,rfl,e⟩ := h
  refine ⟨fun z => if z = 0 then u z else f z / z^k, ?_, by simp, fun z => ?_⟩
  · intro z hz
    by_cases h : z = 0
    · subst z
      refine hu.congr ?_
      filter_upwards [e] with w ew
      split
      · rfl
      · rw [ew, mul_div_cancel_left₀ _ (pow_ne_zero _ ‹_›)]
    · refine ((ha z hz).div (analyticAt_id.pow k) (pow_ne_zero _ h)).congr ?_
      filter_upwards [eventually_ne_nhds h] with w hw
      simp [hw]
  · dsimp only
    split
    · subst z; exact e.self_of_nhds
    · rw [mul_div_cancel₀ _ (pow_ne_zero _ ‹_›)]

private lemma max_principle {S : Set ℂ} {C : ℝ} (hs : IsCompact S)
    (ha : AnalyticOnNhd ℂ f S)
    (h : ∀ z ∈ frontier S, ‖f z‖ ≤ C) {z} (hz : z ∈ S) : ‖f z‖ ≤ C :=
  Complex.norm_le_of_forall_mem_frontier_norm_le hs.isBounded
    ⟨ha.differentiableOn, by rw [hs.isClosed.closure_eq]; exact ha.continuousOn⟩
    h (subset_closure hz)

variable {r M : ℝ}

lemma Lead.disk (h : Lead f k b) (hr : 0 < r)
    (ha : AnalyticOnNhd ℂ f (closedBall 0 r))
    (hM : ∀ z ∈ closedBall 0 r, ‖f z‖ ≤ M)
    {z : ℂ} (hz : ‖z‖ ≤ r) :
    ‖f z‖ ≤ M * (‖z‖/r)^k := by
  obtain ⟨g,hg,-,e⟩ := h.factor ha
  rw [e, norm_mul, norm_pow, div_pow, mul_div_left_comm]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  refine max_principle (isCompact_closedBall _ _) hg ?_ (by simpa)
  rw [frontier_closedBall _ hr.ne']
  intro w hw
  rw [le_div_iff₀' (by positivity)]
  have a := hM w (sphere_subset_closedBall hw)
  rwa [e,norm_mul,norm_pow, mem_sphere_zero_iff_norm.mp hw] at a

variable {a : ℂ} {ε : ℝ}

private lemma bound_factor (ha : ‖a‖ < r) (hr : r ≤ 1) {z : ℂ}
    (hz : ‖z‖ ≤ r) (he : 0 < ε) (hd : ε ≤ dist z a) :
    ‖Complex.canonicalFactor r a z‖ ≤ 2/ε := by
  have hr0 : 0 < r := (norm_nonneg _).trans_lt ha
  rw [Complex.canonicalFactor_apply, norm_div, norm_mul,
    Complex.norm_real, Real.norm_of_nonneg hr0.le, ←dist_eq_norm z a]
  calc
    _ ≤ (2*r)/(r*ε) := by
      gcongr
      refine (norm_sub_le ..).trans ?_
      rw [norm_pow, Complex.norm_real, Real.norm_of_nonneg hr0.le, norm_mul,
        Complex.norm_conj]
      nlinarith [norm_nonneg a]
    _ = _ := by field_simp

private lemma Lead.ring (h : Lead f k b)
    (hr : r < 1) (he : 0 < ε) (hea : ε < ‖a‖) (ha : ‖a‖ < r)
    {L : ℕ} (hL : 2/ε ≤ 2^L)
    (hf : AnalyticOnNhd ℂ f (closedBall 0 r)) (hM : 0 ≤ M)
    (hout : ∀ z ∈ closedBall 0 r, ‖f z‖ ≤ M)
    (hin : ∀ z ∈ closedBall 0 r, dist z a ≤ ε → ‖f z‖ ≤ M * (‖z‖/2)^k) :
    ‖b‖^L * (r^L * ‖Complex.canonicalFactor r a 0‖)^k ≤ M^L := by
  have rp := (he.trans hea).trans ha
  obtain ⟨g,hg,hb,e⟩ := h.factor hf
  let S := closedBall 0 r \ ball a ε
  have hs : IsCompact S := (isCompact_closedBall ..).diff isOpen_ball
  have h0 : 0 ∈ S := ⟨mem_closedBall_self rp.le, by simpa using hea.le⟩
  let H (z : ℂ) := ((r:ℂ)^k * g z)^L * Complex.canonicalFactor r a z ^ k
  have hu (z) : ‖H z‖ = (r^k * ‖g z‖)^L * ‖Complex.canonicalFactor r a z‖^k := by
    simp [H, abs_of_pos rp]
  suffices ‖H 0‖ ≤ M^L by
    rw [hu, hb, mul_pow, pow_right_comm] at this
    rwa [mul_pow, ←mul_assoc, mul_comm (‖b‖^L)]
  refine max_principle hs ?_ ?_ h0
  · intro z hz
    have ne : z ≠ a := fun e => hz.2 (e.symm ▸ mem_ball_self he)
    exact ((analyticAt_const.mul (hg z hz.1)).pow _).mul
      ((Complex.analyticOnNhd_canonicalFactor r a z ne).pow _)
  intro z hz
  rw [hu]
  obtain ⟨hzr,hze⟩ := hs.isClosed.frontier_subset hz
  rcases (mem_closedBall_zero_iff.mp hzr).eq_or_lt with eq|lt
  · rw [Complex.norm_canonicalFactor_eval_circle_eq_one (by simpa) (by simpa), one_pow, mul_one]
    apply pow_le_pow_left₀ (by positivity)
    simpa [e, eq] using hout z hzr
  have hd : dist z a ≤ ε := by
    by_contra! hn
    refine hz.2 (mem_interior_iff_mem_nhds.mpr ?_)
    filter_upwards [continuous_norm.continuousAt.eventually (gt_mem_nhds lt),
      (continuous_id.dist continuous_const).continuousAt.eventually (lt_mem_nhds hn)]
      with w (hw : ‖w‖ < r) (hw' : ε < dist w a)
    exact ⟨by simpa using hw.le, not_lt_of_ge hw'.le⟩
  have nz : 0 < ‖z‖ := norm_pos_iff.mpr fun eq => hea.not_ge (by simpa [eq] using hd)
  have i := hin z hzr hd
  rw [e,norm_mul,norm_pow,div_pow,mul_div_left_comm] at i
  have j := le_of_mul_le_mul_left i (by positivity)
  have jf := (bound_factor ha hr.le lt.le he (not_lt.mp hze)).trans hL
  calc
    _ ≤ (1^k * (M/2^k))^L * (2^L)^k := by gcongr
    _ = _ := by
      rw [one_pow,one_mul,div_pow,pow_right_comm,div_mul_cancel₀ _ (by positivity)]

theorem annulus {P : ℂ → Prop} (ha0 : 0 < ‖a‖) (ha : ‖a‖ < 1) (hp : ∀ᶠ z in 𝓝 a, P z) :
    ∃ r ∈ Ioo (0 : ℝ) 1, ∃ L : ℕ, 0 < L ∧ ∃ D : ℝ, 1 < D ∧
      ∀ (f : ℂ → ℂ) (k b) (M : ℝ),
      Lead f k b → AnalyticOnNhd ℂ f (closedBall 0 r) → 0 ≤ M →
      (∀ z ∈ closedBall 0 r, ‖f z‖ ≤ M) →
      (∀ z ∈ closedBall 0 r, P z → ‖f z‖ ≤ M * (‖z‖/2)^k) →
      ‖b‖^L * D^k ≤ M^L := by
  obtain ⟨ε,he,hp⟩ := nhds_basis_closedBall.eventually_iff.mp
    (hp.and (eventually_ne_nhds (norm_pos_iff.mp ha0)))
  have hea : ε < ‖a‖ := lt_of_not_ge fun ge => (hp (x:=0) (by simpa)).2 rfl
  obtain ⟨L,hL⟩ := pow_unbounded_of_one_lt (2/ε) one_lt_two
  have hpos : 0 < L := by
    by_contra! h
    rw [show L = 0 by omega,pow_zero, div_lt_iff₀ he] at hL
    linarith
  have ev : ∀ᶠ r in 𝓝[<] (1 : ℝ), ‖a‖ < r^L * r :=
    ((continuous_id.pow L).mul continuous_id).continuousAt.continuousWithinAt.eventually
      (lt_mem_nhds (by simpa))
  obtain ⟨r,hd,har,hr⟩ := (ev.and (eventually_mem_set.mpr (Ioo_mem_nhdsLT ha))).exists
  have rp := ha0.trans har
  refine ⟨r,⟨rp,hr⟩,L,hpos,r^L * ‖Complex.canonicalFactor r a 0‖,?_,?_⟩
  · simp [Complex.canonicalFactor_apply, abs_of_pos rp]
    rwa [sq, mul_div_mul_left _ _ rp.ne', ← mul_div_assoc, one_lt_div ha0]
  · intro f k b M h hf hm hmax hi
    exact h.ring hr he hea har hL.le hf hm hmax (fun z hz hze => hi z hz (hp hze).1)

/-! ### Denominator clearing and bounds on polynomials -/

lemma clear_denominator {K : Set ℂ} (hc : IsCompact K)
    (ha : AnalyticAt ℂ f 0) (hf : MeromorphicOn f K) :
    ∃ B : ℂ → ℂ, (∀ z, AnalyticAt ℂ B z) ∧ B 0 = 1 ∧
      AnalyticOnNhd ℂ (f * B) K := by
  refine hc.induction_on (p := fun S => ∃ B : ℂ → ℂ,
    (∀ z, AnalyticAt ℂ B z) ∧ B 0 = 1 ∧ AnalyticOnNhd ℂ (f * B) S) ?_ ?_ ?_ ?_
  · exact ⟨fun _ => 1, fun _ => analyticAt_const, rfl, fun _ h => h.elim⟩
  · rintro s t h ⟨B,hB,h0,hh⟩
    exact ⟨B,hB,h0,hh.mono h⟩
  · rintro s t ⟨B,hB,h0,hh⟩ ⟨C,hC,h0',hh'⟩
    refine ⟨B * C, fun z => (hB z).mul (hC z), by simp [h0,h0'], ?_⟩
    rintro z (hz|hz)
    · rw [←mul_assoc]; exact (hh z hz).mul (hC z)
    · rw [mul_comm B, ←mul_assoc]; exact (hh' z hz).mul (hB z)
  · intro x hx
    suffices ∃ B : ℂ → ℂ, (∀ z, AnalyticAt ℂ B z) ∧ B 0 = 1 ∧ AnalyticAt ℂ (f * B) x by
      obtain ⟨B,hB,h0,hh⟩ := this
      exact ⟨_, nhdsWithin_le_nhds (isOpen_analyticAt ℂ _ |>.mem_nhds hh), B,hB,h0,fun _ hz => hz⟩
    by_cases h : x = 0
    · exact ⟨1,fun _ => analyticAt_const, rfl, by simpa [h]⟩
    obtain ⟨n,hn⟩ := hf x hx
    refine ⟨fun z => (z-x)^n * ((-x)^n)⁻¹, fun z => by fun_prop, by simp [h], ?_⟩
    convert! hn.mul (analyticAt_const (v:=((-x)^n)⁻¹)) using 1
    ext
    simp
    ring

structure Box (K : Set ℂ) (C : ℝ) (F : ℂ → ℂ) : Prop where
  pos : 0 ≤ C
  analytic : AnalyticOnNhd ℂ F K
  bound : ∀ z ∈ K, ‖F z‖ ≤ C

variable {K : Set ℂ} {C D : ℝ}

lemma Box.const (h : ‖b‖ ≤ C) : Box K C (fun _ => b) :=
  ⟨(norm_nonneg _).trans h, fun _ _ => analyticAt_const, fun _ _ => h⟩

lemma Box.mul (hf : Box K C f) (hg : Box K D g) :
    Box K (C*D) (f*g) where
  pos := mul_nonneg hf.pos hg.pos
  analytic := hf.analytic.mul hg.analytic
  bound z hz := by
    rw [Pi.mul_apply, norm_mul]
    exact mul_le_mul (hf.bound _ hz) (hg.bound _ hz) (norm_nonneg _) hf.pos

lemma Box.pow (hf : Box K C f) (n : ℕ) :
    Box K (C^n) (f^n) where
  pos := pow_nonneg hf.pos n
  analytic := hf.analytic.pow _
  bound z hz := by
    rw [Pi.pow_apply, norm_pow]
    exact pow_le_pow_left₀ (norm_nonneg _) (hf.bound _ hz) _

lemma box_sum {ι : Type} [Fintype ι] {h : ι → ℂ → ℂ}
    (hh : ∀ i, Box K C (h i)) (h0 : 0 ≤ C) (he : Fintype.card ι * C ≤ D) :
    Box K D (fun z => ∑ i, h i z) where
  pos := (by positivity : 0 ≤ Fintype.card ι * C).trans he
  analytic z hz := by
    exact Finset.analyticAt_fun_sum _ fun i _ => (hh i).analytic z hz
  bound z hz := by
    refine (norm_sum_le ..).trans (le_trans
      (Finset.sum_le_sum fun i _ => (hh i).bound z hz) ?_)
    simpa

variable {B F : ℂ → ℂ}

structure Parcel (K : Set ℂ) (C : ℝ) (f B : ℂ → ℂ) : Prop where
  one : 1 ≤ C
  dry : Box K C B
  wet : Box K C (f * B)

lemma pack (hc : IsCompact K) (hB : AnalyticOnNhd ℂ B K)
    (h : AnalyticOnNhd ℂ (f * B) K) :
    ∃ C, Parcel K C f B := by
  obtain ⟨c,hc'⟩ := hc.exists_bound_of_continuousOn hB.continuousOn
  obtain ⟨d,hd⟩ := hc.exists_bound_of_continuousOn h.continuousOn
  refine ⟨max 1 (max c d), le_max_left .., ⟨by positivity,hB,?_⟩, ⟨by positivity,h,?_⟩⟩
  · exact fun z hz => le_max_of_le_right (le_max_of_le_left (hc' z hz))
  · exact fun z hz => le_max_of_le_right (le_max_of_le_right (hd z hz))

variable {n : ℕ}

lemma Parcel.term (h : Parcel K C f B) (i : Fin n) :
    Box K (C^n) (f^i.val * B^n) := by
  have he : i.val + (n-i.val) = n := by omega
  simpa only [mul_pow, mul_assoc, ←pow_add, he] using
    (h.wet.pow i.val).mul (h.dry.pow (n-i.val))

abbrev Grid (n : ℕ) := Fin n × Fin n → ℤ

def eval (p : Grid n) (x y : ℂ) :=
  ∑ i, (p i : ℂ) * (x^i.1.val * y^i.2.val)

lemma eval_box (hf : Parcel K C f B) (hg : Parcel K D g F)
    {p : Grid n} (hp : ∀ i, |p i| ≤ 2^n) :
    Box K ((8*(C*D))^n) (fun z => eval p (f z) (g z) * (B z * F z)^n) := by
  have hc := hf.dry.pos
  have hd := hg.dry.pos
  simp only [eval, Finset.sum_mul]
  refine box_sum (C:=2^n * (C^n * D^n)) ?_ (by positivity) ?_
  · intro i
    have h : ‖(p i : ℂ)‖ ≤ 2^n := by
      rw [Complex.norm_intCast]
      exact_mod_cast hp i
    convert! (Box.const h).mul ((hf.term i.1).mul (hg.term i.2)) using 1
    funext z
    simp only [mul_pow, Pi.mul_apply, Pi.pow_apply]
    ring
  · simp only [Fintype.card_prod, Fintype.card_fin, Nat.cast_mul]
    have hn : (n:ℝ) ≤ 2^n := by exact_mod_cast (Nat.lt_two_pow_self (n:=n)).le
    calc
      _ ≤ 2^n * 2^n * (2^n * (C^n*D^n)) := by gcongr
      _ = _ := by simp only [←mul_pow]; ring

private lemma local_box (hf : AnalyticAt ℂ f 0) (hg : AnalyticAt ℂ g 0) :
    ∃ s : ℝ, 0 < s ∧ ∃ A : ℝ, 1 ≤ A ∧
      ∀ (m : ℕ) (p : Grid m), (∀ i, |p i| ≤ 2^m) →
      Box (closedBall 0 s) (A^m) (fun z => eval p (f z) (g z)) := by
  obtain ⟨s,hs,h⟩ := nhds_basis_closedBall.mem_iff.mp
    (inter_mem ((isOpen_analyticAt ℂ f).mem_nhds hf) ((isOpen_analyticAt ℂ g).mem_nhds hg))
  have hi : AnalyticOnNhd ℂ (1 : ℂ → ℂ) (closedBall 0 s) := fun _ _ => analyticAt_const
  obtain ⟨c,hc⟩ := pack (f:=f) (isCompact_closedBall ..) hi
    (by rw [mul_one]; exact fun z hz => (h hz).1)
  obtain ⟨d,hd⟩ := pack (f:=g) (isCompact_closedBall ..) hi
    (by rw [mul_one]; exact fun z hz => (h hz).2)
  refine ⟨s,hs,8*(c*d),one_le_mul_of_one_le_of_one_le (by norm_num)
    (one_le_mul_of_one_le_of_one_le hc.one hd.one),fun m p hp => ?_⟩
  simpa using eval_box hc hd hp

def Match (f g : ℂ → ℂ) : Prop :=
  ∀ δ : ℝ, 0 < δ → ∃ a : ℂ, 0 < ‖a‖ ∧ ‖a‖ < 1 ∧
    ∀ᶠ z in 𝓝 a, ∃ w : ℂ, ‖w‖ ≤ δ * ‖z‖ ∧ f z = f w ∧ g z = g w

theorem Match.bound (hm : Match f g)
    (hf : AnalyticAt ℂ f 0) (hg : AnalyticAt ℂ g 0)
    (hfm : MeromorphicOn f (ball 0 1)) (hgm : MeromorphicOn g (ball 0 1)) :
    ∃ L : ℕ, 0 < L ∧ ∃ d : ℝ, 1 < d ∧ ∃ c : ℝ, 1 ≤ c ∧
      ∀ n (p : Grid n), (∀ i, |p i| ≤ 2^n) →
      ∀ k b, Lead (fun z => eval p (f z) (g z)) k b →
        ‖b‖^L * d^k ≤ c^n := by
  obtain ⟨s,hs,A,hA,hloc⟩ := local_box hf hg
  obtain ⟨a,ha0,ha,he⟩ := hm (s/2) (by positivity)
  obtain ⟨r,⟨hr0,hr⟩,L,hL,d,hd,hann⟩ := annulus ha0 ha he
  have hc := isCompact_closedBall (0:ℂ) r
  have sub := closedBall_subset_ball (x:=(0:ℂ)) hr
  obtain ⟨B,hB,B0,hfB⟩ := clear_denominator hc hf (hfm.mono_set sub)
  obtain ⟨F,hF,F0,hgF⟩ := clear_denominator hc hg (hgm.mono_set sub)
  obtain ⟨C,hC⟩ := pack hc (fun z _ => hB z) hfB
  obtain ⟨D,hD⟩ := pack hc (fun z _ => hF z) hgF
  have cd := one_le_mul_of_one_le_of_one_le hC.one hD.one
  let c := max (8*(C*D)) (A*(C*D))
  have c1 : 1 ≤ c := le_max_of_le_right (one_le_mul_of_one_le_of_one_le hA cd)
  have cd0 := zero_le_one.trans cd
  have A0 := zero_le_one.trans hA
  refine ⟨L,hL,d,hd,c^L,one_le_pow₀ c1,fun n p hp k b h => ?_⟩
  have box := eval_box hC hD hp
  rw [pow_right_comm]
  refine hann _ k b (c^n) ?_ box.analytic (pow_nonneg (zero_le_one.trans c1) _) ?_ ?_
  · exact h.mul (g:=fun z => (B z * F z)^n) (((hB _).mul (hF _)).pow _) (by simp [B0,F0])
  · exact fun z hz => (box.bound z hz).trans
      (pow_le_pow_left₀ (mul_nonneg (by norm_num) cd0) (le_max_left ..) _)
  · rintro z hz ⟨w,hw,e,e'⟩
    have ws : ‖w‖ ≤ s := by
      nlinarith only [hw,hs,(mem_closedBall_zero_iff.mp hz).trans hr.le]
    have val := hloc n p hp
    have bound := h.disk hs val.analytic val.bound ws
    rw [norm_mul, e, e']
    calc
      _ ≤ (A^n * (‖w‖/s)^k) * (C*D)^n :=
        mul_le_mul bound (((hC.dry.mul hD.dry).pow n).bound z hz) (norm_nonneg _) (by positivity)
      _ = (A*(C*D))^n * (‖w‖/s)^k := by rw [mul_pow A, mul_right_comm]
      _ ≤ _ := by
        have : ‖w‖/s ≤ ‖z‖/2 := by rw [div_le_iff₀ hs]; linarith only [hw]
        have : A*(C*D) ≤ c := le_max_right ..
        gcongr

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Modular.Bounce
