module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Y.MW.Reed.Cane
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.DiskSeries.DiskLift
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.BasicOpen

/-!
# Scaling and coverage

On a fixed (possibly smaller) disk, points are distinct with the exact
radical coordinate; they cover all points with small coordinate since
the pencil has degree two. Scale that disk to get buds. This gives the
required complex germ, and sets up the finite-prime argument.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Y.MW.Reed.Cane
open Common LineBundle PowerSeries Filter

set_option autoImplicit false
set_option maxHeartbeats 50000

variable {K : Type} [NontriviallyNormedField K] {a r : ℝ}


private def dilate {δ : K} (h : δ ≠ 0) :
    DiskSeries K r →+* DiskSeries K (r / ‖δ‖) :=
  ((rescale δ).comp DiskSeries.val.toRingHom).codRestrict (DiskSeries.algebra K _) (by
    intro f t ht ht'
    have := (lt_div_iff₀ (norm_pos_iff.mpr h)).mp ht'
    apply (f.converges (by positivity) this).congr
    intro n
    change _ = ‖coeff n (rescale δ f.val)‖ * _
    rw [coeff_rescale,norm_mul,norm_pow,mul_pow]
    ring)

private lemma dil_val {δ : K} (h : δ ≠ 0) (f : DiskSeries K r) :
    (dilate h f).val = rescale δ f.val := rfl

private lemma dil_map {δ : K} (h : δ ≠ 0) :
    (dilate h).comp (algebraMap K (DiskSeries K r)) = algebraMap K _ := by
  refine RingHom.ext fun _ => DiskSeries.val_injective ?_
  simp [dil_val]
  ext i
  cases i <;> rw [coeff_rescale] <;> simp [coeff_C]

private lemma dil_X {δ : K} (h : δ ≠ 0) :
    dilate h (DiskSeries.X : DiskSeries K r) = δ • DiskSeries.X := by
  apply DiskSeries.val_injective
  simp [dil_val, Algebra.smul_def]

private lemma dil_eval [CompleteSpace K] {δ : K} (h : δ ≠ 0) (f : DiskSeries K r)
    (t : K) (ht ht') :
    DiskSeries.eval t ht (dilate h f) = DiskSeries.eval (δ*t) ht' f := by
  rw [DiskSeries.eval_apply, DiskSeries.eval_apply, dil_val]
  refine tsum_congr fun i => ?_
  rw [coeff_rescale,mul_pow]
  ring

variable [Algebra ℚ K] (J : Cane K a)

include J in
lemma pos : 0 < a := zero_lt_one.trans_le J.one_le

def hum : DiskSeries K a⁻¹ :=
  ⟨PowerSeries.mk fun i => coeff (i+1) (J.s.read (τ K)).val, by
    intro t ht ht'
    have hm : t*a < 1 := by rwa [← lt_div_iff₀ J.pos, one_div]
    refine ((summable_geometric_of_lt_one (mul_nonneg ht J.pos.le) hm).mul_left (a^2))
      |>.of_nonneg_of_le (by intros; positivity) ?_
    intro n
    rw [coeff_mk,mul_comm t,mul_pow, ← mul_assoc, mul_comm _ (a^n), ← pow_add]
    gcongr
    exact J.cap _⟩

lemma hum_coeff (i) : coeff i J.hum.val = coeff (i+1) (J.s.read (τ K)).val :=
  by simp [hum]

lemma hum_low : a⁻¹ ≤ ‖constantCoeff J.hum.val‖ := by
  rw [← coeff_zero_eq_constantCoeff, hum_coeff]
  exact J.lead

lemma hum_eq : J.s.read (τ K) = DiskSeries.X * J.hum := by
  ext i
  rw [map_mul, DiskSeries.val_X]
  cases i with
  | zero => simp [J.null]
  | succ i => rw [coeff_succ_X_mul, hum_coeff]

variable [Venue K]

abbrev Stage (K : Type) [NontriviallyNormedField K] [Algebra ℚ K] :=
  (L K).Total (algebraMap K K)

/-- Zero of a pencil member. -/
def Hit (y : T K) (z : K) : Prop :=
  (θ K).app y = z • ((σ K).pow 1).app y

lemma hit_size {y : T K} {z : K} (h : Hit y z) :
    g y = ‖z‖ * stamp y := by
  obtain ⟨u,r,rfl,_,e⟩ := slip y
  rw [g,e, stamp,e, ← mul_assoc, ← norm_mul]
  have h' : u.read (θ K) = z * u.read ((σ K).pow 1) := by
    change (u.pow 1).frame.coord _ = z • ((u.pow 1).frame.coord _ : K)
    rw [← map_smul]
    exact congrArg _ h
  rw [h']

lemma hit_exists (y : T K) (h : 0 < stamp y) : ∃ z : K, Hit y z := by
  rw [stamp,sz_pos,Section.order_eq_zero] at h
  obtain ⟨z,hz⟩ := (LineMod.isFrame_field ..).mpr h ((θ K).app y)
  exact ⟨z,hz.symm⟩

omit [Venue K] in
lemma hit_read {u : Stage K} (hu : u.coord (σ K) = 1) :
    Hit u.point (u.read (θ K)) := by
  change Hit (u.pow 1).point _
  apply (u.pow 1).frame.coord.injective
  rw [map_smul]
  change u.read (θ K) = _ * u.read ((σ K).pow 1)
  rw [Total.read_pow,hu,one_pow,mul_one]

def stage (f : (L K).Total (algebraMap K (DiskSeries K r))) (x : K) (hx : ‖x‖ < r) :
    Stage K :=
  (L K).mapTotal (DiskSeries.eval x hx).toRingHom
    (RingHom.ext (DiskSeries.eval x hx).commutes) f

lemma stage_sigma {f : (L K).Total (algebraMap K (DiskSeries K r))}
    (hf : f.coord (σ K) = 1) (x : K) (hx : ‖x‖ < r) :
    (stage f x hx).coord (σ K) = 1 := by
  rw [stage,mapTotal_coord,hf,map_one]

lemma stage_read (f : (L K).Total (algebraMap K (DiskSeries K r))) {n : ℕ}
    (x : K) (hx : ‖x‖ < r) (s : V K n) :
    (stage f x hx).read s = DiskSeries.eval x hx (f.read s) :=
  Total.map_read ..

def put (x : K) : T K :=
  if h : ‖x‖ < a⁻¹ then (stage J.s x h).point else 0

lemma put_def (x : K) (hx : ‖x‖ < a⁻¹) :
    J.put x = (stage J.s x hx).point := _root_.dite_eq_left hx

lemma hit (x : K) (hx : ‖x‖ < a⁻¹) : Hit (J.put x) (x^2) := by
  have := hit_read (stage_sigma J.s_sigma x hx)
  rwa [stage_read,J.square,map_pow,DiskSeries.eval_X,← J.put_def] at this

@[simp] lemma center : J.put 0 = 0 := by
  have h := hit_size (J.hit 0 (by rw [norm_zero]; exact inv_pos.mpr J.pos))
  simp at h
  by_contra e
  exact ((g_pos _).mpr e).ne' h

lemma sync {x y : K} (hx : ‖x‖ < a⁻¹) (hy : ‖y‖ < a⁻¹)
    (e : J.put x = J.put y) {n : ℕ} (s : V K n) :
    DiskSeries.eval x hx (J.s.read s) = DiskSeries.eval y hy (J.s.read s) := by
  rw [J.put_def x hx, J.put_def y hy] at e
  rw [← stage_read, ← stage_read,
    ext_sigma _ (stage_sigma J.s_sigma x hx) (stage_sigma J.s_sigma y hy) e]

structure Clear (r c : ℝ) : Prop where
  radius : 0 < r
  small : r ≤ a⁻¹
  inj {x y} : ‖x‖ < r → ‖y‖ < r → J.put x = J.put y → x = y
  high : a^2 ≤ c
  cap : MW.Cap K c
  low (x) (hx : ‖x‖ < r) : c⁻¹ ≤ ‖DiskSeries.eval x (hx.trans_le small) J.hum‖

namespace Clear

variable {J} {c : ℝ} (h : J.Clear r c)

include h in
lemma cover {y : T K} {z} (hy : Hit y z) (hz : ‖z‖ < r^2) :
    ∃ x, ∃ _ : ‖x‖ < r, x^2 = z ∧ J.put x = y := by
  refine fill (σ := (σ K).pow 1) (θ := θ K) (by simp [degree_V]) h.radius
    (fun x _ => J.put x) (fun _ hx _ hy => h.inj hx hy) ?_ ?_ ?_ hz y hy
  · rw [center, ← Section.order_eq_zero, ← sz_pos]
    change 0 < stamp _
    simp
  · intro x hx
    rw [center]
    by_contra e
    exact (Section.order_eq_zero.mp (order_theta (K := K) (x := x) (Ne.symm e))) hx
  · intro x hx
    exact J.hit x (hx.trans_le h.small)

include h in
lemma near (y : T K) {d : ℝ} (hd : 0 < d) (hdr : d ≤ r) (hy : c * g y < d^2) :
    ∃ x, ‖x‖ < d ∧ J.put x = y := by
  have cp := zero_lt_one.trans_le h.cap.one_le
  have d1 : d ≤ 1 := (hdr.trans h.small).trans (inv_le_one_of_one_le₀ J.one_le)
  have low : c⁻¹ ≤ stamp y := by
    rcases le_max_iff.mp (h.cap.low y) with m|m
    · apply False.elim
      have := mul_le_mul_of_nonneg_left m cp.le
      rw [mul_inv_cancel₀ cp.ne'] at this
      exact hy.not_ge ((pow_le_one₀ hd.le d1).trans this)
    exact m
  obtain ⟨z,hz⟩ := hit_exists y ((inv_pos.mpr cp).trans_le low)
  have nz : ‖z‖ < d^2 := by
    apply lt_of_le_of_lt _ hy
    rw [hit_size hz]
    calc
      _ = c * (‖z‖ * c⁻¹) := by field_simp
      _ ≤ _ := by gcongr
  obtain ⟨x,-,ex,px⟩ := h.cover hz (nz.trans_le (by gcongr))
  exact ⟨x, lt_of_pow_lt_pow_left₀ 2 hd.le (by rwa [← norm_pow,ex]), px⟩

include h in
/-- Scale to a closed disk inside the Clear radius. -/
lemma scale {b : ℝ} (hb : 1 < b) (hc : c ≤ b) (δ : K) (hne : δ ≠ 0) (hr : ‖δ‖ < r) :
    ∃ D : Bud K, D.δ = δ ∧ D.put = (fun t => J.put (δ*t)) ∧ D.Grows b := by
  have pd := norm_pos_iff.mpr hne
  have wide : 1 < a⁻¹ / ‖δ‖ := by
    rw [lt_div_iff₀ pd, one_mul]
    exact hr.trans_le h.small
  have small (t : K) (ht : ‖t‖ ≤ 1) : ‖δ*t‖ < r := by
    rw [norm_mul]; exact (mul_le_of_le_one_right pd.le ht).trans_lt hr
  let frame := (L K).mapTotal _ (dil_map hne) J.s
  let u := dilate hne J.hum
  have lead : a⁻¹ ≤ ‖constantCoeff u.val‖ := by
    simpa [u,dil_val,← coeff_zero_eq_constantCoeff,coeff_rescale] using J.hum_low
  let D : Bud K := {
    δ := δ
    ne := hne
    r := a⁻¹ / ‖δ‖
    wide := wide
    frame := frame
    sigma := by unfold frame; rw [mapTotal_coord,J.s_sigma,map_one]
    theta := by unfold frame; rw [Total.map_read,J.square,map_pow,dil_X]
    u := u
    tau := by unfold frame; rw [Total.map_read,J.hum_eq,map_mul,dil_X]
    lead := norm_pos_iff.mp ((inv_pos.mpr J.pos).trans_le lead)
    put t := J.put (δ*t)
    put_zero := by simp
    eval t ht := by
      have hδt := (small t ht).trans_le h.small
      rw [J.put_def _ hδt]
      change (E K).space.map _ _ ((E K).space.map _ _ _) = _
      rw [Sch.map_map]
      exact (E K).space.map_congr (RingHom.ext fun f => dil_eval hne f _ (ht.trans_lt wide) hδt) _ }
  have hδ := hr.trans_le h.small
  have hab := h.high.trans hc
  have ac : a ≤ b := (le_self_pow₀ J.one_le (by decide : 2 ≠ 0)).trans hab
  refine ⟨D,rfl,rfl, hb,hδ.le.trans (inv_le_one_of_one_le₀ J.one_le), ?_,
    (inv_anti₀ J.pos ac).trans lead, ?_, ?_⟩
  · intro i
    change ‖coeff i (dilate hne J.hum).val‖ ≤ _
    rw [dil_val,coeff_rescale,hum_coeff,norm_mul,norm_pow]
    apply (mul_le_mul_of_nonneg_left (J.cap (i+1)) (pow_nonneg pd.le i)).trans
    apply le_trans _ hab
    rw [show i+1+1=i+2 from rfl,pow_add,←mul_assoc,← mul_pow]
    exact mul_le_of_le_one_left (sq_nonneg _) (pow_le_one₀ (mul_nonneg pd.le J.pos.le)
      (by rw [← le_div_iff₀ J.pos,one_div]; exact hδ.le))
  · intro t ht
    change _ ≤ ‖DiskSeries.eval _ _ (dilate hne J.hum)‖
    rw [dil_eval hne _ _ _ ((small t ht).trans_le h.small)]
    exact (inv_anti₀ (zero_lt_one.trans_le h.cap.one_le) hc).trans (h.low _ (small t ht))
  · intro y hy
    have : c * g y < ‖δ‖^2 :=
      (mul_le_mul_of_nonneg_right hc (g_nonneg y)).trans_lt (lt_of_not_ge hy)
    obtain ⟨x,hx,ex⟩ := h.near y pd hr.le this
    refine ⟨x / δ, by rw [norm_div]; exact div_le_one_of_le₀ hx.le pd.le, ?_⟩
    change J.put (δ * (x / δ)) = y
    rwa [mul_div_cancel₀ _ hne]

end Clear

open Metric Topology

lemma basalt : Basalt := by
  obtain ⟨a,⟨J⟩⟩ := canes.1
  obtain ⟨d,hd⟩ := (tuned.tight ℂ).cap
  let b := max (max (2*a) (a^2)) d
  have hb2 : 2*a ≤ b := (le_max_left ..).trans (le_max_left ..)
  have hb : 1 < b := by linarith [J.one_le]
  let u := J.hum.run
  have zero : ‖(0 : ℂ)‖ < a⁻¹ := by rw [norm_zero]; exact inv_pos.mpr J.pos
  have lead : a⁻¹ ≤ ‖u 0‖ := by
    simpa [u,J.hum.run_eq_eval 0 zero] using J.hum_low
  have nz := norm_pos_iff.mp ((inv_pos.mpr J.pos).trans_le lead)
  have hu : ContinuousAt u 0 := (J.hum.analytic_run 0 zero).continuousAt
  have hm : ContinuousAt (fun x => u (-x)) (0 : ℂ) :=
    ContinuousAt.comp (f := (-·)) (g := u) (by simpa using hu) continuousAt_id.neg
  obtain ⟨r,hr,hs⟩ : ∃ r : ℝ, 0 < r ∧
      ∀ ⦃x⦄, dist x 0 < r → b⁻¹ < ‖u x‖ ∧ u x + u (-x) ≠ 0 := by
    refine Metric.eventually_nhds_iff.mp ((hu.norm.eventually (lt_mem_nhds ?_)).and
      ((hu.add hm).eventually (compl_singleton_mem_nhds ?_)))
    · exact (inv_strictAnti₀ J.pos (by linarith [J.pos])).trans_le lead
    · simpa [← two_mul] using nz
  have clear : J.Clear (min r a⁻¹) b := by
    refine ⟨lt_min hr (inv_pos.mpr J.pos),min_le_right .., ?_,
      (le_max_right ..).trans (le_max_left ..), hd.mono (le_max_right ..), ?_⟩
    · intro x y hx hy e
      obtain ⟨xr,xs⟩ := lt_min_iff.mp hx
      have ys := (lt_min_iff.mp hy).2
      have eq := J.sync xs ys e (θ ℂ)
      rw [J.square,map_pow,map_pow,DiskSeries.eval_X,DiskSeries.eval_X] at eq
      rcases sq_eq_sq_iff_eq_or_eq_neg.mp eq.symm with rfl|rfl
      · rfl
      have t := J.sync xs ys e (τ ℂ)
      rw [J.hum_eq,map_mul,map_mul,DiskSeries.eval_X,DiskSeries.eval_X,
        ← DiskSeries.run_eq_eval,← DiskSeries.run_eq_eval,neg_mul] at t
      have : x * (u x + u (-x)) = 0 := by rw [mul_add]; exact eq_neg_iff_add_eq_zero.mp t
      rw [(mul_eq_zero.mp this).resolve_right (hs (by simpa using xr)).2, neg_zero]
    · intro x hx
      rw [← DiskSeries.run_eq_eval]
      exact (hs (by simpa using (lt_min_iff.mp hx).1)).1.le
  obtain ⟨s,sp,sr⟩ := exists_between clear.radius
  refine ⟨b,s,J.put,sp,fun δ ne sm => ?_⟩
  obtain ⟨D,dδ,f,g⟩ := clear.scale hb le_rfl δ ne (sm.trans_lt sr)
  exact ⟨D,dδ,g,fun t _ => congrFun f t⟩

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Y.MW.Reed.Cane
