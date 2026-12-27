module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.RR.Rewind

/-! # Simple poles, invariant kernel and geometric approximation -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.RR
open Set Filter Topology Metric RS
open scoped Classical

variable {X : Type} [MetricSpace X] [Surface X]

open Laurent Note
open Real (exp)
variable {p : Gauge X} {x y : X} {f g : X → ℂ} {z w : ℂ}
variable {ι : Type} {H : Config X ι}


variable {path : ℂ → X} {a : ℂ} {R : ℝ}

namespace Gauge
variable (p : Gauge X)

/-- Single pole section with vector residue the velocity of a path. -/
def beacon (path : ℂ → X) (a : ℂ) : X → ℂ :=
  let c := germChart (path a)
  p.stamp (path a) (deriv (c.symm ∘ path) a • fun y => (c.symm y - 0)⁻¹)

lemma beacon_away (hx : x ≠ path a) : Depth x (p.d x) (p.beacon path a) := by
  unfold beacon
  have h := ((germChart (path a)).sharp_sub (germChart_src (path a))).inv
  rw [germChart_zero] at h
  exact p.stamp_away (h.depth.smul _).mer hx

lemma beacon_eq (hd : p.d (path a) = 0) (hp : HolAt path a)
    (hf : ÉtAt f (path a)) (h0 : f (path a) = 0) :
    p.beacon path a = p.stamp (path a) (deriv (f ∘ path) a • f⁻¹) := by
  let c := germChart (path a)
  have hc := germChart_src (path a)
  have e : c 0 = path a := germChart_zero _
  have ht : path a ∈ c.target := e ▸ c.map_source hc
  have ea : (c.symm ∘ path) a = 0 := by simpa only [e,Function.comp_apply] using c.left_inv hc
  have der : deriv (f ∘ path) a = deriv (f ∘ c) 0 * deriv (c.symm ∘ path) a := by
    have ha := holAt_complex.mp (hf.holAt.comp_of_eq (c.holAt hc) e)
    have hb := holAt_complex.mp ((c.symm.holAt ht).comp hp)
    refine ((ha.differentiableAt.hasDerivAt.comp_of_eq a
      hb.differentiableAt.hasDerivAt ea.symm).congr_of_eventuallyEq ?_).deriv
    filter_upwards [hp.continuousAt.eventually (c.target_mem_nhds ht)]
      with z hz using congrArg f (c.right_inv hz).symm
  unfold beacon
  apply p.stamp_congr
  rw [hd,der,mul_comm, mul_smul,← smul_sub]
  have h := pole_change (p:=f) c hc (by rwa [e]) (by rwa [e])
  rw [e] at h
  exact h.smul _

lemma beacon_product (hd : p.d (path a) = 0) (hp : HolAt path a)
    (hf : ÉtAt f (path a)) (h0 : f (path a) = 0) :
    Depth (path a) 0 (f * p.beacon path a) ∧
    fill (f * p.beacon path a) (path a) = deriv (f ∘ path) a := by
  let d := deriv (f ∘ path) a
  have hs := hf.sharp h0
  have ht : Depth (path a) 0 (p.beacon path a - d • f⁻¹) := by
    rw [p.beacon_eq hd hp hf h0, ← hd]
    exact p.stamp_here (hs.inv.depth.smul d).mer
  have hl : Depth (path a) 1 (f * p.beacon path a - fun _ => d) := by
    refine (hs.depth.mul_reg ht).congr ?_
    filter_upwards [hs.eventually_ne] with y hy
    simp only [Pi.mul_apply,Pi.sub_apply,Pi.smul_apply,smul_eq_mul,Pi.inv_apply,mul_sub]
    rw [mul_left_comm _ d,mul_inv_cancel₀ hy,mul_one]
  have hd0 := hl.weaken (show (0:ℤ) ≤ 1 by decide)
  refine ⟨hd0.of_sub (depth_const _), ?_⟩
  have h := hd0.depth_one_iff.mp hl
  rwa [map_sub,Pi.sub_apply,holAt_const.fill_eq,sub_eq_zero] at h

end Gauge

namespace Vessel
variable (q : Vessel p R)

lemma beacon (hz : ‖z‖ ≤ R) (he : q.c z = path a) (hd : p.d (path a) = 0)
    (hp : HolAt path a) :
    p.beacon path a =
      (deriv (q.c.symm ∘ path) a / fill q.r (path a)) • q.mode z (-1) := by
  let t (y : X) := q.c.symm y - z
  have ht : path a ∈ q.c.target := he ▸ q.c.map_source (q.src hz)
  have h0 : t (path a) = 0 := by rw [← he]; simp [t,q.left hz]
  have hu : ÉtAt t (path a) := (ét_sub_right z _).comp (q.c.symm.étAt ht)
  have e : deriv (t ∘ path) a = deriv (q.c.symm ∘ path) a := by
    change deriv (fun w => (q.c.symm ∘ path) w - z) a = _
    rw [deriv_sub_const]
  have hr := q.frame hz
  rw [he,hd] at hr
  have h : p.stamp (path a) (fill q.r (path a) • t⁻¹) = q.mode z (-1) := by
    rw [mode,he]
    symm
    refine p.stamp_congr ?_
    rw [hd]
    refine (hr.depth.sub_fill.mul (hu.sharp h0).inv.depth).congr (.of_forall fun y => ?_)
    simp [t,model,tone,sub_mul]
  rw [p.beacon_eq hd hp hu h0,e,← h,← map_smul,smul_smul,
    div_mul_cancel₀ _ (fill_ne hr)]

end Vessel

/-- Exterior geometric tail. -/
def resid (z : ℂ) (N : ℕ) := tone z (-1) - spool (fun k : Fin N => z ^ k.val)

lemma resid_eq (hw : w ≠ 0) (hz : w ≠ z) (N : ℕ) :
    resid z N w = (z/w)^N / (w-z) := by
  have eq : ∑ k : Fin N, w⁻¹ ^ k.val * z ^ k.val = ∑ k ∈ Finset.range N, (z/w)^k := by
    simp only [← mul_pow,mul_comm w⁻¹,← div_eq_mul_inv]
    exact Fin.sum_univ_eq_sum_range (fun k => (z/w)^k) N
  have hn : z/w ≠ 1 := mt (div_eq_one_iff_eq hw).mp hz.symm
  rw [resid,Pi.sub_apply,tone,zpow_neg_one,spool_inv,eq,geom_sum_eq hn,
    show z/w - 1 = -(w-z)/w by field_simp; ring]
  have := sub_ne_zero.mpr hz
  field_simp; ring

lemma resid_collar {r s : ℝ} (hz : ‖z‖ ≤ r) (hs : r < s) (R : ℝ) (N : ℕ) :
    Collar R s (resid z N) ((r/s)^N / (s-r)) := by
  have hr := (norm_nonneg _).trans hz
  have hs0 := hr.trans_lt hs
  have hd := sub_pos.mpr hs
  have hw w (h : s ≤ ‖w‖) : w ≠ 0 ∧ w ≠ z :=
    ⟨norm_pos_iff.mp (hs0.trans_le h),
      ne_of_apply_ne _ (hz.trans_lt (hs.trans_le h)).ne'⟩
  refine ⟨by positivity,fun w h =>
    (tone_hol (hw w h.1).2 _).sub (spool_hol _ (hw w h.1).1),fun w h => ?_⟩
  rw [resid_eq (hw w h.1).1 (hw w h.1).2,norm_div,norm_pow,norm_div]
  gcongr
  · exact h.1
  · linarith [h.1,norm_le_norm_sub_add w z]

lemma resid_nat (hz : z ≠ 0) (N n : ℕ) :
    coeff n (resid z N) = -(z⁻¹ ^ (n+1)) := by
  rw [resid,map_sub,spool_nat,sub_zero]
  induction n with
  | zero =>
    rw [Nat.cast_zero,coeff_zero (tone_hol hz.symm _)]
    simp [tone]
  | succ n ih =>
    have he : (fun w => w ^ (1:ℤ) * tone z (-1) w) =ᶠ[𝓝[≠] 0]
        (fun _ => 1) + z • tone z (-1) := by
      filter_upwards [(eventually_ne_nhds hz.symm).filter_mono nhdsWithin_le_nhds] with w hw
      have := sub_ne_zero.mpr hw
      simp [tone]
      field_simp
      ring
    have h := coeff_congr (n+1 : ℤ) he
    rw [coeff_shift,add_sub_cancel_right,ih,map_add,coeff_const,
      _root_.ite_eq_right (by omega),map_smul,smul_eq_mul,zero_add] at h
    rw [Nat.cast_succ,(eq_inv_mul_iff_mul_eq₀ hz).mpr h.symm,mul_neg,← pow_succ']

namespace Vessel
variable {S r : ℝ} (q : Vessel p R)

lemma simple_kernel [CompactSpace X] (u : Vessel p S) (hd : Disjoint u.disk q.disk)
    (hS : 0 < S) (hr : 0 < r) (hR : r < R) :
    (∀ n : ℕ, HolAt (fun z => u.tap 0 n (q.mode z (-1))) 0) ∧
      ∃ C : ℝ, ∀ z, ‖z‖ ≤ r → ∀ n : ℕ, ‖u.tap 0 n (q.mode z (-1))‖ ≤ S⁻¹ ^ n * C := by
  obtain ⟨s,hrs,hs⟩ := exists_between hR
  have hs' := hr.trans hrs
  have hlt : r/s < 1 := (div_lt_one hs').mpr hrs
  obtain ⟨A,hA,h⟩ := (ample_pos.and (q.jump_other hs u hd)).exists
  let C := A * (s-r)⁻¹
  have hC : 0 < C := mul_pos hA (inv_pos.mpr (sub_pos.mpr hrs))
  let f (n : ℕ) z := u.tap 0 n (q.mode z (-1))
  let P (n N : ℕ) z := ∑ k : Fin N, z^k.val * u.tap 0 n (q.mode 0 (minus k))
  have err n N z (hz : ‖z‖ ≤ r) : dist (f n z) (P n N z) ≤ S⁻¹ ^ n * C * (r/s)^N := by
    let g := q.mode z (-1) - ∑ k : Fin N, z^k.val • q.mode 0 (minus k)
    have fit : q.Fits g (resid z N) := by
      rw [resid,spool_sum]
      exact (q.mode_fits (hz.trans hR.le) _).sub (Fits.sum fun k _ =>
        (q.mode_fits (by rw [norm_zero]; linarith) _).smul _)
    have e : f n z - P n N z = u.tap 0 n g := by simp [g,P,f]
    rw [dist_eq_norm_sub,e,tap_coeff,look_zero]
    refine ((h _ _ _ fit (resid_collar hz hrs _ _)).cauchy hS n).trans ?_
    apply le_of_eq; unfold C; ring
  have b z (hz : ‖z‖ ≤ r) n : ‖f n z‖ ≤ S⁻¹ ^ n * C := by simpa [P] using err n 0 z hz
  refine ⟨fun n => (montel (g:=f n) (f:=P n) (l:=atTop)
    (closedBall_mem_nhds 0 hr) ?_ (C:=S⁻¹^n*C + S⁻¹^n*C) ?_ ?_).1,C,b⟩
  · intro N z _
    rw [holAt_complex]
    exact Finset.analyticAt_fun_sum _ fun _ _ => (analyticAt_id.pow _).mul analyticAt_const
  · intro N z hz
    rw [mem_closedBall_zero_iff] at hz
    refine (norm_le_norm_sub_add _ (f n z)).trans (add_le_add ?_ (b z hz n))
    rw [norm_sub_rev,← dist_eq_norm_sub]
    exact (err n N z hz).trans (mul_le_of_le_one_right (by positivity) (pow_le_one₀
      (by positivity) hlt.le))
  · intro z hz
    rw [tendsto_iff_dist_tendsto_zero]
    simp only [dist_comm _ (f n z)]
    refine squeeze_zero (fun _ => dist_nonneg) (fun i => err n i z (mem_closedBall_zero_iff.mp hz)) ?_
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one
      (by positivity) hlt).const_mul (S⁻¹^n*C)

end Vessel

namespace Rig
variable [CompactSpace X] [Finite ι] (g : Rig p H)

lemma edge_simple {α : ℝ} (hα : 0 < α) (hR : exp (2*α) < g.R) :
    ∃ C, 0 < C ∧ ∀ i j z, z ≠ 0 → ‖z‖ ≤ exp α → ∀ n N : ℕ,
      ‖(g.v i).tap 0 n ((g.v j).mode z (-1)) -
       ((∑ k : Fin N, g.graph i n j k * z^k.val) +
         if i = j then -(z⁻¹ ^ (n+1)) else 0)‖ ≤ C * exp (-α*N) := by
  obtain ⟨A,hA,h⟩ := (ample_pos.and (jump_all g.v g.sep hR)).exists
  have hs := Real.exp_lt_exp.mpr (show α < 2*α by linarith)
  refine ⟨A*(exp (2*α)-exp α)⁻¹, mul_pos hA (inv_pos.mpr (sub_pos.mpr hs)),
    fun i j z hz hz' n N => ?_⟩
  let b (k : Fin N) := z^k.val
  have fit : (g.v j).Fits ((g.v j).mode z (-1) - g.run j b) (resid z N) :=
    ((g.v j).mode_fits (hz'.trans (hs.trans hR).le) _).sub (g.run_fits ..)
  have he := (h j i _ _ _ fit (resid_collar hz' hs _ _)).cauchy_one g.gt.le n
  rw [map_sub,map_sub,map_sub,g.run_coeff,pow_exp_div,show α-2*α = -α by ring] at he
  rw [Vessel.tap_coeff,Vessel.look_zero, ← sub_sub,mul_assoc,mul_comm _ (exp (-α*N)),
    ← div_eq_mul_inv]
  by_cases hh : i=j <;> simpa [hh,b,resid_nat hz] using he

end Rig
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.RR
