module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Collision.Flares
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Collision.Sphere
import Mathlib.Algebra.Polynomial.Reverse


namespace OAI.NumberTheory.BirchSwinnertonDyer

open Polynomial Filter Real
open scoped Classical

namespace BSD.P2.Collision


lemma Vanish.reflect_at {R : Type*} [Field R] {f : R[X]} {x : R} {n k : ℕ}
    (hf : Vanish f x⁻¹ k) (hx : x ≠ 0) (hd : f.natDegree ≤ n) :
    Vanish (f.reflect n) x k := by
  have dvd : (X - C x)^k ∣ ((X - C x⁻¹)^k).reverse := by
    clear hf
    induction k with
    | zero => simp
    | succ k ih =>
      rw [pow_succ,pow_succ,reverse_mul_of_domain]
      refine mul_dvd_mul ih (dvd_iff_isRoot.mpr ?_)
      simp [reverse,IsRoot,hx]
  rw [vanish_iff,← Nat.add_sub_of_le hd]
  nth_rw 3 [← mul_one f]
  rw [reflect_mul _ _ le_rfl (by simp)]
  apply dvd_mul_of_dvd_left
  change _ ∣ f.reverse
  obtain ⟨q,rfl⟩ := vanish_iff.mp hf
  rw [reverse_mul_of_domain]
  exact dvd_mul_of_dvd_left dvd _

namespace Arc
variable {F : Level} {z : IPlace F}

lemma division {k l : ℕ} {f : ℂ[X]} {D : ℂ} {r s M : ℝ}
    (hs : 0 ≤ s) (hr : exp (-s-2) ≤ r)
    (hD : ‖D‖ * r ≤ 1/2)
    (hf : ∀ z : ℂ, ‖z‖ = r → ‖f.eval z‖ ≤ exp M) (i : ℕ) :
    ‖(solve k l (linkPoly D) f).coeff i‖ ≤ exp (M + l + k*(s+2)) := by
  rcases le_or_gt k i with hi|hi
  · rw [solve,coeff_low,_root_.ite_eq_right hi.not_gt,norm_zero]
    positivity
  let g := linkPoly D ^ l
  have hg (z : ℂ) (hz : ‖z‖ ≤ r) : exp (-l) ≤ ‖g.eval z‖ := by
    rw [show -(l:ℝ) = l*(-1) by ring,exp_nat_mul]
    simp only [g,linkPoly,eval_pow,eval_sub,eval_mul,eval_X,eval_C,eval_one,norm_pow]
    gcongr
    have ht := norm_le_norm_sub_add 1 (D*z)
    rw [norm_one,norm_mul] at ht
    rw [exp_neg]
    exact (inv_anti₀ (by norm_num) Gauge.two_exp).trans (by
      linarith [mul_le_mul_of_nonneg_left hz (norm_nonneg D)])
  have hb (z) (hz : ‖z‖ = r) : ‖f.eval z‖ / ‖g.eval z‖ ≤ exp (M+l) := by
    rw [← sub_neg_eq_add,exp_sub]
    gcongr
    · exact hf z hz
    · exact hg z hz.le
  rw [← sub_neg_eq_add,exp_sub,le_div_iff₀ (exp_pos _)]
  have hd : X^k ∣ f - g * solve k l (linkPoly D) f :=
    low_eq_low.mp (low_patched (linkPoly_coeff _)).symm
  apply le_trans _ (cauchy_quotient ((exp_pos _).trans_le hr) hd
    (fun z hz => norm_pos_iff.mp ((exp_pos _).trans_le (hg z hz))) hb hi)
  apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
  apply le_trans _ (pow_le_pow_left₀ (exp_pos _).le hr i)
  rw [← exp_nat_mul,exp_le_exp, show -s-2 = -(s+2) by ring, mul_neg,neg_le_neg_iff]
  gcongr

lemma approx {n k l : ℕ} {x y : F} {f : F[X]} {r s M b : ℝ}
    (hn : k+l ≤ n) (hx : (ag F z).av x ≤ 2)
    (hs : 0 ≤ s) (hd : (ag F z).av (y-x)⁻¹ ≤ exp s) (hr : exp (-s-2) ≤ r)
    (hsep : 2*r ≤ (ag F z).av (y-x))
    (hb : M + (k+(l:ℝ))*(s+7) ≤ b)
    (hf : ∀ t : ℂ, ‖t‖ = r → ‖(f.map (embed F z)).eval (t + embed F z x)‖ ≤ exp M) :
    ∃ g, Shape n k l x y f g ∧ ∀ i, (ag F z).av (g.coeff i) ≤ exp b := by
  let D := (y-x)⁻¹
  have hpos := (exp_pos _).trans_le hr
  have hne := (show 0 < 2*r by positivity).trans_le hsep
  have root := root_linkPoly (inv_ne_zero ((ag F z).av.pos_iff.mp hne))
  rw [inv_inv] at root
  have hdeg : (atPatch k l x (linkPoly D) f).natDegree ≤ k+l := by
    apply le_trans (natDegree_le_iff_degree_le.mpr (degree_atPatch (degree_linkPoly D)).le)
    omega
  refine ⟨_, ⟨hdeg.trans hn,vanish_sub_atPatch (by simp),vanish_atPatch root⟩,?_⟩
  have d : ‖embed F z D‖ * r ≤ 1/2 := by
    rw [← arch_norm,map_inv₀,inv_mul_le_iff₀ hne]
    linarith
  have bound (i) :
      (ag F z).av ((solve k l (linkPoly D) (taylor x f)).coeff i) ≤
        exp (M + l + k*(s+2)) := by
    rw [arch_norm,← coeff_map]
    simpa [solve] using division (k := k) (l := l) hs hr d
      (f := taylor (embed F z x) (f.map (embed F z))) (M := M)
      (by simpa only [taylor_eval]) i
  have H := ((Gauge.link_fit hs hd).pow l).mul
    ((ag F z).of_coeff bound (natDegree_le_iff_degree_le.mpr degree_solve.le))
  rw [atPatch,natDegree_taylor] at hdeg
  apply ((H.taylor_bound hdeg zero_le_one (a := -x)
    (by simpa using hx.trans Gauge.two_exp)).mono _).coeff
  rw [show (ag F z).H = 1 from gauge_infinite _,Nat.cast_add]
  linarith

lemma far_one {n k l : ℕ} {x y : F} {f : F[X]} {p : ℝ}
    (hn : k+l ≤ n) (hx : (ag F z).av x ≤ 1/4) (hy : 4 ≤ (ag F z).av y)
    (hd : f.natDegree ≤ n) (hf : ∀ i, (ag F z).av (f.coeff i) ≤ exp p)
    (h0 : ∀ i, 2*i < n → f.coeff i = 0)
    (hb : log (n+1) + (k+(l:ℝ))*7 ≤ n*(log 2/2)) :
    ∃ g, Shape n k l x y f g ∧ ∀ i, (ag F z).av (g.coeff i) ≤ exp p := by
  have he := (ag F z).av.add_le (y-x) x
  rw [sub_add_cancel] at he
  have ha : 1 ≤ (ag F z).av (y-x) := by linarith
  apply approx (r := 1/4) (M := log (n+1) + (p-n*(log 2/2))) hn (by linarith) (le_refl 0)
  · simpa using inv_le_one_of_one_le₀ ha
  · rw [neg_zero,zero_sub,exp_neg]
    have : (4:ℝ) ≤ exp 2 := by
      rw [show (2:ℝ) = 1+1 by norm_num,exp_add]; nlinarith [Gauge.two_exp]
    simpa using inv_anti₀ (by norm_num) this
  · linarith
  · linarith
  intro t ht
  rw [exp_add,exp_log (by positivity)]
  apply norm_eval_deg (natDegree_map_le.trans hd)
  intro i _
  rw [coeff_map,← arch_norm]
  rcases lt_or_ge (2*i) n with h|h
  · rw [h0 i h,map_zero,zero_mul]
    positivity
  have he' : ‖t + embed F z x‖ ≤ exp (-log 2) := by
    apply (norm_add_le ..).trans
    rw [ht,← arch_norm,exp_neg,exp_log (by norm_num)]
    linarith
  refine (mul_le_mul (hf i) (pow_le_pow_left₀ (by positivity) he' i)
    (by positivity) (exp_pos _).le).trans ?_
  rw [← exp_nat_mul, ← exp_add,exp_le_exp]
  linarith [mul_le_mul_of_nonneg_right (show (n:ℝ) ≤ 2*i by exact_mod_cast h)
    (log_nonneg (show (1:ℝ) ≤ 2 by norm_num))]

lemma far {n k l : ℕ} {x y : F} {f : F[X]} {p : ℝ}
    (hn : k+l ≤ n) (hx : (ag F z).av x ≤ 1/4) (hy : 4 ≤ (ag F z).av y) (hxn : x ≠ 0)
    (hd : f.natDegree ≤ n) (hf : ∀ i, (ag F z).av (f.coeff i) ≤ exp p)
    (hb : log (n+1) + (k+(l:ℝ))*7 ≤ n*(log 2/2)) :
    ∃ g, Shape n k l x y f g ∧ ∀ i, (ag F z).av (g.coeff i) ≤ exp (p+2) := by
  let u := low (n/2+1) f
  have hd₀ : u.natDegree ≤ n := by
    rw [natDegree_le_iff_coeff_eq_zero]
    intro i hi
    simp [u,show ¬ i < n/2+1 by omega]
  have hu (i) : (ag F z).av (u.coeff i) ≤ exp p := by
    simp only [u,coeff_low]
    split
    · exact hf i
    · rw [map_zero]; positivity
  have ha (i) : (ag F z).av ((f-u).coeff i) ≤ exp p := by
    rw [coeff_sub,coeff_low]
    split
    · rw [sub_self,map_zero]; positivity
    · simpa using hf i
  obtain ⟨g,⟨dg,xg,yg⟩,hg⟩ := far_one hn hx hy
    ((natDegree_sub_le ..).trans (max_le hd hd₀)) ha
    (fun i hi => by simp [u,show i < n/2+1 by omega]) hb
  have dr := natDegree_reflect_le.trans (max_le (le_refl n) hd₀)
  have hr0 (i) (hi : 2*i < n) : (u.reflect n).coeff i = 0 := by
    rw [coeff_reflect,revAt_le (by omega),coeff_low, _root_.ite_eq_right (by omega)]
  have iy : (ag F z).av y⁻¹ ≤ 1/4 := by simpa using inv_anti₀ (by norm_num) hy
  have ix : 4 ≤ (ag F z).av x⁻¹ := by simpa using inv_anti₀ ((ag F z).av.pos hxn) hx
  obtain ⟨q,⟨dq,yq,xq⟩,hq⟩ := far_one (show l+k ≤ n by omega) iy ix dr (p := p)
    (fun i => by rw [coeff_reflect]; exact hu _) hr0 (by linarith)
  have hyn := (ag F z).av.pos_iff.mp ((by norm_num : (0:ℝ) < 4).trans_le hy)
  have e := yq.reflect_at hyn ((natDegree_sub_le ..).trans (max_le dr dq))
  rw [reflect_sub,reflect_reflect] at e
  refine ⟨(u-q.reflect n)+g,⟨?_,?_,?_⟩,?_⟩
  · exact (natDegree_add_le ..).trans (max_le ((natDegree_sub_le ..).trans
      (max_le hd₀ (natDegree_reflect_le.trans (max_le le_rfl dq)))) dg)
  · rw [show f-(u-q.reflect n+g) = f-u-g+q.reflect n by abel, Vanish, map_add]
    exact dvd_add xg (xq.reflect_at hxn dq)
  · rw [Vanish,map_add]
    exact dvd_add e yg
  intro i
  rw [coeff_add,coeff_sub,coeff_reflect, sub_eq_add_neg]
  apply ((ag F z).av.add_le ..).trans
  apply (add_le_add ((ag F z).av.add_le ..) (hg _)).trans
  rw [AbsoluteValue.map_neg,exp_add]
  linarith [hu i, hq (revAt n i), mul_le_mul_of_nonneg_left (add_one_le_exp 2) (exp_pos p).le]

lemma close {n k l : ℕ} {c : Columns F} {f : F[X]} {p b h : ℝ}
    (hn : k+l ≤ n) (hh : 8 ≤ h) (o : Outline z h c)
    (hd : f.natDegree ≤ n) (hf : ∀ i, (ag F z).av (f.coeff i) ≤ exp p)
    (hb : log (n+1) + n*(2/h) + p + (k+(l:ℝ))*(h + 6*log h + 9) ≤ b) :
    ∃ g, Shape n k l c.x c.y f g ∧ ∀ i, (ag F z).av (g.coeff i) ≤ exp b := by
  have := log_nonneg (show 1 ≤ h by linarith)
  let r := (ag F z).av (c.y-c.x)/2
  refine approx (r := r) (M := log (n+1) + n*(2/h) + p) hn (o.x_small hh z)
    (by positivity) (o.separation hh) ?_ (by unfold r; linarith) (by linarith) ?_
  · rw [exp_sub,exp_neg]
    have e := o.separation hh
    rw [map_inv₀] at e
    have pos := (ag F z).av.pos (sub_ne_zero.mpr c.ne.symm)
    have e' := inv_anti₀ (by positivity) e
    rw [inv_inv] at e'
    unfold r
    gcongr
    linarith [add_one_le_exp (2:ℝ)]
  intro t ht
  rw [exp_add]
  apply norm_eval_exp (natDegree_map_le.trans hd) (fun i => by simpa [arch_norm] using hf i)
    (by positivity)
  have he : exp (-h) ≤ h⁻¹ := by
    rw [exp_neg]
    exact inv_anti₀ (by positivity) (by linarith [add_one_le_exp h])
  have hp : (h^5)⁻¹ ≤ h⁻¹ := inv_anti₀ (by positivity)
    (le_self_pow₀ (by linarith) (by decide))
  apply (norm_add_le ..).trans
  rw [ht, ← arch_norm,div_eq_mul_inv]
  apply le_trans _ (add_one_le_exp _)
  unfold r
  linarith [o.x_win.2,o.near hh,show 0 < h⁻¹ by positivity]

end Arc
open Topology
variable {F : Level} (v : IPlace F)
variable {a : ℝ} (ha : 0 < a) {B ε : ℝ} (hε : 0 < ε)
include ha hε

public lemma local_splits :
    ∀ᶠ h : ℝ in atTop, ∀ᶠ K : ℕ in atTop,
      ∀ (n k l : ℕ) (d : ℝ), (n:ℝ) = K*a → d ≤ B → h*(k+(l:ℝ)) ≤ K*d → k+l ≤ n →
      ∀ c, Outline v h c → ∀ (z : IPlace F) (f : F[X]), f.natDegree ≤ n →
      ∀ w : ℝ,
        (∀ i, (ag F z).av (f.coeff i) ≤ exp (K * (w - if z = v then d+ε else 0))) →
        ∃ g, Shape n k l c.x c.y f g ∧ ∀ i, (ag F z).av (g.coeff i) ≤ exp (K*w + 2) := by
  let D := min ε (a * (log 2/2))
  have hD : 0 < D := by unfold D; positivity
  have t (u : ℝ) : Tendsto (fun h : ℝ => u/h) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_id
  have q : Tendsto (fun h : ℝ => a * (2/h) + B*(6*log h + 9)/h) atTop (𝓝 0) := by
    simpa only [id_eq,mul_zero,add_zero,← mul_div_assoc,← add_div] using
      ((t 2).const_mul a).add (((isLittleO_log_id_atTop.tendsto_div_nhds_zero.const_mul 6).add
        (t 9)).const_mul B)
  filter_upwards [eventually_ge_atTop 8, q.eventually (gt_mem_nhds (half_pos hD))]
    with h hh hq
  filter_upwards [tiny_degree_log ha hD 0] with K ht n k l d hn hd hk hkl c o z f hf w hc
  rw [← hn] at ht
  have := log_nonneg (show 1 ≤ h by linarith)
  have hp : 0 ≤ 6 * log h := by positivity
  have hkey : log (n+1) + n*(2/h) + (k+(l:ℝ)) * (6*log h + 9) ≤ K*D := by
    have hqk := mul_le_mul_of_nonneg_left hq.le (show (0:ℝ) ≤ K by positivity)
    rw [mul_add,← mul_assoc,← hn] at hqk
    have hkl' : k+(l:ℝ) ≤ K*B/h := (le_div_iff₀' (by positivity)).mpr
      (hk.trans (by gcongr))
    linear_combination ht/2 + hqk + mul_le_mul_of_nonneg_right hkl' (show 0 ≤ 6*log h + 9 by linarith)
  by_cases hz : z = v
  · subst z
    simp only [_root_.ite_eq_left] at hc
    apply Arc.close hkl hh o hf hc
    have : K*D ≤ K*ε := by gcongr; exact min_le_left ..
    linarith only [this,hkey,hk]
  simp only [_root_.ite_eq_right hz,sub_zero] at hc
  refine Arc.far hkl ((o.x_far z hz).trans (by field_simp;linarith))
    ((show 4 ≤ h by linarith).trans (o.y_far hh z hz)) (o.x_ne hh) hf hc ?_
  apply le_trans _ (le_trans hkey _)
  · gcongr
    · exact le_add_of_nonneg_right (by positivity)
    · linarith
  · rw [hn,mul_assoc]
    gcongr
    exact min_le_right ..

end BSD.P2.Collision

end OAI.NumberTheory.BirchSwinnertonDyer
