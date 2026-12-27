module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.LocalEps.CY.Box

/-!
# Vertical inversion in a spectral gap
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.LocalEps

namespace CY
open Common.Hodge

variable {p : Nat.Primes} {I J K : Band}


open IsUltrametricDist Filter Topology

section

variable {E X : Type} [NormedField E] [NormedAddCommGroup X]
  [NormedSpace E X] [IsUltrametricDist X] [CompleteSpace X]

lemma sum_resolve (z : E) {r d : ℝ} (r0 : 0 ≤ r) (d0 : 0 ≤ d) (hr : ‖z‖*r<1)
    (F : ℕ → X →L[E] X)
    (h : ∀ j x, ‖F j x‖ ≤ r^j*d*‖x‖)
    (A : X →L[E] X) (comm : ∀ j x, F j (A x)=A (F j x)) :
    ∃ H : X →L[E] X, (∀ x, ‖H x‖ ≤ d*‖x‖) ∧ (∀ x, H (A x)=A (H x)) ∧
      ∀ x, HasSum (fun j => z^j • F j x) (H x) := by
  let H (x) := ∑' j, z^j • F j x
  have hr0 := mul_nonneg (norm_nonneg z) r0
  have b (x j) : ‖z^j • F j x‖ ≤ (‖z‖*r)^j*(d*‖x‖) := by
    rw [norm_smul,norm_pow,mul_pow,mul_assoc,← mul_assoc (r^j)]
    exact mul_le_mul_of_nonneg_left (h ..) (by positivity)
  have s (x) : HasSum (fun j => z^j • F j x) (H x) :=
    (((summable_geometric_of_lt_one hr0 hr).mul_right _).of_norm_bounded (b x)).hasSum
  have le (x) : ‖H x‖ ≤ d*‖x‖ := norm_tsum_le_of_forall_le (fun j =>
    (b x j).trans (mul_le_of_le_one_left (by positivity) (pow_le_one₀ hr0 hr.le)))
  have add (x y) : H (x+y)=H x + H y :=
    (s _).unique (by simpa [smul_add] using (s x).add (s y))
  have sm (c : E) (x) : H (c • x)=c • H x :=
    (s _).unique (by simpa [smul_comm c] using (s x).const_smul c)
  refine ⟨⟨⟨⟨H,add⟩,sm⟩,
    AddMonoidHomClass.continuous_of_bound (AddMonoidHom.mk' H add) _ le⟩,
    le,fun x => (s _).unique ?_,s⟩
  simpa [Function.comp_def,comm] using (s x).map A A.continuous

/-- Resolvent in a gap via a sum in both directions. -/
lemma gap (z : E) {r s d b : ℝ} (hr : 0 < r) (lo : r < ‖z‖) (hi : ‖z‖ < s)
    (hd : 0 < d) (hb : d ≤ b) (hb' : ‖z‖⁻¹*d ≤ b)
    (A : X →L[E] X) (F G : ℕ → X →L[E] X)
    (fc : ∀ j x, A (F (j+1) x)=F j x) (cf : ∀ j x, F (j+1) (A x)=F j x)
    (gc : ∀ j x, A (G j x)=G (j+1) x) (cg : ∀ j x, G j (A x)=G (j+1) x)
    (fg : ∀ x, G 0 x=x-F 0 x)
    (fb : ∀ j x, ‖F (j+1) x‖ ≤ s⁻¹^j*d*‖x‖) (gb : ∀ j x, ‖G j x‖ ≤ r^j*d*‖x‖) :
    ∃ H, Part (A-z • .id _ _) H (.id _ _) b := by
  have z0 := hr.trans lo
  have zne := norm_pos_iff.mp z0
  have s0 := z0.trans hi
  obtain ⟨H,hbH,hcH,hs⟩ := sum_resolve z (r:=s⁻¹) (by positivity) hd.le
    (by rwa [← div_eq_mul_inv,div_lt_one s0]) _ fb A
    (fun j x => (cf j x).trans (fc j x).symm)
  obtain ⟨L,lb,lc,ls⟩ := sum_resolve z⁻¹ hr.le hd.le
    (by rwa [norm_inv,mul_comm,← div_eq_mul_inv,div_lt_one z0]) G gb A
    (fun j x => by rw [cg,gc])
  have eh (x) : A (H x)=z • H x + F 0 x := by
    apply ((hs x).map A A.continuous).unique
    apply (hasSum_nat_add_iff' 1).mp
    simpa only [Finset.sum_range_one,Function.comp_def,map_smul,fc,pow_zero,one_smul,
      add_sub_cancel_right,pow_succ',mul_smul] using (hs x).const_smul z
  have el (x) : L x=z⁻¹ • A (L x)+G 0 x := by
    apply (ls x).unique
    apply (hasSum_nat_add_iff' 1).mp
    simpa only [Finset.sum_range_one,Function.comp_def,map_smul,gc,pow_zero,one_smul,
      add_sub_cancel_right,pow_succ',mul_smul] using ((ls x).map A A.continuous).const_smul z⁻¹
  have e (x) : A (H x-z⁻¹ • L x)-z • (H x-z⁻¹ • L x)=x := by
    rw [map_sub,map_smul,eh,smul_sub,smul_inv_smul₀ zne]
    have h := el x; rw [fg] at h
    linear_combination (norm := abel) h
  refine ⟨H-z⁻¹ • L,hd.trans_le hb,?_,?_,e,fun _ => rfl⟩
  · intro x
    change ‖H x-z⁻¹ • L x‖ ≤ _
    refine (norm_diff_le ..).trans (max_le
      ((hbH x).trans (mul_le_mul_of_nonneg_right hb (norm_nonneg _))) ?_)
    rw [norm_smul,norm_inv]
    exact (mul_le_mul_of_nonneg_left (lb x) (by positivity)).trans
      (by rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right hb' (norm_nonneg _))
  · intro x
    change (H-z⁻¹ • L) (A x-z • x)=x
    rw [map_sub,map_smul]
    change H (A x)-z⁻¹ • L (A x)-z • (H x-z⁻¹ • L x)=x
    rw [hcH,lc,←map_smul,←map_sub,e]

omit [CompleteSpace X] in
lemma power_resolve (w : E) (hw : ‖w‖=1) (g : X →L[E] X) (n : ℕ)
    (le : ∀ x, ‖g x‖ ≤ ‖x‖)
    {a b : X →L[E] X} {d : ℝ} (h : Part a b (.id _ _) d)
    (e : ∀ x, (w • g)^[n] x - x = w^n • a x) :
    ∃ c, Part (w • g - .id _ _) c (.id _ _) d := by
  have w0 := pow_ne_zero n (norm_pos_iff.mp (show 0 < ‖w‖ by rw [hw]; exact one_pos))
  have H := h.factor (w^n • a) ((w^n)⁻¹ • .id _ _) (fun _ => rfl)
    (fun x => inv_smul_smul₀ w0 (a x)) (fun x => by
      change w^n • a ((w^n)⁻¹ • x)=_
      rw [map_smul,smul_inv_smul₀ w0]) (fun x => by
      change ‖(w^n)⁻¹ • x‖ ≤ ‖x‖
      simp [norm_smul,hw])
  exact H.root _ n e (fun x => by simpa [norm_smul,hw] using le x) (fun _ => rfl)

end

open Common

variable {V : CRep ℚ_[p] (Gp p)} {c : Coord V}
variable {E : Type} [NormedField E] [NormedAlgebra ℚ_[p] E] [IsUltrametricDist E]

open Box

/-- Boundedly invertible. -/
def Inverts (c : Coord V) (w : E) (J : Band) (d : ℝ) :=
  Function.Bijective (c.v w J) ∧ ∀ x, ‖x‖ ≤ d * ‖c.v w J x‖

lemma box_iterate (z : E) (g : Gp p) (n : ℕ) (x : Box E (c.D J)) :
    (z • right p E (c.gal g))^[n] x=z^n • right p E (c.gal (g^n)) x := by
  induction n with
  | zero =>
    rw [pow_zero,pow_zero,one_smul,Function.iterate_zero_apply]
    rw [show c.gal (J:=J) 1=.id _ _ from DFunLike.ext _ _ (fun _ => gal_one ..),right_id]
  | succ _ ih =>
    rw [Function.iterate_succ_apply',ih,pow_succ',pow_succ',mul_smul]
    rw [smul_apply,map_smul,right_chain (fun _ => (gal_mul ..).symm)]

namespace Stable

variable {u : Gauge c J} {s : Step p} {a : ℕ} {η : ℝ} (w : Stable u s a η)

lemma resolve (z : E) (lo : B.radX p J.lo (a+1)<‖z‖) (hi : ‖z‖<B.radX p J.hi (a+2))
    (hz : ‖z‖⁻¹ ≤ η) :
    ∃ k, Part (right p E w.base-z • .id _ _) k (.id _ _) (η^4) := by
  have r := Ready.rad_pos p J.lo (a+1)
  have r' := Ready.rad_pos p J.hi (a+2)
  have d := pow_pos w.pos 3
  refine gap z r lo hi d (pow_le_pow_right₀ w.one_le (by decide)) ?_ _
    (fun j => right p E (w.high j)) (fun j => right p E (w.low j))
    (fun j => right_chain (w.base_high j)) (fun j => right_chain (w.high_base j))
    (fun j => right_chain (w.base_low j)) (fun j => right_chain (w.low_base j))
    ?_ (fun j => right_le (by positivity) (w.high_cost j))
    (fun j => right_le (by positivity) (w.low_cost j))
  · exact (mul_le_mul_of_nonneg_right hz d.le).trans_eq (pow_succ' η 3).symm
  · intro x
    rw [show w.low 0=.id _ _ - w.high 0 from DFunLike.ext _ _ w.low0,right_sub,right_id]

include w

lemma resolve_true (z : E) (lo : B.radX p J.lo (a+1)<‖z‖) (hi : ‖z‖<B.radX p J.hi (a+2))
    (hz : ‖z‖⁻¹ ≤ η) :
    ∃ k, Part (right p E (c.gal (J:=J) s.σ-.id _ _)-z • .id _ _) k (.id _ _) (η^4) := by
  obtain ⟨_,h⟩ := w.resolve z lo hi hz
  have le (x) : ‖(c.gal (J:=J) s.σ-.id _ _-w.base) x‖ ≤ 1/16 * ‖x‖ := by
    rw [_root_.sub_apply,_root_.sub_apply,ContinuousLinearMap.id_apply]
    exact w.error x
  refine h.perturb _ (r:=1/16) (by norm_num) (by linarith [w.fourth]) ?_ (fun _ => rfl)
  intro x
  rw [_root_.sub_apply,_root_.sub_apply,sub_sub_sub_cancel_right,← right_sub]
  exact right_le (by norm_num) le x

lemma inverts (t z : E) (hzdef : z=((1+t)^s.m)⁻¹-1) (ht : ‖1+t‖=1)
    (lo : B.radX p J.lo (a+1)<‖z‖) (hi : ‖z‖<B.radX p J.hi (a+2))
    (hz : ‖z‖⁻¹ ≤ η) : Inverts c t J (η^4) := by
  obtain ⟨_,h⟩ := w.resolve_true z lo hi hz
  have ex : ∃ k, Part (c.v t J) k (.id _ _) (η^4) := by
    rw [Coord.v]
    refine power_resolve _ ht _ s.m (gal_contract w.integral _) h (fun x => ?_)
    have ne : (1+t)^s.m ≠ 0 := by rw [←norm_ne_zero_iff,norm_pow,ht,one_pow]; exact one_ne_zero
    rw [box_iterate,_root_.sub_apply,right_sub,right_id,smul_apply,ContinuousLinearMap.id_apply,
      hzdef,sub_smul,one_smul,sub_sub_sub_cancel_right,smul_sub,smul_inv_smul₀ ne,Step.σ]
  obtain ⟨k,hk⟩ := ex
  have l : Function.LeftInverse k (c.v t J) := hk.left
  exact ⟨⟨l.injective,fun x => ⟨_,hk.right x⟩⟩,fun x =>
    (congrArg _ (l x)).symm.trans_le (hk.le _)⟩

end Stable

omit [NormedAlgebra ℚ_[p] E] in
lemma weight_unit (t : E) (ht : ‖t‖<1) : ‖1+t‖=1 := by
  rw [norm_add_eq_max_of_norm_ne_norm (by simpa using ht.ne'),norm_one,max_eq_left ht.le]

lemma weight_step (t : E) (ht : ‖t‖<1) (s : Step p) (hs : (p.val:ℝ)⁻¹<‖t‖^s.m) :
    ‖((1+t)^s.m)⁻¹-1‖=‖t‖^s.m := by
  have n : ‖(1+t)^s.m‖=1 := by rw [norm_pow,weight_unit _ ht,one_pow]
  have nz : (1+t)^s.m ≠ 0 := norm_ne_zero_iff.mp (by simp [n])
  nth_rw 1 [← mul_one ‖_‖, ← n, ← norm_mul]
  rw [sub_mul,inv_mul_cancel₀ nz,one_mul,norm_sub_rev,Step.m,add_pow_prime_pow_eq p.2]
  simp only [one_pow,mul_one,one_mul,add_assoc,add_sub_cancel_left]
  have h {x y : E} (he : ‖x‖=‖t‖^s.m) (l : ‖y‖≤(p.val:ℝ)⁻¹) : ‖x+y‖=‖t‖^s.m := by
    have d := (l.trans_lt hs).trans_eq he.symm
    rw [norm_add_eq_max_of_norm_ne_norm d.ne',max_eq_left d.le,he]
  refine h (norm_pow ..) ?_
  rw [mul_assoc,norm_mul,← map_natCast (algebraMap ℚ_[p] E),norm_algebraMap',Padic.norm_p,
    norm_mul]
  refine mul_le_of_le_one_right (by positivity) (_root_.le_trans (_root_.mul_le_of_le_one_left (norm_nonneg _) ht.le)
    (norm_sum_le_of_forall_le_of_nonneg zero_le_one (fun _ _ => ?_)))
  rw [norm_mul,norm_pow]
  exact _root_.le_trans (_root_.mul_le_of_le_one_left (norm_nonneg _) (pow_le_one₀ (norm_nonneg _) ht.le)) (norm_natCast_le_one ..)

open Band

lemma rad_iter (p : Nat.Primes) (d : Rad) (n t : ℕ) :
    (B.radX p d (n+t))^(p.val^t)=B.radX p d n := by
  induction t with
  | zero => simp
  | succ _ ih => rw [pow_succ',pow_mul,← add_assoc,S.rad_pow_step,ih]

lemma rad_shift (p : Nat.Primes) (d : Rad) (n : ℕ) :
    B.radX p d n=B.radX p (Rad.times p d) (n+1) := by
  have hp := one_pos.trans (Ready.p1 p)
  unfold B.radX B.valX
  rw [Rad.coe_times,pow_succ]
  congr 2
  field_simp

lemma lo_d (p : Nat.Primes) : (core p).lo < d := by
  change (3/4:ℝ)<7/8
  norm_num

lemma d_hi (p : Nat.Primes) : d < (core p).hi := by
  change (7/8:ℝ)<p.val*(3/4)
  linarith [show (2:ℝ)≤p.val by exact_mod_cast p.2.two_le]

def SafeOutside (d : Rad) (c : Coord V) (w : E) (b : ℝ) : Prop :=
  ∀ J : Band, J ≤ core p → J.hi < d ∨ d < J.lo → Inverts c w J b

def Safe (c : Coord V) (w : E) (b : ℝ) : Prop := SafeOutside d c w b

lemma eventual_shift (t : ℕ) {P : ℕ → Prop} (h : ∀ᶠ a in atTop, P (a+2+t)) :
    ∀ᶠ n in atTop, P n := by
  obtain ⟨m,hm⟩ := eventually_atTop.mp h
  exact eventually_atTop.mpr ⟨m+2+t,fun n hn =>
    (show n-2-t+2+t=n by omega) ▸ hm (n-2-t) (by omega)⟩

lemma safe_outside_eventually {d : Rad} (hd : (core p).lo < d) (dh : d < (core p).hi)
    [IsModuleTopology ℚ_[p] V] (hc : c.Integral)
    {η : ℝ} (hη : 1<η) (h4 : η^4≤2) :
    ∀ᶠ n in atTop, ∀ (K : Type) [NormedField K] [NormedAlgebra ℚ_[p] K]
      [IsUltrametricDist K] (w : K), ‖w‖=B.radX p d n → SafeOutside d c w (η^4) := by
  obtain ⟨_,s,f⟩ := stable_eventually hc (core p) _ hη h4
  have lim : Tendsto (fun a => B.radX p d (a+2)) atTop (𝓝 1) :=
    (tendsto_rad p d).comp (tendsto_add_atTop_nat _)
  apply eventual_shift s.t
  filter_upwards [f,(tendsto_add_atTop_nat 1).eventually f,
    lim.eventually (lt_mem_nhds (inv_lt_one_of_one_lt₀ (Ready.p1 p))),
    (lim.inv₀ one_ne_zero).eventually (ge_mem_nhds (by simpa using hη))]
    with a l r hp hu K _ _ _ w hw J e side
  have hw1 : ‖w‖ < 1 := hw.trans_lt (Ready.rad_lt_one ..)
  have hw2 : ‖w‖^s.m=B.radX p d (a+2) := by rw [hw,Step.m,rad_iter]
  have hz := (weight_step w hw1 s (hw2.symm ▸ hp)).trans hw2
  rcases side with left | right
  · refine (l.res e).inverts w _ rfl (weight_unit w hw1) ?_ ?_ (by rwa [hz])
    · rw [hz,rad_shift]
      exact rad_anti p _ (dh.trans_le (Rad.monotone_times p e.1))
    · rw [hz]; exact rad_anti p _ left
  · refine (r.res e).inverts w _ rfl (weight_unit w hw1) ?_ ?_ (by rwa [hz])
    · rw [hz]; exact rad_anti p _ right
    · rw [hz,rad_shift]
      exact rad_anti p _ (e.2.trans_lt (show Rad.times p (core p).lo < Rad.times p d from
        mul_lt_mul_of_pos_left (show (core p).lo.val < d.val from hd) (one_pos.trans (Ready.p1 p))))

lemma safe_eventually [IsModuleTopology ℚ_[p] V] (hc : c.Integral)
    {η : ℝ} (hη : 1<η) (h4 : η^4≤2) :
    ∀ᶠ n in atTop, ∀ (K : Type) [NormedField K] [NormedAlgebra ℚ_[p] K]
      [IsUltrametricDist K] (w : K), ‖w‖=B.radX p d n → Safe c w (η^4) :=
  safe_outside_eventually (lo_d p) (d_hi p) hc hη h4

end CY
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.LocalEps
