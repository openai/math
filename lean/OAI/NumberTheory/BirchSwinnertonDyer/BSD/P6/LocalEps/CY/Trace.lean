module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.LocalEps.CY.Box

/-!
# Cheap projection to torsion invariants
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.LocalEps

namespace CY
open Common.Hodge

variable {p : Nat.Primes} {I J K : Band}


open scoped Fast
namespace S
open Filter Topology

lemma tors_card_le (p : Nat.Primes) : (tors p).card ≤ tame p := by
  classical
  have : tors p ⊆ (Polynomial.nthRoots (tame p) (1:ℚ_[p])).toFinset := by
    intro x hx
    obtain ⟨g,h,rfl⟩ := mem_tors.mp hx
    exact Multiset.mem_toFinset.mpr ((Polynomial.mem_nthRoots (tame_pos p)).mpr h)
  exact (Finset.card_le_card this).trans
    ((Multiset.toFinset_card_le _).trans (Polynomial.card_nthRoots ..))

lemma gal_neg (g : Gp p) (h : chiQp p g = -1) (n : ℕ) :
    gal g (1+X p J n) * (1+X p J n)=1 := by
  have hg : (Common.cyc ℚ_[p] p g).val = -1 := by
    rw [chiQp_apply] at h
    exact Subtype.ext (by simpa using h)
  let f (k : ℕ) := (TiltInt.phi ^ (-(k:ℤ))) (epsilon p)
  have e (k) : g • f k * f k=1 := by
    induction k with
    | zero =>
      have : g • epsilon p * epsilon p=1 := by
        rw [epsilon,smul_epsPow,hg,mul_one,← epsPow_add,neg_add_cancel,epsPow_zero]
      unfold f
      rw [Nat.cast_zero,neg_zero,zpow_zero]
      exact this
    | succ k ih =>
      have q : f (k+1)^p.val=f k := by
        unfold f
        rw [← TiltInt.phi_apply,← RingAut.mul_apply,← zpow_one_add]; simp
      apply TiltInt.phi.injective
      rw [map_one,TiltInt.phi_apply,mul_pow,← smul_pow',q,ih]
  refine Subtype.ext ?_
  change (g • (1+B.X p J n))*(1+B.X p J n)=1
  rw [B.one_add_X,B.gal_T,← map_mul]
  change B.T J (g • f n * f n).val=1
  rw [e]
  exact map_one _
lemma tr_neg_formula (g : Gp p) (h : chiQp p g = -1) {n} (hn : Ready p J n) :
    -mon p J n (-1)+gal g (-mon p J n (-1))=1 := by
  let x := X p J n
  let y := mon p J n (-1)
  have a : x*y=1 := X_mul_neg_one hn
  have b : gal g x*gal g y=1 := by rw [← map_mul,a,map_one]
  have c : gal g x * (1+x) = -x := by
    have hx : gal g (1+x)*(1+x)=1 := gal_neg g h n
    rw [map_add,map_one] at hx
    linear_combination hx
  rw [map_neg]
  change -y+-gal g y=1
  have d : x * gal g y = -(1+x) := by
    linear_combination gal g y*c-(1+x)*b
  apply (hn.unit).mul_right_inj.mp
  linear_combination -a - d

lemma exists_light (p : Nat.Primes) (J : Band) (η : ℝ) (hη : 1 < η) :
    ∃ z : S p J, tr z=1 ∧ ‖z‖ ≤ η := by
  have one : 1 ∈ tors p := mem_tors.mpr ⟨_,(H' p).one_mem,map_one _⟩
  by_cases d : (tors p).card < p.val
  · refine ⟨((tors p).card:ℚ_[p])⁻¹ • 1, ?_, ?_⟩
    · simp only [tr,map_smul,map_one,Finset.sum_const]
      rw [← Nat.cast_smul_eq_nsmul ℚ_[p],smul_inv_smul₀ (card_ne p)]
    · have cp := p.2.coprime_iff_not_dvd.mpr
        (Nat.not_dvd_of_pos_of_lt (Finset.card_pos.mpr ⟨_,one⟩) d)
      simpa [norm_smul,Padic.norm_natCast_eq_one_iff.mpr cp] using hη.le
  have t : tame p=2 := by
    have tc := tors_card_le p
    have := p.2.two_le
    unfold tame at *
    split <;> rename_i h
    · rfl
    · rw [_root_.ite_eq_right h] at tc
      omega
  classical
  have sub : tors p ⊆ {(1:ℚ_[p]),-1} := by
    intro x hx
    obtain ⟨g,h,rfl⟩ := mem_tors.mp hx
    rw [mem_H',t] at h
    simpa using sq_eq_one_iff.mp h
  have ne : (1:ℚ_[p]) ≠ -1 := by norm_num
  have eq := Finset.eq_of_subset_of_card_le sub
    (by simpa [ne] using p.2.two_le.trans (not_lt.mp d))
  have l (s) : ∀ᶠ n in atTop, (B.radX p s n)⁻¹ ≤ η :=
    ((tendsto_rad p s).inv₀ one_ne_zero).eventually (ge_mem_nhds (by simpa))
  obtain ⟨n,e,f,h⟩ := ((l J.lo).and ((l J.hi).and (Ready.eventually_ready p J))).exists
  refine ⟨_,?_,show ‖-mon p J n (-1)‖ ≤ η by simpa [norm_mon h] using And.intro e f⟩
  have g1 (x : S p J) : gal (lift 1) x=x := Subtype.ext (x.property _ (lift_spec one).2)
  rw [tr,eq,Finset.sum_insert (by simpa using ne),g1,Finset.sum_singleton]
  exact tr_neg_formula _ (lift_spec (by rw [eq]; simp)).2 h

def project (z : S p J) : S p J →L[ℚ_[p]] S p J where
  toFun x := tr (x*z)
  map_add' := by intros; simp [tr,add_mul,Finset.sum_add_distrib]
  map_smul' := by intros; simp [tr,Finset.smul_sum]
  cont := by unfold tr; fun_prop

lemma project_fixed (z x : S p J) : Fixed (project z x) := fixed_tr _

lemma project_id {z : S p J} (hz : tr z=1) {x} (hx : Fixed x) :
    project z x=x := (tr_mul_left hx z).trans (by rw [hz,mul_one])

lemma project_bound {z : S p J} {η} (hz : ‖z‖ ≤ η) (e : I ≤ J) (x) :
    ‖res e (project z x)‖ ≤ η * ‖res e x‖ := by
  have h := (norm_nonneg _).trans hz
  change ‖res e (tr _)‖ ≤ _
  rw [tr,map_sum]
  refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg
    (by positivity) (fun _ _ => ?_)
  rw [res_gal,norm_gal,map_mul,mul_comm]
  exact (norm_mul_le ..).trans (mul_le_mul_of_nonneg_right
    ((norm_res e z).trans hz) (norm_nonneg _))

end S

open S Band IsUltrametricDist Filter

lemma Step.cross (s : Step p) {a : ℕ} (h : Ready p J a)
    {η} (hη : (B.radX p J.hi a)⁻¹ ≤ η)
    (f : S p J →L[ℚ_[p]] S p J) (i : I ≤ J) {t} (e : pt t ≤ J)
    (le : ∀ z : Step.Idx p a, ‖res i (f (s.atom J z))‖ ≤ ‖s.atom (pt t) z‖) (x) :
    ‖res i (f x)‖ ≤ η * ‖res e x‖ := by
  have sum := (((s.frame h).hasSum x).map f f.continuous).map (res i) (continuous_res i)
  rw [← sum.tsum_eq]
  have : Nonempty (Step.Idx p a) := ⟨(Step.ground p a,0)⟩
  refine norm_tsum_le_of_forall_le (fun z => ?_)
  rw [Function.comp_apply,Function.comp_apply,map_smul,map_smul,norm_smul,s.coeff h,
    ← residue_res e,map_mul,res_dual _ h]
  have d := (one_div_le_one_div_of_le (Ready.rad_pos ..)
    ((rad_anti p a).antitone e.2))
  simp only [one_div] at d
  exact (mul_le_mul_of_nonneg_left (le z) (norm_nonneg _)).trans
    ((s.coeff_cost (h.sub e) z (res e x)).trans
      (mul_le_mul_of_nonneg_right (d.trans hη) (norm_nonneg _)))

lemma cut_scalar (p : Nat.Primes) (J : Band) (η : ℝ) (hη : 1 < η) :
    ∃ f : S p J →L[ℚ_[p]] S p J, ∀ t (e : pt t ≤ J) x,
      ‖res J.pt_lo (f x)‖ ≤ η * ‖res e x‖ ∧
      ‖res J.pt_hi (x-f x)‖ ≤ η * ‖res e x‖ := by
  obtain ⟨s,_⟩ := Step.exists_step p 1 (by decide)
  obtain ⟨a,w⟩ := (fine_eventually s J η hη).exists
  let g (z : Step.Idx p a) := if z.2<0 then s.atom J z else 0
  have d (z) : ‖g z‖ ≤ 1 * ‖s.atom J z‖ := by unfold g; split <;> simp
  let f := (s.frame w.h).extend g
  have eq := (s.frame w.h).extend_e g d
  refine ⟨f,fun t e x =>
    ⟨s.cross w.h w.cost f _ e ?_ x,s.cross w.h w.cost (.id _ _ - f) J.pt_hi e ?_ x⟩⟩
  · intro z
    rw [eq]
    unfold g
    split
    · rw [s.res_atom w.h,s.norm_atom (w.h.sub J.pt_lo),s.norm_atom (w.h.sub e)]
      apply (inv_le_inv₀ (zpow_pos (Ready.rad_pos ..) _) (zpow_pos (Ready.rad_pos ..) _)).mp
      rw [← zpow_neg,← zpow_neg]
      exact zpow_le_zpow_left₀ (by omega) (Ready.rad_pos ..).le ((rad_anti ..).antitone e.1)
    · simp
  · intro z
    rw [_root_.sub_apply,ContinuousLinearMap.id_apply,eq]
    unfold g
    split
    · simp
    · rw [sub_zero,s.res_atom w.h,s.norm_atom (w.h.sub J.pt_hi),s.norm_atom (w.h.sub e)]
      exact zpow_le_zpow_left₀ (by omega) (Ready.rad_pos ..).le ((rad_anti ..).antitone e.2)

open Common

variable {V : CRep ℚ_[p] (Gp p)} {c : Coord V}

lemma cut [IsModuleTopology ℚ_[p] V] (hc : c.Integral)
    (J : Band) (η : ℝ) (hη : 1 < η) :
    ∃ f : c.D J →L[ℚ_[p]] c.D J, ∀ t (e : pt t ≤ J) x,
      ‖c.res J.pt_lo (f x)‖ ≤ η^4 * ‖c.res e x‖ ∧
      ‖c.res J.pt_hi (x-f x)‖ ≤ η^4 * ‖c.res e x‖ := by
  obtain ⟨u,hu⟩ := Gauge.small_exists (J:=J) hc η hη
  obtain ⟨z,hz,bz⟩ := exists_light p J η hη
  obtain ⟨f,hf⟩ := cut_scalar p J η hη
  have h := (one_pos.trans hη).le
  let g := u.op ((project z).comp f)
  refine ⟨g,fun t e x => ?_⟩
  have eq (i) : u.read (g x) i=project z (f (u.read x i)) :=
    by
      rw [show g x = _ from u.op_eq _ x,u.read_write]
      exact av_eq (project_fixed z _)
  have aux {I} (d : I ≤ J) (y : c.D J)
      (b : ∀ i, ‖res d (u.read y i)‖ ≤ η*(η*‖res e (u.read x i)‖)) :
      ‖c.res d y‖ ≤ η^4*‖c.res e x‖ := by
    refine ((u.res d).of_read_bound (u.small_res hu _) h _).trans ?_
    rw [show η^4*‖c.res e x‖=η*(η*(η*(η*‖c.res e x‖))) by ring]
    refine mul_le_mul_of_nonneg_left ((pi_norm_le_iff_of_nonneg (by positivity)).mpr
      (fun i => ?_)) h
    rw [← u.res_read]
    refine (b i).trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ?_ h) h)
    rw [u.res_read]
    exact (norm_le_pi_norm ..).trans ((u.res e).read_bound (u.small_res hu _) h _)
  constructor
  · refine aux _ _ (fun i => ?_)
    rw [eq]
    exact (project_bound bz ..).trans (mul_le_mul_of_nonneg_left (hf t e _).1 h)
  · refine aux _ _ (fun i => ?_)
    rw [map_sub,Pi.sub_apply,eq]
    have d := (project_bound bz J.pt_hi _).trans (mul_le_mul_of_nonneg_left
      (hf t e (u.read x i)).2 h)
    rwa [map_sub,project_id hz (u.fixed_read x i)] at d

end CY
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.LocalEps
