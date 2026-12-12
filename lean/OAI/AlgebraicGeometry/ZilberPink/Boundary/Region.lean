module

public import OAI.AlgebraicGeometry.ZilberPink.Boundary.Tube
public import OAI.AlgebraicGeometry.ZilberPink.Boundary.Block
import OAI.NumberTheory.Transcendence.Groups.Affine.Euclidean

/-!
# Full vertical regions in the tube

Starting from an explicit alignment at the base point, use equivariance to
show tube membership at zero for all parameters with positive imaginary
part, and record thinness for this arc. At general points we have membership
for all high imaginary parts, locally uniformly.
-/

@[expose] public section
noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink.Boundary.Seed
open OAI.NumberTheory.Transcendence Groups
open Pink Matrix Set
open scoped ComplexOrder

variable {n : Type} [Fintype n] [DecidableEq n]
variable (S : Seed n)
open Tri Complex Filter Topology

lemma uI (x v y) :
    run (S.u I).val (tri x v y) = eig (I*y/2) v (x-I*y/2) := by
  rw [S.run_u,eig,tri_eq]
  exact ⟨by ring,rfl,by linear_combination y*I_sq⟩

lemma align_calc (t : ℂˣ) :
    (S.big.hG (t,1))⁻¹ * S.emb (S.u I) * S.emb (S.jacH (t,1)) =
    S.emb (S.u I) * S.op ((1-(t:ℂ))*I/2) := by
  rw [mul_assoc,inv_mul_eq_iff_eq_mul]
  refine run_ext_sub fun w => ?_
  induction w using casesTri
  simp only [Subgroup.coe_mul,run_mul,S.emb_val,S.run_jacH,S.run_op,S.uI,S.run_big,
    Units.val_one]
  rw [eig_eq]
  exact ⟨by ring,rfl,by ring⟩

variable [DomainLaws]

lemma initial_align : Hodge.Align (S.emb (S.u I)) (S.jacH.map S.emb) S.big.hG := by
  rw [DomainLaws.align_iff]
  let f (z : ℂ) := S.emb (S.u I) * S.op ((1-z)*I/2)
  have cf : Continuous f :=
    continuous_const.mul (S.op_reg.continuous_euclidean.comp
      (show Continuous (fun z : ℂ => (1-z)*I/2) by fun_prop))
  refine ⟨f 0, (cf.continuousAt.tendsto.comp tendsto_comap).congr ?_⟩
  exact fun t => (S.align_calc t).symm

variable [Needs] (k : ℕ+)

lemma initial_arc : S.ArcAt k S.jac.pt (I/k.val) S.big.pure.pt := by
  rw [ArcAt,S.step_div,S.big.base,S.jac_base]
  have := DomainLaws.align_map S.big.q S.initial_align
  exact this

lemma chosen_lift (y) {r : ℝ} (hr : 0 < r) :
    ∃ a, a ∈ S.jac.moves ∧ S.i a ∈ S.big.pure.moves ∧ S.lev a = a ∧
      S.pure.act (S.p a) S.pure.pt = y ∧ (S.mj a : ℂ) = r := by
  obtain ⟨g,hg,rfl⟩ := S.zero_lift y
  obtain ⟨hp,hi⟩ := Complex.pos_iff.mp (S.mj_pos hg)
  let c := (S.mj g.val : ℂ).re
  have ec : (S.mj g.val : ℂ) = c := Complex.ext rfl hi.symm
  have hd := div_pos hr hp
  have ht : 0 < (Real.sqrt (r/c) : ℂ) := by exact_mod_cast Real.sqrt_pos.mpr hd
  let t := Units.mk0 _ ht.ne'
  have ht' : 0 < (t:ℂ) := ht
  refine ⟨S.w t * S.lev g.val,mul_mem (S.w_moves ht') (S.lev_moves g.property),?_,
    by rw [map_mul,S.lev_w,S.lev_lev], by rw [map_mul,S.p_lev,S.p_w,one_mul], ?_⟩
  · rw [map_mul]
    exact mul_mem (S.iw_moves ht') (S.ilev_moves hg)
  rw [map_mul,S.mj_w,S.mj_lev,Units.val_mul,ec]
  change (Real.sqrt (r/c) : ℂ) ^ 2 * c = r
  rw [← ofReal_pow,Real.sq_sqrt hd.le, ← ofReal_mul,div_mul_cancel₀ _ hp.ne']

lemma istep_moves (r : ℝ) : S.i (S.step k r) ∈ S.big.pure.moves := by
  apply S.iW_moves (S.lev_step ..)
  rw [pts_real_iff, ← S.step_gal, show cc (r:ℂ) = r from Complex.conj_ofReal _]

lemma at_zero (y) {z : ℂ} (hz : 0 < z.im) :
    (S.zero y,z) ∈ S.tube k ∧
    Thin (S.pure.h y) (S.big.pure.h (S.arc k (S.zero y) z)) 1 := by
  have hk : 0 < (k.val : ℝ) := by exact_mod_cast k.pos
  obtain ⟨a,ha,hi,hl,rfl,hm⟩ := S.chosen_lift y (mul_pos hz hk)
  have hu := S.istep_moves k z.re
  have h := S.arcAt_add k hu (S.arcAt_act k ha hi (S.initial_arc k))
  rw [hm,ofReal_mul,ofReal_natCast,mul_assoc,mul_div_cancel₀ _ (knz k),re_add_im,
    ← PointedDomain.act_mul hu hi] at h
  rw [S.zero_act ha,hl,S.zero_base]
  obtain ⟨h',e⟩ := S.of_arc k h
  refine ⟨h',?_⟩
  rw [e]
  have ha' : (S.p a,S.i a) ∈ S.bridge := by
    nth_rw 2 [← hl]
    exact S.bridge_L _
  have hab := S.bridge.mul_mem (S.bridge_u (k.val * (z.re:ℂ))) ha'
  rw [Prod.mk_mul_mk,one_mul] at hab
  refine S.thin hab (fun s => ?_) (fun s => ?_)
  · rw [PointedDomain.h_act (S.p_moves ha),S.base]; rfl
  · rw [PointedDomain.h_act (mul_mem hu hi),S.big.base]; rfl

lemma tube_above (x) {z} (hz : -(S.centerCoord x / k.val).im < z.im) :
    (x,z) ∈ S.tube k := by
  obtain ⟨j,hl,hr,e⟩ := S.split_point k x
  rw [e]
  have hz' : 0 < (z + S.centerCoord x / k.val).im := by rw [add_im]; linarith
  have h := (S.arc_act k (S.W_moves hl hr) (S.iW_moves hl hr)
    (S.at_zero k (S.r x) hz').1).1
  rw [← S.mj_lev,hl,map_one,Units.val_one,one_mul] at h
  exact (S.shift k _ h).1

lemma tube_high (x) :
    ∃ t : ℝ, ∀ᶠ y in 𝓝 x, ∀ z : ℂ, t < z.im → (y,z) ∈ S.tube k := by
  obtain ⟨t,ht⟩ := exists_gt (-(S.centerCoord x / k.val).im)
  refine ⟨t,?_⟩
  have c : Continuous (fun y => -(S.centerCoord y / k.val).im) :=
    (continuous_im.comp (S.centerCoord_cont.div_const _)).neg
  filter_upwards [c.continuousAt.eventually (gt_mem_nhds ht)] with y hy z hz
  exact S.tube_above k y (lt_trans hy hz)

end OAI.AlgebraicGeometry.ZilberPink.Boundary.Seed
