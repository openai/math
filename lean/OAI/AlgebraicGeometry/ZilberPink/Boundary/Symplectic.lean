module

public import OAI.AlgebraicGeometry.ZilberPink.Boundary.Transvection
import OAI.NumberTheory.Transcendence.Groups.Structure.Reductive

/-!
# Symplectic group structure

Basic structure and simplicity modulo center.
-/

@[expose] public section
noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink.Boundary.Seed
open OAI.NumberTheory.Transcendence Groups
open Pink Matrix Set
open scoped ComplexOrder

variable {n : Type} [Fintype n] [DecidableEq n]
variable (S : Seed n)

lemma T_regular {X : Type} [Preaffine X] [Affine X]
    {v : X → n → ℂ} {t : X → ℂ} (hv : Regular v) (ht : Regular t) :
    Regular (fun x => S.T (v x) (t x)) := by
  refine regular_run fun w => ?_
  simp_rw [S.run_T]
  exact regular_const.add ((ht.mul (S.E_regular hv regular_const)).smul hv)

lemma T_gal (σ v t) : twist σ (S.T v t) = S.T (twist σ v) (σ t) := by
  refine run_ext fun w => ?_
  rw [← twist_twist_symm σ w, ← twist_run, S.run_T, S.run_T, twist_add, S.rat, ← map_mul]
  exact congrArg (_ + ·) (funext fun _ => map_mul σ _ _)

lemma D_conn : S.D.Conn := by
  apply zConnected_iff_le_zIdentityComponent.mpr
  refine fun _ => S.generated (fun v t => ?_)
  have hr : Regular (S.T v) := S.T_regular regular_const regular_id
  exact (zIrreducible_univ_complex.zConnected.image hr).subset_zIdentityComponent
    (image_subset_iff.mpr fun x _ => S.T_mem v x)
    ⟨0,trivial,S.T_zero _⟩ ⟨t,trivial,rfl⟩

lemma conn : S.G.Conn := by
  apply zConnected_iff_le_zIdentityComponent.mpr
  suffices ∀ g : S.G, g.val ∈ zIdentityComponent S.G.sub from fun _ hg => this ⟨_,hg⟩
  intro g
  obtain ⟨t,d,rfl⟩ := S.split g
  apply Subgroup.mul_mem _ _ (S.D_conn.le_zIdentityComponent S.D_le d.property)
  exact (zIrreducible_univ_units.zConnected.image S.scal_regular.subtype_val).subset_zIdentityComponent
    (image_subset_iff.mpr fun t _ => (S.scal t).property)
    ⟨1,trivial,congrArg Subtype.val (map_one S.scal)⟩ ⟨t,trivial,rfl⟩

private lemma red_of_le {H : Subgroup (GL n ℂ)} (h : S.D.sub ≤ H)
    (hc : ZClosed (H : Set (GL n ℂ))) (hq : DefinedOver ℚ (H : Set (GL n ℂ))) :
    Reductive H := by
  refine reductive_of_complement hc hq (fun W _ hW => ?_)
  by_cases e : W = ⊥
  · subst W; exact ⟨⊤,isCompl_bot_top,fun _ _ _ _ => trivial⟩
  obtain ⟨v,hv,hv'⟩ := Submodule.exists_mem_ne_zero_of_ne_bot e
  have : W = ⊤ := by
    refine top_unique fun w _ => ?_
    by_cases hw : w = 0
    · exact hw ▸ W.zero_mem
    obtain ⟨a,ha,rfl⟩ := S.move hv' hw
    exact hW a (h ha) v hv
  subst W
  exact ⟨⊥,isCompl_top_bot,by simp⟩

lemma D_red : S.D.Red := S.red_of_le le_rfl S.D.closed S.D.rational

lemma red : S.G.Red := S.red_of_le S.D_le S.G.closed S.G.rational

lemma D_nontriv : ∃ d : S.D, d ≠ 1 := by
  obtain ⟨d,hd⟩ := (S.range_incl (S.scal (-1))).mpr (by rw [S.m_scal]; apply Units.ext; norm_num)
  refine ⟨d, ?_⟩
  rintro rfl
  rw [map_one, ← map_one S.scal] at hd
  have := congrArg Units.val (S.scal_inj hd)
  norm_num at this

lemma center_D_iff (d) :
    d ∈ Subgroup.center S.D ↔ ∃ t, S.incl d = S.scal t := by
  rw [Subgroup.mem_center_iff]
  refine ⟨fun h => S.scalar_of_commute (.id _) S.D_nontriv d (fun g => (h g).symm), ?_⟩
  rintro ⟨t,ht⟩ g
  exact S.incl_inj (by rw [map_mul, map_mul, ht, (S.commute_scal ..).eq])

lemma central_scal (t) : S.scal t ∈ Subgroup.center S.G :=
  Subgroup.mem_center_iff.mpr fun g => (S.commute_scal t g).eq.symm

lemma center_incl_iff (d) :
    S.incl d ∈ Subgroup.center S.G ↔ d ∈ Subgroup.center S.D := by
  constructor
  · intro h
    exact Subgroup.mem_center_iff.mpr fun g =>
      S.incl_inj (by rw [map_mul, map_mul, Subgroup.mem_center_iff.mp h])
  · intro h
    obtain ⟨t,ht⟩ := (S.center_D_iff _).mp h
    rw [ht]
    exact S.central_scal _

lemma center_iff (g) : g ∈ Subgroup.center S.G ↔ g ∈ range S.scal := by
  refine ⟨?_, by rintro ⟨t,rfl⟩; exact S.central_scal _⟩
  obtain ⟨t,d,rfl⟩ := S.split g
  rw [Subgroup.mul_mem_cancel_left _ (S.central_scal _), S.center_incl_iff, S.center_D_iff]
  rintro ⟨z,hz⟩
  exact ⟨t*z,by rw [map_mul,hz]⟩

lemma center_sign {g} (hg : g ∈ Subgroup.center S.G) (hm : S.m g = 1) :
    g = 1 ∨ g = S.scal (-1) := by
  obtain ⟨t,rfl⟩ := (S.center_iff _).mp hg
  rw [S.m_scal] at hm
  rcases sq_eq_one_iff.mp (show (t:ℂ)^2 = 1 from congrArg Units.val hm) with h|h
  · left; rw [show t = 1 from Units.ext h, map_one]
  · right; rw [show t = -1 from Units.ext h]

lemma center_finite : (Subgroup.center S.D : Set S.D).Finite := by
  refine (((finite_singleton (S.scal (-1))).insert 1).preimage S.incl_inj.injOn).subset ?_
  intro d hd
  exact S.center_sign ((S.center_incl_iff _).mpr hd) ((S.range_incl _).mp ⟨_,rfl⟩)

variable {A : QGrp} {q : S.G.Hom A}

lemma q_scal (hq : q.Adjoint) (t) : q (S.scal t) = 1 :=
  (hq.2 _).mpr (S.central_scal t)

lemma adj_incl (hq : q.Adjoint) : (q.comp S.incl).Adjoint := by
  refine ⟨?_, fun d => (hq.2 _).trans (S.center_incl_iff d)⟩
  intro a
  obtain ⟨g,rfl⟩ := hq.1 a
  obtain ⟨t,d,rfl⟩ := S.split g
  exact ⟨d,by rw [map_mul,S.q_scal hq,one_mul]; rfl⟩

lemma noncenter_td {v} (hv : v ≠ 0) :
    S.td v 1 ∉ Subgroup.center S.D := by
  rw [S.center_D_iff]
  rintro ⟨t,ht⟩
  have h (w) := congrArg (fun g => run g.val w) ht
  simp only [S.incl_val, S.run_td, one_mul, S.run_scal] at h
  have : (t:ℂ) = 1 := smul_left_injective ℂ hv (by dsimp only; rw [← h, S.alt, zero_smul, add_zero, one_smul])
  obtain ⟨w,hw⟩ := S.nondeg hv
  have := h w
  simp_all

lemma minimal (hq : q.Adjoint) : A.Minimal := by
  let p := q.comp S.incl
  have hp : p.Adjoint := S.adj_incl hq
  intro L hL _ _ _ hN
  let N := L.subgroupOf A.sub
  have : N.Normal := (Subgroup.normal_subgroupOf_iff_le_normalizer hL).mpr hN
  let f := (QuotientGroup.mk' N).comp p.hom
  have hf (d) : f d = 1 ↔ (p d).val ∈ L := QuotientGroup.eq_one_iff (p d)
  by_cases ht : ∃ d, f d ≠ 1
  · left
    suffices ∀ a : A, a.val ∈ L → a = 1 from
      bot_unique fun _ hg => congrArg Subtype.val (this ⟨_,hL hg⟩ hg)
    intro a
    obtain ⟨d,rfl⟩ := hp.1 a
    rw [← hf, hp.2, S.center_D_iff]
    exact fun hd => S.scalar_of_commute f ht d (fun _ => hd.symm ▸ Commute.one_left _)
  · right
    suffices ∀ a : A, a.val ∈ L from le_antisymm hL fun _ hg => this ⟨_,hg⟩
    intro a
    obtain ⟨d,rfl⟩ := hp.1 a
    exact (hf _).mp (not_not.mp fun h => ht ⟨_,h⟩)

end OAI.AlgebraicGeometry.ZilberPink.Boundary.Seed
