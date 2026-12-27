module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.PadicLog
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.CompletionIndex
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.FGP.Nakayama

/-!
# Completion of the bounded subgroup
-/

public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common

open Function Filter Topology

namespace GS
open scoped Analytic
open PadicCompletion

variable {F : Type} [NontriviallyNormedField F] [LocalFld F]
  (G : GS F) [G.IsSemiAV] (p : Nat.Primes)

private theorem compact_image_log : CompactSpace G.padicLog.range :=
  isCompact_iff_compactSpace.mp (isCompact_range G.continuous_padicLog)

omit [G.IsSemiAV] in
private theorem exact_log : Exact G.padicLog.ker.subtype G.padicLog.rangeRestrict := by
  intro x
  rw [← Subtype.coe_inj]
  exact ⟨fun h => ⟨⟨x,h⟩,rfl⟩,by rintro ⟨y,rfl⟩; exact y.2⟩

omit [G.IsSemiAV] in
private theorem exact_map_log :
    Exact (PadicCompletion.map p G.padicLog.ker.subtype) (PadicCompletion.map p G.padicLog.rangeRestrict) := by
  apply map_exact p (exact_log G) (by rintro ⟨_,x,rfl⟩; exact ⟨x,rfl⟩)
  refine ⟨0, fun n x hx => ?_⟩
  have hv : p.val ^ n • x.val = 0 := congrArg Subtype.val hx
  rw [← Nat.cast_smul_eq_nsmul F] at hv
  have : x = 0 := Subtype.ext ((smul_eq_zero.mp hv).resolve_left (by
    exact_mod_cast pow_ne_zero _ p.property.ne_zero))
  rw [this,smul_zero]

theorem bounded_completion_surjective :
    Surjective (of p (A:=G.bounded)) := by
  let := compact_image_log G
  intro y
  obtain ⟨⟨_,x,rfl⟩,hx⟩ := of_surjective_of_compact p
    (PadicCompletion.map p G.padicLog.rangeRestrict y)
  obtain ⟨t,ht⟩ := (exact_map_log G p (y - of p x)).mp (by rw [map_sub,map_of,←hx]; exact sub_self _)
  obtain ⟨a,rfl⟩ := of_surjective_of_finite p t
  rw [map_of] at ht
  exact ⟨G.padicLog.ker.subtype a + x, by rw [map_add,ht,sub_add_cancel]⟩

private theorem finite_modPow_image (n : ℕ) : Finite (ModPow p n G.padicLog.range) := by
  have ho : IsOpenMap (fun x : G.padicLog.range => p.val ^ n • x) := by
    have hi : IsOpenMap (fun x : G.padicLog.range => p.val ^ n • x.val) := by
      simp_rw [← Nat.cast_smul_eq_nsmul F]
      exact (isOpenMap_smul₀ (by exact_mod_cast pow_ne_zero _ p.property.ne_zero)).comp
        (G.isOpenMap_padicLog.isOpen_range.isOpenMap_subtype_val)
    exact hi.subtype_mk _
  let := compact_image_log G
  have hc : Continuous (ModPow.mk (A:=G.padicLog.range) p n) := by
    refine continuous_of_continuousAt_zero _ ?_
    rw [ContinuousAt, map_zero, nhds_discrete (ModPow p n _), tendsto_pure]
    simp_rw [ModPow.mk_eq_zero]
    exact ho.isOpen_range.mem_nhds ⟨0,smul_zero _⟩
  let := (ModPow.mk_surjective p n).compactSpace hc
  exact finite_of_compact_of_discrete

private theorem finite_of_rightExact {A B C : Type*} [AddCommGroup B] [AddCommGroup C]
    {f : A → B} {g : B →+ C}
    [Finite A] [Finite C] (he : Exact f g) (hg : Surjective g) : Finite B := by
  choose s hs using hg
  apply Finite.of_surjective (fun x : A × C => f x.1 + s x.2)
  intro b
  obtain ⟨a,ha⟩ := (he (b - s (g b))).mp (by rw [map_sub,hs,sub_self])
  exact ⟨(a,g b), by simp [ha]⟩

instance (n : ℕ) : Finite (ModPow p n G.bounded) := by
  have := finite_modPow_image G p n
  have hs : Surjective G.padicLog.rangeRestrict := by rintro ⟨_,x,rfl⟩; exact ⟨x,rfl⟩
  exact finite_of_rightExact (g:=(ModPow.map p n G.padicLog.rangeRestrict).toAddMonoidHom)
    (ModPow.map_exact p n (exact_log G) hs) (ModPow.map_surjective p n _ hs)

theorem finite_modPow_pts (n : ℕ) : Finite (ModPow p n (G.pts F)) := by
  have hs := QuotientAddGroup.mk'_surjective G.bounded
  have he : Exact G.bounded.subtype (QuotientAddGroup.mk' G.bounded) := by
    intro x
    rw [AddSubgroup.coe_subtype,Subtype.range_val]
    exact QuotientAddGroup.eq_zero_iff _
  exact finite_of_rightExact (g:=(ModPow.map p n (QuotientAddGroup.mk' G.bounded)).toAddMonoidHom)
    (ModPow.map_exact p n he hs) (ModPow.map_surjective p n _ hs)

private theorem fg_completion (A : Type*) [AddCommGroup A] [Finite (ModPow p 1 A)] :
    Module.Finite ℤ_[p] (PadicCompletion p A) := by
  apply FGP.finite_of_modPow p _ (Finite.of_equiv _ (modPowEquiv p 1).symm.toEquiv)
  intro x hx
  ext n
  rw [map_zero, ← modPowEquiv_mk, hx, map_zero]

instance : Module.Finite ℤ_[p] (PadicCompletion p G.bounded) :=
  fg_completion p _

theorem fg_completion_pts : Module.Finite ℤ_[p] (PadicCompletion p (G.pts F)) :=
  have := G.finite_modPow_pts p 1
  fg_completion p _

theorem modPow_bounded_injective (n : ℕ) :
    Injective (ModPow.map p n G.bounded.subtype) := by
  apply ModPow.map_injective_of_sat p n _ Subtype.val_injective
  rw [AddSubgroup.range_subtype]
  exact G.mem_bounded_of_nsmul_mem _ (pow_ne_zero _ p.property.ne_zero)

theorem completion_bounded_injective :
    Injective (PadicCompletion.map p G.bounded.subtype) := by
  intro x y h
  ext n
  apply G.modPow_bounded_injective
  rw [← eval_map,← eval_map,h]

theorem ntors_bounded_bijective (n : ℕ) (hn : n ≠ 0) :
    Bijective (ntors.map n G.bounded.subtype) := by
  constructor
  · intro x y h; exact Subtype.ext (Subtype.ext (congrArg (fun t => t.val) h))
  · rintro ⟨x,hx⟩
    rw [ntors.mem_iff] at hx
    exact ⟨⟨⟨x,G.mem_bounded_of_nsmul_mem n hn x (by rw [hx]; exact zero_mem _)⟩,
      ntors.mem_iff.mpr (Subtype.ext hx)⟩,Subtype.ext rfl⟩

private theorem tors_of_finite (A : Type*) [AddCommGroup A] [Finite (AddCommGroup.torsion A)] :
    BoundedPTorsion p A := by
  obtain ⟨k,hk⟩ := boundedPTorsion_of_fg p (AddCommGroup.torsion A)
  refine ⟨k,fun n x hx => ?_⟩
  have hx' := (AddCommGroup.mem_torsion x).mpr
    (isOfFinAddOrder_iff_nsmul_eq_zero.mpr ⟨_,pow_pos p.property.pos _,hx⟩)
  exact congrArg (fun t : AddCommGroup.torsion A => t.val) (hk n ⟨x,hx'⟩ (Subtype.ext hx))

theorem boundedPTorsion_bounded : BoundedPTorsion p G.bounded :=
  tors_of_finite p _

theorem boundedPTorsion_pts : BoundedPTorsion p (G.pts F) :=
  have := G.finite_local_torsion
  tors_of_finite p _

theorem padicLog_eq_zero_of_of_eq_zero (hp : ‖(p.val : F)‖ < 1) (x : G.bounded)
    (hx : of p x = 0) : G.padicLog x = 0 := by
  obtain ⟨C,hC⟩ := (isCompact_range G.continuous_padicLog).exists_bound_of_continuousOn
    (f:=id) continuousOn_id
  rw [← norm_le_zero_iff]
  apply le_of_tendsto_of_tendsto' tendsto_const_nhds
    (show Tendsto (fun n : ℕ => ‖(p.val : F)‖ ^ n * C) atTop (𝓝 0) by
      simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (norm_nonneg _) hp).mul_const C)
  intro n
  obtain ⟨y,hy⟩ := (ModPow.mk_eq_zero p n x).mp (by rw [← eval_of,hx,map_zero])
  rw [← hy,map_nsmul,← Nat.cast_smul_eq_nsmul F,Nat.cast_pow,norm_smul,norm_pow]
  exact mul_le_mul_of_nonneg_left (hC _ ⟨y,rfl⟩) (by positivity)

private theorem surjective_compact_isometry {X : Type*} [MetricSpace X] [CompactSpace X]
    {f : X → X} (hf : Isometry f) :
    Surjective f := by
  intro x
  have hc := (isCompact_range hf.continuous).isClosed
  change x ∈ Set.range f
  apply hc.closure_subset
  rw [Metric.mem_closure_iff]
  intro ε hε
  obtain ⟨a,φ,hφ,ha⟩ := CompactSpace.tendsto_subseq (fun n => f^[n] x)
  obtain ⟨n,hn⟩ := Metric.cauchySeq_iff.mp ha.cauchySeq ε hε
  obtain ⟨k,hk⟩ := Nat.exists_eq_add_of_lt (hφ (Nat.lt_succ_self n))
  have hd := hn n le_rfl (n+1) (Nat.le_succ _)
  simp only [Function.comp_apply] at hd
  have hi (m : ℕ) : Isometry (f^[m]) := by
    induction m with
    | zero => exact isometry_id
    | succ m ih => exact ih.comp hf
  rw [hk,add_assoc,Function.iterate_add_apply,(hi _).dist_eq,
    Function.iterate_succ_apply'] at hd
  exact ⟨_,⟨_,rfl⟩,hd⟩

private theorem ker_log_completion_surjective (hp : ‖(p.val : F)‖ = 1) :
    Surjective (PadicCompletion.map p G.padicLog.ker.subtype) := by
  let := compact_image_log G
  intro x
  apply (exact_map_log G p x).mp
  ext n
  rw [map_zero]
  obtain ⟨z,hz⟩ := ModPow.mk_surjective p n (eval n (PadicCompletion.map p G.padicLog.rangeRestrict x))
  rw [← hz,ModPow.mk_eq_zero]
  suffices Isometry (fun x : G.padicLog.range => p.val ^ n • x) from
    surjective_compact_isometry this z
  apply isometry_iff_dist_eq.mpr
  intro a b
  change dist (p.val ^ n • a.val) (p.val ^ n • b.val) = dist a.val b.val
  rw [dist_eq_norm, ← smul_sub, ← Nat.cast_smul_eq_nsmul F, norm_smul,
    Nat.cast_pow,norm_pow,hp,one_pow,one_mul,← dist_eq_norm]

theorem finite_bounded_completion (hp : ‖(p.val : F)‖ = 1) :
    Finite (PadicCompletion p G.bounded) :=
  Finite.of_surjective _ (ker_log_completion_surjective G p hp)

private theorem eventually_one (F : Type) [NontriviallyNormedField F] [LocalFld F] :
    ∀ᶠ p : Nat.Primes in cofinite, ‖(p.val : F)‖ = 1 := by
  apply Set.Subsingleton.finite
  intro p hp q hq
  by_contra h
  obtain ⟨a,b,e⟩ := ((Nat.coprime_primes p.property q.property).mpr (mt Subtype.ext h)).isCoprime
  have hi (z : ℤ) : ‖(z : F)‖ ≤ 1 := intCast_mem (localSubring F) z
  have hn (z : ℕ) : ‖(z : F)‖ ≤ 1 := natCast_mem (localSubring F) z
  replace e := congrArg (Int.cast : ℤ → F) e
  push_cast at e
  have := IsUltrametricDist.norm_add_le_max (a * (p.val : F)) (b * (q.val : F))
  rw [e,norm_one,norm_mul,norm_mul] at this
  exact this.not_gt (max_lt
    (lt_of_le_of_lt (mul_le_of_le_one_left (norm_nonneg _) (hi _)) ((hn _).lt_of_ne hp))
    (lt_of_le_of_lt (mul_le_of_le_one_left (norm_nonneg _) (hi _)) ((hn _).lt_of_ne hq)))

private theorem eventually_subsingleton_of_finite (A : Type*) [AddCommGroup A] [Finite A] :
    ∀ᶠ p : Nat.Primes in cofinite, Subsingleton (PadicCompletion p A) := by
  have h : Tendsto (fun p : Nat.Primes => p.val) cofinite atTop := by
    rw [← Nat.cofinite_eq_atTop]
    exact Subtype.val_injective.tendsto_cofinite
  filter_upwards [h.eventually (eventually_gt_atTop (Nat.card A))] with p hp
  refine ⟨fun x y => sub_eq_zero.mp ?_⟩
  obtain ⟨z,hz⟩ := of_surjective_of_finite p (x-y)
  rw [← hz]
  ext n
  rw [map_zero,eval_of,ModPow.mk_eq_zero]
  obtain ⟨a,b,e⟩ := ((Nat.coprime_of_lt_prime Nat.card_pos.ne' hp p.property).pow_left n).isCoprime
  refine ⟨a • z, ?_⟩
  replace e := congrArg (· • z) e
  rwa [one_smul, add_smul, mul_smul b, Nat.cast_smul_eq_nsmul, card_nsmul_eq_zero',
    smul_zero, add_zero, mul_comm a, mul_smul, Nat.cast_smul_eq_nsmul] at e

theorem eventually_subsingleton_bounded_completion :
    ∀ᶠ p : Nat.Primes in cofinite, Subsingleton (PadicCompletion p G.bounded) := by
  filter_upwards [eventually_one F, eventually_subsingleton_of_finite G.padicLog.ker] with p hp h
  exact (ker_log_completion_surjective G p hp).subsingleton

end GS
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common
