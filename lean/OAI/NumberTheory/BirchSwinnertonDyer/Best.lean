module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Skylark.Patterns.Action
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Skylark.Patterns.Campaign.Bank
import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Skylark.Patterns.Campaign.Voucher
import Mathlib.Analysis.Convex.Combination


noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open BSD BSD.P2
open Set

namespace BSD.P2

namespace MK

variable {ι G : Type*} (T : G → (ι → ℝ) →L[ℝ] (ι → ℝ))

structure Good (K : Set (ι → ℝ)) : Prop where
  compact : IsCompact K
  convex : Convex ℝ K
  ne : K.Nonempty
  stable (g) : MapsTo (T g) K K

variable {K : Set (ι → ℝ)}

lemma minimal (h : Good T K) : ∃ F ⊆ K, Minimal (Good T) F := by
  apply zorn_superset_nonempty {F | Good T F} _ K h
  intro c h hch hne
  change ∀ ⦃F⦄, F ∈ c → Good T F at h
  have := hne.coe_sort
  refine ⟨⋂₀ c, ⟨?_, ?_, ?_, ?_⟩, fun _ hF => sInter_subset_of_mem hF⟩
  · obtain ⟨F,hF⟩ := hne
    exact (h hF).compact.of_isClosed_subset
      (isClosed_sInter fun _ hF => (h hF).compact.isClosed) (sInter_subset_of_mem hF)
  · exact convex_sInter fun _ hF => (h hF).convex
  · have : Std.Refl (flip (fun x y : Set (ι → ℝ) => x ⊆ y)) := ⟨fun _ => Subset.rfl⟩
    exact IsCompact.nonempty_sInter_of_directed_nonempty_isCompact_isClosed
      hch.symm.directedOn (fun _ hF => (h hF).ne) (fun _ hF => (h hF).compact)
      (fun _ hF => (h hF).compact.isClosed)
  · exact fun g _ hx => mem_sInter.mpr fun F hF => (h hF).stable g (mem_sInter.mp hx F hF)

theorem fixed (h : Good T K)
    (comm : ∀ f g x, x ∈ K → T f (T g x) = T g (T f x)) :
    ∃ x ∈ K, ∀ g, T g x = x := by
  obtain ⟨F,hsub,hF⟩ := minimal T h
  obtain ⟨x,hx,ex⟩ := exists_pareto_extreme hF.1.compact hF.1.ne
  refine ⟨x,hsub hx,fun g => ?_⟩
  let M : (ι → ℝ) →L[ℝ] (ι → ℝ) :=
    (1/2:ℝ) • ContinuousLinearMap.id ℝ _ + (1/2:ℝ) • T g
  have hM : Good T (M '' F) := by
    refine ⟨hF.1.compact.image M.continuous, hF.1.convex.linear_image M.toLinearMap,
      hF.1.ne.image _, ?_⟩
    rintro f _ ⟨y,hy,rfl⟩
    exact ⟨T f y, hF.1.stable f hy, by simp [M,comm g f y (hsub hy)]⟩
  have hp := half_pos (show (0:ℝ) < 1 from one_pos)
  have hsub' : M '' F ⊆ F := image_subset_iff.mpr fun _ hy =>
    hF.1.convex hy (hF.1.stable g hy) hp.le hp.le (add_halves _)
  have hsup : F ⊆ M '' F := hF.2 hM hsub'
  obtain ⟨y,hy,ey⟩ := hsup hx
  obtain ⟨rfl,eq⟩ := ex hy (hF.1.stable g hy) hp hp (add_halves _)
    (fun i => (congrFun ey i).ge)
  exact eq

section
variable [Group G]

theorem fixed_finite [Finite G]
    (mul : ∀ f g x, T (f*g) x = T f (T g x)) (h : Good T K) :
    ∃ x ∈ K, ∀ g, T g x = x := by
  let := Fintype.ofFinite G
  obtain ⟨x,hx⟩ := h.ne
  refine ⟨∑ g, (Fintype.card G : ℝ)⁻¹ • (T g x), ?_, ?_⟩
  · exact h.convex.sum_mem (fun _ _ => by positivity)
      (by simp [Fintype.card_ne_zero]) (fun _ _ => h.stable _ hx)
  · intro g
    rw [map_sum]
    exact Fintype.sum_equiv (Equiv.mulLeft g) _ _ fun f => by simp [mul]

theorem init_fixed (mul : ∀ f g x, T (f*g) x = T f (T g x)) (h : Good T K)
    (S : Set G) (lf : ∀ F ⊆ S, F.Finite → ∃ H : Subgroup G, Finite H ∧ F ⊆ H) :
    ∃ x ∈ K, ∀ g ∈ S, T g x = x := by
  by_contra hn
  let t (g : S) := {x | T g x = x}
  obtain ⟨u,hu⟩ := h.compact.elim_finite_subfamily_closed t
    (fun _ => isClosed_eq (T _).continuous continuous_id)
    (Set.disjoint_left.mpr fun x hx ht =>
      hn ⟨x,hx,fun g hg => mem_iInter.mp ht ⟨g,hg⟩⟩)
  obtain ⟨H,_,hsub⟩ := lf _ (image_subset_iff.mpr fun g _ => g.property)
    (u.finite_toSet.image Subtype.val)
  obtain ⟨x,hx,he⟩ := fixed_finite (fun g : H => T g) (fun _ _ _ => mul ..)
    ⟨h.compact,h.convex,h.ne,fun _ => h.stable _⟩
  exact Set.disjoint_left.mp hu hx
    (mem_iInter₂.mpr fun g hg => he ⟨g,hsub ⟨g,hg,rfl⟩⟩)

theorem joint_fixed (mul : ∀ f g x, T (f*g) x = T f (T g x)) (h : Good T K)
    (S : Set G) (lf : ∀ F ⊆ S, F.Finite → ∃ H : Subgroup G, Finite H ∧ F ⊆ H)
    (comm : ∀ f g x, (∀ k ∈ S, T k x = x) → T f (T g x) = T g (T f x)) :
    ∃ x ∈ K, ∀ g, T g x = x := by
  let F := K ∩ {x | ∀ k ∈ S, T k x = x}
  have hf : Good T F := by
    obtain ⟨x,hx,he⟩ := init_fixed T mul h S lf
    refine ⟨h.compact.inter_right ?_, ?_, ⟨x,hx,he⟩, ?_⟩
    · simp only [_root_.Set.ofPred_forall]
      exact isClosed_iInter fun _ => isClosed_iInter fun _ =>
        isClosed_eq (T _).continuous continuous_id
    · intro y hy z hz a b ha hb hab
      refine ⟨h.convex hy.1 hz.1 ha hb hab, fun k hk => ?_⟩
      rw [map_add,map_smul,map_smul,hy.2 k hk,hz.2 k hk]
    · intro g y hy
      exact ⟨h.stable g hy.1, fun k hk => (comm _ _ _ hy.2).trans (congrArg _ (hy.2 k hk))⟩
  obtain ⟨x,hx,he⟩ := fixed T hf (fun _ _ _ hy => comm _ _ _ hy.2)
  exact ⟨x,hx.1,he⟩
end
end MK

end BSD.P2

namespace BSDSpec.Skylark.Patterns

variable {S : Type} [SemilatticeInf S] [OrderBot S]

theorem law_closed (v : S → ℝ) : IsClosed {d | Law v d} := by
  apply isClosed_of_closure_subset
  intro d hd
  change Law v d
  have aux (p : Set (Pattern S → ℝ)) (hc : IsClosed p)
      (h : ∀ d, Law v d → d ∈ p) : d ∈ p :=
    closure_minimal (fun d => h d) hc hd
  constructor
  · intro U
    exact aux {d | 0 ≤ d U} (isClosed_le continuous_const (continuous_apply _))
      (fun d h => h.nonneg U)
  · intro U q
    exact aux {d | d U = 0} (isClosed_eq (continuous_apply _) continuous_const)
      (fun d h => h.quiet q)
  · intro U V
    exact aux {d | d (U.prod V) = d U + d V}
      (isClosed_eq (continuous_apply _) (by fun_prop))
      (fun d h => h.prod U V)
  · intro U V a
    exact aux {d | d U ≤ d V + d (Pattern.fiber a)}
      (isClosed_le (continuous_apply _) (by fun_prop))
      (fun d h => h.fiber a)
  · intro s t
    exact aux {d | d (Pattern.single s t) = v t * Real.log (Nat.card s.Ty)}
      (isClosed_eq (continuous_apply _) continuous_const)
      (fun d h => h.single s t)

theorem law_compact [IsDirectedOrder S] (v : S → ℝ) : IsCompact {d | Law v d} := by
  choose s hs using fun U : Pattern S => U.exists_full
  let p (U : Pattern S) := v (s U) * Real.log (Nat.card U.Letter)
  have hsub : {d | Law v d} ⊆ Icc 0 p := by
    intro d (hd : Law v d)
    exact ⟨hd.nonneg, fun U => hd.bound (hs U)⟩
  exact isCompact_Icc.of_isClosed_subset (law_closed v) hsub

theorem law_convex (v : S → ℝ) : Convex ℝ {d | Law v d} := by
  intro d (hd : Law v d) e (he : Law v e) a b ha hb hab
  change Law v (fun U => a * d U + b * e U)
  constructor
  · exact fun U => add_nonneg (mul_nonneg ha (hd.nonneg U)) (mul_nonneg hb (he.nonneg U))
  · intro U q
    rw [hd.quiet q,he.quiet q,mul_zero,mul_zero,add_zero]
  · intro U V
    rw [hd.prod,he.prod,mul_add,mul_add]; ac_rfl
  · intro U V f
    rw [add_add_add_comm,← mul_add,← mul_add]
    exact add_le_add (mul_le_mul_of_nonneg_left (hd.fiber f) ha)
      (mul_le_mul_of_nonneg_left (he.fiber f) hb)
  · intro s t
    rw [hd.single,he.single,← add_mul,hab,one_mul]

namespace Action

variable {v : S → ℝ} {G : Type*} [Group G] (A : Action v G)

def op (g : G) : (Pattern S → ℝ) →L[ℝ] (Pattern S → ℝ) where
  toFun := A.act g
  map_add' _ _ := funext fun _ => mul_add _ _ _
  map_smul' _ _ := funext fun _ => mul_left_comm _ _ _
  cont := continuous_pi fun _ => continuous_const.mul (continuous_apply _)

theorem sym_iff (d) : A.SymLaw d ↔ Law v d ∧ ∀ g, A.op g d = d :=
  ⟨fun h => ⟨h.toLaw, fun g => (A.act_fixed_iff _ _).mpr (h.dim g)⟩,
    fun h => ⟨h.1,fun g => (A.act_fixed_iff _ _).mp (h.2 g)⟩⟩

variable [IsDirectedOrder S]

theorem compact : IsCompact {d | A.SymLaw d} := by
  simp only [sym_iff,_root_.Set.ofPred_and,_root_.Set.ofPred_forall]
  exact (law_compact v).inter_right (isClosed_iInter fun g =>
    isClosed_eq (A.op g).continuous continuous_id)

/-- There is a Pareto-extreme symmetric law if:

* the space of laws is nonempty;
* we have a family of elements `K` such that every finite list from `K`
  lies in a finite subgroup;
* each commutator can be imitated on any finite sensor set by an element
  of `K` (also matching the scale).

The latter condition ensures the group acts via commuting operators on
the joint fixed subspace. -/
public theorem exists_best (ne : ∃ d, Law v d)
    (K : Set G)
    (lf : ∀ F ⊆ K, F.Finite → ∃ H : Subgroup G, Finite H ∧ F ⊆ H)
    (approx : ∀ g h (D : Set S), D.Finite →
      let c := (h*g)⁻¹ * (g*h)
      ∃ k ∈ K, A.scale k = A.scale c ∧ Set.EqOn (A.iso k) (A.iso c) D) :
    ∃ d, A.Best d := by
  have hgood : MK.Good A.op {d | Law v d} :=
    ⟨law_compact _,law_convex _,ne,fun g _ hd => A.law_act g hd⟩
  have hn : {d | A.SymLaw d}.Nonempty := by
    suffices hw : ∃ d, Law v d ∧ ∀ g, A.op g d = d by
      obtain ⟨d,hd⟩ := hw
      exact ⟨d,(A.sym_iff d).mpr hd⟩
    apply MK.joint_fixed A.op A.act_mul hgood K lf
    intro g h d hd
    have hf : A.act ((h*g)⁻¹ * (g*h)) d = d := by
      apply (A.act_fixed_iff _ _).mpr
      intro U
      obtain ⟨k,hk,hscale,he⟩ := approx g h _ U.finite_support
      rw [obj,← U.rename_congr he,← hscale]
      exact (A.act_fixed_iff k d).mp (hd k hk) U
    have he := congrArg (A.act (h*g)) hf
    rw [← A.act_mul,mul_inv_cancel_left,A.act_mul,A.act_mul] at he
    exact he
  obtain ⟨d,hd,ex⟩ := exists_pareto_extreme A.compact hn
  exact ⟨d,hd,fun hx hy ha hb hab => ex hx hy ha hb hab⟩

omit [OrderBot S] in
public theorem exists_best_withBot [Nonempty S] (r : Campaign.Rule v)
    (K : Set G)
    (lf : ∀ F ⊆ K, F.Finite → ∃ H : Subgroup G, Finite H ∧ F ⊆ H)
    (approx : ∀ g h (D : Set S), D.Finite →
      let c := (h*g)⁻¹ * (g*h)
      ∃ k ∈ K, A.scale k = A.scale c ∧ Set.EqOn (A.iso k) (A.iso c) D) :
    ∃ d, A.withBot.Best d := by
  apply A.withBot.exists_best r.exists_law K lf
  intro g h D hD
  obtain ⟨k,hk,hscale,he⟩ := approx g h _ (hD.preimage WithBot.coe_injective.injOn)
  refine ⟨k,hk,hscale,?_⟩
  intro s hs
  induction s with
  | bot => rfl
  | coe s => exact congrArg (WithBot.some) (he hs)

end Action
end BSDSpec.Skylark.Patterns

end OAI.NumberTheory.BirchSwinnertonDyer
