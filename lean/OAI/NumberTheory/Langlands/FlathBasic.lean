module

public import OAI.NumberTheory.Langlands.Flath
public import OAI.NumberTheory.Langlands.HilbRep.Factor
public import OAI.NumberTheory.Langlands.HilbDual.DetTwist
import OAI.NumberTheory.Langlands.MGL.Maps

/-!
# Consequences of Flath factorization

Norm formulas, continuity in each place, local embeddings and their converse.
Uses `HasFlath` or factorization data.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands

open Function Filter
open scoped InnerProductSpace

variable {F : Type} [Field F] [NumberField F] {n : ℕ}

namespace FlathData

variable {π : HilbDual (MGL n (Adele F))} (p : FlathData π)

lemma good_base : p.Good p.base := Eventually.of_forall fun _ => rfl

lemma good_of_ne_zero (x) (h : p.pure x ≠ 0) : p.Good x :=
  Classical.byContradiction fun hn => h (p.pure_bad hn)

lemma base_ne_zero (v) : p.base v ≠ 0 :=
  norm_ne_zero_iff.mp ((p.norm_base v).symm ▸ one_ne_zero)

lemma Good.exists_finset {p : FlathData π} {x} (hx : p.Good x) :
    ∃ s : Finset (Place F), ∀ v ∉ s, x v = p.base v := by
  have h := eventually_cofinite.mp hx
  exact ⟨h.toFinset, fun v hv => Classical.byContradiction fun hn => hv (h.mem_toFinset.mpr hn)⟩

lemma good_of_tail {x : π.loc.Vectors} (s : Finset (Place F))
    (h : ∀ v ∉ s, x v = p.base v) : p.Good x :=
  eventually_cofinite.mpr (s.finite_toSet.subset fun v hv =>
    Classical.byContradiction fun hn => hv (h v hn))

lemma inner_pure_of_tail {x y : π.loc.Vectors} (s : Finset (Place F))
    (hx : ∀ v ∉ s, x v = p.base v) (hy : ∀ v ∉ s, y v = p.base v) :
    ⟪p.pure x, p.pure y⟫_ℂ = ∏ v ∈ s, ⟪x v, y v⟫_ℂ := by
  rw [p.inner_pure (p.good_of_tail s hx) (p.good_of_tail s hy)]
  refine finprod_eq_prod_of_mulSupport_subset _ fun v hv => ?_
  by_contra hn
  exact hv (by simp only [hx v hn, hy v hn, inner_self_eq_norm_sq_to_K, p.norm_base, RCLike.ofReal_one,
    one_pow])

lemma norm_pure_of_tail {x : π.loc.Vectors} (s : Finset (Place F))
    (hx : ∀ v ∉ s, x v = p.base v) :
    ‖p.pure x‖ = ∏ v ∈ s, ‖x v‖ := by
  apply (sq_eq_sq₀ (norm_nonneg _) (Finset.prod_nonneg fun _ _ => norm_nonneg _)).mp
  have h := p.inner_pure_of_tail s hx hx
  simp only [inner_self_eq_norm_sq_to_K, Finset.prod_pow] at h
  exact_mod_cast h

lemma norm_pure {x} (hx : p.Good x) :
    ‖p.pure x‖ = ∏ᶠ v, ‖x v‖ := by
  obtain ⟨s, hs⟩ := hx.exists_finset
  rw [p.norm_pure_of_tail s hs]
  refine (finprod_eq_prod_of_mulSupport_subset _ fun v hv => ?_).symm
  by_contra hn
  exact hv (by simp only [hs v hn, p.norm_base])

lemma norm_pure_base : ‖p.pure p.base‖ = 1 := by
  rw [p.norm_pure_of_tail ∅ (fun _ _ => rfl), Finset.prod_empty]

lemma pure_base_ne_zero : p.pure p.base ≠ 0 :=
  norm_ne_zero_iff.mp (p.norm_pure_base.symm ▸ one_ne_zero)

lemma dense_pure : Dense (Submodule.span ℂ (Set.range p.pure) : Set π.rep) :=
  (π.irred.dense_cyclic p.pure_base_ne_zero).mono (show π.rep.cyclic _ ≤ _ from
    Submodule.span_mono (by
      rintro _ ⟨g, rfl⟩
      exact ⟨_, (p.ρ_pure g p.base).symm⟩))

lemma Good.act {p : FlathData π} {x} (hx : p.Good x) (g : MGL n (Adele F)) :
    p.Good (fun v => (π.loc v).rep.ρ (MGL.eval v g) (x v)) := by
  unfold Good at *
  filter_upwards [hx, p.eventually_base, MGL.eventually_maxK g] with v hv hb hg
  simpa only [hv] using hb _ hg

variable [DecidableEq (Place F)]

lemma good_update (x : π.loc.Vectors) (v) (a) :
    p.Good (update x v a) ↔ p.Good x := by
  apply eventually_congr
  filter_upwards [eventually_cofinite_ne v] with w hw
  simp only [update_of_ne hw]

lemma norm_pure_update (x : π.loc.Vectors) (v) (a) :
    ‖p.pure (update x v a)‖ = ‖p.pure (update x v (p.base v))‖ * ‖a‖ := by
  by_cases hx : p.Good x
  · obtain ⟨s, hs⟩ := hx.exists_finset
    let t := insert v s
    have htv : v ∈ t := Finset.mem_insert_self _ _
    have eq (b : (π.loc v).rep) :
        ‖p.pure (update x v b)‖ = ‖b‖ * ∏ w ∈ t.erase v, ‖x w‖ := by
      have htail (w) (hw : w ∉ t) : update x v b w = p.base w :=
        (update_of_ne (ne_of_mem_of_not_mem htv hw).symm _ _).trans
          (hs w (fun h => hw (Finset.mem_insert_of_mem h)))
      rw [p.norm_pure_of_tail t htail, ← Finset.mul_prod_erase _ _ htv, update_self]
      congr 1
      exact Finset.prod_congr rfl fun w hw => by rw [update_of_ne (Finset.mem_erase.mp hw).1]
    rw [eq, eq, p.norm_base, one_mul, mul_comm]
  · have hb (b) : p.pure (update x v b) = 0 :=
      p.pure_bad (mt (p.good_update x v b).mp hx)
    rw [hb, hb, norm_zero, zero_mul]

/-- CLM varying one place. -/
def slice (x : π.loc.Vectors) (v) : (π.loc v).rep →L[ℂ] π.rep :=
  (p.pure.toLinearMap x v).mkContinuous _ (fun a => (p.norm_pure_update x v a).le)

lemma slice_apply (x : π.loc.Vectors) (v) (a) :
    p.slice x v a = p.pure (update x v a) := rfl

lemma continuous_pure_update (x : π.loc.Vectors) (v) :
    Continuous (fun a => p.pure (update x v a)) :=
  (p.slice x v).continuous

lemma ρ_single_pure (v : Place F) (g : MGL n v.Comp) (x : π.loc.Vectors) :
    π.rep.ρ (MGL.single v g) (p.pure x) =
      p.pure (update x v ((π.loc v).rep.ρ g (x v))) := by
  rw [ρ_pure]
  refine congrArg _ (funext fun w => ?_)
  by_cases hw : w = v
  · subst w; rw [MGL.eval_single, update_self]
  · rw [MGL.eval_single_of_ne hw, update_of_ne hw, HilbRep.ρ_one]

lemma slice_ρ (x : π.loc.Vectors) (v) (g) (a) :
    p.slice x v ((π.loc v).rep.ρ g a) = π.rep.ρ (MGL.single v g) (p.slice x v a) := by
  rw [slice_apply, slice_apply, ρ_single_pure, update_self, update_idem]

lemma norm_slice_base (v) (a) : ‖p.slice p.base v a‖ = ‖a‖ := by
  rw [slice_apply, norm_pure_update, update_eq_self, norm_pure_base, one_mul]

end FlathData

lemma MGL.isFactor_single (v : Place F) : HilbRep.IsFactor (MGL.single (n := n) v) := by
  intro g
  refine ⟨MGL.eval v g, fun h => MGL.ext_eval fun w => ?_⟩
  rw [map_mul, map_mul]
  by_cases hw : w = v
  · subst w; rw [MGL.eval_single, MGL.eval_single, inv_mul_cancel_right]
  · rw [MGL.eval_single_of_ne hw, MGL.eval_single_of_ne hw, mul_one, one_mul]

namespace HilbDual

variable [HasFlath] (π : HilbDual (MGL n (Adele F)))

lemma eventually_loc_spherical :
    ∀ᶠ v in cofinite, (π.loc v).rep.fixed (MGL.maxK n v.Comp) ≠ ⊥ := by
  obtain ⟨p⟩ := HasFlath.data π
  filter_upwards [p.eventually_base] with v hv he
  exact p.base_ne_zero v (he.le hv)

lemma contains_loc (v : Place F) : π.rep.Contains (MGL.single v) (π.loc v).rep := by
  classical
  obtain ⟨p⟩ := HasFlath.data π
  exact ⟨⟨(p.slice p.base v).toLinearMap, p.norm_slice_base v⟩, p.slice_ρ p.base v⟩

lemma eq_loc_of_contains (v : Place F) (σ : HilbDual (MGL n v.Comp))
    (h : π.rep.Contains (MGL.single v) σ.rep) : σ = π.loc v :=
  eq_of_isIso (h.unique (π.contains_loc v) (MGL.continuous_single v) (MGL.isFactor_single v)
    π.irred π.unitary σ.unitary (π.loc v).unitary σ.irred (π.loc v).irred)

lemma isotypic_loc (v : Place F) :
    (π.rep.comp (MGL.single v) (MGL.continuous_single v)).SpannedBy (π.loc v).rep :=
  (π.contains_loc v).isotypic _ (MGL.isFactor_single v) π.irred π.unitary (π.loc v).unitary

lemma exists_loc_intertwiner (v : Place F) {x : π.rep} (hx : x ≠ 0) :
    ∃ L : π.rep →L[ℂ] (π.loc v).rep,
      (∀ g y, L (π.rep.ρ (MGL.single v g) y) = (π.loc v).rep.ρ g (L y)) ∧ L x ≠ 0 :=
  π.isotypic_loc v x hx

lemma eq_loc_of_intertwiner (v : Place F) (σ : HilbDual (MGL n v.Comp))
    {T : σ.rep →L[ℂ] π.rep} (h : ∀ g x, T (σ.rep.ρ g x) = π.rep.ρ (MGL.single v g) (T x))
    (hne : T ≠ 0) : σ = π.loc v :=
  eq_of_isIso ((π.isotypic_loc v).unique (π.loc v).unitary σ.unitary
    (π.loc v).irred σ.irred h hne)

lemma fixed_loc_ne_bot_iff (v : Place F) (K : Subgroup (MGL n v.Comp)) :
    (π.loc v).rep.fixed K ≠ ⊥ ↔
      (π.rep.comp (MGL.single v) (MGL.continuous_single v)).fixed K ≠ ⊥ := by
  constructor
  · intro h
    obtain ⟨x, hx, hn⟩ := Submodule.exists_mem_ne_zero_of_ne_bot h
    obtain ⟨L, hL⟩ := π.contains_loc v
    intro he
    have hz : L x = 0 := he.le (fun g hg => (hL g x).symm.trans (congrArg L (hx g hg)))
    exact hn (L.injective (hz.trans (map_zero L).symm))
  · intro h
    obtain ⟨x, hx, hn⟩ := Submodule.exists_mem_ne_zero_of_ne_bot h
    obtain ⟨L, hL, hz⟩ := π.exists_loc_intertwiner v hn
    exact fun he => hz (he.le (fun g hg => (hL g x).symm.trans (congrArg L (hx g hg))))

end HilbDual

/-! ## Central character, dual and twist -/

namespace HilbRep.Contains

open InnerProductSpace

variable {G H : Type*} [Group G] [TopologicalSpace G] [Group H] [TopologicalSpace H]
  {π : HilbRep G} {σ : HilbRep H} {i : H →* G}

lemma conj (h : π.Contains i σ) : π.conj.Contains i σ.conj := by
  obtain ⟨L, hL⟩ := h
  let r := toDual ℂ σ
  let s := toDual ℂ π
  refine ⟨s.toLinearIsometry.comp (L.comp r.symm.toLinearIsometry), fun g x => ?_⟩
  obtain ⟨x, rfl⟩ := r.surjective x
  change s (L (r.symm _)) = π.conj.ρ (i g) (s (L (r.symm (r x))))
  rw [conj_ρ, r.symm_apply_apply, r.symm_apply_apply, hL, conj_ρ]

lemma twist (h : π.Contains i σ) (χ : G →ₜ* ℂˣ) (η : H →ₜ* ℂˣ)
    (he : ∀ g, χ (i g) = η g) :
    (π.twist χ).Contains i (σ.twist η) := by
  obtain ⟨L, hL⟩ := h
  exact ⟨L, fun g x => by rw [twist_ρ, twist_ρ, he, map_smul, hL]⟩

end HilbRep.Contains

namespace HilbDual

open Langlands

variable [HasFlath] (π : HilbDual (MGL n (Adele F))) (v : Place F)

lemma central_loc : (π.loc v).central = π.central.comp (Idele.single v) := by
  obtain ⟨L, hL⟩ := π.contains_loc v
  obtain ⟨x, hx⟩ := exists_ne (0 : (π.loc v).rep)
  ext z
  apply central_eq _ hx
  apply L.injective
  rw [hL, MGL.single_scalar, ρ_scalar, map_smul]
  rfl

lemma loc_dual : π.dual.loc v = (π.loc v).dual := by
  symm
  apply eq_loc_of_contains
  exact ((π.contains_loc v).conj.of_left_iso π.rep_dual.symm).of_right_iso
    (π.loc v).rep_dual.symm

lemma loc_twist (χ : MGL n (Adele F) →ₜ* ℂˣ) (hχ : χ.IsUnitary)
    (η : MGL n v.Comp →ₜ* ℂˣ) (hη : η.IsUnitary) (he : ∀ g, χ (MGL.single v g) = η g) :
    (π.twist χ hχ).loc v = (π.loc v).twist η hη := by
  symm
  apply eq_loc_of_contains
  exact (((π.contains_loc v).twist χ η he).of_left_iso (π.rep_twist χ hχ).symm).of_right_iso
    ((π.loc v).rep_twist η hη).symm

lemma loc_detTwist (χ : (Adele F)ˣ →ₜ* ℂˣ) (hχ : χ.IsUnitary) :
    (π.detTwist χ hχ).loc v =
      (π.loc v).detTwist (χ.comp (Idele.single v)) (hχ.comp _) := by
  apply loc_twist
  intro g
  exact congrArg χ (MGL.det_single v g)

end HilbDual
end OAI.NumberTheory.Langlands
