module

public import OAI.AlgebraicGeometry.FunctionFieldBSD.SelmerFiltrations.Finer
public import OAI.AlgebraicGeometry.FunctionFieldBSD.SelmerFiltrations.Hensel
import Mathlib.RingTheory.AdicCompletion.AsTensorProduct

/-!
# Realization of first-order data
-/

@[expose] public section
noncomputable section

open _root_.AlgebraicGeometry OAI.NumberTheory.Transcendence DualNumber

namespace OAI.AlgebraicGeometry.FunctionFieldBSD.Depth

section

-- Same small-universe lemma as in OAI.NumberTheory.Transcendence.Deep.Frob.BaseChange;
-- reproduced to limit imports.
open AdicCompletion

universe u
variable {R : Type u} [CommRing R] [IsNoetherianRing R]
    (I : Ideal R) [IsAdicComplete I R]

private lemma adic_small (M : Type u) [AddCommGroup M] [Module R M] [Module.Finite R M] :
    IsAdicComplete I M := by
  rw [← of_bijective_iff]
  let e : R ≃ₗ[R] AdicCompletion I R := LinearEquiv.ofBijective _ (of_bijective ..)
  let g := TensorProduct.congr e (LinearEquiv.refl R M)
  let t := ofTensorProductEquivOfFiniteNoetherian I M
  have h (x : M) : t.symm (of I M x) = g ((TensorProduct.lid R M).symm x) := by
    simp [t, g, e]
    rfl
  have h' : t.symm ∘ of I M = g ∘ (TensorProduct.lid R M).symm := funext h
  rw [← t.symm.bijective.of_comp_iff', h']
  exact g.bijective.comp (TensorProduct.lid R M).symm.bijective

end

variable {R : Type} [CommRing R] {w : R}

lemma Pair.ker_tangent (w : R) :
    RingHom.ker (Pair.tangent _ (cut_self w)) =
      (ideal w).map (algebraMap R (Pair w)) := by
  unfold ideal
  rw [Ideal.map_span, Set.image_singleton]
  apply le_antisymm
  · intro x hx
    change Pair.tangent (cut w) (cut_self w) x = 0 at hx
    have hz : cut w x.re = 0 ∧ cut w x.im = 0 := TrivSqZeroExt.ext_iff.mp hx
    obtain ⟨r, hr⟩ := cut_eq_zero.mp hz.1
    obtain ⟨s, hs⟩ := cut_eq_zero.mp hz.2
    exact Ideal.mem_span_singleton.mpr ⟨⟨r,s⟩, by ext <;> simp [hr,hs]⟩
  · rw [Ideal.span_le, Set.singleton_subset_iff]
    rw [SetLike.mem_coe, RingHom.mem_ker, Pair.tangent_apply]
    ext <;> simp

variable {S : Scheme.{0}} {G : AGp S} {s : S.pt R}

lemma red_tangent (y : G.pt (interval s w)) :
    G.redDual _ (G.map _ (interval_tangent _ (cut_self w) rfl) y) =
      G.map (cut w) rfl (G.map _ (interval_start s w) y) := by
  unfold AGp.redDual
  rw [AGp.map_map, AGp.map_map]
  rfl

theorem realize [Smooth G.alg.π] [IsLocalRing R] [IsNoetherianRing R]
    [IsAdicComplete (ideal w) R] (hw : ¬ IsUnit w)
    (v : G.Tan s) :
    ∃ x, Matches w x v := by
  have : IsAdicComplete (RingHom.ker (Pair.tangent _ (cut_self w))) (Pair w) := by
    rw [Pair.ker_tangent, IsAdicComplete.map_algebraMap_iff]
    exact adic_small ..
  have := Pair.isLocalRing hw
  have := cut_nontrivial hw
  obtain ⟨y,h⟩ := agp_lift _ (Pair.tangent_surj (cut_surj w) (cut_self w)) G
    (interval_tangent _ (cut_self w) rfl) (G.tanMap (cut w) rfl v).pt
  let x₀ := G.map _ (interval_start s w) y
  have hx₀ : G.map (cut w) rfl x₀ = 0 := by
    unfold x₀; rw [← red_tangent, h, AGp.Tan.red_pt]
  let z := G.map _ (show s.map (algebraMap _ _) = interval s w from rfl) x₀
  refine ⟨_, y-z, ⟨?_, rfl⟩, Direction.of_cut ?_⟩
  · unfold z
    rw [map_sub, AGp.map_map, sub_eq_zero]
    exact (AGp.map_id x₀).symm
  · suffices e : G.map _ (interval_tangent _ (cut_self w) rfl) z =
        G.liftDual _ (G.map (cut w) rfl x₀) by
      rw [map_sub,h,e,hx₀,map_zero,sub_zero]
    unfold z AGp.liftDual
    rw [AGp.map_map, AGp.map_map (cut w)]
    apply DFunLike.congr_fun; apply AGp.map_congr
    ext <;> simp [Pair.tangent_apply]

theorem exists_matches [S.IsSeparated] [IsLocalRing R] [IsDomain R]
    (surj : Function.Surjective (G.tanMap (s := s) (cut w) rfl))
    (hw : ¬ IsUnit w) (hn : w ≠ 0)
    {x : G.pt s} (hx : x ∈ U G s w) :
    ∃ v, Matches w x v := by
  obtain ⟨y,e⟩ := exists_interval hw hn hx
  obtain ⟨v,h⟩ := surj (AGp.Tan.mk (G.map _ (interval_tangent _ (cut_self w) rfl) y)
    (by rw [red_tangent,e.start,map_zero]))
  exact ⟨v,y,e,Direction.of_cut (by rw [h]; rfl)⟩

end OAI.AlgebraicGeometry.FunctionFieldBSD.Depth
