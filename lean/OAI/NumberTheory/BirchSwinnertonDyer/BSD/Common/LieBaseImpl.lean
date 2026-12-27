module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.GS.Lie
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Sch.TangentBase

/-!
# Lie algebra and tangent module

`tangentLie` identifies tangent modules with the Lie algebra by translation.
Also contains implementations for `LieBase`.
-/

@[expose] public section

noncomputable section


set_option autoImplicit false

namespace OAI.NumberTheory.BirchSwinnertonDyer

open AlgebraicGeometry CategoryTheory

namespace BSD.Common

variable {R A B : Type} [CommRing R] [CommRing A] [CommRing B]
  {f : R →+* A} {g : R →+* B}
  {G H : GS R}
  {M : Type} [AddCommGroup M] [Module A M] [Module Aᵐᵒᵖ M] [IsCentralScalar A M]
  {N : Type} [AddCommGroup N] [Module A N] [Module Aᵐᵒᵖ N] [IsCentralScalar A N]

namespace Sch.Split

variable {x : G.pt f}

/-- Value of a tangent vector to a group scheme, as a group element. -/
abbrev gval (v : G.space.Split x M) :
    G.pt ((SplitSq.incl A M).comp f) := v.val

lemma reduce_gval (v : G.space.Split x M) :
    G.map (g := f) (SplitSq.proj A M) rfl v.gval = x :=
  v.reduce

lemma zero_gval : (0 : G.space.Split x M).gval = G.map (SplitSq.incl A M) rfl x := rfl

@[simp]
lemma zero_gval' : (0 : G.space.Split (0 : G.pt f) M).gval = 0 :=
  map_zero (G.map (SplitSq.incl A M) rfl)

lemma post_gval (L : M →ₗ[A] N) (v : G.space.Split x M) :
    (post L v).gval = G.map _ (SplitSq.map_comp (f := f) (g := f) rfl L) v.gval := rfl

private def combine (u v : G.space.Split x M) : G.space.Split x M :=
  ⟨(u.gval + v.gval - (0 : G.space.Split x M).gval : G.pt _), by
    change G.map _ _ _ = _
    rw [map_sub, map_add, reduce_gval, reduce_gval, reduce_gval, add_sub_cancel_right]⟩

private lemma combine_zero (u : G.space.Split x M) : combine u 0 = u :=
  ext (add_sub_cancel_right u.gval _)

private lemma zero_combine (u : G.space.Split x M) : combine 0 u = u :=
  ext (add_sub_cancel_left _ u.gval)

private lemma post_combine (L : M →ₗ[A] N) (u v : G.space.Split x M) :
    post L (combine u v) = combine (post L u) (post L v) := by
  apply ext
  change G.map _ _ (_ + _ - _) =
    (post L u).gval + (post L v).gval - (0 : G.space.Split x N).gval
  rw [map_sub, _root_.map_add, ← post_gval, ← post_gval, ← post_gval, post_zero]

lemma add_gval (u v : G.space.Split x M) :
    (u + v).gval = u.gval + v.gval - (0 : G.space.Split x M).gval := by
  obtain ⟨a,a₁,a₂⟩ := exists_pair u (0 : G.space.Split x M)
  obtain ⟨b,b₁,b₂⟩ := exists_pair (0 : G.space.Split x M) v
  have e := post_sum (combine a b)
  rw [post_combine, post_combine, post_combine,
    post_add_coeff, post_add_coeff, a₁, a₂, b₁, b₂, add_zero, zero_add,
    combine_zero, zero_combine] at e
  exact congrArg gval e.symm

@[simp]
lemma add_gval' (u v : G.space.Split (0 : G.pt f) M) :
    (u + v).gval = u.gval + v.gval := by
  rw [add_gval, zero_gval', sub_zero]

end Sch.Split

namespace GS
open Sch (Split)

/-- Subtract the constant tangent to identify the tangent module at `x`
with the Lie algebra. -/
def tangentLie (G : GS R) (x : G.pt f) :
    G.space.Tangent x ≃ₗ[A] (G.bc f).Lie where
  toFun v := ⟨(v.gval - (0 : G.space.Tangent x).gval : G.pt _), by
    change G.map (g := f) (SplitSq.proj A A) _ _ = 0
    rw [map_sub, Split.reduce_gval, Split.reduce_gval, sub_self]⟩
  invFun w := ⟨((w.val : G.pt ((SplitSq.incl A A).comp f)) +
    (0 : G.space.Tangent x).gval : G.pt _), by
    have e : G.map (f := (SplitSq.incl A A).comp f) (g := f) (SplitSq.proj A A) rfl w.val = 0 :=
      w.reduce_eq_zero
    change G.map _ _ _ = _
    rw [map_add, e, Split.reduce_gval, zero_add]⟩
  left_inv v := Split.ext (sub_add_cancel v.gval _)
  right_inv w := Lie.ext (add_sub_cancel_right w.val _)
  map_add' v w := by
    apply Lie.ext
    change (v+w).gval - (0 : G.space.Tangent x).gval =
      (v.gval - (0 : G.space.Tangent x).gval) + (w.gval - (0 : G.space.Tangent x).gval)
    rw [Split.add_gval]
    abel
  map_smul' a v := by
    apply Lie.ext
    let L : A →ₗ[A] A := a • LinearMap.id
    change (Split.post L v).gval - (0 : G.space.Tangent x).gval =
      G.map _ (SplitSq.map_comp (f := f) (g := f) rfl L) (v.gval - (0 : G.space.Tangent x).gval)
    rw [map_sub, ← Split.post_gval, ← Split.post_gval, Split.post_zero]

variable (G) (x : G.pt f)

lemma tangentLie_val (v : G.space.Tangent x) :
    (G.tangentLie x v).val = v.gval - (0 : G.space.Tangent x).gval := rfl

lemma tangentLie_zero_val (v : G.space.Tangent (0 : G.pt f)) :
    (G.tangentLie 0 v).val = v.gval := by
  rw [tangentLie_val, Split.zero_gval', sub_zero]

lemma tangentLie_symm_gval (v : (G.bc f).Lie) :
    ((G.tangentLie x).symm v).gval =
      (v.val : G.pt ((SplitSq.incl A A).comp f)) + (0 : G.space.Tangent x).gval := rfl

lemma tangentLie_zero_symm_gval (v : (G.bc f).Lie) :
    ((G.tangentLie 0).symm v).gval = v.val := by
  rw [tangentLie_symm_gval, Split.zero_gval', add_zero]

lemma tangentLie_map (i : A →+* B) (hi : i.comp f = g)
    {y : G.pt g} (e : G.map i hi x = y) (v : G.space.Tangent x) :
    G.tangentLie y (G.space.tangentMap i hi e v) = G.lieMap i hi (G.tangentLie x v) := by
  ext
  rw [tangentLie_val, lieMap_val, tangentLie_val, map_sub]
  have h := map_zero (G.space.tangentMap i hi e)
  rw [← h]
  rfl

lemma tangentLie_symm_map (i : A →+* B) (hi : i.comp f = g)
    {y : G.pt g} (e : G.map i hi x = y) (w : (G.bc f).Lie) :
    (G.tangentLie y).symm (G.lieMap i hi w) =
      G.space.tangentMap i hi e ((G.tangentLie x).symm w) := by
  apply (G.tangentLie y).injective
  rw [G.tangentLie_map x i hi e, LinearEquiv.apply_symm_apply, LinearEquiv.apply_symm_apply]

variable {G x}

lemma NatHom.tangentLie (u : G ⟶ H) {y : H.pt f} (e : u.app f x = y)
    (v : G.space.Tangent x) :
    H.tangentLie y (u.space.tangentTo e v) = (u.bc f).lie (G.tangentLie x v) := by
  ext
  rw [tangentLie_val, lie_val, tangentLie_val, map_sub, ← map_zero (u.space.tangentTo e)]
  rfl

lemma NatHom.tangentLie_symm (u : G ⟶ H) {y : H.pt f} (e : u.app f x = y)
    (w : (G.bc f).Lie) :
    (H.tangentLie y).symm ((u.bc f).lie w) = u.space.tangentTo e ((G.tangentLie x).symm w) := by
  apply (H.tangentLie y).injective
  rw [u.tangentLie e, LinearEquiv.apply_symm_apply, LinearEquiv.apply_symm_apply]

variable (G)

/-- Lie algebra as tangents at zero. -/
def lieTangent :
    G.Lie ≃ₗ[R] G.space.Tangent (0 : G.pt (.id R)) :=
  (G.tangentLie (0 : G.pt (.id R))).symm

lemma lieTangent_val (w : G.Lie) : (G.lieTangent w).gval = w.val :=
  G.tangentLie_zero_symm_gval (f := .id R) w

lemma lieTangent_baseChange (f : R →+* A) (w : G.Lie) :
    (G.tangentLie (0 : G.pt f)).symm (G.lieBaseChange f w) =
      G.space.tangentMap f rfl (map_zero (G.map _ _)) (G.lieTangent w) :=
  G.tangentLie_symm_map (f := .id R) 0 f rfl (map_zero _) w

variable {G} in
lemma NatHom.lieTangent (u : G ⟶ H) (w : G.Lie) :
    H.lieTangent (u.lie w) = u.space.tangentTo (map_zero (u.app _)) (G.lieTangent w) :=
  u.tangentLie_symm (f := .id R) (map_zero _) w

namespace Impl

variable [G.IsSmooth]

lemma lie_finite_projective :
    Module.Finite R G.Lie ∧ Module.Projective R G.Lie := by
  have : Smooth G.space.scheme.hom := inferInstanceAs (Smooth G.scheme.hom)
  obtain ⟨_,_⟩ := G.space.tangent_finite_projective (0 : G.pt (.id R))
  exact ⟨Module.Finite.equiv G.lieTangent.symm, Module.Projective.of_equiv G.lieTangent.symm⟩

lemma isBaseChange_lieExtend (S : Type) [CommRing S] [Algebra R S] :
    IsBaseChange S (G.lieExtend S) := by
  have : Smooth G.space.scheme.hom := inferInstanceAs (Smooth G.scheme.hom)
  have h := G.space.isBaseChange_tangentExtend (f := .id R) (g := algebraMap R S)
    rfl (map_zero (G.map _ _))
  apply IsBaseChange.of_equiv
    (LinearEquiv.baseChange R S _ _ G.lieTangent ≪≫ₗ h.equiv ≪≫ₗ G.tangentLie _)
  intro w
  apply (G.tangentLie (0 : G.pt (algebraMap R S))).symm.injective
  simp only [LinearEquiv.trans_apply, LinearEquiv.symm_apply_apply, LinearEquiv.baseChange_tmul,
    h.equiv_tmul, one_smul]
  exact (G.lieTangent_baseChange _ _).symm

end Impl
end GS

namespace Sch.AffChart

variable (c : G.space.AffChart)

/-- Differential of a coordinate, at zero, on an extension. -/
def dlieAt (h : c.contains (0 : G.pt f)) (s : c.S) :
    (G.bc f).Lie →ₗ[A] A :=
  (c.dcoord h s).comp (G.tangentLie 0).symm.toLinearMap

/-- Differential of a coordinate, at zero. -/
def dlie (h : c.contains (0 : G.pt (.id R))) (s : c.S) :
    G.Lie →ₗ[R] R :=
  (c.dcoord h s).comp G.lieTangent.toLinearMap

lemma dlieAt_apply (h : c.contains (0 : G.pt f)) (s : c.S) (w : (G.bc f).Lie) :
    c.dlieAt h s w = (c.coord (f := (SplitSq.incl A A).comp f) s w.val).snd := by
  rw [← G.tangentLie_zero_symm_gval w]
  rfl

lemma dlie_apply (h : c.contains (0 : G.pt (.id R))) (s : c.S) (w : G.Lie) :
    c.dlie h s w = (c.coord (f := algebraMap R (DualNumber R)) s w.val).snd :=
  c.dlieAt_apply h s w

lemma dlieAt_map (hf : c.contains (0 : G.pt f)) (hg : c.contains (0 : G.pt g))
    (i : A →+* B) (hi : i.comp f = g) (s : c.S) (w : (G.bc f).Lie) :
    c.dlieAt hg s (G.lieMap i hi w) = i (c.dlieAt hf s w) := by
  change c.dcoord hg s ((G.tangentLie 0).symm _) = _
  rw [G.tangentLie_symm_map 0 i hi (map_zero _), c.dcoord_map hf]
  rfl

lemma dlie_baseChange (h : c.contains (0 : G.pt (.id R))) (hf : c.contains (0 : G.pt f))
    (s : c.S) (w : G.Lie) :
    c.dlieAt hf s (G.lieBaseChange f w) = f (c.dlie h s w) :=
  c.dlieAt_map h hf f rfl s w

lemma MapsTo.dlie {c : G.space.AffChart} {d : H.space.AffChart} {u : G ⟶ H}
    (h : c.MapsTo u.space d)
    (hc : c.contains (0 : G.pt (.id R))) (hd : d.contains (0 : H.pt (.id R)))
    (s : d.S) (w : G.Lie) :
    d.dlie hd s (u.lie w) = c.dlie hc (h.map s) w := by
  change d.dcoord hd s (H.lieTangent (u.lie w)) = _
  rw [u.lieTangent]
  exact h.dsplit_splitTo (map_zero (u.app _)) hc hd _ _

lemma contains_zero (h : c.contains (0 : G.pt (.id R))) (f : R →+* A) :
    c.contains (0 : G.pt f) := by
  rw [← map_zero (G.map (f := .id R) (g := f) f rfl)]
  exact c.contains_map h _ _

lemma coord_zero (h : c.contains (0 : G.pt (.id R))) (f : R →+* A) (s : c.S) :
    c.coord s (0 : G.pt f) = f (c.coord s (0 : G.pt (.id R))) := by
  rw [← map_zero (G.map (f := .id R) (g := f) f rfl)]
  exact c.coord_map h _ _ _

lemma exists_dlie {K : Type} [Field K] {G : GS K}
    [Module.Finite K G.Lie] (c : G.space.AffChart)
    (h : c.contains (0 : G.pt (.id K))) (L : G.Lie →ₗ[K] K) :
    ∃ s, c.coord s (0 : G.pt (.id K)) = 0 ∧ c.dlie h s = L := by
  have := Module.Finite.equiv G.lieTangent
  obtain ⟨s,hs,e⟩ := c.exists_dcoord h (L.comp G.lieTangent.symm.toLinearMap)
  exact ⟨s,hs,LinearMap.ext fun w => by simp [dlie, e]⟩

end Sch.AffChart
end BSD.Common

end OAI.NumberTheory.BirchSwinnertonDyer
