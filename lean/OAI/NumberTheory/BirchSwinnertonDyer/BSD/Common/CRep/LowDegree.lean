module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.CRep.Map
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.CRep.H1
public import OAI.NumberTheory.BirchSwinnertonDyer.Classes

/-!
# Low-degree comparison

`h0Equiv` and `h1Equiv` identify the first two cohomology groups of
the standard continuous complex with `invariants` and `H1`.

We also give cochain comparison maps `to0`, `to1` from the
two-term presentation `M → Z1`.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.CRep

open _root_.OAI.NumberTheory.BirchSwinnertonDyer
open _root_.CategoryTheory CategoryTheory

variable {R G G' : Type} [CommRing R]
  [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [Group G'] [TopologicalSpace G'] [IsTopologicalGroup G']
  (M : CRep R G) {N : CRep R G'}

/-- Degree zero cochains. -/
def to0 : M ≃ₗ[R] (M.cochains.X 0) where
  toFun x := (ContinuousMap.const _ x : M.Cochain 0)
  invFun f := (f : M.Cochain 0) Fin.elim0
  left_inv _ := rfl
  right_inv f := ContinuousMap.ext fun _ =>
    congrArg (f : M.Cochain 0) (Subsingleton.elim ..)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- Degree one cocycles viewed as cochains. -/
def to1 : M.Z1 →ₗ[R] (M.cochains.X 1) where
  toFun z := (⟨fun g => z (g 0), z.continuous.comp (continuous_apply 0)⟩ : M.Cochain 1)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

lemma to0_apply (x : M) (g) : M.to0 x g = x := rfl

lemma to1_apply (z : M.Z1) (g) : M.to1 z g = z (g 0) := rfl

lemma to1_injective : Function.Injective M.to1 :=
  fun _ _ h => Z1.ext fun g => congrArg (fun f => f (fun _ => g)) h

lemma d_to0 (x : M) :
    M.cochains.d 0 1 (M.to0 x) = M.to1 (M.coboundary x) := by
  rw [show M.cochains.d 0 1 = ModuleCat.ofHom (M.d 0) from M.cochains_d 0]
  exact ContinuousMap.ext fun g => M.d_zero (M.to0 x) g

lemma d_to1 (z : M.Z1) :
    M.cochains.d 1 (1+1) (M.to1 z) = 0 := by
  rw [show M.cochains.d 1 (1+1) = ModuleCat.ofHom (M.d 1) from M.cochains_d 1]
  refine ContinuousMap.ext fun g => (M.d_one (M.to1 z) g).trans ?_
  change M.ρ (g 0) (z (g 1)) - z (g 0 * g 1) + z (g 0) = 0
  rw [z.mul]
  abel

/-- Inverse to `to1` on cocycles. -/
def from1 (f : M.cochains.X 1) (hf : M.cochains.d 1 (1+1) f = 0) : M.Z1 :=
  .mk (fun g => f fun _ => g)
    (ContinuousMap.continuous f |>.comp <| continuous_pi fun _ => continuous_id)
    (by
      intro g h
      rw [show M.cochains.d 1 (1+1) = ModuleCat.ofHom (M.d 1) from M.cochains_d 1] at hf
      change M.d 1 f = 0 at hf
      have a := M.d_one f ![g, h]
      rw [hf] at a
      change 0 = M.ρ g (f fun _ => h) - f (fun _ => g*h) + f (fun _ => g) at a
      rw [← add_zero (f fun _ => g*h), a]
      abel)

lemma from1_apply (f : M.cochains.X 1) (hf) (g : G) :
    M.from1 f hf g = f (fun _ => g) := rfl

@[simp] lemma to1_from1 (f : M.cochains.X 1) (hf) :
    M.to1 (M.from1 f hf) = f := by
  refine ContinuousMap.ext fun g => congrArg f ?_
  ext i
  fin_cases i
  rfl

@[simp] lemma from1_to1 (z : M.Z1) :
    M.from1 (M.to1 z) (M.d_to1 z) = z := rfl

lemma d_to0_eq_zero_iff (x : M) :
    M.cochains.d 0 1 (M.to0 x) = 0 ↔ x ∈ M.invariants := by
  rw [d_to0, map_eq_zero_iff _ M.to1_injective, coboundary_eq_zero_iff]

lemma d_to0_invariants (x : M.invariants) :
    M.cochains.d 0 (0+1) (M.to0 x) = 0 :=
  (M.d_to0_eq_zero_iff x).mpr x.2

section

/-- Invariant elements give classes in degree zero. -/
def cls0 : M.invariants →ₗ[R] (M.H 0) :=
  (M.cochains.clsMap 0).comp
    ((M.to0.toLinearMap.comp M.invariants.subtype).codRestrict _ M.d_to0_invariants)

lemma cls0_apply (x : M.invariants) :
    M.cls0 x = M.cochains.cls 0 (M.to0 x) (M.d_to0_invariants x) := rfl

lemma cls0_bijective : Function.Bijective M.cls0 := by
  constructor
  · rw [injective_iff_map_eq_zero]
    intro x hx
    rw [cls0_apply, CochainComplex.cls_eq_zero_iff] at hx
    obtain ⟨y, hy⟩ := hx
    rw [show M.cochains.d (0-1) 0 = 0 from
      (cochains_isZero_neg (by decide)).eq_of_src ..] at hy
    apply Subtype.ext
    exact M.to0.injective (hy.symm.trans M.to0.map_zero.symm)
  · intro c
    obtain ⟨f, hf, rfl⟩ := M.cochains.exists_cls 0 c
    obtain ⟨x, rfl⟩ := M.to0.surjective f
    exact ⟨⟨x, (M.d_to0_eq_zero_iff x).mp hf⟩, rfl⟩

/-- Degree zero comparison. -/
def h0Equiv : (M.H 0) ≃ₗ[R] M.invariants :=
  (LinearEquiv.ofBijective M.cls0 M.cls0_bijective).symm

lemma h0Equiv_symm_apply (x : M.invariants) :
    M.h0Equiv.symm x = M.cochains.cls 0 (M.to0 x) (M.d_to0_invariants x) := rfl

lemma val_h0Equiv_cls (f : M.cochains.X 0) (hf) :
    (M.h0Equiv (M.cochains.cls 0 f hf)).val = M.to0.symm f := by
  obtain ⟨x, rfl⟩ := M.to0.surjective f
  rw [LinearEquiv.symm_apply_apply]
  exact congrArg Subtype.val (M.h0Equiv.apply_symm_apply ⟨x, (M.d_to0_eq_zero_iff x).mp hf⟩)

/-- Classes of cocycles in degree one. -/
def cls1 : M.Z1 →ₗ[R] (M.H 1) :=
  (M.cochains.clsMap 1).comp (M.to1.codRestrict _ M.d_to1)

lemma cls1_apply (z : M.Z1) :
    M.cls1 z = M.cochains.cls 1 (M.to1 z) (M.d_to1 z) := rfl

lemma cls1_eq_zero_iff (z : M.Z1) :
    M.cls1 z = 0 ↔ ∃ x, M.coboundary x = z := by
  rw [cls1_apply, CochainComplex.cls_eq_zero_iff' _ 1 0 rfl]
  rw [M.to0.surjective.exists]
  exact exists_congr <| fun x => by rw [M.d_to0 x, M.to1_injective.eq_iff]

/-- Classes of cocycles descend to H¹. -/
def fromH1 : M.H1 →ₗ[R] (M.H 1) :=
  H1.desc M.cls1 (fun _ => (M.cls1_eq_zero_iff _).mpr ⟨_, rfl⟩)

lemma fromH1_bijective : Function.Bijective M.fromH1 := by
  constructor
  · rw [injective_iff_map_eq_zero]
    intro c
    cases c with
    | mk z => exact (H1.mk_eq_zero_iff z).mpr ∘ (M.cls1_eq_zero_iff z).mp
  · intro c
    obtain ⟨f, hf, rfl⟩ := M.cochains.exists_cls 1 c
    refine ⟨H1.mk (M.from1 f hf), ?_⟩
    change M.cls1 _ = _
    rw [cls1_apply]
    exact M.cochains.cls_congr _ (M.to1_from1 f hf)

/-- Degree one comparison. -/
def h1Equiv : (M.H 1) ≃ₗ[R] M.H1 :=
  (LinearEquiv.ofBijective M.fromH1 M.fromH1_bijective).symm

lemma h1Equiv_symm_mk (z : M.Z1) :
    M.h1Equiv.symm (H1.mk z) = M.cochains.cls 1 (M.to1 z) (M.d_to1 z) := rfl

lemma h1Equiv_cls (f : M.cochains.X 1) (hf) :
    M.h1Equiv (M.cochains.cls 1 f hf) = H1.mk (M.from1 f hf) := by
  apply M.h1Equiv.symm.injective
  rw [LinearEquiv.symm_apply_apply, h1Equiv_symm_mk]
  exact M.cochains.cls_congr _ (M.to1_from1 f hf).symm

@[simp] lemma h0Equiv_cls0 (x : M.invariants) :
    M.h0Equiv (M.cls0 x) = x :=
  M.h0Equiv.apply_symm_apply x

@[simp] lemma h1Equiv_cls1 (z : M.Z1) :
    M.h1Equiv (M.cls1 z) = H1.mk z :=
  (M.h1Equiv_cls _ _).trans <| congrArg H1.mk (M.from1_to1 _)

end

section Map

variable {M} (φ : G' →ₜ* G) (u : M.res φ ⟶ N)

lemma map_to0 (x : M) :
    (map φ u).f 0 (M.to0 x) = N.to0 (u x) := rfl

lemma map_to1 (z : M.Z1) :
    (map φ u).f 1 (M.to1 z) = N.to1 (mapZ1 φ u z) := rfl

lemma h0Equiv_symm_map (x : M.invariants) :
    N.h0Equiv.symm (mapInv φ u x) = mapH φ u 0 (M.h0Equiv.symm x) := by
  rw [h0Equiv_symm_apply, h0Equiv_symm_apply]
  unfold mapH
  rw [CochainComplex.homologyMap_cls]
  exact N.cochains.cls_congr _ (map_to0 φ u (x : M)).symm

lemma h1Equiv_symm_map (c : M.H1) :
    N.h1Equiv.symm (mapH1 φ u c) = mapH φ u 1 (M.h1Equiv.symm c) := by
  cases c with
  | mk z =>
    rw [mapH1_mk, h1Equiv_symm_mk, h1Equiv_symm_mk]
    unfold mapH
    rw [CochainComplex.homologyMap_cls]
    exact N.cochains.cls_congr _ (map_to1 φ u z).symm

lemma h0Equiv_map (c : M.H 0) :
    N.h0Equiv (mapH φ u 0 c) = mapInv φ u (M.h0Equiv c) := by
  apply N.h0Equiv.symm.injective
  rw [LinearEquiv.symm_apply_apply, h0Equiv_symm_map, LinearEquiv.symm_apply_apply]

lemma h1Equiv_map (c : M.H 1) :
    N.h1Equiv (mapH φ u 1 c) = mapH1 φ u (M.h1Equiv c) := by
  apply N.h1Equiv.symm.injective
  rw [LinearEquiv.symm_apply_apply, h1Equiv_symm_map, LinearEquiv.symm_apply_apply]

variable {M' : CRep R G} (v : M ⟶ M')

lemma h0Equiv_natural (c : M.H 0) :
    M'.h0Equiv (v.H 0 c) = v.invts (M.h0Equiv c) :=
  h0Equiv_map (ContinuousMonoidHom.id G) v c

lemma h1Equiv_natural (c : M.H 1) :
    M'.h1Equiv (v.H 1 c) = v.H1 (M.h1Equiv c) :=
  h1Equiv_map (ContinuousMonoidHom.id G) v c

lemma h0Equiv_rest (c : M.H 0) :
    (M.res φ).h0Equiv (M.restH φ 0 c) = M.restInv φ (M.h0Equiv c) :=
  h0Equiv_map φ (𝟙 _) c

lemma h1Equiv_rest (c : M.H 1) :
    (M.res φ).h1Equiv (M.restH φ 1 c) = M.restH1 φ (M.h1Equiv c) :=
  h1Equiv_map φ (𝟙 _) c

end Map

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.CRep
