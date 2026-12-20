module
public import OAI.AlgebraicGeometry.FunctionFieldBSD.Gerbes.ResMatrix
public import OAI.AlgebraicGeometry.FunctionFieldBSD.Gerbes.BasedRank

/-!
# Transport of scalar-restriction bases across BC and faces.

If Sⁱ has a finite R-basis, i nonempty, R product of local rings,
S decomposed accordingly, then S has a finite R-basis itself.

Thus for finite f, matrices satisfying IsRes transport to faces and BC.

-/

@[expose] public section
noncomputable section
open CategoryTheory OAI.NumberTheory.Transcendence

open _root_.AlgebraicGeometry.Scheme _root_.AlgebraicGeometry Function

namespace Matrix.IsRes

variable {i j : Type*} [Fintype i] [Fintype j]

lemma exists_based_local {R S : Type*} [CommRing R] [CommRing S] [IsLocalRing R]
    [Nonempty i] {f : R →+* S} {F : Matrix i j S}
    (h : F.IsRes f) :
    ∃ b : Fin (Fintype.card j / Fintype.card i) → S, f.Based b := by
  classical
  let := f.toAlgebra
  let H : (j → R) →ₗ[R] (i → S) := {
    toFun v := F *ᵥ (f ∘ v)
    map_add' := by intros; rw [vmap_add,mulVec_add]
    map_smul' := by intros; rw [vmap_smul,mulVec_smul]; rfl
  }
  let e := LinearEquiv.ofBijective H h
  have := Module.Finite.equiv e
  have := Module.Flat.of_linearEquiv e.symm
  let a := Classical.arbitrary i
  have : Module.Finite R S :=
    Module.Finite.of_surjective _ (LinearMap.proj_surjective (φ := fun _ ↦ S) a)
  have : Module.Flat R S :=
    Module.Flat.of_retract (LinearMap.single _ (fun _ ↦ S) a) (LinearMap.proj a) (by ext; simp)
  have : Module.Free R S := Module.free_of_flat_of_isLocalRing
  let b := Module.finBasis R S
  have hb : f.Based b := (f.based_iff _).mpr ⟨b,rfl⟩
  rw [h.card_eq hb, Fintype.card_fin, Nat.mul_div_cancel _ Fintype.card_pos]
  exact ⟨_, hb⟩

variable {X Y : Scheme.{0}} {f : X ⟶ Y} {F : Matrix i j X.R0}
open OverPoint

omit [Fintype i] in
lemma fiberR0 (h : F.IsRes f.r0) (y : Y.GeomPt) :
    (F.map (y.fiberR0 f)).IsRes (y.diagFiber f) :=
  h.pointwise (fun y ↦ y.r0) (fun y ↦ y.fiberR0 f) (fun y ↦ y.diagFiber f)
    (fun y ↦ y.fiberR0_r0 f) Y.prodR0.bijective (bijective_fiberR0 f) y

lemma exists_based_r0 [Nonempty i] (h : F.IsRes f.r0) :
    ∃ b : Fin (Fintype.card j / Fintype.card i) → X.R0, f.r0.Based b := by
  -- As in Scheme.Hom.exists_based_r0.
  choose c hc using fun y ↦ (h.fiberR0 y).exists_based_local
  choose b hb using fun d ↦ (bijective_fiberR0 f).2 (fun y ↦ c y d)
  exact ⟨b,(f.r0_based_iff b).mpr fun y ↦
    (hc y).congr (funext fun d ↦ (congrFun (hb d) y).symm)⟩

lemma map_r0 {R S : Type*} [CommRing R] [CommRing S] {g : R →+* S}
    (h : F.IsRes f.r0) (p : Y.R0 →+* R) (q : X.R0 →+* S)
    (sq : ∀ x, g (p x) = q (f.r0 x))
    (hb : ∀ n (b : Fin n → X.R0), f.r0.Based b → g.Based (q ∘ b)) :
    (F.map q).IsRes g := by
  cases isEmpty_or_nonempty i
  · exact h.map_empty p q
  · obtain ⟨_,k⟩ := h.exists_based_r0
    exact h.map_based p q sq k (hb _ _ k)

variable [IsFinite f]

lemma pull [EtIntegralBC.{0}] (h : F.IsRes f.r0) {X' Y' : Scheme.{0}}
    {p : Y' ⟶ Y} {q : X' ⟶ X} {g : X' ⟶ Y'} (sq : IsPullback q g f p) :
    (F.map q.r0).IsRes g.r0 :=
  h.map_r0 p.r0 q.r0
    (fun _ ↦ by rw [← RingHom.comp_apply, ← RingHom.comp_apply, ← g.r0_comp,
      ← q.r0_comp, sq.w])
    (fun _ _ e ↦ e.pull sq)

variable [EtIntegralBC.{1}]

lemma v1 (h : F.IsRes f.r0) :
    (F.map X.v1).IsRes f.r1 :=
  h.map_r0 Y.v1 X.v1 (f.r1_v1) (fun _ _ e ↦ e.v1)

lemma v0 [EtIntegralBC.{0}] (h : F.IsRes f.r0) :
    (F.map X.v0).IsRes f.r1 :=
  h.map_r0 Y.v0 X.v0 (f.r1_v0) (fun _ _ e ↦ e.v0)

lemma e12_v1 (h : F.IsRes f.r0) :
    ((F.map X.v1).map X.e12).IsRes f.r2 :=
  h.map_r0 (Y.e12.comp Y.v1) (X.e12.comp X.v1)
    (fun _ ↦ by rw [RingHom.comp_apply,RingHom.comp_apply,f.r2_e12,f.r1_v1])
    (fun _ _ e ↦ e.v1.e12)

end Matrix.IsRes
