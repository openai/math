module

public import OAI.NumberTheory.BirchSwinnertonDyer.WebSplit
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.AffineDescent

/-!
# Algebraic descent for web representation
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.OAI.NumberTheory.BirchSwinnertonDyer

open Function BSD.Common
open scoped TensorProduct

namespace BSD.Plate.Retro

/-!
For descent along an étale `Spec S → Spec R`, we have `Spec B → Spec S`
(with `B` Ardy) and a function labeling all complex points of `B`, injective
on fibers. If there exists a base-switching morphism changing the S-point in
all possible ways while preserving labels, then we descend algebraically,
with equality of labels over a common R-point giving equality of descended
points. Verification of descent conditions reduces to complex points.
-/

variable {R S B : Type} [CommRing R] [CommRing S] [CommRing B]
variable {L : Type} (label : (B →+* ℂ) → L)
variable {f : R →+* S} {g : S →+* B}

/-- Characterization by label and S-point. -/
def Labels (g : S →+* B) (label : (B →+* ℂ) → L) : Prop :=
  ∀ x y, x.comp g = y.comp g → label x = label y → x = y

def Switches (f : R →+* S) (g : S →+* B) (label : (B →+* ℂ) → L) : Prop :=
  ∀ (T : Type) [CommRing T] (i : S →+* T) (j : B →+* T),
    RingPushout f (g.comp f) i j →
    ∃ d : B →+* T, d.comp g = i ∧
      ∀ x : T →+* ℂ, label (x.comp d) = label (x.comp j)

variable {label}
variable {T U : Type} [CommRing T] [CommRing U]
variable {i : S →+* T} {j d : B →+* T}

structure IsSwitch (f : R →+* S) (g : S →+* B) (label : (B →+* ℂ) → L)
    (i : S →+* T) (j d : B →+* T) : Prop where
  labels : Labels g label
  sq : RingPushout f (g.comp f) i j
  left : d.comp g = i
  right : ∀ x : T →+* ℂ, label (x.comp d) = label (x.comp j)

lemma IsSwitch.injective (h : IsSwitch f g label i j d) (hb : Ardy B) :
    Injective d := by
  let m := h.sq.desc g (.id B) rfl
  have ml : m.comp i = g := h.sq.desc_left
  have mr : m.comp j = .id B := h.sq.desc_right
  have e : m.comp d = .id B := by
    apply hb.hom_ext
    intro x
    apply h.labels
    · rw [RingHom.comp_id,RingHom.comp_assoc,RingHom.comp_assoc,h.left,ml]
    · exact (h.right (x.comp m)).trans (by rw [RingHom.comp_assoc,mr])
  exact (show LeftInverse m d from DFunLike.congr_fun e).injective

lemma IsSwitch.compatible (h : IsSwitch f g label i j d)
    (x y : B →+* ℂ) (hc : (x.comp g).comp f = y.comp (g.comp f))
    (he : label x = label y) (b : B) (hb : d b = j b) :
    x b = y b := by
  let z := h.sq.desc _ _ hc
  have zl : z.comp i = x.comp g := h.sq.desc_left
  have zr : z.comp j = y := h.sq.desc_right
  have e : z.comp d = x :=
    h.labels _ _ (by rw [RingHom.comp_assoc,h.left,zl]) (by rw [h.right,zr,he])
  exact (DFunLike.congr_fun e.symm b).trans ((congrArg z hb).trans (DFunLike.congr_fun zr b))

lemma IsSwitch.coassoc (h : IsSwitch f g label i j d) (hu : Ardy U)
    (a b c : T →+* U)
    (hl : a.comp i = b.comp i)
    (hr : a.comp j = c.comp d)
    (hr' : b.comp j = c.comp j) :
    a.comp d = b.comp d := by
  apply hu.hom_ext
  intro x
  rw [← RingHom.comp_assoc, ← RingHom.comp_assoc d b x]
  apply h.labels
  · simp only [RingHom.comp_assoc,h.left,hl]
  · rw [h.right,h.right (x.comp b),RingHom.comp_assoc,RingHom.comp_assoc,
      hr,hr',← RingHom.comp_assoc]
    exact h.right _

section
variable [Algebra R S] [Algebra R B] [Algebra S B] [IsScalarTower R S B]
open Algebra.TensorProduct

private lemma tensor_coassoc (δ : B →ₐ[S] S ⊗[R] B)
    (h : IsSwitch (algebraMap R S) (algebraMap S B) label
      (algebraMap S (S ⊗[R] B)) includeRight.toRingHom δ.toRingHom)
    (hu : Ardy (S ⊗[R] (S ⊗[R] B))) :
    (map (.id R S) (δ.restrictScalars R)).comp (δ.restrictScalars R) =
    (map (.id R S) includeRight).comp (δ.restrictScalars R) := by
  apply AlgHom.coe_ringHom_injective
  refine h.coassoc hu
    (map (.id R S) (δ.restrictScalars R)).toRingHom
    (map (.id R S) includeRight).toRingHom
    includeRight.toRingHom ?_ ?_ ?_
  · exact congrArg AlgHom.toRingHom ((map_comp_includeLeft (.id R S)
      (δ.restrictScalars R)).trans (map_comp_includeLeft _ (includeRight (B := B))).symm)
  · exact congrArg AlgHom.toRingHom (map_comp_includeRight (.id R S) (δ.restrictScalars R))
  · exact congrArg AlgHom.toRingHom
      (map_comp_includeRight (.id R S) (includeRight : B →ₐ[R] S ⊗[R] B))

private lemma tensor_descend
    (hf : (algebraMap R S).Etale) (hb : Ardy B)
    (hl : Labels (algebraMap S B) label)
    (hs : Switches (algebraMap R S) (algebraMap S B) label) :
    ∃ A : Subalgebra R B, Algebra.IsPushout R S A B ∧
      ∀ x y : B →+* ℂ,
        x.comp ((algebraMap S B).comp (algebraMap R S)) =
          y.comp ((algebraMap S B).comp (algebraMap R S)) →
        label x = label y →
        x.comp (algebraMap A B) = y.comp (algebraMap A B) := by
  have sq := RingPushout.tensorProduct R S B
  have hu := (hb.of_etale (sq.etale_ET hf)).of_etale
    ((RingPushout.tensorProduct R S (S ⊗[R] B)).etale_ET hf)
  rw [IsScalarTower.algebraMap_eq R S B] at sq
  obtain ⟨δ,hδ,e⟩ := hs _ _ _ sq
  let d : B →ₐ[S] S ⊗[R] B := ⟨δ, DFunLike.congr_fun hδ⟩
  have h : IsSwitch _ _ _ _ _ d.toRingHom := ⟨hl,sq,hδ,e⟩
  have : Module.Flat R S := RingHom.flat_algebraMap_iff.mp hf.smooth_ET.flat
  refine ⟨(d.restrictScalars R).equalizer includeRight,
    ⟨isBaseChange_comodule d.toLinearMap (h.injective hb) ?_⟩,
    fun x y hc he => DFunLike.ext _ _ (fun b => h.compatible x y hc he _ b.2)⟩
  exact fun b => DFunLike.congr_fun (tensor_coassoc d h hu) b

end

lemma descend_labels (hf : f.Etale) (hb : Ardy B)
    (hl : Labels g label) (hs : Switches f g label) :
    ∃ (A : Type) (_ : CommRing A) (a : R →+* A) (b : A →+* B),
      RingPushout a f b g ∧
      ∀ x y : B →+* ℂ, x.comp (g.comp f) = y.comp (g.comp f) →
        label x = label y → x.comp b = y.comp b := by
  algebraize [f,g,g.comp f]
  obtain ⟨A,h,e⟩ := tensor_descend (R := R) (S := S) hf hb hl hs
  exact ⟨_,_,_,_,((RingPushout.iff_algebra R S A B).mpr h).flip,e⟩

end BSD.Plate.Retro

end OAI.NumberTheory.BirchSwinnertonDyer
