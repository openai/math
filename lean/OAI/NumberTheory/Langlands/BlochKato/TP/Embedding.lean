module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Sharp

/-!
# Changing ambient along an embedding
-/

@[expose] public section

namespace OAI.NumberTheory.Langlands.BlochKato.TP

open Function

namespace Catalog

variable {D P : Type*} [AddCommGroup P]
variable {E : Point} {A B : Type} [AddCommGroup A] [Module E.R A] [AddCommGroup B] [Module E.R B]
variable (f : A →ₗ[E.R] B) (hf : Injective f)

include hf

lemma map_z_of_embedding (c : Catalog D P) (W : (Bool → P) → Submodule E.R A)
    (d : D) (p : Bool → P) :
    (c.z W d p).map f = c.z (fun q => (W q).map f) d p := by
  let U := c.z (fun q => (W q).map f) d p
  have ub : U ≤ LinearMap.range f := (c.z_le ..).trans (by rintro _ ⟨x, _, rfl⟩; exact ⟨x, rfl⟩)
  have back : U.comap f = c.z W d p := by
    unfold U z
    simp only [← Submodule.map_sup, Submodule.comap_inf, Submodule.comap_iInf,
      Submodule.comap_map_eq_of_injective hf]
  rw [← back, Submodule.map_comap_eq]
  exact inf_of_le_right ub

lemma sharp_of_embedding [Preorder P] (c : Catalog D P) (W : (Bool → P) → Submodule E.R A) (r : ℝ)
    (h : let U := fun q => (W q).map f
         c.Sharp U (c.z U) (fun M => (E.length M).toReal) r) :
    c.Sharp W (c.z W) (fun M => (E.length M).toReal) r := by
  have wt (d p) :
      E.length ↥(c.z W d p) = E.length ↥(c.z (fun q => (W q).map f) d p) := by
    rw [← map_z_of_embedding f hf]
    exact E.length_equiv (Submodule.equivMapOfInjective f hf _)
  constructor
  · intro d p q hd le
    apply Submodule.map_injective_of_injective hf
    rw [Submodule.map_inf f hf, map_z_of_embedding f hf, map_z_of_embedding f hf]
    exact h.pull hd le
  · intros
    rw [wt]
    apply h.lower <;> assumption
  · intros
    rw [wt]
    apply h.upper <;> assumption
  · intros
    rw [wt]
    apply h.high <;> assumption
  · intro X Y Z r p a b s e t u
    rw [← Submodule.map_le_map_iff_of_injective hf, Submodule.map_sup]
    simp only [map_z_of_embedding f hf]
    exact h.guard a b s e t u

end Catalog

namespace Studio.Rectangular

variable {K : Type} [Group K] [TopologicalSpace K] [IsTopologicalGroup K] [CompactSpace K]
  [MeasurableSpace K] [BorelSpace K]
  {c : Catalog (Profile K) (Pole K)} {E : Point} {X Y : Rectangular K E}

lemma ok_of_embedding (f : X.A →ₗ[E.R] Y.A) (hf : Injective f)
    (hm : ∀ d, (X.W d).map f = Y.W d) (wt : X.t = Y.t) (h : Y.OK c) :
    X.OK c := by
  let e (d) := (Submodule.equivMapOfInjective f hf (X.W d)).trans (LinearEquiv.ofEq _ _ (hm d))
  have w (d) : X.weight d = Y.weight d := by rw [weight, weight, wt]
  refine ⟨⟨?_, ?_, ?_, ?_⟩, h.width, ?_⟩
  · have := h.clear
    exact RR.clear_of_injective f hf
  · intro d k
    apply Submodule.map_injective_of_injective hf
    rw [Submodule.map_inf f hf, hm, hm, hm, h.inf]
  · intro d
    exact (h.stone d).of_bijective (E.equivar_linearMap (e d).toLinearMap) (e d).bijective
  · intro d
    rw [E.length_equiv (e d), h.length, w]
  · intro i j ne d
    rw [w]
    intro a b
    apply Catalog.sharp_of_embedding f hf
    dsimp only
    have eq : (fun q => (X.plane i j d q).map f) = Y.plane i j d := funext fun _ => hm _
    rw [eq]
    exact h.sharp ne d a b

end Studio.Rectangular
end OAI.NumberTheory.Langlands.BlochKato.TP
