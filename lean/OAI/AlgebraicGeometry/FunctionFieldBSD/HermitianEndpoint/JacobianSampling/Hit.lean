module

public import OAI.AlgebraicGeometry.FunctionFieldBSD.HermitianEndpoint.JacobianSampling.Iter

/-!
# Isomorphism at marks
-/

@[expose] public section
noncomputable section

open _root_.AlgebraicGeometry CategoryTheory OAI.NumberTheory.Transcendence Function

namespace OAI.AlgebraicGeometry.FunctionFieldBSD.Endpoint

open ModSh

variable {ι : Type*} {X Y : Scheme.{0}}

def Hit (b : ι → X) (M N : X.Mod) : Prop :=
  ∃ f : M.Hom N, ∀ i, Bijective (f (b i))

variable {b : ι → X} {M N P : X.Mod}

namespace Hit

lemma equiv (e : M.Equiv N) : Hit b M N :=
  ⟨e.toHom, fun _ ↦ (e _).bijective⟩

lemma refl (M : X.Mod) : Hit b M M := equiv (.refl _)

lemma trans (h : Hit b M N) (k : Hit b N P) : Hit b M P := by
  obtain ⟨f, hf⟩ := h
  obtain ⟨g, hg⟩ := k
  exact ⟨g.comp f, fun i ↦ (hg i).comp (hf i)⟩

lemma tensor {Q : X.Mod} (h : Hit b M P) (k : Hit b N Q) :
    Hit b (M.tensor N) (P.tensor Q) := by
  obtain ⟨f, hf⟩ := h
  obtain ⟨g, hg⟩ := k
  exact ⟨f.tensor g, fun i ↦ TensorProduct.map_bijective (hf i) (hg i)⟩

lemma dual (h : Hit b M N) (hm : M.FP) (hn : N.FP) : Hit b N.dual M.dual := by
  obtain ⟨f, hf⟩ := h
  rw [dual_eq hn, dual_eq hm]
  refine ⟨hm.precomp hn _ f, fun i ↦ ?_⟩
  let e := LinearEquiv.ofBijective _ (hf i)
  exact (LinearEquiv.arrowCongr e.symm (.refl _ _)).bijective

lemma pb (h : Hit b M N) (f : Y ⟶ X) {c : ι → Y} (hc : ∀ i, f (c i) = b i) :
    Hit c (M.pb f) (N.pb f) := by
  obtain ⟨u, hu⟩ := h
  refine ⟨u.pb f, fun i ↦ ?_⟩
  have e := (IsBC.iff_bijective_id (u (f (c i)))).mpr (by rw [hc]; exact hu i)
  exact ((M.isBC_unit f (c i)).iff_lift_bijective _).mp
    ((N.isBC_unit f (c i)).comp e)

end Hit

/-- N tracks n copies of M. -/
def Tracks (b : ι → X) (M : X.Mod) (n : ℕ) (N : X.Mod) : Prop :=
  ∃ P, IterExt M n P ∧ Hit b P N

namespace Tracks

variable {n : ℕ}

lemma refl (M : X.Mod) : Tracks b M 1 M := ⟨_, .refl M, .refl M⟩

lemma layer (h : Tracks b M n N) (e : M.Equiv P) :
    Tracks b P n N := by
  obtain ⟨_, i, a⟩ := h
  exact ⟨_, i.equiv_layer e, a⟩

lemma tensor {m : ℕ} {Q : X.Mod} (h : Tracks b M n P) (k : Tracks b N m Q)
    (hm : M.VB) (hn : N.VB) :
    Tracks b (M.tensor N) (n*m) (P.tensor Q) := by
  obtain ⟨_, i, a⟩ := h
  obtain ⟨_, j, c⟩ := k
  exact ⟨_, i.tensor j hm hn, a.tensor c⟩

lemma pb (h : Tracks b M n N) (hm : M.VB) (f : Y ⟶ X)
    {c : ι → Y} (hc : ∀ i, f (c i) = b i) :
    Tracks c (M.pb f) n (N.pb f) := by
  obtain ⟨_, i, a⟩ := h
  exact ⟨_, i.pb hm f, a.pb f hc⟩

end Tracks
end OAI.AlgebraicGeometry.FunctionFieldBSD.Endpoint
