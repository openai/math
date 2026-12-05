module

public import OAI.DifferentialTopology.Handles.Pushout

namespace OAI

@[expose] public section

/-! Finite batches of pieces. -/

open Set Function Filter Topology TopologicalSpace
set_option autoImplicit false
noncomputable section
namespace DifferentialTopology.Handles

variable {I : Type} {A B U V : I → Type}
 [∀ i, TopologicalSpace (A i)]
 [∀ i, TopologicalSpace (B i)]
 [∀ i, TopologicalSpace (U i)]
 [∀ i, TopologicalSpace (V i)]

abbrev sigmaMap (f : ∀ i, A i → B i) : Sigma A → Sigma B :=
  Sigma.map id f

variable {f : ∀ i, A i → B i}

lemma ContinuousInjection.sigmaMap (p : ∀ i, ContinuousInjection (f i)) : ContinuousInjection
    (sigmaMap f) := by
  refine ⟨continuous_sigma fun i => continuous_sigmaMk.comp (p i).continuous, ?_⟩
  rintro ⟨i, x⟩ ⟨j, y⟩ h
  obtain rfl : i = j := congr_arg Sigma.fst h
  exact congr_arg _ ((p i).injective (sigma_mk_injective h))

lemma continuousInjection_sigma (A : I → Type) [∀ i, TopologicalSpace (A i)] (i : I) :
    ContinuousInjection (Sigma.mk i : A i → Sigma A) :=
  ⟨continuous_sigmaMk, sigma_mk_injective⟩

variable {g : ∀ i, A i → U i} {x : ∀ i, B i → V i} {y : ∀ i, U i → V i}

omit [∀ i, TopologicalSpace (A i)] in
lemma GluedEmbeddings.sigmaMap (p : ∀ i, GluedEmbeddings (f i) (g i) (x i) (y i)) :
    GluedEmbeddings (sigmaMap f) (sigmaMap g) (sigmaMap x) (sigmaMap y) := by
  refine ⟨ContinuousInjection.sigmaMap fun i => (p i).leftInjection, ContinuousInjection.sigmaMap fun i => (p i).rightInjection,?_⟩
  rintro ⟨i, u⟩ ⟨j, v⟩
  constructor
  · intro e
    obtain rfl : i = j := congr_arg Sigma.fst e
    obtain ⟨a, rfl, rfl⟩ := ((p i).intersection _ _).mp (sigma_mk_injective e)
    exact ⟨⟨i, a⟩, rfl, rfl⟩
  rintro ⟨⟨k, t⟩, l, r⟩
  rw [← l,← r]
  exact congr_arg (Sigma.mk k) ((p k).eqn t)

lemma CompactPushout.sigmaMap (p : ∀ i, CompactPushout (f i) (g i) (x i) (y i)) :
    CompactPushout (sigmaMap f) (sigmaMap g) (sigmaMap x) (sigmaMap y) := by
  refine ⟨GluedEmbeddings.sigmaMap fun i => (p i).toGluedEmbeddings,
    ContinuousInjection.sigmaMap fun i => (p i).leftInterface, ContinuousInjection.sigmaMap fun i => (p i).rightInterface,?_⟩
  rintro ⟨i, t⟩
  rcases (p i).cover t with ⟨u, rfl⟩|⟨v, rfl⟩
  · exact .inl ⟨⟨i, u⟩, rfl⟩
  · exact .inr ⟨⟨i, v⟩, rfl⟩

/-- Homeomorphic relabeling in batch, with no reindexing. -/
def sigmaHomeomorph (e : ∀ i, A i ≃ₜ B i) : Sigma A ≃ₜ Sigma B where
  toEquiv := Equiv.sigmaCongrRight fun i => (e i).toEquiv
  continuous_toFun := continuous_sigma fun i => continuous_sigmaMk.comp (e i).continuous
  continuous_invFun := continuous_sigma fun i => continuous_sigmaMk.comp (e i).symm.continuous

@[simp] lemma sigmaHomeomorph_apply (e : ∀ i, A i ≃ₜ B i) (i) (x : A i) :
    sigmaHomeomorph e ⟨i, x⟩ = ⟨i, e i x⟩ := rfl

variable {J : Type} {D : J → Type}
 [∀ i, TopologicalSpace (D i)]

variable [∀ i, CompactSpace (A i)] [Finite I] [∀ j, T2Space (D j)]

def gluedHomeomorph (e : I ≃ J) (f : ∀ i, A i ≃ₜ D (e i)) : Sigma A ≃ₜ Sigma D :=
  Continuous.homeoOfEquivCompactToT2
    (f := Equiv.sigmaCongr e (fun i => (f i).toEquiv))
    (continuous_sigma fun i => continuous_sigmaMk.comp (f i).continuous)

@[simp] lemma gluedHomeomorph_apply (e : I ≃ J) (f : ∀ i, A i ≃ₜ D (e i)) (i) (x : A i) :
    gluedHomeomorph e f ⟨i, x⟩ = ⟨e i, f i x⟩ := rfl

end DifferentialTopology.Handles

end

end

end OAI
