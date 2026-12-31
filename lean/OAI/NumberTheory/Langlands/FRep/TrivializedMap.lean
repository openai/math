module

public import OAI.NumberTheory.Langlands.FRep.Trivialized
public import OAI.NumberTheory.Langlands.FRep.SelmerMap

/-!
# Functoriality of the classes trivialized by periods
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.FRep

variable {k E G H : Type} [Field k] [Field E] [Algebra k E] [Group G] [Group H]
    [TopologicalSpace E] [TopologicalSpace G] [TopologicalSpace H] [IsTopologicalRing E]
    {X : FRep E G} {A B : Type} [AddCommGroup A] [Module k A] [AddCommGroup B] [Module k B]
    {σ : Representation k G A} {a : A}

/-- Simultaneous group restriction and change of coefficients and periods. -/
lemma mapH1_mem_trivialized {Y : FRep E H} {τ : Representation k H B} {b : B}
    {c : X.H1} (hc : c ∈ X.trivialized σ a)
    (i : H →* G) (hi : Continuous i) (f : (X.comp i).Hom Y)
    (e : A →ₗ[k] B) (he : ∀ g x, e (σ (i g) x) = τ g (e x)) (hab : e a = b) :
    mapH1 i hi f c ∈ Y.trivialized τ b := by
  obtain ⟨d, ⟨x, hx⟩, rfl⟩ := hc
  refine ⟨mapZ1 i hi f d, ⟨PT.map f.toLinearMap e x, fun g => ?_⟩, rfl⟩
  have commute : ∀ z, PT.map f.toLinearMap e (X.diag σ (i g) z) =
      Y.diag τ g (PT.map f.toLinearMap e z) := by
    intro z
    induction z using PT.induction_on with
    | zero => simp
    | add _ _ ih ih' => simp only [map_add, ih, ih']
    | tmul y s =>
      have hf : f.toLinearMap (X.ρ (i g) y) = Y.ρ g (f.toLinearMap y) :=
        f.isIntertwining _ _ g y
      rw [diag_tmul, PT.map_tmul, PT.map_tmul, diag_tmul, he, hf]
  rw [← commute, ← map_sub, ← hx, PT.map_tmul, hab]
  rfl

lemma resH1_mem_trivialized {c : X.H1} (hc : c ∈ X.trivialized σ a)
    (i : H →* G) (hi : Continuous i) :
    X.resH1 i hi c ∈ (X.comp i).trivialized (σ.comp i) a :=
  mapH1_mem_trivialized hc i hi (.id _) LinearMap.id (fun _ _ => rfl) rfl

lemma Hom.pushH1_mem_trivialized {Y : FRep E G} (f : X.Hom Y)
    {c : X.H1} (hc : c ∈ X.trivialized σ a) :
    f.pushH1 c ∈ Y.trivialized σ a :=
  mapH1_mem_trivialized hc (.id G) continuous_id f LinearMap.id (fun _ _ => rfl) rfl

lemma trivialized_le {τ : Representation k G B} {b : B}
    (e : A →ₗ[k] B) (he : ∀ g x, e (σ g x) = τ g (e x)) (hab : e a = b) :
    X.trivialized σ a ≤ X.trivialized τ b := by
  intro c hc
  induction c using H1.inductionOn with
  | mk d =>
    exact mapH1_mem_trivialized (Y := X) hc (.id G) continuous_id (.id _) e he hab

end OAI.NumberTheory.Langlands.FRep
