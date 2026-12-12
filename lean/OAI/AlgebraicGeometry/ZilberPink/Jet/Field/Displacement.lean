module

public import OAI.AlgebraicGeometry.ZilberPink.Jet.Field.Transverse

/-!
# Transversality survives field motion
-/

@[expose] public section
noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink.Jet

open OAI.NumberTheory.Transcendence Groups PeriodBounds MarkedSystems FormalFlags
open Grid
open Nonstandard Period Matrix
open scoped Matrix.Norms.Elementwise
namespace FieldMotion
open Availability IntermediateField

section
variable [M : World] [Arith M]
abbrev MetricFlow (u : ★ ℝ) := ★ ℂ ≃ₐ[ReturnEstimates.tinyField u] ★ ℂ

def Paired {u} (σ : MetricFlow u) (X : InternalSystem) (x y : X.Place) : Prop :=
  ∀ z w : ★ ℂ, ☆(∃ a, x a = z ∧ y a = w) → σ z = w

lemma anchored {u} (σ : MetricFlow u) {z : ★ ℂ} (hz : z ∈ ReturnEstimates.tinyField u) :
    σ z = z :=
  σ.commutes ⟨z,hz⟩

end

lemma Paired.tensorSystem : ∀ᵂ M, ∀ {u} {σ : MetricFlow u} {X : InternalSystem} {x y},
    Paired σ X x y → ∀ e, Paired σ (X.tensorSystem e) ✧x ✧y := by
  eventually M =>
  intro _ _ _ _ _ h e z w p
  apply h
  transfer [p]
  exact p

lemma Paired.entryMatrix : ∀ᵂ M, ∀ {u} {σ : MetricFlow u} {X : InternalSystem} {x y},
    LimitedSize X → Paired σ X x y →
    ∀ a, (X.entryMatrix x a).map σ = X.entryMatrix y a := by
  eventually M =>
  intro u σ X x y lim h a
  ext r c
  rw [Matrix.map_apply]
  have entryMatrix (z) : X.entryMatrix z a r c = (X.entryPoly a r c).eval ✧z := by
    unfold InternalSystem.entryMatrix
    rw [Matrix.of_apply]
    transfer; rfl
  rw [entryMatrix,entryMatrix]
  refine ‡ReturnEstimates.mv_map_eval ?_ σ.toAlgHom.toRingHom (fun j => h _ _ ?_)
    (‡degree_entryPoly lim a r c) (fun d => anchored σ (‡ballast lim u (.inl ?_)))
  · refine (‡LimitedSize.index lim).of_le ?_
    transfer; exact le_rfl
  · transfer; exact ⟨j,rfl,rfl⟩
  · rw [InternalSystem.formCoeffs,Set.mem_ofPred]
    transfer; exact ⟨_,_,_,_,rfl⟩

lemma Paired.place : ∀ᵂ M, ∀ {u} {σ : MetricFlow u}
    {X : InternalSystem} {x y} {F : CField} {K : Subfield (★ ℂ)}
    {f : F →+* K}, (∀ z : F, (f z : ★ ℂ) = σ z) →
    Paired σ X x y → PlaceIn (inc F) X x → PlaceIn K.subtype X y := by
  eventually M =>
  intro u σ X x y F K f comm h place a
  obtain ⟨z,r⟩ := place a
  refine ⟨f z, ((comm z).trans (congrArg σ r)).trans (h _ _ ?_)⟩
  transfer; exact ⟨a,rfl,rfl⟩

/-- Motion respects evaluation of connection coefficients, so can
pass transversality to the moved flag via explicit covariant forms. -/
lemma glide : ∀ᵂ M, ∀ {u} {σ : MetricFlow u}
    {X : InternalSystem} {x y} {F : CField} {K : Subfield (★ ℂ)},
    LimitedSize X → FormIn (inc F) X →
    PlaceIn (inc F) X x → Paired σ X x y →
    ∀ (f : F →+* K), (∀ z : F, (f z : ★ ℂ) = σ z) →
    ∀ [Finite X.rank.E] {S : ModuleFlag F X.rank.E}, Antitone S →
    (∀ A, BaseConnection (inc F) X x A → ∀ D, S.Griff (covK A D)) →
    ∀ B, BaseConnection K.subtype X y B → ∀ D, (S.vecScale f).Griff (covK B D) := by
  eventually M =>
  intro u σ X x y F K lim form pl h f comm _ S anti g B b D
  have := ‡finite_index lim
  have a (i) : X.point x i ∈ Set.range (inc F) := by
    apply ‡PlaceIn.range pl
    unfold InternalSystem.point
    transfer; exact ⟨i,rfl⟩
  choose v ev using a
  choose ω eω using ‡entryMatrix_range lim form pl
  let W i := Matrix.of (ω i)
  have a0 : BaseConnection (inc F) X x (withForm v W) := by
    apply (‡baseConnection_iff_concordant pl _).mpr
    rw [InternalSystem.connectionAt,
      ← show inc F ∘ v = X.point x from funext ev,
      ← show (fun i => (W i).map (inc F)) = X.entryMatrix x from
        funext fun i => Matrix.ext (eω i)]
    exact concordant_withForm _ _ _
  suffices eq : B = withForm (f ∘ v) (fun i => (W i).map f) by
    rw [eq]
    exact float_form f v W S anti (g _ a0) D
  have pk := ‡Paired.place comm h pl
  apply ((‡baseConnection_iff_concordant pk B).mp b).unique
  have yv : K.subtype ∘ (f ∘ v) = X.point y := by
    funext i
    refine ((comm _).trans (congrArg σ (ev i))).trans (h _ _ ?_)
    unfold InternalSystem.point
    transfer; exact ⟨i,rfl,rfl⟩
  have yw : (fun i => ((W i).map f).map K.subtype) = X.entryMatrix y := by
    ext i r c
    rw [← ‡Paired.entryMatrix lim h]
    exact (comm _).trans (congrArg σ (eω i r c))
  rw [InternalSystem.connectionAt, ← yv, ← yw]
  exact concordant_withForm _ _ _

lemma glide_voice : ∀ᵂ M, ∀ {X : InternalSystem}, LimitedSize X → ☆(X.X.Good) →
    ∀ {F : CField} {x}, FormIn (inc F) X → PlaceIn (inc F) X x →
    ∀ {e} [Finite (IxOf X e)] {S : ModuleFlag F (IxOf X e)}, FinStock e →
    Antitone S → (∀ A, TensorConnection (inc F) X e x A → ∀ D, S.Griff (covK A D)) →
    ∀ {u} {σ : MetricFlow u} {y}, Paired σ X x y →
    ∀ {K : Subfield (★ ℂ)} (f : F →+* K), (∀ z : F, (f z : ★ ℂ) = σ z) →
    ∀ B, TensorConnection K.subtype X e y B → ∀ D, (S.vecScale f).Griff (covK B D) := by
  eventually M =>
  intro X lim good F x form pl e _ S se anti g u σ y h K f comm B b
  exact ‡glide (‡limitedSize_voice lim good e se)
    (‡FormIn.tensorSystem form se) (‡PlaceIn.tensorSystem pl e) (‡Paired.tensorSystem h e)
    f comm anti (fun A a => g A ((‡tensorConnection_iff_baseConnection _ X e x A).mpr a))
    B ((‡tensorConnection_iff_baseConnection _ X e y B).mp b)

end FieldMotion
end OAI.AlgebraicGeometry.ZilberPink.Jet
