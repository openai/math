module

public import OAI.AlgebraicGeometry.ZilberPink.FlagGeneration.FlagRealization.TensorBounds

/-!
# Tangent data for filtration jumps
-/

@[expose] public section

noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink.FlagGeneration.FlagRealization

open Matrix
open scoped PowerSeries LaurentSeries Kronecker
open OAI.NumberTheory.Transcendence Groups PeriodBounds MarkedSystems FormalFlags

open Period Availability Nonstandard Transport

def atTangent (X : SystemData) (x : X.X.H.Mark) (j : EmbeddingReturn X.X.H) (v : X.i → ℂ) : TangentData X.X.n :=
  ⟨j.shot X.X.V, X.X.grade, X.X.weight, X.X.ω.atVec (X.X.place x) v⟩

/-- Native projection, for passing to a component system. -/
structure Branch (X Y : SystemData) where
  cut : Y.i → X.i
  send : X.X.H.Mark → Y.X.H.Mark
  jump : EmbeddingReturn X.X.H → EmbeddingReturn Y.X.H
  fields : Y.X.H.E ≤ X.X.H.E
  pos (x) : X.X.place x ∘ cut = Y.X.place (send x)
  here (x) : X.X.Here x → Y.X.Here (send x)
  spec (j) : (jump j).x = send j.x ∧ (jump j).y = send j.y ∧ (jump j).φ = j.φ

lemma Branch.norm {X Y : SystemData} (b : Branch X Y) (j : EmbeddingReturn X.X.H) :
    Real.log (2 + ‖Y.X.place (b.jump j).y‖) ≤ Real.log (2 + ‖X.X.place j.y‖) := by
  rw [(b.spec j).2.1, ← b.pos]
  apply Real.log_le_log (by positivity)
  exact add_le_add le_rfl ((pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr fun r =>
    norm_le_pi_norm (X.X.place j.y) (b.cut r))

section
variable [M : World] [Arith M]

structure JumpContext (S : Scale) (X : InternalSystem) where
  x : Head X
  j : S.Pick → Jump X
  v : Turn S → X.Place
  stage : Stage S X x j
  tempo (D) : DirectionData S.K.subtype X D (tplace X x) (v D)

namespace JumpContext

variable {S : Scale} {X Y : InternalSystem} (g : JumpContext S X)

def low : Set S.Pick := {p | LowJump X S.k (g.j p)}

abbrev root : TangentFamily S X.rank :=
  fun p D => ✧(atTangent X ⬡(g.x) ⬡(g.j p) ⬡(g.v D))

structure Child (b : ★(Branch X Y)) (h : JumpContext S Y) : Prop where
  low : g.low ⊆ h.low
  move (p) (D) :
    ☆(⬡(h.x) = b.send ⬡(g.x) ∧
      ⬡(h.j p) = b.jump ⬡(g.j p) ∧
      ⬡(h.v D) = ⬡(g.v D) ∘ b.cut)

end JumpContext
end

private lemma move_tempo : ∀ᵂ M, ∀ {S : Scale} {X Y : InternalSystem} (g : JumpContext S X) (b : ★(Branch X Y))
    (D : Turn S),
    DirectionData S.K.subtype Y D (tplace Y ✧(b.send ⬡(g.x))) ✧(⬡(g.v D) ∘ b.cut) := by
  eventually M =>
  intro S X Y g b D r
  obtain ⟨s,e⟩ : ∃ s : ★X.i, ☆(s = b.cut r) := by transfer; exact ⟨_,rfl⟩
  obtain ⟨z,x,v⟩ := g.tempo D s
  refine ⟨z,?_,?_⟩
  · rw [← x]; transfer [e]; rw [e,← b.pos]; rfl
  · rw [← v]; transfer [e]; rw [e]; rfl

lemma child : ∀ᵂ M, ∀ {S : Scale} {X Y : InternalSystem} (g : JumpContext S X) (b : ★(Branch X Y)),
    ∃ h, g.Child b h := by
  eventually M =>
  intro S X Y g b
  refine ⟨⟨_,fun p => ✧(b.jump ⬡(g.j p)),_,?_,‡move_tempo g b⟩,?_,?_⟩
  · refine ⟨g.stage.good,g.stage.closed,g.stage.trdeg,?_,?_,?_⟩
    · intro r
      obtain ⟨z,e,-⟩ := ‡move_tempo g b 0 r
      exact ⟨z,e.symm⟩
    · have h := g.stage.overE
      unfold Scale.Over at *
      transfer [h, show b = b from rfl]
      exact ⟨b.fields.trans h.1, fun i p x => h.2 i p ⟨x,b.fields x.property⟩⟩
    · intro p
      have h := g.stage.jump p
      unfold RightJump at *
      transfer [h]
      rw [(b.spec _).1,(b.spec _).2.1,(b.spec _).2.2,h.1]
      exact ⟨rfl,h.2.1,b.here _ h.2.2⟩
  · intro p hp
    change Subpower S.k _ at hp ⊢
    apply hp.of_le
    transfer
    exact b.norm _
  · intros; transfer; exact ⟨rfl,rfl,rfl⟩

end OAI.AlgebraicGeometry.ZilberPink.FlagGeneration.FlagRealization
