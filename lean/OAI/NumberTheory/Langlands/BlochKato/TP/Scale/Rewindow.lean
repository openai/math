module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Scale.Ball

/-!
# Rewindowing by change of coordinates
-/

open OAI.NumberTheory.Langlands.BlochKato

variable {epochIndex : Unit} [epoch : TP.Epoch epochIndex]

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Scale

variable {R V V' X X' : Type} [Ring R]
  [AddCommGroup V] [Module R V] [AddCommGroup V'] [Module R V']
  [AddCommGroup X] [Module R X] [AddCommGroup X'] [Module R X']

/-- Pull back a ball. -/
def Ball.pull (B : Ball R V) (e : V' ≃ₗ[R] V) : Ball R V' where
  hz := {
    toFun := fun d => e.symm.toLinearMap.comp ((B.hz d).comp e.toLinearMap)
    map_one' := by ext; simp
    map_mul' := by intros; ext; simp
    map_zero' := by ext; simp
    map_add' := by intros; ext; simp
  }
  b r := (B.b r).comap e.toLinearMap
  small := by
    intro r s c a v hr hs hc h hv
    change e (e.symm (B.hz a (e v))) ∈ B.b s
    rw [e.apply_symm_apply]
    exact B.small hr hs hc h hv
  reflect := by
    intro d hd r hr v h
    change e (e.symm (B.hz d (e v))) ∈ B.b _ at h
    rw [e.apply_symm_apply] at h
    exact B.reflect hd hr h
  cover := by
    intro d hd v
    obtain ⟨y,k⟩ := B.cover hd (e v)
    refine ⟨e.symm y, ?_⟩
    change e (v - e.symm (B.hz d (e (e.symm y)))) ∈ B.b _
    rwa [map_sub, e.apply_symm_apply, e.apply_symm_apply]

/-- Compatibility under equivalence. -/
structure Ball.Change (B' : Ball R V') (B : Ball R V) (e : V' ≃ₗ[R] V) : Prop where
  mem (r v) : v ∈ B'.b r ↔ e v ∈ B.b r
  hz (d v) : e (B'.hz d v) = B.hz d (e v)

lemma Ball.change_pull (B : Ball R V) (e : V' ≃ₗ[R] V) :
    (B.pull e).Change B e :=
  ⟨fun _ _ => Iff.rfl, fun _ _ => e.apply_symm_apply _⟩

namespace Window

variable {B' : Ball R V'} {B : Ball R V} {e : V' ≃ₗ[R] V}

/-- Pull back a window to any ball compatible by equivalence. -/
def change (W : Window B X) (c : B'.Change B e)
    (t : X' ≃ₗ[R] X) : Window B' X' where
  π := t.symm.toLinearMap.comp (W.π.comp (e.toLinearMap.restrict (fun _ => (c.mem ..).mp)))
  surj := by
    intro x
    obtain ⟨⟨v,hv⟩,f⟩ := W.surj (t x)
    obtain ⟨v,rfl⟩ := e.surjective v
    exact ⟨⟨v,(c.mem ..).mpr hv⟩, (congrArg t.symm f).trans (t.symm_apply_apply _)⟩
  eq_zero v := by
    change t.symm (W.π ⟨e v, _⟩) = 0 ↔ _
    rw [EmbeddingLike.map_eq_zero_iff, W.eq_zero]
    exact (c.mem _ _).symm

lemma change_π (W : Window B X) (c : B'.Change B e)
    (t : X' ≃ₗ[R] X) (v) :
    t ((W.change c t).π v) = W.π ⟨e v,(c.mem ..).mp v.2⟩ :=
  t.apply_symm_apply _

lemma change_rep (W : Window B X) (c : B'.Change B e)
    (t : X' ≃ₗ[R] X) {d v x} :
    (W.change c t).Rep d v x ↔ W.Rep d (e v) (t x) := by
  constructor
  · rintro ⟨y,rfl,h⟩
    rw [W.change_π]
    rw [c.mem, map_sub, c.hz] at h
    exact ⟨_,rfl,h⟩
  · rintro ⟨⟨y,hy⟩,f,k⟩
    obtain ⟨y,rfl⟩ := e.surjective y
    refine ⟨⟨y, (c.mem ..).mpr hy⟩, t.injective ((change_π ..).trans f), ?_⟩
    rw [c.mem, map_sub, c.hz]
    exact k

end Window
end OAI.NumberTheory.Langlands.BlochKato.TP.Scale
