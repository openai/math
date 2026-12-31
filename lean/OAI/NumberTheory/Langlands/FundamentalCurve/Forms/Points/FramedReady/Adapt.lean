module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Forms.FrameSurj
public import OAI.NumberTheory.Langlands.FramePull

/-!
# Transporting frame APIs
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Forms.Points

open CategoryTheory ED

variable [Division] [Division.Laws] {k : Type} [Field k] [Algebra K0 k]

/-- Availability of the frame API for the points model with the current scalar algebra. -/
def FramedReady (P : Points k) : Prop :=
  letI := P
  ∃ _ : FramesAPI k, FramePull k ∧ FrameSurj k

theorem FramedReady.relabel (Q : Points k) [P : Points k] (h : P.FramedReady)
    (f : ∀ R, Phi R →ₗ[ℚ] Q.obj R)
    (sur : ∀ R, Function.Surjective (f R))
    (nat : ∀ {R S} (g : R ⟶ S) (x), f S (Phi.map g x) = Q.map g (f R x))
    (co : ∀ {R x u}, P.coord P.theta (𝟙 R) x u → Q.coord Q.theta (𝟙 R) (f R x) u)
    (rot : ∀ {R} x, f R (Phi.i x) = Q.i (f R x)) :
    Q.FramedReady := by
  obtain ⟨fr, pl, sj⟩ := h
  let fq : @FramesAPI _ k _ _ Q := by
    refine @FramesAPI.mk _ k _ _ Q (fun p => (f _).comp p.phi) ?_ ?_ ?_ ?_
    · intros
      rw [LinearMap.comp_apply, Framed.phi_I, rot]
      rfl
    · intros
      exact co (Framed.phi_coord ..)
    · intros
      rw [LinearMap.comp_apply, Framed.phi_map, nat]
      rfl
    · intro _ _ _ _ _ _ _ _ _ _ h x y
      rw [LinearMap.comp_apply, h.phi, map_add]
      rfl
  refine ⟨fq, @FramePull.mk _ _ k _ _ Q fq ?_, @FrameSurj.mk k _ _ _ Q fq ?_⟩
  · intro _ _ _ _ _ _ _ p T x
    exact congrArg (f _) (p.phi_pull T x)
  · intro R hr hs x
    obtain ⟨y, rfl⟩ := sur R x
    obtain ⟨p, rfl⟩ := Phi.exists_frame hr hs y
    exact ⟨p, rfl⟩

end OAI.NumberTheory.Langlands.FundamentalCurve.Forms.Points
