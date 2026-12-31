module

public import OAI.NumberTheory.Langlands.FundamentalCurve.ContactBox.Inlay
public import OAI.NumberTheory.Langlands.FundamentalCurve.ContactBox.Shoot.Realized.Negative
public import OAI.NumberTheory.Langlands.FundamentalCurve.ContactBox.Viewer.Action

/-!
# Preservation of slit measurements under supplementation
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.ContactBox.Shoot.Realized

open scoped Ac

open ArithmeticIntersections Arith Tower.Level
open scoped NNReal

variable [Backdrop] {B : Base} [B.Valid] {T : Tower B} [T.Valid] {L : T.Level}
    (m : Shoot L)

variable {m} {I : Type} [Fintype I] {e : ℕ → I → Sector m.μ} {U : UFrame ℕ} {E : Engine m.site}
    (r : m.Realized e U E)
    {C : Type} [Fintype C] (w : Shape I) (v : Magazine C)
    [U.CI]

variable {T₁ T₂ : Tray L.K I} (g : T₁.Route T₂ (.refl _) 1)

section

variable [L.unary.Independent]

def escalator :
    ((r.boxes T₁).rack w).Escalator ((r.boxes T₂).rack w) g :=
  { (r.screen w _).annex (r.screen w _)
      (fun n => Reel.annex m.valid (e n) w T₁.v T₂.v _ g.cartridge) with }

lemma escalator_ray {i j : I} (ne : i ≠ j) (F) :
    (r.escalator w g).map ((r.boxes T₁).ray w ne F) =
      (r.boxes T₂).ray w ne F := by
  let p := (r.screen w _).raise (r.screen w _)
    (fun n => Reel.annex m.valid (e n) w T₁.v T₂.v _ g.cartridge)
  change p.lift ((r.screen w T₁.v).cls (fun _ => m.blaze _ ne F)) =
    (r.screen w T₂.v).cls (fun _ => m.blaze _ ne F)
  rw [Roll.Lift.lift_cls]
  exact congrArg _ (funext fun n => m.annex_blaze (e n) w T₁.v T₂.v _ g.cartridge ne F)

end

/-- Slit experiments supplement without loss, e.g. to include a catalog. -/
theorem montage {ι κ : Type} {P : UFrame ι} {Q : UFrame κ} [P.CI] [Q.CI]
    {A : ι → Tray L.K I} {D : κ → Tray L.K I} (s : Supplement P A Q D) :
    Nonempty ((r.viewer P A).Montage (r.viewer Q D) s w) := by
  have := independent (L := L)
  exact ⟨Viewer.montage _ _ _ _ (fun n => r.escalator w (s.link n))
    (fun n => r.escalator_ray w (s.link n))⟩

/-- Products in the actual enlarged film, no catalog required. -/
theorem laws {ι : Type} (P : UFrame ι) [P.CI]
    (A : ι → Tray L.K I) :
    (r.viewer P A).Laws w := by
  obtain ⟨κ,Q,D,q,⟨s⟩,⟨c⟩⟩ := Supplement.enlarge P A
  obtain ⟨z⟩ := r.montage w s
  exact z.laws (Viewer.catalog_laws c)

end OAI.NumberTheory.Langlands.FundamentalCurve.ContactBox.Shoot.Realized
