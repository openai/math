module

public import OAI.NumberTheory.Langlands.MovesBasic
import OAI.NumberTheory.Langlands.Digit.RowAPI
import OAI.NumberTheory.Langlands.Study.StudyWittModule

/-! # Row and generator presentations via analytic graphs -/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.Langlands.Digit

open Set BLine Real

variable {p : ℕ} [Fact p.Prime]
local notation "K" => Tilt p (Cp p)
local notation "A" => AinfC p
variable {D E : Type} [AddCommGroup D] [AddCommGroup E]
variable {S : Study (Tilt p (Cp p))} {V : Set (BLine (Tilt p (Cp p)))}
variable {h k : ℝ}

variable (X : DShell p D) (Y : DShell p E)
variable (m : ℝ → Tilt p (Cp p) → DA p D →ₗ[AinfC p] DA p E)

private theorem isoOn_shear (hs : StepOn m (slit p))
    (hr : ∀ u ∈ slit p, ∀ x, S.MRegOn V (fun z => m u z x)) :
    IsoOn S V (fun u z => shearEquiv (m u z)) where
  step := hs.map fun f z => shearEquiv (f z)
  reg u hu x := (Study.mRegOn_const x).sub
    ((hr u hu (DA.map p (AddMonoidHom.fst D E) x)).map (DA.map p (AddMonoidHom.inr D E)))

variable [ShellAPI] [Finite D] [Finite E] [PPower p D] [PPower p E]
variable (hX : IsShell X) (hY : IsShell Y)
variable (hs : StepOn m (slit p)) (hr : ∀ u ∈ slit p, ∀ x, S.MRegOn V (fun z => m u z x))
include hX hY hs hr

theorem ShowsOn.rows {U : K → DShell p D}
    (hbX : BetweenOn h k X (-logP p) 0) (hbY : BetweenOn h k Y (-logP p) 0)
    (he : ∀ z, pt z ∈ V → ∀ u ∈ slit p,
      U z u = X u ⊓ (Y u).comap (locMap (m u z))) :
    ShowsOn S V U h k := by
  refine .fst (direct X Y) _ (hX.direct hY) (hbX.direct hbY) (isoOn_shear m hs hr) ?_
  intro z hz u hu
  exact (he z hz u hu).trans (left_graph X Y (fun v => m v z) u).symm

theorem PresentedOn.rows {U : K → DShell p D}
    (he : ∀ z, pt z ∈ V → ∀ u ∈ slit p,
      U z u = X u ⊓ (Y u).comap (locMap (m u z))) :
    PresentedOn S V U := by
  refine .fst (direct X Y) _ (hX.direct hY) (isoOn_shear m hs hr) ?_
  intro z hz u hu
  exact (he z hz u hu).trans (left_graph X Y (fun v => m v z) u).symm

theorem ShowsOn.images {U : K → DShell p E}
    (hbX : BetweenOn h k X (-logP p) 0) (hbY : BetweenOn h k Y (-logP p) 0)
    (he : ∀ z, pt z ∈ V → ∀ u ∈ slit p,
      U z u = Y u ⊔ (X u).map (locMap (m u z))) :
    ShowsOn S V U h k := by
  refine .snd (direct X Y) _ (hX.direct hY) (hbX.direct hbY) (isoOn_shear m hs hr) ?_
  intro z hz u hu
  exact (he z hz u hu).trans (right_graph X Y (fun v => m v z) u).symm

theorem PresentedOn.images {U : K → DShell p E}
    (he : ∀ z, pt z ∈ V → ∀ u ∈ slit p,
      U z u = Y u ⊔ (X u).map (locMap (m u z))) :
    PresentedOn S V U := by
  refine .snd (direct X Y) _ (hX.direct hY) (isoOn_shear m hs hr) ?_
  intro z hz u hu
  exact (he z hz u hu).trans (right_graph X Y (fun v => m v z) u).symm

end OAI.NumberTheory.Langlands.Digit
