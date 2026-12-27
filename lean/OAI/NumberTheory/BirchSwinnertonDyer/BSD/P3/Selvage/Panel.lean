module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Track.Tray
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ray
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.QSlotDefs
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.Parts
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.Parts.PartsMore


@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory Limits Filter

namespace BSD.P3.Selvage
open P2 SharedCat Track
open scoped Cut
attribute [local instance] Abelian.hasFiniteBiproducts

variable {I : Type} [Finite I] {p : Nat.Primes}
variable {A : Type*} [Category* A] [Abelian A]

variable [LengthInf A]
variable {n : ℕ}

/-- Readout displays a sum over event parts. -/
structure Panel (F : Screen p I (LengthInf.Fin A)) (E : PhaseBlock p n → Sh (Option I) (Root I) A)
    extends Parts (fun B => Γ (E B)) (F.V ⋙ Tray.fold) where
  display (D B) : (π B).app D ≫ (ι B).app D = Tray.fold.map ((F.read D n).e B)

namespace Panel

variable {F : Screen p I (LengthInf.Fin A)} {E : PhaseBlock p n → Sh (Option I) (Root I) A}
variable (pnl : Panel F E)

abbrev atDegree (D) : Parts (fun B => (Γ (E B)).obj D) (Tray.fold.obj (F.V.obj D)) :=
  pnl.toParts.map ((evaluation _ _).obj D)

include pnl

theorem mono {D U} {f : D ⟶ U} (h : Mono (F.V.map f)) (B) : Mono ((Γ (E B)).map f) :=
  ((pnl.atDegree D).mono_iff_of_π (pnl.atDegree U) (Tray.fold.map (F.V.map f))
    (fun _ => _) (fun B => (pnl.π B).naturality f)).mp inferInstance B

theorem image D B x :
    imageSubobject (QSlot.inc (Γ (E B)) x D ≫ (pnl.ι B).app D) =
      Subobject.fmap Tray.fold (F.slice D B x) := by
  rw [Screen.slice, Partition.part, Screen.dec, ← Subobject.image_comp, Subobject.fmap_image,
    Tray.fold.map_comp, ← pnl.display]
  let f : D - x.val ⟶ D := homOfLE (sub_le_self _ x.property)
  erw [← Category.assoc, (pnl.π B).naturality f, Category.assoc]
  exact (Subobject.image_comp_epi ((pnl.atDegree _).π B) _).symm

theorem mixture {Z : A} (D : Root I)
    {x : PhaseBlock p n → Cut (Root I)} {d : PhaseBlock p n → Root I}
    (gap : ∀ B, D - (x B).val = d B) (f : ∀ B, d B ⟶ D)
    (P : Parts (fun B => (Γ (E B)).obj (d B)) Z)
    (h : ∀ B, Mono (F.V.map (f B)))
    (g : Z ⟶ Tray.fold.obj (F.V.obj D))
    (hg : ∀ B, P.ι B ≫ g = (Γ (E B)).map (f B) ≫ (pnl.ι B).app D) :
    Mono g ∧ imageSubobject g = Subobject.fmap Tray.fold (F.mix D x) := by
  obtain rfl := (funext gap).symm
  constructor
  · exact (P.mono_iff_of_π (pnl.atDegree D) g _ <|
        (P.comm_ι_iff_comm_π (pnl.atDegree D) g _).mp hg).mpr
        (fun B => pnl.mono (h B) B)
  · apply eq_of_forall_ge_iff
    intro S
    rw [← S.kernel_proj, Subobject.image_le_kernel_iff, Screen.mix, Partition.blend,
      Subobject.fmap_finset_sup, Finset.sup_le_iff]
    change _ ↔ ∀ B ∈ Finset.univ, Subobject.fmap Tray.fold (F.slice D B (x B)) ≤ _
    have key (B) : imageSubobject (P.ι B ≫ g) = Subobject.fmap Tray.fold (F.slice D B (x B)) := by
      rw [hg]
      exact pnl.image ..
    simp_rw [← key, Subobject.image_le_kernel_iff, Category.assoc]
    constructor
    · intro he B _
      rw [he, comp_zero]
    · intro he
      refine P.ι_ext fun B => ?_
      rw [comp_zero]
      exact he B (Finset.mem_univ _)

end Panel
end BSD.P3.Selvage

end OAI.NumberTheory.BirchSwinnertonDyer
