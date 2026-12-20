module
public import OAI.NumberTheory.BSD.RADCOM.C12.Diag.Pack
public import OAI.NumberTheory.BSD.RADCOM.C03.Iteration.Linear
public import OAI.NumberTheory.BSD.RADCOM.C03.Coh.LinearDefs
import OAI.NumberTheory.BSD.RADCOM.C03.Limit.Linear
import OAI.NumberTheory.BSD.RADCOM.C03.Lit.LimitHere

/-!
# Shifted joint extension

Installer utilities for the joint limits in the C10 through C12 stages.
For linearity transport through flattening use `Limit.Flatten.linear_iff`.
-/

public section
namespace OAI.NumberTheory.BSD.RADCOM
open Sheet Diag Coh
universe u

variable {ι : Type u} [Small.{1} ι] [UPTheory]

theorem Diag.exists_joint_exp [Limit.Theory.{u}]
    (U : Ultrafilter ι) [FreeUl U] (X : Coh) [X.Here] (K : Type*) [Field K] [X.Linear K] :
    ∃ D : Coh, ∃ _ : D.Here, ∃ _ : D.Linear K, ∃ L : Joint U X D, Shifted L ∧ L.Linear K := by
  obtain ⟨D, _, ⟨L⟩⟩ := Limit.Theory.exists_limit U (fun _ => X)
  obtain ⟨dh, hh⟩ := L.exists_here
  let : D.Here := dh.here
  obtain ⟨dl, hl⟩ := L.exists_linear K
  exact ⟨D, dh.here, dl, L, ⟨(hh.places none).toLines⟩, hl⟩

theorem Diag.Shifted.iff {U : Ultrafilter ι} {V D : Coh} [V.Here] [D.Here]
    {L : Joint U V D} :
    Shifted L ↔ L.Lines (fun _ => V.place none) (D.place none) :=
  ⟨fun _ => Shifted.lines, fun h => ⟨h⟩⟩

variable {κ : ι → Type*} {Ω : Type*}
  [∀ i, Small.{1} (κ i)] [Small.{1} Ω]
  {U : Ultrafilter ι} {V : ∀ i, Ultrafilter (κ i)}
  {z : ∀ i, κ i → Ω}
  {W X Y : Coh}

theorem Coh.Limit.Flatten.shifted_iff [W.Here] [X.Here] [Y.Here]
    {K : ∀ i, Joint (V i) W X} {L : Joint U X Y} {M : Joint (fubiniOn U V z) W Y}
    [∀ i, Shifted (K i)]
    (ν : Limit.Flatten z (fun _ => W) K L M) :
    Shifted M ↔ Shifted L := by
  rw [Shifted.iff, Shifted.iff]
  exact ν.lines_iff fun _ => Shifted.lines

end OAI.NumberTheory.BSD.RADCOM
