module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.RC.Comb
public import OAI.NumberTheory.Langlands.AcBasic
import OAI.NumberTheory.Langlands.StringDiagramTactic

/-! # Functoriality of the battery presentation -/

public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.RC

open scoped Ac

variable {C D : Ac.{0}}

theorem descSquare {A B X : C} {A' B' X' : D}
    (F : AF C D) (a : IsoA A' (F A)) (b : IsoA B' (F B)) (x : IsoA X' (F X))
    {f : Mor A X} {g : Mor B X} {f' : Mor A' X'} {g' : Mor B' X'}
    (ef : f' ≫ₐ x.hom = a.hom ≫ₐ F.map f)
    (eg : g' ≫ₐ x.hom = b.hom ≫ₐ F.map g) :
    bip.desc f' g' ≫ₐ x.hom =
      ((bip.iso a b).trans (F.bipIso ..).symm).hom ≫ₐ F.map (bip.desc f g) := by
  rw [IsoA.trans_hom, IsoA.symm_hom,Mor.seq_assoc,F.bipIso_desc]
  apply bip.ext_out <;> simp [bip.iso,ef,eg]

variable [Tensor C] [Tensor D]

@[expose] def forward (F : TFun C D) {X X' Y Y' : C}
    (g : Mor (X ⊗ₒ Y) (X' ⊗ₒ Y')) : Mor (F X ⊗ₒ F Y) (F X' ⊗ₒ F Y') :=
  (F.mul ..).hom ≫ₐ F.map g ≫ₐ (F.mul ..).inv

namespace Comb

variable (c : Comb C) (F : TFun C D)


@[reducible, expose]
def map : Comb D where
  aux := F c.aux
  z := F c.z
  n := F c.n
  a := F.map c.a
  P := F c.P
  U := F c.U
  V := F c.V
  den := F.map c.den
  num := F.map c.num
  H := F c.H
  eps := forward F c.eps
  gamma := forward F c.gamma

private def tri (X Y : C) :
    IsoA ((F X ⊗ₒ F c.H) ⊗ₒ F Y) (F ((X ⊗ₒ c.H) ⊗ₒ Y)) :=
  ((F.mul ..).tensor (.refl _)).trans (F.mul ..)

private theorem map_eps (Y : C) :
    (c.map F).eps ▷ₐ F Y ≫ₐ (c.tri F c.n Y).hom =
      (c.tri F c.z Y).hom ≫ₐ F.map (c.eps ▷ₐ Y) := by
  simp only [map,tri,forward]
  strings [F]

private theorem map_mount (X : C) :
    mount (F X) (c.map F).gamma ≫ₐ (c.tri F X c.V).hom =
      (c.tri F X c.U).hom ≫ₐ F.map (mount X c.gamma) := by
  simp only [map,tri,mount,forward]
  strings [F]


theorem Exchange.map (h : c.Exchange) : (c.map F).Exchange := by
  apply (c.tri F c.n c.V).hom_isIso.cancel_right.mp
  rw [Mor.seq_assoc, Mor.seq_assoc, c.map_mount F c.n, c.map_eps F c.V,
    ← Mor.seq_assoc, ← Mor.seq_assoc (mount ..), c.map_mount F c.z, c.map_eps F c.U,
    Mor.seq_assoc,Mor.seq_assoc, ← AF.map_seq, ← AF.map_seq,h]

private theorem map_extra :
    (c.map F).extra ≫ₐ (c.tri F c.n c.V).hom =
      (c.tri F c.n c.P).hom ≫ₐ F.map c.extra := by
  rw [extra,extra,Mor.sub_seq,AF.map_sub,Mor.seq_sub]
  congr 1
  · simp only [map,tri]; strings [F]
  · simp only [map,tri,mount,forward]; strings [F]


variable [Abel C] [Abel D]

def mapZ (h : F.RightExact) : IsoA (c.map F).Z (F c.Z) :=
  (c.map F).presentation.compare₂ (c.presentation.map₂ h)
    (F.mul ..) (F.mul ..) (F.mul ..) (by simp only [map]; strings [F])
    (by simp only [map,forward]; strings [F])

def mapJoint (h : F.RightExact) : IsoA (c.map F).jointCo (F c.jointCo) :=
  (present (c.map F).joint).compare₂ ((present c.joint).map₂ h)
    ((bip.iso (c.tri F _ _) (c.tri F _ _)).trans (F.bipIso ..).symm)
    _ _ (descSquare _ _ _ _
      (by simp only [map,tri]; strings [F]) (c.map_eps F c.V)) (c.map_extra F)

end Comb
end OAI.NumberTheory.Langlands.ArithmeticShtukas.RC
