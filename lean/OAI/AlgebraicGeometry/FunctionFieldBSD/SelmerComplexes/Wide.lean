module

public import OAI.AlgebraicGeometry.FunctionFieldBSD.SelmerComplexes.FrameSingle
public import OAI.AlgebraicGeometry.FunctionFieldBSD.SelmerComplexes.FrameOps
public import OAI.AlgebraicGeometry.FunctionFieldBSD.SelmerComplexes.Selmer

/-!
# Passing from compact to Selmer complexes
-/

@[expose] public noncomputable section

open _root_.AlgebraicGeometry OAI.NumberTheory.Transcendence Cx

namespace OAI.AlgebraicGeometry.FunctionFieldBSD.Sel
namespace Cospan

def outD (A : Cospan) : A.tot ⟶ₖ A.allD :=
  (prod.π₂ _ _).comp (fiber.π _)

lemma ses (A : Cospan) : Cx.ShortExact A.toTot A.outD where
  inj i _ _ h := fiber.ext
    (congrArg (fun x : A.tot.E i => prod.fst (fiber.fst x)) h)
    (congrArg (fun x : A.tot.E i => fiber.snd x) h)
  exact _ x := by
    constructor
    · intro h
      exact ⟨fiber.mk (prod.fst (fiber.fst x)) (fiber.snd x),
        fiber.ext (prod.ext rfl h.symm) rfl⟩
    · rintro ⟨_,rfl⟩
      rfl
  surj _ z := ⟨fiber.mk (prod.mk 0 z) 0, rfl⟩

end Cospan

lemma Seal.subsingleton_allD {S : Site} {T : Bool → Site} (A : Seal S T)
    {i : ℤ} (hi : i ≠ 0) : Subsingleton (A.diagram.allD.H i) := by
  have aux (v) : Subsingleton ((A.diagram.D v).E i) := single.subsingleton hi
  infer_instance

lemma Seal.Arrow.toTot_natural
    {S : Site} {T : Bool → Site} {S' : Site} {T' : Bool → Site}
    {X : Seal S T} {Y : Seal S' T'} (f : X.Arrow Y) :
    f.diagram.tot.comp X.diagram.toTot = Y.diagram.toTot.comp f.C :=
  f.diagram.toTot_natural

namespace Condition

-- Prevent defeq from normalizing cochains while comparing frame projections.
attribute [local irreducible] Pocket.bank AbSh.coaugFrom

open La
variable {p : ℕ} [Fact p.Prime] {A : AGp (Sp (G p))} (D : Condition A)

section
attribute [local irreducible] Cx.Hom.comp Cospan.toTot Cospan.Hom.tot Pocket.Arrow.C

def wide : A.compactFrame.Hom D.frame where
  ar := D.sealAr.diagram.toTot
  geo := D.sealG.diagram.toTot
  res := D.sealBase.toTot_natural
  phi := D.sealFrob.toTot_natural

end

abbrev endsFrame : Frame :=
  Frame.both (fun v => Frame.point (D.base v) (D.frob v) (D.frob_base v))

def outD : D.frame.Hom D.endsFrame where
  ar := D.sealAr.diagram.outD
  geo := D.sealG.diagram.outD
  res := rfl
  phi := rfl

lemma ses : Frame.ShortExact D.wide D.outD :=
  ⟨D.sealAr.diagram.ses, D.sealG.diagram.ses⟩

lemma good_of_ends (hg : A.compactFrame.Good) (hd : D.endsFrame.Good) :
    D.frame.Good := D.ses.mid hg hd

lemma good_of_sound (hg : A.compactFrame.Good) (hd : D.Sound) :
    D.frame.Good :=
  D.good_of_ends hg (Frame.good_both _ fun v =>
    Frame.good_point _ _ _ (hd.inj v) (hd.exact v) (hd.co v))

lemma bijective_wide {i : ℤ} (h : 2 ≤ i) :
    Function.Bijective (D.wide.ar.H i) :=
  ⟨inj_of_exact_zero (D.ses.ar.les.left (sub_add_cancel i 1))
      (D.sealAr.subsingleton_allD (by omega)),
   surj_of_exact_zero (D.ses.ar.les.mid i)
      (D.sealAr.subsingleton_allD (by omega))⟩

end Condition
end OAI.AlgebraicGeometry.FunctionFieldBSD.Sel
