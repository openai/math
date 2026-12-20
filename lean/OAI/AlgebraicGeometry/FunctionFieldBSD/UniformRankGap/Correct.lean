module

public import OAI.AlgebraicGeometry.FunctionFieldBSD.UniformRankGap.Master
public import OAI.AlgebraicGeometry.FunctionFieldBSD.Gerbes.ClassFrame
import OAI.AlgebraicGeometry.FunctionFieldBSD.Gerbes.SheafSum
import OAI.AlgebraicGeometry.FunctionFieldBSD.CoherentSheaves.DualPB
import OAI.AlgebraicGeometry.FunctionFieldBSD.CoherentSheaves.Generated
import OAI.AlgebraicGeometry.FunctionFieldBSD.CoherentSheaves.Pi

/-! # Zero-weight correction via a frame at the marks -/

open _root_.AlgebraicGeometry CategoryTheory OAI.NumberTheory.Transcendence

variable {X Y : Scheme.{0}} {L : X.Line} {ι : Type} [Fintype ι] [DecidableEq ι]
    {k : Type} [Field k] [Infinite k]

namespace AlgebraicGeometry.Scheme.TC

public lemma Ready.pull {A : X.TC} {t} (h : A.Ready L t) (f : Y ⟶ X) :
    (f.tcMap A).Ready (f.lineMap L) t := by
  refine ⟨h.neutral.pull f, (h.gen.pb f).of_equiv ?_⟩
  rw [← map_zpow]
  exact (ModSh.pbTwist _ f _).trans
    (((h.neutral.vb.pbDual f).trans (h.neutral.pb f).symm.dual).twist _)

end AlgebraicGeometry.Scheme.TC

namespace AlgebraicGeometry.Scheme.TB

private lemma marked_frame {E : X.TB ι} (hE : E.Neutral)
    (g : (E.sheaf.dual.twist L).Generated) (π : X ⟶ Sp k) {S : Set X} (hs : S.Finite) :
    ∃ C, E.Hom ((1 : X.TB ι).twist L) C ∧
      ∀ p : X.GeomPt, p.center ∈ S → IsUnit (C.map p.r0) := by
  obtain ⟨f,hf⟩ := g.dual_frame hE.rank π hs
  let M := ModSh.pi (fun _ : ι => L.toMod)
  let e := Fintype.equivFin ι
  let u : E.sheaf.Hom M := ModSh.Hom.pi (fun i => f (e i))
  let d : ((1 : X.TB ι).twist L).sheaf.Equiv M :=
    (neutral_one.twistSheaf L).trans <|
      ((oneSheaf X ι).symm.twist L).trans <|
        (ModSh.twistPi ..).trans (ModSh.Equiv.piCongrRight fun _ => ModSh.twistSelf L)
  have h := (neutral_one (i := ι)).twist L
  obtain ⟨C,c⟩ := hE.bc.exists_matrix ((1 : X.TB ι).twist L).coords (d.symm.toHom.comp u)
  refine ⟨C,c.hom hE.rep h.rep, fun p hp =>
    Matrix.IsEquiv.isUnit ((c.stalk_bijective_iff hE.bc h.bc p).mp ?_)⟩
  exact (d.symm _).bijective.comp ((e.symm.arrowCongr (.refl _)).bijective.comp (hf _ hp))

end AlgebraicGeometry.Scheme.TB

namespace OAI.AlgebraicGeometry.FunctionFieldBSD.Board

variable {d q : ℕ} {B : Board k d q}

public lemma correctable {A : B.X.TC} {t : ℕ} (h : A.Ready B.F.H t)
    {n : ℕ} (hn : 0 < n) {E : (B.D n).TB ι}
    (e : E.cls = (B.ι n).tcMap A) :
    B.Correctable t E := by
  have ready := h.pull (B.ι n)
  rw [← e] at ready
  have ne : E.Neutral := ready.neutral
  have g : (E.sheaf.dual.twist (B.HD n ^ t)).Generated := by
    rw [← zpow_natCast]
    exact ready.gen.of_equiv ((Scheme.TC.sheafCls ne).dual.twist _)
  obtain ⟨C,c,hc⟩ := Scheme.TB.marked_frame ne g (B.baseD n)
    (Set.finite_range (B.pointD hn))
  exact ⟨C,c,fun _ b p hp => hc p ⟨b,hp.symm⟩⟩

end OAI.AlgebraicGeometry.FunctionFieldBSD.Board
