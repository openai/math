module

public import OAI.NumberTheory.Langlands.FundamentalCurve.AJ.Solid
public import OAI.NumberTheory.Langlands.FundamentalCurve.SceneWire

import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bundle.Saturation
import OAI.NumberTheory.Langlands.FundamentalCurve.Tower.StageDiag
import OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Atlas.KernelBasic

/-! # Setup and the slot bundle -/

@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands.FundamentalCurve.AJ

open Filter ArithmeticIntersections Arith Tower Vertical
open scoped Ac Topology
variable {B : Base} [B.R.NeutralTensor] {T : Tower B}
    {ι : Type} [Finite ι] {y : ι} {L : T.Level}
    {X Y : B.R.N}

-- Allow using both w.val (e.g. via w.property) and NNReal.toReal w
attribute [local implicit_reducible] NNReal.toReal



variable {A : T.Atlas} [A.Valid]
    {S : Scene y L .bare} {w : NNReal}

/-- Setup for building the series. -/
structure SeriesInput (A : T.Atlas) [A.Valid] (S : Scene y L .bare) : Prop where
  good : S.Good
  solid : Solid A y L
  laws : A.VerticalLaws y
  more : VerticalMore A y L

variable (S) in
/-- A saturated slot quotient. -/
structure Drum (d : Date A L w) where
  V : S.R.Bundle
  π : Mor (S.bundle (A.tapeWire w)).obj V.obj
  epic : π.Epic
  ker :
    S.see (((S.bundle _).map V π).ker) =
      A.kernel y w.property d.lift

theorem SeriesInput.drum [B.Valid] [T.Valid] [SecondCountableTopology T.K]
    [LevelSourceAPI] [T.ProductLaws]
    (H : SeriesInput A S) (d : Date A L w) : Nonempty (Drum S d) := by
  have hm : (T.stages fun _ => L).mem (A.kernel y w.property d.lift) := by
    refine T.mem_stages.mpr fun i => T.mem_stage.mpr fun k hk => ?_
    rw [actAt_eq, A.act_kernel]
    refine congrArg _ ?_
    by_cases hi : y = i
    · rw [hi, T.here_self]
      have e : TimeGroup.map L.proj (1,k) = 1 := Prod.ext rfl ((L.proj_eq_one k).mpr hk)
      ext z
      rw [Profile.right_apply,Date.lift,Profile.pull_apply,Profile.pull_apply,
        map_mul,map_inv,e,inv_one,mul_one]
    · rw [T.here_ne hi]
      ext z; simp
  obtain ⟨k,hk⟩ := (H.good.shows _).mpr hm
  have h : (S.bundle _).Rational k :=
    (H.good.rat_seen _).mpr (hk.symm ▸ H.solid.kernel d)
  exact ⟨⟨h.quotBundle, ((S.bundle _).sat k).proj, Sb.proj_epic _,
    by rw [h.quotBundle_map,Sb.ker_proj,hk]⟩⟩

theorem _root_.OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Screen.cf_aid (S : Tower.Screen T y) (X) :
    S.cf (aid X) = aid _ := by
  rw [Tower.Screen.cf, AF.map_aid, AF.map_aid]; rfl

theorem _root_.OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Screen.gf_aid (S : Tower.Screen T y) (X) :
    S.gf (aid X) = aid _ := by
  rw [Tower.Screen.gf, S.cf_aid, Bundle.map_aid]

namespace Drum

variable {d : Date A L w} (r : Drum S d)

abbrev batchObj (X) := (S.bundle X).tensor r.V
def ev (X) : Mor (S.bundle (X ⊗ₒ A.tapeWire w)).obj (r.batchObj X).obj :=
  (S.pairIso X (A.tapeWire w)).inv ≫ₐ (S.bundle X).obj ◁ₐ r.π

abbrev q := (S.bundle (A.tapeWire w)).map r.V r.π
abbrev gen (X) := (S.bundle _).map (r.batchObj X) (r.ev X)

theorem ev_epi (X) : (r.ev X).Epic :=
  (S.pairIso ..).inv_isIso.epic.seq ((S.R.rightExact_left _).map_epic r.epic)

theorem q_epi : r.q.Epic := (S.bundle _).epic_map _ r.epic

theorem gen_epi (X) : (r.gen X).Epic := (S.bundle _).epic_map _ (r.ev_epi X)

theorem gen_eq (X) :
    r.gen X = (S.pairGen X _).inv ≫ₐ (S.bundle X).gen ◁ₐ r.q := by
  unfold gen ev batchObj
  rw [Bundle.map_seq _ ((S.bundle X).tensor (S.bundle _))]
  rw [Bundle.map_tensor, Bundle.map_aid]; rfl

theorem den (H : SeriesInput A S) (X) :
    S.see (r.gen X).ker = (A.vertical y).den w d.lift X := by
  rw [gen_eq,Mor.ker_seq, ← IsoA.push_eq_pull]
  have he : (_ ◁ₐ r.q).ker = _ :=
    ((S.R.exact_leftG (S.bundle X).gen).sub_ker _).symm
  rw [he,S.lcyl_seen,r.ker,Arc.den,H.laws.kernel]

variable {u : NNReal} {d' : Date A L u}

theorem ev_square (r' : Drum S d')
    {f : Mor (A.tapeWire w) (A.tapeWire u)} {g : Mor r.V.obj r'.V.obj}
    (h : r.π ≫ₐ g = S.cf f ≫ₐ r'.π)
    (i : Mor X Y) :
    r.ev X ≫ₐ S.cf i ⊗ₐ g = S.cf (i ⊗ₐ f) ≫ₐ r'.ev Y := by
  rw [ev,ev,← Mor.seq_assoc _ (S.pairIso ..).inv, IsoA.inv_natural (S.pair_nat ..),
    Mor.seq_assoc,Mor.seq_assoc, ← tMap_seq, ← tMap_seq,Mor.aid_seq,Mor.seq_aid,h]

theorem gen_square (r' : Drum S d')
    {f : Mor (A.tapeWire w) (A.tapeWire u)} {g : Mor r.V.obj r'.V.obj}
    (h : r.π ≫ₐ g = S.cf f ≫ₐ r'.π)
    (i : Mor X Y) :
    r.gen X ≫ₐ S.gf i ⊗ₐ (r.V.map r'.V g) = S.gf (i ⊗ₐ f) ≫ₐ r'.gen Y := by
  have := congrArg ((S.bundle _).map (r'.batchObj Y)) (r.ev_square r' h i)
  rw [Bundle.map_seq _ (r.batchObj X), Bundle.map_seq _ (S.bundle _)] at this
  unfold batchObj at this
  rw [Bundle.map_tensor] at this
  exact this

theorem gen_nat (i : Mor X Y) :
    r.gen X ≫ₐ ((batch S r.V).seq S.R.gen).map i =
      S.gf (i ▷ₐ A.tapeWire w) ≫ₐ r.gen Y := by
  have h : r.π ≫ₐ aid _ = S.cf (aid _) ≫ₐ r.π := by simp [S.cf_aid]
  have sq := r.gen_square r h i
  have e : ((batch S r.V).seq S.R.gen).map i =
      S.gf i ⊗ₐ (r.V.map _ (aid _)) :=
    Bundle.map_tensor ..
  rw [e]; exact sq

end Drum
end OAI.NumberTheory.Langlands.FundamentalCurve.AJ
