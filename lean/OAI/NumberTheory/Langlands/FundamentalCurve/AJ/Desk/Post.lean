module

public import OAI.NumberTheory.Langlands.FundamentalCurve.AJ.DrumLift
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Unique

import OAI.NumberTheory.Langlands.WireSys.Estimates
import OAI.NumberTheory.Langlands.FundamentalCurve.Arc.ArcBasic
import OAI.NumberTheory.Langlands.FundamentalCurve.Vertical.BareGenerates
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bundle.Saturation

/-! # Natural transformations of slots -/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.AJ

open Filter ArithmeticIntersections Arith Tower Vertical
open scoped Ac Topology
variable {B : Base} [B.R.NeutralTensor] {T : Tower B}
    {ι : Type} [Finite ι] {y : ι} {L : T.Level}
    {X Y : B.R.N}

-- Allow using both w.val (e.g. via w.property) and NNReal.toReal w
attribute [local implicit_reducible] NNReal.toReal


namespace Desk
variable {A : T.Atlas} [A.Valid]
    {S : Scene y L .bare} {w u : NNReal} {a : Date A L w} {b : Date A L u}
    (d : Desk S a) (e : Desk S b)

structure Post (f : Mor (A.tapeWire w) (A.tapeWire u)) where
  base : Mor d.V.obj e.V.obj
  map : AT d.J.c e.J.c
  lift : d.π ≫ₐ base = S.cf f ≫ₐ e.π
  fits (X : _) :
    map.app (S.bundle X).obj ≫ₐ (e.J.ciso X).hom =
    (d.J.ciso X).hom ≫ₐ (S.bundle X).obj ◁ₐ base

def bmap (g : Mor d.V.obj e.V.obj) : AT (batch S d.V) (batch S e.V) where
  app X := ((S.bundle X).obj ◁ₐ g)
  natural := by
    intro X Y f
    change (S.cf f ▷ₐ _) ≫ₐ (_ ◁ₐ g) = (_ ◁ₐ g) ≫ₐ (S.cf f ▷ₐ _)
    rw [← tMap_seq, ← tMap_seq]
    simp only [Mor.seq_aid,Mor.aid_seq]

variable (H : SeriesInput A S)
include H

theorem post [BasedUniqueAPI] (f : Mor (A.tapeWire w) (A.tapeWire u))
    (carry : ∀ ⦃X⦄ (x : (T.prod ι).pred X),
      (T.prod ι).map (X ◁ₐ f) (A.jet y w a.lift x) ≤ A.jet y u b.lift x) :
    Nonempty (Post d e f) := by
  have P := H.laws.ready a.room.le
  have Q := H.laws.ready b.room.le
  have k : (T.prod ι).map f ((A.vertical y).kernel w a.lift) ≤
      (A.vertical y).kernel u b.lift := by
    have c := carry (⊥ : (T.prod ι).pred (tUnit _))
    unfold Atlas.jet at c
    rw [P.wCut_bot, Q.wCut_bot, Arc.den, Arc.den, ← (T.prod ι).ten.lcyl_map] at c
    exact ((T.prod ι).lcyl_le_lcyl_iff
      (by rw [(T.prod ι).mass_unit]; exact zero_lt_one) ..).mp c
  have h : d.π.ker ≤ (S.cf f ≫ₐ e.π).ker := by
    let V := S.bundle (A.tapeWire w)
    rw [← V.sat_ker d.V d.π, ← V.sat_ker e.V (_ ≫ₐ _),
      (V.rational_ker ..).sat_le_sat (V.rational_ker ..),
      V.map_seq (S.bundle _), Mor.ker_seq, ← S.le_seen, S.pull_seen, d.ker, e.ker,
      ← H.laws.kernel, ← H.laws.kernel]
    exact (T.prod ι).map_le_iff.mp k
  obtain ⟨g,eq⟩ := d.epic.exists_desc _ h
  have hc : d.J.Compatible e.J (bmap d e g) := by
    intro X x
    apply e.lens_le.mp
    have nat := d.gen_square e.toDrum eq (aid X)
    have ge : S.R.gen.map ((bmap d e g).app X) = S.gf (aid X) ⊗ₐ (d.V.map e.V g) := by
      change ((S.bundle X).tensor _).map ((S.bundle X).tensor _) (_ ◁ₐ g) = _
      rw [Bundle.map_tensor, Bundle.map_aid, S.gf_aid]
    rw [ge, d.lens_push H _ nat, d.read, e.read]
    exact sup_le (carry _) (Q.den_le_wCut _)
  obtain ⟨c,_,_,fits⟩ := BasedUniqueAPI.additive d.J e.J _
    H.good.formGenerates (by simp) (by simp) hc
  exact ⟨⟨g,c,eq,fits⟩⟩

theorem post_shift [BasedUniqueAPI] (p) (h : a.Narrower b) :
    Nonempty (Post d e (A.rad p w.property u.property)) := by
  have t := H.laws.transport a.room.le h.1 p
  have q : a.lift = b.lift := congrArg (·.pull L.proj) h.2
  exact post d e H _ (fun _ x => by rw [← q]; exact t.carry x)

theorem post_restrict [BasedUniqueAPI] {b : Date A L w} (e : Desk S b)
    (h : b.Earlier a) : Nonempty (Post d e (aid _)) := by
  apply post d e H
  intro X x
  rw [tMap_aid,(T.prod ι).toPP.map_aid, ← h.restrict H.laws]
  exact le_sup_left

end Desk
end OAI.NumberTheory.Langlands.FundamentalCurve.AJ
