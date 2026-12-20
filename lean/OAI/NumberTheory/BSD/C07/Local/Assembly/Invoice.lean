module

public import OAI.NumberTheory.BSD.C07.Local.Assembly.Side
public import OAI.NumberTheory.BSD.C12.Test.Point
import OAI.NumberTheory.BSD.C06.LexCut.RedLinear

/-!
# Tariff via clean specialization
-/

-- Local workaround to avoid costly instance searches over Kalg.
attribute [-instance] IntermediateField.instModuleSubtypeMem
  IntermediateField.instSMulSubtypeMem Subsemiring.instModuleSubtypeMem

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.BSD.C07.Local

open RankCircuits.EC (Geo)

open ShaFiniteness Stage Obj Sheet
open RankCircuits EC
open scoped Quaternion

variable {S : ArithSys} {E : Geo} {p : goodPrimes E}
variable {ω : ((S.goodEnv E).place p).Eval}

namespace Beacon

/-- Realize cuts at an address in comparison coordinates. -/
structure Shows {b : Beacon S E p ω} {J : Scope} {F : BLex (widthChart E J) S.A}
    {D : b.pt.D.Obj} {W : Width}
    (i : (F.red b.pt).eval W ≅ₒ D)
    (u : D.Cut) (lamp : Set Phase → (D ⟶ₒ D))
    (x : F.gen.Cut) (through : Set Phase → F.gen.Cut) : Prop where
  clean : F.Clean b.pt x W
  cut : i.hom.map ((F.specCut b.pt x).eval W) = u
  cleanThrough (s) : F.Clean b.pt (through s) W
  cutThrough (s) :
    i.hom.map ((F.specCut b.pt (through s)).eval W) = (lamp s).comap u
  stable (s) : (lamp s).map u ≤ u

variable [Probes.PointAPI] [AG.stage.GradeAPI] [AG.EncodeAPI]
    [LexRedAPI] [ChorusAPI] [MarkAPI]
    [Probes.API] [Probes.ShortAPI] [Probes.SubstAPI]

variable {b : Beacon S E p ω} {P : Probes E S.A.N}
variable {J : Scope} {F : BLex (widthChart E J) S.A}
variable {g : Grid E} {w : Addr → Width} {X : Sheet b.pt.D}

variable (hp : P.Good S.k.N) (lin : F.IsLinear S.k) (win : Window g J w)
variable (e : IsoOn g (Sheet.eval (F.red b.pt) w) X)

include hp lin win e

private theorem total (ok : F.over.Good (w g.o)) :
    X.HC (b.gauge hp) g (P.gen.H F.gen (w g.o)) := by
  rw [← hp.H_red b.pt lin ok.hasGood]
  exact (hc_eval (d := b.gauge hp) win (lin.red b.pt) (F.good_red b.pt ok)).iso e

omit [LexRedAPI] in
private theorem part {u : X.Part} {x : F.gen.Cut}
    (clean : F.Clean b.pt x (w g.o))
    (cut : ∀ {a} (ha : g.Live a),
      (e.iso ha).hom.map ((F.specCut b.pt x).eval (w a)) = u a) :
    X.GoodCut g (b.gauge hp).r u ∧
      (X.cut u).HC (b.gauge hp) g (P.gen.H x.sub (w g.o)) := by
  rw [← hp.H_specializes lin clean]
  exact cut_hc (d := b.gauge hp) win (lin.red b.pt) e clean.good_red cut

theorem tariff_of_shows {u : X.Part} {lamp : Set Phase → X.End}
    {x : F.gen.Cut} {t : Set Phase → F.gen.Cut}
    (h : ∀ {a} (ha : g.Live a),
      Shows (b := b) (F := F) (W := w a) (e.iso ha)
        (u a) (fun s => lamp s a) x t)
    {m : Axis} (scope : g.J = {ay,m})
    (margin : Marginal ay m (fun s =>
      P.gen.H F.gen (w g.o) - P.gen.H (t s).sub (w g.o))) :
    Tariff ay m (b.gauge hp) g X u lamp := by
  have ho := h g.live_o
  have full := total hp lin win e ho.clean.good
  have empty := part (u := u) hp lin win e ho.clean (fun ha => (h ha).cut)
  have seg (s) := part (u := X.through u (lamp s)) hp lin win e
    (ho.cleanThrough s) (fun ha => (h ha).cutThrough s)
  refine ⟨full.valid, empty.1, fun {s} _ => (seg s).1,
    fun {_} _ {_} ha => (h ha).stable _, margin.congr (fun s _ a => ?_)⟩
  exact (full.matchOn.sub (seg s).2.matchOn).symm.diag
    (scope.symm ▸ supp_err a ay m)

end Beacon
end OAI.NumberTheory.BSD.C07.Local
