module

public import OAI.NumberTheory.BSD.C03.Slope.Conv
public import OAI.NumberTheory.BSD.C13.Realize.Glass
public import OAI.NumberTheory.BSD.C06.LexCut.XP.Box
public import OAI.NumberTheory.BSD.C12.BLex.Split
public import OAI.NumberTheory.BSD.C06.XP.Existence
public import OAI.NumberTheory.BSD.C06.Lex.Cogen
import OAI.NumberTheory.BSD.C06.XP.BoxOK
import OAI.NumberTheory.BSD.C03.Slope.Generate
import OAI.NumberTheory.BSD.C03.Slope.Law
import OAI.NumberTheory.BSD.C03.Slope.Crop
import OAI.NumberTheory.BSD.C03.Grid.Basic
import OAI.NumberTheory.BSD.Prob.Degree.Law
import OAI.NumberTheory.BSD.Prob.Law.Basic
import OAI.NumberTheory.BSD.C06.XP.Map

/-!
# Cylindrical lift and reference increments

Pass the profile kernels through an exterior product. Over
split widths we get cylinder identities. In particular
when the spectator is semistable of rank 1 with reference
lamp slope, this gives the reference call increment rule of
`Glass.Pays`.

The cylinder argument parallels `Conserve.LightXPProof`,
using semistability instead of neutrality.
-/

noncomputable section

namespace OAI.NumberTheory.BSD.C13.Realize
open RankCircuits.EC (Geo)
open ShaFiniteness Stage AG

variable {E : Geo} {A : AC} [A.Tensor]
  {J K L : Scope} {G : PhaseGroup} {c : Cost G} {B : Box}
  {V : BLex (widthChart E J) A} {R : BLex (widthChart E K) A}
  {H : BLex (widthChart E L) A}

/-- Split-width comparison; mask compatibility. -/
public structure Outer [stage.GradeAPI] (p : FParts₂ J K L) (x : BLex.IsBox₂ V R H)
    (O : Glass c B V) (O' : Glass c B H) : Prop where
  mask (u) : x.gen.IsMap x.gen (O.mask u) R.gen.id (O'.mask u)
  splitTo (u : Shade c B) {D F W} (hD : GoodWidthIn J D) (hF : GoodWidthIn K F)
      (hw : W = D + F) :
    (x.splitTo p D F W hD hF hw).fiber.hom.map ((O'.cut u).eval W) =
      (O.cut u).eval D ⊗ₛ ⊤

variable [stage.GradeAPI]

private theorem lift_aux
    (p : FParts₂ J K L) (x : BLex.IsBox₂ V R H) (ok : x.RCutOK)
    (m : V.gen.End →+* H.gen.End) (hm : ∀ f, x.gen.IsMap x.gen f R.gen.id (m f))
    (O : Glass c B V) : ∃ O' : Glass c B H, Outer p x O O' :=
  ⟨{
    cut u := ok.cyl (O.cut u)
    anti huv := ok.cyl_mono (O.anti huv)
    box u h := by rw [O.box u h, ok.cyl_bot]
    zero u h := by rw [O.zero u h, ok.cyl_top]
    mask u := m (O.mask u)
    diag _ he hd hc := (O.diag _ he hd hc).map m
    locality hU u v h := ok.gen.le_comap ok.gen (hm _) (O.locality hU u v h) (by simp)
  }, {
    mask _ := hm _
    splitTo u _ _ _ hD hF hw := ok.cut_splitTo p hD hF hw (O.cut u) ⊤
  }⟩

public theorem outer [LexCogenAPI] [LexMod.XPAPI] [LexMod.XPStageAPI] [LexCutXP]
    (p : FParts₂ J K L) (x : BLex.IsBox₂ V R H) (O : Glass c B V) :
    ∃ O' : Glass c B H, Outer p x O O' :=
  lift_aux p x (x.rcutOK_of_box p)
    (x.gen.mapEndLeft (p.boxDense _)) (fun f => x.gen.isMap_map x.gen (p.boxDense _) f _) O

variable [A.Tilted]

/- The cylinder grade law gains a rank-one, pure-slope spectator. -/
omit [stage.GradeAPI] in
private theorem call_zero {M N : A.Bundle} {s : ℝ} (hs : N.Semistable s) (hr : N.rank = 1)
    {X Y : M.Cut} (hx : M.Good X) (hy : M.Good Y) (h : X ≤ Y) :
    (M ⊗ᵦ N).D.callBetween (X ⊗ₛ ⊤) (Y ⊗ₛ ⊤) s = M.D.callBetween X Y 0 := by
  have conv : (M ⊗ᵦ N).D.lawBetween (X ⊗ₛ ⊤) (Y ⊗ₛ ⊤) =
      M.D.lawBetween X Y * N.law := (M.cellConv N).left h hx hy
  have law : N.law = Law.dirac s := by rw [hs.law, hr]; simp [Law.amp]
  rw [← (M ⊗ᵦ N).closed_D.call_lawBetween (hx.tens N.good_top)
      (Obj.Cut.tens_mono h le_rfl) (hy.tens N.good_top),
    conv, law, ← Law.shift, Law.call_shift, sub_self, M.closed_D.call_lawBetween hx h hy]

public theorem Outer.refs {p : FParts₂ J K L} {x : BLex.IsBox₂ V R H}
    {O : Glass c B V} {O' : Glass c B H} (h : Outer p x O O')
    (lamp : Lamp) (hl : lamp.refs = K) {D} (hD : GoodWidthIn J D)
    (hs : ∀ F, GoodWidthIn K F → (R.eval F).Semistable (lamp.g 0 F))
    (hr : ∀ F, GoodWidthIn K F → (R.eval F).rank = 1) : O'.Refs lamp D := by
  intro u v huv F hf
  rw [hl] at hf
  have k (T) (ht : GoodWidthIn K T) :
      O'.calls u v (D + T) (lamp.g 0 T) = O.calls u v D 0 := by
    rw [Glass.calls,
      (x.splitTo p D T _ hD ht rfl).crops_map.callBetween ((O'.cut v).rational_eval _),
      h.splitTo, h.splitTo, sub_zero]
    exact call_zero (hs T ht) (hr T ht) ((O.cut v).rational_eval D)
      ((O.cut u).rational_eval D) (O.anti huv _)
  rw [k F hf, ← k 0 .zero, add_zero, map_zero]

end OAI.NumberTheory.BSD.C13.Realize
