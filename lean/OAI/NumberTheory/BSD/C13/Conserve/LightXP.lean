module

public import OAI.NumberTheory.BSD.C13.Frame.Blocks
public import OAI.NumberTheory.BSD.C13.Conserve.Tiles
public import OAI.NumberTheory.BSD.C12.BLex.BoxDefs
public import OAI.NumberTheory.BSD.C12.BLex.Tensor
public import OAI.NumberTheory.BSD.C06.XP.BoxDefs
public import OAI.NumberTheory.BSD.C03.Slope.Conv
import OAI.NumberTheory.BSD.AG.Widths.Add

/-!
# Extending Light

Interface for adjoining extra markers with neutral bundle along
their positive diagonal (no condition elsewhere). The proofs carry
over the existing mesh using cut exterior products.

Also: goodness on marker tails in a product.
-/

@[expose] public section
noncomputable section

open OAI.NumberTheory.ShaFiniteness OAI.NumberTheory.ShaFiniteness.Stage
open OAI.NumberTheory.RankCircuits.EC (Geo)
open scoped Quaternion

namespace OAI.NumberTheory.BSD.C13
open AG

/-- Labels appearing at a mesh level. -/
def Light.colors {E : Geo} {J : Scope} {A : AC}
    {S : Split J} {F : BLex (widthChart E J) A}
    (L : Light S F) (n : ℕ) : Set ℍ :=
  Set.range (L.mesh n).point

class LightXP : Prop where
  spectator {E : Geo} {J : Scope} {A : AC} [A.Tensor] [A.Tilted]
    {S : Split J} {F : BLex (widthChart E J) A}
    (L : Light S F) (K : A.Bundle) (h : K.Neutral) :
    ∃ L' : Light S (F.tensRight K),
      L'.lamp = L.lamp ∧ L'.colors = L.colors

  markerExtension {E : Geo} {J J' K : Scope} {A : AC} [A.Tensor] [A.Tilted]
    {S : Split J} {S' : Split J'}
    {F : BLex (widthChart E J) A} {G : BLex (widthChart E K) A}
    {H : BLex (widthChart E J') A}
    (L : Light S F) (x : BLex.IsBox₂ F G H) (h : S.Extends S' K)
    (neutral : ∀ a, (∀ i ∈ K, 0 < a i) →
      (G.eval ((Split.allM K h.uniform).diag a)).Neutral) :
    ∃ L' : Light S' H, L'.lamp = L.lamp ∧ L'.colors = L.colors ∧
      ∀ {T} (I : Inlay T L), ∃ I' : Inlay T L', ∀ n i,
        x.gen.IsMap x.gen (I.mask n i) G.gen.id (I'.mask n i)

  xpGood {E : Geo} {C : Stage} [C.Tensor] {J J' K : Scope}
    {S : Split J} {T : Split K} {S' : Split J'}
    {F : LexMod (widthChart E J) C} {G : LexMod (widthChart E K) C}
    {H : LexMod (widthChart E J') C} {U V : Width}
    (x : LexMod.IsBox₂ F G H) (h : Split.Parts₂ S T S')
    (hu : GoodWidthIn J U) (hv : GoodWidthIn K V)
    (hf : ∀ W, S.inTail U W → F.Good W) (hg : ∀ W, T.inTail V W → G.Good W) :
    ∀ W, S'.inTail (U + V) W → H.Good W

namespace Light
export LightXP (spectator markerExtension)
end Light

end OAI.NumberTheory.BSD.C13

namespace OAI.NumberTheory.BSD
open AG C13

variable [LightXP] {E : Geo} {J J' K : Scope}
variable {S : Split J} {T : Split K} {S' : Split J'} {U V : Width}

namespace LexMod.XP₂

variable {C : Stage} [C.Tensor]

variable {F : LexMod (widthChart E J) C} {G : LexMod (widthChart E K) C}
  {H : LexMod (widthChart E J') C} (x : IsBox₂ F G H)
include x

lemma good_inTail (h : Split.Parts₂ S T S')
    (hu : GoodWidthIn J U) (hv : GoodWidthIn K V)
    (hf : ∀ W, S.inTail U W → F.Good W) (hg : ∀ W, T.inTail V W → G.Good W) :
    ∀ W, S'.inTail (U + V) W → H.Good W :=
  LightXP.xpGood x h hu hv hf hg

lemma good_pos (h : Split.Parts₂ S T S')
    (hf : ∀ W, S.pos W → F.Good W) (hg : ∀ W, T.pos W → G.Good W) :
    ∀ W, S'.pos W → H.Good W := by
  simpa only [add_zero] using x.good_inTail h .zero .zero hf hg

lemma good_inTail_ext (h : S.Extends S' K) (hu : GoodWidthIn J U)
    (hf : ∀ W, S.inTail U W → F.Good W) (hg : G.GoodPD) :
    ∀ W, S'.inTail U W → H.Good W := by
  have g W (hw : (Split.allM K h.uniform).pos W) : G.Good W := by
    apply hg W hw.good
    have k := hw.pd
    rw [_root_.map_zero, sub_zero, Split.mm_of_m _ hw.good.2] at k
    exact k
  simpa only [add_zero] using x.good_inTail h.parts hu .zero hf g

lemma good_pos_ext (h : S.Extends S' K)
    (hf : ∀ W, S.pos W → F.Good W) (hg : G.GoodPD) :
    ∀ W, S'.pos W → H.Good W :=
  x.good_inTail_ext h .zero hf hg

end LexMod.XP₂

namespace BLex.XP₂

variable {A : AC} [A.Tensor]

variable {F : BLex (widthChart E J) A} {G : BLex (widthChart E K) A}
  {H : BLex (widthChart E J') A} (x : IsBox₂ F G H)
include x

lemma good_inTail (h : Split.Parts₂ S T S')
    (hu : GoodWidthIn J U) (hv : GoodWidthIn K V)
    (hf : ∀ W, S.inTail U W → F.Good W) (hg : ∀ W, T.inTail V W → G.Good W) :
    ∀ W, S'.inTail (U + V) W → H.Good W :=
  LightXP.xpGood x.over h hu hv hf hg

lemma good_pos (h : Split.Parts₂ S T S')
    (hf : ∀ W, S.pos W → F.Good W) (hg : ∀ W, T.pos W → G.Good W) :
    ∀ W, S'.pos W → H.Good W := by
  simpa only [add_zero] using x.good_inTail h .zero .zero hf hg

lemma good_inTail_ext (h : S.Extends S' K) (hu : GoodWidthIn J U)
    (hf : ∀ W, S.inTail U W → F.Good W) (hg : G.GoodPD) :
    ∀ W, S'.inTail U W → H.Good W :=
  x.over.good_inTail_ext h hu hf hg

lemma good_pos_ext (h : S.Extends S' K)
    (hf : ∀ W, S.pos W → F.Good W) (hg : G.GoodPD) :
    ∀ W, S'.pos W → H.Good W :=
  x.good_inTail_ext h .zero hf hg

end BLex.XP₂
end OAI.NumberTheory.BSD
