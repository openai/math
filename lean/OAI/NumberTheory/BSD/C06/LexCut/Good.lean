module
public import OAI.NumberTheory.BSD.C06.LexCut.Exact
public import OAI.NumberTheory.BSD.C06.LexCut.Site
public import OAI.NumberTheory.BSD.C06.LexCut.Grid
public import OAI.NumberTheory.BSD.C06.LexCut.ShortHom
import OAI.NumberTheory.BSD.C12.Amp.Site

/-!
# Exactness and goodness on widths

* Exact cut criteria.
* `Short.good`, `Cut.Good.hasQuot`.
* Image preserves goodness given kernel goodness.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BSD.LexMod

open AG
open RankCircuits.EC (Geo)
open ShaFiniteness ShaFiniteness.Stage HeckeWeil.AR

variable {E : Geo} {J : Scope} {C : Stage}
variable {F G H : LexMod (widthChart E J) C}
variable {D : Set Width} {W : Width}

namespace Exact

variable [stage.SetupAPI]

private theorem lines : (widthChart E J).X.HasLines :=
  Line.Setup.Good.hasLines (stage.setup_good E Kalg true J)

omit [stage.SetupAPI] in
private theorem rank_tag (E : Geo) (J : Scope) (W : Width) :
    (widthTag E J W).vb.rank = 1 := (tagLine E J W).rank_vb

variable (h : F.Exact)
include h

theorem cut' [C.Strict] (X : F.Cut) : X.Exact := h.cut lines X

theorem len_eval (X : F.Cut) (W : Width) :
    len (X.eval W) = len X.base := by
  have he := h.len_obj lines X (widthTag E J W)
  rw [rank_tag, Nat.cast_one, one_mul] at he
  exact he

theorem le_iff_eval [C.Strict] (W : Width) {X Y : F.Cut} :
    X ≤ Y ↔ X.eval W ≤ Y.eval W :=
  h.le_iff_obj lines (widthTag E J W) (by rw [rank_tag]; exact one_ne_zero)

theorem eq_iff_eval [C.Strict] (W : Width) {X Y : F.Cut} :
    X = Y ↔ X.eval W = Y.eval W :=
  h.eq_iff_obj lines (widthTag E J W) (by rw [rank_tag]; exact one_ne_zero)

variable [C.Full]

theorem image_eval (p : F.Hom G) (W : Width) :
    p.image.eval W = (p.eval W).range :=
  h.image_obj lines p _

theorem map_eval (p : F.Hom G) (X : F.Cut) (W : Width) :
    (p.map X).eval W = (p.eval W).map (X.eval W) :=
  h.map_obj lines p X _

theorem sup_eval (X Y : F.Cut) (W : Width) :
    (X ⊔ Y).eval W = X.eval W ⊔ Y.eval W :=
  h.sup_obj lines X Y _

theorem iSup_eval {ι : Sort*} (X : ι → F.Cut) (W : Width) :
    (⨆ i, X i).eval W = ⨆ i, (X i).eval W :=
  h.iSup_obj lines X _

end Exact

/-! ### Descent of acyclicity -/

variable [stage.GradeAPI] [stage.SetupAPI] [LexSiteAPI]

theorem Hom.acyclic_grid (p : F.Hom G) (hd : IsGrid J D)
    (ha : ∀ W ∈ D, F.IsAcyclic W)
    (hs : ∀ W ∈ D, Function.Surjective (p.eval W)) :
    ∀ W ∈ D, G.IsAcyclic W :=
  fun W hw => p.acyclic_of_site (tagProbes E J D) (hd.site_tagLine E)
    (fun _ => .refl _) (fun V => ha _ V.property) (fun V => hs _ V.property) ⟨W,hw⟩

theorem Hom.good_of_surjective (p : F.Hom G) (ha : F.Good W)
    (hs : ∀ Z, DiagonalWidthIn J Z → Function.Surjective (p.eval (W + Z))) :
    G.Good W := by
  have hd := IsGrid.diagonal_add ha.valid
  refine ⟨ha.valid, fun {_} d => p.acyclic_grid hd ?_ ?_ _ ?_⟩
  · intro V dv
    have := ha.acyclic_add (U := V - W) dv
    rwa [add_sub_cancel _ _] at this
  · intro V dv
    have := hs (V - W) dv
    rwa [add_sub_cancel _ _] at this
  · simpa only [Set.mem_ofPred_eq, add_sub_cancel_left]

theorem Short.good {p : F.Hom G} {q : G.Hom H} (h : Short p q)
    (ha : F.Good W) (hb : G.Good W) : H.Good W :=
  q.good_of_surjective hb fun _ d => (h.eval (ha.add_diag d)).surjective

namespace Hom

variable [C.Full] (p : F.Hom G)

theorem image_good (ha : F.Good W) (hk : p.ker.Good W) :
    p.image.Good W := by
  let t := p.restrictTo p.image (top_unique ((p.gc _ _).mp le_rfl))
  refine t.good_of_surjective ha (fun Z d y => ?_)
  have hy : y.1 ∈ p.image.eval (W + Z) := y.2
  rw [p.image_eval (hk.add_diag d)] at hy
  obtain ⟨x,hx⟩ := Obj.Hom.mem_range.mp hy
  exact ⟨x,Subtype.ext hx⟩

theorem map_good {X : F.Cut} (hx : X.Good W) (hk : (X ⊓ p.ker).Good W) :
    (p.map X).Good W := by
  rw [← p.image_comp_incl]
  exact image_good _ hx ⟨hk.valid,
    fun d => (p.ker_comp_incl_acyclic X _).mpr (hk.acyclic_add d)⟩

end Hom

/-! ### Quotient existence -/

variable [LexCogenAPI]

namespace Cut

theorem hasQuot_of_grid (X : F.Cut) (hd : IsGrid J D)
    (ha : ∀ W ∈ D, X.IsAcyclic W) : X.HasQuot :=
  X.hasQuot_of_site (tagProbes E J D) (hd.site_tagLine E)
    (fun _ => .refl _) (fun V => ha _ V.property)

theorem HasGood.hasQuot {X : F.Cut} (h : X.HasGood) : X.HasQuot :=
  X.hasQuot_of_grid h.isGrid (fun _ hw => LexMod.Good.isAcyclic hw)

theorem Good.hasQuot {X : F.Cut} (h : X.Good W) : X.HasQuot :=
  HasGood.hasQuot h.hasGood

theorem quot_good {X : F.Cut} (hx : X.Good W) (ha : F.Good W) : X.quot.Good W :=
  hx.hasQuot.short.good hx ha

end Cut

theorem Hom.short_range_of_hasGood (p : F.Hom G) (hp : ∀ U, Function.Injective (p.app U))
    (ha : F.HasGood) : Short p (p.range hp).proj := by
  obtain ⟨W,h⟩ := ha
  exact p.short_range hp ((p.range_good hp).mpr h).hasQuot

end OAI.NumberTheory.BSD.LexMod
