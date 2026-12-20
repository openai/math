module

public import OAI.NumberTheory.BSD.C12.Action.Defs
public import OAI.NumberTheory.BSD.C06.Decor.Fixed
import OAI.NumberTheory.BSD.C12.Action.Link
import OAI.NumberTheory.BSD.Prob.Label.Stage

/-!
# Label actions on slices by events

For an acting label `x`, `F.projector x s : F.Hom F` is the
natural transformation extending the event projector. The label
restricts to its slice. On every evaluation the fixed cut is
the corresponding event and the slice label is the restriction.

Use `hx : F.Act x`, `hr : F.HomRank`.

* `hx.projector_base`, `hx.projector_app hr`, `hx.fixed_obj hr`
* `hx.idem hr` (`.sliceProj`, `.sliceProj_sliceIncl` etc)
* `hx.slice hr`, `hx.mass_sublabel hr`
* `hx.intertwines_sliceIncl hr`, `hx.intertwines_sliceProj hr`
* `hx.intertwines_sliceIncl_app hr`, `hx.label_sublabel hr`
-/

@[expose] public section
noncomputable section

open OAI.NumberTheory.ShaFiniteness OAI.NumberTheory.ShaFiniteness.Stage

namespace OAI.NumberTheory.BSD.LexMod
variable {S : LexChart} {C : Stage} {F G : LexMod S C}

lemma HomRank.of_surjective (hr : F.HomRank) (t : F.Hom G)
    (h : ∀ U, Function.Surjective (t.app U)) :
    G.HomRank := by
  intro _ u U
  have hb : Function.Surjective t.base := h _
  rw [← Obj.Hom.rk_comp_of_surjective _ (h U),
      ← Obj.Hom.rk_comp_of_surjective u.base hb]
  exact hr (u.comp t) U

lemma HomRank.slice (hr : F.HomRank) {t : F.Hom F} (ht : t.Idem) :
    t.slice.HomRank :=
  hr.of_surjective ht.sliceProj ht.sliceProj_surjective

variable [C.Full]
variable {α : Type*} [MeasurableSpace α]

section
variable (F) (x : Label F.base.Cut α)

/-- Natural transformation extending the event projector. -/
def projector (s : Set α) : F.Hom F :=
  F.extend F (x.proj s)

/-- Label on the projector summand. -/
def sublabel (s : Set α) : Label (F.projector x s).slice.base.Cut α :=
  x.sub (F.projector x s).fixed.base

end

namespace Act

variable {x : Label F.base.Cut α}
variable (hx : F.Act x) (hr : F.HomRank) (s : Set α)
include hx

lemma projector_base :
    (F.projector x s).base = x.proj s :=
  (hx s).extends_proj.extend_base

include hr

lemma idem :
    (F.projector x s).Idem :=
  (hx s).idem hr

lemma slice_homRank :
    (F.projector x s).slice.HomRank :=
  hr.slice (hx.idem hr s)

lemma fixed_base :
    (F.projector x s).fixed.base = x.ev s := by
  have h : (F.projector x s).fixed.base = (F.projector x s).base.range :=
    (hx.idem hr s).fixed_obj _
  rw [h, hx.projector_base, x.range_proj]

lemma slice_vol_base :
    (F.projector x s).slice.base.vol = x.mass.real s := by
  change (F.projector x s).fixed.base.sub.vol = _
  rw [Obj.Cut.vol_sub, hx.fixed_base hr, x.len_ev]

lemma preserves_fixed :
    x.Preserves (F.projector x s).fixed.base := by
  rw [hx.fixed_base hr]
  exact x.preserves_ev s

lemma intertwines_sliceIncl :
    (F.sublabel x s).Intertwines (F.projector x s).sliceIncl.base x :=
  (hx.preserves_fixed hr s).incl

lemma intertwines_sliceProj :
    x.Intertwines (hx.idem hr s).sliceProj.base (F.sublabel x s) := by
  apply (hx.intertwines_sliceIncl hr s).cancel_mono
    (F.projector x s).fixed.base.incl_injective
  change x.Intertwines (F.projector x s).base x
  rw [hx.projector_base, Label.intertwines_iff_proj]
  exact fun t _ => (x.cell_comm s t).commute

lemma slice :
    (F.projector x s).slice.Act (F.sublabel x s) :=
  hx.of_retract_in (F.projector x s).sliceIncl (hx.idem hr s).sliceProj
    ((hx.idem hr s).sliceProj_sliceIncl_app _) (hx.intertwines_sliceIncl hr s)

lemma mass_sublabel :
    (F.sublabel x s).mass = x.mass.restrict s := by
  rw [sublabel, (hx.preserves_fixed hr s).mass_sub, hx.fixed_base hr, x.massOn_ev]

variable [Nonempty α] (U : S.Obj)

lemma projector_app :
    (F.projector x s).app U = (F.label x U).proj s :=
  (hx.label_proj hr U s).symm

lemma fixed_obj :
    (F.projector x s).fixed.obj U = (F.label x U).ev s := by
  rw [(hx.idem hr s).fixed_obj, hx.projector_app hr, Label.range_proj]

lemma range_sliceIncl :
    ((F.projector x s).sliceIncl.app U).range = (F.label x U).ev s := by
  rw [← hx.fixed_obj hr]
  exact Obj.Cut.range_incl _

lemma intertwines_sliceIncl_app :
    ((F.projector x s).slice.label (F.sublabel x s) U).Intertwines
      ((F.projector x s).sliceIncl.app U) (F.label x U) :=
  (hx.slice hr s).intertwines_app hx (hx.slice_homRank hr s) hr _
    (hx.intertwines_sliceIncl hr s) U

lemma intertwines_sliceProj_app :
    (F.label x U).Intertwines ((hx.idem hr s).sliceProj.app U)
      ((F.projector x s).slice.label (F.sublabel x s) U) :=
  hx.intertwines_app (hx.slice hr s) hr (hx.slice_homRank hr s) _
    (hx.intertwines_sliceProj hr s) U

lemma label_sublabel :
    (F.projector x s).slice.label (F.sublabel x s) U =
      (F.label x U).sub ((F.projector x s).fixed.obj U) :=
  (hx.intertwines_sliceIncl_app hr s U).eq_viaMono
    ((F.projector x s).fixed.obj U).incl_injective

end Act
end OAI.NumberTheory.BSD.LexMod
