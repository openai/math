module

public import OAI.NumberTheory.BSD.C12.Action.Slice
public import OAI.NumberTheory.BSD.C06.Match.Integral
public import OAI.NumberTheory.BSD.C03.Slope.Defs
public import Mathlib.MeasureTheory.Constructions.Polish.Basic
import OAI.NumberTheory.BSD.C06.Match.IntegralProj
import OAI.NumberTheory.BSD.C03.Slope.HN
import OAI.NumberTheory.BSD.C12.Action.Link
import OAI.NumberTheory.BSD.Prob.Label.Joint
import OAI.NumberTheory.BSD.C11.D.Joint.Repeat

/-!
# Integral action on a family

Labels acting by integral projectors. `BLex.Form.Act`, `Act.event`
form on an event slice, `event_call` etc.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BSD.BLex.Form
open ShaFiniteness Stage

variable {S : LexChart} {A : AC} {F : LexMod S A.G}
  {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
  {m : Form A F} {x : Label F.base.Cut α}

/-- Action by integral projectors (we include the Hom-rank condition
for uniqueness of extensions). -/
structure Act (m : Form A F) (x : Label F.base.Cut α) : Prop where
  rank : F.HomRank
  gen : F.Act x
  projector (s : Set α) : m.Integral m (F.projector x s)

namespace Act

lemma of_label [Nonempty α] (hr : F.HomRank) (hx : F.Act x)
    (hi : ∀ U, (F.label x U).Integral (m.obj U).bundle) :
    m.Act x := by
  refine ⟨hr, hx, fun s U => ?_⟩
  rw [hx.projector_app hr]
  exact (hi U).proj s

variable (h : m.Act x)

include h

lemma base : x.Integral m.base.bundle := by
  intro s
  apply Cell.integral_iff_proj.mpr
  change m.base.Integral m.base (x.proj s)
  rw [← h.gen.projector_base]
  exact h.projector s _

lemma label [Nonempty α] (U : S.Obj) :
    (F.label x U).Integral (m.obj U).bundle := by
  intro s
  apply Cell.integral_iff_proj.mpr
  change (m.obj U).Integral (m.obj U) ((F.label x U).proj s)
  rw [← h.gen.projector_app h.rank]
  exact h.projector s U

lemma map [Nonempty α] [Nonempty β] {f : α → β} (hf : Measurable f) :
    m.Act (x.map f) := by
  apply of_label h.rank (h.gen.map hf)
  intro U
  rw [h.gen.label_map h.rank hf]
  exact (h.label U).map hf

lemma pair [Nonempty α] [Nonempty β] [StandardBorelSpace α] [StandardBorelSpace β]
    {y : Label F.base.Cut β} (hy : m.Act y) (hc : x.Comm y) :
    m.Act (x.pair y) := by
  apply of_label h.rank (h.gen.pair hy.gen h.rank hc)
  intro U
  rw [h.gen.label_pair hy.gen h.rank hc]
  exact (h.gen.label_comm hy.gen h.rank hc U).all_pair (Cell.closed_integral _)
    (h.label U) (hy.label U)

variable (s : Set α)

lemma idem : (F.projector x s).Idem := h.gen.idem h.rank s

/-- The event summand, with its canonical generic identification. -/
def event : Form A (F.projector x s).slice :=
  m.slice (h.idem s) (h.projector s)

lemma event_exact (hm : m.Exact) : (h.event s).Exact :=
  m.slice_exact _ _ hm

lemma event_incl : (h.event s).Integral m (F.projector x s).sliceIncl :=
  m.integral_sliceIncl _ _

lemma event_proj : m.Integral (h.event s) (h.idem s).sliceProj :=
  m.integral_sliceProj _ _

variable (U : S.Obj)

lemma event_embeds :
    ((h.event s).obj U).Embeds (m.obj U) ((F.projector x s).sliceIncl.app U) :=
  m.embeds_sliceIncl ..

lemma event_projects :
    (m.obj U).Projects ((h.event s).obj U) ((h.idem s).sliceProj.app U) :=
  m.projects_sliceProj ..

lemma event_base_rank :
    (h.event s).base.bundle.rank = x.mass.real s :=
  h.gen.slice_vol_base h.rank s

lemma event_semistable {r : ℝ} (hm : (m.obj U).bundle.Semistable r) :
    ((h.event s).obj U).bundle.Semistable r := by
  rw [AC.Bundle.semistable_iff_slopes]
  exact ⟨AC.Bundle.Integral.slopesLE (h.event_incl s U)
      (h.event_embeds s U).injective hm.slopesLE,
    AC.Bundle.Integral.slopesGE (h.event_proj s U)
      (h.event_projects s U).surjective hm.slopesGE⟩

lemma event_neutral (hm : m.base.bundle.Neutral) :
    (h.event s).base.bundle.Neutral :=
  h.event_semistable s _ hm

variable [Nonempty α]

lemma event_act :
    (h.event s).Act (F.sublabel x s) :=
  of_label (h.gen.slice_homRank h.rank s) (h.gen.slice h.rank s) fun V =>
    (h.label V).of_mono
      (h.event_embeds s V).integral.lift
      (h.event_embeds s V).injective_lift
      (h.event_embeds s V).strict.lift
      (h.gen.intertwines_sliceIncl_app h.rank s V)

lemma event_len :
    ((h.event s).obj U).bundle.rank = HeckeWeil.AR.len ((F.label x U).ev s) := by
  change ((F.projector x s).fixed.obj U).sub.vol = _
  rw [Obj.Cut.vol_sub, h.gen.fixed_obj h.rank]

lemma event_mass :
    ((h.event s).obj U).mass = (m.obj U).bundle.price ((F.label x U).ev s) := by
  apply WithBot.coe_eq_coe.mp
  rw [(h.event_embeds s U).mass_eq, h.gen.range_sliceIncl h.rank]
  exact (m.obj U).bundle.D.extd_eq ((h.label U).good s)

lemma event_call (r : ℝ) :
    ((h.event s).obj U).bundle.call r = (m.obj U).bundle.D.callOn ((F.label x U).ev s) r := by
  have e := Degree.callBetween_map
    (D := (m.obj U).bundle.D) (E := ((h.event s).obj U).bundle.D)
    (h.event_embeds s U).injective (h.event_embeds s U).deg_map ⊥ ⊤ r
  rw [Obj.Hom.map_bot, Obj.Hom.map_top, h.gen.range_sliceIncl h.rank] at e
  exact e.symm

lemma event_put (r : ℝ) :
    ((h.event s).obj U).bundle.put r = (m.obj U).bundle.D.putOn ((F.label x U).ev s) r := by
  rw [AC.Bundle.put_eq, Degree.putOn_eq, h.event_call, h.event_len]
  exact congrArg (fun a => _ - a + _) (h.event_mass s U)

end Act
end OAI.NumberTheory.BSD.BLex.Form
