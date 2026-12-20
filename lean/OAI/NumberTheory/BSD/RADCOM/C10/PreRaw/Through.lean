module
public import OAI.NumberTheory.BSD.RADCOM.C10.PreRaw.Live
import OAI.NumberTheory.BSD.RADCOM.C09.Chart.Slice

/-!
# Presentations carry visibility, bundle and witness data along their arrows
-/

public noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.C10
open Sheet Diag OAI.NumberTheory.HeckeWeil.AR
open scoped Quaternion

set_option linter.unusedSectionVars false

variable [UPTheory]
namespace Engine
variable [Pack.Theory.{1}] [Coh.ChartTheory]
variable {C C' J A : Type} [Fintype C] [Fintype C'] [Fintype J] [Fintype A]
variable {E : Engine}
open Cfg

namespace Live
variable [Nonempty C] [Nonempty A]
    {p q : E.P C} {a : A ↪ C}
    (h : E.Live p a) (k : E.Live q a)
    {f : E.D.G.Arr} {u : E.D.G.Cut}

include h k

theorem vis_map (hf : p.Arrow q f) (hu : E.Vis p u) : E.Vis q (f.map u) := by
  refine ⟨?_, ?_⟩
  · rw [← hf.on.tgt]; wt
  obtain ⟨g,hg,r⟩ := hf
  rw [r.pull_map]
  exact (E.law.read a q.y).visible_sup (E.law.vis_map hg hu.2) k.lo.visible

theorem vis_comap (hf : p.Arrow q f) (hu : E.Vis q u) : E.Vis p (f.comap u) := by
  refine ⟨?_, ?_⟩
  · rw [← hf.on.src]; wt
  obtain ⟨g,hg,r⟩ := hf
  rw [r.pull_comap]
  exact (E.law.read a p.y).visible_inf (E.law.vis_comap hg hu.2) h.hi.visible

section
variable {c} {x} (hx : E.At a c x)
include hx

theorem integral (hf : p.Arrow q f) (t) :
    E.D.chart.Integral (E.obj p c t) (E.obj q c t) f :=
  let ⟨_,hg,r⟩ := hf
  (h.obj hx t).integral (Coh.chart_law _) (k.obj hx t) r (E.coeff hg c t)

theorem isom (hf : p.Isom q f) (t) : E.D.chart.Isom (E.obj p c t) (E.obj q c t) f :=
  (h.integral k hx hf.hom t).isom_of_inv (Coh.chart_law _) hf.iso (k.integral h hx hf.inv t)

variable (hc : ∀ i, (c i).IsH)
include hc

theorem graph (hf : p.Arrow q f) (t) : (E.pack p c t).Graph (E.pack q c t) f :=
  let ⟨_,hg,r⟩ := hf
  (h.pack hx hc t).over (k.pack hx hc t) r (E.packs_coeff hg c t)

theorem pack_isom (hf : p.Isom q f) (t) : (E.pack p c t).Isom (E.pack q c t) f :=
  ⟨⟨h.graph k hx hc hf.hom t,
    by rw [h.tgt hx hc, k.tgt hx hc]; exact (h.isom k hx hf t).toTight⟩,
   hf.iso⟩

end

theorem map (hf : p.Arrow q f) (hu : E.Regular p a u) : E.Regular q a (f.map u) :=
  k.regular (h.vis_map k hf hu.vis) fun x =>
    let t := E.atH a x
    (h.integral k t hf 0).map (Coh.chart_law _) (h.reg t hu _)

theorem comap (hf : p.Arrow q f) (hu : E.Regular q a u) : E.Regular p a (f.comap u) :=
  h.regular (h.vis_comap k hf hu.vis) fun x =>
    let t := E.atH a x
    (h.integral k t hf 0).comap (Coh.chart_law _) (k.reg t hu _)

section Same
variable {X : E.D.G.Ob} (i : p.Isom q X.id) {c} {x}
include i

theorem vis_iff : E.Vis p u ↔ E.Vis q u := by
  have t := i.hom.on
  constructor
  · intro hu; have v := h.vis_map k i.hom hu
    rw [Ob.map_id, inf_of_le_left (show u ≤ X.full from (show X = _ from t.src).symm ▸ hu.1)] at v; exact v
  · intro hu; have v := h.vis_comap k i.hom hu
    rw [Ob.comap_id, inf_of_le_left (show u ≤ X.full from (show X = _ from t.tgt).symm ▸ hu.1)] at v; exact v

theorem eq_obj (hx : E.At a c x) (t) :
    E.obj p c t = E.obj q c t := by
  have l := h.isom k hx i t
  exact Coh.chart_isom_eq E.D ((show X = E.D.η.ob _ from l.on.src) ▸ l)

theorem same_pack (hx : E.At a c x) (hc : ∀ j, (c j).IsH) (t) :
    (E.pack p c t).Same (E.pack q c t) := by
  have l := h.pack_isom k hx hc i t
  exact Pack.Same.of_isom ((show X = _ from l.graph.on.src) ▸ l)

theorem same_v (g) : (E.vertical p a g).Same (E.vertical q a g) := by
  have r (u) : E.Regular p a u ↔ E.Regular q a u := by
    constructor
    · intro hu
      refine k.regular ((h.vis_iff k i).mp hu.vis) (fun x => ?_)
      rw [← h.eq_obj k i (E.atH a x)]
      exact h.reg (E.atH a x) hu _
    · intro hu
      refine h.regular ((h.vis_iff k i).mpr hu.vis) (fun x => ?_)
      rw [h.eq_obj k i (E.atH a x)]
      exact k.reg (E.atH a x) hu _
  refine ⟨r, fun hu => HMat.eq_of_quad fun x => ?_⟩
  rw [h.degree (E.atH a x) g hu, k.degree (E.atH a x) g ((r _).mp hu),
    h.eq_obj k i (E.atH a x)]

end Same

omit k in
theorem move (hf : f.src = p.s.obj) (i : f.Iso) : E.Live (p.move f) a := by
  refine ⟨(Pr.On.move ⟨h.toGood,rfl⟩ ⟨hf,rfl⟩ i).toGood, ?_, h.hi⟩
  change (E.S.read a p.y).OK (p.s.postObj f).lo
  rw [h.slice.lo_postObj_iso hf i]
  exact h.lo

end Live
end Engine
end OAI.NumberTheory.BSD.RADCOM.C10
