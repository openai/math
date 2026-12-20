module
public import OAI.NumberTheory.BSD.RADCOM.C10.PreRaw.Whole
public import OAI.NumberTheory.BSD.RADCOM.Pressure.SlicedDefs
import OAI.NumberTheory.BSD.RADCOM.C09.Chart.Slice
import OAI.NumberTheory.BSD.RADCOM.C03.Loc.ShiftSat
import OAI.NumberTheory.BSD.RADCOM.Pressure.PinLimit
import OAI.NumberTheory.BSD.RADCOM.Cat.Slice.Length

/-!
# Reading a presentation in horizontal configurations

At any active slots, any probe can be tested as an actual bundle degree.
This holds for arbitrary choices of configurations giving that probe
(with zeros elsewhere). Pinning, i.e. penalties with large weights,
recovers agreement at **visible** cuts.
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
variable [Nonempty C] [Nonempty A]
open Cfg

variable (E : Engine)

theorem atH (a : A ↪ C) (x : QCol A) :
    E.At a (allH (pad a x)) x :=
  probe_allH _ _

theorem atV (a : A ↪ C) (x : QCol A) :
    E.At a (allV (pad a x)) x :=
  probe_allV _ _

theorem atBlank (a : A ↪ C) : E.At a 0 0 := by
  unfold At pad; simp

theorem whole_shift (y : E.Φ.Link) (c : C → E.Mode) (t) :
    (E.D.D (E.whole y c t)).Same
      ((E.D.D (E.r.letterObj c (E.ext y))).shift t) := by
  unfold whole
  refine ⟨fun _ => Coh.Place.reg_shift .., fun h => ?_⟩
  have k := (E.D.place none).deg_shift t ((Coh.Place.reg_shift _ _).mp h)
  rw [Coh.place_weight, one_mul] at k
  exact k

theorem whole_h (y : E.Φ.Link) (a : A ↪ C) (x : QCol A) (t) :
    (E.D.D (E.whole y (allH (pad a x)) t)).Same (((E.S.read a y).h x).shift t) := by
  have h := E.whole_shift y (allH (pad a x)) t
  rw [E.seated.degree] at h
  exact h

theorem whole_pressure {y : E.Φ.Link} {a : A ↪ C} {x} {c} (hx : E.At a c x)
    {I : Type} [Fintype I] {p : Pens I E.D.G.Cut} (hp : p.Nonneg)
    (hv : ∀ i, E.S.Vis C y (p.tgt i)) (t u : ℝ) :
    (E.D.D (E.whole y c t)).P p u = ((E.S.read a y).h x).P p (u + t) := by
  rw [(E.whole_shift ..).P_eq, Deg.P_shift, E.seated.pressure c hp hv, show probe _ _ = _ from hx]
  rfl

theorem whole_good (y : E.Φ.Link) (c : C → E.Mode) (t) :
    (E.D.D (E.whole y c t)).Good :=
  Coh.chart_closed E.D (E.form y c t).bundle

theorem whole_agrees {a : A ↪ C} {y u} (hu : (E.S.read a y).OK u)
    {x} {c} (hx : E.At a c x) (t : ℝ) :
    (E.D.D (E.whole y c t)).Reg u ∧
    (E.D.D (E.whole y c t)).deg u =
      ((E.S.read a y).q u).quad x + t * len u := by
  have h := E.whole_h y a x t
  have hr := (h.iff u).mpr (hu.reg x)
  have n : (E.D.D (E.whole y c t)).Reg u ∧
      -(E.D.D (E.whole y c t)).deg u =
        -(E.D.D (E.whole y (allH (pad a x)) t)).deg u := by
    apply (E.whole_good y c t).closedLaw.tendsto_pinCost_diag_iff.mp
    refine ((E.whole_good ..).tendsto_pinCost_diag hr).congr' ?_
    filter_upwards [Filter.eventually_ge_atTop (0 : ℝ)] with s hs
    have nn := (Pens.single_nonneg _ u).mpr (add_nonneg hs hs)
    rw [Deg.pinCost, Deg.pinCost, E.whole_pressure (E.atH a x) nn (fun _ => hu.visible),
      E.whole_pressure hx nn (fun _ => hu.visible)]
  refine ⟨n.1, ?_⟩
  rw [neg_inj.mp n.2, h.eq hr, Deg.deg_shift, (E.law.read a y).quadratic hu x]

theorem live_of {p : E.P C} (h : p.Good) {a : A ↪ C}
    (lo : E.S.Vis C p.y p.s.lo) (hi : E.S.Vis C p.y p.s.hi)
    (ok : ∀ x, E.D.chart.SliceOK (E.whole p.y (allH (pad a x)) 0) p.s) : E.Live p a :=
  ⟨h, ⟨lo, fun x => ((E.whole_h p.y a x 0).iff _).mp (ok x).lo⟩,
    ⟨hi, fun x => ((E.whole_h p.y a x 0).iff _).mp (ok x).hi⟩⟩

variable {E}

theorem Regular.vis {p : E.P C} {a : A ↪ C} {u} (h : E.Regular p a u) : E.Vis p u :=
  ⟨h.1,h.2.visible⟩

namespace Live

variable {a : A ↪ C} {p : E.P C} (h : E.Live p a) {x : QCol A} {c} (hx : E.At a c x)
include h

section
include hx

theorem ok (t) : E.D.chart.SliceOK (E.whole p.y c t) p.s :=
  ⟨h.slice, h.host.trans (E.form p.y c t).eta.symm,
    (E.whole_agrees h.lo hx t).1, (E.whole_agrees h.hi hx t).1⟩

theorem obj (t) : E.D.chart.Sliced (E.whole p.y c t) p.s (E.obj p c t) :=
  (Coh.chart_full E.D).slice (Coh.chart_law E.D) (h.ok hx t)

theorem form (t) : E.D.Form (E.obj p c t) p.s.obj :=
  let k := h.obj hx t
  ⟨k.ok_tgt,k.obj.symm⟩

theorem sliced (t) : (E.D.D (E.whole p.y c t)).Sliced p.s (E.D.D (E.obj p c t)) :=
  (h.obj hx t).sliced (Coh.chart_law E.D)

theorem reg {u} (hu : E.Regular p a u) (t) : (E.D.D (E.obj p c t)).Reg u :=
  ((h.sliced hx t).reg _).mpr ⟨hu.1, (E.whole_agrees hu.2 hx _).1⟩

theorem degree (g) {u} (hu : E.Regular p a u) :
    ((E.vertical p a g).deg u).quad x = (E.D.D (E.obj p c (-g.quad x))).deg u := by
  rw [(h.sliced hx _).deg (h.reg hx hu _), (E.whole_agrees hu.2 hx _).2, (E.whole_agrees h.lo hx _).2]
  dsimp only [vertical]
  rw [HMat.sub_quad, HMat.sub_quad, HMat.smul_quad, h.slice.len_pull hu.1]
  ring

variable (hc : ∀ i, (c i).IsH)
include hc

theorem pack_ok (t) : (E.packs p.y c t).SliceOK p.s :=
  ⟨h.slice, h.host.trans (E.packs_base ..).symm,
    E.packs_wit hc hx h.lo t, E.packs_wit hc hx h.hi t⟩

theorem pack (t) : (E.packs p.y c t).Sliced p.s (E.pack p c t) :=
  (h.pack_ok hx hc t).sliced

theorem tgt (t) : (E.pack p c t).tgt = E.obj p c t := by
  rw [(h.pack hx hc t).tgt, E.packs_tgt p.y hc]
  rfl

theorem wit {u} (hu : E.Regular p a u) (t) : (E.pack p c t).Wit u :=
  ((h.pack hx hc t).pull_iff hu.1).mp (E.packs_wit hc hx hu.2 t)

end

theorem nl : (E.pack p 0 0).NL :=
  (h.pack_ok (E.atBlank a) (fun _ => trivial) 0).nl (E.packs_nl ..)

theorem out {u} (hu : E.Vis p u) : (E.pack p 0 0).Wit u :=
  ((h.pack (E.atBlank a) (fun _ => trivial) 0).pull_iff hu.1).mp (E.packs_out hu.2 0)

theorem regular {u} (hv : E.Vis p u)
    (hr : ∀ x, (E.D.D (E.obj p (allH (pad a x)) 0)).Reg u) : E.Regular p a u :=
  ⟨hv.1,hv.2,fun x =>
    ((E.whole_h p.y a x 0).iff _).mp (((h.sliced (E.atH a x) 0).reg u).mp (hr x)).2⟩

end Live
end Engine
end OAI.NumberTheory.BSD.RADCOM.C10
