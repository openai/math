module

public import OAI.NumberTheory.BSD.C03.Strong.Pressure
public import OAI.NumberTheory.BSD.C03.Slope.HN
public import OAI.NumberTheory.BSD.Prob.Penalty.EndpointClosed
public import OAI.NumberTheory.BSD.Cat.Form.PoleDefs
public import OAI.NumberTheory.BSD.C03.Strong.Form
import OAI.NumberTheory.BSD.Prob.Degree.Opt

@[expose] public section
noncomputable section
open OAI.NumberTheory.ShaFiniteness Stage Obj OAI.NumberTheory.HeckeWeil.AR Filter Topology

namespace OAI.NumberTheory.BSD.AC.Map.Link

variable {A A' : AC} {F : Map A A'} [F.G.Vol] [F.PresTilt]
variable {X : A.Bundle} {x : A'.Bundle} (l : F.Link X x)
variable {S T : X.Cut}

theorem capCost_eq (S : X.Cut) (t s : ℝ) :
    capCost len x.D.pressure (l.fiber.cut S) t s = capCost len X.D.pressure S t s := by
  unfold capCost
  rw [l.fiber.len_cut, ← Penalty.one_push, l.pressure]

theorem deg_eq (S : X.Cut) :
    x.deg (l.fiber.cut S) = X.deg S := by
  rw [← Bundle.extd_D, ← Bundle.extd_D]
  apply WithBot.eq_of_forall_coe_le_iff
  intro u
  rw [x.closed_D.le_extd_iff_capCost, X.closed_D.le_extd_iff_capCost]
  simp_rw [l.capCost_eq]

theorem good_iff : x.Good (l.fiber.cut S) ↔ X.Good S := by
  rw [← Bundle.deg_ne_bot, ← Bundle.deg_ne_bot, l.deg_eq]

theorem price_eq (S : X.Cut) :
    x.price (l.fiber.cut S) = X.price S := by
  by_cases h : X.Good S
  · exact WithBot.coe_injective (by rw [← h.deg_eq, ← (l.good h).deg_eq, l.deg_eq])
  · rw [x.price_of_not_good (l.good_iff.not.mpr h), X.price_of_not_good h]

omit [F.G.Vol] in
theorem pressureBetween (hS : X.Good S) (h : S ≤ T) (t : ℝ) (p : Penalty X.Cut) :
    x.D.pressureBetween (l.fiber.cut S) (l.fiber.cut T) t (p.push l.fiber.cut) =
      X.D.pressureBetween S T t p := by
  rw [← x.closed_D.pairLimit_pressure (l.good hS) (l.fiber.cut_mono h),
    ← X.closed_D.pairLimit_pressure hS h]
  unfold pairLimit
  apply congrArg
  funext R
  unfold pairApprox
  rw [← push_pairPen, ← push_pairPen, l.pressure, l.pressure]

section
variable (p : Penalty X.Cut)
local notation "D" => X.D.penalize p
local notation "D'" => x.D.penalize (p.push l.fiber.cut)

omit [F.G.Vol] in
theorem penalize_callBetween (hS : X.Good S) (h : S ≤ T) :
    (D').callBetween (l.fiber.cut S) (l.fiber.cut T) = (D).callBetween S T := by
  funext t
  simpa only [BSD.Degree.pressureBetween, neg_neg] using l.pressureBetween hS h (-t) p

omit [F.G.Vol] in
theorem penalize_lawBetween (hS : X.Good S) (h : S ≤ T) :
    (D').lawBetween (l.fiber.cut S) (l.fiber.cut T) = (D).lawBetween S T :=
  BSD.Degree.lawBetween_congr _ (l.penalize_callBetween p hS h)

theorem penalize_d (hS : X.Good S) :
    (D').d (l.fiber.cut S) = (D).d S := by
  rw [x.D.d_penalize (l.good hS), X.D.d_penalize hS, Bundle.d_D, Bundle.d_D, l.price_eq, l.cost]

theorem penalize_optBetween (hS : X.Good S) {t U} (h : (D).OptBetween S T t U) :
    (D').OptBetween (l.fiber.cut S) (l.fiber.cut T) t (l.fiber.cut U) := by
  refine ⟨l.good h.reg, l.fiber.cut_mono h.lo, l.fiber.cut_mono h.hi, ?_⟩
  rw [l.penalize_d p h.reg, l.penalize_d p hS, l.fiber.len_cut, l.fiber.len_cut,
    l.penalize_callBetween p hS (h.lo.trans h.hi)]
  exact h.eqBetween

omit [F.PresTilt] in
theorem isometry_cut : Isometry l.fiber.cut :=
  Isometry.of_dist_eq fun _ _ => by
    rw [dist_eq_d1, dist_eq_d1, d1_eq, d1_eq, l.fiber.gap_cut, l.fiber.gap_cut]

theorem penalize_strictBetween (hS : X.Good S) (h : S ≤ T) (t : ℝ) :
    l.fiber.cut ((D).strictBetween S T t) =
      (D').strictBetween (l.fiber.cut S) (l.fiber.cut T) t := by
  have d := X.closed_D.penalize p
  have e := x.closed_D.penalize (p.push l.fiber.cut)
  have hx := d.opt_strictBetween hS h
  refine tendsto_nhds_unique
    ((l.isometry_cut.continuous.tendsto _).comp (d.tendsto_optBetween_right hS h hx t))
    (e.tendsto_optBetween_right (l.good hS) (l.fiber.cut_mono h) ?_ t)
  exact fun r => l.penalize_optBetween p hS (hx r)

theorem penalize_strict (t : ℝ) :
    l.fiber.cut ((D).strict t) = (D').strict t := by
  simpa using
    l.penalize_strictBetween p X.good_bot le_top t

theorem penalize_weakBetween (hS : X.Good S) (h : S ≤ T) (t : ℝ) :
    l.fiber.cut ((D).weakBetween S T t) =
      (D').weakBetween (l.fiber.cut S) (l.fiber.cut T) t := by
  have d := X.closed_D.penalize p
  have e := x.closed_D.penalize (p.push l.fiber.cut)
  have hx := d.opt_strictBetween hS h
  refine tendsto_nhds_unique
    ((l.isometry_cut.continuous.tendsto _).comp (d.tendsto_optBetween_left hS h hx t))
    (e.tendsto_optBetween_left (l.good hS) (l.fiber.cut_mono h) ?_ t)
  exact fun r => l.penalize_optBetween p hS (hx r)

theorem penalize_weak (t : ℝ) :
    l.fiber.cut ((D).weak t) = (D').weak t := by
  simpa using
    l.penalize_weakBetween p X.good_bot le_top t

end

omit [F.G.Vol] in
theorem callBetween_eq (hS : X.Good S) (h : S ≤ T) :
    x.D.callBetween (l.fiber.cut S) (l.fiber.cut T) = X.D.callBetween S T := by
  simpa using l.penalize_callBetween 0 hS h

omit [F.G.Vol] in
theorem lawBetween_eq (hS : X.Good S) (h : S ≤ T) :
    x.D.lawBetween (l.fiber.cut S) (l.fiber.cut T) = X.D.lawBetween S T := by
  simpa using l.penalize_lawBetween 0 hS h

theorem cut_strictBetween (hS : X.Good S) (h : S ≤ T) (t : ℝ) :
    l.fiber.cut (X.D.strictBetween S T t) = x.D.strictBetween (l.fiber.cut S) (l.fiber.cut T) t := by
  simpa using l.penalize_strictBetween 0 hS h t

theorem cut_strict (t : ℝ) : l.fiber.cut (X.strict t) = x.strict t := by
  simpa using l.penalize_strict 0 t

theorem rel_strict (t : ℝ) : l.fiber.relCut (X.strict t) (x.strict t) :=
  l.cut_strict t

theorem rel_objStrict (t : ℝ) : l.obj.relCut (X.objStrict t) (x.objStrict t) :=
  l.rel_sat (l.rel_strict t) (X.good_strict t)

theorem cut_objStrict (t : ℝ) : l.obj.cut (X.objStrict t) = x.objStrict t :=
  (l.rel_objStrict t).eq

theorem cut_weakBetween (hS : X.Good S) (h : S ≤ T) (t : ℝ) :
    l.fiber.cut (X.D.weakBetween S T t) = x.D.weakBetween (l.fiber.cut S) (l.fiber.cut T) t := by
  simpa using l.penalize_weakBetween 0 hS h t

theorem cut_weak (t : ℝ) : l.fiber.cut (X.weak t) = x.weak t := by
  simpa using l.penalize_weak 0 t

theorem rel_weak (t : ℝ) : l.fiber.relCut (X.weak t) (x.weak t) :=
  l.cut_weak t

theorem rel_objWeak (t : ℝ) : l.obj.relCut (X.objWeak t) (x.objWeak t) :=
  l.rel_sat (l.rel_weak t) (X.good_weak t)

theorem cut_objWeak (t : ℝ) : l.obj.cut (X.objWeak t) = x.objWeak t :=
  (l.rel_objWeak t).eq

include l in
private theorem mass_eq' : x.mass = X.mass := by
  simpa using l.price_eq ⊤

variable {Y : A.Bundle} {y : A'.Bundle} (m : F.Link Y y)
variable {f : X.fiber ⟶ₒ Y.fiber} {f' : x.fiber ⟶ₒ y.fiber}
variable (h : l.fiber.relHom m.fiber f f')
include h

omit [F.G.Vol] [F.PresTilt] in
private theorem cut_graph :
    (l.prod m).fiber.cut f.graph = f'.graph := h.graph

theorem integral_iff : x.Integral y f' ↔ X.Integral Y f := by
  rw [Bundle.integral_iff_graph, Bundle.integral_iff_graph, ← l.cut_graph m h,
    (l.prod m).deg_eq, l.mass_eq']

theorem rational_iff : x.Rational y f' ↔ X.Rational Y f := by
  rw [Bundle.rational_iff, Bundle.rational_iff, ← l.cut_graph m h, (l.prod m).good_iff]

theorem paid_iff {k : ℝ} : x.Paid y f' k ↔ X.Paid Y f k := by
  rw [Bundle.paid_iff_deg, Bundle.paid_iff_deg, ← l.cut_graph m h,
    (l.prod m).deg_eq, l.mass_eq']

theorem pole_eq : x.pole y f' = X.pole Y f := by
  classical
  simp only [Bundle.pole, l.rational_iff m h, ← l.cut_graph m h, (l.prod m).price_eq, l.mass_eq']

theorem poleOn_eq (S : X.Cut) :
    x.poleOn y f' (l.fiber.cut S) = X.poleOn Y f S := by
  have e : (l.prod m).fiber.cut (f.graphOn S) = f'.graphOn (l.fiber.cut S) :=
    h.graphOn (l.fiber.rel_cut _)
  rw [Bundle.poleOn, Bundle.poleOn, l.price_eq, ← e, (l.prod m).price_eq]

end OAI.NumberTheory.BSD.AC.Map.Link

namespace OAI.NumberTheory.BSD.AC.Map

variable {A A' : AC} {F : Map A A'} [F.G.Vol] [F.PresTilt]
variable {X Y : A.G.Obj} {x y : A'.G.Obj}
variable {g : F.G.Link X x} {k : F.G.Link Y y}
variable {L N : A.Form X} {M : A.Form Y} {l n : A'.Form x} {m : A'.Form y}

namespace relForm

theorem integral_iff (hl : F.relForm g L l) (hm : F.relForm k M m) {f f'}
    (h : g.relHom k f f') :
    l.Integral m f' ↔ L.Integral M f :=
  hl.link.integral_iff hm.link h

theorem le_iff (hl : F.relForm g L l) (hn : F.relForm g N n) :
    l ≤ n ↔ L ≤ N :=
  hl.integral_iff hn g.rel_id

theorem eq_iff (hl : F.relForm g L l) (hn : F.relForm g N n) :
    l = n ↔ L = N := by
  rw [le_antisymm_iff, hl.le_iff hn, hn.le_iff hl, ← le_antisymm_iff]

end relForm

variable (F g)

theorem mapForm_le_mapForm :
    F.mapForm g L ≤ F.mapForm g N ↔ L ≤ N :=
  (F.rel_mapForm g L).le_iff (F.rel_mapForm g N)

theorem injective_mapForm : Function.Injective (F.mapForm g) :=
  fun {L N} => ((F.rel_mapForm g L).eq_iff (F.rel_mapForm g N)).mp

end OAI.NumberTheory.BSD.AC.Map
