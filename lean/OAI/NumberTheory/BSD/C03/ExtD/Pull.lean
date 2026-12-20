module

public import OAI.NumberTheory.BSD.C03.ExtD.Costs
public import OAI.NumberTheory.BSD.Cat.Link
public import OAI.NumberTheory.BSD.Prob.Penalty.Degree
import OAI.NumberTheory.BSD.Cat.LinkCut

/-!
# Pullback of costs along an exact rank-preserving functor

Used after reconstruction. The costs on retained cuts are simply induced
from ambient costs. The degree laws are inherited. If enough optimizers
were kept, then call values agree.
-/

@[expose] public section
noncomputable section

open OAI.NumberTheory.ShaFiniteness Stage OAI.NumberTheory.HeckeWeil.AR OAI.NumberTheory.BSD
open scoped OAI.NumberTheory.ShaFiniteness.AddSeed

variable {G H : Stage} [G.Full] [H.Full] {F : AddFun G H} [F.Exact]

namespace OAI.NumberTheory.ShaFiniteness.Stage.AddFun.Link

variable {X : G.Obj} {Y : H.Obj} (l : F.Link X Y) (D : Degree Y.Cut)

/-- The induced degree. -/
def backDegree : Degree X.Cut where
  reg U := D.reg (l.cut U)
  d U := D.d (l.cut U)
  reg_bot := by rw [l.cut_bot]; exact D.reg_bot
  reg_top := by rw [l.cut_top]; exact D.reg_top
  reg_inf h k := by rw [l.cut_inf]; exact D.reg_inf h k
  reg_sup h k := by rw [l.cut_sup]; exact D.reg_sup h k
  d_bot := by rw [l.cut_bot, D.d_bot]
  supermod h k := by rw [l.cut_inf, l.cut_sup]; exact D.supermod h k
  bdd := by
    obtain ⟨b,h⟩ := D.bdd
    exact ⟨b, fun U => h (l.cut U)⟩
  d_eq_zero h := D.d_eq_zero h

theorem extd_backDegree (U) : (l.backDegree D).extd U = D.extd (l.cut U) := rfl

variable [F.Vol]

private theorem cutDistEq (U V : X.Cut) : dist (l.cut U) (l.cut V) = dist U V := by
  simp only [dist_eq_d1, d1, gap_cut]

theorem closed_backDegree (h : D.Closed) : (l.backDegree D).Closed :=
  Degree.closed_iff_levels.mpr fun s =>
    (h.level s).preimage (isometry_iff_dist_eq.mpr l.cutDistEq).continuous

theorem dense_backDegree (ret : Y.Cut → Prop) (hr : ∀ V, ret V ↔ ∃ U, l.cut U = V)
    (h : ∀ V, ret V → V ∈ closure {V | ret V ∧ D.reg V}) :
    Dense {U | (l.backDegree D).reg U} := by
  intro U
  rw [Metric.mem_closure_iff]
  intro ε hε
  obtain ⟨V, ⟨hrV, hV⟩, hdist⟩ := Metric.mem_closure_iff.mp
    (h (l.cut U) ((hr _).mpr ⟨U, rfl⟩)) ε hε
  obtain ⟨U', rfl⟩ := (hr V).mp hrV
  exact ⟨U', hV, (l.cutDistEq U U').symm.trans_lt hdist⟩

omit [G.Full] [H.Full] in
theorem cost_cut (p : Penalty X.Cut) (U : X.Cut) :
    (p.push l.cut).cost (l.cut U) = p.cost U := by
  rw [Penalty.push_cost]
  simp only [l.gap_cut]
  rfl

theorem penalize_backDegree (p : Penalty X.Cut) :
    (l.backDegree D).penalize p = l.backDegree (D.penalize (p.push l.cut)) := by
  refine Degree.extd_ext _ _ fun U => ?_
  rw [Degree.extd_penalize, l.extd_backDegree, l.extd_backDegree,
      Degree.extd_penalize, l.cost_cut]

theorem call_backDegree_le (t) : (l.backDegree D).call t ≤ D.call t :=
  Degree.call_le _ fun U h => by
    rw [← l.len_cut]
    exact D.le_call h t

theorem call_backDegree (t) (h : ∃ U, D.Opt t (l.cut U)) :
    (l.backDegree D).call t = D.call t := by
  apply le_antisymm (l.call_backDegree_le D t)
  obtain ⟨U, hU⟩ := h
  rw [← hU.eq, l.len_cut]
  exact (l.backDegree D).le_call (x := U) hU.reg t

end OAI.NumberTheory.ShaFiniteness.Stage.AddFun.Link

namespace OAI.NumberTheory.BSD.C03.ExtD.Costs

variable {S : AddSeed} {m : S.Model G} {n : S.Model H}
         (c : Costs n)
         (l : ∀ x, F.Link (m.obj x) (n.obj x))
         (nat : ∀ {x y} (f : x ⟶ₚ y), (l x).map (l y) (m.map f) = n.map f)

include nat in
omit [G.Full] [H.Full] in
theorem cut_prodCut {x y : S.Obj} (U : (m.obj x).Cut) (V : (m.obj y).Cut) :
    (l _).cut (m.prodCut U V) = n.prodCut ((l x).cut U) ((l y).cut V) := by
  rw [m.prodCut_eq_sup, n.prodCut_eq_sup, AddFun.Link.cut_sup,
      (l _).cut_map (l x), (l _).cut_map (l y), nat, nat]

variable [F.Vol]

/-- Pull back costs along an exact rank-preserving functor that transports the
model. -/
def pull : Costs m where
  d x := (l x).backDegree (c.d x)
  closed x := (l x).closed_backDegree _ (c.closed x)
  prod U V := by
    simp only [AddFun.Link.extd_backDegree]
    rw [cut_prodCut l nat, c.prod]
  iso {x y} e U := by
    simp only [AddFun.Link.extd_backDegree]
    rw [(l y).cut_map (l x), m.mapIso_hom, nat, ← n.mapIso_hom, c.iso]

theorem pull_var {x y : S.Obj} (e : m.obj x ≅ₒ m.obj y) (e' : n.obj x ≅ₒ n.obj y)
    (he : (l x).map (l y) e.hom = e'.hom) {L} (h : c.Var x y e' L) :
    (c.pull l nat).Var x y e L := by
  have map (U) : (l y).cut (e.hom.map U) = e'.hom.map ((l x).cut U) := by
    rw [(l y).cut_map (l x), he]
  refine ⟨h.nonneg, ?_, ?_⟩
  · intro U
    change (c.d y).reg ((l y).cut _) ↔ _
    rw [map, h.reg]
    rfl
  · intro U V hU hV
    have a := h.lip ((l x).cut U) ((l x).cut V) hU hV
    rw [← map, ← map, (l x).cutDistEq] at a
    exact a

end OAI.NumberTheory.BSD.C03.ExtD.Costs
