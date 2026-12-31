module

public import OAI.NumberTheory.Langlands.AG.ChowBuild.Relative
public import OAI.NumberTheory.Langlands.AG.ChowBuild.QOps
public import OAI.NumberTheory.Langlands.AG.ChowHomotopy

import OAI.NumberTheory.Langlands.AG.Coordinates
import OAI.NumberTheory.Langlands.AG.Rep

/-!
# Extending flat operations
-/

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Limits

namespace OAI.NumberTheory.Langlands.AG

namespace ChowBuild

open Space

variable {k : Type} [Field k]
variable {X Y Z S T U : Space k}

variable [ChowField k] [TowerAPI k]

lemma approx_basis [BM (Space k)] [Biv (Space k)] [ChowModelAPI k] :
    TestBasis (Approximable (k := k)) := by
  intro T _
  obtain ⟨_,a,⟨Y,_,rfl⟩,ha⟩ := perfection_basis k (ringChar k) T
  exact ⟨_,a,TowerAPI.perf Y,ha⟩

/-- Our relative class of maps. -/
structure RFlat (b : Bool) (f : Y ⟶ X) (d : ℕ) : Prop where
  zar : RelZariski f
  staged : Staged b f d

namespace RFlat

variable {b : Bool} {f : Y ⟶ X} {d : ℕ}

omit [ChowField k] [TowerAPI k] in
lemma flat (h : RFlat true f d) : RFlat false f d := ⟨h.zar,h.staged.of_smooth⟩

omit [ChowField k] [TowerAPI k] in
lemma base (h : RFlat b f d)
    {u : T ⟶ X} {v : U ⟶ Y} {g : U ⟶ T} (sq : IsPullback v g f u) :
    RFlat b g d :=
  ⟨h.zar.base sq,h.staged.base sq⟩

lemma rep [BM (Space k)] [ChowModelAPI k] (h : RFlat b f d) : BRep f := by
  apply ChowModelAPI.rep_test (ringChar k) h.zar
  intro T U _ u v g sq
  obtain ⟨t⟩ := TowerAPI.perf T
  obtain ⟨s,-⟩ := h.staged t sq
  have := (h.zar.base sq).dom
  exact s.pe.good_iff.mpr inferInstance

variable [Refinement k]

lemma comp {g : Z ⟶ Y} {e} (hg : RFlat b g e) (hf : RFlat b f d) :
    RFlat b (g ≫ f) (e + d) :=
  ⟨hg.zar.comp hf.zar,hg.staged.comp hf.staged⟩

lemma qp_iff [QP X] : RFlat b f d ↔ QP Y ∧ Quality b f d := by
  refine ⟨fun h => staged_iff.mp h.staged, fun h => ⟨?_,staged_iff.mpr h⟩⟩
  exact h.2.flat.representable.relZariski

end RFlat

variable [ChowBM k] [BMLibrary k] [Biv (Space k)] {f : Y ⟶ X}

/-- Orientation presented by a QP model. -/
def FlatModel (α : Op f) : Prop :=
  ∃ (T U : Space k) (_ : QP T) (_ : QP U)
    (g : U ⟶ T) (u : X ⟶ T) (v : Y ⟶ U)
    (sq : IsPullback v f g u) (d : ℕ),
    Quality false g d ∧ α = (qFlat g d).base sq

def flatSpec (f : Y ⟶ X) : Op.Spec f :=
  fun _ _ _ _ _ _ α => FlatModel α

def rflat (f : Y ⟶ X) : Op f := (flatSpec f).glue


variable {α β : Op f} {d : ℕ}

omit [TowerAPI k] in
lemma FlatModel.base (h : FlatModel α)
    {u : T ⟶ X} {v : U ⟶ Y} {g : U ⟶ T} (sq : IsPullback v g f u) :
    FlatModel (α.base sq) := by
  obtain ⟨_,_,_,_,_,_,_,p,_,q,rfl⟩ := h
  exact ⟨_,_,inferInstance,inferInstance,_,_,_,sq.paste_horiz p,_,q,Op.base_base ..⟩

variable [Refinement k] [QOps k]

lemma FlatModel.stage (h : FlatModel α) (t : Tower X) :
    ∃ (s : t.Stage f) (d : ℕ), Quality false s.g d ∧
      α = (qFlat s.g d).base s.sq := by
  obtain ⟨_,_,_,_,_,_,_,p,_,q,rfl⟩ := h
  obtain ⟨s,_,_,sq,rfl,rfl,w⟩ := q.makeStage t p
  exact ⟨s,_,w,by rw [← qFlat_base q.flat q.dim sq,Op.base_base]⟩

omit [TowerAPI k] in
lemma Tower.Stage.Refine.eq_flat {t : Tower X} {s r : t.Stage f}
    (h : r.Refine s) (q : Quality false s.g d) :
    (qFlat r.g d).base r.sq = (qFlat s.g d).base s.sq := by
  simpa only [Op.base_base, h.comp, t.limit.comm] using
    congrArg (fun a => a.base r.sq) (qFlat_base q.flat q.dim h.sq).symm

omit [TowerAPI k] [Refinement k] [QOps k] in
lemma qFlat_unique [QP X] [QP Y] (q : Quality false f d)
    {e} (r : Quality false f e) : qFlat f d = qFlat f e := by
  by_cases h : Nonempty Y.Pt
  · rw [q.dim.unique r.dim q.flat.representable h.some]
  apply Op.ext
  intro T U _ _ v _ sq _
  have := BMLaws.rep_good f sq
  have z (x : CH U) : x = 0 := by
    induction x using ch_induction with
    | cl y => exact False.elim (h ⟨ptMap v y⟩)
    | _ => simp [*]
  exact (z _).trans (z _).symm

lemma FlatModel.unique (h : FlatModel α) (k : FlatModel β) (t : Tower X) :
    α = β := by
  obtain ⟨s,d,q,rfl⟩ := h.stage t
  obtain ⟨r,e,p,rfl⟩ := k.stage t
  obtain ⟨_,a,⟨b⟩⟩ := TowerAPI.compare s r
  rw [← a.eq_flat q, ← b.eq_flat p, qFlat_unique (q.base a.sq) (p.base b.sq)]

lemma RFlat.solution (h : RFlat false f d) :
    (flatSpec f).Solution (rflat f) := by
  refine Op.Spec.Enough.solution (Op.Spec.enough_of_basis approx_basis ?_) h.rep
  rintro T U u v p sq ⟨t⟩
  obtain ⟨s,q⟩ := h.staged t sq
  have e : FlatModel ((qFlat s.g d).base s.sq) :=
    ⟨_,_,inferInstance,inferInstance,_,_,_,s.sq,_,q,rfl⟩
  exact ⟨_,e,fun _ _ _ _ _ _ _ _ l _ _ _ a => FlatModel.unique (FlatModel.base a l) e t⟩

lemma rflat_base (h : RFlat false f d)
    {u : T ⟶ X} {v : U ⟶ Y} {g : U ⟶ T} (sq : IsPullback v g f u) :
    (rflat f).base sq = rflat g := by
  apply approx_basis.ext (h.base sq).rep
  rintro _ _ _ _ _ q ⟨t⟩
  obtain ⟨s,p⟩ := h.staged t (q.paste_horiz sq)
  have e : FlatModel ((qFlat s.g d).base s.sq) :=
    ⟨_,_,inferInstance,inferInstance,_,_,_,s.sq,_,p,rfl⟩
  rw [Op.base_base,h.solution _ e,(h.base sq).solution _ e]

lemma Quality.rflat [QP X] [QP Y] (q : Quality false f d) :
    rflat f = qFlat f d := by
  have h : RFlat false f d := RFlat.qp_iff.mpr ⟨inferInstance,q⟩
  have e : FlatModel (qFlat f d) :=
    ⟨_,_,inferInstance,inferInstance,_,_,_,.id_horiz f,_,q,(Op.base_id _).symm⟩
  exact (Op.base_id _).symm.trans (h.solution _ e)

variable (k) in
/-- Specification for our flat orientation. -/
class MatchFlat [Orientation k] : Prop where
  flat {X Y : Space k} {f : Y ⟶ X} {d} : BFlat f d ↔ RFlat false f d
  smooth {X Y : Space k} {f : Y ⟶ X} {d} : BSmooth f d ↔ RFlat true f d
  op {X Y : Space k} (f : Y ⟶ X) : flatOp f = rflat f

end ChowBuild
end OAI.NumberTheory.Langlands.AG
