module

public import OAI.NumberTheory.BSD.C06.PLim.Cogen
public import OAI.NumberTheory.BSD.C06.PLim.Width
public import OAI.NumberTheory.BSD.C06.Rename.Lex

/-!
# Transport on width charts

Admission via grids; precomposition with affine width changes.
-/

@[expose] public section
noncomputable section

set_option autoImplicit false

namespace OAI.NumberTheory.ShaFiniteness.Stage.Transport

open BSD BSD.AG RankCircuits.EC Filter

variable {ι : Type*} {C : ι → Stage} {D : Stage} {P : Transport C D}
variable {E : Geo} {I J K : Scope} {S : Set Width} {W U V : Width}
variable {F G : ∀ i, LexMod (widthChart E J) (C i)}
variable {f g : LexMod (widthChart E J) D}

section

variable [stage.GradeAPI] [stage.SetupAPI]

section
variable [P.Exact]
open scoped ComplexOrder

theorem LAdm.of_grid (h : IsGrid J S)
    (a : ∀ W ∈ S, P.adm fun i => (F i).eval W) :
    P.LAdm F :=
  LAdm.of_cogen (h.cogen E) fun _ => a _ (Subtype.property _)

theorem LAdm.of_diagonal
    (a : ∀ W, DiagonalWidthIn J W → W.PD J → (P.adm fun i => (F i).eval W)) :
    P.LAdm F :=
  .of_grid (.pd_diagonal J) (fun W hw => a W hw.1 hw.2)

theorem LAdm.of_cofinal [stage.PDDAPI]
    (a : ∀ W, GoodWidthIn J W → ∃ V, GoodWidthIn J V ∧ W ≤ V ∧
      (P.adm fun i => (F i).eval V)) :
    P.LAdm F :=
  let T := {V // P.adm fun i => (F i).eval V}
  LAdm.of_cogen
    (LexMod.cogen_of_cofinal E J (fun V : T => V.val) fun W h =>
      let ⟨V,v,w,p⟩ := a W h
      ⟨⟨V,p⟩,v,w⟩)
    (fun V => V.property)

variable {u : Ultrafilter ι} {s : ι → ℝ}

theorem Ultra.lAdm_of_grid (p : P.Ultra u s) (h : IsGrid J S)
    (b : ∀ W ∈ S, ∃ r : ℝ, ∀ᶠ i in (u : Filter ι), s i * ((F i).eval W).vol ≤ r) :
    P.LAdm F :=
  .of_grid h fun W hw => p.adm (b W hw)

theorem Ultra.lAdm_of_diagonal (p : P.Ultra u s)
    (b : ∀ W, DiagonalWidthIn J W → W.PD J →
      ∃ r : ℝ, ∀ᶠ i in (u : Filter ι), s i * ((F i).eval W).vol ≤ r) :
    P.LAdm F :=
  .of_diagonal fun W hw wp => p.adm (b W hw wp)

end

namespace LLink
variable [LexCogenAPI] {l : P.LLink F f} {m : P.LLink G g}

theorem relHom.of_grid (h : IsGrid J S)
    {A : ∀ i, (F i).Hom (G i)} {a : f.Hom g}
    (r : ∀ W ∈ S, (l.eval W).relHom (m.eval W) (fun i => (A i).eval W) (a.eval W)) :
    l.relHom m A a :=
  .of_cogen (h.cogen E) (fun j => r _ j.property)

theorem relIso.of_grid (h : IsGrid J S)
    {A : ∀ i, (F i).Iso (G i)} {a : f.Iso g}
    (r : ∀ W ∈ S, (l.eval W).relIso (m.eval W) (fun i => (A i).eval W) (a.eval W)) :
    l.relIso m A a :=
  .of_cogen (h.cogen E) (fun j => r _ j.property)

theorem ext_grid (h : IsGrid J S) {p : P.LLink F f}
    (e : ∀ W ∈ S, l.eval W = p.eval W) : l = p :=
  ext_cogen (h.cogen E) fun j => e _ j.property

end LLink

end

/-! ## Affine changes -/

variable [stage.GradeAPI] {z : Axis → Axis}

theorem LAdm.affine (h : P.LAdm F) (c : WidthAffine I J) :
    P.LAdm (fun i => (F i).change c) :=
  h.pre _

namespace LLink

variable (l : P.LLink F f) (m : P.LLink G g)

omit [stage.GradeAPI] in
theorem rel_evalCongr (h : roundWidth J U = roundWidth J V) :
    (l.eval U).relIso (l.eval V)
      (fun i => (F i).evalCongr h) (f.evalCongr h) :=
  l.rel_map ..

section
variable (c : WidthAffine I J)

abbrev affine : P.LLink (fun i => (F i).change c) (f.change c) :=
  l.pre _

theorem affine_eval (W : Width) : (l.affine c).eval W = l.eval (c.wt W) := rfl

variable {l m}

theorem relHom.affine {A a} (r : l.relHom m A a) :
    (l.affine c).relHom (m.affine c) (fun i => (A i).change c) (a.change c) :=
  r.pre _

theorem relIso.affine {A a} (r : l.relIso m A a) :
    (l.affine c).relIso (m.affine c) (fun i => (A i).change c) (a.change c) :=
  r.pre _

end

abbrev shift (h : GoodWidthIn J U) : P.LLink (fun i => (F i).shift h) (f.shift h) :=
  l.affine (.shift h)

abbrev shrink (h : I ⊆ J) : P.LLink (fun i => (F i).shrink h) (f.shrink h) :=
  l.affine (.incl h)

abbrev rename (h : RenameEq J I z) : P.LLink (fun i => (F i).rename h) (f.rename h) :=
  l.affine h.affine

theorem shift_eval (h : GoodWidthIn J U) (W : Width) : (l.shift h).eval W = l.eval (W + U) :=
  rfl

theorem shrink_eval (h : I ⊆ J) (W : Width) :
    (l.shrink h).eval W = l.eval (pullW (projW I) W) := rfl

theorem rename_eval (h : RenameEq J I z) (W : Width) :
    (l.rename h).eval W = l.eval (pullW (graphW J z).adj W) := rfl

theorem rel_shrinkEval (h : I ⊆ J) (hw : GoodWidthIn I W) :
    ((l.shrink h).eval W).relIso (l.eval W)
      (fun i => (F i).shrinkEval h hw) (f.shrinkEval h hw) :=
  l.rel_evalCongr (congrArg _ hw.2.pullW_proj)

theorem rel_renameEval (h : RenameEq J I z) (hw : W.In J) :
    ((l.rename h).eval (pullW (graphW J z) W)).relIso (l.eval W)
      (fun i => (F i).renameEval h hw) (f.renameEval h hw) :=
  l.rel_evalCongr (congrArg _ (h.adj_pull hw))

section
variable {c : WidthAffine I J} [P.Exact]
include l

omit [stage.GradeAPI] in
theorem changeGood [Nonempty ι] (h : ∀ i, (F i).ChangeGood c W) : f.ChangeGood c W :=
  ⟨(h (Classical.arbitrary _)).valid, fun d => l.good fun i => (h i).good_add d⟩

omit [stage.GradeAPI] in
theorem changeGood_of_eventually [D.Strict] {u : Ultrafilter ι} {s : ι → ℝ} (p : P.Limit u s)
    (h : ∀ᶠ i in (u : Filter ι), (F i).ChangeGood c W) : f.ChangeGood c W :=
  ⟨h.exists.choose_spec.valid, fun d => l.good_of_eventually p (h.mono fun _ g => g.good_add d)⟩
end

variable [EncodeAPI] [stage.SetupAPI] [LexCogenAPI]

theorem rel_changeIdIso :
    (l.affine (.id J)).relIso l (fun i => (F i).changeIdIso) f.changeIdIso := by
  refine .of_grid (.all _) fun W _ => ?_
  simp only [LexMod.changeIdIso_eval]
  exact (l.eval W).rel_refl

theorem rel_changeTransIso (c : WidthAffine K I) (d : WidthAffine I J) :
    ((l.affine d).affine c).relIso (l.affine (c.trans d))
      (fun i => (F i).changeTransIso c d) (f.changeTransIso c d) := by
  refine .of_grid (.all _) fun W _ => ?_
  simp only [LexMod.changeTransIso_eval]
  exact (l.eval (d.wt (c.wt W))).rel_refl

theorem rel_changeMap {c d : WidthAffine I J} (ha : c.A = d.A)
    {x : MarkVal} (hx : x ∈ marks E (d.T - c.T)) :
    (l.affine c).relHom (l.affine d)
      (fun i => (F i).changeMap ha hx) (f.changeMap ha hx) := by
  refine .of_grid (.all _) fun W _ => ?_
  simp only [LexMod.changeMap_eval]
  exact l.rel_act (c.wt W) (d.wt W) x

theorem rel_changeIso {c d : WidthAffine I J} (ha : c.A = d.A) (ht : c.T = d.T) :
    (l.affine c).relIso (l.affine d)
      (fun i => (F i).changeIso ha ht) (f.changeIso ha ht) := by
  refine .of_grid (.all _) fun W _ => ?_
  simp only [LexMod.changeIso_eval]
  exact l.rel_evalCongr (LexMod.round_change ha ht W)

theorem rel_shiftMap (h : GoodWidthIn J U) {x : MarkVal} (hx : x ∈ marks E U) :
    l.relHom (l.shift h)
      (fun i => (F i).shiftMap h hx) (f.shiftMap h hx) := by
  refine .of_grid (.all _) fun W _ => ?_
  simp only [LexMod.shiftMap_eval]
  exact l.rel_act W (W + U) x

end LLink
end OAI.NumberTheory.ShaFiniteness.Stage.Transport
