module
public import OAI.NumberTheory.BSD.RADCOM.C05.Sat.Service
import OAI.NumberTheory.BSD.RADCOM.Cat.Pullback.Basic
import OAI.NumberTheory.BSD.RADCOM.Cat.Length.Basic
import OAI.NumberTheory.BSD.RADCOM.C04.Wall.Domain

/-!
# Lex trials as complexes

`Trial.Valid.cases_shape`: reduce any valid trial to a path or a fork
on active edges.

`Trial.Valid.complex`: a valid trial always gives
a complex on smooth grids.

`Smooth.regular`, `cuts` to recover regularity and cuts from lex
on all trials.
-/

@[expose] public noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.C05.Sat

open Sheet
open scoped Classical

variable {T : Tower} {C : Sheet}

namespace Line

open Arr OAI.NumberTheory.HeckeWeil.AR

/-- Consecutive arrows compose to zero. -/
structure Complex (l : Line C) : Prop where
  mid : l.f.tgt = l.g.src
  le : l.f.im ≤ l.g.ker

variable {l : Line C}

lemma Complex.of_comp (mid : l.f.tgt = l.g.src)
    (e : l.g ⊚ l.f = l.f.src.zero l.g.tgt) : l.Complex := by
  refine ⟨mid, ?_⟩
  rintro _ ⟨x, -, rfl⟩
  exact mem_ker.mpr ⟨by wt, congr_apply e x⟩

lemma Complex.comp (h : l.Complex) : l.g ⊚ l.f = l.f.src.zero l.g.tgt := by
  refine Arr.ext rfl rfl fun x => (mem_ker.mp (h.le ?_)).2
  exact l.f.apply_mem_im x

lemma Lex.complex (h : l.Lex) : l.Complex := ⟨h.2.mid, h.2.eq.le⟩

lemma complex_fork {f g h k : C.Arr}
    (mid : f.tgt = h.src) (mid' : g.tgt = k.src) (e : h ⊚ f = k ⊚ g) :
    (fork f g h k).Complex :=
  ⟨by simp [fork, mid, mid'], IsPullback.im_pair_le mid mid' e⟩

variable [C.Length]

lemma Complex.nonneg (h : l.Complex) : 0 ≤ l.defect :=
  add_nonneg l.f.ker.len_nonneg (sub_nonneg.mpr (len_mono h.le))

lemma Lex.defect (h : l.Lex) : l.defect = 0 := by
  have hm : l.f.ker = ⊥ := h.1
  simp [Line.defect, hm, h.2.eq]

lemma Complex.lex [C.Ranked] (h : l.Complex) (e : l.defect = 0) : l.Lex := by
  obtain ⟨a,b⟩ := (add_eq_zero_iff_of_nonneg l.f.ker.len_nonneg
    (sub_nonneg.mpr (len_mono h.le))).mp e
  exact ⟨Cut.len_eq_zero.mp a, h.mid, eq_of_len_eq h.le (sub_eq_zero.mp b).symm⟩

end Line

variable {D : GridDom} {F G : Face} {A B : HMat ℕ} {r : Trial T}

/-- Active edge with specified endpoints. -/
structure OnEdge (D : GridDom) (e : Grid.Edge T) (F : Face) (A : HMat ℕ)
    (G : Face) (B : HMat ℕ) : Prop where
  active : D.Active e
  srcF : e.srcF = F := by rfl
  srcA : e.srcA = A := by rfl
  tgtF : e.tgtF = G := by rfl
  tgtA : e.tgtA = B := by rfl

variable {e : Grid.Edge T} {W Z : Grid T C}

lemma OnEdge.on (h : OnEdge D e F A G B) (ht : W.Typed D) :
    W.arrow e :ₒ W.X F A ⟶ W.X G B := by
  rcases h with ⟨a,rfl,rfl,rfl,rfl⟩
  exact ht a

lemma OnEdge.comm (h : OnEdge D e F A G B)
    {f : Face → HMat ℕ → C.Arr} (hf : W.Hom D Z f) :
    f G B ⊚ W.arrow e = Z.arrow e ⊚ f F A := by
  rcases h with ⟨a,rfl,rfl,rfl,rfl⟩
  exact hf.comm a

/-- Case reduction for valid trials, useful for functoriality. -/
lemma Trial.Valid.cases_shape (h : r.Valid D F) (hd : D.Closed)
    {P : Prop}
    (path : ∀ {G A B i j}, D.Node F → D.Node G → D.Valid A → D.Valid B →
      OnEdge D i F A F B → OnEdge D j F B G B →
      (∀ {C} (W : Grid T C), r.line W F = ⟨W.arrow i, W.arrow j⟩) → P)
    (fork : ∀ {A B B' X i j k l}, D.Node F → D.Valid A → D.Valid B →
      D.Valid B' → D.Valid X →
      OnEdge D i F A F B → OnEdge D j F A F B' →
      OnEdge D k F B F X → OnEdge D l F B' F X →
      (∀ {C} (W : Grid T C), r.line W F =
        .fork (W.arrow i) (W.arrow j) (W.arrow k) (W.arrow l)) → P) : P := by
  cases r with
  | wall A p q =>
    obtain ⟨hf, ha, hp, hq, -⟩ := h
    have hb := hd.wall.step ha hp
    have hb' := hd.wall.step ha hq
    exact fork hf ha hb hb' (hd.wall.step hb hq)
      { active := .wall hf ha hp } { active := .wall hf ha hq }
      { active := .wall hf hb hq } {
        active := .wall hf hb' hp
        tgtA := add_right_comm A q.wt p.wt
      }
      (fun _ => rfl)
  | mark A H s t =>
    obtain ⟨hf, ha, hh, -, hp⟩ := h
    have hb := hd.valid_add ha hh
    exact fork hf ha hb hb (hd.valid_add hb hh)
      { active := .mark hf ha hh hp.left } { active := .mark hf ha hh hp.right }
      { active := .mark hf hb hh hp.right } { active := .mark hf hb hh hp.left }
      (fun _ => rfl)
  | cut A p =>
    obtain ⟨hf, ha, hp, -, hg⟩ := h
    have hb := hd.wall.back ha hp
    exact path hf hg hb ha
      { active := .wall hf hb hp, tgtA := sub_add_cancel A p.wt }
      { active := .res hf hg (Face.refines_insert ..) ha }
      (fun _ => rfl)

variable [C.Linear KB]

lemma Trial.Valid.complex (h : r.Valid D F) (hd : D.Closed) (hw : Smooth D W) :
    (r.line W F).Complex := by
  cases r with
  | wall A p q =>
    obtain ⟨hf, ha, hp, hq, -⟩ := h
    have w := hw.wall hf
    exact Line.complex_fork
      ((w.on ha hp).tgt.trans (w.on (hd.wall.step ha hp) hq).src.symm)
      ((w.on ha hq).tgt.trans (w.on (hd.wall.step ha hq) hp).src.symm)
      (w.comm ha hp hq)
  | mark A H s t =>
    obtain ⟨hf, ha, hh, -, hp⟩ := h
    have w := hw.mark hf
    have hb := hd.valid_add ha hh
    exact Line.complex_fork
      ((w.on ha hh hp.left).tgt.trans (w.on hb hh hp.right).src.symm)
      ((w.on ha hh hp.right).tgt.trans (w.on hb hh hp.left).src.symm)
      (by rw [← w.mul ha hh hh hp.left hp.right,
        ← w.mul ha hh hh hp.right hp.left, mul_comm t s])
  | cut A p =>
    obtain ⟨hf, ha, hp, -, hg⟩ := h
    have hb := hd.wall.back ha hp
    have he := Face.refines_insert p F
    have hd' := (hw.wall hf).on hb hp
    rw [sub_add_cancel] at hd'
    have hr := hw.res_on hf hg he ha
    refine Line.Complex.of_comp (hd'.tgt.trans hr.src.symm) ?_
    have c := hw.res_d hf hg he hb hp
    rw [hw.mem hg hb hp (by simp), sub_add_cancel] at c
    exact Arr.ext rfl rfl fun x => Arr.congr_apply c x

lemma Smooth.of_regular (hw : W.Regular D) : Smooth D W :=
  ⟨hw.toLaws, hw.mem, hw.alt⟩

omit [C.Linear KB] in
private lemma pull {X Y Y' Z : C.Ob} {f g h k : C.Arr}
    (hf : f :ₒ X ⟶ Y) (hg : g :ₒ X ⟶ Y') (hh : h :ₒ Y ⟶ Z) (hk : k :ₒ Y' ⟶ Z)
    (hl : (Line.fork f g h k).Lex) : IsPullback f g h k :=
  ⟨by wt, by wt, by wt, by wt, hl.1, hl.2⟩

/-- Getting pullback for walls at a single trial. -/
lemma wall_pull (hw : W.Laws D) (hd : D.Closed) {p q : Wall ℤ}
    (hf : D.Node F) (ha : D.Valid A) (hp : D.Step p) (hq : D.Step q)
    (hl : ((Trial.wall A p q).line W F).Lex) :
    IsPullback (W.d F p A) (W.d F q A) (W.d F q (A+p.wt)) (W.d F p (A+q.wt)) := by
  have w := hw.wall hf
  have hk := w.on (hd.wall.step ha hq) hp
  rw [add_right_comm] at hk
  exact pull (w.on ha hp) (w.on ha hq) (w.on (hd.wall.step ha hp) hq) hk hl

lemma Smooth.regular (hw : Smooth D W) (hd : D.Closed)
    (hl : ∀ ⦃F⦄ ⦃r : Trial T⦄, r.Valid D F → (r.line W F).Lex) :
    W.Regular D where
  toLaws := hw.toLaws
  mem := hw.mem
  alt := hw.alt
  lex hf _ _ _ ha hp hq he := wall_pull hw.toLaws hd hf ha hp hq (hl ⟨hf,ha,hp,hq,he⟩)
  markLex hf A H s t ha hh he hp := by
    have w := hw.mark hf
    have hb := hd.valid_add ha hh
    exact pull (w.on ha hh hp.left) (w.on ha hh hp.right)
      (w.on hb hh hp.right) (w.on hb hh hp.left)
      (hl (r := .mark A H s t) ⟨hf,ha,hh,he,hp⟩)

omit [C.Linear KB] in
lemma cuts (hl : ∀ ⦃F⦄ ⦃r : Trial T⦄, r.Valid D F → (r.line W F).Lex) : W.Cuts D := by
  intro F A p hf hg ha hp h
  exact hl (F := F) (r := .cut A p) ⟨hf,ha,hp,h,hg⟩

lemma Trial.Valid.lex (h : r.Valid D F) (hw : W.Regular D) (hc : W.Cuts D) :
    (r.line W F).Lex := by
  cases r with
  | wall A p q =>
    obtain ⟨hf, ha, hp, hq, he⟩ := h
    have b := hw.lex hf ha hp hq he
    exact ⟨b.mono, b.exact⟩
  | mark A H s t =>
    obtain ⟨hf, ha, hh, he, hp⟩ := h
    have b := hw.markLex hf ha hh he hp
    exact ⟨b.mono, b.exact⟩
  | cut A p =>
    obtain ⟨hf, ha, hp, hn, hg⟩ := h
    exact hc hf hg ha hp hn

end OAI.NumberTheory.BSD.RADCOM.C05.Sat
