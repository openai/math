module
public import OAI.NumberTheory.BSD.RADCOM.C05.Grid.Cat.Basic
public import OAI.NumberTheory.BSD.RADCOM.C05.Grid.Restrict
public import OAI.NumberTheory.BSD.RADCOM.C05.Grid.ShapeAdd
import OAI.NumberTheory.BSD.RADCOM.C05.Coupling.MarkSteps

/-!
# Grid domains of shapes and cross actions

Closure and domain criteria for freezing, in particular
`Shape.Apart.dom_freeze` and `Shape.Apart.all_freeze`.
In any shape (even any domain), arrows in a frozen direction
act by morphisms of frozen grids.
-/

@[expose] public noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.C05
open Sheet
open scoped Classical

variable {T : Tower} {C : Sheet} {D : GridDom}
  {W V : Grid T C} {f g : Face → HMat ℕ → C.Arr}
  {F G : Face} {A B : HMat ℕ} {e : Grid.Edge T} {p : Wall ℤ}

theorem GridDom.Closed.mark (d : D.Closed) : D.toWallDom.MarkClosed D.Allows where
  zero := d.zero
  add := d.add
  valid := d.valid_add

variable {E E' : GridDom}

theorem GridDom.Subdom.shift_zero (h : D ≤ E) : D.Shift 0 E where
  node n := by simpa using h.node n
  valid a := by simpa using h.valid a
  step p := h.step p
  allows a := h.allows a

theorem GridDom.Freeze.pre (r : D.Freeze F A E) (h : E' ≤ D) : E'.Freeze F A E where
  node n := r.node (h.node n)
  valid a := r.valid (h.valid a)
  step p := r.step (h.step p)
  allows b := r.allows (h.allows b)

theorem GridDom.Freeze.post (r : D.Freeze F A E) (h : E ≤ E') : D.Freeze F A E' where
  node n := h.node (r.node n)
  valid a := h.valid (r.valid a)
  step p := h.step (r.step p)
  allows b := h.allows (r.allows b)

theorem GridDom.Freeze.comp (r : E.Freeze G B E') (q : D.Freeze F A E) :
    D.Freeze (G ∪ F) (B + A) E' where
  node n := by rw [Finset.union_assoc]; exact r.node (q.node n)
  valid a := by rw [add_assoc]; exact r.valid (q.valid a)
  step p := r.step (q.step p)
  allows b := r.allows (q.allows b)

namespace Shape

variable {k : Kinds}

theorem dom_closed (s : Shape k) (rw : Bool) : (s.dom rw).Closed where
  wall := s.wall_closed _
  zero := Allows.zero
  add a b := Allows.add a b
  valid_add a b := Valid.add_mark a b

theorem all_closed (s : Shape k) (rw : Bool) : (s.all rw).Closed where
  wall := s.wall_closed _
  zero := Allows.zero
  add a b := Allows.add a b
  valid_add a b := Valid.add_mark a b

theorem markClosed (s : Shape k) (rw : Bool) : (s.wall rw).MarkClosed s.Allows :=
  (s.dom_closed rw).mark

theorem markSteps (s : Shape k) (rw : Bool) : (s.wall rw).MarkSteps s.Allows := by
  intro H h st ne
  obtain ⟨i, t, r, e, p, k⟩ := h.mark.width.exists_ray_row st ne
  exact ⟨_, t, ⟨h.rowLE.mul_left _, r⟩, (s.wall_closed rw).rat e, p, k⟩

variable {s t : Shape k} {rw : Bool}

theorem Valid.dom_shift (a : s.Valid rw A) : (s.dom rw).Shift A (s.dom rw) :=
  GridDom.shift_self (fun _ b => a.add b)

theorem Valid.all_shift (a : s.Valid rw A) : (s.all rw).Shift A (s.all rw) :=
  GridDom.shift_self (fun _ b => a.add b)

theorem Apart.dom_freeze (h : s.Apart t) (f : s.Point F) (a : (s + t).Valid rw A) :
    (t.dom rw).Freeze F A ((s + t).dom rw) where
  node n := h.node_right f n
  valid b := a.add (Valid.mono b (fits_add_right ..))
  step p := Step.mono_fits p (fits_add_right ..)
  allows b := Allows.mono b (fits_add_right ..)

theorem Apart.all_freeze (h : s.Apart t) (f : s.IsFace F) (a : (s + t).Valid rw A) :
    (t.all rw).Freeze F A ((s + t).all rw) where
  node n := h.face f n
  valid b := a.add (Valid.mono b (fits_add_right ..))
  step p := Step.mono_fits p (fits_add_right ..)
  allows b := Allows.mono b (fits_add_right ..)

end Shape

/-! ## Interactions between two sides -/

namespace Grid

variable [C.Linear KB]

theorem Laws.cross_d (w : W.Laws E) (r : D.Freeze F A E) (s : E.Step p) :
    (W.freeze F A).Hom D (W.freeze F (A + p.wt)) (fun G B => W.d (F ∪ G) p (A + B)) where
  on n b := by
    rw [freeze_X, freeze_X, add_right_comm _ p.wt]
    exact w.typed.d (r.node n) (r.valid b) s
  comm he := by
    cases he with
    | wall n b q =>
      simp only [arrow_wall, freeze_d, srcF_wall, tgtF_wall, srcA_wall, tgtA_wall]
      rw [add_right_comm _ p.wt, ← add_assoc]
      exact (w.wall (r.node n)).comm (r.valid b) (r.step q) s
    | mark n b h t =>
      simp only [arrow_mark, freeze_mark, srcF_mark, tgtF_mark, srcA_mark, tgtA_mark]
      rw [add_right_comm _ p.wt, ← add_assoc]
      exact ((w.mark (r.node n)).comm (r.valid b) (r.allows h) t s).symm
    | res n m k b =>
      simp only [arrow_res, freeze_res, srcF_res, tgtF_res, srcA_res, tgtA_res]
      rw [add_right_comm _ p.wt]
      exact (w.res_d (r.node n) (r.node m) (.union (.refl _) k) (r.valid b) s).symm

theorem Laws.cross_mark (w : W.Laws E) {H t} (r : D.Freeze F A E)
    (s : E.Allows H) (ht : t ∈ T.H H) :
    (W.freeze F A).Hom D (W.freeze F (A + H))
      (fun G B => W.mark (F ∪ G) H (A + B) t) where
  on n b := by
    rw [freeze_X, freeze_X, add_right_comm _ H]
    exact w.typed.mark (r.node n) (r.valid b) s ht
  comm he := by
    cases he with
    | wall n b q =>
      simp only [arrow_wall, freeze_d, srcF_wall, tgtF_wall, srcA_wall, tgtA_wall]
      rw [add_right_comm _ H, ← add_assoc]
      exact (w.mark (r.node n)).comm (r.valid b) s ht (r.step q)
    | mark n b h u =>
      simp only [arrow_mark, freeze_mark, srcF_mark, tgtF_mark, srcA_mark, tgtA_mark]
      rw [add_right_comm _ H, ← add_assoc]
      have l := w.mark (r.node n)
      rw [← l.mul (r.valid b) (r.allows h) s u ht,
        ← l.mul (r.valid b) s (r.allows h) ht u, add_comm _ H, mul_comm]
    | res n m k b =>
      simp only [arrow_res, freeze_res, srcF_res, tgtF_res, srcA_res, tgtA_res]
      rw [add_right_comm _ H]
      exact (w.res_mark (r.node n) (r.node m) (.union (.refl _) k) (r.valid b) s ht).symm

theorem Laws.cross_res (w : W.Laws E) (r : D.Freeze F A E) (s : D.Freeze G A E)
    (k : G.Refines F) :
    (W.freeze F A).Hom D (W.freeze G A)
      (fun I B => W.res (F ∪ I) (G ∪ I) (A + B)) where
  on n b := w.typed.res (r.node n) (s.node n) (.union k (.refl _)) (r.valid b)
  comm he := by
    cases he with
    | wall n b q =>
      simpa only [add_assoc] using!
        w.res_d (r.node n) (s.node n) (.union k (.refl _)) (r.valid b) (r.step q)
    | mark n b h u =>
      simpa only [add_assoc] using!
        w.res_mark (r.node n) (s.node n) (.union k (.refl _)) (r.valid b) (r.allows h) u
    | res n m h b =>
      exact (w.res_trans (r.node n) (r.node m) (s.node m)
        (.union (.refl _) h) (.union k (.refl _)) (r.valid b)).trans
        (w.res_trans (r.node n) (s.node n) (s.node m)
          (.union k (.refl _)) (.union (.refl _) h) (r.valid b)).symm

/-- An active edge on the frozen side gives a morphism on a residual domain.
We only need activity for its two endpoint freezes and validity of the wall/marker step;
use `cross_res`, `cross_d`, `cross_mark` even if the edge itself isn't active in E. -/
theorem Laws.cross (w : W.Laws E) (s : E.Active e)
    (r : D.Freeze e.srcF e.srcA E) (t : D.Freeze e.tgtF e.tgtA E) :
    (W.freeze e.srcF e.srcA).Hom D (W.freeze e.tgtF e.tgtA)
      (fun F A => (W.freeze F A).arrow e) := by
  cases s with
  | @wall G p B _ _ k =>
    simpa [Finset.union_comm G, add_comm B] using w.cross_d r k
  | @mark G H B _ _ _ h u =>
    simpa [Finset.union_comm G, add_comm B] using w.cross_mark r h u
  | @res G I B _ _ j _ =>
    simpa [Finset.union_comm G, Finset.union_comm I, add_comm B] using w.cross_res r t j

end Grid
end OAI.NumberTheory.BSD.RADCOM.C05
