module
public import OAI.NumberTheory.BSD.RADCOM.C05.Grid.Laws
public import OAI.NumberTheory.BSD.RADCOM.C04.Wall.Domain

/-!
# Grid diagram API: syntax and domain

* Active endpoints and typing
* Freezing by a fixed face and width, and shifting widths
* Preservation of laws, regularity, cuts
-/

@[expose] public noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.C05
open Sheet
open scoped Classical

variable {T : Tower} {C : Sheet} {D : GridDom}
  {W V : Grid T C} {f g : Face → HMat ℕ → C.Arr}
  {F G : Face} {A B : HMat ℕ} {e : Grid.Edge T} {p : Wall ℤ}

namespace GridDom.Active

theorem srcF (h : D.Active e) : D.Node e.srcF := by cases h <;> assumption

theorem srcA (h : D.Active e) : D.Valid e.srcA := by cases h <;> assumption

theorem tgtF (h : D.Active e) : D.Node e.tgtF := by cases h <;> assumption

theorem tgtA (h : D.Active e) (d : D.Closed) : D.Valid e.tgtA := by
  cases h with
  | wall _ ha hp => exact d.wall.step ha hp
  | mark _ ha hh => exact d.valid_add ha hh
  | res _ _ _ ha => exact ha

end GridDom.Active

namespace Grid

theorem Laws.typed [C.Linear KB] (w : W.Laws D) : W.Typed D := by
  intro e h
  cases h with
  | wall n a p => exact (w.wall n).on a p
  | mark n a h t => exact (w.mark n).on a h t
  | res n m r a => exact w.res_on n m r a

theorem Typed.d (w : W.Typed D) (n : D.Node F) (a : D.Valid A) (h : D.Step p) :
    W.d F p A :ₒ W.X F A ⟶ W.X F (A + p.wt) :=
  w (.wall n a h)

theorem Typed.mark (w : W.Typed D) {t : T.A} (n : D.Node F) (a : D.Valid A)
    (h : D.Allows B) (ht : t ∈ T.H B) :
    W.mark F B A t :ₒ W.X F A ⟶ W.X F (A + B) :=
  w (.mark n a h ht)

theorem Typed.res (w : W.Typed D) (n : D.Node F) (m : D.Node G) (r : G.Refines F)
    (a : D.Valid A) : W.res F G A :ₒ W.X F A ⟶ W.X G A :=
  w (.res n m r a)

theorem ext (h : W.X = V.X) (k : W.arrow = V.arrow) : W = V := by
  rw [← make_eta W, ← make_eta V, h, k]

/-! ## Freezing syntax -/

section
variable (W e) (K : Face) (S : HMat ℕ)

@[simp] theorem Edge.freeze_srcF : (e.freeze K S).srcF = K ∪ e.srcF :=
  by cases e <;> rfl

@[simp] theorem Edge.freeze_srcA : (e.freeze K S).srcA = S + e.srcA :=
  by cases e <;> rfl

@[simp] theorem Edge.freeze_tgtF : (e.freeze K S).tgtF = K ∪ e.tgtF :=
  by cases e <;> rfl

@[simp] theorem Edge.freeze_tgtA : (e.freeze K S).tgtA = S + e.tgtA :=
  by cases e <;> simp [Edge.freeze, reindex, add_assoc]

@[simp] theorem Edge.freeze_wall (F p A) :
    (Edge.wall F p A : Edge T).freeze K S = Edge.wall (K ∪ F) p (S + A) := rfl

@[simp] theorem freeze_d (F p A) :
    (W.freeze K S).d F p A = W.d (K ∪ F) p (S + A) := rfl

@[simp] theorem Edge.freeze_mark (F B A t) :
    (Edge.mark F B A t : Edge T).freeze K S = Edge.mark (K ∪ F) B (S + A) t := rfl

@[simp] theorem freeze_mark (F B A t) :
    (W.freeze K S).mark F B A t = W.mark (K ∪ F) B (S + A) t := rfl

@[simp] theorem Edge.freeze_res (F G A) :
    (Edge.res F G A : Edge T).freeze K S = Edge.res (K ∪ F) (K ∪ G) (S + A) := rfl

@[simp] theorem freeze_res (F G A) :
    (W.freeze K S).res F G A = W.res (K ∪ F) (K ∪ G) (S + A) := rfl

@[simp] theorem freeze_X (F A) :
    (W.freeze K S).X F A = W.X (K ∪ F) (S + A) := rfl

theorem freeze_arrow : (W.freeze K S).arrow e = W.arrow (e.freeze K S) :=
  by cases e <;> rfl

end

section
variable (W e) (S : HMat ℕ)

@[simp] theorem Edge.shift_srcF : (e.shift S).srcF = e.srcF :=
  by cases e <;> rfl

@[simp] theorem Edge.shift_srcA : (e.shift S).srcA = S + e.srcA :=
  by cases e <;> rfl

@[simp] theorem Edge.shift_tgtF : (e.shift S).tgtF = e.tgtF :=
  by cases e <;> rfl

@[simp] theorem Edge.shift_tgtA : (e.shift S).tgtA = S + e.tgtA :=
  by cases e <;> simp [Edge.shift, reindex, add_assoc]

@[simp] theorem Edge.shift_wall (F p A) :
    (Edge.wall F p A : Edge T).shift S = Edge.wall F p (S + A) := rfl

@[simp] theorem shift_d (F p A) :
    (W.shift S).d F p A = W.d F p (S + A) := rfl

@[simp] theorem Edge.shift_mark (F B A t) :
    (Edge.mark F B A t : Edge T).shift S = Edge.mark F B (S + A) t := rfl

@[simp] theorem shift_mark (F B A t) :
    (W.shift S).mark F B A t = W.mark F B (S + A) t := rfl

@[simp] theorem Edge.shift_res (F G A) :
    (Edge.res F G A : Edge T).shift S = Edge.res F G (S + A) := rfl

@[simp] theorem shift_res (F G A) :
    (W.shift S).res F G A = W.res F G (S + A) := rfl

@[simp] theorem shift_X (F A) :
    (W.shift S).X F A = W.X F (S + A) := rfl

theorem shift_arrow : (W.shift S).arrow e = W.arrow (e.shift S) :=
  by cases e <;> rfl

end

section
variable (W)

@[simp] theorem shift_zero : W.shift 0 = W := by simp [shift, reindex]

@[simp] theorem freeze_empty (A) : W.freeze ∅ A = W.shift A := by
  simp [freeze, shift, reindex]

theorem freeze_freeze (F A G B) :
    (W.freeze F A).freeze G B = W.freeze (F ∪ G) (A + B) := by
  simp [freeze, reindex, Finset.union_assoc, add_assoc]

theorem shift_shift (A B) :
    (W.shift A).shift B = W.shift (A + B) := by
  simpa using W.freeze_freeze ∅ A ∅ B

theorem freeze_comm (F A G B) :
    (W.freeze F A).freeze G B = (W.freeze G B).freeze F A := by
  rw [freeze_freeze, freeze_freeze, Finset.union_comm, add_comm]

end

namespace Edge
variable (e)

@[simp] theorem shift_zero : e.shift 0 = e := by cases e <;> simp [shift, reindex]

@[simp] theorem freeze_empty (A) : e.freeze ∅ A = e.shift A := by
  simp [freeze, shift, reindex]

theorem freeze_freeze (F A G B) :
    (e.freeze F A).freeze G B = e.freeze (G ∪ F) (B + A) := by
  cases e <;> simp [freeze, reindex, Finset.union_assoc, add_assoc]

theorem shift_shift (A B) :
    (e.shift A).shift B = e.shift (B + A) := by
  simpa using e.freeze_freeze ∅ A ∅ B

theorem freeze_comm (F A G B) :
    (e.freeze F A).freeze G B = (e.freeze G B).freeze F A := by
  rw [freeze_freeze, freeze_freeze, Finset.union_comm, add_comm]

end Edge

end Grid

/-! ## Freezing across domains -/

structure GridDom.Freeze (D : GridDom) (K : Face) (S : HMat ℕ) (E : GridDom) : Prop where
  node {F : Face} : D.Node F → E.Node (K ∪ F)
  valid {A : HMat ℕ} : D.Valid A → E.Valid (S + A)
  step {p : Wall ℤ} : D.Step p → E.Step p
  allows {H} : D.Allows H → E.Allows H

variable {K : Face} {S : HMat ℕ} {E : GridDom}

theorem GridDom.Active.freeze (h : D.Active e) (r : D.Freeze K S E) :
    E.Active (e.freeze K S) := by
  cases h with
  | wall n a p => exact .wall (r.node n) (r.valid a) (r.step p)
  | mark n a h t => exact .mark (r.node n) (r.valid a) (r.allows h) t
  | res n m h a => exact .res (r.node n) (r.node m) (.union (.refl _) h) (r.valid a)

namespace Grid

theorem Typed.freeze (h : W.Typed E) (r : D.Freeze K S E) : (W.freeze K S).Typed D := by
  intro e he
  simpa [freeze_arrow] using h (he.freeze r)

theorem Hom.freeze (h : W.Hom E V f) (r : D.Freeze K S E) :
    (W.freeze K S).Hom D (V.freeze K S) (fun F A => f (K ∪ F) (S + A)) where
  on n a := h.on (r.node n) (r.valid a)
  comm e := by simpa [freeze_arrow] using h.comm (e.freeze r)

theorem Iso.freeze (h : W.Iso E V f) (r : D.Freeze K S E) :
    (W.freeze K S).Iso D (V.freeze K S) (fun F A => f (K ∪ F) (S + A)) where
  toHom := h.toHom.freeze r
  iso n a := h.iso (r.node n) (r.valid a)

theorem Stable.freeze {U} (h : W.Stable E U) (r : D.Freeze K S E) :
    (W.freeze K S).Stable D (fun F A => U (K ∪ F) (S + A)) where
  le n a := h.le (r.node n) (r.valid a)
  map e := by simpa [freeze_arrow] using h.map (e.freeze r)

theorem Laws.freeze [C.Linear KB] (h : W.Laws E) (r : D.Freeze K S E) :
    (W.freeze K S).Laws D where
  wall n := by
    have w := h.wall (r.node n)
    exact {
      on := fun a p => h.typed.freeze r (.wall n a p)
      zero := fun a p e => w.zero (r.valid a) (r.step p) e
      add := fun a p q e => by
        simpa only [add_assoc] using! w.add (r.valid a) (r.step p) (r.step q) e
      comm := fun a p q => by
        simpa only [add_assoc] using! w.comm (r.valid a) (r.step p) (r.step q)
    }
  mark n := by
    have w := h.mark (r.node n)
    exact {
      on := fun a b t => h.typed.freeze r (.mark n a b t)
      one := fun a => w.one (r.valid a)
      add := fun a b t u => w.add (r.valid a) (r.allows b) t u
      mul := fun a b c t u => by
        simpa only [add_assoc] using! w.mul (r.valid a) (r.allows b) (r.allows c) t u
      comm := fun a b t p => by
        simpa only [add_assoc] using! w.comm (r.valid a) (r.allows b) t (r.step p)
    }
  linear n _ a := h.linear (r.node n) (r.valid a)
  res_on n m e a := h.typed.freeze r (.res n m e a)
  res_self n a := h.res_self (r.node n) (r.valid a)
  res_trans n m l e k a :=
    h.res_trans (r.node n) (r.node m) (r.node l) (.union (.refl _) e)
      (.union (.refl _) k) (r.valid a)
  res_d n m e a p := by
    simpa only [add_assoc] using!
      h.res_d (r.node n) (r.node m) (.union (.refl _) e) (r.valid a) (r.step p)
  res_mark n m e a b t := by
    simpa only [add_assoc] using!
      h.res_mark (r.node n) (r.node m) (.union (.refl _) e) (r.valid a) (r.allows b) t

theorem Regular.freeze [C.Linear KB] (h : W.Regular E) (r : D.Freeze K S E) :
    (W.freeze K S).Regular D where
  toLaws := h.toLaws.freeze r
  lex n _ _ _ a p q e := by
    simpa only [add_assoc] using! h.lex (r.node n) (r.valid a) (r.step p) (r.step q) e
  markLex n _ _ _ _ a b e t := by
    simpa only [add_assoc] using! h.markLex (r.node n) (r.valid a) (r.allows b) e t
  mem n a p i := by
    simpa only [add_assoc] using!
      h.mem (r.node n) (r.valid a) (r.step p) (Finset.mem_union_right _ i)
  alt n a p i q := h.alt (r.node n) (r.valid a) (r.step p) (Finset.mem_union_right _ i) (r.step q)

theorem Cuts.freeze (h : W.Cuts E) (r : D.Freeze K S E)
    (ds : ∀ ⦃F⦄, D.Node F → Disjoint K F) :
    (W.freeze K S).Cuts D := by
  intro F A p n m a hp i
  have j : p ∉ K := fun hp => Finset.disjoint_left.mp (ds m) hp (Finset.mem_insert_self ..)
  simp only [freeze_d, freeze_res, ← add_sub_assoc, Finset.union_insert]
  exact h (r.node n) (by simpa using r.node m) (r.valid a) (r.step hp) (by simpa using And.intro j i)

end Grid

abbrev GridDom.Shift (D : GridDom) (S : HMat ℕ) (E : GridDom) : Prop :=
  D.Freeze ∅ S E

theorem GridDom.shift_self (s : ∀ ⦃A⦄, D.Valid A → D.Valid (S + A)) :
    D.Shift S D where
  node n := by simpa
  valid h := s h
  step h := h
  allows h := h

theorem GridDom.Active.shift (h : D.Active e) (r : D.Shift S E) :
    E.Active (e.shift S) := by simpa using h.freeze r

namespace Grid

theorem Typed.shift (h : W.Typed E) (r : D.Shift S E) :
    (W.shift S).Typed D := by simpa using h.freeze r

theorem Laws.shift [C.Linear KB] (h : W.Laws E) (r : D.Shift S E) :
    (W.shift S).Laws D := by simpa using h.freeze r

theorem Regular.shift [C.Linear KB] (h : W.Regular E) (r : D.Shift S E) :
    (W.shift S).Regular D := by simpa using h.freeze r

theorem Cuts.shift (h : W.Cuts E) (r : D.Shift S E) :
    (W.shift S).Cuts D := by simpa using h.freeze r (by simp)

theorem Hom.shift (h : W.Hom E V f) (r : D.Shift S E) :
    (W.shift S).Hom D (V.shift S) (fun F A => f F (S + A)) := by simpa using h.freeze r

theorem Iso.shift (h : W.Iso E V f) (r : D.Shift S E) :
    (W.shift S).Iso D (V.shift S) (fun F A => f F (S + A)) := by simpa using h.freeze r

theorem Stable.shift {U} (h : W.Stable E U) (r : D.Shift S E) :
    (W.shift S).Stable D (fun F A => U F (S + A)) := by simpa using h.freeze r

end Grid
end OAI.NumberTheory.BSD.RADCOM.C05
