module
public import OAI.NumberTheory.BSD.RADCOM.C05.Grid.Split
public import OAI.NumberTheory.BSD.RADCOM.C05.Grid.Cat.Subdom
public import OAI.NumberTheory.BSD.RADCOM.C05.Grid.Cat.Transport
public import OAI.NumberTheory.BSD.RADCOM.Cat.Maps.TotalTensor

/-!
# Padding indices, split typing, freezing and transport
-/

public section

namespace OAI.NumberTheory.BSD.RADCOM.C05

open Sheet
open scoped Classical

variable {T : Tower} {C : Sheet} {k : Kinds}
  {s : Shape k} {rw : Bool} {p a b c : Finset ℕ}
  {F G H : Face} {A B D : HMat ℕ}

namespace PadGrid

/-- Indices where splitting is required (at most one curve). -/
structure Join (s : Shape k) (rw : Bool) (p a b : Finset ℕ) (F G : Face) (A B : HMat ℕ) : Prop where
  ha : a ⊆ p
  hb : b ⊆ p
  disj : Disjoint a b
  hF : (s + k.coord a).Node F
  hG : (k.coord b).Node G
  point : (s + k.coord a).Point F ∨ (k.coord b).Point G
  hA : (s + k.coord a).Valid rw A
  hB : (k.coord b).Valid rw B

/-- Indices where splitting associativity is required (all points). -/
structure Triple (s : Shape k) (rw : Bool) (p a b c : Finset ℕ)
    (F G H : Face) (A B D : HMat ℕ) : Prop where
  ha : a ⊆ p
  hb : b ⊆ p
  hc : c ⊆ p
  ab : Disjoint a b
  ac : Disjoint a c
  bc : Disjoint b c
  hF : (s + k.coord a).Point F
  hG : (k.coord b).Point G
  hH : (k.coord c).Point H
  hA : (s + k.coord a).Valid rw A
  hB : (k.coord b).Valid rw B
  hD : (k.coord c).Valid rw D

namespace Join

theorem left (ha : a ⊆ p) (hb : b ⊆ p) (d : Disjoint a b)
    (f : (s + k.coord a).Point F) (ha' : (s + k.coord a).Valid rw A)
    (g : (k.coord b).Node G) (hb' : (k.coord b).Valid rw B) :
    Join s rw p a b F G A B :=
  ⟨ha, hb, d, f.node, g, .inl f, ha', hb'⟩

theorem right (ha : a ⊆ p) (hb : b ⊆ p) (d : Disjoint a b)
    (g : (k.coord b).Point G) (hb' : (k.coord b).Valid rw B)
    (f : (s + k.coord a).Node F) (ha' : (s + k.coord a).Valid rw A) :
    Join s rw p a b F G A B :=
  ⟨ha, hb, d, f, g.node, .inr g, ha', hb'⟩

variable (j : Join s rw p a b F G A B)
include j

theorem sub : a ∪ b ⊆ p := Finset.union_subset j.ha j.hb

theorem valid : (s + k.coord (a ∪ b)).Valid rw (A + B) := by
  rw [k.coord_union j.disj, ← add_assoc]
  exact j.hA.add_add j.hB

theorem node (d : s.Apart (k.coord p)) : (s + k.coord (a ∪ b)).Node (F ∪ G) := by
  rw [k.coord_union j.disj, ← add_assoc]
  have z := d.padding j.ha j.hb j.disj
  exact j.point.elim (fun f => z.node_right f j.hG) (z.node_left j.hF)

end Join

namespace Triple

variable (t : Triple s rw p a b c F G H A B D)
include t

theorem left₁ : Join s rw p a b F G A B :=
  .left t.ha t.hb t.ab t.hF t.hA t.hG.node t.hB

theorem right₁ : Join (0 : Shape k) rw p b c G H B D :=
  .left t.hb t.hc t.bc (by rw [zero_add]; exact t.hG)
    (by rw [zero_add]; exact t.hB) t.hH.node t.hD

theorem left₂ (d : s.Apart (k.coord p)) :
    Join s rw p (a ∪ b) c (F ∪ G) H (A + B) D :=
  .right t.left₁.sub t.hc (Finset.disjoint_union_left.mpr ⟨t.ac, t.bc⟩)
    t.hH t.hD (t.left₁.node d) t.left₁.valid

theorem right₂ : Join s rw p a (b ∪ c) F (G ∪ H) A (B + D) :=
  .left t.ha t.right₁.sub (Finset.disjoint_union_right.mpr ⟨t.ab, t.ac⟩)
    t.hF t.hA
    (by simpa only [zero_add] using t.right₁.node (Shape.zero_apart _))
    (by simpa only [zero_add] using t.right₁.valid)

end Triple

variable [C.Tensor] {W Y : PadGrid T C}

namespace Split

variable (w : W.Split s rw p Y)
include w

theorem on (j : Join s rw p a b F G A B) :
    W.mul a b F G A B :ₒ (W.grid a).X F A * (Y.grid b).X G B ⟶
      (W.grid (a ∪ b)).X (F ∪ G) (A + B) := by
  rcases j.point with f | g
  · exact (w.left j.ha j.hb j.disj f j.hA).on j.hG j.hB
  · rw [Finset.union_comm F, add_comm A]
    exact (w.right j.ha j.hb j.disj g j.hB).on j.hF j.hA

theorem iso (j : Join s rw p a b F G A B) : (W.mul a b F G A B).Iso := by
  rcases j.point with f | g
  · exact (w.left j.ha j.hb j.disj f j.hA).iso j.hG j.hB
  · exact (w.right j.ha j.hb j.disj g j.hB).iso j.hF j.hA

theorem triple (t : Triple s rw p a b c F G H A B D) :
    W.mul (a ∪ b) c (F ∪ G) H (A + B) D ⊚ W.mul a b F G A B * ((Y.grid c).X H D).id =
      W.mul a (b ∪ c) F (G ∪ H) A (B + D) ⊚ ((W.grid a).X F A).id * Y.mul b c G H B D :=
  w.assoc t.ha t.hb t.hc t.ab t.ac t.bc t.hF t.hG t.hH t.hA t.hB t.hD

theorem mid_left (t : Triple s rw p a b c F G H A B D) (d : s.Apart (k.coord p)) :
    (W.mul a b F G A B * ((Y.grid c).X H D).id).tgt =
      (W.mul (a ∪ b) c (F ∪ G) H (A + B) D).src := by
  rw [Arr.tgt_mul, Ob.tgt_id, (w.on t.left₁).2, (w.on (t.left₂ d)).1]

theorem mid_right (t : Triple s rw p a b c F G H A B D)
    (y : Y.Split (0 : Shape k) rw p Y) :
    (((W.grid a).X F A).id * Y.mul b c G H B D).tgt =
      (W.mul a (b ∪ c) F (G ∪ H) A (B + D)).src := by
  rw [Arr.tgt_mul, Ob.tgt_id, (y.on t.right₁).2, (w.on t.right₂).1]

end Split
end PadGrid

namespace Shape.Apart

variable (d : s.Apart (k.coord p))
include d

theorem pad_freeze_left (ha : a ⊆ p) (hb : b ⊆ p) (ab : Disjoint a b)
    (f : (s + k.coord a).Point F) (v : (s + k.coord a).Valid rw A) :
    ((k.coord b).dom rw).Freeze F A ((s + k.coord (a ∪ b)).dom rw) := by
  rw [k.coord_union ab, ← add_assoc]
  exact (d.padding ha hb ab).dom_freeze f (v.mono (fits_add_left ..))

theorem pad_freeze_right (ha : a ⊆ p) (hb : b ⊆ p) (ab : Disjoint a b)
    (g : (k.coord b).Point G) (v : (k.coord b).Valid rw B) :
    ((s + k.coord a).dom rw).Freeze G B ((s + k.coord (a ∪ b)).dom rw) := by
  rw [k.coord_union ab, ← add_assoc, add_comm _ (k.coord b)]
  exact (d.padding ha hb ab).symm.dom_freeze g (v.mono (fits_add_left ..))

end Shape.Apart

namespace PadGrid

variable (W : PadGrid T C)

@[simp] theorem freeze_grid (I E a) :
    (W.freeze I E).grid a = (W.grid a).freeze I E := rfl

@[simp] theorem freeze_mul (I E a b F G A B) :
    (W.freeze I E).mul a b F G A B = W.mul a b (I ∪ F) G (E + A) B := rfl

@[simp] theorem shift_grid (E a) :
    (W.shift E).grid a = (W.grid a).shift E := rfl

@[simp] theorem shift_mul (E a b F G A B) :
    (W.shift E).mul a b F G A B = W.mul a b F G (E + A) B := rfl

theorem freeze_empty (E) : W.freeze ∅ E = W.shift E := by
  simp [freeze, shift]

theorem freeze_freeze (I E J R) :
    (W.freeze I E).freeze J R = W.freeze (I ∪ J) (E + R) := by
  simp [freeze, Grid.freeze_freeze, Finset.union_assoc, add_assoc]

variable [C.Tensor] {W} {Y : PadGrid T C}

namespace Split

theorem mono (w : W.Split s rw p Y) {p' : Finset ℕ} (h : p' ⊆ p) :
    W.Split s rw p' Y where
  left ha hb := w.left (ha.trans h) (hb.trans h)
  right ha hb := w.right (ha.trans h) (hb.trans h)
  assoc ha hb hc := w.assoc (ha.trans h) (hb.trans h) (hc.trans h)

theorem rat (w : W.Split s rw p Y) : W.Split s false p Y := by
  cases rw
  · exact w
  exact {
    left := fun ha hb d f v =>
      (w.left ha hb d f v.real).restrict (Shape.dom_le_real ..)
    right := fun ha hb d g v =>
      (w.right ha hb d g v.real).restrict (Shape.dom_le_real ..)
    assoc := fun ha hb hc dab dac dbc f g h v e r =>
      w.assoc ha hb hc dab dac dbc f g h v.real e.real r.real
  }

/-- Split preservation under freezing when level domains freeze into the old ones
and points map to points. -/
theorem freeze_of {s' : Shape k} {I : Face} {E : HMat ℕ}
    (w : W.Split s rw p Y)
    (r : ∀ ⦃a⦄, a ⊆ p →
      ((s' + k.coord a).dom rw).Freeze I E ((s + k.coord a).dom rw))
    (n : ∀ ⦃a F⦄, a ⊆ p → (s' + k.coord a).Point F → (s + k.coord a).Point (I ∪ F)) :
    (W.freeze I E).Split s' rw p Y where
  left ha hb d f v := by
    simp only [freeze_grid, Grid.freeze_freeze]
    exact w.left ha hb d (n ha f) ((r ha).valid v)
  right ha hb d g v := by
    simp only [freeze_grid]
    rw [Grid.freeze_comm]
    exact (w.right ha hb d g v).freeze (r ha)
  assoc ha hb hc dab dac dbc f g h v e k := by
    simp only [freeze_mul, ← Finset.union_assoc, ← add_assoc]
    exact w.assoc ha hb hc dab dac dbc (n ha f) g h ((r ha).valid v) e k

theorem shift (w : W.Split s rw p Y) (v : s.Valid rw A) :
    (W.shift A).Split s rw p Y := by
  rw [← freeze_empty]
  exact w.freeze_of
    (fun _ _ => (v.mono (Shape.fits_add_left ..)).dom_shift)
    (fun _ _ _ f => by rw [Finset.empty_union]; exact f)

/-- Freeze the first factor of a sum shape at a point.
Allows width anywhere on the sum. -/
theorem freeze {t : Shape k} (w : W.Split (s + t) rw p Y)
    (st : s.Apart t) (d : (s + t).Apart (k.coord p)) (f : s.Point F)
    (v : (s + t).Valid rw A) :
    (W.freeze F A).Split t rw p Y := by
  have ap {a} (ha : a ⊆ p) := st.assoc (d.smaller_right (k.fits_coord ha))
  apply w.freeze_of
  · intro a ha
    have va := v.mono (Shape.fits_add_left _ (k.coord a))
    rw [add_assoc] at va ⊢
    exact (ap ha).dom_freeze f va
  · intro _ _ ha g
    rw [add_assoc]
    exact (ap ha).point f g

end Split
end PadGrid
end OAI.NumberTheory.BSD.RADCOM.C05

/-! ### Padding under amplification and strict functors -/

namespace OAI.NumberTheory.BSD.RADCOM.C05

open Sheet
open scoped Classical

variable {T : Tower} {C E : Sheet} {k : Kinds}
  {s : Shape k} {rw : Bool} {p : Finset ℕ}

namespace Grid

variable (W : Grid T C) (φ : C.Map E) [φ.Total] [C.Tensor] [E.Tensor] [φ.Sym] [φ.StrictMul]

theorem map_tensorLeft (X) :
    (W.tensorLeft X).map φ = (W.map φ).tensorLeft (φ.ob X) := by
  refine ext (funext fun F => funext fun A => ?_) (funext fun e => ?_)
  · rw [map_X, tensorLeft_X, φ.ob_mulT, tensorLeft_X, map_X]
  · rw [map_arrow, tensorLeft_arrow, φ.arr_mulT, φ.arr_idT, tensorLeft_arrow, map_arrow]

theorem map_tensorRight (X) :
    (W.tensorRight X).map φ = (W.map φ).tensorRight (φ.ob X) := by
  refine ext (funext fun F => funext fun A => ?_) (funext fun e => ?_)
  · rw [map_X, tensorRight_X, φ.ob_mulT, tensorRight_X, map_X]
  · rw [map_arrow, tensorRight_arrow, φ.arr_mulT, φ.arr_idT, tensorRight_arrow, map_arrow]

end Grid

namespace PadGrid

variable (W : PadGrid T C) (φ : C.Map E)

@[simp] theorem map_grid (a) : (W.map φ).grid a = (W.grid a).map φ := rfl

@[simp] theorem map_padMul (a b F G A B) :
    (W.map φ).mul a b F G A B = φ.arr (W.mul a b F G A B) := rfl

variable [C.Tensor]

@[simp] theorem tensorLeft_grid (X a) : (W.tensorLeft X).grid a = (W.grid a).tensorLeft X := rfl

@[simp] theorem tensorLeft_mul (X a b F G A B) :
    (W.tensorLeft X).mul a b F G A B = X.id * W.mul a b F G A B := rfl

namespace Split

variable {W} {Y : PadGrid T C}
variable (h : W.Split s rw p Y) (d : s.Apart (k.coord p))
  (t : Y.Split (0 : Shape k) rw p Y)
  (w : ∀ ⦃a⦄, a ⊆ p → (W.grid a).Typed ((s + k.coord a).dom rw))
  (y : ∀ ⦃a⦄, a ⊆ p → (Y.grid a).Typed ((k.coord a).dom rw))

include h d t w y

theorem tensorLeft (X : C.Ob) : (W.tensorLeft X).Split s rw p Y where
  left ha hb ab f v := by
    rw [tensorLeft_grid, tensorLeft_grid, Grid.tensorLeft_X, ← Grid.tensorLeft_tensorLeft]
    exact (h.left ha hb ab f v).tensorLeft (Shape.dom_closed ..)
      ((y hb).tensorLeft _)
      ((w (Finset.union_subset ha hb)).freeze (d.pad_freeze_left ha hb ab f v))
      (by wt : X.id :ₒ X ⟶ X) (by wt)
  right ha hb ab g v := by
    rw [tensorLeft_grid, tensorLeft_grid, Grid.tensorLeft_tensorRight]
    exact (h.right ha hb ab g v).tensorLeft (Shape.dom_closed ..)
      ((w ha).tensorRight _)
      ((w (Finset.union_subset ha hb)).freeze (d.pad_freeze_right ha hb ab g v))
      (by wt : X.id :ₒ X ⟶ X) (by wt)
  assoc {a b c F G H A B D} ha hb hc ab ac bc f g m x v z := by
    have r : Triple s rw p a b c F G H A B D :=
      ⟨ha, hb, hc, ab, ac, bc, f, g, m, x, v, z⟩
    simp only [tensorLeft_mul, tensorLeft_grid, Grid.tensorLeft_X, Ob.id_mul, mul_assoc]
    rw [← Arr.id_mul_comp _ (h.mid_left r d), ← Arr.id_mul_comp _ (h.mid_right r t),
      h.triple r]

theorem map [φ.Total] [E.Tensor] [φ.Sym] [φ.StrictMul] :
    (W.map φ).Split s rw p (Y.map φ) where
  left ha hb ab f v := by
    simp only [map_grid, Grid.map_X]
    rw [← Grid.map_tensorLeft]
    exact (h.left ha hb ab f v).functor φ (Shape.dom_closed ..)
      ((y hb).tensorLeft _)
      ((w (Finset.union_subset ha hb)).freeze (d.pad_freeze_left ha hb ab f v))
  right ha hb ab g v := by
    simp only [map_grid, Grid.map_X]
    rw [← Grid.map_tensorRight]
    exact (h.right ha hb ab g v).functor φ (Shape.dom_closed ..)
      ((w ha).tensorRight _)
      ((w (Finset.union_subset ha hb)).freeze (d.pad_freeze_right ha hb ab g v))
  assoc {a b c F G H A B D} ha hb hc ab ac bc f g m x v z := by
    have r : Triple s rw p a b c F G H A B D :=
      ⟨ha, hb, hc, ab, ac, bc, f, g, m, x, v, z⟩
    simp only [map_grid, map_padMul, Grid.map_X, ← φ.arr_idT, ← φ.arr_mulT]
    rw [← φ.arr_compT (h.mid_left r d), ← φ.arr_compT (h.mid_right r t), h.triple r]

end Split
end PadGrid
end OAI.NumberTheory.BSD.RADCOM.C05
