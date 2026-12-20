module
public import OAI.NumberTheory.BSD.C04.WallExp

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.BSD

structure Tile (R : Type) [Star R] where
  ι : Type
  [finite : Finite ι]
  A : Herm ι R

attribute [instance] Tile.finite

variable {ι κ R : Type}

@[implicit_reducible] def Herm.tile [Star R] [Finite ι] (A : Herm ι R) : Tile R where
  ι := ι
  A := A

namespace Tile

variable [CommRing R] [StarRing R]

@[implicit_reducible] def unit (R : Type) [CommRing R] [StarRing R] : Tile R :=
  (0 : Herm Empty R).tile

@[implicit_reducible] def block (a b : Tile R) : Tile R := (a.A.block b.A).tile

variable [TrivialStar R] [Preorder R] [IsOrderedAddMonoid R]

@[ext (iff := false)]
structure Edge (a b : Tile R) where
  e : a.ι ≃ b.ι
  w : WallPos b.ι R
  eqn : a.A.reindex e + WallPos.weight w = b.A


variable {a b c d : Tile R}

def perm (a b : Tile R) (e : a.ι ≃ b.ι) (h : a.A.reindex e = b.A) : Edge a b where
  e := e
  w := 0
  eqn := by rw [h, map_zero, add_zero]

def reindex [Finite ι] [Finite κ] (e : ι ≃ κ) {A : Herm ι R} {B : Herm κ R}
    (h : A.reindex e = B) : Edge A.tile B.tile := perm _ _ e h

def wall [Finite ι] (w : WallPos ι R) {A B : Herm ι R}
    (h : A + WallPos.weight w = B) : Edge A.tile B.tile where
  e := Equiv.refl ι
  w := w
  eqn := h

def id (a : Tile R) : Edge a a := perm _ _ (Equiv.refl _) rfl

def Edge.comp (g : Edge b c) (f : Edge a b) : Edge a c where
  e := f.e.trans g.e
  w := WallPos.pad g.e.toEmbedding f.w + g.w
  eqn := by
    rw [map_add, WallPos.weight_pad, Herm.pad_equiv, ← add_assoc]
    change (a.A.reindex f.e + WallPos.weight f.w).reindex g.e + _ = _
    rw [f.eqn, g.eqn]


@[simp] theorem perm_e (e : a.ι ≃ b.ι) (h) : (perm a b e h).e = e := rfl
@[simp] theorem perm_w (e : a.ι ≃ b.ι) (h) : (perm a b e h).w = 0 := rfl

section
variable [Finite ι] [Finite κ] {A B : Herm ι R} {C : Herm κ R}

theorem reindex_e (e : ι ≃ κ) (h : A.reindex e = C) : (reindex e h).e = e := rfl
@[simp] theorem reindex_w (e : ι ≃ κ) (h : A.reindex e = C) : (reindex e h).w = 0 := rfl
theorem wall_e (w) (h : A + WallPos.weight w = B) : (wall w h).e = Equiv.refl ι := rfl
theorem wall_w (w) (h : A + WallPos.weight w = B) : (wall w h).w = w := rfl
end

@[simp] theorem id_e (a : Tile R) : a.id.e = Equiv.refl _ := rfl
@[simp] theorem id_w (a : Tile R) : a.id.w = 0 := rfl

@[simp] theorem Edge.comp_e (g : Edge b c) (f : Edge a b) :
    (g.comp f).e = f.e.trans g.e := rfl
@[simp] theorem Edge.comp_w (g : Edge b c) (f : Edge a b) :
    (g.comp f).w = WallPos.pad g.e.toEmbedding f.w + g.w := rfl

@[simp] theorem id_comp (f : Edge a b) : b.id.comp f = f :=
  Edge.ext rfl (by rw [Edge.comp_w, id_w, add_zero]; exact WallPos.pad_refl f.w)

@[simp] theorem Edge.comp_id (f : Edge a b) : f.comp a.id = f :=
  Edge.ext rfl (by simp)


theorem Edge.comp_assoc (h : Edge c d) (g : Edge b c) (f : Edge a b) :
    (h.comp g).comp f = h.comp (g.comp f) :=
  Edge.ext rfl (by simp only [comp_w, comp_e, map_add, WallPos.pad_pad, add_assoc]; rfl)

/-- Factorization as reindex, then wall. -/
theorem Edge.factor (f : Edge a b) :
    f = (wall f.w f.eqn).comp (perm a _ f.e rfl) :=
  Edge.ext rfl (by rw [Edge.comp_w, perm_w, map_zero, zero_add]; rfl)

theorem perm_trans (e : a.ι ≃ b.ι) (g : b.ι ≃ c.ι) (ha hb hc) :
    (perm b c g hb).comp (perm a b e ha) = perm a c (e.trans g) hc :=
  Edge.ext rfl (by simp)

theorem wall_add [Finite ι] (w v : WallPos ι R) {A B C : Herm ι R}
    (ha : A + WallPos.weight w = B) (hb : B + WallPos.weight v = C)
    (hc : A + WallPos.weight (w + v) = C) :
    (wall v hb).comp (wall w ha) = wall (w + v) hc :=
  Edge.ext rfl (by exact congrArg (· + v) (WallPos.pad_refl w))


/-! ### Tensor structure -/

omit [TrivialStar R] [Preorder R] [IsOrderedAddMonoid R] in
theorem block_eq_pad (A : Herm ι R) (B : Herm κ R) :
    A.block B = A.pad .inl + B.pad .inr := by
  have hl : A.block (0 : Herm κ R) = A.pad .inl := by
    apply Herm.eq_pad (fun _ _ => rfl)
    rintro (i|i) h j
    · exact False.elim (h ⟨i,rfl⟩)
    · cases j <;> rfl
  have hr : (0 : Herm ι R).block B = B.pad .inr := by
    apply Herm.eq_pad (fun _ _ => rfl)
    rintro (i|i) h j
    · cases j <;> rfl
    · exact False.elim (h ⟨i,rfl⟩)
  rw [← hl, ← hr]
  ext (i|i) (j|j)
  · exact (add_zero _).symm
  · exact (add_zero _).symm
  · exact (add_zero _).symm
  · exact (zero_add _).symm

theorem pad_wall_block {A B : Herm ι R} {C D : Herm κ R}
    {u : WallPos ι R} {v : WallPos κ R}
    (h : A + WallPos.weight u = B) (k : C + WallPos.weight v = D) :
    A.block C + WallPos.weight (WallPos.pad .inl u + WallPos.pad .inr v) = B.block D := by
  rw [block_eq_pad, block_eq_pad, map_add, WallPos.weight_pad, WallPos.weight_pad,
      add_add_add_comm, ← Herm.pad_add, ← Herm.pad_add, h, k]


omit [TrivialStar R] [Preorder R] [IsOrderedAddMonoid R] in
theorem block_reindex (A : Herm ι R) (B : Herm κ R)
    {ι' κ' : Type} (e : ι ≃ ι') (g : κ ≃ κ') :
    (A.block B).reindex (e.sumCongr g) = (A.reindex e).block (B.reindex g) := by
  ext (i|i) (j|j) <;> rfl

def inl (a b : Tile R) : a.ι ↪ (a.block b).ι :=
  (Function.Embedding.inl (β := b.ι))
def inr (a b : Tile R) : b.ι ↪ (a.block b).ι :=
  (Function.Embedding.inr (α := a.ι))

def Edge.block (f : Edge a b) (g : Edge c d) : Edge (a.block c) (b.block d) where
  e := f.e.sumCongr g.e
  w := WallPos.pad (inl _ _) f.w + WallPos.pad (inr _ _) g.w
  eqn := by
    change (a.A.block c.A).reindex (f.e.sumCongr g.e) + _ = _
    rw [block_reindex]
    exact pad_wall_block f.eqn g.eqn

theorem Edge.block_e (f : Edge a b) (g : Edge c d) :
    (f.block g).e = f.e.sumCongr g.e := rfl
@[simp] theorem Edge.block_w (f : Edge a b) (g : Edge c d) :
    (f.block g).w = WallPos.pad (inl _ _) f.w + WallPos.pad (inr _ _) g.w := rfl


@[simp] theorem id_block_id (a b : Tile R) :
    a.id.block b.id = (a.block b).id := by
  apply Edge.ext
  · apply Equiv.ext; rintro (i | i) <;> rfl
  · simp

variable {a' b' c' : Tile R}

theorem Edge.comp_block (g : Edge b c) (f : Edge a b) (k : Edge b' c') (h : Edge a' b') :
    (g.comp f).block (k.comp h) = (g.block k).comp (f.block h) := by
  apply Edge.ext
  · apply Equiv.ext; rintro (i | i) <;> rfl
  · simp only [block_w, comp_w, map_add, WallPos.pad_pad]
    rw [add_add_add_comm]
    rfl

theorem perm_block (e : a.ι ≃ b.ι) (g : c.ι ≃ d.ι) (he hg) :
    (perm a b e he).block (perm c d g hg) =
    perm _ _ (e.sumCongr g)
      ((block_reindex _ _ e g).trans (congrArg₂ Herm.block he hg)) :=
  Edge.ext rfl (by simp)

theorem wall_block [Finite ι] [Finite κ] {A B : Herm ι R} {C D : Herm κ R}
    {u : WallPos ι R} {v : WallPos κ R}
    (h : A + WallPos.weight u = B) (k : C + WallPos.weight v = D) :
    (wall u h).block (wall v k) = wall _ (pad_wall_block h k) := by
  refine Edge.ext ?_ rfl
  apply Equiv.ext; rintro (i | i) <;> rfl


omit [TrivialStar R] [Preorder R] [IsOrderedAddMonoid R] in
theorem reindex_symm {A : Herm ι R} {B : Herm κ R} {e : ι ≃ κ}
    (h : A.reindex e = B) : B.reindex e.symm = A := by
  subst B
  ext i j; simp only [Herm.reindex_apply, Equiv.symm_symm, Equiv.symm_apply_apply]

@[simp] theorem perm_symm_perm (e : a.ι ≃ b.ι) (h) :
    (perm b a e.symm (reindex_symm h)).comp (perm a b e h) = a.id :=
  Edge.ext (Equiv.self_trans_symm e) (by simp)

@[simp] theorem perm_perm_symm (e : a.ι ≃ b.ι) (h) :
    (perm a b e h).comp (perm b a e.symm (reindex_symm h)) = b.id :=
  Edge.ext (Equiv.symm_trans_self e) (by simp)


section shapes

omit [TrivialStar R] [Preorder R] [IsOrderedAddMonoid R]

theorem assoc_width {μ : Type} (A : Herm ι R) (B : Herm κ R) (C : Herm μ R) :
    ((A.block B).block C).reindex (Equiv.sumAssoc ι κ μ) = A.block (B.block C) := by
  ext (i|i|i) (j|j|j) <;> rfl

theorem braid_width (A : Herm ι R) (B : Herm κ R) :
    (A.block B).reindex (Equiv.sumComm ι κ) = B.block A := by
  ext (i|i) (j|j) <;> rfl

theorem unitLeft_width (A : Herm ι R) :
    ((0 : Herm Empty R).block A).reindex (Equiv.emptySum _ _) = A := rfl

theorem unitRight_width (A : Herm ι R) :
    (A.block (0 : Herm Empty R)).reindex (Equiv.sumEmpty _ _) = A := rfl

end shapes

def assoc (a b c : Tile R) : Edge ((a.block b).block c) (a.block (b.block c)) :=
  perm _ _ _ (assoc_width _ _ _)
def braid (a b : Tile R) : Edge (a.block b) (b.block a) :=
  perm _ _ _ (braid_width _ _)
def unitLeft (a : Tile R) : Edge ((unit R).block a) a :=
  perm _ _ _ (unitLeft_width _)
def unitRight (a : Tile R) : Edge (a.block (unit R)) a :=
  perm _ _ _ (unitRight_width _)


@[simp] theorem assoc_w (a b c : Tile R) : (assoc a b c).w = 0 := rfl
@[simp] theorem braid_w (a b : Tile R) : (braid a b).w = 0 := rfl
@[simp] theorem unitLeft_w (a : Tile R) : (unitLeft a).w = 0 := rfl
@[simp] theorem unitRight_w (a : Tile R) : (unitRight a).w = 0 := rfl

theorem assoc_nat (f : Edge a a') (g : Edge b b') (h : Edge c c') :
    (assoc a' b' c').comp ((f.block g).block h) =
    (f.block (g.block h)).comp (assoc a b c) := by
  apply Edge.ext
  · apply Equiv.ext; rintro ((i|i)|i) <;> rfl
  · simp only [Edge.comp_w, Edge.block_w, assoc_w, map_zero, add_zero, zero_add, map_add,
      WallPos.pad_pad, add_assoc]
    rfl

theorem braid_nat (f : Edge a a') (g : Edge b b') :
    (braid a' b').comp (f.block g) = (g.block f).comp (braid a b) := by
  apply Edge.ext
  · apply Equiv.ext; rintro (i|i) <;> rfl
  · simp only [Edge.comp_w, Edge.block_w, braid_w, map_zero, add_zero, zero_add, map_add,
      WallPos.pad_pad]
    rw [add_comm]
    rfl

theorem unitLeft_nat (f : Edge a a') :
    (unitLeft a').comp ((unit R).id.block f) = f.comp (unitLeft a) := by
  apply Edge.ext
  · apply Equiv.ext; rintro (i|i)
    · cases i
    · rfl
  · simp only [Edge.comp_w, Edge.block_w, unitLeft_w, id_w, map_zero, add_zero, zero_add,
      WallPos.pad_pad]
    exact WallPos.pad_refl _


theorem unitRight_nat (f : Edge a a') :
    (unitRight a').comp (f.block (unit R).id) = f.comp (unitRight a) := by
  apply Edge.ext
  · apply Equiv.ext; rintro (i|i)
    · rfl
    · cases i
  · simp only [Edge.comp_w, Edge.block_w, unitRight_w, id_w, map_zero, add_zero, zero_add,
      WallPos.pad_pad]
    exact WallPos.pad_refl _

theorem pentagon (a b c d : Tile R) :
    (a.id.block (assoc b c d)).comp ((assoc a (b.block c) d).comp ((assoc a b c).block d.id)) =
    (assoc a b (c.block d)).comp (assoc (a.block b) c d) := by
  apply Edge.ext
  · apply Equiv.ext; rintro (((i|i)|i)|i) <;> rfl
  · simp

theorem triangle (a b : Tile R) :
    (a.id.block (unitLeft b)).comp (assoc a (unit _) b) = (unitRight a).block b.id := by
  apply Edge.ext
  · apply Equiv.ext; rintro ((i|i)|i)
    · rfl
    · cases i
    · rfl
  · simp

theorem symmetry (a b : Tile R) :
    (braid b a).comp (braid a b) = (a.block b).id := by
  apply Edge.ext
  · apply Equiv.ext; rintro (i|i) <;> rfl
  · simp

theorem hexagon (a b c : Tile R) :
    (assoc b c a).comp ((braid a (b.block c)).comp (assoc a b c)) =
    (b.id.block (braid a c)).comp ((assoc b a c).comp ((braid a b).block c.id)) := by
  apply Edge.ext
  · apply Equiv.ext; rintro ((i|i)|i) <;> rfl
  · simp

end Tile
end OAI.NumberTheory.BSD
