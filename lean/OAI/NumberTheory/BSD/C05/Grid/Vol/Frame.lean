module

public import OAI.NumberTheory.BSD.C05.Grid.Pair.Pairing

/-!
# Dual frames for volume optimization

`Ax W` has a pair of axes for each index in W. `pair` and `frame` apply
a change of basis and its dual (changes specified on **covectors**).
`frame` is for splitting pairs into two groups.

`Assoc` and lemmas here handle changing the grouping in iterated splits.
For example when we split the workspace W into T + A we change
Probe + (T + A) to (Probe + T) + A (`advance`); see `probe_assoc`.
When further splitting A into B + C, we can equivalently split W into
(T + B) + C (`graft`); see `advance_assoc`.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BSD.C05.Vol

abbrev Ax (W : Type) := DPair W W

abbrev Panel := DPure (Fin 2)

def probe (W : Type) [Finite W] :
    DSplit Panel (Ax W) (Ax (Fin 2 ⊕ W)) :=
  dpair (.id _) (.id _)

@[simp] lemma probe_false (W : Type) [Finite W] : probe W false = .id _ := rfl
@[simp] lemma probe_true (W : Type) [Finite W] : probe W true = .id _ := rfl

open DPairing (std)

lemma probe_std (W : Type) [Finite W] :
    (probe W).joinPair (std (Fin 2)) (std W) = std (Fin 2 ⊕ W) :=
  DPairing.joinPair_std (probe W false) (probe W true) QIso.id_dual.symm

variable {A B C D E F : Type}
variable [Finite A] [Finite B] [Finite C] [Finite D] [Finite E] [Finite F]

def pair (e : QIso A B) : DIso (Ax A) (Ax B) := dpair e e.dual

@[simp] lemma pair_false (e : QIso A B) : pair e false = e := rfl
@[simp] lemma pair_true (e : QIso A B) : pair e true = e.dual := rfl

lemma pair_id : pair (.id A) = .id _ := dpair_ext rfl QIso.id_dual

def frame (e : QIso (A ⊕ B) C) : DSplit (Ax A) (Ax B) (Ax C) := dpair e e.dual

@[simp] lemma frame_false (e : QIso (A ⊕ B) C) : frame e false = e := rfl
@[simp] lemma frame_true (e : QIso (A ⊕ B) C) : frame e true = e.dual := rfl

lemma frame_std (e : QIso (A ⊕ B) C) :
    (frame e).joinPair (std A) (std B) = std C :=
  DPairing.joinPair_std e _ rfl

lemma frame_comp_block (e : QIso (A ⊕ B) C) (d : QIso D A) (f : QIso E B) :
    frame (e.comp (d.block f)) = (frame e).comp ((pair d).block (pair f)) :=
  dpair_ext rfl (by simp [QIso.block_dual])

section

variable {a b c d e f : Bool → Type}
variable [∀ i, Finite (a i)] [∀ i, Finite (b i)] [∀ i, Finite (c i)]
variable [∀ i, Finite (d i)] [∀ i, Finite (e i)]

/-- The same three-part splitting, bracketed in two ways:
    s,t for (a,b),c versus u,v for a,(b,c). -/
structure Assoc (s : DSplit a b d) (t : DSplit d c f)
    (u : DSplit b c e) (v : DSplit a e f) : Prop where
  first : t.left.comp s.left = v.left
  middle : t.left.comp s.right = v.right.comp u.left
  last : t.right = v.right.comp u.right

end

/-- Grafting at a right leaf (here the complementary left leaf is `A`). -/
def advance (A : Type) [Finite A] (e : QIso (B ⊕ C) D) :
    QIso ((A ⊕ B) ⊕ C) (A ⊕ D) :=
  ((QIso.id A).block e).comp (.reindex (.sumAssoc ..))

lemma advance_dual (e : QIso (B ⊕ C) D) :
    (advance A e).dual = advance A e.dual := by
  simp [advance, QIso.block_dual]

open QEmb

lemma advance_ll (e : QIso (B ⊕ C) D) :
    (advance A e).left.left = pad .inl := by
  rw [advance, QIso.comp_toQEmb, QIso.block_toQEmb, QIso.id_toQEmb, QIso.reindex_toQEmb,
    comp_left, comp_left, left, left, pad_trans, pad_trans]
  exact (block_left _ _).trans (comp_id _)

lemma advance_lr (e : QIso (B ⊕ C) D) :
    (advance A e).left.right = (pad .inr).comp e.left := by
  rw [advance, QIso.comp_toQEmb, QIso.block_toQEmb, QIso.id_toQEmb, QIso.reindex_toQEmb,
    comp_left, comp_right, right, left, pad_trans, pad_trans]
  symm
  rw [← comp_left, ← block_right (QEmb.id A) e.toQEmb, left, right, comp_assoc, pad_trans]
  rfl

lemma advance_r (e : QIso (B ⊕ C) D) :
    (advance A e).right = (pad .inr).comp e.right := by
  rw [advance, QIso.comp_toQEmb, QIso.block_toQEmb, QIso.id_toQEmb, QIso.reindex_toQEmb,
    comp_right, right, pad_trans]
  symm
  rw [← comp_right, ← block_right (QEmb.id A) e.toQEmb, right, right, comp_assoc, pad_trans]
  rfl

private lemma id_left : (QEmb.id (A ⊕ B)).left = pad .inl := id_comp _
private lemma id_right : (QEmb.id (A ⊕ B)).right = pad .inr := id_comp _

theorem probe_assoc (e : QIso (B ⊕ C) D) :
    Assoc (probe B) (frame (advance (Fin 2) e)) (frame e) (probe D) := by
  constructor
  · apply dpair_ext <;>
      simp [advance_dual, QIso.id_toQEmb, id_left] <;>
      exact advance_ll _
  · apply dpair_ext <;>
      simp [advance_dual, QIso.id_toQEmb, id_right] <;>
      exact advance_lr _
  · apply dpair_ext <;>
      simp [advance_dual, QIso.id_toQEmb, id_right] <;>
      exact advance_r _

omit [Finite C] in
private lemma leftRight_ext {p q : QEmb (A ⊕ B) C} (hl : p.left = q.left)
    (hr : p.right = q.right) : p = q := by
  ext _ (_|_)
  · rw [← mat_left_apply, ← mat_left_apply, hl]
  · rw [← mat_right_apply, ← mat_right_apply, hr]

def graft (e : QIso (B ⊕ C) D) (f : QIso (E ⊕ F) C) : QIso ((B ⊕ E) ⊕ F) D :=
  e.comp (advance B f)

lemma graft_dual (e : QIso (B ⊕ C) D) (f : QIso (E ⊕ F) C) :
    (graft e f).dual = graft e.dual f.dual := by simp [graft, advance_dual]

omit [Finite D] in
lemma graft_ll (e : QIso (B ⊕ C) D) (f : QIso (E ⊕ F) C) :
    (graft e f).left.left = e.left := by
  rw [graft, QIso.comp_toQEmb, comp_left, comp_left, advance_ll]
  rfl

omit [Finite D] in
lemma graft_lr (e : QIso (B ⊕ C) D) (f : QIso (E ⊕ F) C) :
    (graft e f).left.right = e.right.comp f.left := by
  rw [graft, QIso.comp_toQEmb, comp_left, comp_right, advance_lr, ← comp_assoc]
  rfl

omit [Finite D] in
lemma graft_r (e : QIso (B ⊕ C) D) (f : QIso (E ⊕ F) C) :
    (graft e f).right = e.right.comp f.right := by
  rw [graft, QIso.comp_toQEmb, comp_right, advance_r, ← comp_assoc]
  rfl

private lemma advance_graft_first (e : QIso (B ⊕ C) D) (f : QIso (E ⊕ F) C) :
    (advance A (graft e f)).left.comp (advance A (.id _)).left =
      (advance A e).left := by
  apply leftRight_ext
  · rw [comp_left, advance_ll, ← left, advance_ll, advance_ll]
  · rw [comp_right, advance_lr, QIso.id_toQEmb, id_left, ← comp_assoc, ← right, ← left,
      advance_lr, comp_left, graft_ll, advance_lr]

private lemma advance_graft_middle (e : QIso (B ⊕ C) D) (f : QIso (E ⊕ F) C) :
    (advance A (graft e f)).left.comp (advance A (.id (B ⊕ E))).right =
      (advance A e).right.comp f.left := by
  rw [advance_r, QIso.id_toQEmb, id_right, ← comp_assoc, ← right, ← right, advance_lr,
    comp_right, graft_lr, ← comp_assoc, ← advance_r]

private lemma advance_graft_last (e : QIso (B ⊕ C) D) (f : QIso (E ⊕ F) C) :
    (advance A (graft e f)).right = (advance A e).right.comp f.right := by
  rw [advance_r, graft_r, ← comp_assoc, ← advance_r]

theorem advance_assoc (e : QIso (B ⊕ C) D) (f : QIso (E ⊕ F) C) :
    Assoc (frame (advance A (.id (B ⊕ E)))) (frame (advance A (graft e f)))
      (frame f) (frame (advance A e)) := by
  constructor
  · apply dpair_ext <;> simp [advance_dual, graft_dual, advance_graft_first]
  · apply dpair_ext <;> simp [advance_dual, graft_dual, advance_graft_middle]
  · apply dpair_ext <;> simp [advance_dual, graft_dual, advance_graft_last]

omit [Finite D] in
private lemma pre_left (e : QIso (B ⊕ C) D) (g : QIso E C) :
    (e.comp ((QIso.id B).block g)).left = e.left := by
  rw [QIso.comp_toQEmb, QIso.block_toQEmb, QIso.id_toQEmb, comp_left, block_left, comp_id]
  rfl

omit [Finite D] in
private lemma pre_right (e : QIso (B ⊕ C) D) (g : QIso E C) :
    (e.comp ((QIso.id B).block g)).right = e.right.comp g.toQEmb := by
  rw [QIso.comp_toQEmb, QIso.block_toQEmb, comp_right, block_right, ← comp_assoc]
  rfl

lemma advance_comp (e : QIso (B ⊕ C) D) (g : QIso E C) :
    advance A (e.comp ((QIso.id B).block g)) =
      (advance A e).comp ((QIso.id _).block g) := by
  apply QIso.ext_emb
  apply leftRight_ext
  · rw [pre_left]
    apply leftRight_ext
    · rw [advance_ll, advance_ll]
    · rw [advance_lr, advance_lr, pre_left]
  · rw [pre_right, advance_r, pre_right, ← comp_assoc, ← advance_r]

lemma advance_basis (e : QIso (B ⊕ C) D) (g : QIso E C) :
    frame (advance A (e.comp ((QIso.id B).block g))) =
      (frame (advance A e)).comp ((DIso.id _).block (pair g)) := by
  rw [advance_comp, frame_comp_block, pair_id]

def focus (f : QIso (A ⊕ B) C) (D : Type) [Finite D] :
    QIso (A ⊕ B ⊕ D) (C ⊕ D) :=
  (f.block (.id D)).comp (.reindex (Equiv.sumAssoc ..).symm)

lemma focus_dual (f : QIso (A ⊕ B) C) :
    (focus f D).dual = focus f.dual D := by simp [focus, QIso.block_dual]

lemma focus_l (f : QIso (A ⊕ B) C) :
    (focus f D).left = (pad .inl).comp f.left := by
  rw [focus, QIso.comp_toQEmb, QIso.block_toQEmb, QIso.id_toQEmb, QIso.reindex_toQEmb,
    comp_left, left, pad_trans]
  symm
  rw [← comp_left, ← block_left f.toQEmb (QEmb.id D), left, left, comp_assoc, pad_trans]
  rfl

lemma focus_rl (f : QIso (A ⊕ B) C) :
    (focus f D).right.left = (pad .inl).comp f.right := by
  rw [focus, QIso.comp_toQEmb, QIso.block_toQEmb, QIso.id_toQEmb, QIso.reindex_toQEmb,
    comp_right, comp_left, left, right, pad_trans, pad_trans]
  symm
  rw [← comp_right, ← block_left f.toQEmb (QEmb.id D), right, left, comp_assoc, pad_trans]
  rfl

lemma focus_rr (f : QIso (A ⊕ B) C) :
    (focus f D).right.right = pad .inr := by
  rw [focus, QIso.comp_toQEmb, QIso.block_toQEmb, QIso.id_toQEmb, QIso.reindex_toQEmb,
    comp_right, comp_right, right, right, pad_trans, pad_trans]
  exact (block_right _ _).trans (comp_id _)

theorem focus_assoc (s : DSplit (Ax A) (Ax B) Panel) (h : s true = (s false).dual) :
    Assoc s (probe D) (frame (.id (B ⊕ D))) (frame (focus (s false) D)) := by
  constructor
  · apply dpair_ext <;> simp [h, QIso.id_toQEmb, id_left, focus_dual, focus_l]
  · apply dpair_ext <;> simp [h, QIso.id_toQEmb, id_left, focus_dual]
    · exact (focus_rl _).symm
    · exact (focus_rl _).symm
  · apply dpair_ext <;> simp [QIso.id_toQEmb, id_right, focus_dual]
    · exact (focus_rr _).symm
    · exact (focus_rr _).symm

end OAI.NumberTheory.BSD.C05.Vol
