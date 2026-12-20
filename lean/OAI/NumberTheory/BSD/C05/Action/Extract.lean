module

public import OAI.NumberTheory.BSD.C05.Action.Spec
public import OAI.NumberTheory.BSD.C05.Action.Family
public import OAI.NumberTheory.BSD.C05.Action.FromWall
public import OAI.NumberTheory.BSD.C05.TensorWall.Rat
public import OAI.NumberTheory.BSD.C05.TensorWall.Project
import OAI.NumberTheory.BSD.C05.Mark.Basic
import OAI.NumberTheory.BSD.C04.Wall.CoverLex
import OAI.NumberTheory.BSD.C04.Wall.Lexact

/-!
# Extracting the elliptic action

Given a family of drift-zero clones, with rational slots into the real
padding system and its recovery of a tensor wall. Extract at auxiliary
index zero. The cover axiom comes from pencil exactness by a rank-one
length calculation. Splits are those of the family, with trailing
factor converted to the rational restriction of the recovered system.
We also record the transport through the extension chain of the
identification used for that conversion.
-/

noncomputable section

namespace OAI.NumberTheory.BSD.C05.Action.Doubling
open ShaFiniteness Stage Label

variable {C : Stage} {M : MarkAlg} {b : Type} [Finite b]
variable {k : C.Scalars Kalg}

section
variable {ι : Type} {i : b ↪ ι} {D : Sheet M i 0 C}

lemma Reg.lex (hD : Reg D k) {p q : Label M b ι} (h : p.Pencil q) :
    (op D p).Lex (op D q) := by
  apply GOp.lex_iff.mpr
  intro U V W Z h₁ h₂ h₃
  rw [deg_op] at h₁ h₂ h₃
  have h₄ : W + p.deg i = Z := by rw [← h₃, ← h₁, ← h₂, add_right_comm]
  rw [GOp.pair, GOp.boundary, run_op D _ h₁, run_op D _ h₂, run_op D _ h₃, run_op D _ h₄]
  exact hD.pencil h ..

namespace Clone

variable [Finite ι] (h : Clone D k)

include h in
lemma vol_one (A : Herm ι ℚ) : (spaces D A).vol = 1 * algebraMap ℚ ℝ A.delta := by
  rw [one_mul]
  exact h.vol (slot b A)

@[implicit_reducible]
def level [C.Strict] : Level M k i where
  obj := spaces D
  D := wall D
  vol := h.vol_one
  cover := (wall D).cover_of_lex h.vol_one fun {_ _} g _ _ hs ht =>
    h.lex (.wall g hs ht)
  act := h.toReg.act
  linear := h.toReg.linear
  commutes := h.toReg.commutes
  marker_cover := by
    refine h.toReg.act.cover_of_lex h.vol_one ?_ ?_
    · intro H g
      obtain ⟨s, v, hs, _, h⟩ := g.pad i
      exact ⟨s, v, hs.le, h⟩
    · intro a c g
      exact h.lex (.mark g)

end Clone

end

/-! ### Changing trailing factor -/

section
open Obj

variable [C.Tensor] {X L R XL LR XLR : C.Obj}

lemma change_naturality {X' L' XL' N N' : C.Obj}
    {s : XL ⟶ₒ X ⊗ₒ L} {s' : XL' ⟶ₒ X' ⊗ₒ L'}
    {a : XL ⟶ₒ XL'} {f : X ⟶ₒ X'} {g : L ⟶ₒ L'} {j : N ⟶ₒ N'}
    {e : L ⟶ₒ N} {e' : L' ⟶ₒ N'}
    (h : s' ∘ₒ a = f ⊗ₕ g ∘ₒ s)
    (w : e' ∘ₒ g = j ∘ₒ e) :
    (X'.id ⊗ₕ e' ∘ₒ s') ∘ₒ a = f ⊗ₕ j ∘ₒ X.id ⊗ₕ e ∘ₒ s := by
  rw [Hom.assoc, h, Hom.tens_comp_tens_assoc, Hom.tens_comp_tens_assoc,
    Hom.comp_id, Hom.id_comp, w]

lemma change_assoc {L' R' LR' : C.Obj}
    {s₁ : XL ⟶ₒ X ⊗ₒ L}
    {s₂ : XLR ⟶ₒ XL ⊗ₒ R}
    {s₃ : XLR ⟶ₒ X ⊗ₒ LR}
    {s₄ : LR ⟶ₒ L ⊗ₒ R}
    {t : LR' ⟶ₒ L' ⊗ₒ R'}
    {f : L ⟶ₒ L'} {g : R ⟶ₒ R'} {k : LR ⟶ₒ LR'}
    (h : (assoc X L R).hom ∘ₒ s₁ ⊗ₕ R.id ∘ₒ s₂ = X.id ⊗ₕ s₄ ∘ₒ s₃)
    (w : f ⊗ₕ g ∘ₒ s₄ = t ∘ₒ k) :
    (assoc X L' R').hom ∘ₒ (X.id ⊗ₕ f ∘ₒ s₁) ⊗ₕ R'.id ∘ₒ XL.id ⊗ₕ g ∘ₒ s₂ =
      X.id ⊗ₕ t ∘ₒ X.id ⊗ₕ k ∘ₒ s₃ := by
  rw [Hom.tens_comp_tens_assoc, Hom.comp_id, Hom.id_comp, ← Hom.comp_id g,
    Hom.tens_comp, Hom.assoc, ← Hom.assoc, assoc_nat, Hom.assoc, h,
    Hom.tens_comp_tens_assoc, Hom.tens_comp_tens_assoc, w]

end

/-! ### Slots for rational extraction -/

open Padding Function.Embedding

@[expose] public section

abbrev rightSlot {ι : Type} (U : Herm ι ℚ) : PVtx ι := wallSlot (U.cast ℝ)

abbrev rightWall {ι : Type} (p : WallPos ι ℚ) : PLbl ι := .ofAdd (p.cast ℝ)

abbrev left (b : Type) (e : Edge) := inl.trans (e.first b b).toEmbedding

abbrev right (b : Type) (e : Edge) := inr.trans (e.first b b).toEmbedding

abbrev pairWall (e : Edge) (p : WallPos (e.src.first b b) ℚ)
    (q : WallPos (e.layer.axes b) ℚ) :=
  p.pad (left b e) + q.pad (right b e)

/-- Keep splits with padding at the empty face and rational width,
with wall splitting for rational labels on both sides. -/
def slots (b : Type) [Finite b] : Slots (padShape b) b where
  vs e U y W := ∃ V, y = rightSlot V ∧ (U.block V).reindex (e.first b b) = W
  ls e p a r := ∃ q, a = rightWall q ∧ pairWall e p q = r

lemma left_first (b : Type) (e : Edge) :
    (e.src.firstLeft b b).trans (left b e) = e.dst.firstLeft b b :=
  e.first_trans_left ..

end

lemma rightHas {ι : Type} (p : WallPos ι ℚ) {U V} (h : U + p.weight = V) :
    (pShape ι).Has (rightSlot U) (rightWall p) (rightSlot V) :=
  wallHas _ ((WallAct.rat_cast p).mpr h)

abbrev target (b : Type) [Finite b] (M : MarkAlg) := fam (slots b) M 0

section
variable (e : Edge)
variable {U U' : Herm (e.src.first b b) ℚ} {V V' : Herm (e.layer.axes b) ℚ}
variable {W W' : Herm (e.dst.first b b) ℚ}

lemma vs (h : (U.block V).reindex (e.first b b) = W) :
    (target b M).VSplit e (slot b U) (rightSlot V) (slot b W) :=
  ⟨⟨V, rfl, h⟩, rfl⟩

lemma ls_wall (p : WallPos (e.src.first b b) ℚ) (q : WallPos (e.layer.axes b) ℚ) :
    (target b M).LSplit e (ofWall p) (rightWall q) (ofWall (pairWall e p q)) :=
  ⟨⟨q, rfl, rfl⟩, rfl⟩

lemma ls_mark (a : M.Lbl b) :
    (target b M).LSplit e (ofMark a) 1 (ofMark a) :=
  ⟨⟨0, by simp [rightWall], by simp [pairWall, ofMark]⟩, rfl⟩

omit [Finite b] in
lemma mark_block (H : Herm b ℚ)
    (h : (U.block V).reindex (e.first b b) = W)
    (h' : (U'.block V).reindex (e.first b b) = W')
    (hu : U + H.pad (e.src.firstLeft b b) = U') :
    W + H.pad (e.dst.firstLeft b b) = W' := by
  rw [← h, ← h', ← hu, Herm.reindex_block_pad, Herm.reindex_block_pad,
    Herm.pad_add, Herm.pad_pad, ← left_first, add_right_comm]

omit [Finite b] in
lemma wall_block {p q}
    (h : (U.block V).reindex (e.first b b) = W)
    (h' : (U'.block V').reindex (e.first b b) = W')
    (hp : U + WallPos.weight p = U') (hq : V + WallPos.weight q = V') :
    W + (pairWall e p q).weight = W' := by
  rw [← h, ← h', ← hp, ← hq, Herm.reindex_block_pad, Herm.reindex_block_pad,
    pairWall, map_add, WallPos.weight_pad, WallPos.weight_pad, Herm.pad_add, Herm.pad_add]
  exact add_add_add_comm ..

end

/-! ### Extraction -/

section

variable [C.Tensor] {P : Pad b C} {Y : TensorWall ℝ C}
variable (D : Family (target b M) P) (f : P.FromWall Y)
variable (e : Edge)
variable {U U' : Herm (e.src.first b b) ℚ} {V V' : Herm (e.layer.axes b) ℚ}
variable {W W' : Herm (e.dst.first b b) ℚ}

def iso (h : (U.block V).reindex (e.first b b) = W) :
    spaces (D.tier e.dst) W ≅ₒ spaces (D.tier e.src) U ⊗ₒ Y.rat.obj V :=
  (D.pads.split e (vs e h)).trans ((Obj.Iso.refl _).tens (f.iso _ (V.cast ℝ)))

lemma naturality_wall (p : WallPos (e.src.first b b) ℚ) (q : WallPos (e.layer.axes b) ℚ)
    (h : (U.block V).reindex (e.first b b) = W)
    (h' : (U'.block V').reindex (e.first b b) = W')
    (hp : U + p.weight = U') (hq : V + q.weight = V') :
    (iso D f e h').hom ∘ₒ (wall (D.tier e.dst) (pairWall e p q)).run W W' =
      (wall (D.tier e.src) p).run U U' ⊗ₕ (Y.rat.D q).run V V' ∘ₒ (iso D f e h).hom := by
  rw [run_wall _ _ hp, run_wall _ _ (wall_block e h h' hp hq)]
  exact change_naturality
    (D.pads.naturality e (vs e h) (vs e h') (ls_wall e p q)
      (has_wall p hp) (rightHas q hq) (has_wall _ (wall_block e h h' hp hq)))
    (f.wall _ _ ((WallAct.rat_cast q).mpr hq))

lemma naturality_refl (l : Layer) (A : Herm (l.axes b) ℝ) :
    (f.iso l A).hom ∘ₒ (P.layer l).map 1 ((pShape _).has_one (wallSlot A)) =
      (Y.obj A).id ∘ₒ (f.iso l A).hom := by
  rw [Rep.map_one, Obj.Hom.comp_id, Obj.Hom.id_comp]

variable {D} (hD : ∀ t, Clone (D.tier t) k)

lemma naturality_mark (a : M.Lbl b)
    (h : (U.block V).reindex (e.first b b) = W)
    (h' : (U'.block V).reindex (e.first b b) = W')
    (ha : U + a.wt.pad (e.src.firstLeft b b) = U') :
    (iso D f e h').hom ∘ₒ ((hD e.dst).toReg.act a).run W W' =
      ((hD e.src).toReg.act a).run U U' ⊗ₕ (Y.rat.obj V).id ∘ₒ (iso D f e h).hom := by
  have hw := mark_block e _ h h' ha
  rw [Reg.run_act _ _ ha, Reg.run_act _ _ hw]
  exact change_naturality
    (D.pads.naturality e (vs e h) (vs e h') (ls_mark e a)
      (has_mark a ha) ((pShape _).has_one _) (has_mark a hw))
    (naturality_refl f _ _)

variable [C.Strict]

def extract_split :
    Split (e.first b b) (hD e.src).level (Y.rat.sys _) (hD e.dst).level where
  iso := iso D f e
  wall p q := naturality_wall D f e p q
  marker a := naturality_mark f e hD a

def extract : Trio b M k Y.rat where
  X := (hD .lo).level
  XL := (hD .mid).level
  XLR := (hD .hi).level
  xL := extract_split f .loMid hD
  xlR := extract_split f .midHi hD
  xLR := extract_split f .loHi hD
  assoc h₁ h₂ h₃ h₄ :=
    change_assoc
      (D.pads.assoc (vs .loMid h₁) (vs .midHi h₂) (vs .loHi h₃)
        (wallSplit (Herm.block_cast_rat h₄)))
      (f.split (Herm.block_cast_rat h₄))

end

public theorem HasClones.extract {A : Env} {P : Pad b A.C} {Y : TensorWall ℝ A.C}
    (h : HasClones (slots b) M 0 P) (f : P.FromWall Y) :
    Nonempty (Trio b M A.scalars Y.rat) := by
  obtain ⟨D, hD⟩ := h
  exact ⟨Doubling.extract f hD⟩

end OAI.NumberTheory.BSD.C05.Action.Doubling

/-! ### Transport of the trailing identification -/

namespace OAI.NumberTheory.BSD.C05.Padding
open ShaFiniteness Stage
open TensorWall.ProjectAux

variable {b : Type} [Finite b] {C C' : Stage} [C.Tensor] [C'.Tensor]
variable {P : Pad b C} {Y : TensorWall ℝ C}

/-- Postcompose both sides, retaining all wall compatibilities. -/
public def FromWall.post (f : P.FromWall Y)
    (F : AddFun C C') [F.Monoidal] [F.RExact] [F.Vol] :
    (P.post F).FromWall (Y.proj F) where
  iso l U := F.mapIso (f.iso l U)
  wall l p := fun h =>
    pass (f.wall l p h) ((F.root_rel_map _).comp (F.root_rel_map _))
      ((F.root_rel_map _).comp (F.root_rel_map _))
  split h :=
    pass (f.split h)
      (((F.root_rel_map _).tens (F.root_rel_map _)).comp (projPair F _).hom)
      ((projPair F _).hom.comp (F.root_rel_map _))

end OAI.NumberTheory.BSD.C05.Padding
