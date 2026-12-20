module

public import OAI.NumberTheory.BSD.C05.Action.Extract
import OAI.NumberTheory.BSD.C05.Grid.Pad.Join
import OAI.NumberTheory.BSD.C05.Grid.Pad.Scale
import OAI.NumberTheory.BSD.C05.Grid.Raise.Transport
import OAI.NumberTheory.BSD.C04.Herm.Block
import OAI.NumberTheory.BSD.C04.Herm.Basic
import OAI.NumberTheory.BSD.C04.Wall.Lexact

/-!
# The conic substitution as restriction of padded families

Here at a fixed value of each parameter.
-/

noncomputable section

namespace OAI.NumberTheory.BSD.C05.Action.Substitution
open ShaFiniteness Stage Doubling

variable {M : MarkAlg} {b ι : Type}

@[expose] public section

/-- First-kind width. -/
def first (i : b ↪ ι) (α : ℝ) (W : Herm ι ℚ) (R : Herm b ℚ) : Herm ι ℝ :=
  W.cast ℝ + (α • 1 - R.cast ℝ).pad i

/-- Second-kind width. -/
def second (δ : ℚ) (ε : ℝ) (R : Herm b ℚ) : Herm b ℝ :=
  ε • 1 + (δ : ℝ)^2 • R.cast ℝ

end

variable (δ : ℚ) (α ε : ℝ)

/-! ### Marker dilation -/

variable [Finite b]

def dil (a : M.Lbl b) : M.Lbl b := a.pull (δ • (1 : Herm b ℚ).mat)

lemma wt_dil (a : M.Lbl b) : (dil δ a).wt = δ^2 • a.wt := by
  classical
  let := Fintype.ofFinite b
  rw [dil, MarkAlg.Lbl.wt_pull, Herm.mat_one]
  ext
  rw [Herm.mat_push, Matrix.conjTranspose_smul, Matrix.conjTranspose_one, Matrix.smul_mul,
    Matrix.mul_smul, Matrix.one_mul, Matrix.mul_one, star_trivial, smul_smul, Herm.mat_smul,
    pow_two]

lemma pencil_dil (hδ : δ ≠ 0) {a c : M.Lbl b} (h : a.Pencil c) :
    (dil δ a).Pencil (dil δ c) := by
  refine ⟨h.1.pull _, ?_⟩
  obtain ⟨t, v, ht, hv, e⟩ := h.2
  exact ⟨δ^2 * t, v, mul_pos (sq_pos_of_ne_zero hδ) ht, hv, by rw [wt_dil, e, mul_smul]⟩

/-! ### Map of shapes -/

variable [Finite ι]

def lbl : Label M b ι →* FLbl M (DPair ι b) where
  toFun a := ⟨.single false (a.wall.cast ℝ), dil δ a.mark⟩
  map_one' := FLbl.ext (by simp) (MarkAlg.Lbl.one_pull _)
  map_mul' a c := FLbl.ext (by simp [DWallPos.single_add]) (a.mark.mul_pull ..)

lemma walls_lbl (a : Label M b ι) :
    (lbl δ a).walls = .single false (a.wall.cast ℝ) := rfl

lemma lbl_mark (a : M.Lbl b) :
    lbl (ι := ι) δ (.ofMark a) = .ofMark (dil δ a) :=
  FLbl.ext (by simp [walls_lbl, Label.ofMark]) rfl

lemma lbl_wall (w : Wall ι) (s : Thick ℚ) :
    lbl (M := M) (b := b) δ (.ofWall (WallPos.single w s)) =
      .wall ⟨false, w⟩ s.val := by
  refine FLbl.ext ?_ (MarkAlg.Lbl.one_pull _)
  rw [walls_lbl, FLbl.walls_wall, DWall.single_mk _ _ (Rat.cast_nonneg.mpr s.property)]
  change DWallPos.single (ι := DPair ι b) false ((WallPos.single w s).cast ℝ) = _
  rw [WallPos.cast_single]
  rfl

lemma pencil_lbl (hδ : δ ≠ 0) {a c : Label M b ι} (h : a.Pencil c) :
    (lbl δ a).Pencil (lbl δ c) := by
  cases h with
  | mark h =>
    rw [lbl_mark, lbl_mark]
    exact .mark (pencil_dil δ hδ h)
  | wall h hs ht =>
    rw [lbl_wall, lbl_wall]
    exact .wall (.mk h) (Rat.cast_pos.mpr hs) (Rat.cast_pos.mpr ht)

lemma deg_lbl (a : Label M b ι) :
    (lbl δ a).deg =
      DWidth.single false (a.wall.weight.cast ℝ) +
      DWidth.single true ((δ : ℝ)^2 • a.mark.wt.cast ℝ) := by
  have e : (lbl δ a).mark = dil δ a.mark := rfl
  rw [FLbl.deg, walls_lbl, e, DWallPos.weight_single, WallPos.weight_cast, wt_dil,
    Herm.cast_smul_algebraMap, map_pow]
  rfl

variable (i : b ↪ ι)

abbrev empty : {f : DFace (DPair ι b) // f = ⊥} := ⟨⊥, rfl⟩

abbrev width (x : Vtx b ι) : DWidth (DPair ι b) :=
  .pair (first i α x.1 x.2) (second δ ε x.2)

omit [Finite ι] in
lemma inc (W : Herm ι ℚ) (R : Herm b ℚ) (a : Label M b ι) :
    first i α W R + a.wall.weight.cast ℝ =
      first i α (W + a.deg i) (R + a.mark.wt) := by
  rw [first, first, Label.deg, ← add_assoc W, Herm.cast_add, Herm.cast_add, Herm.cast_add,
    Herm.cast_pad, ← sub_sub, Herm.pad_sub _ (a.mark.wt.cast ℝ),
    add_right_comm, add_assoc (_ + _) ((a.mark.wt.cast ℝ).pad i),
    add_sub_cancel]

lemma width_has {x y : Vtx b ι} {a : Label M b ι}
    (h : (shape M i (.id _)).Has x a y) :
    width δ α ε i x + (lbl δ a).deg = width δ α ε i y := by
  rw [deg_lbl]
  unfold width
  rw [← h.1, ← h.2, AddMonoidHom.id_apply]
  apply dpair_ext
  · simpa using inc α i x.1 x.2 a
  · simp [second, Herm.cast_add, smul_add, add_assoc]

@[implicit_reducible]
def hom : (shape M i (.id _)).Hom (FShape M (DPair ι b) (fun f => f = ⊥)) where
  vtx x := ⟨empty, width δ α ε i x⟩
  lbl := lbl δ
  has h := ⟨le_rfl, width_has _ _ _ _ h⟩

/-! ### Regularity after restriction -/

section
variable {C : Stage} (d : EDiag M (DPair ι b) C)
variable {k : C.Scalars Kalg}

lemma pre_map {x y : Vtx b ι} {a : Label M b ι}
    (h : (shape M i (.id _)).Has x a y) :
    (d.pre (hom δ α ε i)).map a h =
      (d.op empty (lbl δ a)).run (width δ α ε i x) (width δ α ε i y) :=
  (d.op_run _ _ (width_has _ _ _ _ h)).symm

lemma lbl_scalar (r : Kalg) :
    lbl (ι := ι) δ (.ofMark (M.scalar b r)) = .scalar r := by
  rw [lbl_mark, dil, MarkAlg.Lbl.scalar_pull]; rfl

lemma pre_reg (hδ : δ ≠ 0) (h : d.Reg k) :
    Reg (d.pre (hom δ α ε i)) k where
  add hadd := by
    intros
    rw [pre_map, pre_map, pre_map, lbl_mark, lbl_mark, lbl_mark]
    exact (h.rels.add _ (hadd.pull _) ..).symm
  scalar r x _ := by
    rw [pre_map, lbl_scalar]
    exact h.rels.scalar ..
  pencil {_ _} hp {_ _ _ _} h₁ h₂ h₃ h₄ := by
    rw [pre_map, pre_map, pre_map, pre_map]
    exact (h.pencil _ (pencil_lbl δ hδ hp)).lexact
      (width_has _ _ _ _ h₁) (width_has _ _ _ _ h₂) (width_has _ _ _ _ h₃)

end

/-! ### Compatibility with split formulas -/

abbrev source (b : Type) [Finite b] (M : MarkAlg) := fam (slots b) M (.id _)

section
variable (e : Edge)

lemma widths {x : Vtx b (e.src.first b b)}
    {V : Herm (e.layer.axes b) ℚ} {z : Vtx b (e.dst.first b b)}
    (hs : (x.1.block V).reindex (e.first b b) = z.1) (he : x.2 = z.2) :
    width δ α ε (e.dst.firstLeft b b) z =
      (e.pad b b b).joinWidth (width δ α ε (e.src.firstLeft b b) x) (V.cast ℝ) := by
  apply dpair_ext
  · rw [PadEdge.joinWidth_pad_false, width, width, DWidth.pair_false, DWidth.pair_false,
      first, first, he, ← hs, Herm.reindex_block_pad, Herm.cast_add, Herm.cast_pad,
      Herm.cast_pad, Herm.pad_add, Herm.pad_pad, ← left_first, add_right_comm]
    rfl
  · rw [e.joinWidth_true, width, width, DWidth.pair_true, DWidth.pair_true, he]

lemma labels {a : Label M b (e.src.first b b)} {c : Label M b (e.dst.first b b)}
    {q : WallPos (e.layer.axes b) ℚ}
    (hs : pairWall e a.wall q = c.wall) (he : a.mark = c.mark) :
    lbl δ c = (e.pad b b b).joinLbl (lbl δ a) (rightWall q) := by
  apply FLbl.ext
  · apply dpair_ext
    · rw [PadEdge.walls_joinLbl_false, walls_lbl, walls_lbl,
        DWallPos.single_same, DWallPos.single_same, ← hs, pairWall, map_add,
        WallPos.cast_pad, WallPos.cast_pad]
      rfl
    · rw [e.walls_joinLbl_true, walls_lbl, walls_lbl,
        DWallPos.single_ne (by decide), DWallPos.single_ne (by decide)]
  · rw [e.mark_joinLbl]
    exact congrArg (dil δ) he.symm

end

@[implicit_reducible]
def famHom : (source b M).Hom (famShape M b b b (fun _ f => f = ⊥)) where
  tier t := hom δ α ε (t.firstLeft b b)
  vsplit e {_ _ _} h := by
    obtain ⟨⟨_, rfl, hs⟩, he⟩ := h
    exact ⟨(PadEdge.joinFace_bot _).symm, widths _ _ _ _ hs he⟩
  lsplit e {_ _ _} h := by
    obtain ⟨⟨_, rfl, hs⟩, he⟩ := h
    exact labels _ _ hs he

/-- Substitution on a terminal diagram family, with rescaling by a
spectator (on the left, hence compatible with padding). -/
public theorem finite_stage {A : Env} {P : Pad b A.C}
    (hδ : δ ≠ 0) (D : EFam M b b P)
    (h : ∀ t, (D.tier t).Reg A.scalars) (X : A.C.Obj) :
    ∃ D' : Family (fam (slots b) M (.id _)) P,
      (∀ t, Reg (D'.tier t) A.scalars) ∧
      ∀ t (x : Vtx b (t.first b b)), ((D'.tier t).obj x).vol =
        X.vol * ((D.tier t).cell ⟨⊥, rfl⟩ (.pair
          (first (t.firstLeft b b) α x.1 x.2) (second δ ε x.2))).vol := by
  refine ⟨(D.scale X).pre (famHom δ α ε), ?_, ?_⟩
  · intro t
    have r := (h t).post X.tensLeft (A.k.tensLeft_linear X)
    exact pre_reg δ α ε _ _ hδ r
  · intro t x
    exact TensorVol.vol_tens X _

end OAI.NumberTheory.BSD.C05.Action.Substitution
