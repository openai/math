module

public import OAI.AlgebraicGeometry.Langlands.EtaleTheory.HTheory.Square
public import OAI.AlgebraicGeometry.Langlands.EtaleTheory.Var.GlobalBase
import OAI.NumberTheory.Langlands.AG.Finite

/-! # Fiber products for specialization -/

@[expose] public section

noncomputable section

namespace OAI.AlgebraicGeometry.Langlands.EtaleTheory.Fall

open NumberTheory.Langlands

open AG Space _root_.CategoryTheory HTheory

variable {R : Type} [CommRing R] (X : Var R)

/-- Relative square. -/
abbrev box := pb X.obj.hom X.obj.hom
abbrev fst : box X ⟶ X.obj.left := pb.fst _ _
abbrev snd : box X ⟶ X.obj.left := pb.snd _ _
abbrev base := fst X ≫ X.obj.hom
abbrev diag := diagonal X.obj.hom

lemma proper_base : Proper (base X) :=
  (X.proper.base (pb.isPullback _ _).flip).comp X.proper

lemma diag_fst : diag X ≫ fst X = 𝟙 _ := rfl
lemma diag_snd : diag X ≫ snd X = 𝟙 _ := rfl

variable {X} {K : Type} [Field K] {Y : Var K} {f : R →+* K}
  (y : X.BaseOver f Y)
  {D : Over (spec K)} (u v : D ⟶ Y.obj)

def pair : D.left ⟶ box X :=
  pb.lift (u.left ≫ y.top) (v.left ≫ y.top) <| by
    rw [Category.assoc, Category.assoc, y.sq.w, Over.w_assoc, Over.w_assoc]

lemma pair_fst : pair y u v ≫ fst X = u.left ≫ y.top := rfl
lemma pair_snd : pair y u v ≫ snd X = v.left ≫ y.top := rfl

lemma pair_base : pair y u v ≫ base X = D.hom ≫ sp f := by
  rw [base, ← Category.assoc, pair_fst, Category.assoc, y.sq.w, Over.w_assoc]

private lemma diagonal_hit {T : Space ℤ} {a : T ⟶ D.left} {b : T ⟶ X.obj.left}
    (e : a ≫ pair y u v = b ≫ diag X) :
    a ≫ u.left = a ≫ v.left ∧ (a ≫ u.left) ≫ y.top = b := by
  have h := congrArg (· ≫ fst X) e
  have k := congrArg (· ≫ snd X) e
  change (a ≫ u.left) ≫ y.top = b at h
  change (a ≫ v.left) ≫ y.top = b at k
  refine ⟨y.sq.hom_ext (h.trans k.symm) ?_, h⟩
  rw [Category.assoc, Over.w, Category.assoc, Over.w]

lemma pair_off (h : Disjoint (Set.range (ptMap u.left)) (Set.range (ptMap v.left))) :
    ∀ p, ptMap (pair y u v) p ∉ Set.range (ptMap (diag X)) := by
  intro p hx
  let sq := pb.isPullback (pair y u v) (diag X)
  obtain ⟨k, rfl⟩ : p ∈ Set.range (ptMap (pb.fst (pair y u v) (diag X))) := by
    rw [sq.range_ptMap]; exact hx
  apply Set.disjoint_left.mp h (Set.mem_range_self (f := ptMap u.left) (ptMap (pb.fst _ _) k))
  refine ⟨ptMap (pb.fst _ _) k, ?_⟩
  rw [← ptMap_comp, ← ptMap_comp, (diagonal_hit _ _ _ sq.w).1]

variable {d : ℕ} (i : D ⟶ Y.obj) (S : Square D d)

/-- Fiber-component square to total square. -/
abbrev frame := pair y (S.l ≫ i) (S.r ≫ i)

lemma frame_diag (hi : OpenImm i.left) :
    IsPullback S.diag.left (i.left ≫ y.top) (frame y i S) (diag X) := by
  have := hi.mono
  have l : S.diag.left ≫ S.l.left = 𝟙 _ := congrArg Over.Hom.left (S.pair_l ..)
  have r : S.diag.left ≫ S.r.left = 𝟙 _ := congrArg Over.Hom.left (S.pair_r ..)
  apply IsPullback.mk'
  · apply pb.hom_ext
    · exact show ((S.diag.left ≫ S.l.left) ≫ (i.left ≫ y.top)) = i.left ≫ y.top by rw [l]; rfl
    · exact show ((S.diag.left ≫ S.r.left) ≫ (i.left ≫ y.top)) = i.left ≫ y.top by rw [r]; rfl
  · intro T a b e _
    have h := congrArg (· ≫ S.l.left) e
    simpa only [Category.assoc, l, Category.comp_id] using h
  · intro T a b e
    obtain ⟨u, v⟩ := diagonal_hit _ _ _ e
    refine ⟨a ≫ S.l.left, S.sq.hom_ext ?_ ?_, v⟩
    · rw [Category.assoc, l, Category.comp_id]
    · rw [Category.assoc, r, Category.comp_id]
      exact (cancel_mono i.left).mp u

private lemma mixed {W : Space ℤ}
    {a : W ⟶ D.left} {b : W ⟶ Y.obj.left} {t : W ⟶ box X}
    (sq : IsPullback a b D.hom Y.obj.hom)
    (et : t ≫ fst X = a ≫ i.left ≫ y.top) (eb : t ≫ snd X = b ≫ y.top) :
    IsPullback t a (fst X) (i.left ≫ y.top) := by
  have ex : IsPullback (snd X) (fst X) X.obj.hom X.obj.hom :=
    (pb.isPullback _ _).flip
  refine .of_right ?_ et ex
  rw [eb, Category.assoc, y.sq.w, Over.w_assoc]
  exact sq.flip.paste_horiz y.sq

lemma frame_cartesian (T : Square Y.obj d) :
    IsPullback (frame y (𝟙 _) T) T.Y.hom (base X) (sp f) := by
  rw [← Over.w T.l]
  exact (mixed y (𝟙 _) T.sq (t := frame y (𝟙 _) T) rfl rfl).paste_vert y.sq

/-- The arrow from the fiber-component square to total square is open
in the base change along the first factor. -/
private lemma frame_middle (hi : OpenImm i.left) :
    ∃ (W : Space ℤ) (a : W ⟶ D.left) (t : W ⟶ box X) (j : S.Y.left ⟶ W),
      IsPullback t a (fst X) (i.left ≫ y.top) ∧ OpenImm j ∧ j ≫ t = frame y i S := by
  let sq := pb.isPullback D.hom Y.obj.hom
  let a := pb.fst D.hom Y.obj.hom
  let b := pb.snd D.hom Y.obj.hom
  let t := pb.lift (a ≫ i.left ≫ y.top) (b ≫ y.top) (f := X.obj.hom) (g := X.obj.hom)
    (by rw [Category.assoc, Category.assoc, Category.assoc, y.sq.w, Over.w_assoc, sq.w_assoc])
  let j := pb.lift S.l.left (S.r.left ≫ i.left) (f := D.hom) (g := Y.obj.hom)
    (by rw [Category.assoc, Over.w i, S.sq.w])
  refine ⟨_, a, t, j, mixed y i sq rfl rfl,
    hi.base (show IsPullback S.r.left j i.left b from IsPullback.flip ?_), rfl⟩
  refine IsPullback.of_right ?_ rfl sq
  rw [Over.w]
  exact S.sq

/-- It is even open in the base change along the field. -/
lemma frame_factor (hi : OpenImm i.left) :
    ∃ (W : Space ℤ) (a : W ⟶ spec K) (t : W ⟶ box X) (j : S.Y.left ⟶ W),
      IsPullback t a (base X) (sp f) ∧ OpenImm j ∧ j ≫ t = frame y i S := by
  obtain ⟨V, b, u, k, sq, hk, e⟩ := frame_middle y i S hi
  let sq' := pb.isPullback (fst X) y.top
  obtain ⟨g, hg1, hg2⟩ := sq'.exists_lift u (b ≫ i.left) sq.w
  refine ⟨_, _, _, k ≫ g, sq'.paste_vert y.sq, hk.comp
    (hi.base (.flip (.of_right ?_ hg2 sq'))), ?_⟩
  · rw [hg1]
    exact sq
  · rw [Category.assoc, hg1, e]

/-- An avatar of the relative blowup, inducing resolutions
on each fiber-component diagonal. -/
structure Wall (X : Var R) (d : ℕ) where
  B : Space ℤ
  p : B ⟶ box X
  line : Pic B
  proper : Proper p
  resolution {K : Type} [Field K] [IsAlgClosed K] {f : R →+* K} {Y : Var K}
      (y : X.BaseOver f Y) {D : Over (spec K)}
      (i : D ⟶ Y.obj) (hi : OpenImm i.left) (S : Square D d) :
    ∃ (ρ : Resolution d S.diag) (j : ρ.B.left ⟶ B),
      IsPullback j ρ.π.left p (frame y i S) ∧ Pic.pull j line = ρ.s.L.cls
  off {D : Space ℤ} (g : D ⟶ box X)
      (h : ∀ x, ptMap g x ∉ Set.range (ptMap (diag X))) :
    ∃ j : D ⟶ B, j ≫ p = g ∧ Pic.pull j line = 0

end OAI.AlgebraicGeometry.Langlands.EtaleTheory.Fall
