module
public import OAI.NumberTheory.BSD.C06.Diagonal.Build
import OAI.NumberTheory.BSD.Cat.Cyl.CorrLink
import OAI.NumberTheory.BSD.Cat.TensorBasic

/-!
# Splicing the candidates

Compatibility at split widths in the auxiliary trio.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BSD.C06.Diagonal

open ShaFiniteness Stage Obj
open scoped Corr

section

variable {C D : Stage} {F : AddFun C D} [F.Exact]
  {X Y Z : C.Obj} {X' Y' Z' : D.Obj}
  {l : F.Link X X'} {m : F.Link Y Y'} {n : F.Link Z Z'}

omit [F.Exact] in
lemma of_comm_inv {u : X ⟶ₒ Y} {u' : X' ⟶ₒ Y'}
    (h : m.iso.symm.hom ∘ₒ u' = F.map u ∘ₒ l.iso.symm.hom) :
    l.relHom m u u' := by
  rw [l.relHom_iff_apply]
  intro x
  have t : m.iso.symm (u' (l.iso x)) = F.map u (l.iso.symm (l.iso x)) :=
    DFunLike.congr_fun h (l.iso x)
  simpa using congrArg m.iso t.symm

lemma rel_weft {u : X ⟶ₒ Z} {u' : X' ⟶ₒ Z'}
    {v : Y ⟶ₒ Z} {v' : Y' ⟶ₒ Z'} {q : Z.Cut} {q' : Z'.Cut}
    (hu : l.relHom n u u') (hv : m.relHom n v v') (hq : n.relCut q q') :
    l.relCorr m (.ofCut (weft u v q)) (.ofCut (weft u' v' q')) :=
  (((hu.comp (l.rel_fst m)).sub (hv.comp (l.rel_snd m))).comap hq).ofCut

omit [F.Exact] in
lemma rel_sup [F.RExact] {ι : Type} (s : Finset ι) {q : ι → X.Cut} {q' : ι → X'.Cut}
    (h : ∀ i, l.relCut (q i) (q' i)) : l.relCut (s.sup q) (s.sup q') := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using l.rel_bot
  | insert i s _ ih => rw [Finset.sup_insert, Finset.sup_insert]; exact (h i).sup ih

lemma via_root {r : Corr X Y} {r' : Corr X' Y'}
    (h : l.relCorr m r r') :
    r' = (l.iso.symm.hom.corr ;;ₒ F.corr r ;;ₒ m.iso.hom.corr) := by
  have hl := l.rel_change (F.root X)
  have hm := (F.root Y).rel_change m
  rw [l.change_root] at hl
  rw [m.root_change] at hm
  exact h.congr_eq (hl.hom.corr.trans ((F.root_rel_corr _).trans hm.hom.corr)) (by
    change r = (.diag X ;;ₒ r ;;ₒ .diag Y)
    simp)

end

namespace Scale

variable {C : Stage} {M : MarkAlg} {k : C.Scalars Kalg}
  {α β : Type} [Finite α] [Finite β] (d : Scale)

def chunk : Thick ℚ := ⟨d.bite,d.bite_pos.le⟩

lemma trash_eq [Fintype α] (e : α ↪ β) (X : Input M k α β) (A) :
    d.trash e X A = Finset.univ.sup fun i => (X.D.single (diffWall e i) d.chunk).range A := by
  classical
  have s : (d.face e).support = Finset.univ.image (diffWall e) := by ext; simp [d.mem_face]
  rw [trash, WallAct.faceCut, s, Finset.sup_image]
  refine Finset.sup_congr rfl fun i _ => ?_
  have h : (d.face e).thickness (diffWall e i) = d.chunk :=
    Subtype.ext (d.bite_face e i)
  simp only [Function.comp_apply, h]

open C05.Action

def splice (R : Herm α ℚ) :
    Herm.Slice (α ⊕ α) (α ⊕ α ⊕ α) ℚ :=
  (Herm.Slice.blockInl R).trans (.reindex (Equiv.sumAssoc ..))

omit [Finite α] in
lemma splice_axes (R : Herm α ℚ) :
    (both (.refl α)).trans (splice R).e = both .inl := by
  ext (_|_) <;> rfl

variable [C.Tensor] {Y : TensorWall ℚ C}
  (T : Trio α M k Y) (R : Herm α ℚ)
  {I J : Herm (α ⊕ α) ℚ} {I' J' : Herm (α ⊕ α ⊕ α) ℚ}
  (hi : (splice R).w I = I') (hj : (splice R).w J = J')

def spLink (hi : (splice R).w I = I') :
    (Y.obj R).tensRight.Link (T.XL.obj I) (T.XLR.obj I') :=
  ⟨(T.xlR.iso hi).symm⟩

lemma spLink_inv : (spLink T R hi).iso.symm.hom = (T.xlR.iso hi).hom :=
  congrArg Iso.hom (Iso.symm_symm _)

lemma rel_marker (a : M.Lbl α) (ha : I + a.wt.pad .inl = J) :
    (spLink T R hi).relHom (spLink T R hj) ((T.XL.act a).run I J) ((T.XLR.act a).run I' J') := by
  apply of_comm_inv
  rw [spLink_inv, spLink_inv]
  exact T.xlR.marker a hi hj ha

lemma rel_wall {p : WallPos (α ⊕ α) ℚ} {p'}
    (hp : WallPos.pad (splice R).e p = p')
    (hw : I + WallPos.weight p = J) :
    (spLink T R hi).relHom (spLink T R hj) ((T.XL.D p).run I J) ((T.XLR.D p').run I' J') := by
  subst p'
  apply of_comm_inv
  have h := T.xlR.wall p 0 hi hj hw (by simp)
  rw [map_zero, add_zero, WallAct.zero, GOp.run_one] at h
  rw [spLink_inv, spLink_inv]
  exact h

lemma rel_wall_range {p : WallPos (α ⊕ α) ℚ} {p'}
    (hp : WallPos.pad (splice R).e p = p') :
    (spLink T R hj).relCut ((T.XL.D p).range J) ((T.XLR.D p').range J') := by
  subst p' J'
  let I := J - WallPos.weight p
  have he : I + WallPos.weight p = J := sub_add_cancel ..
  rw [GOp.range_eq _ (i := I) (by rwa [T.XL.D.deg]),
    GOp.range_eq _ (i := (splice R).w I) (by rw [T.XLR.D.deg, ← Herm.Slice.add_weight, he])]
  exact (rel_wall T R (I := I) (J := J) rfl rfl rfl he).range

lemma rel_trash :
    (spLink T R hj).relCut (d.trash (.refl _) T.XL J) (d.trash .inl T.XLR J') := by
  let := Fintype.ofFinite α
  rw [trash_eq, trash_eq]
  apply rel_sup
  intro i
  apply rel_wall_range
  rw [WallPos.pad_single, pad_diffWall _ _ _ (splice_axes R)]

omit [Finite α] in
lemma splice_base (A : Herm α ℚ) : (splice R).w (d.base α A) = d.base α (A.block R) :=
  Herm.reindex_sumAssoc_block _ _ _

lemma splice_loft (A H : Herm α ℚ) (b) :
    (splice R).w (d.loft (.refl _) A H b) = d.loft .inl (A.block R) H b := by
  rw [loft, (splice R).add_weight, d.pad_advance _ _ _ (splice_axes R),
    splice_base, loft]

lemma rel_den (A H : Herm α ℚ) :
    (spLink T R (d.splice_base R A)).relHom (spLink T R (d.splice_loft R A H false))
      ((d.den (.refl _) T.XL H).run _ _) ((d.den .inl T.XLR H).run _ _) :=
  rel_wall T R _ _ (d.pad_advance _ _ _ (splice_axes R) ..) rfl

omit [Finite α] in
lemma splice_marker (A H : Herm α ℚ) :
    (splice R).w (d.base α A + H.pad .inl) =
      d.base α (A.block R) + H.pad .inl := by
  rw [(splice R).add, splice_base, Herm.pad_pad]
  rfl

variable {A B : Herm α ℚ}

lemma rel_num (a : M.Lbl α) (h : A + a.wt.pad (.refl _) = B) :
    (spLink T R (d.splice_base R A)).relHom (spLink T R (d.splice_loft R B a.wt false))
      ((d.num (.refl _) T.XL a).run _ _) ((d.num .inl T.XLR a).run _ _) := by
  by_cases hp : 0 ≤ a.wt
  swap
  · rw [d.num_zero _ _ hp, d.num_zero _ _ hp]
    exact AddFun.Link.rel_zero ..
  rw [num, num,
    GOp.run_mul_right _ _ (j := d.base α A + a.wt.pad .inl) (by rw [T.XL.act.deg]; rfl),
    GOp.run_mul_right _ _ (j := d.base α (A.block R) + a.wt.pad .inl) (by rw [T.XLR.act.deg]; rfl)]
  exact (rel_wall T R (d.splice_marker R A a.wt) _
    (d.pad_advance _ _ _ (splice_axes R) ..) (d.top_eq _ hp h)).comp (rel_marker T R _ _ a rfl)

variable [C.TensorFlat]

lemma rel_candidates (a : M.Lbl α) (h : A + a.wt.pad (.refl _) = B)
    (h' : A.block R + a.wt.pad .inl = B.block R) :
    (spLink T R (d.splice_base R A)).relCorr (spLink T R (d.splice_base R B))
      (.ofCut (d.candidates (.refl _) T.XL a h))
      (.ofCut (d.candidates .inl T.XLR a h')) :=
  rel_weft (d.rel_num T R a h) (d.rel_den T R B a.wt) (d.rel_trash T R _)

def spliceIso (T : Trio α M k Y) (R A : Herm α ℚ) :
    d.family T.XLR (A.block R) ≅ₒ d.family T.XL A ⊗ₒ Y.obj R :=
  T.xlR.iso (d.splice_base R A)

theorem splice_candidates (a : M.Lbl α) (h : A + a.wt.pad (.refl _) = B)
    (h' : A.block R + a.wt.pad .inl = B.block R) :
    Corr.ofCut (d.candidates .inl T.XLR a h') =
      (d.spliceIso T R A).hom.corr ;;ₒ
        ((Corr.ofCut (d.candidates (.refl _) T.XL a h)).tensRight (Y.obj R)) ;;ₒ
        (d.spliceIso T R B).symm.hom.corr := by
  have eq := via_root (d.rel_candidates T R a h h')
  rw [spLink_inv] at eq
  exact eq

end Scale
end OAI.NumberTheory.BSD.C06.Diagonal
