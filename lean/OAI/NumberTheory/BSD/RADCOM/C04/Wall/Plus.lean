module
public import OAI.NumberTheory.BSD.RADCOM.C04.Wall.Ops
public import OAI.NumberTheory.BSD.RADCOM.C04.Wall.Descend

/-!
# Biproduct of systems
-/

@[expose] public noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.WallRep
open Sheet Sheet.Arr Sheet.Ob

variable {J : Type} {C : Sheet}
  {W W' W'' : WallRep C J} {D D' : WallDom}
  {A B : HMat ℕ} {p q : Wall J} {f g : HMat ℕ → C.Arr}
  {T : Tower} {P P' : HMat ℕ → Prop} {m m' m'' : MarkMap T C}

section
variable (W W') (p : Wall J) (A : HMat ℕ)
@[simp] theorem plus_X : (W.plus W').X A = W.X A ⊞ W'.X A := rfl
@[simp] theorem plus_d : (W.plus W').d p A = W.d p A ⊞ W'.d p A := rfl
@[simp] theorem plus_into : (W.plus W').into p A = W.into p A ⊞ W'.into p A := rfl
end

theorem Typed.plus (h : W.Typed D) (h' : W'.Typed D) : (W.plus W').Typed D where
  on hA hp := (h.on hA hp).plus (h'.on hA hp)

theorem MarkTyped.plus (h : W.MarkTyped D P m) (h' : W'.MarkTyped D P m') :
    (W.plus W').MarkTyped D P (m.plus m') where
  on hA hH hx := (h.on hA hH hx).plus (h'.on hA hH hx)

theorem Typed.plus_im (h : W.Typed D) (h' : W'.Typed D) (dc : D.Closed)
    (hA : D.Valid A) (hp : D.Step p) :
    (W.plus W').im p A = (W.X A).box (W'.X A) (W.im p A) (W'.im p A) := by
  rw [im, plus_into, im_plus, (h.into dc hA hp).tgt, (h'.into dc hA hp).tgt]
  rfl

section Projections

theorem Typed.fst (h : W.Typed D) (h' : W'.Typed D) :
    (W.plus W').Hom D W (fun A => (W.X A).fst (W'.X A)) where
  on _ := by simp
  comm hA hp := by
    rw [plus_d, fst_plus (h.on hA hp).tgt (h'.on hA hp).tgt,
      (h.on hA hp).src, (h'.on hA hp).src]

theorem MarkTyped.fst (h : W.MarkTyped D P m) (h' : W'.MarkTyped D P m') :
    (m.plus m').Intertwine D P m (fun A => (W.X A).fst (W'.X A)) := by
  intro A H x hA hH hx
  rw [MarkMap.plus, fst_plus (h.on hA hH hx).tgt (h'.on hA hH hx).tgt,
    (h.on hA hH hx).src, (h'.on hA hH hx).src]

theorem Typed.snd (h : W.Typed D) (h' : W'.Typed D) :
    (W.plus W').Hom D W' (fun A => (W.X A).snd (W'.X A)) where
  on _ := by simp
  comm hA hp := by
    rw [plus_d, snd_plus (h.on hA hp).tgt (h'.on hA hp).tgt,
      (h.on hA hp).src, (h'.on hA hp).src]

theorem MarkTyped.snd (h : W.MarkTyped D P m) (h' : W'.MarkTyped D P m') :
    (m.plus m').Intertwine D P m' (fun A => (W.X A).snd (W'.X A)) := by
  intro A H x hA hH hx
  rw [MarkMap.plus, snd_plus (h.on hA hH hx).tgt (h'.on hA hH hx).tgt,
    (h.on hA hH hx).src, (h'.on hA hH hx).src]

theorem Typed.inl (h : W.Typed D) (h' : W'.Typed D) :
    W.Hom D (W.plus W') (fun A => (W.X A).inl (W'.X A)) where
  on _ := by simp
  comm hA hp := by
    rw [plus_d, plus_inl (h.on hA hp).src (h'.on hA hp).src,
      (h.on hA hp).tgt, (h'.on hA hp).tgt]

theorem MarkTyped.inl (h : W.MarkTyped D P m) (h' : W'.MarkTyped D P m') :
    m.Intertwine D P (m.plus m') (fun A => (W.X A).inl (W'.X A)) := by
  intro A H x hA hH hx
  rw [MarkMap.plus, plus_inl (h.on hA hH hx).src (h'.on hA hH hx).src,
    (h.on hA hH hx).tgt, (h'.on hA hH hx).tgt]

theorem Typed.inr (h : W.Typed D) (h' : W'.Typed D) :
    W'.Hom D (W.plus W') (fun A => (W.X A).inr (W'.X A)) where
  on _ := by simp
  comm hA hp := by
    rw [plus_d, plus_inr (h.on hA hp).src (h'.on hA hp).src,
      (h.on hA hp).tgt, (h'.on hA hp).tgt]

theorem MarkTyped.inr (h : W.MarkTyped D P m) (h' : W'.MarkTyped D P m') :
    m'.Intertwine D P (m.plus m') (fun A => (W.X A).inr (W'.X A)) := by
  intro A H x hA hH hx
  rw [MarkMap.plus, plus_inr (h.on hA hH hx).src (h'.on hA hH hx).src,
    (h.on hA hH hx).tgt, (h'.on hA hH hx).tgt]

end Projections

theorem Laws.plus (h : W.Laws D) (h' : W'.Laws D) (dc : D.Closed) :
    (W.plus W').Laws D := by
  apply laws_test dc (h.typed.plus h'.typed)
  intro A B a b _ _ ta tb _ mo
  exact tgt_plus_ext ta.tgt tb.tgt (mo h (h.typed.fst h'.typed)) (mo h' (h.typed.snd h'.typed))

theorem MarkLaws.plus [T.BasicLaws] (h : W.MarkLaws D P m) (h' : W'.MarkLaws D P m')
    (dc : D.Closed) (pc : D.MarkClosed P)
    (t : W.Typed D) (t' : W'.Typed D) :
    (W.plus W').MarkLaws D P (m.plus m') := by
  apply markLaws_test dc pc (t.plus t') (h.typed.plus h'.typed)
  intro A B a b _ _ ta tb _ mo
  exact tgt_plus_ext ta.tgt tb.tgt
    (mo h (t.fst t') (h.typed.fst h'.typed))
    (mo h' (t.snd t') (h.typed.snd h'.typed))

theorem MarkLinear.plus [C.Linear KB]
    (h : W.MarkLinear D m) (h' : W'.MarkLinear D m') :
    (W.plus W').MarkLinear D (m.plus m') := by
  intro A hA a
  rw [MarkMap.plus, h hA, h' hA, plus_X]
  apply tgt_plus_ext
    (show (_ ⊞ _ : C.Arr).tgt = W.X A ⊞ W'.X A by simp)
    (by simp)
  · rw [fst_plus (by simp) (by simp), sca_comp _ (by simp), comp_sca _ (by simp),
      src_sca, src_sca]
  · rw [snd_plus (by simp) (by simp), sca_comp _ (by simp), comp_sca _ (by simp),
      src_sca, src_sca]

/-- For a sum to inherit Cover: if base nonzero in sum,
base nonzero in each summand unless that summand is identically zero. -/
def JointSupport (W W' : WallRep C J) (D : WallDom) : Prop :=
  ∀ ⦃A B⦄, D.Valid A → D.Valid B → ((W.plus W').X A).full ≠ ⊥ →
    ((W.X A).full ≠ ⊥ ∨ (W.X B).full = ⊥) ∧
    ((W'.X A).full ≠ ⊥ ∨ (W'.X B).full = ⊥)

private theorem plus_fill {X Y : C.Ob} {a b a' b' : C.Arr} {L R : Prop}
    (ha : a.tgt = X) (hb : b.tgt = X) (ha' : a'.tgt = Y) (hb' : b'.tgt = Y)
    (j : (L ∨ X.full = ⊥) ∧ (R ∨ Y.full = ⊥))
    (l : L → a.im ⊔ b.im = X.full) (r : R → a'.im ⊔ b'.im = Y.full) :
    (a ⊞ a').im ⊔ (b ⊞ b').im = (X ⊞ Y).full := by
  have lx : a.im ⊔ b.im = X.full :=
    j.1.elim l (fun e => le_antisymm (sup_le (by wt) (by wt)) (e.le.trans bot_le))
  have ry : a'.im ⊔ b'.im = Y.full :=
    j.2.elim r (fun e => le_antisymm (sup_le (by wt) (by wt)) (e.le.trans bot_le))
  rw [im_plus, im_plus, ha, hb, ha', hb', ← box_sup, lx, ry, box_full_full]

theorem Cover.plus (h : W.Cover D) (h' : W'.Cover D) (dc : D.Closed)
    (t : W.Typed D) (t' : W'.Typed D) (j : W.JointSupport W' D) :
    (W.plus W').Cover D := by
  intro A p q hA hp hq ha nz
  have x := dc.step hA hp
  have y := dc.step hA hq
  have e := add_right_comm A p.wt q.wt
  exact plus_fill (t.on x hq).tgt (by rw [e]; exact (t.on y hp).tgt)
    (t'.on x hq).tgt (by rw [e]; exact (t'.on y hp).tgt)
    (j hA (dc.step x hq) nz) (h hA hp hq ha) (h' hA hp hq ha)

theorem MarkCover.plus (h : W.MarkCover D P m) (h' : W'.MarkCover D P m')
    (pc : D.MarkClosed P)
    (u : W.MarkTyped D P m) (u' : W'.MarkTyped D P m') (j : W.JointSupport W' D) :
    (W.plus W').MarkCover D P (m.plus m') := by
  intro A H x y hA hH hS hp nz
  have b := pc.valid hA hH
  exact plus_fill
    (u.on b hH hp.right).tgt (u.on b hH hp.left).tgt
    (u'.on b hH hp.right).tgt (u'.on b hH hp.left).tgt
    (j hA (pc.valid b hH) nz) (h hA hH hS hp) (h' hA hH hS hp)

end OAI.NumberTheory.BSD.RADCOM.WallRep
