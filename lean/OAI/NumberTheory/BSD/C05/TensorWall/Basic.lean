module
public import OAI.NumberTheory.BSD.C05.TensorWall.Defs
import OAI.NumberTheory.BSD.Cat.TensorBasic
import OAI.NumberTheory.BSD.Cat.Exact
import OAI.NumberTheory.BSD.C04.Herm.Block

/-!
# Binary API

Reindexing, splitting one acting side, empty axes, and coherence/naturality
for the inverse directions of splitting. Also basic API for splitting via
arbitrary equivalences.

For the reindexing identities on widths (including associativity/unit/braid
of block formation), see `OAI.NumberTheory.BSD.C04.Herm.Block`.
-/

@[expose] public noncomputable section
set_option autoImplicit false

open OAI.NumberTheory.ShaFiniteness OAI.NumberTheory.ShaFiniteness.Stage OAI.NumberTheory.ShaFiniteness.Stage.Obj

namespace OAI.NumberTheory.BSD

variable {C : Stage}

namespace TensorWall

section

/-! The next helpers also let us go from join laws to split laws. -/

/-- Invert the vertical sides of a square of arrows. -/
theorem invertSquare {U V X Y : C.Obj}
    (i : U ≅ₒ X) (j : V ≅ₒ Y) (f : U ⟶ₒ V) (g : X ⟶ₒ Y) :
    j.hom ∘ₒ f = g ∘ₒ i.hom ↔
      f ∘ₒ i.symm.hom = j.symm.hom ∘ₒ g := by
  constructor
  · intro h
    exact (Sq.vinv (t := f) (b := g) (l := i) (r := j) ⟨h⟩).w.symm
  · intro h
    simpa using (Sq.vinv (l := i.symm) (r := j.symm) (t := g) (b := f) ⟨h.symm⟩).w

variable [C.Tensor]

theorem invertAssoc {X Y Z L T XY YZ : C.Obj}
    (p : XY ≅ₒ X ⊗ₒ Y) (q : YZ ≅ₒ Y ⊗ₒ Z)
    (l : L ≅ₒ XY ⊗ₒ Z) (t : T ≅ₒ X ⊗ₒ YZ)
    (f : L ⟶ₒ T) :
    X.id ⊗ₕ q.hom ∘ₒ t.hom ∘ₒ f =
      (X.assoc Y Z).hom ∘ₒ p.hom ⊗ₕ Z.id ∘ₒ l.hom ↔
    f ∘ₒ l.symm.hom ∘ₒ p.symm.hom ⊗ₕ Z.id =
      t.symm.hom ∘ₒ X.id ⊗ₕ q.symm.hom ∘ₒ (X.assoc Y Z).hom := by
  simpa only [Iso.symm_trans, Iso.tens_symm, Iso.symm_refl, Iso.trans_hom, Iso.tens_hom,
    Iso.refl_hom, Hom.assoc] using
    invertSquare (l.trans (p.tens (.refl Z))) (t.trans ((Iso.refl X).tens q)) f (X.assoc Y Z).hom

theorem invertUnitLeft {X U S : C.Obj}
    (u : U ≅ₒ C.unit) (s : S ≅ₒ U ⊗ₒ X)
    (f : S ⟶ₒ X) :
    f = X.unitLeft.hom ∘ₒ u.hom ⊗ₕ X.id ∘ₒ s.hom ↔
    f ∘ₒ s.symm.hom ∘ₒ u.symm.hom ⊗ₕ X.id = X.unitLeft.hom := by
  simpa only [Iso.symm_trans, Iso.tens_symm, Iso.symm_refl, Iso.trans_hom, Iso.tens_hom,
    Iso.refl_hom, Hom.id_comp, Hom.assoc] using
    invertSquare (s.trans (u.tens (.refl X))) (.refl X) f X.unitLeft.hom

theorem invertUnitRight {X U S : C.Obj}
    (u : U ≅ₒ C.unit) (s : S ≅ₒ X ⊗ₒ U)
    (f : S ⟶ₒ X) :
    f = X.unitRight.hom ∘ₒ X.id ⊗ₕ u.hom ∘ₒ s.hom ↔
    f ∘ₒ s.symm.hom ∘ₒ X.id ⊗ₕ u.symm.hom = X.unitRight.hom := by
  simpa only [Iso.symm_trans, Iso.tens_symm, Iso.symm_refl, Iso.trans_hom, Iso.tens_hom,
    Iso.refl_hom, Hom.id_comp, Hom.assoc] using
    invertSquare (s.trans ((Iso.refl X).tens u)) (.refl X) f X.unitRight.hom

end
end TensorWall

variable {R : Type} [Field R] [LinearOrder R] [IsStrictOrderedRing R]
  [StarRing R] [TrivialStar R] [Algebra R ℝ]
variable {ι κ μ : Type} [Finite ι] [Finite κ] [Finite μ]

namespace SymWall

variable {c : ℝ} (W : SymWall R C c)
variable {A : Herm ι R} {B : Herm κ R}

theorem reindex_congr {e e' : ι ≃ κ} (h : e = e')
    (he : A.reindex e = B) (he' : A.reindex e' = B) :
    W.reindex e he = W.reindex e' he' := by cases h; rfl

theorem reindex_refl (A : Herm ι R) :
    W.reindex (.refl _) (show A.reindex _ = A from rfl) = .refl _ :=
  Iso.ext_hom (W.reindex_id A _)

theorem comp_reindex (e : ι ≃ κ) (f : κ ≃ μ) {D : Herm μ R}
    (he : A.reindex e = B) (hf : B.reindex f = D)
    (g : ι ≃ μ) (h : e.trans f = g) (hg : A.reindex g = D) :
    (W.reindex f hf).hom ∘ₒ (W.reindex e he).hom = (W.reindex g hg).hom := by
  cases h
  exact (W.reindex_trans e f he hf hg).symm

theorem reindex_symm (e : ι ≃ κ) (h : A.reindex e = B) (h' : B.reindex e.symm = A) :
    W.reindex e.symm h' = (W.reindex e h).symm := by
  apply Iso.ext_hom
  have hcomp : (W.reindex e.symm h').hom ∘ₒ (W.reindex e h).hom = (W.obj A).id :=
    (W.comp_reindex e e.symm h h' _ (Equiv.self_trans_symm e) rfl).trans (W.reindex_id A _)
  simpa only [Hom.id_comp, Hom.assoc, Iso.hom_symm_comp, Hom.comp_id] using
    congrArg (· ∘ₒ (W.reindex e h).symm.hom) hcomp

variable {A' : Herm ι R} {B' : Herm κ R}

/-- Promote a reindex naturality identity from matched widths. -/
theorem reindex_op (e : ι ≃ κ)
    (h : A.reindex e = B) (h' : A'.reindex e = B')
    (f : GOp (W.sys ι).obj (W.sys ι).obj)
    (g : GOp (W.sys κ).obj (W.sys κ).obj)
    (hd : g.deg = f.deg.pad e.toEmbedding)
    (hr : A + f.deg = A' → (W.reindex e h').hom ∘ₒ f.run A A' =
      g.run B B' ∘ₒ (W.reindex e h).hom) :
    (W.reindex e h').hom ∘ₒ f.run A A' =
      g.run B B' ∘ₒ (W.reindex e h).hom := by
  by_cases ha : A + f.deg = A'
  · exact hr ha
  have hg : B + g.deg ≠ B' := by
    rw [hd, ← h, ← h', ← Herm.pad_equiv, ← Herm.pad_equiv, ← Herm.pad_add]
    exact fun h => ha (Herm.pad_injective _ h)
  rw [f.off ha, g.off hg, Hom.comp_zero, Hom.zero_comp]

theorem reindex_nat' (e : ι ≃ κ) (p : WallPos ι R)
    (h : A.reindex e = B) (h' : A'.reindex e = B') :
    (W.reindex e h').hom ∘ₒ (W.D p).run A A' =
      (W.D (p.pad e.toEmbedding)).run B B' ∘ₒ (W.reindex e h).hom :=
  W.reindex_op e h h' _ _ (by rw [WallAct.deg, WallAct.deg, WallPos.weight_pad])
    (fun ha => W.reindex_nat e p h h' (by rwa [WallAct.deg] at ha))

end SymWall

namespace TensorWall

variable [C.Tensor] (W : TensorWall R C)
variable {A A' : Herm ι R} {B B' : Herm κ R}
variable {S S' : Herm (ι ⊕ κ) R}

/-- Promote split naturality from matched widths. -/
theorem split_op (h : A.block B = S) (h' : A'.block B' = S')
    (f : GOp (W.sys ι).obj (W.sys ι).obj)
    (g : GOp (W.sys κ).obj (W.sys κ).obj)
    (k : GOp (W.sys (ι ⊕ κ)).obj (W.sys (ι ⊕ κ)).obj)
    (hd : k.deg = f.deg.block g.deg)
    (hr : A + f.deg = A' → B + g.deg = B' →
      (W.split h').hom ∘ₒ k.run S S' =
        f.run A A' ⊗ₕ g.run B B' ∘ₒ (W.split h).hom) :
    (W.split h').hom ∘ₒ k.run S S' =
      f.run A A' ⊗ₕ g.run B B' ∘ₒ (W.split h).hom := by
  by_cases hm : A + f.deg = A' ∧ B + g.deg = B'
  · exact hr hm.1 hm.2
  have hk : S + k.deg ≠ S' := by
    rwa [hd, ← h, ← h', Herm.block_add_block, ne_eq, Herm.block_inj]
  rw [k.off hk, Hom.comp_zero]
  rcases not_and_or.mp hm with ha | hb
  · rw [f.off ha, Hom.zero_tens, Hom.zero_comp]
  · rw [g.off hb, Hom.tens_zero, Hom.zero_comp]

theorem split_nat' (p : WallPos ι R) (q : WallPos κ R)
    (h : A.block B = S) (h' : A'.block B' = S') :
    (W.split h').hom ∘ₒ (W.D (p.pad .inl + q.pad .inr)).run S S' =
      (W.D p).run A A' ⊗ₕ (W.D q).run B B' ∘ₒ (W.split h).hom := by
  apply W.split_op
  · rw [WallAct.deg, WallAct.deg, WallAct.deg, map_add, WallPos.weight_pad,
      WallPos.weight_pad, Herm.block_eq_pad_add_pad]
  · simpa only [WallAct.deg] using W.split_nat p q h h'

theorem split_left (p : WallPos ι R) (h : A.block B = S) (h' : A'.block B = S') :
    (W.split h').hom ∘ₒ (W.D (p.pad .inl)).run S S' =
      (W.D p).run A A' ⊗ₕ (W.obj B).id ∘ₒ (W.split h).hom := by
  simpa only [map_zero, add_zero, WallAct.zero, GOp.run_one] using W.split_nat' p 0 h h'

theorem split_right (q : WallPos κ R) (h : A.block B = S) (h' : A.block B' = S') :
    (W.split h').hom ∘ₒ (W.D (q.pad .inr)).run S S' =
      (W.obj A).id ⊗ₕ (W.D q).run B B' ∘ₒ (W.split h).hom := by
  simpa only [map_zero, zero_add, WallAct.zero, GOp.run_one] using W.split_nat' 0 q h h'

section

/-- Tensor unit iso at any empty width. -/
def unitAt (U : Herm Empty R) : W.obj U ≅ₒ C.unit :=
  (show U = 0 from Subsingleton.elim _ _) ▸ W.unit

theorem unitAt_zero : W.unitAt 0 = W.unit := rfl

variable {U : Herm Empty R}

theorem unitLeftAt {S : Herm (Empty ⊕ ι) R}
    (h : U.block A = S) (he : S.reindex (Equiv.emptySum Empty ι) = A) :
    (W.reindex (Equiv.emptySum Empty ι) he).hom =
      (Obj.unitLeft _).hom ∘ₒ (W.unitAt U).hom ⊗ₕ (W.obj A).id ∘ₒ (W.split h).hom := by
  obtain rfl : U = 0 := Subsingleton.elim ..
  exact W.unitLeft h he

theorem unitRightAt {S : Herm (ι ⊕ Empty) R}
    (h : A.block U = S) (he : S.reindex (Equiv.sumEmpty ι Empty) = A) :
    (W.reindex (Equiv.sumEmpty ι Empty) he).hom =
      (Obj.unitRight _).hom ∘ₒ (W.obj A).id ⊗ₕ (W.unitAt U).hom ∘ₒ (W.split h).hom := by
  obtain rfl : U = 0 := Subsingleton.elim ..
  exact W.unitRight h he

variable {D : Stage} [D.Tensor] {V : TensorWall R D} {F : AddFun C D} [F.Monoidal]

variable {W} in
theorem Link.rel_unitAt (l : W.Link F V) (U : Herm Empty R) :
    (l.app U).relIso F.unitLink (W.unitAt U) (V.unitAt U) := by
  obtain rfl : U = 0 := Subsingleton.elim ..
  exact l.rel_unit

end

/-! ## Join laws -/

theorem join_symm (h : A.block B = S) : (W.join h).symm = W.split h :=
  Iso.symm_symm _

theorem join_nat (p : WallPos ι R) (q : WallPos κ R)
    (h : A.block B = S) (h' : A'.block B' = S') :
    (W.D (p.pad .inl + q.pad .inr)).run S S' ∘ₒ (W.join h).hom =
      (W.join h').hom ∘ₒ (W.D p).run A A' ⊗ₕ (W.D q).run B B' :=
  (invertSquare ..).mp (W.split_nat' p q h h')

theorem join_left (p : WallPos ι R)
    (h : A.block B = S) (h' : A'.block B = S') :
    (W.D (p.pad .inl)).run S S' ∘ₒ (W.join h).hom =
      (W.join h').hom ∘ₒ (W.D p).run A A' ⊗ₕ (W.obj B).id :=
  (invertSquare ..).mp (W.split_left p h h')

theorem join_right (q : WallPos κ R)
    (h : A.block B = S) (h' : A.block B' = S') :
    (W.D (q.pad .inr)).run S S' ∘ₒ (W.join h).hom =
      (W.join h').hom ∘ₒ (W.obj A).id ⊗ₕ (W.D q).run B B' :=
  (invertSquare ..).mp (W.split_right q h h')

theorem join_reindex {ι' κ' : Type} [Finite ι'] [Finite κ']
    (e : ι ≃ ι') (f : κ ≃ κ')
    {A' : Herm ι' R} {B' : Herm κ' R} {S' : Herm (ι' ⊕ κ') R}
    (h : A.block B = S) (h' : A'.block B' = S')
    (ha : A.reindex e = A') (hb : B.reindex f = B')
    (hs : S.reindex (e.sumCongr f) = S') :
    (W.reindex (e.sumCongr f) hs).hom ∘ₒ (W.join h).hom =
      (W.join h').hom ∘ₒ (W.reindex e ha).hom ⊗ₕ (W.reindex f hb).hom :=
  (invertSquare ..).mp (W.split_reindex e f h h' ha hb hs)

theorem join_braid {T : Herm (κ ⊕ ι) R}
    (h : A.block B = S) (h' : B.block A = T)
    (he : S.reindex (Equiv.sumComm ι κ) = T) :
    (W.reindex (Equiv.sumComm ι κ) he).hom ∘ₒ (W.join h).hom =
      (W.join h').hom ∘ₒ (Obj.braid _ _).hom :=
  (invertSquare ..).mp (W.braid h h' he)

theorem join_assoc {E : Herm μ R}
    {AB : Herm (ι ⊕ κ) R} {BE : Herm (κ ⊕ μ) R}
    {L : Herm ((ι ⊕ κ) ⊕ μ) R} {T : Herm (ι ⊕ κ ⊕ μ) R}
    (h₁ : A.block B = AB) (h₂ : B.block E = BE)
    (hl : AB.block E = L) (ht : A.block BE = T)
    (he : L.reindex (Equiv.sumAssoc ι κ μ) = T) :
    (W.reindex (Equiv.sumAssoc ι κ μ) he).hom ∘ₒ (W.join hl).hom ∘ₒ
        (W.join h₁).hom ⊗ₕ (W.obj E).id =
      (W.join ht).hom ∘ₒ (W.obj A).id ⊗ₕ (W.join h₂).hom ∘ₒ (Obj.assoc _ _ _).hom :=
  (invertAssoc ..).mp (W.assoc h₁ h₂ hl ht he)

variable {U : Herm Empty R}

theorem join_unitLeftAt {S : Herm (Empty ⊕ ι) R}
    (h : U.block A = S) (he : S.reindex (Equiv.emptySum Empty ι) = A) :
    (W.reindex (Equiv.emptySum Empty ι) he).hom ∘ₒ (W.join h).hom ∘ₒ
        (W.unitAt U).symm.hom ⊗ₕ (W.obj A).id =
      (Obj.unitLeft _).hom :=
  (invertUnitLeft ..).mp (W.unitLeftAt h he)

theorem join_unitRightAt {S : Herm (ι ⊕ Empty) R}
    (h : A.block U = S) (he : S.reindex (Equiv.sumEmpty ι Empty) = A) :
    (W.reindex (Equiv.sumEmpty ι Empty) he).hom ∘ₒ (W.join h).hom ∘ₒ
        (W.obj A).id ⊗ₕ (W.unitAt U).symm.hom =
      (Obj.unitRight _).hom :=
  (invertUnitRight ..).mp (W.unitRightAt h he)

theorem join_unitLeft {S : Herm (Empty ⊕ ι) R}
    (h : Herm.block 0 A = S) (he : S.reindex (Equiv.emptySum Empty ι) = A) :
    (W.reindex (Equiv.emptySum Empty ι) he).hom ∘ₒ (W.join h).hom ∘ₒ
        W.unit.symm.hom ⊗ₕ (W.obj A).id =
      (Obj.unitLeft _).hom :=
  W.join_unitLeftAt h he

theorem join_unitRight {S : Herm (ι ⊕ Empty) R}
    (h : A.block 0 = S) (he : S.reindex (Equiv.sumEmpty ι Empty) = A) :
    (W.reindex (Equiv.sumEmpty ι Empty) he).hom ∘ₒ (W.join h).hom ∘ₒ
        (W.obj A).id ⊗ₕ W.unit.symm.hom =
      (Obj.unitRight _).hom :=
  W.join_unitRightAt h he

/-! ## Splitting via equivalence -/

variable {σ σ' : Type} [Finite σ] [Finite σ']

/-- Tensor identification for an arbitrary partition into two blocks. -/
def splitEquiv (e : ι ⊕ κ ≃ σ) {S : Herm σ R}
    (h : (A.block B).reindex e = S) :
    W.obj S ≅ₒ W.obj A ⊗ₒ W.obj B :=
  (W.reindex e h).symm.trans (W.split rfl)

theorem splitEquiv_comp (e : ι ⊕ κ ≃ σ) {S : Herm σ R}
    (h : (A.block B).reindex e = S) :
    (W.splitEquiv e h).hom ∘ₒ (W.reindex e h).hom = (W.split rfl).hom := by
  rw [splitEquiv, Iso.trans_hom, Hom.assoc, Iso.symm_hom_comp, Hom.comp_id]

set_option backward.isDefEq.respectTransparency false in
theorem splitEquiv_refl (h : A.block B = S) :
    W.splitEquiv (.refl _) h = W.split h := by
  subst S
  rw [splitEquiv, W.reindex_refl, Iso.symm_refl, Iso.refl_trans]

section

variable {S₀ : Herm σ R} {ι' κ' : Type} [Finite ι'] [Finite κ']
variable {A₁ : Herm ι' R} {B₁ : Herm κ' R} {S₁ : Herm σ' R}

/-- Compare a square to standard axes. -/
theorem splitEquiv_natural
    (e : ι ⊕ κ ≃ σ) (e' : ι' ⊕ κ' ≃ σ')
    (h : (A.block B).reindex e = S₀) (h' : (A₁.block B₁).reindex e' = S₁)
    {f : W.obj S₀ ⟶ₒ W.obj S₁}
    {g : W.obj A ⊗ₒ W.obj B ⟶ₒ W.obj A₁ ⊗ₒ W.obj B₁}
    (t : W.obj (A.block B) ⟶ₒ W.obj (A₁.block B₁))
    (hf : (W.reindex e' h').hom ∘ₒ t = f ∘ₒ (W.reindex e h).hom)
    (hg : (W.split rfl).hom ∘ₒ t = g ∘ₒ (W.split rfl).hom) :
    (W.splitEquiv e' h').hom ∘ₒ f = g ∘ₒ (W.splitEquiv e h).hom := by
  apply (Hom.cancel_right (f := (W.reindex e h).hom) (W.reindex e h).surjective).mp
  rw [Hom.assoc, ← hf, ← Hom.assoc, W.splitEquiv_comp, hg,
    Hom.assoc, W.splitEquiv_comp]

theorem splitEquiv_reindex
    (e : ι ⊕ κ ≃ σ) (e' : ι' ⊕ κ' ≃ σ')
    (f : ι ≃ ι') (g : κ ≃ κ') (s : σ ≃ σ')
    (hs : (f.sumCongr g).trans e' = e.trans s)
    (h : (A.block B).reindex e = S₀) (h' : (A₁.block B₁).reindex e' = S₁)
    (ha : A.reindex f = A₁) (hb : B.reindex g = B₁) (ht : S₀.reindex s = S₁) :
    (W.splitEquiv e' h').hom ∘ₒ (W.reindex s ht).hom =
      (W.reindex f ha).hom ⊗ₕ (W.reindex g hb).hom ∘ₒ (W.splitEquiv e h).hom := by
  have hd : (A.block B).reindex (f.sumCongr g) = A₁.block B₁ := by
    rw [Herm.reindex_sumCongr_block, ha, hb]
  apply W.splitEquiv_natural e e' h h' (W.reindex _ hd).hom
  · have ht' : (A.block B).reindex (e.trans s) = S₁ := by
      change ((A.block B).reindex e).reindex s = S₁
      rw [h, ht]
    rw [W.comp_reindex _ _ _ _ _ hs ht', W.reindex_trans e s h ht ht']
  · exact W.split_reindex f g rfl rfl ha hb hd

set_option backward.isDefEq.respectTransparency false in
/-- Variant starting with a standard block. -/
theorem splitEquiv_from_block
    (e' : ι' ⊕ κ' ≃ σ')
    (f : ι ≃ ι') (g : κ ≃ κ') (s : ι ⊕ κ ≃ σ')
    (hs : (f.sumCongr g).trans e' = s)
    (h' : (A₁.block B₁).reindex e' = S₁)
    (ha : A.reindex f = A₁) (hb : B.reindex g = B₁)
    (ht : (A.block B).reindex s = S₁) :
    (W.splitEquiv e' h').hom ∘ₒ (W.reindex s ht).hom =
      (W.reindex f ha).hom ⊗ₕ (W.reindex g hb).hom ∘ₒ (W.split rfl).hom := by
  simpa only [splitEquiv_refl] using
    W.splitEquiv_reindex (S₀ := A.block B) (.refl _) e' f g s hs rfl h' ha hb ht

end

section
open Function
variable {S₀ S₁ : Herm σ R}
variable (e : ι ⊕ κ ≃ σ)

omit [Finite ι] [Finite κ] [Finite σ] [LinearOrder R] [IsStrictOrderedRing R]
    [TrivialStar R] [Algebra R ℝ] in
theorem _root_.OAI.NumberTheory.BSD.Herm.reindex_block_pad :
    (A.block B).reindex e =
      A.pad (Embedding.inl.trans e.toEmbedding) + B.pad (Embedding.inr.trans e.toEmbedding) := by
  rw [← Herm.pad_equiv, Herm.block_eq_pad_add_pad, Herm.pad_add, Herm.pad_pad, Herm.pad_pad]

theorem splitEquiv_nat
    (p : WallPos ι R) (q : WallPos κ R)
    (h : (A.block B).reindex e = S₀) (h' : (A'.block B').reindex e = S₁) :
    (W.splitEquiv e h').hom ∘ₒ
        (W.D (p.pad (Embedding.inl.trans e.toEmbedding) +
              q.pad (Embedding.inr.trans e.toEmbedding))).run S₀ S₁ =
      (W.D p).run A A' ⊗ₕ (W.D q).run B B' ∘ₒ (W.splitEquiv e h).hom := by
  apply W.splitEquiv_natural e e h h'
    ((W.D (p.pad .inl + q.pad .inr)).run (A.block B) (A'.block B'))
  · rw [← WallPos.pad_pad, ← WallPos.pad_pad, ← map_add]
    exact W.reindex_nat' e _ h h'
  · exact W.split_nat' p q rfl rfl

theorem splitEquiv_left
    (p : WallPos ι R)
    (h : (A.block B).reindex e = S₀) (h' : (A'.block B).reindex e = S₁) :
    (W.splitEquiv e h').hom ∘ₒ
        (W.D (p.pad (Embedding.inl.trans e.toEmbedding))).run S₀ S₁ =
      (W.D p).run A A' ⊗ₕ (W.obj B).id ∘ₒ (W.splitEquiv e h).hom := by
  simpa only [map_zero, add_zero, WallAct.zero, GOp.run_one] using W.splitEquiv_nat e p 0 h h'

theorem splitEquiv_right
    (q : WallPos κ R)
    (h : (A.block B).reindex e = S₀) (h' : (A.block B').reindex e = S₁) :
    (W.splitEquiv e h').hom ∘ₒ
        (W.D (q.pad (Embedding.inr.trans e.toEmbedding))).run S₀ S₁ =
      (W.obj A).id ⊗ₕ (W.D q).run B B' ∘ₒ (W.splitEquiv e h).hom := by
  simpa only [map_zero, zero_add, WallAct.zero, GOp.run_one] using W.splitEquiv_nat e 0 q h h'

theorem splitEquiv_braid
    (e' : κ ⊕ ι ≃ σ) (he : (Equiv.sumComm ι κ).trans e' = e)
    (h : (A.block B).reindex e = S₀)
    (h' : (B.block A).reindex e' = S₀) :
    (W.splitEquiv e' h').hom =
      (Obj.braid _ _).hom ∘ₒ (W.splitEquiv e h).hom := by
  have hb := Herm.reindex_sumComm_block A B
  apply (Hom.cancel_right (f := (W.reindex e h).hom) (W.reindex e h).surjective).mp
  rw [Hom.assoc, W.splitEquiv_comp, ← W.comp_reindex _ _ hb h' _ he h, ← Hom.assoc,
    W.splitEquiv_comp]
  exact W.braid rfl rfl hb

end

section

variable {E : Herm μ R} {AB : Herm σ R} {BE : Herm σ' R}
variable {τ : Type} [Finite τ] {T : Herm τ R}

private theorem splitEquiv_inner {α β : Type} [Finite α] [Finite β]
    {U : Herm α R} {V : Herm β R}
    (a : ι ≃ α) (b : κ ≃ β) (t : α ⊕ β ≃ τ)
    (ha : A.reindex a = U) (hb : B.reindex b = V)
    (ht : (U.block V).reindex t = T)
    (h : (A.block B).reindex ((a.sumCongr b).trans t) = T)
    {X Y : C.Obj}
    (f : W.obj U ⟶ₒ X) (g : W.obj V ⟶ₒ Y) :
    (f ⊗ₕ g ∘ₒ (W.splitEquiv t ht).hom) ∘ₒ (W.reindex _ h).hom =
      (f ∘ₒ (W.reindex a ha).hom) ⊗ₕ (g ∘ₒ (W.reindex b hb).hom) ∘ₒ (W.split rfl).hom := by
  rw [Hom.assoc, W.splitEquiv_from_block t a b _ rfl ht ha hb h, Hom.tens_comp, Hom.assoc]

set_option backward.isDefEq.respectTransparency false in
theorem splitEquiv_assoc
    (a : ι ⊕ κ ≃ σ) (b : κ ⊕ μ ≃ σ')
    (l : σ ⊕ μ ≃ τ) (r : ι ⊕ σ' ≃ τ)
    (he : (Equiv.sumAssoc ι κ μ).trans (((Equiv.refl _).sumCongr b).trans r) =
      (a.sumCongr (.refl _)).trans l)
    (ha : (A.block B).reindex a = AB) (hb : (B.block E).reindex b = BE)
    (hl : (AB.block E).reindex l = T) (hr : (A.block BE).reindex r = T) :
    (W.obj A).id ⊗ₕ (W.splitEquiv b hb).hom ∘ₒ (W.splitEquiv r hr).hom =
      (Obj.assoc _ _ _).hom ∘ₒ (W.splitEquiv a ha).hom ⊗ₕ (W.obj E).id ∘ₒ
        (W.splitEquiv l hl).hom := by
  have hl' : ((A.block B).block E).reindex ((a.sumCongr (.refl _)).trans l) = T := by
    change (((A.block B).block E).reindex (a.sumCongr (.refl _))).reindex l = T
    rw [Herm.reindex_sumCongr_block, ha]
    exact hl
  have hr' : (A.block (B.block E)).reindex (((Equiv.refl _).sumCongr b).trans r) = T := by
    change ((A.block (B.block E)).reindex ((Equiv.refl _).sumCongr b)).reindex r = T
    rw [Herm.reindex_sumCongr_block, hb]
    exact hr
  have hd := Herm.reindex_sumAssoc_block A B E
  apply (Hom.cancel_right (f := (W.reindex _ hl').hom) (W.reindex _ hl').surjective).mp
  rw [Hom.assoc (Obj.assoc _ _ _).hom,
    W.splitEquiv_inner (B := E) (V := E) a (.refl _) l ha rfl hl hl', W.splitEquiv_comp,
    W.reindex_id, Hom.id_comp, ← W.comp_reindex _ _ hd hr' _ he hl', ← Hom.assoc,
    W.splitEquiv_inner (A := A) (U := A) (.refl _) b r rfl hb hr hr', W.splitEquiv_comp,
    W.reindex_id, Hom.id_comp]
  exact W.assoc rfl rfl rfl rfl hd

end

end TensorWall
end OAI.NumberTheory.BSD
