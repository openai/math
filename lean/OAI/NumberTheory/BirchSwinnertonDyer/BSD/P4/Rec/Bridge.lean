module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Rec.Prism


@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory Limits
open Category Preadditive

namespace BSD.P4.Rec

variable {C : Type*} [Category C] [Preadditive C]


open SharedCat SplitCube

abbrev front (i : ℤ) : Face := Finset.range i.toNat
def peek [box.HasCochain C] (B : Face ⥤ C) (i : ℤ) :
    (co B).X i ⟶ B.obj (front i) :=
  box.π B i (front i)

/-- Factorizations through the left and right quotient imply factorization
through the overlap, by precomposing the right formula with the inset.
-/
def Overlap {X A B L : CochainComplex C ℤ}
    (a : X ⟶ A) (b : X ⟶ B) (l : X ⟶ L) (w : ∀ i, L.X i ⟶ B.X i) : Prop :=
  ∀ {i} {T : C} (f : A.X i ⟶ T) (g : B.X i ⟶ T), a.f i ≫ f = b.f i ≫ g →
    l.f i ≫ w i ≫ g = b.f i ≫ g

namespace Deck.Optic

variable [box.HasCochain C]
variable {r : Radii} {X K : CochainComplex C ℤ} {D : Deck r X K}
  {Cpt : CochainComplex C ℤ} (P : D.Optic Cpt)
  {L B : Face ⥤ C}

/-- Sharp support input: the left ray difference factors through
a left cube; the right difference through the front of a right cube
(and kills the inset from the overlap).
-/
structure Window (low : Cpt ⟶ co L) (b : Cpt ⟶ co B) where
  write (i) : B.obj (front i) ⟶ D.A i
  read i : b.f i ≫ peek B i ≫ write i = P.part r.ν r.ell i
  inset : FaceMap L B
  zero i : inset _ ≫ write i = 0
  left : ∃ (U : CochainComplex C ℤ) (a : Cpt ⟶ U),
    (∀ i, ∃ m, a.f i ≫ m = P.part r.z r.ν i) ∧ Overlap a b low (grid inset)
  epic i : Epi (low.f i)
  extinct i : grid inset i ≫ (co B).d i (i+1) ≫ peek B (i+1) ≫ write (i+1) ≫
    (D.s _).tail r.a = 0

namespace Window
variable {P} {low : Cpt ⟶ co L} {b : Cpt ⟶ co B} (W : P.Window low b)

attribute [reassoc] read zero extinct

lemma small (h : P.Clear) (i) :
    low.f i ≫ grid W.inset i ≫
      (-((co B).d i (i+1) ≫ peek B (i+1) ≫ W.write (i+1))) ≫
      (D.s _).band r.ν r.ell =
      P.err r.ν i := by
  obtain ⟨U,a,f,ov⟩ := W.left
  choose t ht using f
  have le := h.via_low i
  rw [P.err_fac a t ht,assoc, ← comp_neg] at le
  have ri := h.via_high i
  rw [P.err_fac b (fun i => _ ≫ W.write i) W.read,assoc] at ri
  have eq := (ov _ _ (le.symm.trans ri)).trans ri.symm
  simpa [peek,grid_π_assoc,W.zero_assoc] using eq

def close (i) : B.obj (front i) ⟶ D.Y.X i :=
  W.write i ≫ (D.high i).π

variable (h : P.Clear)

/-- Factoring the error through the low frequencies, explicitly. -/
def crack : P.Crack low where
  epi := W.epic
  e i := -(grid W.inset i ≫ (co B).d i (i+1) ≫ peek B (i+1) ≫ W.close (i+1))
  factor i := by
    erw [← cancel_mono (D.high _).ι,P.aim_err,← W.small h i]
    simp only [close,assoc,comp_neg,neg_comp,IdemSplit.π_ι,Trim.band,comp_sub]
    rw [← (D.s _).tail_tail (show r.a ≤ r.ell by radii r),W.extinct_assoc]
    simp
  bounded i := by
    simp only [close,neg_comp,assoc,IdemSplit.π_ι_assoc]
    rw [(D.s _).tail_tail (by radii r),W.extinct,neg_zero]

variable {J : C} (S : Prism L J) {H : Head C} (e : J ≅ H.val 1)
    (s : ∀ i, BinSum (H.val i) (D.Y.X i))

@[instance_reducible]
def fix : P.Repair (co L) H where
  low := low
  col := S.collapse e
  crack := W.crack h
  sum := s

/-- Local formula for the correction. -/
lemma mend (i) :
    (W.fix h S e s).mend i =
      -(peek L i ≫ S.twine W.inset (front i) ≫ W.close i) := by
  obtain ⟨j,rfl⟩ : ∃ j, i=j+1 := ⟨i-1, by simp⟩
  rw [Repair.mend_add]
  change S.h _ _ ≫ (-(_ ≫ _ ≫ _ ≫ _)) = _
  rw [comp_neg, peek, S.h_grid_d_assoc _ _ rfl]
  rfl

end Window
end Deck.Optic

namespace Prism
variable {L : Face ⥤ C} {J : C} (S : Prism L J)

/-- Reading of the Lie coordinate on low waves (degree 1 only). -/
def shade {Z : ℤ → C} (j : J ⟶ Z 1) (i) : L.obj (front i) ⟶ Z i :=
  if hi : i = 1 then hi.symm.rec (S.eye ≫ j) else 0

lemma shade_one {Z : ℤ → C} (j : J ⟶ Z 1) : S.shade j 1 = S.eye ≫ j := rfl

@[reassoc]
lemma shade_comp {Z Z' : ℤ → C} (j : J ⟶ Z 1) (g : ∀ i, Z i ⟶ Z' i) (i) :
    S.shade j i ≫ g i = S.shade (j ≫ g 1) i := by
  by_cases hi : i = 1
  · subst i; erw [shade_one,shade_one,assoc]
  · simp [shade, hi]

lemma map_shade {D : Type*} [Category D] [Preadditive D] (F : C ⥤ D) [F.Additive]
    {Z : ℤ → C} (j : J ⟶ Z 1) (i) :
    F.map (S.shade j i) = (S.map F).shade (Z := fun i => F.obj (Z i)) (F.map j) i := by
  by_cases hi : i = 1
  · subst i; erw [shade_one,shade_one,F.map_comp,map_eye]
  · simp [shade, hi]

lemma peek_shade [box.HasCochain C] {H : Head C} (e : J ≅ H.val 1) (i) :
    peek L i ≫ S.shade (Z := H.val) e.hom i = (S.collapse e).v.f i := by
  by_cases hi : i = 1
  · subst i
    change _ = (S.v e).f 1
    erw [v_one,back_single_assoc,shade_one]
    rfl
  by_cases h : i = 0
  · subst i; exact (co_zero S.zero).eq_of_src ..
  exact (H.sparse i h hi).eq_of_tgt ..

end Prism

namespace Deck.Optic.Window
variable [box.HasCochain C] {r : Radii} {X K Cpt : CochainComplex C ℤ} {D : Deck r X K}
  {P : D.Optic Cpt} {L B : Face ⥤ C}
  {low : Cpt ⟶ co L} {b : Cpt ⟶ co B} (W : P.Window low b)
variable (h : P.Clear) {J : C} (S : Prism L J) {H : Head C} (e : J ≅ H.val 1)
    (s : ∀ i, BinSum (H.val i) (D.Y.X i))

def glint (i) : L.obj (front i) ⟶ (s i).pt :=
  S.shade (Z := fun i => (s i).pt) (e.hom ≫ (s 1).inl) i -
    S.twine W.inset (front i) ≫ W.close i ≫ (s i).inr

lemma patch_eq (i) :
    (W.fix h S e s).patch.f i =
      low.f i ≫ peek L i ≫ W.glint S e s i + P.aim i ≫ (s i).inr := by
  rw [glint, ← S.shade_comp (Z := H.val) (Z' := fun i => (s i).pt) _ (fun i => (s i).inl)]
  let R := W.fix h S e s
  apply (s i).hom_ext
  · refine (R.patch_fst i).trans ?_
    simp [S.peek_shade]
    rfl
  · refine (R.patch_snd i).trans ?_
    rw [mend]

    simp
    rfl

end Deck.Optic.Window
end BSD.P4.Rec

end OAI.NumberTheory.BirchSwinnertonDyer
