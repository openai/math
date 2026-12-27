module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Synthetic.Read
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.DoubleSlot
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Twist.Wide
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.ZeroCart
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Triple
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.SlotExact
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.FormalBase
import OAI.NumberTheory.BirchSwinnertonDyer.CategoryTheory.Subobject.Functor

/-! # Comparison under frame inclusion

Single- and double-cut pullback at the level of kernels on sections,
from the existence of a quotient frame.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Synthetic

open _root_.CategoryTheory CategoryTheory Limits SharedCat

attribute [local instance 2000] Preorder.smallCategory
attribute [local instance] Abelian.hasFiniteBiproducts

variable {C : Type*} [Category* C] [Abelian C]
variable {I : Type*} [Fintype I] {e : Bool ≃ I}

open Subobject

private lemma image_eq {X Y Z : C} {f : X ⟶ Y} {g : Y ⟶ Z} (h : ExactPair f g) :
    imageSubobject f = kernelSubobject g :=
  (ShortComplex.exact_iff_image_eq_kernel _).mp h.exact


private lemma ker_mono {X Y Z : C} (f : X ⟶ Y) (g : Y ⟶ Z) [Mono g] :
    kernelSubobject (f ≫ g) = kernelSubobject f := by
  rw [kernel_comp, kernel_eq_bot_iff.mpr inferInstance, pull_bot]

section
variable {T : Type*} [AddCommGroup T] [Preorder T] [IsOrderedAddMonoid T]
  {R S U : ChDiagram T C} {f : R ⟶ S} {g : S ⟶ U}

omit [AddCommGroup T] [IsOrderedAddMonoid T] in
abbrev secMap (f : R ⟶ S) : H0 R ⟶ H0 S :=
  Functor.whiskerRight f _

omit [AddCommGroup T] [IsOrderedAddMonoid T] in
private lemma sec_comp (f : R ⟶ S) (g : S ⟶ U) (d) :
    (secMap (f ≫ g)).app d = (secMap f).app d ≫ (secMap g).app d :=
  (HomologicalComplex.homologyFunctor ..).map_comp ..

omit [AddCommGroup T] [IsOrderedAddMonoid T] in
private lemma sec_mono (h : IsSES f g) (d : T) (nn : (U.obj d).IsGE 0) :
    Mono ((secMap f).app d) :=
  (h.app d).les.mono_f _ (CochainComplex.isZero_of_isGE _ 0 _)


/-- Pullback of increase across section inclusion, by exactness and
monicity of increases on the quotient. -/
private lemma pull_inc (h : IsSES f g) (d) (b) (nn : (U.obj d).IsGE 0)
    (inc : Mono ((H0 U).map (backStep d b))) :
    pull ((secMap f).app d) (incImage (H0 S) d b) = incImage (H0 R) d b := by
  have := sec_mono h _ nn
  apply push_injective ((secMap f).app d)
  have k (c) : imageSubobject ((secMap f).app c) = kernelSubobject ((secMap g).app c) :=
    image_eq ((h.app c).les.exact₂ 0)
  rw [push_pull,k,inf_comm,incImage_eq,← push_pull, ← kernel_comp,(secMap g).naturality,
    ker_mono,← k,← Subobject.image_comp, ← (secMap f).naturality,
    Subobject.image_comp,incImage_eq]


/-- The quotient by the sum injects into H⁰ of the double slot. -/
private lemma kernel_double (d : T) (p q : Cut T)
    (hz : IsZero ((R.obj (d - p.val - q.val)).homology 1)) :
    kernelSubobject ((secMap (Slot.res [p, q] R)).app d) =
      incImage (H0 R) d p ⊔ incImage (H0 R) d q := by
  have t : Epi ((secMap (Slot.res [q] R)).app (d-p.val)) :=
    (Slot.les q R _).epi_g _ hz
  have s : kernelSubobject ((secMap (Slot.res [q] R)).app d) = incImage (H0 R) d q := by
    rw [incImage_eq]
    exact (image_eq ((Slot.les q R d).exact₂ 0)).symm
  have u : kernelSubobject ((secMap (Slot.restrict [p] [q] R)).app d) =
      incImage (H0 ((slot [q]).obj R)) d p := by
    rw [incImage_eq]
    exact (image_eq ((Slot.consLES p [q] R d).exact₂ 0)).symm
  change kernelSubobject ((secMap (Slot.res ([p]++[q]) R)).app d) = _
  rw [← Slot.res_restrict, sec_comp, kernel_comp,u,
    ← incImage_push_eq (secMap (Slot.res [q] R)),pull_push,s,sup_comm]


private lemma pull_two (h : IsSES f g) (d : T) (p q : Cut T)
    (hr : IsZero ((R.obj (d - p.val - q.val)).homology 1))
    (hs : IsZero ((S.obj (d - p.val - q.val)).homology 1))
    (nn : (((slot [p,q]).obj U).obj d).IsGE 0) :
    pull ((secMap f).app d) (incImage (H0 S) d p ⊔ incImage (H0 S) d q) =
      incImage (H0 R) d p ⊔ incImage (H0 R) d q := by
  have := sec_mono (h.map (slot [p,q])) d nn
  rw [← kernel_double _ _ _ hr, ← kernel_double _ _ _ hs, ← kernel_comp,
    ← sec_comp,Slot.res_naturality,sec_comp,ker_mono]

end

/-! ## Prescription packages -/

section
variable {P Q : Rx} {V : Pole}

private def horizontal (h : P.Good) : Prescription :=
  ⟨_,(partS h).2,h.compact,_,h.pinned.x,(partX h).2⟩

omit [Fintype I] in
private lemma horizontal_eq (e : Bool ≃ I) (h : P.Good) (hy : P.y = 0) :
    rxCut e h = (horizontal h).cut e := by
  rw [rxCut,box,show yCut e (partY h) = 0 from Subtype.ext (by simp [yCut,partY,hy]),add_zero]
  rfl


private lemma disjoint (s : P.Split Q V) :
    (horizontal s.left).Disjoint (horizontal s.right) := by
  constructor
  · rw [Seam.apart_def]
    intro z
    have t : min (P.seam z) (Q.seam z) = 0 := by
      rw [← Profile.inf_apply, ← Rx.seam_inf, s.disj]
      rfl
    rcases le_total (P.seam z) (Q.seam z) with g|g
    · exact Or.inl ((min_eq_left g).symm.trans t)
    · exact Or.inr ((min_eq_right g).symm.trans t)
  · rw [Pole.apart_iff (horizontal s.left).nonneg (horizontal s.right).nonneg]
    exact congrArg Rx.x s.disj

omit [Fintype I] in
private lemma rx_add (e : Bool ≃ I) (s : P.Split Q V) :
    (rxCut e s.sum).val = (rxCut e s.left).val + (rxCut e s.right).val := by
  simp [rxCut,box,partS,partX,partY,xCut,yCut,pairCut]

  change Twist.pair _ _ ((partS s.left).val + (partS s.right).val) + _ = _
  rw [Twist.pair_add]
  dsimp [partS]
  abel

omit [Fintype I] in
private lemma nn (e : Bool ≃ I) (s : P.Split Q V)
    {R : ChDiagram (Divisor I) C} (h : IsFrame 0 0 FrameRule R) (d : Divisor I) :
    ((KSlot R [rxCut e s.left, rxCut e s.right]).obj d).IsGE 0 := by
  rw [horizontal_eq _ _ s.y_left,horizontal_eq _ _ s.y_right]
  exact (Prescription.expected e h (disjoint s)).ge d

end

/-! ## Application to readings -/

variable [Length C] {c k : ℝ} {V W : PairSheet C}
variable {R S : ChDiagram (Divisor I) (Ind C)}
variable {i : V.toFunctor ⟶ W.toFunctor}
variable {L : PairChart V R e} {M : PairChart W S e}

/-- Comparison across rectangular inclusions, with quotient frame. -/
def Compatible (i : V.toFunctor ⟶ W.toFunctor) (L : PairChart V R e) (M : PairChart W S e) :=
  ∃ U, ∃ (f : R ⟶ S) (g : S ⟶ U), IsFrame 0 0 FrameRule U ∧ IsSES f g ∧
    ∀ p, Ind.yoneda.map (i.app p) ≫ (M.atPair p).hom =
      (L.atPair p).hom ≫ (secMap f).app ((pairRect e).obj p)

variable (st : Stat R c) (st' : Stat S k)

private lemma read_pull (st : Stat R c) (L : PairChart V R e) (p b) :
    fmap Ind.yoneda (L.read p b) =
      pull (L.atPair p).hom (incImage (H0 R) ((pairRect e).obj p) b) := by
  rw [L.fmap_read st,PairChart.arrow,image_comp,incImage_eq,pull_iso]


include st st' in
theorem Compatible.single (h : Compatible i L M) (p b) :
    pull (i.app p) (M.read p b) = L.read p b := by
  obtain ⟨_,_,_,fr,ses,square⟩ := h
  apply fmap_injective Ind.yoneda
  rw [fmap_pull, read_pull st', read_pull st, ← pull_comp,square,pull_comp,
    pull_inc ses _ _ (by simpa using fr.lower Twist.bigOn_empty) (fr.mono_H0 _)]

private lemma h1 {P Q : Rx} {A : Pole} (s : P.Split Q A) (e : Bool ≃ I) (st : Stat R c)
    {p} (ha : (P+Q).Apron p) :
    IsZero ((R.obj ((pairRect e).obj p - (rxCut e s.left).val -
      (rxCut e s.right).val)).homology 1) := by
  rw [sub_sub, ← rx_add e s]
  exact (st.pair_wide e (wide_rx e s.sum ha)).vanish one_ne_zero


include st st' in
theorem Compatible.two (h : Compatible i L M) {P Q : Rx} {A : Pole} (s : P.Split Q A)
    {p} (ha : (P+Q).Apron p) :
    pull (i.app p) (M.read p (rxCut e s.left) ⊔ M.read p (rxCut e s.right)) =
      L.read p (rxCut e s.left) ⊔ L.read p (rxCut e s.right) := by
  obtain ⟨_,_,_,fr,ses,square⟩ := h
  apply fmap_injective Ind.yoneda
  rw [fmap_pull,fmap_sup,fmap_sup,read_pull st',read_pull st',read_pull st,read_pull st,
    ← pull_sup, ← pull_comp,square,pull_comp,
    pull_two ses _ _ _ (h1 s e st ha) (h1 s e st' ha) (nn e s fr _), pull_sup]

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Synthetic
