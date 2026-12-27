module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Exterior.Erase
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Synthetic.Table
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.Kunneth
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.TensorBasic
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.Zigzag
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Bump
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.RefinesPole.PlaceAtlas
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.Cech
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.FrameModel
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Seam.Switch
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Exterior.Rigidity
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Synthetic.Ready.Serve

/-!
# Reducing to the single cohomology object

For Künneth: explicit span of quasi-isomorphisms, stable under box.
-/

namespace OAI.NumberTheory.BirchSwinnertonDyer

noncomputable section

namespace BSD.P2.Exterior
open _root_.CategoryTheory CategoryTheory Limits MonoidalCategory SharedCat

attribute [local instance] Abelian.hasFiniteBiproducts

variable {C : Type*} [Category* C] [Abelian C]

/-- Replacement of a complex by the single object in degree i. -/
def Reduces (X : CochainComplex C ℤ) (i : ℤ) (A : C) : Prop :=
  ∃ (Y Z : CochainComplex C ℤ) (f : Y ⟶ X) (g : Y ⟶ Z),
    CochainLower Y ∧ CochainUpper Y ∧ QuasiIso f ∧ QuasiIso g ∧
      Thin Z i ∧ Nonempty (Z.X i ≅ A)

namespace Reduces

variable {X Y : CochainComplex C ℤ} {i j : ℤ} {A B : C}

lemma homology (h : Reduces X i A) : Nonempty (X.homology i ≅ A) :=
  let ⟨_,_,f,g,_,_,_,_,hz,⟨e⟩⟩ := h
  ⟨(isoOfQuasiIsoAt f i).symm ≪≫ isoOfQuasiIsoAt g i ≪≫ hz.hIso.symm ≪≫ e⟩

lemma congr (h : Reduces X i A) (e : X ≅ Y) (d : A ≅ B) : Reduces Y i B := by
  obtain ⟨W,Z,f,g,l,u,_,q,t,⟨x⟩⟩ := h
  exact ⟨W,Z,f ≫ e.hom,g,l,u,inferInstance,q,t,⟨x ≪≫ d⟩⟩

open _root_.HomologicalComplex HomologicalComplex

lemma trunc [CochainLower X] (h : ThinH X i) (e : X.homology i ≅ A) :
    Reduces X i A := by
  have le := (X.isLE_iff i).mpr fun k lt => (X.exactAt_iff_isZero_homology _).mpr (h _ lt.ne')
  have ge := (X.isGE_iff i).mpr fun k lt => (X.exactAt_iff_isZero_homology _).mpr (h _ lt.ne)
  refine ⟨X.truncLE i,_,X.ιTruncLE i,Reduce.proj X i,?_,⟨i,inferInstance⟩,inferInstance,
    Reduce.qi_proj _ _ ge,isZero_single_obj_X _ _ _,⟨singleObjXSelf .. ≪≫ e⟩⟩
  obtain ⟨k,_⟩ := CochainLower.bound (X := X)
  refine ⟨min k i, ((X.truncLE i).isStrictlyGE_iff _).mpr (fun j hj => ?_)⟩
  exact (X.isZero_of_isStrictlyGE k j (by omega)).of_iso (X.truncLEXIso i j (by omega))

end Reduces

variable [MonoidalCategory C] [TensorExact C]

def pairing : BiAdd C C C where
  obj X Y := X ⊗ Y
  map f g := f ⊗ₘ g
  map_id := by simp
  map_comp := by intros; simp
  map_add₁ := by intros; simp [tensorHom_def]
  map_add₂ := by intros; simp [tensorHom_def]

private lemma flatLeft (X : CochainComplex C ℤ) : pairing.Flat₁ X := by
  intro i
  have e : pairing.left (X.X i) = tensorLeft (X.X i) :=
    CategoryTheory.Functor.ext (fun _ => rfl) (by
      intro _ _ f
      change 𝟙 _ ⊗ₘ f = 𝟙 _ ≫ X.X i ◁ f ≫ 𝟙 _; simp)
  rw [e]
  exact .auto _

private lemma flatRight (X : CochainComplex C ℤ) : pairing.Flat₂ X := by
  intro i
  have e : pairing.flip.left (X.X i) = tensorRight (X.X i) :=
    CategoryTheory.Functor.ext (fun _ => rfl) (by
      intro _ _ f
      change f ⊗ₘ 𝟙 _ = 𝟙 _ ≫ f ▷ X.X i ≫ 𝟙 _; simp)
  rw [e]
  exact .auto _

lemma Reduces.box {X Y : CochainComplex C ℤ} [CochainLower X] [CochainLower Y]
    {i j : ℤ} {A B : C} (h : Reduces X i A) (k : Reduces Y j B) :
    Reduces (pairing.box X Y) (i+j) (A ⊗ B) := by
  obtain ⟨K,L,f,g,_,_,_,_,tx,⟨a⟩⟩ := h
  obtain ⟨K',L',f',g',_,_,_,_,ty,⟨b⟩⟩ := k
  have := tx.lower
  have := ty.lower
  exact ⟨_,_,pairing.boxMap f f',pairing.boxMap g g',inferInstance,inferInstance,
    pairing.box_qi (.inl ⟨flatLeft _,flatRight _⟩) _ _,
    pairing.box_qi (.inl ⟨flatLeft _,flatRight _⟩) _ _,
    pairing.thin_box tx ty rfl,
    ⟨(pairing.boxιIso rfl (.inl tx)).symm ≪≫ pairing.iso a b⟩⟩

end BSD.P2.Exterior
end

/-!
# Common two-pin charts

For the Künneth calculation. Chosen axis order; eventually in a
common bump width.
-/

noncomputable section

namespace BSD.P2.Exterior
open _root_.CategoryTheory CategoryTheory Limits Filter SharedCat Synthetic

attribute [local instance 2000] Preorder.smallCategory
attribute [local instance] Abelian.hasFiniteBiproducts

abbrev pins := RefinesPole.placeAtlas Pole

variable {I : Type} [Fintype I]

abbrev corners (d : T I) (w : Cut ℝ) := (pins.rays I Seam).bumpDia d w

def ReadyAt (d : T I) (w : Cut ℝ) : Prop :=
  ∀ c, ((corners d w).obj c).WideWith 0

lemma eventually_ready (d : T I) : ∀ᶠ w in atTop, ReadyAt d w :=
  RayData.bump_eventually _ (pins.wideWith_high (S := Seam) (I := I) 0) d

lemma corners_seam (d : T I) (w : Cut ℝ) (c) :
    ((corners d w).obj c).seam = d.seam := by simp [corners]

lemma restrict_corners (d : T I) (w : Cut ℝ) (c) {J : Type} [Fintype J] (f : J ↪ I) :
    ((corners d w).obj c).restrict f =
      (corners (d.restrict f) w).obj (Chart.pre f c) := by
  apply Twist.ext
  · funext
    simp [corners,Atlas.pole_bump]
    rfl
  · simp [corners]

variable {C : Type*} [Category* C] [Abelian C] [Length C]
  {S : ChDiagram (T I) (Ind C)} {c : ℝ} (a : Stat S c)

abbrev model [LinearOrder I] (d : T I) (w : Cut ℝ) :=
  (cech I).cochain (corners d w ⋙ a.H 0)

lemma computes [LinearOrder I] {d : T I} {w : Cut ℝ} (h : ReadyAt d w) (i : ℤ) :
    Nonempty ((model a d w).homology i ≅ (a.H i).obj d) := by
  let p (D : T I) := D.WideWith 0
  let t : Discrete Unit ⥤ T I := (CategoryTheory.Functor.const _).obj d
  let u : (pins.rays I Seam).Plan p t := ⟨w,fun _ => h⟩
  have o : Outputs ((includePred p ⋙ a.H 0) ⋙ Ind.yoneda) S :=
    ⟨fun _ h => a.frame.toInertia.inZero h,
      ⟨CategoryTheory.Functor.isoWhiskerLeft _ (a.iso 0).symm⟩⟩
  have dq := o.post_model_rel Ind.yoneda (a.frame.cr.recovers pins) u
  exact ⟨Ind.yoneda.preimageIso
    ((HomologicalComplex.mapHomologyIso _ _ _).symm ≪≫
      (dq.homologyIso i).app ⟨()⟩ ≪≫ (a.atIso i d).symm)⟩

/-- Some choice of order permits reduction on the ultimate charts. -/
def Stage (d : T I) (i : ℤ) (A : C) : Prop :=
  ∃ _ : LinearOrder I, ∀ᶠ w in atTop, Reduces (model a d w) i A

lemma stage_of_cold {s : Finset I} {d : T I} (h : Cold s d) :
    Stage a d s.card ((a.H s.card).obj d) := by
  let : LinearOrder I := IsWellOrder.linearOrder WellOrderingRel
  refine ⟨inferInstance, (eventually_ready d).mono fun w hw =>
    Reduces.trunc (fun j ne => ?_) (computes a hw _).some⟩
  have z : IsZero (Ind.yoneda.obj ((a.H j).obj d)) := (middle a h ne).of_iso (a.atIso j d)
  refine IsZero.of_iso ?_ (computes a hw _).some
  rw [IsZero.iff_id_eq_zero]
  exact Ind.yoneda.map_injective (z.eq_of_tgt _ _)

variable {a} {d : T I} {i : ℤ} {A B : C}

lemma Stage.iso (h : Stage a d i A) : Nonempty ((a.H i).obj d ≅ A) := by
  obtain ⟨_,h⟩ := h
  obtain ⟨w,hw,r⟩ := ((eventually_ready d).and h).exists
  exact ⟨(computes a hw i).some.symm ≪≫ r.homology.some⟩

lemma Stage.congr (h : Stage a d i A) (e : A ≅ B) : Stage a d i B :=
  let ⟨o,h⟩ := h
  ⟨o,h.mono fun _ hw => hw.congr (Iso.refl _) e⟩

end BSD.P2.Exterior
end

/-!
# Joining two blocks on the ultimate charts

Use the wide binary product on every corner, with Čech signs from
concatenating orders.
-/

noncomputable section

namespace BSD.P2.Exterior

open _root_.CategoryTheory CategoryTheory Limits MonoidalCategory Filter SharedCat Synthetic

attribute [local instance 2000] Preorder.smallCategory
attribute [local instance] Abelian.hasFiniteBiproducts

variable {I J K : Type} {C : Type*} [Category* C] [Abelian C] [Length C]
  [MonoidalCategory C] [TensorExact C] {W : Wire C}

variable (e : (I ⊕ J) ≃ K)

section
variable [LinearOrder I] [LinearOrder J]

open scoped Classical in
abbrev order : LinearOrder K :=
  (e.symm.trans toLex).linearOrder

abbrev part : letI := order e; Partition I J K :=
  letI := order e
  { l := ⟨lhs e, by
      intro i j
      change toLex (e.symm (e _)) ≤ toLex (e.symm (e _)) ↔ _
      simp⟩
    r := ⟨rhs e, by
      intro i j
      change toLex (e.symm (e _)) ≤ toLex (e.symm (e _)) ↔ _
      simp⟩
    ne := fun _ _ eq => Sum.inl_ne_inr (e.injective eq)
    cover := fun k => by
      obtain ⟨i|j,rfl⟩ := e.surjective k
      · exact Or.inl ⟨i,rfl⟩
      · exact Or.inr ⟨j,rfl⟩ }

lemma asc : letI := order e; (part e).Asc := by
  intro i j
  change toLex (e.symm (e _)) < toLex (e.symm (e _))
  simp only [Equiv.symm_apply_apply]
  exact Sum.Lex.inl_lt_inr ..

end

variable [Fintype I] [Fintype J] [Fintype K]

section
variable {u : I → Synthetic.Label W} {S : Mixed u}

def rectangleIso (S : Mixed u) : row (S.stat.H 0) 0 ≅ mix u :=
  ((Functor.whiskeringRight _ _ _).obj Ind.yoneda).preimageIso
    (Functor.isoWhiskerLeft (rectangle I) (S.stat.iso 0) ≪≫ S.rect.symm)

lemma replace [Length.Complete C]
    (S' : Mixed u) {d i M} (h : Stage S.stat d i M) :
    Stage S'.stat d i M := by
  obtain ⟨g,-⟩ := S.stat.law.iso S'.stat.law (rectangleIso S ≪≫ (rectangleIso S').symm)
  obtain ⟨o,h⟩ := h
  exact ⟨o,h.mono fun w hw => hw.congr ((cech I).cochainFunctor.mapIso
    (Functor.isoWhiskerLeft (corners d w) g)) (Iso.refl _)⟩

def wideIso (s : Serving S) :
    includePred _ ⋙ S.stat.H 0 ≅ s.V :=
  ((Functor.whiskeringRight _ _ _).obj Ind.yoneda).preimageIso
    (Functor.isoWhiskerLeft (includePred _) (S.stat.iso 0) ≪≫ s.iso.symm)

def align (s : Serving S) {x : T I} (D : WideD I) (eq : D.val = x) :
    (S.stat.H 0).obj x ≅ s.V.obj D :=
  (S.stat.H 0).mapIso (eqToIso eq.symm) ≪≫ (wideIso s).app D

lemma align_nat (s : Serving S) {x y} (f : x ⟶ y)
    {D E : WideD I} (g : D ⟶ E) (ex : D.val = x) (ey : E.val = y) :
    (S.stat.H 0).map f ≫ (align s E ey).hom =
      (align s D ex).hom ≫ s.V.map g := by
  subst x y
  rw [show f = (includePred _).map g from Subsingleton.elim ..]
  simp [align]
  exact (wideIso s).hom.naturality g

end

section
omit [Abelian C] [Length C] [TensorExact C]

lemma chase {X Y Z X' Y' Z' U V W U' V' W' : C}
    {a : X ≅ U} {a' : X' ≅ U'} {b : Y ≅ V} {b' : Y' ≅ V'}
    {c : Z ≅ W} {c' : Z' ≅ W'} {i : W ≅ U ⊗ V} {j : W' ≅ U' ⊗ V'}
    {x : X ⟶ X'} {y : Y ⟶ Y'} {z : Z ⟶ Z'}
    {u : U ⟶ U'} {v : V ⟶ V'} {w : W ⟶ W'}
    (h : w ≫ j.hom = i.hom ≫ (u ⊗ₘ v))
    (l : x ≫ a'.hom = a.hom ≫ u)
    (r : y ≫ b'.hom = b.hom ≫ v)
    (s : z ≫ c'.hom = c.hom ≫ w) :
    (x ⊗ₘ y) ≫ ((a' ⊗ᵢ b') ≪≫ j.symm ≪≫ c'.symm).hom =
      ((a ⊗ᵢ b) ≪≫ i.symm ≪≫ c.symm).hom ≫ z := by
  simp only [Iso.trans_hom,tensorIso_hom,Iso.symm_hom,Category.assoc]
  rw [tensorHom_comp_tensorHom_assoc,l,r,← tensorHom_comp_tensorHom,Category.assoc]
  congr 1
  rw [i.eq_inv_comp,← Category.assoc,← h,Category.assoc,j.hom_inv_id_assoc,
    c'.comp_inv_eq,Category.assoc,s,c.inv_hom_id_assoc]
end

variable [SymmetricCategory C]

/-- Two-block join with an exterior product on wide sections. -/
lemma join {u : K → Synthetic.Label W}
    {S : Mixed u} {L : Mixed (u ∘ lhs e)} {R : Mixed (u ∘ rhs e)}
    {s : Serving S} {l : Serving L} {r : Serving R}
    (p : External e s l r)
    {d : T K} (zero : ∀ a b, d.seam (lhs e a) (rhs e b) = 0)
    {i j M N} (left : Stage L.stat (d.restrict (lhs e)) i M)
    (right : Stage R.stat (d.restrict (rhs e)) j N) :
    Stage S.stat d (i+j) (M ⊗ N) := by
  obtain ⟨o,a⟩ := left
  obtain ⟨o',b⟩ := right
  let := order e
  refine ⟨this,?_⟩
  let x := d.restrict (lhs e)
  let y := d.restrict (rhs e)
  filter_upwards [a,b,eventually_ready d,eventually_ready x,eventually_ready y] with w A B H Hx Hy
  let D c : WideD K := ⟨_,H c⟩
  have h c : ApartOn e (D c) := {
    zero := by simp only [D,corners_seam]; exact zero
    left := by simp only [D,restrict_corners]; exact Hx _
    right := by simp only [D,restrict_corners]; exact Hy _ }
  suffices t : Nonempty ((part e).split.Extern pairing
      (corners x w ⋙ L.stat.H 0) (corners y w ⋙ R.stat.H 0)
      (corners d w ⋙ S.stat.H 0)) from
    (A.box B).congr (t.some.box (Partition.joined (asc e))) (Iso.refl _)
  refine ⟨⟨fun c =>
    (align l ⟨_,(h c).left⟩ (restrict_corners d w c (lhs e)) ⊗ᵢ
      align r ⟨_,(h c).right⟩ (restrict_corners d w c (rhs e))) ≪≫
      (p.iso _ (h c)).symm ≪≫ (align s (D c) rfl).symm,?_⟩⟩
  intro c c' f
  let g : D c ⟶ D c' := homOfLE (((corners d w).map f).le)
  exact chase (p.natural (h c) (h c') g)
    (align_nat l ((corners x w).map ((part e).split.iMap f)) _
      (restrict_corners ..) (restrict_corners ..))
    (align_nat r ((corners y w).map ((part e).split.jMap f)) _
      (restrict_corners ..) (restrict_corners ..))
    (align_nat s ((corners d w).map f) g rfl rfl)

end BSD.P2.Exterior
end

/-!
# Künneth reduction over blocks

Peel off a block and use the binary product; throughout, use
one compatible family (one Table).
-/

noncomputable section

namespace BSD.P2.Exterior

open _root_.CategoryTheory CategoryTheory Limits MonoidalCategory SharedCat Synthetic
open scoped Classical

attribute [local instance 2000] Preorder.smallCategory

variable {ι I : Type} {J : ι → Type}

abbrev Rest (b : ι) := {c // c ≠ b}

abbrev Rem (J : ι → Type) (b : ι) := Σ c : Rest b, J c

def cut (J : ι → Type) (b : ι) :
    (J b ⊕ Rem J b) ≃ (Σ c, J c) := by
  refine Equiv.ofBijective
    (Sum.elim (fun i => ⟨b,i⟩) (fun k => ⟨k.1,k.2⟩)) ⟨?_,?_⟩
  · rintro (i|⟨⟨c,h⟩,i⟩) (j|⟨⟨d,h'⟩,j⟩) e
    · cases e; rfl
    · exact (h' (congrArg Sigma.fst e).symm).elim
    · exact (h (congrArg Sigma.fst e)).elim
    · cases e; rfl
  · rintro ⟨c,i⟩
    by_cases eq : c = b
    · subst c
      exact ⟨.inl i,rfl⟩
    · exact ⟨.inr ⟨⟨c,eq⟩,i⟩,rfl⟩

variable [Fintype ι] [∀ b, Fintype (J b)] [Fintype I]
  {C : Type*} [Category* C] [Abelian C] [Length C]
  [MonoidalCategory C] [TensorExact C] [SymmetricCategory C] {W : Wire C}

lemma empty [IsEmpty I] {u : I → Synthetic.Label W} (S : Mixed u) (d : T I) :
    Stage S.stat d 0 (𝟙_ C) := by
  have h : Cold ∅ d := cold (by simp [Half]) (by simp) (fun i => isEmptyElim i)
  have t := stage_of_cold S.stat h
  simp only [Finset.card_empty,Nat.cast_zero] at t
  apply t.congr
  rw [show d = ⟨d.pole,0⟩ from Twist.ext rfl (SeamTuple.ext
    (funext fun i => isEmptyElim i))]
  exact (rectangleIso S).app d.pole ≪≫ tensorPi.empty _

variable {A : Type}

lemma many (t : Table W A) (k : I ↪ A) (u : I → Synthetic.Label W)
    (g : (Σ b, J b) ≃ I) (d : T I)
    (z : ∀ b c, b ≠ c → ∀ i j, d.seam (leg g b i) (leg g c j) = 0)
    (m : ι → ℤ) (X : ι → C)
    (h : ∀ b, Stage ((t.menu ((leg g b).trans k)).sys (u ∘ leg g b)).stat
      (d.restrict (leg g b)) (m b) (X b)) :
    Stage ((t.menu k).sys u).stat d (∑ b, m b) (tensorPi X) := by
  induction n : Fintype.card ι using Nat.strong_induction_on generalizing ι I with
  | h n ih =>
  cases isEmpty_or_nonempty ι
  · have : IsEmpty I := ⟨fun i => isEmptyElim (block g i)⟩
    simpa using (empty ((t.menu k).sys u) d).congr (tensorPi.empty X).symm
  rename_i ne
  obtain ⟨b⟩ := ne
  let e := (cut J b).trans g
  rw [Fintype.sum_eq_add_sum_subtype_ne m b]
  refine (join e (t.split e k u) (fun i j => z b j.1 j.1.2.symm i j.2)
    (h b) ?_).congr (tensorPi.extract b X).symm
  apply ih (Fintype.card (Rest b)) _ _ _ (Equiv.refl (Rem J b))
  · exact fun a c ne => z a c (fun eq => ne (Subtype.ext eq))
  · exact fun a => h a
  · rfl
  · rw [← n]
    exact Fintype.card_subtype_lt (x := b) (not_not.mpr rfl)

end BSD.P2.Exterior
end


noncomputable section
namespace BSD.P2.Exterior

open _root_.CategoryTheory CategoryTheory SharedCat Synthetic
open scoped Classical

variable {ι I : Type} {J : ι → Type} [Fintype I] [Fintype ι] [∀ b, Fintype (J b)]
  {s : Finset I} {d : T I}
  (g : (Σ b, J b) ≃ I)
  (x : ∀ b, T (J b))

omit [Fintype ι] [∀ b, Fintype (J b)] in
lemma erased (h : Cold s d)
    (seam : ∀ b, (x b).seam = d.seam.restrict (leg g b))
    (width : ∀ b i, (x b).width i = d.width (leg g b i)) :
    ∃ e : T I, Cold s e ∧
      (∀ i j, e.seam i j = if block g i = block g j then d.seam i j else 0) ∧
      ∀ b, e.restrict (leg g b) = x b := by
  let e : T I :=
    ⟨(fun k : (Σ b, J b) => (x k.1).pole k.2) ∘ g.symm,
      select (fun i j => block g i = block g j) Eq.symm d.seam 0⟩
  have eq i j : e.seam i j = if block g i = block g j then d.seam i j else 0 := rfl
  have restrict (b) : e.restrict (leg g b) = x b := by
    apply Twist.ext
    · funext i
      exact congrArg (fun k : (Σ b, J b) => (x k.1).pole k.2) (g.symm_apply_apply ⟨b,i⟩)
    · apply SeamTuple.ext
      funext
      simp [eq,seam]
  refine ⟨e,cold h.half ?_ ?_,eq,restrict⟩
  · intro i hi
    obtain ⟨j,hj⟩ := exists_leg g i _ rfl
    rw [← hj,← Twist.width_restrict_of_zero (leg g _) j,restrict,width,hj,h.width i hi]
    intro k hk
    rw [eq,block_leg,_root_.ite_eq_right]
    exact fun h => hk (exists_leg g _ _ h.symm)
  · intro i hi j hj
    rw [eq]
    split
    · exact h.null i hi j hj
    · simp

variable {C : Type*} [Category* C] [Abelian C] [Length C] [Length.Complete C]
  [MonoidalCategory C] [TensorExact C] [SymmetricCategory C] [Length.Multiplicative C]
  {W : Wire C} {u : I → Synthetic.Label W} {f : ℝ}

/-- Factor across blocks respected by every perfect matching.

For concentration and the no-matching case see `middle`, `acyclic`.
Each block has twice as many vertices as cold-side vertices by
`Half.blocks`.
-/
public theorem factor
    (ready : Ready W f) (S : Mixed u) (B : ∀ b, Mixed (u ∘ leg g b))
    (h : Cold s d) (ex : Nonempty (PM d.graph)) (k : Keeps g d.graph)
    (seam : ∀ b, (x b).seam = d.seam.restrict (leg g b))
    (width : ∀ b i, (x b).width i = d.width (leg g b i)) :
    Nonempty ((S.stat.H s.card).obj d ≅
      tensorPi (fun b => ((B b).stat.H ↑(Fintype.card (J b) / 2 : ℕ)).obj (x b))) := by
  have half b := h.half.blocks g h.independent ex.some (k ex.some) b
  obtain ⟨e,he,tr,r⟩ := erased g x h seam width
  have iso := cleared S.stat g h he half k tr s.card
  obtain ⟨t⟩ := ready.table (I ⊕ ℕ)
  let m (b) := Fintype.card (J b) / 2
  have hb : ∀ b, Fintype.card (J b) = _ := half
  have count : ∑ b, (m b : ℤ) = s.card := by
    have eq : ∀ b, Fintype.card (J b) = 2 * m b := fun b => by simp [m,hb]
    have card : Fintype.card I = _ := h.half
    rw [← Fintype.card_congr g,Fintype.card_sigma] at card
    simp_rw [eq,← Finset.mul_sum] at card
    rw [← Nat.cast_sum]
    omega
  suffices a : Stage S.stat e (∑ b, (m b : ℤ))
      (tensorPi fun b => ((B b).stat.H (m b)).obj (x b)) by
    rw [count] at a
    exact ⟨iso.some ≪≫ a.iso.some⟩
  refine Exterior.replace S (many t Function.Embedding.inl u g e ?_ _ _ ?_)
  · intro b c ne i j
    simp [tr,ne]
  · intro b
    rw [r, show m b = (active s (leg g b)).card by simp [m,hb]]
    refine Exterior.replace _ (stage_of_cold (B b).stat (cold (half b) ?_ ?_))
    · intro i hi
      rw [width]
      exact h.width _ ((mem_active ..).mp hi)
    · rw [seam]
      exact fun i hi j hj => h.null _ ((mem_active ..).mp hi) _ ((mem_active ..).mp hj)

end BSD.P2.Exterior

end
end OAI.NumberTheory.BirchSwinnertonDyer
