import OAI.CategoryTheory.DG.GrassmannH.HomogeneousMaps
import OAI.CategoryTheory.DG.MarkedDG
import OAI.CategoryTheory.DG.MoritaBicategory

/-!
Bimodules carry cohomology classes at labelled pairs of objects. Bar composition pairs the classes
at matching labels.
-/

namespace OAI.CategoryTheory

open scoped OAI.CategoryTheory.BigradedDG.Morita

noncomputable section

open _root_.CategoryTheory

namespace DG
open GrassmannH
universe u v
variable {I J K : Type} {A : BigradedDG.Morita.IndexedCategory I}
  {B : BigradedDG.Morita.IndexedCategory J} {C : BigradedDG.Morita.IndexedCategory K}

section
variable {P P' P'' : BigradedDG.Morita.Bimodule A B} {Q Q' : BigradedDG.Morita.Bimodule B C}
    {i i' : I} {j j' : J} {k : K}

def DerivedHom.mapGrassmannH (f : DerivedHom P P') (x : P.grassmannH i j) : P'.grassmannH i j :=
  GrassmannH.map (fiberH f) x

lemma DerivedHom.mapGrassmannH_pure (f : DerivedHom P P') (x : P.cohomology i j) :
    f.mapGrassmannH (pure x) = pure (f.fiberH x) :=
  GrassmannH.map_pure ..

lemma DerivedHom.mapGrassmannH_ho (f : P ⟶ P') (x : P.grassmannH i j) :
    mapGrassmannH (ho f) x = GrassmannH.arrow (BigradedDG.Morita.Bimodule.component i j |>.map f)
      x :=
  Grassmann.ext fun s => fiberH_ho f (Grassmann.coeff s x)

lemma DerivedHom.mapGrassmannH_id (x : P.grassmannH i j) :
    mapGrassmannH (𝟙 (Ho.of P)) x = x :=
  Grassmann.ext fun s => fiberH_id (Grassmann.coeff s x)

lemma DerivedHom.mapGrassmannH_comp (f : DerivedHom P P') (g : DerivedHom P' P'')
    (x : P.grassmannH i j) :
    mapGrassmannH (f ≫ g) x = mapGrassmannH g (mapGrassmannH f x) :=
  Grassmann.ext fun _ => fiberH_comp ..

lemma DerivedHom.mapGrassmannH_hom_inv (e : Ho.of P ≅ Ho.of P') (x : P.grassmannH i j) :
    mapGrassmannH e.inv (mapGrassmannH e.hom x) = x := by rw [← mapGrassmannH_comp,e.hom_inv_id,mapGrassmannH_id]

lemma DerivedHom.mapGrassmannH_bij (f : DerivedHom P P') [IsIso f] (i j) :
    Function.Bijective (f.mapGrassmannH (i := i) (j := j)) := (GrassmannH.map_bij _).mpr
      (fiberH_bijective ..)

lemma DerivedHom.mapGrassmannH_leftAct (f : DerivedHom P P') (x : A.grassmannHom i i')
    (y : P.grassmannH i j) :
    f.mapGrassmannH (x ▷ₕ y) = x ▷ₕ f.mapGrassmannH y := by
  refine GrassmannH.post_nat_right ?_ x y
  intro a b
  change f.fiberH (a ▷ b) = a ▷ f.fiberH b
  rw [← f.zigzag_h, BigradedDG.Morita.Zigzag.leftAction, f.zigzag_h]

lemma DerivedHom.mapGrassmannH_rightAct (f : DerivedHom P P') (x : P.grassmannH i j)
    (y : B.grassmannHom j' j) :
    f.mapGrassmannH (x ◁ₕ y) = f.mapGrassmannH x ◁ₕ y := by
  refine GrassmannH.post_nat_left ?_ x y
  intro a b
  change f.fiberH (a ◁ b) = f.fiberH a ◁ b
  rw [← f.zigzag_h, BigradedDG.Morita.Zigzag.rightAction, f.zigzag_h]

lemma DerivedHom.mapGrassmannH_append (f : DerivedHom P P') (x : P.grassmannH i j)
    (y : Q.grassmannH j k) :
    (append f Q).mapGrassmannH (x ⋈ₕ y) = f.mapGrassmannH x ⋈ₕ y :=
  GrassmannH.post_nat_left (append_barPair f) x y

lemma DerivedHom.mapGrassmannH_prepend (f : DerivedHom Q Q') (x : P.grassmannH i j)
    (y : Q.grassmannH j k) :
    (prepend P f).mapGrassmannH (x ⋈ₕ y) = x ⋈ₕ f.mapGrassmannH y :=
  GrassmannH.post_nat_right (prepend_barPair f) x y

lemma DerivedHom.mapGrassmannH_l (x : A.diagonal.grassmannH i' i) (y : P.grassmannH i j) :
    mapGrassmannH (MoritaObj.Coherence.l P).hom (x ⋈ₕ y) = (show A.grassmannHom i i' from x) ▷ₕ
      y := by
  refine GrassmannH.post_change ?_ x y
  intro a b
  exact (P.leftUnit.derivedHom_cohomology _).trans (P.leftUnit_barPairing a b)

lemma DerivedHom.mapGrassmannH_r (x : P.grassmannH i j) (y : B.diagonal.grassmannH j j') :
    mapGrassmannH (MoritaObj.Coherence.r P).hom (x ⋈ₕ y) =
      x ◁ₕ (show B.grassmannHom j' j from y) := by
  refine GrassmannH.post_change ?_ x y
  intro a b
  exact (P.rightUnit.derivedHom_cohomology _).trans (P.rightUnit_barPairing a b)

section
open BigradedDG
variable {X Y Z U V W W' : Cochain}

lemma GrassmannH.post_three_change
    {p : Pairing X Y U} {q : Pairing U Z W} {r : Pairing Y Z V} {s : Pairing X V W'}
      {k : Morita.CohomologyMap W W'}
    (h : ∀ x y z, k (q.H.e (p.H.e x y) z) = s.H.e x (r.H.e y z)) (x y z) :
    GrassmannH.map k (post q (post p x y) z) = post s x (post r y z) := by
  simp only [post_bi, GrassmannH.map]
  rw [← Grassmann.bi_post]
  exact (Grassmann.assoc_iff ..).mpr h x y z

end

lemma DerivedHom.mapGrassmannH_α {L : Type} {D : BigradedDG.Morita.IndexedCategory L}
    {R : BigradedDG.Morita.Bimodule C D} {l}
    (x : P.grassmannH i j) (y : Q.grassmannH j k) (z : R.grassmannH k l) :
    mapGrassmannH (MoritaObj.Coherence.α P Q R).hom ((x ⋈ₕ y) ⋈ₕ z) = x ⋈ₕ y ⋈ₕ z := by
  refine GrassmannH.post_three_change ?_ x y z
  intro a b c
  exact ((BigradedDG.Morita.barAssociator P Q R).symm.derivedHom_cohomology _).trans
    (BigradedDG.Morita.barAssociator_symm_pair a b c)

end

structure PointedDGCat (S : Type u) where
  cat : DG.DGCat
  mark : S → cat.Obj

variable {S : Type u} {T : Type v}

namespace PointedDGCat
variable (X : PointedDGCat S)

abbrev dg := BigradedDG.Morita.IndexedCategory.ofCategory X.cat

abbrev grassmann (s t : S) := X.dg.grassmannHom (X.mark s) (X.mark t)

abbrev reindex (f : T → S) : PointedDGCat T :=
  ⟨X.cat, X.mark ∘ f⟩

end PointedDGCat

structure MarkedBimodule (X Y : PointedDGCat S) where
  bimodule : BigradedDG.Morita.Bimodule X.dg Y.dg
  mark (s : S) : bimodule.grassmannH (X.mark s) (Y.mark s)

namespace MarkedBimodule
variable {X Y Z W : PointedDGCat S} {P P' P'' : MarkedBimodule X Y} {Q Q' : MarkedBimodule Y Z}

def DerivedIso (P P' : MarkedBimodule X Y) : Prop :=
  ∃ e : Ho.of P.bimodule ≅ Ho.of P'.bimodule, ∀ s, DerivedHom.mapGrassmannH e.hom (P.mark s) =
    P'.mark s

scoped infix:50 " ≈ₛ " => DerivedIso

def DerivedIso.iso (h : P ≈ₛ P') : Ho.of P.bimodule ≅ Ho.of P'.bimodule := h.choose

lemma DerivedIso.iso_mark (h : P ≈ₛ P') (s) :
    DerivedHom.mapGrassmannH h.iso.hom (P.mark s) = P'.mark s :=
  h.choose_spec s

@[refl]
lemma DerivedIso.refl (P : MarkedBimodule X Y) : P ≈ₛ P :=
  ⟨.refl _, fun _ => DerivedHom.mapGrassmannH_id _⟩

@[symm]
lemma DerivedIso.symm (h : P ≈ₛ P') : P' ≈ₛ P := by
  obtain ⟨e, he⟩ := h
  refine ⟨e.symm, fun s => ?_⟩
  rw [← he]
  exact DerivedHom.mapGrassmannH_hom_inv ..

lemma DerivedIso.trans (h : P ≈ₛ P') (k : P' ≈ₛ P'') : P ≈ₛ P'' := by
  obtain ⟨e, he⟩ := h
  obtain ⟨d, hd⟩ := k
  exact ⟨e ≪≫ d, fun _ => (DerivedHom.mapGrassmannH_comp ..).trans (by rw [he, hd])⟩

instance : Trans (DerivedIso (X := X) (Y := Y)) DerivedIso DerivedIso := ⟨DerivedIso.trans⟩

abbrev reindex (P : MarkedBimodule X Y) (f : T → S) : MarkedBimodule (X.reindex f) (Y.reindex f) :=
  ⟨P.bimodule, fun t => P.mark (f t)⟩

lemma DerivedIso.reindex (h : P ≈ₛ P') (f : T → S) :
    P.reindex f ≈ₛ P'.reindex f :=
  ⟨h.iso, fun t => h.iso_mark (f t)⟩

def id (X : PointedDGCat S) : MarkedBimodule X X :=
  ⟨X.dg.diagonal, fun s => GrassmannH.one X.dg (X.mark s)⟩

def comp (P : MarkedBimodule X Y) (Q : MarkedBimodule Y Z) : MarkedBimodule X Z :=
  ⟨P.bimodule ⊚ Q.bimodule, fun s => P.mark s ⋈ₕ Q.mark s⟩

scoped infixr:70 " ◆ₛ " => comp

lemma DerivedIso.comp_left (h : Q ≈ₛ Q') (P : MarkedBimodule X Y) :
    P ◆ₛ Q ≈ₛ P ◆ₛ Q' := by
  obtain ⟨e, he⟩ := h
  let e' := asIso (DerivedHom.prepend P.bimodule e.hom)
  refine ⟨e', fun s => ?_⟩
  exact (DerivedHom.mapGrassmannH_prepend e.hom (P.mark s) (Q.mark s)).trans (by rw [he]; rfl)

lemma DerivedIso.comp_right (h : P ≈ₛ P') (Q : MarkedBimodule Y Z) :
    P ◆ₛ Q ≈ₛ P' ◆ₛ Q := by
  obtain ⟨e, he⟩ := h
  let e' := asIso (DerivedHom.append e.hom Q.bimodule)
  refine ⟨e', fun s => ?_⟩
  exact (DerivedHom.mapGrassmannH_append e.hom (P.mark s) (Q.mark s)).trans (by rw [he]; rfl)

lemma DerivedIso.comp (h : P ≈ₛ P') (k : Q ≈ₛ Q') :
    P ◆ₛ Q ≈ₛ P' ◆ₛ Q' :=
  (h.comp_right _).trans (k.comp_left _)

lemma derivedIso_of_fiber
    {p q : BigradedDG.Morita.Bimodule X.dg Y.dg} (e : Ho.of p ≅ Ho.of q)
    (x : ∀ s, p.grassmannH (X.mark s) (Y.mark s))
    (y : ∀ s, q.grassmannH (X.mark s) (Y.mark s))
    (h : ∀ s, DerivedHom.mapGrassmannH e.hom (x s) = y s) :
    mk (X := X) (Y := Y) p x ≈ₛ mk q y :=
  ⟨e, h⟩

lemma id_comp (P : MarkedBimodule X Y) :
    id X ◆ₛ P ≈ₛ P :=
  derivedIso_of_fiber (MoritaObj.Coherence.l P.bimodule) (fun s => (id X).mark s ⋈ₕ P.mark s) P.mark <|
    fun s => (DerivedHom.mapGrassmannH_l ((id X).mark s) (P.mark s)).trans
      (GrassmannH.one_leftAct _)

lemma comp_id (P : MarkedBimodule X Y) :
    P ◆ₛ id Y ≈ₛ P :=
  derivedIso_of_fiber (MoritaObj.Coherence.r P.bimodule) (fun s => P.mark s ⋈ₕ (id Y).mark s) P.mark <|
    fun s => (DerivedHom.mapGrassmannH_r (P.mark s) ((id Y).mark s)).trans
      (GrassmannH.rightAct_one _)

lemma assoc (P : MarkedBimodule X Y) (Q : MarkedBimodule Y Z) (R : MarkedBimodule Z W) :
    (P ◆ₛ Q) ◆ₛ R ≈ₛ P ◆ₛ Q ◆ₛ R :=
  derivedIso_of_fiber (MoritaObj.Coherence.α P.bimodule Q.bimodule R.bimodule)
    (fun s => (P.mark s ⋈ₕ Q.mark s) ⋈ₕ R.mark s)
    (fun s => P.mark s ⋈ₕ Q.mark s ⋈ₕ R.mark s)
    (fun s => DerivedHom.mapGrassmannH_α (P.mark s) (Q.mark s) (R.mark s))

lemma DerivedIso.cancelLeft {P : MarkedBimodule X Y} {Q : MarkedBimodule Y X}
    (h : P ◆ₛ Q ≈ₛ id X) (R : MarkedBimodule X Z) :
    P ◆ₛ Q ◆ₛ R ≈ₛ R :=
  calc
    _ ≈ₛ (P ◆ₛ Q) ◆ₛ R := (assoc ..).symm
    _ ≈ₛ id X ◆ₛ R := h.comp_right _
    _ ≈ₛ _ := id_comp _

structure InversePair (X Y : PointedDGCat S) where
  hom : MarkedBimodule X Y
  inv : MarkedBimodule Y X
  hom_inv : hom ◆ₛ inv ≈ₛ id X
  inv_hom : inv ◆ₛ hom ≈ₛ id Y

namespace InversePair

def symm (e : InversePair X Y) : InversePair Y X :=
  ⟨e.inv, e.hom, e.inv_hom, e.hom_inv⟩

private lemma trans_hom_inv (e : InversePair X Y) (d : InversePair Y Z) :
    (e.hom ◆ₛ d.hom) ◆ₛ d.inv ◆ₛ e.inv ≈ₛ id X :=
  (assoc ..).trans (((d.hom_inv.cancelLeft _).comp_left _).trans e.hom_inv)

def trans (e : InversePair X Y) (d : InversePair Y Z) : InversePair X Z :=
  ⟨e.hom ◆ₛ d.hom, d.inv ◆ₛ e.inv, e.trans_hom_inv d, d.symm.trans_hom_inv e.symm⟩

def reindex (e : InversePair X Y) (f : T → S) : InversePair (X.reindex f) (Y.reindex f) :=
  ⟨e.hom.reindex f, e.inv.reindex f, e.hom_inv.reindex f, e.inv_hom.reindex f⟩

end InversePair

/-! ## Tagged functors -/
open Function

def BijectiveLeft (P : MarkedBimodule X Y) (s : S) (R : BigradedDG.Morita.Bimodule Y.dg A) (i : I) :
    Prop :=
  Bijective (fun z : R.grassmannH (Y.mark s) i => P.mark s ⋈ₕ z)

/-- Enough representability for computations at the given marks. -/
def UniversalLeft (P : MarkedBimodule X Y) : Prop :=
  ∀ (s : S) {I} {A : BigradedDG.Morita.IndexedCategory I} (R : BigradedDG.Morita.Bimodule Y.dg A)
    (i : I), P.BijectiveLeft s R i

private lemma bij {L M N : Type} {f : L → M} {g : M → N} {h : L → N}
    (b : Bijective g) (e : ∀ x, g (f x) = h x) :
    Bijective f ↔ Bijective h := by
  rw [← show g ∘ f = h from funext e]
  exact (b.of_comp_iff' _).symm

lemma DerivedIso.bijectiveLeft (h : P ≈ₛ P') (s) (R : BigradedDG.Morita.Bimodule Y.dg A) (i : I) :
    P.BijectiveLeft s R i ↔ P'.BijectiveLeft s R i := by
  obtain ⟨e, he⟩ := h
  refine bij (DerivedHom.mapGrassmannH_bij (DerivedHom.append e.hom R) ..) ?_
  intro z
  rw [DerivedHom.mapGrassmannH_append, he]

lemma comp_bijectiveLeft (P : MarkedBimodule X Y) (Q : MarkedBimodule Y Z) (s)
    (R : BigradedDG.Morita.Bimodule Z.dg A) (i : I) :
    (P ◆ₛ Q).BijectiveLeft s R i ↔
      Bijective (fun z : R.grassmannH (Z.mark s) i => P.mark s ⋈ₕ Q.mark s ⋈ₕ z) :=
  bij (DerivedHom.mapGrassmannH_bij (MoritaObj.Coherence.α P.bimodule Q.bimodule R).hom ..)
    (fun z => DerivedHom.mapGrassmannH_α (P.mark s) (Q.mark s) z)

lemma DerivedIso.universalLeft (h : P ≈ₛ P') (p : UniversalLeft P) : UniversalLeft P' :=
  fun s _ _ R i => (h.bijectiveLeft s R i).mp (p s R i)

lemma universalLeft_id (X : PointedDGCat S) : UniversalLeft (id X) := by
  intro s I A R i
  refine (bij (h := _root_.id) (DerivedHom.mapGrassmannH_bij (MoritaObj.Coherence.l R).hom ..)
    (fun z => (DerivedHom.mapGrassmannH_l ((id X).mark s) z).trans (GrassmannH.one_leftAct _))).mpr bijective_id

lemma UniversalLeft.comp (p : UniversalLeft P) (q : UniversalLeft Q) : UniversalLeft (P ◆ₛ Q) := by
  intro s I A R i
  rw [comp_bijectiveLeft]
  exact Bijective.comp (p s (Q.bimodule ⊚ R) i) (q s R i)

private lemma bijective_two_of_six {L M N O : Type} {f : L → M} (g : M → N) (h : N → O)
    (b : Bijective (g ∘ f)) (c : Bijective (h ∘ g)) : Bijective f :=
  (Bijective.of_comp_iff' ⟨Injective.of_comp c.1, Surjective.of_comp b.2⟩ f).mp b

private lemma InversePair.bijective_inv_hom (e : InversePair X Y) (s)
    (R : BigradedDG.Morita.Bimodule Y.dg A) (i : I) :
    Bijective (fun z : R.grassmannH (Y.mark s) i => e.inv.mark s ⋈ₕ e.hom.mark s ⋈ₕ z) :=
  (comp_bijectiveLeft _ _ _ _ _).mp ((e.inv_hom.bijectiveLeft ..).mpr (universalLeft_id _ s R i))

lemma InversePair.universalLeft (e : InversePair X Y) : UniversalLeft e.hom := by
  intro s I A R i
  exact bijective_two_of_six (fun x => e.inv.mark s ⋈ₕ x) (fun x => e.hom.mark s ⋈ₕ x)
    (e.bijective_inv_hom ..) (e.symm.bijective_inv_hom s (e.hom.bimodule ⊚ R) i)

variable {s t u : S}

/-- Relation on arrows between tagged objects. -/
def Intertwines (P : MarkedBimodule X Y) (x : X.grassmann s t) (y : Y.grassmann s t) : Prop :=
  P.mark t ◁ₕ y = x ▷ₕ P.mark s

lemma Intertwines.comp {x : X.grassmann s t} {y : Y.grassmann s t} {z : Z.grassmann s t}
    (h : P.Intertwines x y) (k : Q.Intertwines y z) :
    (P ◆ₛ Q).Intertwines x z := by
  change (_ ⋈ₕ _) ◁ₕ _ = _ ▷ₕ _ ⋈ₕ _
  rw [GrassmannH.barPair_rightAct, k, ← GrassmannH.barPair_balance, h, GrassmannH.barPair_leftAct]

lemma id_intertwines (x : X.grassmann s t) : (id X).Intertwines x x :=
  (GrassmannH.one_mul x).trans (GrassmannH.mul_one x).symm

lemma DerivedIso.intertwines {x : X.grassmann s t} {y : Y.grassmann s t} (h : P ≈ₛ P')
    (k : P.Intertwines x y) :
    P'.Intertwines x y := by
  rw [Intertwines, ← h.iso_mark, ← h.iso_mark, ← DerivedHom.mapGrassmannH_rightAct,
      ← DerivedHom.mapGrassmannH_leftAct, k]

lemma UniversalLeft.rep (p : UniversalLeft P) (t) (j) :
    Bijective (fun y : Y.dg.grassmannHom j (Y.mark t) => P.mark t ◁ₕ y) := by
  exact (bij (DerivedHom.mapGrassmannH_bij (MoritaObj.Coherence.r P.bimodule).hom ..)
      (DerivedHom.mapGrassmannH_r (P.mark t))).mp (p t Y.dg.diagonal j)

def UniversalLeft.mapFiber (p : UniversalLeft P) (x : X.grassmann s t) : Y.grassmann s t :=
  ((p.rep t (Y.mark s)).2 (x ▷ₕ P.mark s)).choose

lemma UniversalLeft.intertwines (p : UniversalLeft P) (x : X.grassmann s t) :
    P.Intertwines x (p.mapFiber x) :=
  ((p.rep t (Y.mark s)).2 (x ▷ₕ P.mark s)).choose_spec

lemma UniversalLeft.mapFiber_eq (p : UniversalLeft P) {x : X.grassmann s t} {y : Y.grassmann s t}
    (h : P.Intertwines x y) : p.mapFiber x = y :=
  (p.rep ..).1 ((p.intertwines x).trans h.symm)

lemma UniversalLeft.mapFiber_comp (p : UniversalLeft P) (q : UniversalLeft Q)
    (x : X.grassmann s t) :
    (p.comp q).mapFiber x = q.mapFiber (p.mapFiber x) :=
  (p.comp q).mapFiber_eq ((p.intertwines x).comp (q.intertwines _))

lemma DerivedIso.mapFiber (h : P ≈ₛ P') (p : UniversalLeft P) (p' : UniversalLeft P')
    (x : X.grassmann s t) :
    p.mapFiber x = p'.mapFiber x := (p'.mapFiber_eq (h.intertwines (p.intertwines x))).symm

private lemma InversePair.mapFiber_symm (e : InversePair X Y) (x : X.grassmann s t) :
    e.symm.universalLeft.mapFiber (e.universalLeft.mapFiber x) = x :=
  calc
    _ = _ := (e.universalLeft.mapFiber_comp e.symm.universalLeft x).symm
    _ = _ := e.hom_inv.mapFiber _ (universalLeft_id _) x
    _ = _ := (universalLeft_id _).mapFiber_eq (id_intertwines x)

def InversePair.mapFiber (e : InversePair X Y) : X.grassmann s t ≃ Y.grassmann s t :=
  ⟨e.universalLeft.mapFiber, e.symm.universalLeft.mapFiber, e.mapFiber_symm, e.symm.mapFiber_symm⟩

lemma InversePair.intertwines (e : InversePair X Y) (x : X.grassmann s t) :
    e.hom.Intertwines x (e.mapFiber x) :=
  e.universalLeft.intertwines _

/-- Diagonal kernel, marked by arrows. -/
def changeMarks (X : PointedDGCat S) (a b : T → S) (x : ∀ t, X.grassmann (a t) (b t)) :
    MarkedBimodule (X.reindex b) (X.reindex a) :=
  ⟨X.dg.diagonal, x⟩

variable (D : DG.DGCat) (a b : S → D.Obj)

lemma derivedIso_mk (p : BigradedDG.Morita.Bimodule X.dg Y.dg)
    (x y : ∀ s, p.grassmannH (X.mark s) (Y.mark s)) (h : ∀ s, x s = y s) :
    mk (X:=X) (Y:=Y) p x ≈ₛ mk p y := by rw [funext h]

lemma diag_left (x : ∀ s, GrassmannHomH D (a s) (b s)) (P : MarkedBimodule ⟨D, a⟩ Y) :
    (⟨(BigradedDG.Morita.IndexedCategory.ofCategory D).diagonal, x⟩ : MarkedBimodule ⟨D, b⟩
        ⟨D, a⟩) ◆ₛ P ≈ₛ
      ⟨P.bimodule, fun s => x s ▷ₕ P.mark s⟩ :=
  derivedIso_of_fiber (X := ⟨D, b⟩) (Y := Y) (MoritaObj.Coherence.l P.bimodule)
    (fun s => (show (BigradedDG.Morita.IndexedCategory.ofCategory D).diagonal.grassmannH .. from x
          s) ⋈ₕ P.mark s)
    _ (fun _ => DerivedHom.mapGrassmannH_l _ _)

lemma diag_right (P : MarkedBimodule X ⟨D, b⟩) (x : ∀ s, GrassmannHomH D (a s) (b s)) :
    P ◆ₛ (⟨(BigradedDG.Morita.IndexedCategory.ofCategory D).diagonal, x⟩ : MarkedBimodule ⟨D, b⟩
        ⟨D, a⟩) ≈ₛ
      ⟨P.bimodule, fun s => P.mark s ◁ₕ x s⟩ :=
  derivedIso_of_fiber (X := X) (Y := ⟨D, a⟩) (MoritaObj.Coherence.r P.bimodule)
    (fun s => P.mark s ⋈ₕ (show (BigradedDG.Morita.IndexedCategory.ofCategory
            D).diagonal.grassmannH .. from x s))
    _ (fun _ => DerivedHom.mapGrassmannH_r _ _)

lemma changeMarks_slide (a b : T → S) (x : ∀ t, X.grassmann (a t) (b t))
    (y : ∀ t, Y.grassmann (a t) (b t))
    (h : ∀ t, P.Intertwines (x t) (y t)) :
    changeMarks X a b x ◆ₛ P.reindex a ≈ₛ P.reindex b ◆ₛ changeMarks Y a b y := by
  refine (diag_left X.cat _ _ x _).trans ?_
  refine DerivedIso.symm <| (diag_right Y.cat _ _ _ y).trans ?_
  exact derivedIso_mk (X := X.reindex b) (Y := Y.reindex a) P.bimodule
    (fun t => P.mark (b t) ◁ₕ y t) (fun t => x t ▷ₕ P.mark (a t))
    h

def PureMarks (P : MarkedBimodule X Y) : Prop :=
  ∀ s, GrassmannH.IsPure 0 (P.mark s)

lemma DerivedIso.pureMarks (h : P ≈ₛ P') (p : PureMarks P) : PureMarks P' := by
  intro s; rw [← h.iso_mark]; exact (p s).map _

lemma PureMarks.comp (p : PureMarks P) (q : PureMarks Q) : PureMarks (P ◆ₛ Q) :=
  fun s => ((zero_add (0 : Algebra.BigradedComplex.Degree)) ▸ (p s).barPair (q s))

end MarkedBimodule

end DG

namespace BigradedDG.Morita.QuasiFunctor
open DG DG.MarkedBimodule
variable {I J K : Type} {A : IndexedCategory I} {B : IndexedCategory J} {C : IndexedCategory K}
  {f : I → J} {g : J → K}
    (F : QuasiFunctor A B f) {S : Type*} (a : S → I)

def markedBimodule : MarkedBimodule ⟨A.toCategory, a⟩ ⟨B.toCategory, f ∘ a⟩ :=
  ⟨F.bimodule, fun s => F.grassmannMark (a s)⟩

lemma markedBimodule_pureMarks : (F.markedBimodule a).PureMarks :=
  fun _ => F.grassmannMark_plain _

lemma markedBimodule_universalLeft : (F.markedBimodule a).UniversalLeft :=
  fun s _ _ R i => F.grassmannMark_pull R (a s) i

lemma markedBimodule_intertwines {s t} (x : A.grassmannHom (a s) (a t)) :
    (F.markedBimodule a).Intertwines (s := s) (t := t) x (F.grassmannH x) :=
  F.grassmannMark_lift _

lemma compose_markedBimodule (G : QuasiFunctor B C g) :
    (F.compose G).markedBimodule a ≈ₛ F.markedBimodule a ◆ₛ G.markedBimodule (f ∘ a) :=
  derivedIso_mk (X := ⟨A.toCategory, a⟩) (Y := ⟨C.toCategory, g ∘ f ∘ a⟩) (F.bimodule ⊚ G.bimodule)
    (fun s => (F.compose G).grassmannMark (a s)) _ (fun s => F.compose_grassmannMark G (a s))

lemma MarkedIso.markedBimodule {F G : QuasiFunctor A B f} (p : F.MarkedIso G) :
    F.markedBimodule a ≈ₛ G.markedBimodule a := by
  refine derivedIso_of_fiber (X := ⟨A.toCategory, a⟩) (Y := ⟨B.toCategory, f ∘ a⟩) p.eqv.derivedIso
    (fun s => F.grassmannMark (a s)) (fun s => G.grassmannMark (a s)) ?_
  intro s
  change DerivedHom.mapGrassmannH p.eqv.derivedHom (GrassmannH.pure (F.mark (a s))) =
    GrassmannH.pure (G.mark (a s))
  rw [DerivedHom.mapGrassmannH_pure, Zigzag.derivedHom_cohomology, p.mark]

end BigradedDG.Morita.QuasiFunctor

end

end OAI.CategoryTheory

namespace OAI.CategoryTheory.DG

open scoped OAI.CategoryTheory.BigradedDG.Morita

noncomputable section

open _root_.CategoryTheory
universe u v
variable {S : Type u} {T : Type v}
    {X Y Z : PointedDGCat S}
    {I J : Type} {A : BigradedDG.Morita.IndexedCategory I} {B : BigradedDG.Morita.IndexedCategory J}
      {f : I → J}

namespace PointedDGCat

abbrev markedCat (X : PointedDGCat S) := X.cat.marked

@[ext] structure Hom (X Y : PointedDGCat S) where
  map : X.markedCat ⟶ Y.markedCat
  map_mark (s : S) : map.obj (X.mark s) = Y.mark s

instance : Category (PointedDGCat S) where
  Hom := Hom
  id _ := ⟨𝟙 _, fun _ => rfl⟩
  comp a b := ⟨a.map ≫ b.map, fun s => (congrArg b.map.obj (a.map_mark s)).trans (b.map_mark s)⟩
  id_comp a := Hom.ext (Category.id_comp a.map)
  comp_id a := Hom.ext (Category.comp_id a.map)
  assoc a b c := Hom.ext (Category.assoc a.map b.map c.map)

def Hom.reindex (a : X ⟶ Y) (r : T → S) : X.reindex r ⟶ Y.reindex r :=
  ⟨a.map, fun s => a.map_mark (r s)⟩

def strict (g : X.cat ⟶ Y.cat) (h : ∀ s, g.obj (X.mark s) = Y.mark s) : X ⟶ Y :=
  ⟨MarkedDG.strict g, h⟩

def ofQuasiFunctor (X : PointedDGCat S) {f} (F : BigradedDG.Morita.QuasiFunctor X.dg B f) :
    X ⟶ mk B.toCategory (f ∘ X.mark) :=
  ⟨F.markedMap, fun _ => rfl⟩

@[elab_as_elim]
lemma induction {motive : (Y : PointedDGCat S) → (X ⟶ Y) → Prop} (a : X ⟶ Y)
    (lift : ∀ (Z : DG.DGCat) {f} (F : BigradedDG.Morita.QuasiFunctor X.dg
          (BigradedDG.Morita.IndexedCategory.ofCategory Z) f), motive _ (ofQuasiFunctor X F)) :
    motive Y a := by
  obtain ⟨D, y⟩ := Y
  obtain ⟨F, h⟩ := a

  have aux (b : X.markedCat ⟶ D.marked) (y' : S → D.Obj)
      (hb : ∀ s, b.obj (X.mark s) = y' s) : motive (mk D y') ⟨b, hb⟩ := by
    have e : b.obj ∘ X.mark = y' := funext hb
    subst y'
    change motive (mk D (b.obj ∘ X.mark)) ⟨b, fun _ => rfl⟩
    rw [← MarkedDG.rep_marked b]
    exact lift D b.rep
  exact aux F y h

def Hom.markedGraph (a : X ⟶ Y) : MarkedBimodule X Y :=
  ⟨a.map.rep.bimodule, fun s => a.map_mark s ▸ a.map.rep.grassmannMark (X.mark s)⟩

open MarkedBimodule

lemma markedGraph_ofQuasiFunctor (X : PointedDGCat S) {f}
    (F : BigradedDG.Morita.QuasiFunctor X.dg B f) :
    (ofQuasiFunctor X F).markedGraph ≈ₛ F.markedBimodule X.mark := by
  obtain ⟨p⟩ : Nonempty (F.markedMap.rep.MarkedIso F) :=
    MarkedDG.marked_eq.mp (MarkedDG.rep_marked F.markedMap)
  exact p.markedBimodule X.mark

lemma markedGraph_id (X : PointedDGCat S) :
    (𝟙 X : X ⟶ X).markedGraph ≈ₛ id X :=
  markedGraph_ofQuasiFunctor X X.dg.identity

lemma markedGraph_comp (a : X ⟶ Y) (b : Y ⟶ Z) :
    (a ≫ b).markedGraph ≈ₛ a.markedGraph ◆ₛ b.markedGraph := by
  induction a using induction with | lift D F =>
  induction b using induction with | lift E G =>
  exact (markedGraph_ofQuasiFunctor X (F.compose G)).trans <| (F.compose_markedBimodule X.mark G).trans <|
    ((markedGraph_ofQuasiFunctor X F).comp (markedGraph_ofQuasiFunctor _ G)).symm

namespace Hom
open GrassmannH

lemma universalLeft (a : X ⟶ Y) : a.markedGraph.UniversalLeft := by
  induction a using induction with | lift D F =>
  exact (markedGraph_ofQuasiFunctor ..).symm.universalLeft (F.markedBimodule_universalLeft _)

def mapHomology (a : X ⟶ Y) (s t : S) :
    BigradedDG.Morita.CohomologyMap (X.dg.homComplex (X.mark s) (X.mark t))
      (Y.dg.homComplex (Y.mark s) (Y.mark t)) :=
  a.map_mark s ▸ a.map_mark t ▸ a.map.map (i := X.mark s) (j := X.mark t)

variable {s t : S}

def grassmann (a : X ⟶ Y) : X.grassmann s t → Y.grassmann s t :=
  GrassmannH.map (a.mapHomology s t)

lemma intertwines (a : X ⟶ Y) (x : X.grassmann s t) :
    a.markedGraph.Intertwines x (a.grassmann x) := by
  induction a using induction with | lift D F =>
  exact (markedGraph_ofQuasiFunctor ..).symm.intertwines (F.markedBimodule_intertwines X.mark x)

end Hom

open GrassmannH

lemma markedGraph_strict (g : X.cat ⟶ Y.cat) (h : ∀ s, g.obj (X.mark s) = Y.mark s) :
    let sparkG : MarkedBimodule X Y :=
      ⟨(BigradedDG.Morita.toQuasiFunctor (toFun g)).bimodule, fun s => h s ▸
          (BigradedDG.Morita.toQuasiFunctor (toFun g)).grassmannMark (X.mark s)⟩
    (strict g h).markedGraph ≈ₛ sparkG := by
  obtain ⟨D, y⟩ := Y
  have aux (g : X.cat ⟶ D) (y : S → D.Obj) (h : ∀ s, g.obj (X.mark s) = y s) :
      (strict (Y := mk D y) g h).markedGraph ≈ₛ
        ⟨(BigradedDG.Morita.toQuasiFunctor (toFun g)).bimodule, fun s => show (BigradedDG.Morita.toQuasiFunctor (toFun g)).bimodule.grassmannH (X.mark s) (y s) from h s ▸ (BigradedDG.Morita.toQuasiFunctor (toFun g)).grassmannMark (X.mark s)⟩ := by
    have e : g.obj ∘ X.mark = y := funext h
    subst y
    exact markedGraph_ofQuasiFunctor _ (BigradedDG.Morita.toQuasiFunctor (toFun g))
  exact aux g y h

end PointedDGCat

namespace MarkedBimodule

open GrassmannH

def resL (g : X.cat ⟶ Y.cat) (h : ∀ s, g.obj (X.mark s) = Y.mark s)
    (P : MarkedBimodule Y Z) : MarkedBimodule X Z :=
  ⟨P.bimodule.resL (toFun g), fun s =>
    show P.bimodule.grassmannH (g.obj (X.mark s)) (Z.mark s) from (h s).symm ▸ P.mark s⟩

variable (q : BigradedDG.Morita.Bimodule B A)

lemma grassmann_asRestriction {K : Type} {C : BigradedDG.Morita.IndexedCategory K}
    (g : BigradedDG.Morita.DGFunctor C B) (k : K) (i : I)
    (x : q.grassmannH (g.obj k) i) :
    DerivedHom.mapGrassmannH (q.asRestriction g).derivedIso.hom (i := k) x =
      (BigradedDG.Morita.toQuasiFunctor g).grassmannMark k ⋈ₕ x := by
  rw [BigradedDG.Morita.QuasiFunctor.grassmannMark_barPairing]
  refine Grassmann.ext fun r => ?_
  change DerivedHom.fiberH (q.asRestriction g).derivedHom (Grassmann.coeff r x) =
    (BigradedDG.Morita.toQuasiFunctor g).mark k ⋈ Grassmann.coeff r x
  rw [BigradedDG.Morita.Zigzag.derivedHom_cohomology]
  exact q.asRestriction_h g _

private lemma restrictClass_apply {K : Type} {C : BigradedDG.Morita.IndexedCategory K}
    (g : BigradedDG.Morita.DGFunctor C B) (k : K) (i : I)
    (j : J) (h : g.obj k = j) (x : q.grassmannH j i) :
    DerivedHom.mapGrassmannH (q.asRestriction g).derivedIso.hom (i := k) (j := i)
        (show q.grassmannH (g.obj k) i from h.symm ▸ x) =
      (show (BigradedDG.Morita.toQuasiFunctor g).bimodule.grassmannH k j from h ▸
          (BigradedDG.Morita.toQuasiFunctor g).grassmannMark k) ⋈ₕ x := by
  subst j
  exact grassmann_asRestriction q g k i x

lemma resL_eq (g : X.cat ⟶ Y.cat) (h : ∀ s, g.obj (X.mark s) = Y.mark s)
    (P : MarkedBimodule Y Z) : resL g h P ≈ₛ (PointedDGCat.strict g h).markedGraph ◆ₛ P := by
  refine DerivedIso.trans ?_ ((PointedDGCat.markedGraph_strict g h).symm.comp_right P)
  exact derivedIso_of_fiber (X := X) (Y := Z) (P.bimodule.asRestriction (toFun g)).derivedIso
    (fun s => show P.bimodule.grassmannH (g.obj (X.mark s)) (Z.mark s) from (h s).symm ▸ P.mark s)
    (fun s => (show (BigradedDG.Morita.toQuasiFunctor (toFun g)).bimodule.grassmannH (X.mark s) (Y.mark s)
      from h s ▸ (BigradedDG.Morita.toQuasiFunctor (toFun g)).grassmannMark (X.mark s)) ⋈ₕ P.mark s)
    (fun s => restrictClass_apply P.bimodule (toFun g) (X.mark s) (Z.mark s) (Y.mark s) (h s) _)

end MarkedBimodule

end

end OAI.CategoryTheory.DG
