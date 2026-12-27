module
public import OAI.NumberTheory.BirchSwinnertonDyer.FiberKernel

/-!
# Homotopy cartesian squares

A commutative square of complexes is homotopy cartesian if the induced
map between the mapping fibers of its horizontal edges is a
quasi-isomorphism. We prove symmetry and pasting.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.OAI.NumberTheory.BirchSwinnertonDyer

namespace CategoryTheory.CommSq
open _root_.CategoryTheory _root_.CategoryTheory.CommSq

open Limits _root_.HomologicalComplex HomologicalComplex _root_.CochainComplex CochainComplex mappingFiber
open scoped ZeroObject

variable {C : Type*} [Category* C] [Abelian C]
  {X Y Z W : CochainComplex C ℤ}
  {f : X ⟶ Y} {g : X ⟶ Z} {i : Y ⟶ W} {j : Z ⟶ W}
  (s : CommSq f g i j)

/-- Map of horizontal fibers. -/
abbrev fiberMap : mappingFiber f ⟶ mappingFiber j :=
  mappingFiber.map f j g i s.w.symm

/-- The square is homotopy cartesian. -/
def HCart : Prop := QuasiIso s.fiberMap


lemma HCart.quasiIso {s : CommSq f g i j} (h : s.HCart) :
    QuasiIso (mappingFiber.map f j g i s.w.symm) := h

/-- Total fiber, taking horizontal fibers first. -/
abbrev totalFiber := mappingFiber s.fiberMap

lemma hCart_iff_acyclic : s.HCart ↔ s.totalFiber.Acyclic :=
  (mappingFiber.acyclic_iff _).symm

/-- Projection to the vertical fiber. -/
abbrev totalFiberPr : s.totalFiber ⟶ mappingFiber g :=
  mappingFiber.map s.fiberMap g (π f) (π j) (map_π ..).symm

namespace FiberSwap

def tail (k l : ℤ) (h : l + 1 = k) :
    s.totalFiber.X k ⟶ (mappingFiber i).X l :=
  liftX i l (l-1) (by omega)
    (fst s.fiberMap k ≫ snd f k l h)
    (-(snd s.fiberMap k l h ≫ snd j l (l-1) (by omega)))

@[reassoc]
lemma tail_fst (k l : ℤ) (h : l + 1 = k) :
    tail s k l h ≫ fst i l = fst s.fiberMap k ≫ snd f k l h :=
  liftX_fst ..

@[reassoc]
lemma tail_snd (k l m : ℤ) (h : l + 1 = k) (h' : m + 1 = l) :
    tail s k l h ≫ snd i l m h' = -(snd s.fiberMap k l h ≫ snd j l m h') := by
  obtain rfl : m = l-1 := by omega
  exact liftX_snd ..

lemma comm (k n l : ℤ) (h : k + 1 = n) (h' : l + 1 = k) :
    s.totalFiberPr.f k ≫ s.flip.fiberMap.f k =
      s.totalFiber.d k n ≫ tail s n k h + tail s k l h' ≫ (mappingFiber i).d l k := by
  let m := l-1
  have hm : m+1=l := by dsimp [m]; omega
  unfold totalFiber totalFiberPr fiberMap
  apply mappingFiber.hom_ext i l h'
  · simp [tail_fst, tail_fst_assoc, d_snd f k n l h h']
  · simp [tail_snd, tail_snd_assoc,
      d_snd_assoc _ k n l h h', d_snd _ l k m h' hm,
      tail_fst_assoc]
    unfold fiberMap
    rw [← add_assoc, sub_add_cancel, sub_add_cancel]

end FiberSwap

/-- Swap the order of taking fibers. -/
def fiberSwap : s.totalFiber ⟶ s.flip.totalFiber :=
  mappingFiber.lift _ s.totalFiberPr (FiberSwap.tail s) (FiberSwap.comm s)

@[reassoc]
lemma fiberSwap_fst (k : ℤ) :
    s.fiberSwap.f k ≫ fst s.flip.fiberMap k = s.totalFiberPr.f k :=
  lift_f_fst ..

@[reassoc]
lemma fiberSwap_snd_fst (k l : ℤ) (h : l + 1 = k) :
    s.fiberSwap.f k ≫ snd s.flip.fiberMap k l h ≫ fst i l =
      fst s.fiberMap k ≫ snd f k l h := by
  rw [fiberSwap, lift_f_snd_assoc, FiberSwap.tail_fst]

@[reassoc]
lemma fiberSwap_snd_snd (k l m : ℤ) (h : l + 1 = k) (h' : m + 1 = l) :
    s.fiberSwap.f k ≫ snd s.flip.fiberMap k l h ≫ snd i l m h' =
      -(snd s.fiberMap k l h ≫ snd j l m h') := by
  rw [fiberSwap, lift_f_snd_assoc, FiberSwap.tail_snd]

@[reassoc]
lemma fiberSwap_fst_fst (k : ℤ) :
    s.fiberSwap.f k ≫ fst s.flip.fiberMap k ≫ fst g k =
      fst s.fiberMap k ≫ fst f k := by
  rw [fiberSwap_fst_assoc, totalFiberPr, map_f_fst, π_f]

@[reassoc]
lemma fiberSwap_fst_snd (k l : ℤ) (h : l + 1 = k) :
    s.fiberSwap.f k ≫ fst s.flip.fiberMap k ≫ snd g k l h =
      snd s.fiberMap k l h ≫ fst j l := by
  rw [fiberSwap_fst_assoc, totalFiberPr, map_f_snd, π_f]

lemma fiberSwap_fiberSwap : s.fiberSwap ≫ s.flip.fiberSwap = 𝟙 _ := by
  ext k
  let l := k-1
  have hl : l+1=k := by dsimp [l]; omega
  apply mappingFiber.hom_ext s.fiberMap l hl
  · apply mappingFiber.hom_ext f l hl
    · simp [fiberSwap_fst_fst]
    · simp [fiberSwap_fst_snd, fiberSwap_snd_fst]
  · apply mappingFiber.hom_ext j (l-1) (by omega)
    · simp [fiberSwap_fst_snd, fiberSwap_snd_fst]
    · simp [fiberSwap_snd_snd]

instance : IsIso s.fiberSwap :=
  ⟨s.flip.fiberSwap, s.fiberSwap_fiberSwap, s.flip.fiberSwap_fiberSwap⟩

lemma hCart_flip_iff : s.flip.HCart ↔ s.HCart := by
  rw [hCart_iff_acyclic, hCart_iff_acyclic]
  exact forall_congr' fun k => (exactAt_iff_of_quasiIsoAt s.fiberSwap k).symm

lemma HCart.flip {s : CommSq f g i j} (h : s.HCart) : s.flip.HCart :=
  s.hCart_flip_iff.mpr h

lemma hCart_of_vert (hg : QuasiIso g) (hi : QuasiIso i) : s.HCart :=
  quasiIso_map ..

lemma hCart_of_horiz (hf : QuasiIso f) (hj : QuasiIso j) : s.HCart :=
  (s.flip.hCart_of_vert hf hj).flip

lemma HCart.vert_iff {s : CommSq f g i j} (h : s.HCart) :
    QuasiIso g ↔ QuasiIso i :=
  ⟨quasiIso_right f j g i s.w.symm h, quasiIso_left f j g i s.w.symm h⟩

lemma HCart.horiz_iff {s : CommSq f g i j} (h : s.HCart) :
    QuasiIso f ↔ QuasiIso j :=
  h.flip.vert_iff

section
variable {Z' W' : CochainComplex C ℤ}
  {g' : Z ⟶ Z'} {i' : W ⟶ W'} {j' : Z' ⟶ W'} (t : CommSq j g' i' j')

lemma fiberMap_vert_comp :
    (s.vert_comp t).fiberMap = s.fiberMap ≫ t.fiberMap :=
  mappingFiber.map_comp f j g i s.w.symm j' g' i' t.w.symm

lemma hCart_vert_comp_iff_of_top (hs : s.HCart) :
    (s.vert_comp t).HCart ↔ t.HCart := by
  unfold HCart at *
  rw [fiberMap_vert_comp]
  exact quasiIso_iff_comp_left _ _

lemma hCart_vert_comp_iff_of_bot (ht : t.HCart) :
    (s.vert_comp t).HCart ↔ s.HCart := by
  unfold HCart at *
  rw [fiberMap_vert_comp]
  exact quasiIso_iff_comp_right _ _

lemma HCart.vert_comp {s : CommSq f g i j} {t : CommSq j g' i' j'}
    (hs : s.HCart) (ht : t.HCart) : (s.vert_comp t).HCart :=
  (s.hCart_vert_comp_iff_of_top t hs).mpr ht

end

section
variable {Y' W' : CochainComplex C ℤ}
  {f' : Y ⟶ Y'} {i' : Y' ⟶ W'} {j' : W ⟶ W'} (t : CommSq f' i i' j')

lemma hCart_horiz_comp_iff_of_left (hs : s.HCart) :
    (s.horiz_comp t).HCart ↔ t.HCart := by
  rw [← hCart_flip_iff (s.horiz_comp t), ← hCart_flip_iff t]
  exact s.flip.hCart_vert_comp_iff_of_top t.flip hs.flip

lemma hCart_horiz_comp_iff_of_right (ht : t.HCart) :
    (s.horiz_comp t).HCart ↔ s.HCart := by
  rw [← hCart_flip_iff (s.horiz_comp t), ← hCart_flip_iff s]
  exact s.flip.hCart_vert_comp_iff_of_bot t.flip ht.flip

lemma HCart.horiz_comp {s : CommSq f g i j} {t : CommSq f' i i' j'}
    (hs : s.HCart) (ht : t.HCart) : (s.horiz_comp t).HCart :=
  (s.hCart_horiz_comp_iff_of_left t hs).mpr ht

end

lemma hCart_iff_kernel {K L : CochainComplex C ℤ} (u : K ⟶ L)
    {a : K ⟶ X} {b : L ⟶ Z}
    (ha : IsSES a f) (hb : IsSES b j) (hu : u ≫ b = a ≫ g) :
    s.HCart ↔ QuasiIso u := by
  have := quasiIso_kernelMap a f ha
  have := quasiIso_kernelMap b j hb
  rw [HCart, fiberMap, ← quasiIso_iff_comp_left (kernelMap a f ha.zero),
    ← kernelMap_natural a f ha.zero b j hb.zero u g i hu,
    quasiIso_iff_comp_right]

lemma hCart_iff_cokernel {K L : CochainComplex C ℤ} (u : K ⟶ L)
    {a : Y ⟶ K} {b : W ⟶ L}
    (ha : IsSES f a) (hb : IsSES j b) (hu : i ≫ b = a ≫ u) :
    s.HCart ↔ QuasiIso u := by
  have := quasiIso_cokernelMap f a ha
  have := quasiIso_cokernelMap j b hb
  rw [HCart, fiberMap, ← quasiIso_iff_comp_right _ (cokernelMap j b hb.zero),
    cokernelMap_natural f a ha.zero j b hb.zero g i u _ hu,
    quasiIso_iff_comp_left, quasiIso_loopMap_iff]

lemma hCart_kernelSq_iff (h : g ≫ j = 0) :
    (show CommSq (0 : X ⟶ 0) g 0 j from ⟨by simp [h]⟩).HCart ↔
      QuasiIso (kernelMap g j h) := by
  rw [HCart, fiberMap, map_from_zero_target g j h, quasiIso_iff_comp_left]

include s in
/-- Adding a common summand on the right. -/
lemma addRight {A : CochainComplex C ℤ} (k : Z ⟶ A) :
    CommSq (biprod.lift (g ≫ k) f) g (biprod.map (𝟙 A) i) (biprod.lift k j) := by
  constructor
  apply biprod.hom_ext <;> simp [s.w]

lemma hCart_addRight_iff {A : CochainComplex C ℤ} (k : Z ⟶ A) :
    (s.addRight k).HCart ↔ s.HCart := by
  have t : CommSq biprod.snd (biprod.map (𝟙 A) i) i biprod.snd :=
    ⟨(biprod.map_snd _ _).symm⟩
  have ht : t.HCart :=
    (t.hCart_iff_kernel (𝟙 A) (.biprod_inl ..) (.biprod_inl ..)
      (by simp)).mpr inferInstance
  rw [← (s.addRight k).hCart_horiz_comp_iff_of_right t ht]
  simp only [biprod.lift_snd]

lemma HCart.addRight {s : CommSq f g i j} (hs : s.HCart)
    {A : CochainComplex C ℤ} (k : Z ⟶ A) :
    (s.addRight k).HCart :=
  (s.hCart_addRight_iff k).mpr hs

include s in
lemma mayer_zero : biprod.lift f g ≫ biprod.desc i (-j) = 0 := by
  simp [biprod.lift_desc, s.w]

private lemma mayer_split (i : Y ⟶ W) :
    IsSES (biprod.lift (𝟙 Y) i) (biprod.desc i (-𝟙 W)) := by
  apply IsSES.of_split biprod.fst (-biprod.inr)
  · simp [biprod.lift_desc]
  · simp
  · simp
  · apply biprod.hom_ext
    · simp
    · apply biprod.hom_ext' <;> simp

/-- Mayer–Vietoris criterion for homotopy-cartesianness. -/
lemma hCart_iff_mayer :
    s.HCart ↔ QuasiIso (kernelMap (biprod.lift f g) (biprod.desc i (-j)) s.mayer_zero) := by
  have t : CommSq (0 : Y ⟶ 0) (biprod.lift (𝟙 Y) i) 0 (biprod.desc i (-𝟙 W)) :=
    ⟨by rw [(mayer_split i).zero, zero_comp]⟩
  have ht : t.HCart :=
    (hCart_kernelSq_iff (mayer_split i).zero).mpr (quasiIso_kernelMap _ _ (mayer_split i))
  have he : biprod.map (𝟙 Y) j ≫ biprod.desc i (-𝟙 W) =
      biprod.desc i (-j) := by
    apply biprod.hom_ext' <;> simp
  rw [← hCart_flip_iff, ← s.flip.hCart_addRight_iff (𝟙 Y), ← hCart_flip_iff,
    ← (s.flip.addRight (𝟙 Y)).flip.hCart_horiz_comp_iff_of_right t ht,
    ← hCart_kernelSq_iff s.mayer_zero]
  simp only [comp_zero, Category.comp_id, he]

lemma hCart_of_ses
    (h : IsSES (biprod.lift f g) (biprod.desc i (-j))) :
    s.HCart :=
  s.hCart_iff_mayer.mpr (quasiIso_kernelMap _ _ h)

end CategoryTheory.CommSq

/-!
## Cubes and homotopy cartesian squares

The square of fibers induced by a map of homotopy cartesian squares
is homotopy cartesian.
-/

namespace CategoryTheory.CommSq
open _root_.CategoryTheory _root_.CategoryTheory.CommSq

open Limits _root_.HomologicalComplex HomologicalComplex _root_.CochainComplex CochainComplex mappingFiber

variable {C : Type*} [Category* C] [Abelian C]
  {X Y Z W X' Y' Z' W' : CochainComplex C ℤ}
  {f : X ⟶ Y} {g : X ⟶ Z} {i : Y ⟶ W} {j : Z ⟶ W}
  {f' : X' ⟶ Y'} {g' : X' ⟶ Z'} {i' : Y' ⟶ W'} {j' : Z' ⟶ W'}
  (s : CommSq f g i j) (t : CommSq f' g' i' j')
  {a : X ⟶ X'} {b : Y ⟶ Y'} {c : Z ⟶ Z'} {d : W ⟶ W'}
  (sf : CommSq f a b f') (sg : CommSq g a c g')
  (si : CommSq i b d i') (sj : CommSq j c d j')

include s t in
/-- The square of fibers induced by a map of squares from `s` to `t`. -/
lemma fiberSquare :
    CommSq sf.flip.fiberMap sg.flip.fiberMap si.flip.fiberMap sj.flip.fiberMap := by
  constructor
  simp only [fiberMap, ← mappingFiber.map_comp, s.w, t.w]

include sg si in
lemma totalSquare :
    CommSq s.fiberMap sf.fiberMap sj.fiberMap t.fiberMap :=
  fiberSquare sg si s.flip sf.flip sj.flip t.flip

/-- Naturality of swapping total fibers. -/
lemma fiberSwap_natural :
    (totalSquare s t sf sg si sj).fiberMap ≫ t.fiberSwap =
      s.fiberSwap ≫ (totalSquare s.flip t.flip sg sf sj si).fiberMap := by
  ext k
  let l := k-1
  have hl : l+1=k := by dsimp [l]; omega
  apply mappingFiber.hom_ext t.flip.fiberMap l hl
  · apply mappingFiber.hom_ext g' l hl <;>
      simp [fiberMap, fiberSwap_fst_fst, fiberSwap_fst_snd,
        fiberSwap_fst_fst_assoc, fiberSwap_fst_snd_assoc]
  · apply mappingFiber.hom_ext i' (l-1) (by omega) <;>
      simp [fiberMap, fiberSwap_snd_fst, fiberSwap_snd_snd,
        fiberSwap_snd_fst_assoc, fiberSwap_snd_snd_assoc]

lemma hCart_fiberSquare_iff_totalSquare :
    (fiberSquare s t sf sg si sj).HCart ↔
      (totalSquare s t sf sg si sj).HCart := by
  have w : (fiberSquare s t sf sg si sj).fiberMap ≫ sj.flip.fiberSwap =
      sf.flip.fiberSwap ≫ (totalSquare s t sf sg si sj).flip.fiberMap :=
    fiberSwap_natural sf.flip sj.flip sg.flip s t si.flip
  rw [← hCart_flip_iff (totalSquare s t sf sg si sj), HCart, HCart,
    ← quasiIso_iff_comp_right (fiberSquare s t sf sg si sj).fiberMap sj.flip.fiberSwap,
    w, quasiIso_iff_comp_left]

lemma hCart_fiberSquare (hs : s.HCart) (ht : t.HCart) :
    (fiberSquare s t sf sg si sj).HCart :=
  (hCart_fiberSquare_iff_totalSquare s t sf sg si sj).mpr
    ((totalSquare s t sf sg si sj).hCart_of_horiz hs ht)

lemma hCart_iff_of_fiberSquare
    (h : (fiberSquare s t sf sg si sj).HCart) :
    s.HCart ↔ t.HCart :=
  ((hCart_fiberSquare_iff_totalSquare s t sf sg si sj).mp h).horiz_iff

include sf sg si sj in
lemma hCart_iff_of_quasiIso (ha : QuasiIso a) (hb : QuasiIso b)
    (hc : QuasiIso c) (hd : QuasiIso d) :
    s.HCart ↔ t.HCart :=
  ((totalSquare s t sf sg si sj).hCart_of_vert
    (sf.hCart_of_vert ha hb) (sj.hCart_of_vert hc hd)).horiz_iff

end CategoryTheory.CommSq

end OAI.NumberTheory.BirchSwinnertonDyer
