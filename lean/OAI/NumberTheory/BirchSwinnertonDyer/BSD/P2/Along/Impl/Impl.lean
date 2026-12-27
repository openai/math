module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Along.Compare
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Synthetic.Frame
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Sound
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.ZeroCart
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.SlotCore
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.SlotStat.Agrees.Formulas
import OAI.NumberTheory.BirchSwinnertonDyer.CategoryTheory.Subobject.Functor

/-!
# Diagonal estimates from the synthetic complexes
-/

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Along

open Filter Topology
open scoped Classical

namespace Impl

open _root_.CategoryTheory CategoryTheory Limits SharedCat Synthetic
attribute [local instance 2000] Preorder.smallCategory
attribute [local instance] Abelian.hasFiniteBiproducts

section

variable {C : Type*} [Category* C] [Abelian C]
  {R : ChDiagram (Divisor Bool) (Ind C)}
  {T : TubeSeq} {n : ℕ} {r : ℝ}

abbrev axes := Equiv.refl Bool
abbrev rect := pairRect axes
abbrev cut (T : TubeSeq) (n : ℕ) : Cut Seam := ⟨_,T.edge_nonneg n⟩
abbrev strip (T : TubeSeq) (n : ℕ) := pairCut axes (cut T n)

lemma oriented (t : Efficient T) (n) (i : Bool) :
    strip T n = seamCut i (!i) (cut T n) := by
  cases i
  · rfl
  · rw [← seamCut_rev, show revCut (cut T n) = cut T n from Subtype.ext (t.self n)]
    rfl

lemma rose (A : Pole × Pole) (i) (X : Cut Pole) :
    rect.obj A + (unaryCut i X).val = rect.obj (A + rise i X.val) := by
  apply Twist.ext
  · funext j; cases i <;> cases j <;>
      simp [rect, axes, rise, pairP]
  · simp [rect]

abbrev band (R : ChDiagram (Divisor Bool) (Ind C)) (T : TubeSeq) (n : ℕ) :=
  H0 (KSlot R [strip T n])

variable [Length C] {W : PairSheet C}

lemma mono (t : Efficient T) (s : Stat R r) (n)
    {A D : Pole × Pole} (h : A ≤ D) :
    Mono ((band R T n).map (homOfLE (pairRect_mono axes h))) := by
  have each (i) (X : Cut Pole) : CutMono (band R T n) (unaryCut i X) := by
    apply SlotNonneg.cutMono_cons
    apply SlotNonneg.perm _ (.swap ..)
    apply (s.frame.contact _).ge
    rw [oriented t n i]
    exact .seam (by cases i <;> decide) _ _
  let x : Cut Pole := ⟨_,sub_nonneg.mpr h.1⟩
  let y : Cut Pole := ⟨_,sub_nonneg.mpr h.2⟩
  apply ((each false x).add (each true y)).at'
  change rect.obj A + ((unaryCut false x).val + (unaryCut true y).val) = rect.obj D
  rw [← add_assoc, rose, rose]
  congr 1
  ext1 <;> simp [x,y,rise]

omit [Length C] in
lemma image {A B : Pole × Pole} (h : A ≤ B) (i) (X : Cut Pole)
    (e : A + rise i X.val = B) :
    imageSubobject ((rect ⋙ band R T n).map (homOfLE h)) =
      incImage (band R T n) (rect.obj B) (unaryCut i X) := by
  rw [incImage_eq, Functor.comp_map]
  suffices ∀ {d} (f : d ⟶ rect.obj B), d + (unaryCut i X).val = rect.obj B →
      imageSubobject ((band R T n).map f) = imageSubobject
        ((band R T n).map (backStep (rect.obj B) (unaryCut i X))) from
    this _ (by rw [rose,e])
  intro d f eq
  have := eq_sub_of_add_eq eq
  subst d; rfl

lemma rise_nonneg (i) {X : Pole} (h : 0 ≤ X) : 0 ≤ rise i X := by
  cases i
  · exact ⟨h,le_rfl⟩
  · exact ⟨le_rfl,h⟩

lemma move (t : Efficient T) (s : Stat R r) (n) (D : Pole × Pole) (i)
    (X Y : Pole) (hx : 0 ≤ X) (hy : 0 ≤ Y)
    (g : (T.edge n).Side X Y ∨ (X.IsPin ∧ Guards (.ofSeam (T.edge n)) (.ofX X) Y)) :
    Inc (rect ⋙ band R T n) (D + rise i X) (D + rise (!i) Y) := by
  refine ⟨_, le_add_of_nonneg_right (rise_nonneg (!i) hy),
    add_le_add_left (le_add_of_nonneg_right (rise_nonneg i hx)) _, ?_⟩
  rw [image _ (!i) ⟨Y,hy⟩ rfl, image _ i ⟨X,hx⟩ (add_right_comm ..)]
  apply IsGuard.image_cons
  apply IsGuard.perm _ (.swap ..)
  apply s.frame.guard
  rw [oriented t n i]
  have ne : i ≠ (!i) := by cases i <;> decide
  rcases g with h|h
  · exact .side ne (T.edge_compact n) ((Seam.side_pole ..).mpr ⟨hx,hy,h⟩)
  · exact .costPin ne ((Seam.costPin_pole ..).mpr ⟨hx,h⟩)

lemma width (t : Efficient T) (n) (i) : (strip T n).val.width i = T.z n := by
  rw [oriented t n i]
  cases i <;> simp [cut,Seam.mass_eq,t.mu]

lemma sections (t : Efficient T) (s : Stat R r) (n)
    (D : Pole × Pole) (h : T.z n ≤ D.1.width) (k : T.z n ≤ D.2.width) :
    ∃ Z : C, Nonempty (Ind.yoneda.obj Z ≅ (band R T n).obj (rect.obj D)) ∧
      len Z = r * (T.z n * (D.1.width + D.2.width - T.z n) + (T.edge n).energy) := by
  have hD : ∀ i, T.z n ≤ (rect.obj D).width i := by
    simp [rect,pairP,axes,h,k]
  obtain ⟨Z,⟨e⟩⟩ := s.worksOn [strip T n] (rect.obj D) 0
  refine ⟨Z,⟨e⟩,?_⟩
  have hab (i : ℤ) (hi : i ≠ 0) :
      ((indLen C).slotStat R).betti [strip T n] (rect.obj D) i = 0 := by
    rcases lt_or_gt_of_ne hi with hi'|hi'
    · have one : OneCut (strip T n) := .seam (by decide) _
      have := (s.frame.single one).ge (rect.obj D)
      exact (indLen C).zero (CochainComplex.isZero_of_isGE _ 0 i)
    apply s.agrees.isLES.cons_eq_zero
    · apply s.agrees.upper (Finset.subset_univ {false})
      · simpa [Seam.mass_eq,t.mu] using hD false
      · simp; omega
    · exact (s.agrees.at_null_univ (.rectangle _) (fun i =>
        (T.z_pos n).le.trans (hD i))).betti_ne hi
  have eq := SlotStat.euler_concentrated hab
  rw [s.agrees.isLES.euler_cons,zpow_zero,one_mul] at eq
  have leq : ((indLen C).slotStat R).betti [strip T n] (rect.obj D) 0 = len Z :=
    LocalLen.essential_len_eq _ _ e
  have ag := s.agrees
  rw [show Finset.univ = ({false,true} : Finset Bool) by decide] at ag
  rw [← leq, ← eq, ag.rr_pair (by decide), ag.rr_pair (by decide)]
  simp only [Twist.width_sub, Pi.sub_apply, width t]
  simp [strip, pairCut,cut,rect,axes,pairP]
  rw [show rrEnergy (-T.edge n) = _ from Profile.energy_neg _]
  ring

variable [Length.Complete C]

def comparison (t : Efficient T) (s : Stat R r) {K : PairChart W R axes}
    (hK : K.Realizes) (n) :
    Comparison Ind.yoneda W T r n :=
  let h := (HCuts.single R (strip T n)).some
  { S := rect ⋙ band R T n
    mono := mono t s n
    sections := sections t s n
    move := move t s n
    φ D := (K.atPair D).hom ≫ (h.π 0).app _
    nat {_ _} e := by
      rw [K.atPair_naturality_assoc, Category.assoc]
      exact congrArg (_ ≫ ·) ((h.π 0).naturality _)
    ker D := by
      rw [Subobject.kernel_comp, Subobject.pull_iso]
      exact (congrArg (Subobject.push (K.atPair D).inv) (h.img 0 (rect.obj D))).trans (by
        erw [incImage_eq, ← Subobject.image_comp]
        exact hK.image D (cut T n) (T.edge_compact n)) }

end

public theorem exists_tubeSeq : ∃ T : TubeSeq, T.Samples ∧
    ∀ {C : Type*} [Category* C] [Abelian C] [Length C] [Length.Complete C]
      [MonoidalCategory C] [SymmetricCategory C] [TensorExact C] [Length.Multiplicative C]
      (W : Wire C) {f : ℝ}, 0 < f → W.HasLengths f → W.square.IsSharp (f^2) →
      T.Glued W.square (f^2) := by
  obtain ⟨T,a,t⟩ := efficient_tube
  refine ⟨T,a,?_⟩
  intro C _ _ _ _ _ _ _ _ W f hf hlen hs
  obtain ⟨S⟩ := exists_system hf hlen hs Bool
  have s : Stat S.R (f^2) := by simpa using S.stat
  exact Comparison.glued t hs.lengths (pow_pos hf _) (comparison t s (S.realizes axes hs))

end Impl

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Along
