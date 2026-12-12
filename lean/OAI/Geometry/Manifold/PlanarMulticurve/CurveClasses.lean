import OAI.Geometry.ExoticSphere.Pages.PlanarPages
import OAI.Geometry.Manifold.RegularCurves

/-!
Multicurves on punctured planar pages are described by compatible isotopy classes with
multiplicities and geometric intersection numbers.
-/

namespace OAI.Geometry.Manifold.PlanarMulticurve

noncomputable section

set_option backward.isDefEq.respectTransparency false

open Gluing Set Function Filter
open Skein.FramedFamily PlanarIsotopy ExoticSphere.Pages.PlanarCurves Skein.FramedCurve
open scoped _root_.Topology

variable {n : ℕ}

def TwoOrThree (n : ℕ) : Prop := 2 ≤ n ∧ n ≤ 3

def components (γ : Set ℂ) : Set (Set ℂ) :=
  connectedComponentIn γ '' γ

structure Multicurve (n : ℕ) (γ : Set ℂ) : Prop extends CompactCurve ComplexPlane γ where
  mid : ∀ x ∈ γ, InteriorPoint ComplexPlane γ x
  sub : γ ⊆ puncturedPlane n

structure EssentialCurve (n : ℕ) (c : Set ℂ) : Prop where
  smoothJordanCurve : SmoothJordanCurve c
  sub : c ⊆ puncturedPlane n
  inside : (innerRegion c ∩ punctures n).Nonempty

structure EssentialMulticurve (n : ℕ) (γ : Set ℂ) : Prop extends Multicurve n γ where
  essentialCurve : ∀ ⦃c⦄, c ∈ components γ → EssentialCurve n c

abbrev CurveClass := Set (Set ℂ)

def isotopyClass (n : ℕ) (c : Set ℂ) : CurveClass :=
  {d | IsotopicWithin ComplexPlane (puncturedPlane n) c d}

def EssentialClass (n : ℕ) (k : CurveClass) : Prop :=
  ∃ c, EssentialCurve n c ∧ isotopyClass n c = k

def endCircle (i : Option (Fin n)) (d : ℝ) : Set ℂ :=
  range fun θ => collarMap i (θ, d)

def boundaryClass (i : Option (Fin n)) : CurveClass :=
  isotopyClass n (endCircle i 1)

structure NonperipheralClass (n : ℕ) (k : CurveClass) : Prop where
  essentialClass : EssentialClass n k
  notPeripheral : ∀ i : Option (Fin n), k ≠ boundaryClass i

abbrev ClassMultiplicity := CurveClass →₀ ℕ

open Classical in

def curveLabel (n : ℕ) (c : Set ℂ) : ClassMultiplicity :=
  if EssentialCurve n c then Finsupp.single (isotopyClass n c) 1 else 0

def label (n : ℕ) (γ : Set ℂ) : ClassMultiplicity :=
  ∑ᶠ c ∈ components γ, curveLabel n c

structure CompatibleClasses (n : ℕ) (b : ClassMultiplicity) : Prop where
  essentialClass : ∀ ⦃k⦄, k ∈ b.support → EssentialClass n k
  uniq : ∀ ⦃k l⦄, k ∈ b.support → l ∈ b.support → NonperipheralClass n k → NonperipheralClass n l → k = l

open Classical in

def insideParity (γ : Set ℂ) (x : ℂ) : ZMod 2 :=
  ∑ᶠ c ∈ components γ, if x ∈ innerRegion c then 1 else 0

def enclosedPunctures (n : ℕ) (k : CurveClass) : Set ℂ :=
  {x | x ∈ punctures n ∧ ∃ c ∈ k, x ∈ innerRegion c}

open Classical in
def classParity (n : ℕ) (b : ClassMultiplicity) (x : ℂ) : ZMod 2 :=
  b.sum fun k r => if x ∈ enclosedPunctures n k then (r : ZMod 2) else 0

def EvenAtPunctures (n : ℕ) (b : ClassMultiplicity) : Prop :=
  ∀ x ∈ punctures n, classParity n b x = 0

structure AnnularChart (n : ℕ) where
  toFun : Circle × ℝ → ℂ
  sub : ∀ p, toFun p ∈ puncturedPlane n
  inj : Injective toFun
  oriented : Orientation.PreservesOrientation (Orientation.rightFirst Orientation.circleOrientation Orientation.realOrientation) Orientation.complexOrientation toFun

namespace AnnularChart

instance : CoeFun (AnnularChart n) (fun _ => Circle × ℝ → ℂ) := ⟨toFun⟩

variable (B : AnnularChart n)

def levelCircle (r : ℝ) : Set ℂ := range fun θ => B (θ, r)

def circleFamily (D : Set ℝ) : Set ℂ := ⋃ r ∈ D, B.levelCircle r

def curveClass : CurveClass := isotopyClass n (B.levelCircle 0)

/-- Increasing radii head toward exterior. -/
def PointsOutward : Prop := B (1, -1) ∈ innerRegion (B.levelCircle 0)

def Preferred : Prop := B.PointsOutward ↔ B.curveClass ≠ boundaryClass (none : Option (Fin n))

/-- Straight across a belt over radial set R with feet F. -/
def Straight (γ : Set ℂ) (R : Set ℝ) (F : Set Circle) : Prop :=
  ∀ r ∈ R, ∀ θ : Circle, B (θ, r) ∈ γ ↔ θ ∈ F

end AnnularChart

def minIntersections (n : ℕ) (k : CurveClass) (b : ClassMultiplicity) : ℕ :=
  sInf {u | ∃ B : AnnularChart n, ∃ γ R F, B.curveClass = k ∧ EssentialMulticurve n γ ∧ label n γ = b ∧
    R ∈ 𝓝 (0 : ℝ) ∧ B.Straight γ R F ∧ F.Finite ∧ F.ncard = u}

def intersectionNumber (n : ℕ) (a b : ClassMultiplicity) : ℕ :=
  a.sum fun k r => r * minIntersections n k b

variable {ι : Type*}

structure DisjointAnnuli (n : ℕ) (ι : Type*) where
  annularChart : ι → AnnularChart n
  sep : Pairwise (fun i j => Disjoint (range (annularChart i)) (range (annularChart j)))
  essentialClass : ∀ i, EssentialClass n (annularChart i).curveClass
  inj : Injective (fun i => (annularChart i).curveClass)
  preferred : ∀ i, (annularChart i).Preferred

namespace DisjointAnnuli

instance : CoeFun (DisjointAnnuli n ι) (fun _ => ι → AnnularChart n) := ⟨annularChart⟩

variable (C : DisjointAnnuli n ι)

def union (D : ι → Set ℝ) : Set ℂ := ⋃ i, (C i).circleFamily (D i)

def classMultiplicity (r : ι → ℕ) : ClassMultiplicity :=
  ∑ᶠ i, Finsupp.single (C i).curveClass (r i)

end DisjointAnnuli

variable {k l : CurveClass} {a b : ClassMultiplicity} {γ : Set ℂ}

lemma in_support_add :
    k ∈ (a+b).support ↔ k ∈ a.support ∨ k ∈ b.support := by
  simp only [Finsupp.mem_support_iff, Finsupp.add_apply]
  omega

lemma EssentialClass.cases (t : EssentialClass n k) :
    (∃ i : Option (Fin n), k = boundaryClass i) ∨ NonperipheralClass n k := by
  by_cases h : ∃ i : Option (Fin n), k = boundaryClass i
  · exact .inl h
  · exact .inr ⟨t, fun i e => h ⟨i, e⟩⟩

lemma CompatibleClasses.subset (g : CompatibleClasses n b) (s : a.support ⊆ b.support) :
    CompatibleClasses n a :=
  ⟨fun _ h => g.essentialClass (s h), fun _ _ h k => g.uniq (s h) (s k)⟩

lemma CompatibleClasses.mono (g : CompatibleClasses n b) (s : a ≤ b) :
    CompatibleClasses n a := g.subset (Finsupp.support_mono s)

lemma CompatibleClasses.zero (n : ℕ) : CompatibleClasses n 0 := by constructor <;> simp

lemma EssentialClass.compatibleClasses (t : EssentialClass n k) (r : ℕ) :
    CompatibleClasses n (Finsupp.single k r) := by
  have aux {l} (h : l ∈ (Finsupp.single k r).support) : l = k :=
    Finset.mem_singleton.mp (Finsupp.support_single_subset h)
  exact ⟨fun _ h => aux h ▸ t, fun _ _ h k _ _ => (aux h).trans (aux k).symm⟩

lemma CompatibleClasses.add (ga : CompatibleClasses n a) (gb : CompatibleClasses n b)
    (hm : ∀ k ∈ a.support, ∀ l ∈ b.support, NonperipheralClass n k → NonperipheralClass n l → k =
        l) :
    CompatibleClasses n (a+b) := by
  constructor
  · intro k h
    rcases in_support_add.mp h with h|h
    · exact ga.essentialClass h
    · exact gb.essentialClass h
  · intro k l h g f e
    rcases in_support_add.mp h with h|h <;> rcases in_support_add.mp g with g|g
    · exact ga.uniq h g f e
    · exact hm _ h _ g f e
    · exact (hm _ g _ h e f).symm
    · exact gb.uniq h g f e

open Classical in

def nonperipheralPart (n : ℕ) (b : ClassMultiplicity) : ClassMultiplicity :=
  b.filter (NonperipheralClass n)

open Classical in
def peripheralPart (n : ℕ) (b : ClassMultiplicity) : ClassMultiplicity :=
  b.filter (fun k => ¬ NonperipheralClass n k)

open Classical in
lemma nonperipheralPart_apply (n : ℕ) (b : ClassMultiplicity) (k : CurveClass) :
    nonperipheralPart n b k = if NonperipheralClass n k then b k else 0 := by
  rw [nonperipheralPart, Finsupp.filter_apply]

open Classical in
lemma peripheralPart_apply (n : ℕ) (b : ClassMultiplicity) (k : CurveClass) :
    peripheralPart n b k = if NonperipheralClass n k then 0 else b k := by
  simp only [peripheralPart, Finsupp.filter_apply, ite_not]

lemma in_nonperipheralPart :
    k ∈ (nonperipheralPart n b).support ↔ k ∈ b.support ∧ NonperipheralClass n k := by
  simp [nonperipheralPart]

lemma in_peripheralPart :
    k ∈ (peripheralPart n b).support ↔ k ∈ b.support ∧ ¬ NonperipheralClass n k := by
  simp [peripheralPart]

lemma nonperipheralPart_peripheralPart (n : ℕ) (b : ClassMultiplicity) :
    nonperipheralPart n b + peripheralPart n b = b := by
  ext k
  simp only [Finsupp.add_apply, nonperipheralPart_apply, peripheralPart_apply]
  split <;> simp

lemma nonperipheralPart_le (n : ℕ) (b : ClassMultiplicity) : nonperipheralPart n b ≤ b :=
  le_trans le_self_add (nonperipheralPart_peripheralPart n b).le

lemma peripheralPart_le (n : ℕ) (b : ClassMultiplicity) : peripheralPart n b ≤ b :=
  le_trans le_add_self (nonperipheralPart_peripheralPart n b).le

lemma CompatibleClasses.nonperipheralPart_single (g : CompatibleClasses n b)
    (s : k ∈ b.support) (h : NonperipheralClass n k) :
    nonperipheralPart n b = Finsupp.single k (b k) := by
  classical
  ext l
  by_cases e : k = l
  · subst l; simp [nonperipheralPart_apply, h]
  rw [Finsupp.single_eq_of_ne (Ne.symm e)]
  by_contra ne
  obtain ⟨t, u⟩ := in_nonperipheralPart.mp (Finsupp.mem_support_iff.mpr ne)
  exact e (g.uniq s t h u)

lemma CompatibleClasses.peripheralPart_cases (g : CompatibleClasses n b)
    (s : k ∈ (peripheralPart n b).support) :
    ∃ i : Option (Fin n), k = boundaryClass i :=
  ((g.essentialClass (in_peripheralPart.mp s).1).cases).resolve_right (in_peripheralPart.mp s).2

lemma intersectionNumber_single (n : ℕ) (k : CurveClass) (r : ℕ) (b : ClassMultiplicity) :
    intersectionNumber n (Finsupp.single k r) b = r * minIntersections n k b := by
  unfold intersectionNumber; rw [Finsupp.sum_single_index]; simp

lemma intersectionNumber_eq_zero :
    intersectionNumber n a b = 0 ↔ ∀ k ∈ a.support, minIntersections n k b = 0 := by
  unfold intersectionNumber Finsupp.sum
  rw [Finset.sum_eq_zero_iff_of_nonneg (by intros; omega)]
  apply forall₂_congr
  intro k hk
  exact mul_eq_zero.trans (or_iff_right (Finsupp.mem_support_iff.mp hk))

lemma classParity_zero (n : ℕ) (x : ℂ) : classParity n 0 x = 0 := by simp [classParity]

lemma EvenAtPunctures.zero (n : ℕ) : EvenAtPunctures n 0 := fun x _ => classParity_zero _ x

lemma classParity_add (n : ℕ) (a b : ClassMultiplicity) (x : ℂ) :
    classParity n (a+b) x = classParity n a x + classParity n b x := by
  unfold classParity
  apply Finsupp.sum_add_index'
  · simp
  · intro k a b; by_cases hx : x ∈ enclosedPunctures n k <;> simp [hx]

open Classical in
lemma classParity_single (n : ℕ) (k : CurveClass) (r : ℕ) (x : ℂ) :
    classParity n (Finsupp.single k r) x = if x ∈ enclosedPunctures n k then
      (r : ZMod 2) else 0 := by
  unfold classParity; rw [Finsupp.sum_single_index]; simp

lemma classParity_congr (e : ∀ k, a k ≡ b k [MOD 2]) (n : ℕ) (x : ℂ) :
    classParity n a x = classParity n b x := by
  classical
  let s := a.support ∪ b.support
  unfold classParity
  rw [a.sum_of_support_subset (s := s) Finset.subset_union_left _ (by simp),
    b.sum_of_support_subset (s:=s) Finset.subset_union_right _ (by simp)]
  apply Finset.sum_congr rfl
  intro k hk
  rw [(ZMod.natCast_eq_natCast_iff _ _ _).mpr (e k)]

lemma EvenAtPunctures.congr (u : EvenAtPunctures n a) (e : ∀ k, a k ≡ b k [MOD 2]) :
    EvenAtPunctures n b :=
  fun x hx => (classParity_congr e _ _).symm.trans (u x hx)

namespace DisjointAnnuli

variable (C : DisjointAnnuli n ι)

lemma classMultiplicity_eq [Fintype ι] (r : ι → ℕ) :
    C.classMultiplicity r = ∑ i, Finsupp.single (C i).curveClass (r i) := by
  rw [classMultiplicity, finsum_eq_sum_of_fintype]

variable [Finite ι]

lemma at_curveClass (r : ι → ℕ) (i : ι) : C.classMultiplicity r (C i).curveClass = r i := by
  cases nonempty_fintype ι
  rw [classMultiplicity_eq, Finsupp.finsetSum_apply, Finset.sum_eq_single i]
  · exact Finsupp.single_eq_same
  · intro j _ h
    exact Finsupp.single_eq_of_ne fun e => h (C.inj e.symm)
  · simp

lemma at_other (r : ι → ℕ) (h : ∀ i, (C i).curveClass ≠ k) :
    C.classMultiplicity r k = 0 := by
  cases nonempty_fintype ι
  rw [classMultiplicity_eq, Finsupp.finsetSum_apply]
  exact Finset.sum_eq_zero fun i _ => Finsupp.single_eq_of_ne (h i).symm

lemma support_iff {r : ι → ℕ} :
    k ∈ (C.classMultiplicity r).support ↔ ∃ i, (C i).curveClass = k ∧ r i ≠ 0 := by
  rw [Finsupp.mem_support_iff]
  constructor
  · intro ne
    by_cases h : ∃ i, (C i).curveClass = k
    · obtain ⟨i, rfl⟩ := h
      exact ⟨i, rfl, (C.at_curveClass r i) ▸ ne⟩
    · push Not at h
      exact (ne (C.at_other r h)).elim
  · rintro ⟨i, rfl, ne⟩
    rwa [at_curveClass]

lemma classMultiplicity_eq_of (r : ι → ℕ) (v : ∀ i, b (C i).curveClass = r i)
    (s : ∀ k ∈ b.support, ∃ i, (C i).curveClass = k) : C.classMultiplicity r = b := by
  ext k
  by_cases h : ∃ i, (C i).curveClass = k
  · obtain ⟨i, rfl⟩ := h
    rw [at_curveClass, v]
  rw [at_other _ _ (not_exists.mp h)]
  by_contra ne
  exact h (s _ (Finsupp.mem_support_iff.mpr (Ne.symm ne)))

lemma multiplicity_le_iff {r s : ι → ℕ} :
    C.classMultiplicity r ≤ C.classMultiplicity s ↔ ∀ i, r i ≤ s i := by
  constructor
  · intro h i; simpa only [at_curveClass] using h (C i).curveClass
  intro h k
  by_cases t : ∃ i, (C i).curveClass = k
  · obtain ⟨i, rfl⟩ := t
    simpa only [at_curveClass] using h i
  rw [at_other _ _ (not_exists.mp t)]; exact Nat.zero_le _

lemma classMultiplicity_modeq {r s : ι → ℕ} (h : ∀ i, r i ≡ s i [MOD 2]) (k : CurveClass) :
    C.classMultiplicity r k ≡ C.classMultiplicity s k [MOD 2] := by
  by_cases t : ∃ i, (C i).curveClass = k
  · obtain ⟨i, rfl⟩ := t
    simpa only [at_curveClass] using h i
  rw [at_other _ _ (not_exists.mp t), at_other _ _ (not_exists.mp t)]

end DisjointAnnuli

/-! ## Belts as sets -/

namespace AnnularChart

variable (B : AnnularChart n) {r s : ℝ} {D E : Set ℝ}

lemma range_sub : range B ⊆ puncturedPlane n := range_subset_iff.mpr B.sub

lemma levelCircle_sub (r : ℝ) : B.levelCircle r ⊆ range B :=
  range_subset_iff.mpr fun _ => mem_range_self _

lemma levelCircle_iff {θ : Circle} : B (θ, s) ∈ B.levelCircle r ↔ s = r := by
  constructor
  · rintro ⟨t, h⟩
    exact congrArg Prod.snd (B.inj h.symm)
  · rintro rfl; exact ⟨θ, rfl⟩

lemma levelCircle_disjoint (h : r ≠ s) : Disjoint (B.levelCircle r) (B.levelCircle s) := by
  rw [disjoint_left]
  rintro _ ⟨t, rfl⟩ k
  exact h (B.levelCircle_iff.mp k)

lemma mem_circleFamily {x : ℂ} :
    x ∈ B.circleFamily D ↔ ∃ r ∈ D, x ∈ B.levelCircle r := by simp [circleFamily]

lemma circleFamily_iff {θ : Circle} : B (θ, r) ∈ B.circleFamily D ↔ r ∈ D := by
  simp [B.mem_circleFamily, B.levelCircle_iff]

lemma levelCircle_circleFamily (h : r ∈ D) : B.levelCircle r ⊆ B.circleFamily D :=
  fun _ hx => B.mem_circleFamily.mpr ⟨_, h, hx⟩

lemma circleFamily_sub (D : Set ℝ) : B.circleFamily D ⊆ range B :=
  iUnion₂_subset fun _ _ => B.levelCircle_sub _

lemma circleFamily_mono (h : D ⊆ E) : B.circleFamily D ⊆ B.circleFamily E :=
  iUnion₂_subset fun _ hr => B.levelCircle_circleFamily (h hr)

lemma circleFamily_image (D : Set ℝ) :
    B.circleFamily D = B '' (univ ×ˢ D) := by
  ext x; rw [B.mem_circleFamily]
  constructor
  · rintro ⟨r, hr, t, rfl⟩
    exact ⟨_, ⟨mem_univ _, hr⟩, rfl⟩
  · rintro ⟨⟨t, r⟩, ⟨-, hr⟩, rfl⟩
    exact ⟨_, hr, t, rfl⟩

lemma circleFamily_singleton (r : ℝ) : B.circleFamily {r} = B.levelCircle r := by
  simp [circleFamily]

end AnnularChart

namespace DisjointAnnuli

variable (C : DisjointAnnuli n ι) (D : ι → Set ℝ)

lemma circleFamily_union (i : ι) : (C i).circleFamily (D i) ⊆ C.union D :=
  subset_iUnion (fun j => (C j).circleFamily (D j)) i

lemma levelCircle_union {i : ι} {r : ℝ} (h : r ∈ D i) : (C i).levelCircle r ⊆ C.union D :=
  ((C i).levelCircle_circleFamily h).trans (C.circleFamily_union D i)

lemma union_iff {i : ι} {θ : Circle} {r : ℝ} :
    C i (θ, r) ∈ C.union D ↔ r ∈ D i := by
  constructor
  · intro h
    obtain ⟨j, hj⟩ := mem_iUnion.mp h
    by_cases e : i = j
    · subst j; exact (C i).circleFamily_iff.mp hj
    exact (disjoint_left.mp (C.sep e) (mem_range_self _) ((C j).circleFamily_sub _ hj)).elim
  · intro h; exact C.circleFamily_union D i ((C i).circleFamily_iff.mpr h)

def along {ι' : Type*} (f : ι' → ι) (hf : Injective f) : DisjointAnnuli n ι' where
  annularChart := fun i => C (f i)
  sep _ _ h := C.sep (hf.ne h)
  essentialClass _ := C.essentialClass _
  inj := fun _ _ e => hf (C.inj e)
  preferred _ := C.preferred _

end DisjointAnnuli

end

end OAI.Geometry.Manifold.PlanarMulticurve
