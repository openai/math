import OAI.CategoryTheory.DG.Height
import OAI.Geometry.ExoticSphere.Annulus.DigonRigidity

/-!
Set up degree bounds on the endpoint modules and interior factors of a two-sided bar.
-/

namespace OAI.Geometry.ExoticSphere

noncomputable section

set_option backward.isDefEq.respectTransparency false
namespace Annulus.ParallelCores.PlanarLines
open Function OAI.Algebra.BigradedComplex OAI.CategoryTheory.BigradedDG

/-- Property tested on a map in cohomology. -/
structure BarComparison {X Y : Cochain} (f : Morita.CohomologyMap X Y) : Prop where
  bounded : ∀ {d} {x : Morita.Cohomology Y}, Morita.Homogeneous d x → x ≠ 0 → d.1 ≤ 0 ∧ 0 ≤ totalDegree d
  gap : Morita.ConeBound 1 f

theorem BarComparison.transport {X Y X' Y' : Cochain}
    {f : Morita.CohomologyMap X Y} (h : BarComparison f) (f' : Morita.CohomologyMap X' Y')
    (i : Morita.CohomologyMap X X') (j : Morita.CohomologyMap Y Y') (hi : Bijective i)
      (hj : Bijective j)
    (sq : ∀ x, f' (i x) = j (f x)) :
    BarComparison f' where
  bounded := by
    intro d y
    obtain ⟨y, rfl⟩ := hj.surjective y
    intro g nz
    apply h.bounded (j.reflects_degree hj.1 g)
    rintro rfl
    exact nz (map_zero _)
  gap := by
    refine ((Morita.ConeBound.of_bij (i.inv_bijective hi)).comp h.gap).post
      (Morita.ConeBound.of_bij hj) ?_
    simp [← sq]

theorem barComparison_iff {X Y X' Y' : Cochain}
    (f : Morita.CohomologyMap X Y) (f' : Morita.CohomologyMap X' Y')
    (i : Morita.CohomologyMap X X') (j : Morita.CohomologyMap Y Y') (hi : Bijective i)
      (hj : Bijective j)
    (sq : ∀ x, f' (i x) = j (f x)) :
    BarComparison f ↔ BarComparison f' := by
  refine ⟨fun h => h.transport _ _ _ hi hj sq, fun h =>
    h.transport _ _ _ (i.inv_bijective hi) (j.inv_bijective hj) ?_⟩
  intro x
  apply hj.injective
  simp [← sq]

theorem barComparison_quasi {X Y X' Y' : Cochain}
    (f : Hom X Y) (f' : Hom X' Y')
    (i : Hom X X') (j : Hom Y Y') (hi : i.QuasiIso) (hj : j.QuasiIso)
    (sq : ∀ x, f' (i x) = j (f x)) :
    BarComparison (Morita.CohomologyMap.ofMap f) ↔ BarComparison
      (Morita.CohomologyMap.ofMap f') := by
  refine barComparison_iff _ _ (.ofMap i) (.ofMap j)
    (mapH_bijective i hi) (mapH_bijective j hj) ?_
  intro x
  obtain ⟨x, c, rfl⟩ := X.surj x
  exact Y'.cl_congr (sq x)

abbrev degree (q : ℤ) : Degree := (0, q)

/-- A chain supported at h=0. -/
def DiscreteChain (X : Cochain) : Prop :=
  ∀ {d} {x}, x ∈ X.G d → x ≠ 0 → d.1 = 0

structure DiscreteBar (M : BarData) : Prop where
  cyl (a b) : DiscreteChain (M.D.homComplex a b)
  rhs (a) : DiscreteChain (M.R.C a)
  lhs (a) : DiscreteChain (M.L.C a)

def NonzeroInDegree (X : Cochain) (q : ℤ) (x : X) : Prop :=
  x ∈ X.G (degree q) ∧ x ≠ 0

def LowerBound (X : Cochain) (q : ℤ) : Prop :=
  ∀ {p x}, NonzeroInDegree X p x → q ≤ p

def HasDegree (X : Cochain) (q : ℤ) : Prop :=
  ∃ x, NonzeroInDegree X q x

def DimensionAtMostOne (X : Cochain) (q : ℤ) : Prop :=
  ∀ {x y : X}, NonzeroInDegree X q x → y ∈ X.G (degree q) → ∃ c : ℂ, y = c • x

def ProductNonzero {X Y Z : Cochain} (f : CategoryTheory.BigradedDG.Pairing X Y Z) (p q : ℤ) :
    Prop :=
  ∀ {x y}, NonzeroInDegree X p x → NonzeroInDegree Y q y → f.e x y ≠ 0

/-- Letter normalization data target. -/
structure BarBounds (M : BarData) (S : M.Obj → Prop) extends DiscreteBar M where
  id (a) : M.D.homComplex a a
  graded (a) : id a ∈ (M.D.homComplex a a).G (degree 0)
  after {a b} (x) : (M.D.comp a b b).e (id b) x = x
  acts {a} (x) : (M.L.act a a).e (id a) x = x
  before {a b} (x) : (M.D.comp a a b).e x (id a) = x
  ends {a} (x) : (M.R.act a a).e x (id a) = x
  r : ℤ
  l : ℤ
  sum_nonneg : 0 ≤ r+l
  lowerBoundC (a b) : LowerBound (M.D.homComplex a b) 0
  lowerBoundR (a) : LowerBound (M.R.C a) r
  lowerBoundL (a) : LowerBound (M.L.C a) l
  diag {a b} : HasDegree (M.D.homComplex a b) 0 → a = b
  scalar (a) : DimensionAtMostOne (M.D.homComplex a a) 0
  thinC (a b) : DimensionAtMostOne (M.D.homComplex a b) 1
  thinR (a) : DimensionAtMostOne (M.R.C a) r
  thinL (a) : DimensionAtMostOne (M.L.C a) l
  holdC (a b c) : ProductNonzero (M.D.comp a b c) 1 1
  holdR (a b) : ProductNonzero (M.R.act a b) r 1
  holdL (a b) : ProductNonzero (M.L.act a b) 1 l
  pairingRigidity : r+l = 0 → PairingRigidity S (fun b a => HasDegree (M.D.homComplex a b) 1)
    (fun s a => if s then HasDegree (M.L.C a) l else HasDegree (M.R.C a) r)

/-! ## Bar restriction and factoring -/

def sub (M : BarData) (S : M.Obj → Prop) : BarData where
  D := {
    Obj := Subtype S
    homComplex a b := M.D.homComplex a b
    comp a b c := M.D.comp a b c
    assoc' := M.D.assoc'
  }
  L := {
    C a := M.L.C a
    act a b := M.L.act a b
    assoc' := M.L.assoc'
  }
  R := {
    C a := M.R.C a
    act a b := M.R.act a b
    assoc' := M.R.assoc'
  }

def incl (M : BarData) (S : M.Obj → Prop) : BarMap (sub M S) M where
  obj := Subtype.val
  homComplex a b := (M.D.homComplex a.val b.val).id
  rhs a := (M.R.C a.val).id
  lhs a := (M.L.C a.val).id
  comp _ _ := rfl
  right_natural _ _ := rfl
  left_natural _ _ := rfl

def InclusionBound (M : BarData) (S : M.Obj → Prop) : Prop :=
  BarComparison (Morita.CohomologyMap.ofMap (incl M S).onBar)

variable {M N : BarData}

structure FullRestriction (F : BarMap M N) (S : N.Obj → Prop) : Prop where
  inj : Injective F.obj
  image (b) : S b ↔ ∃ a, F.obj a = b
  cyl (a b) : (F.homComplex a b).QuasiIso
  rhs (a) : (F.rhs a).QuasiIso
  lhs (a) : (F.lhs a).QuasiIso

def factor (F : BarMap M N) (S : N.Obj → Prop)
    (h : ∀ a, S (F.obj a)) : BarMap M (sub N S) where
  obj a := ⟨F.obj a, h a⟩
  homComplex := F.homComplex
  rhs := F.rhs
  lhs := F.lhs
  comp := F.comp
  right_natural := F.right_natural
  left_natural := F.left_natural

lemma fullRestriction_iff {F : BarMap M N} {S} (q : FullRestriction F S) :
    BarComparison (Morita.CohomologyMap.ofMap F.onBar) ↔ InclusionBound N S := by
  let i := factor F S (fun a => (q.image _).2 ⟨a, rfl⟩)
  have b : Bijective i.obj := by
    constructor
    · exact fun _ _ h => q.inj (congrArg Subtype.val h)
    · rintro ⟨b, h⟩
      obtain ⟨a, rfl⟩ := (q.image _).1 h
      exact ⟨a, rfl⟩
  refine barComparison_iff _ _ (.ofMap i.onBar) (.id _) (mapH_bijective _
    (i.quasi ⟨b, q.cyl, q.rhs, q.lhs⟩)) bijective_id ?_
  have e : F.onBar = (incl N S).onBar.comp i.onBar := i.compose_onBar (incl N S)
  intro x
  obtain ⟨x, h, rfl⟩ := M.bar.surj x
  rw [e]
  rfl

lemma lift_iff (F : BarMap M N) (q : F.Quasi) (S : N.Obj → Prop) :
    InclusionBound M (S ∘ F.obj) ↔ InclusionBound N S := by
  let j := incl M (S ∘ F.obj)
  have h : FullRestriction (j.compose F) S := {
    inj := q.obj.1.comp Subtype.val_injective
    image b := by
      constructor
      · obtain ⟨a, rfl⟩ := q.obj.surjective b
        intro h
        exact ⟨⟨a, h⟩, rfl⟩
      · rintro ⟨a, rfl⟩
        exact a.property
    cyl a b := q.homComplex a.val b.val
    rhs a := q.r a.val
    lhs a := q.l a.val
  }
  rw [← fullRestriction_iff h, j.compose_onBar]
  refine barComparison_iff (.ofMap j.onBar) _ (.id _) (.ofMap F.onBar) bijective_id
    (mapH_bijective _ (F.quasi q)) ?_
  intro x
  obtain ⟨x, _, rfl⟩ := (sub M (S ∘ F.obj)).bar.surj x
  rfl

/-! ## Passage to the discrete bar -/

variable {X Y Z A B C : Cochain}

private lemma pair_assoc
    (l : CategoryTheory.BigradedDG.Pairing X Y A) (r : CategoryTheory.BigradedDG.Pairing Y Z B)
    (s : CategoryTheory.BigradedDG.Pairing X B C) (t : CategoryTheory.BigradedDG.Pairing A Z C)
    (h : ∀ x y z, s.e x (r.e y z) = t.e (l.e x y) z)
    (x y z) :
    s.H.e x (r.H.e y z) = t.H.e (l.H.e x y) z := by
  obtain ⟨x, _, rfl⟩ := X.surj x
  obtain ⟨y, _, rfl⟩ := Y.surj y
  obtain ⟨z, _, rfl⟩ := Z.surj z
  exact C.cl_congr (h x y z)

def homologyBar (M : BarData) : BarData where
  D := {
    Obj := M.Obj
    homComplex a b := (M.D.homComplex a b).coh
    comp a b c := (M.D.comp a b c).H
    assoc' := pair_assoc _ _ _ _ M.D.assoc'
  }
  L := {
    C a := (M.L.C a).coh
    act a b := (M.L.act a b).H
    assoc' := pair_assoc _ _ _ _ M.L.assoc'
  }
  R := {
    C a := (M.R.C a).coh
    act a b := (M.R.act a b).H
    assoc' := pair_assoc _ _ _ _ M.R.assoc'
  }

private def homDegree : OAI.CategoryTheory.DG.Height := ⟨Prod.fst, fun _ _ => rfl, rfl⟩

private abbrev truncateZero := homDegree.cut 0

private def truncatePair (p : CategoryTheory.BigradedDG.Pairing X Y Z) :
    CategoryTheory.BigradedDG.Pairing (truncateZero X).c (truncateZero Y).c (truncateZero Z).c :=
  (truncateZero Z).liftPair ((p.arg₁ (truncateZero X).inc).arg₂ (truncateZero Y).inc)
    (fun x y => homDegree.cut_pair (k := 0) (l := 0) p (Subtype.property x) (Subtype.property y))

private def truncationInclusion (X : Cochain) := Morita.CohomologyMap.ofMap (truncateZero X).inc

private lemma vanishes_off_zero (h : DiscreteChain X.coh) {d} (u : homDegree.weight d ≠ 0)
    (x : Morita.Cohomology X) (g : Morita.Homogeneous d x) : x = 0 :=
  of_not_not fun n => u (h g n)

private lemma pick_bij (h : DiscreteChain X.coh) : Bijective (truncationInclusion X) :=
  homDegree.class_bij fun _ u => vanishes_off_zero h u.ne'

private lemma inc_quasi (h : DiscreteChain X.coh) : (truncateZero X).inc.QuasiIso :=
  (quasi_iff_total _).mpr (pick_bij h)

private lemma reduce_quasi (h : DiscreteChain X.coh) :
    (truncationInclusion X).liftToCohomology.QuasiIso := by
  rw [quasi_iff_total]
  have e :
      ⇑(Morita.CohomologyMap.ofMap (truncationInclusion X).liftToCohomology) =
        Morita.CohomologyMap.iteratedCohomology X ∘ truncationInclusion X :=
    funext (truncationInclusion X).liftToCohomology_cohomology
  change Bijective (Morita.CohomologyMap.ofMap _)
  rw [e]
  exact (Morita.CohomologyMap.iteratedCohomology_bijective _).comp (pick_bij h)

private lemma reduce_pair (p : CategoryTheory.BigradedDG.Pairing X Y Z) (h : DiscreteChain Z.coh)
    (x y) :
    (truncationInclusion Z).liftToCohomology ((truncatePair p).e x y) =
      p.H.e ((truncationInclusion X).liftToCohomology x)
        ((truncationInclusion Y).liftToCohomology y) := by
  refine CategoryTheory.DG.Height.liftToCohomology_pair (homDegree.nonpositiveSupport_cut _)
    (homDegree.nonpositiveSupport_cut _)
    (fun _ u => vanishes_off_zero h u.ne) (truncatePair p) p _ _ _ ?_ x y
  intro x y
  obtain ⟨x, _, rfl⟩ := (truncateZero X).c.surj x
  obtain ⟨y, _, rfl⟩ := (truncateZero Y).c.surj y
  rfl

private def cut (M : BarData) : BarData where
  D := {
    Obj := M.Obj
    homComplex a b := (truncateZero (M.D.homComplex a b)).c
    comp a b k := truncatePair (M.D.comp a b k)
    assoc' x y z := Subtype.ext (M.D.assoc' x.val y.val z.val)
  }
  L := {
    C a := (truncateZero (M.L.C a)).c
    act a b := truncatePair (M.L.act a b)
    assoc' x y z := Subtype.ext (M.L.assoc' x.val y.val z.val)
  }
  R := {
    C a := (truncateZero (M.R.C a)).c
    act a b := truncatePair (M.R.act a b)
    assoc' x y z := Subtype.ext (M.R.assoc' x.val y.val z.val)
  }

private def up (M : BarData) : BarMap (cut M) M where
  obj := id
  homComplex _ _ := (truncateZero _).inc
  rhs _ := (truncateZero _).inc
  lhs _ := (truncateZero _).inc
  comp _ _ := rfl
  right_natural _ _ := rfl
  left_natural _ _ := rfl

private def down (M : BarData) (h : DiscreteBar (homologyBar M)) :
    BarMap (cut M) (homologyBar M) where
  obj := id
  homComplex _ _ := (truncationInclusion _).liftToCohomology
  rhs _ := (truncationInclusion _).liftToCohomology
  lhs _ := (truncationInclusion _).liftToCohomology
  comp := reduce_pair _ (h.cyl _ _)
  right_natural := reduce_pair _ (h.rhs _)
  left_natural := reduce_pair _ (h.lhs _)

theorem homologyBar_iff (M : BarData) (S) (h : DiscreteBar (homologyBar M)) :
    InclusionBound M S ↔ InclusionBound (homologyBar M) S := by
  exact (lift_iff (up M) ⟨bijective_id,
      fun _ _ => inc_quasi (h.cyl _ _),
      fun _ => inc_quasi (h.rhs _),
      fun _ => inc_quasi (h.lhs _)⟩ S).symm.trans
    (lift_iff (down M h) ⟨bijective_id,
      fun _ _ => reduce_quasi (h.cyl _ _),
      fun _ => reduce_quasi (h.rhs _),
      fun _ => reduce_quasi (h.lhs _)⟩ S)

end Annulus.ParallelCores.PlanarLines

end

end OAI.Geometry.ExoticSphere
