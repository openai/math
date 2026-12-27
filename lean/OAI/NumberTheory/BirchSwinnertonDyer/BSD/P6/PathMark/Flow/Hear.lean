module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.PathMark.Flow.String
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Glob
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Dia.BCup
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.DG.Tensor
import Mathlib.Analysis.Convex.Contractible
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Sing.Homotopy

/-!
# Period and Hodge inputs to the frames argument
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.PathMark.Flow

open CategoryTheory BSD.Plate Sing

universe v u

/-- Smooth comparison input. -/
structure Hear where
  per (D : Dia StageCat) : (D.ev Glob).Hom ((D.map StageCat.space).B ℂ)
  lin (D) : (per D).Linear ℂ
  bij (D) : Function.Bijective (per D)
  natural {D E} {n} (f : D.Hom E n) (x) :
    per D (f.ev Glob x) = (f.map StageCat.space).B ℂ (per E x)
  cup (D E x y) : per (D.tensor E) (Glob.cup.ev D E x y) =
    D.cupAlong E StageCat.space ℂ (per D x) (per E y)

namespace Hear

variable (H : Hear)

include H
lemma exact_of_vanishes {X : Type} [TopologicalSpace X] (M : Stage X) {n}
    (h : (Betti X ℂ).Vanishes n) :
    ∀ x, M.dR.Deg n x → M.dR.Cycle x → M.dR.Boundary x := by
  let D := Dia.of (StageCat.of M)
  rintro x dx cx
  rw [← DG.cl_eq_zero cx]
  change ((D.eval Glob).cl x cx = _)
  exact (H.bij D).injective ((h ((H.per D).deg₀ (dx.cl cx))).trans (map_zero _).symm)

lemma solvable : Solvable := by
  intro D cv u d c
  cases isEmpty_or_nonempty D
  · exact ⟨0, DG.deg_zero .., Subtype.ext (funext fun x => isEmptyElim x)⟩
  rename_i h
  have : ContractibleSpace D := cv.contractibleSpace (Set.nonempty_coe_sort.mp h)
  exact (H.exact_of_vanishes _
    ((Betti_single_contractible D ℂ).vanishes (by decide)) u d c).lift_deg d

end Hear

variable {C : Type u} [Category.{v} C]

abbrev soap (V : C ⥤ StageCat) := Glob.pre V
abbrev sing (V : C ⥤ StageCat) := (Sing ℂ).pre (V ⋙ StageCat.space)
abbrev soapCup (V : C ⥤ StageCat) := Glob.cup.pre V
abbrev singCup (V : C ⥤ StageCat) := (tCup ℂ).pre (V ⋙ StageCat.space)

variable (H : Hear) (V : C ⥤ StageCat)

namespace Hear

/-- Comparison on a diagram in a category visualized as stages. -/
abbrev hear (D : Dia C) : (D.ev (soap V)).Hom (D.ev (sing V)) := H.per (D.map V)
lemma bij' (D) : Function.Bijective (H.hear V D) := H.bij _
lemma lin' (D) : (H.hear V D).Linear ℂ := H.lin _

lemma hear_f {D E} {n} (f : D.Hom E n) (x) :
    H.hear V D (f.ev (soap V) x) = f.ev (sing V) (H.hear V E x) :=
  H.natural (f.map V) x

lemma hear_cup [ProdCat C] (D E x y) :
    H.hear V (D.tensor E) ((soapCup V).ev D E x y) =
    (singCup V).ev D E (H.hear V D x) (H.hear V E y) := by
  change H.per ((D.tensor E).map V) ((Glob.cup.pre V).ev D E _ _) =
    D.cupAlong E (V ⋙ StageCat.space) ℂ _ _
  rw [Glob.cup.ev_pre, H.natural, H.cup, D.cupAlong_comp]
  rfl

end Hear

variable [ProdCat C]

lemma stereo (V : C ⥤ StageCat) (D E) :
    ((singCup V).ev D E).Bilinear ℂ :=
  D.cupAlong_bilinear E (V ⋙ _) _

/-- Hodge data and Künneth isomorphism. -/
structure ScaleBook (V : C ⥤ StageCat) where
  mh (D : Dia C) : Hodge (D.ev (sing V))
  good (D) : (mh D).Good
  part (D n) : (mh D).Into (mh D) ((D.ev (sing V)).part n)
  ground (D x) : x ∈ (mh D).F 0
  finite (D : Dia C) : FiniteDimensional ℂ (D.ev (sing V))
  natural {D E} {n} (f : D.Hom E n) : (mh E).Into (mh D) (f.ev (sing V))
  cup (D E) : (mh D).Cup (mh E) (mh (D.tensor E)) (fun x y => (singCup V).ev D E x y)
  iso (D E : Dia C) : Function.Bijective (((singCup V).ev D E).liftTensor
    (stereo V D E).balanced)

private lemma split {A B Z : DG} [Module ℂ A] [Module ℂ B] [A.Linear ℂ] [B.Linear ℂ]
    (c : A.Pair B Z) (h : c.Balanced ℂ)
    (surj : Function.Surjective (c.liftTensor h))
    (a : A.LE 1) (b : B.LE 1) (T : Z → Prop)
    (pure : ∀ x, A.Deg 1 x → ∀ y, B.Deg 1 y → T (c x y))
    (add : ∀ x y, T x → T y → T (x+y))
    (z) (dz : Z.Deg 2 z) : T z := by
  obtain ⟨w, d, rfl⟩ := (c.liftTensor h).lift_deg₀ dz (surj z)
  refine DG.tensor.deg_induction (P:= fun w => T (c.liftTensor h w)) d ?_ ?_
  · intro i j e x y dx dy
    have zero : T 0 := by simpa using pure _ (DG.deg_zero ..) _ (DG.deg_zero ..)
    rw [DG.Pair.liftTensor_tmul]
    by_cases ha : 1 < i
    · simpa [a ha dx]
    by_cases hb : 1 < j
    · simpa [b hb dy]
    obtain rfl : i = 1 := by omega
    obtain rfl : j = 1 := by omega
    exact pure _ dx _ dy
  · intros; rw [map_add]; exact add _ _ ‹_› ‹_›

private lemma inj {A B X Z : DG} [Module ℂ A] [Module ℂ B] [Module ℂ X] [Module ℂ Z]
    [A.Linear ℂ] [B.Linear ℂ]
    {c : A.Pair B X} (h : c.Bilinear ℂ) {f : X.Hom Z} (l : f.Linear ℂ)
    (ic : Function.Injective (c.liftTensor h.balanced))
    (jf : Function.Injective f) : Function.Injective (TensorProduct.lift (h.post l).map) := by
  suffices e : ∀ z, TensorProduct.lift (h.post l).map z = f (c.liftTensor h.balanced z) from
    fun z z' eq => ic (jf (by rw [← e, ← e, eq]))
  intro z
  induction z with
  | tmul x y =>
    rw [TensorProduct.lift.tmul, show TensorProduct.tmul ℂ x y = DG.tmul ℂ A B x y from rfl,
      DG.Pair.liftTensor_tmul]
    rfl
  | add => simp_all

namespace ScaleBook

variable {V}

abbrev port (S : ScaleBook V) (H : Hear) (D : Dia C) : Port (D.eval (soap V)) where
  H := D.ev (sing V)
  per := H.hear V D
  bij := H.bij' ..
  fin := S.finite D
  mh := S.mh D
  good := S.good D
  part := S.part D
  ground := S.ground D

variable {D E Z : Dia C}

def chorus (S : ScaleBook V) (H : Hear)
    (d : (D.ev (sing V)).LE 1) (e : (E.ev (sing V)).LE 1)
    (f : Z.Iso (D.tensor E)) :
    Chorus (S.port H D) (S.port H E) (S.port H Z) where
  cup := ((stereo V D E).post (f.hom.ev_linear _ _)).map
  mh := by
    have m := S.cup D E
    have n := S.natural f.hom
    exact ⟨fun i j _ hx _ hy => n.w _ (m.w i j _ hx _ hy),
      fun i j _ hx _ hy => n.f _ (m.f i j _ hx _ hy),
      fun i j _ hx _ hy => n.g _ (m.g i j _ hx _ hy)⟩
  generate T cup add z dz := by
    obtain ⟨x, dx, rfl⟩ := (f.hom.ev _).lift_deg₀ dz ((f.ev_bijective _).2 z)
    exact split _ _ (S.iso _ _).2 d e (fun z' => T (f.hom.ev _ z')) cup
      (by intros; rw [map_add]; exact add _ _ ‹_› ‹_›) x dx
  mem x dx y dy := (f.hom.ev _).deg₀ (((singCup V).ev _ _).deg dx dy)
  inj := by exact inj (stereo ..) (f.hom.ev_linear _ _) (S.iso _ _).1 (f.ev_bijective _).1

lemma per_chorus (S : ScaleBook V) (H : Hear)
    (d : (D.ev (sing V)).LE 1) (e : (E.ev (sing V)).LE 1)
    (f : Z.Iso (D.tensor E)) (x y) :
    H.hear V Z (f.hom.ev _ ((soapCup V).ev D E x y)) =
      (S.chorus H d e f).cup (H.hear V D x) (H.hear V E y) := by
  rw [H.hear_f, H.hear_cup]
  rfl

end ScaleBook

section Stage

variable {X : Type} [TopologicalSpace X] (M : Stage X)

lemma glob_const {A B : StageCat} (f : A ⟶ B) (b) (h : ∀ a, f a = b) (v) :
    Glob.pull f v = eval B.stage b v • (1 : A.stage.dR) := by
  obtain rfl : f = StageCat.const b := StageCat.ext h
  exact A.stage.dR_ext (A.stage.pull_const ..)

lemma glob_vanish {A B : StageCat} (f : A ⟶ B) (b) (h : ∀ a, f a = b)
    (v) (d : (Glob.obj B).Deg 1 v) :
    Glob.pull f v = 0 := by
  have d₀ : (Glob.obj A).Deg 0 (Glob.pull f v) := by
    rw [glob_const f b h]
    exact A.stage.dR_deg_one.smul _
  rw [← d₀.eq]
  exact ((Glob.pull f).deg₀ d).eq_zero (by decide)

variable (P : Port M.dR)

def Port.one := P.per (M.dR.cl _ M.dR_cycle_one)

lemma Port.ne (x : X) : P.one M ≠ 0 := by
  intro e
  have b : M.dR.Boundary 1 := (DG.cl_eq_zero _).mp (P.bij.1 (e.trans (map_zero _).symm))
  obtain ⟨y, dy, h⟩ := b.lift_deg M.dR_deg_one
  rw [M.dR_ge (by decide) dy, map_zero] at h
  simpa using congrArg (eval M x) h

lemma Port.span [Subsingleton X] (x : X) (l : P.per.Linear ℂ) (v) :
    ∃ c : ℂ, c • P.one M = v := by
  obtain ⟨v, rfl⟩ := P.bij.2 v
  obtain ⟨v, hv, rfl⟩ := M.dR.exists_cl v
  refine ⟨eval M x v, ?_⟩
  unfold one; refine (l _ _).symm.trans ?_; rw [←DG.cl_smul]
  congr 1
  refine DG.cl_congr ?_
  exact (glob_const (𝟙 (StageCat.of M)) x (fun _ => Subsingleton.elim ..) v).symm.trans
    (Glob.pull_id ..)

end Stage

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.PathMark.Flow
