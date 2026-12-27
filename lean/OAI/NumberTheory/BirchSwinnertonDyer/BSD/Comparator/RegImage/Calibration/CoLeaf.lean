module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Comparator.RegImage.Cup
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Comparator.RegImage.Pages
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.BQ

/-! # Pages for cochain calibrations -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Comparator.RegImage.Calibration

open CategoryTheory Common Plate Sing BSDSpec.RegImage RdAux

abbrev j : Ω →+* ℂ := qbarComplex.toRingHom

abbrev QPage (D : Dia (QP ℚ)) := Page (over D) j ℚ
abbrev Sprite (X : QP ℚ) := QPage (.of X)
abbrev aΩ := algebraMap ℚ Ω
abbrev T := Sm.co j ℚ

variable {D E : Dia (QP ℚ)} {X Y : QP ℚ} {i m n : ℤ}

def run (x : QPage D n) : D.BQ := value x

def pull (f : D.Hom E i) (x : QPage E m) (h : m + i = n) : QPage D n :=
  ⟨_, (((f.bc aΩ).eval T).deg x.deg).cast (by omega), ((f.bc aΩ).eval T).cycle x.cycle⟩

lemma run_pull (f : D.Hom E i) (x : QPage E m) (h : m + i = n) :
    run (pull f x h) = f.BQ (run x) := by
  unfold run value
  have he : Leaf.cl (pull f x h) = (f.bc aΩ).ev T x.cl :=
    ((f.bc aΩ).ev_cl T _ x.cycle).symm
  rw [he]
  exact (passage_conn j ℚ).natural (f.bc aΩ) x.cl

private theorem H_mul_aux {T U : Theory StageCat}
    {p : T.Pair T T} {q : U.Pair U U} {f : T.Hom U}
    (h : p.CommSq q f f f) (s : StageCat) (x y : (T.obj s).H) :
    f.pass (.of s) ((p.app s).H x y) =
      (q.app s).H (f.pass (.of s) x) (f.pass (.of s) y) := by
  change (f.app s).H ((p.app s).H x y) =
    (q.app s).H ((f.app s).H x) ((f.app s).H y)
  induction x using DG.H_induction
  induction y using DG.H_induction
  simp only [DG.Pair.H_cl, DG.Hom.H_cl]
  exact DG.cl_congr (h s _ _)

theorem bridge_mul {R : Type} [CommRing R] (s : StageCat)
    (x y : ((SmRawTh R).obj s).H) :
    Sm.bridge R (.of s) (((SmRawTh.cup R).app s).H x y) =
      bCup s R (Sm.bridge R (.of s) x) (Sm.bridge R (.of s) y) := by
  apply (Sm.bridge_iff ..).mpr
  let p : R →+ R →+ R := .mul
  refine (H_mul_aux (SS.quotient_cupWith p) s x y).trans ?_
  rw [(Sm.bridge_iff ..).mp (show Sm.bridge R (.of s) x = _ from rfl),
      (Sm.bridge_iff ..).mp (show Sm.bridge R (.of s) y = _ from rfl)]
  exact (H_mul_aux (SS.restrict_cupWith p) s _ _).symm

abbrev stage (X : QP ℚ) := (Sm.lens j).obj (X.bc aΩ)

def cnst (X) (a : ℚ) : Sprite X 0 := Sm.anchor (stage X) a

abbrev pair (X) := (SmRawTh.cup ℚ).app (stage X)

/-- Betti cup in rational coefficients. -/
abbrev times (X : QP ℚ) : DG.Pair X.BQ X.BQ X.BQ := bCup (stage X) ℚ

def mul (x : Sprite X i) (y : Sprite X m) (h : i + m = n) : Sprite X n :=
  ⟨_, ((pair X).deg x.deg y.deg).cast h, (pair X).cycle x.cycle y.cycle⟩

def lift (f : X ⟶ Y) (x : Sprite Y n) : Sprite X n :=
  pull (Dia.ofHom f) x (add_zero _)

lemma run_cnst (X) (a : ℚ) :
    run (cnst X a) = bCnst (stage X) ℚ a :=
  Sm.bridge_anchor (stage X) a

lemma run_mul (x : Sprite X i) (y : Sprite X m) (h : i + m = n) :
    run (mul x y h) = times X (run x) (run y) := by
  have he : Leaf.cl (mul x y h) = (pair X).H x.cl y.cl :=
    ((pair X).H_cl _ x.cycle _ y.cycle).symm
  unfold run value
  rw [he]
  exact bridge_mul (stage X) _ _

lemma run_lift (f : X ⟶ Y) (x : Sprite Y n) :
    run (lift f x) = f.BQ (run x) :=
  run_pull (Dia.ofHom f) x (add_zero _)

abbrev obj (X : QP ℚ) :=
  (models.rat j).objQ (spaceQP X) (space_nice X)

lemma boundary_iff (x y : Sprite X n) :
    (obj X).Boundary n (x.val - y.val) ↔ run x = run y := by
  unfold run value
  rw [((passage_conn j ℚ).iso (RdAux.over (.of X))).injective.eq_iff, Leaf.cl, Leaf.cl, DG.cl_eq]
  exact ⟨fun ⟨u,_,e⟩ => ⟨u,e⟩, fun h => h.lift_deg (x.deg.sub y.deg)⟩

/-- A page representative. -/
def choose (D : Dia (QP ℚ)) (n : ℤ) (x : D.BQ.slice n) : QPage D n :=
  pick _ _ x

lemma run_choose (x : D.BQ.slice n) :
    run (choose D n x) = x.val :=
  value_pick _

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Comparator.RegImage.Calibration
