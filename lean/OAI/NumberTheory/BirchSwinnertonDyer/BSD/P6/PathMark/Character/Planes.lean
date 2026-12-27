module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.QP.PsExtend
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Elementary
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.PathMark.Character.Joist

/-!
Projective spaces, squaring and affine charts.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open CategoryTheory

open BSD.Plate

namespace BSD.P6.PathMark.Character

open BSD.Common AlgebraicGeometry Function
open PS (Point ChartPt)

abbrev Space (n : ℕ) := QP.ps ℚ (Fin n)

namespace Space

variable {ι : Type} [Finite ι]

theorem gen (ι : Type) :
    LineBundle.Generated (fun i : ι => (PS.coord ℚ i).mul (PS.coord ℚ i)) := by
  apply LineBundle.Generated.of_field
  intro K _ k x
  obtain ⟨i,hi⟩ := LineBundle.Generated.field (PS.generated ℚ ι) x
  exact ⟨i,mt (LineMod.tmul_eq_zero _ _).mp (not_or_intro hi hi)⟩

def sq (ι : Type) [Finite ι] : QP.ps ℚ ι ⟶ QP.ps ℚ ι :=
  ⟨LineBundle.Generated.toPS (gen ι)⟩

variable {A B : Type} [CommRing A] [CommRing B]

theorem sq_rep (a : ℚ →+* A) {x : Point ι A} {L : LineMod A} {v}
    (h : x.Rep L v) : Point.Rep ((sq ι).hom.app a x) (L * L)
      (fun i => TensorProduct.tmul A (v i) (v i)) := by
  have h' : Point.Rep ((sq ι).hom.app a x) (x.line*x.line)
      (fun i => TensorProduct.tmul A (x.coord i) (x.coord i)) :=
    LineBundle.Generated.rep (gen ι) (f:=a) x
  refine ⟨h'.equiv.trans (TensorProduct.congr h.equiv h.equiv), fun i => ?_⟩
  rw [LinearEquiv.trans_apply, h'.equiv_coord]
  exact congrArg (fun z => TensorProduct.tmul A z z) (h.equiv_coord i)


theorem sq_coords (a : ℚ →+* A) {x : Point ι A} {v}
    (h : x.Coords v) : Point.Coords ((sq ι).hom.app a x) (fun i => v i * v i) := by
  have h' := sq_rep a h
  refine ⟨h'.equiv.trans (TensorProduct.lid A A), fun i => ?_⟩
  rw [LinearEquiv.trans_apply,h'.equiv_coord]
  exact TensorProduct.lid_tmul _ _

theorem sq_last (n : ℕ) :
    QP.psLast ℚ n ≫ sq _ = sq _ ≫ QP.psLast ℚ n := by
  ext A _ a x : 2
  change Point _ _ at x
  apply (sq_rep a (QP.psLast_rep a x.rep_coord)).unique
  convert! QP.psLast_rep a (sq_rep a x.rep_coord) using 1
  funext i
  cases i using Fin.lastCases <;> simp


structure PlateChart (X : QP ℚ) (i : ι) where
  v {A : Type} [CommRing A] {a : ℚ →+* A} : X.space.pt a → ι → A
  at_i {A : Type} [CommRing A] {a : ℚ →+* A} (x : X.space.pt a) : v x i = 1
  natural {A B : Type} [CommRing A] [CommRing B] {a : ℚ →+* A} {b : ℚ →+* B}
    (k : A →+* B) (h : k.comp a = b) (x : X.space.pt a) (j) :
    v (X.space.map k h x) j = k (v x j)
  inj {A : Type} [CommRing A] {a : ℚ →+* A} : Injective (v (a := a))
  onto {A : Type} [CommRing A] (a : ℚ →+* A) (w : ι → A) : w i = 1 → w ∈ Set.range (v (a:=a))

namespace PlateChart

variable {X : QP ℚ} {i : ι} (c : PlateChart X i)

def door : X.space ⟶ PS.chart ℚ i where
  app _ x := ChartPt.of (c.v x) (c.at_i x)
  naturality k h x := ChartPt.ext fun j _ => by
    change (ChartPt.of _ _).z j = ((ChartPt.of _ _).map k).z j
    rw [ChartPt.z_map, ChartPt.z_of, ChartPt.z_of, c.natural]

def incl : X ⟶ QP.ps ℚ ι := ⟨c.door ≫ PS.incl ℚ i⟩


omit [Finite ι] in
theorem z_door (a : ℚ →+* A) (x : X.space.pt a) :
    ChartPt.z (c.door.app a x) = c.v x := ChartPt.z_of _ (c.at_i x)

omit [Finite ι] in
theorem bij_door (a : ℚ →+* A) : Bijective (c.door.app a) := by
  constructor
  · intro x y h
    apply c.inj
    rw [← c.z_door, ← c.z_door, h]
  · intro z
    change ChartPt i A at z
    obtain ⟨x,hx⟩ := c.onto a z.z z.z_self
    exact ⟨x,ChartPt.ext fun j _ => congrFun ((c.z_door _ x).trans hx) j⟩

instance : IsOpenImmersion c.incl.hom.scheme.left := by
  have := (Sch.isIso_scheme_iff c.door).mpr ((Sch.isIso_iff_app _).mpr c.bij_door)
  change IsOpenImmersion (Over.Hom.left (Sch.NatHom.scheme (c.door ≫ PS.incl ℚ i)))
  rw [Sch.scheme_comp,Over.comp_left]
  infer_instance

theorem incl_range (a : ℚ →+* A) (z : Point ι A) :
    z ∈ Set.range (c.incl.hom.app a) ↔ z.InChart i := by
  constructor
  · rintro ⟨x,rfl⟩
    exact (c.door.app a x).property
  · intro h
    obtain ⟨x,hx⟩ := (c.bij_door a).2 ⟨z,h⟩
    exact ⟨x,congrArg Subtype.val hx⟩

theorem coords (a : ℚ →+* A) (x : X.space.pt a) :
    Point.Coords (c.incl.hom.app a x) (c.v x) := by
  rw [← c.z_door]
  exact ChartPt.coords (c.door.app a x)

end PlateChart


def lastChart (n : ℕ) : PlateChart (QP.affine ℚ (Fin n)) (Fin.last n) where
  v x := Fin.snoc x 1
  at_i _ := Fin.snoc_last ..
  natural k _ _ j := by
    cases j using Fin.lastCases <;> simp
    rfl
  inj := by
    intro A _ a x y h
    funext j
    simpa using congrFun h j.castSucc
  onto a w hw := by
    refine ⟨fun j => w j.castSucc,?_⟩
    funext j
    cases j using Fin.lastCases <;> simp [hw]

def leftChart : PlateChart (QP.ga ℚ) (0 : Fin 2) where
  v {A} _ _ x := ![(1:A),x]
  at_i _ := rfl
  natural k _ _ j := by
    fin_cases j
    · exact (map_one k).symm
    · rfl
  inj h := congrFun h 1
  onto a w hw := ⟨w 1,funext fun j => by fin_cases j; exact hw.symm; rfl⟩

def rightChart : PlateChart (QP.ga ℚ) (1 : Fin 2) where
  v {A} _ _ x := ![(x:A),1]
  at_i _ := rfl
  natural k _ _ j := by
    fin_cases j
    · rfl
    · exact (map_one k).symm
  inj h := congrFun h 0
  onto a w hw := ⟨w 0,funext fun j => by fin_cases j; rfl; exact hw.symm⟩


open Joist

@[instance_reducible]
def reciprocal : QP.gm ℚ ⟶ QP.ga ℚ :=
  ⟨⟨fun {A} _ _ x => (Additive.toMul x : Aˣ).inv,
    fun _ _ _ => rfl⟩⟩

abbrev two : fork.Obj ⥤ QP ℚ :=
  span (QP.gmIncl ℚ) reciprocal

@[instance_reducible]
def shut : two ⟶ fork.cst (Space 2) := by
  refine whole leftChart.incl rightChart.incl ?_
  ext A _ a x : 2
  let u : Aˣ := Additive.toMul x
  apply (leftChart.coords a u.val).unique
  have h : Point.Rep _ _ _ := rightChart.coords a u.inv
  refine ⟨h.equiv.trans (LinearEquiv.smulOfUnit u), fun i => ?_⟩
  erw [LinearEquiv.trans_apply,h.equiv_coord]
  fin_cases i
  · exact u.val_inv
  · exact mul_one u.val


abbrev gmSq := QP.prodLift (𝟙 (QP.gm ℚ)) (𝟙 _) ≫ QP.gmMul ℚ
abbrev gaSq := QP.prodLift (𝟙 (QP.ga ℚ)) (𝟙 _) ≫ QP.gaMul ℚ

@[instance_reducible]
def sqTwo : two ⟶ two :=
  triple gmSq gaSq gaSq rfl rfl

theorem shut_sq :
    sqTwo ≫ shut = shut ≫ (Functor.const _).map (sq _) := by
  apply both
  · change gaSq ≫ leftChart.incl = leftChart.incl ≫ sq _
    ext A _ a x : 2
    symm
    apply (sq_coords a (leftChart.coords a x)).unique
    convert! leftChart.coords a ((x:A)*x) using 1
    funext i; fin_cases i; exact mul_one (1:A); rfl
  · change gaSq ≫ rightChart.incl = rightChart.incl ≫ sq _
    ext A _ a x : 2
    symm
    apply (sq_coords a (rightChart.coords a x)).unique
    convert! rightChart.coords a ((x:A)*x) using 1
    funext i; fin_cases i; rfl; exact mul_one (1:A)


variable {K : Type} [Field K] (a : ℚ →+* K)

theorem last_range (n : ℕ) :
    Set.range ((lastChart n).incl.hom.app a) =
      (Set.range ((QP.psLast ℚ n).hom.app a))ᶜ := by
  ext x
  change Point _ _ at x
  rw [PlateChart.incl_range,Set.mem_compl_iff,QP.psLast_range]
  obtain ⟨i,hi⟩ := x.exists_inChart
  have h : Point.Rep _ _ _ := hi.coords
  rw [hi.coords.inChart_iff, isUnit_iff_ne_zero]
  exact (not_congr (by rw [← h.equiv_coord,h.equiv.map_eq_zero_iff]))

theorem empty : IsEmpty ((Space 0).space.pt a) :=
  ⟨fun x => (Point.exists_inChart x).choose.elim0⟩

theorem shut_opens (i) : IsOpenImmersion (shut.app i).hom.scheme.left := by
  cases i with
  | src =>
      change IsOpenImmersion (Over.Hom.left (Sch.NatHom.scheme
        ((QP.gmIncl ℚ).hom ≫ leftChart.incl.hom)))
      rw [Sch.scheme_comp,Over.comp_left]
      infer_instance
  | tgt i =>
      cases i
      · change IsOpenImmersion rightChart.incl.hom.scheme.left
        infer_instance
      · change IsOpenImmersion leftChart.incl.hom.scheme.left
        infer_instance

theorem shut_join :
    Set.range ((shut.app fork.pos).hom.app a) ∪
      Set.range ((shut.app fork.neg).hom.app a) = Set.univ := by
  refine Set.eq_univ_of_forall fun x => ?_
  obtain ⟨i,hi⟩ := Point.exists_inChart x
  fin_cases i
  · exact .inl ((leftChart.incl_range _ _).mpr hi)
  · exact .inr ((rightChart.incl_range _ _).mpr hi)


theorem shut_meet :
    Set.range ((shut.app fork.pos).hom.app a) ∩
      Set.range ((shut.app fork.neg).hom.app a) ⊆ Set.range ((shut.app fork.src).hom.app a) := by
  rintro _ ⟨⟨x,rfl⟩,h⟩
  have : IsUnit (x : K) :=
    ((leftChart.coords a x).inChart_iff 1).mp ((rightChart.incl_range _ _).mp h)
  exact ⟨Additive.ofMul this.unit,rfl⟩

theorem dim (n : ℕ) : (Space (n+1)).Dim n := by
  simpa using QP.ps_dim ℚ (Fin (n+1))

end Space

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.PathMark.Character
