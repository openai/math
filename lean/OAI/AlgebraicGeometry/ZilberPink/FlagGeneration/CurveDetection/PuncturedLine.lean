module

public import OAI.AlgebraicGeometry.ZilberPink.FlagGeneration.CurveDetection.Shrinking
import OAI.NumberTheory.Transcendence.Curves.Patching

/-!
# Affine family over a principal open with extra coordinate
 Uses Sol formalism, Curves.Patching.
-/

@[expose] public section
noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink.Plain

open OAI.NumberTheory.Transcendence PeriodBounds MarkedSystems

variable {E : IntermediateField ℚ ℂ} {ι : Type}
  [FiniteDimensional ℚ E] [Finite ι]

open scoped Polynomial

/-- Strip over P with deleted polynomial cut. -/
structure Strip (P : Plain E ι) where
  poly : Polynomial P.A
  ne : poly ≠ 0

def splice {T : Type*} (x : ι → T) (z : T) : Option ι → T
  | none => z
  | some i => x i

omit [Finite ι] in
theorem splice_eta {T : Type*} (v : Option ι → T) :
    splice (v ∘ some) (v none) = v :=
  funext fun i => by cases i <;> rfl

namespace Strip

variable {P : Plain E ι} (B : Strip P)

def eval (s : P.H.Pt) : Polynomial ℂ := B.poly.map s.toRingHom

/-- `(s,z)` is in the open in the total space. -/
def Good (s : P.H.Pt) (z : ℂ) : Prop := (B.eval s).eval z ≠ 0

def locus : Set (Option ι → ℂ) := {x | ∃ s, P.coord s = x ∘ some ∧ B.Good s (x none)}

end Strip

section Existence

variable (P : Plain E ι)

private theorem nonzero (g : Polynomial P.A) (hg : g ≠ 0) :
    ∃ (s : P.H.Pt) (z : ℂ), (g.map s.toRingHom).eval z ≠ 0 := by
  by_contra! contra
  apply hg
  ext n
  rw [Polynomial.coeff_zero]
  refine Sol.eq_of_forall (algebraMap E ℂ) (fun s => ?_)
  have h : g.map s.toRingHom = 0 := Polynomial.funext (fun z => by simpa using contra s z)
  rw [map_zero]
  change s.toRingHom _ = _
  rw [← Polynomial.coeff_map, h, Polynomial.coeff_zero]

def cylinder : Plain E (Option ι) where
  poly := MvPolynomial.rename some P.poly
  ne := (map_ne_zero_iff _ (MvPolynomial.rename_injective _ (Option.some_injective _))).mpr P.ne

omit [FiniteDimensional ℚ E] [Finite ι] in
theorem cylinder_good (x) : x ∈ P.cylinder.good ↔ x ∘ some ∈ P.good := by
  change MvPolynomial.aeval x (MvPolynomial.rename _ _) ≠ 0 ↔ _
  rw [MvPolynomial.aeval_rename]
  rfl

def cylBase : Hom P.cylinder.H P.H :=
  P.liftHom P.cylinder.H le_rfl (P.cylinder.X ∘ some)
    ((P.defined_iff ..).mpr fun s => (P.cylinder_good (P.cylinder.coord s)).mp (P.cylinder.good_coord s))

theorem cylBase_coord (s) :
    P.coord (P.cylBase.pt s) = P.cylinder.coord s ∘ some := by
  ext i
  unfold cylBase
  rw [liftHom_coord]
  rfl

theorem strip_exists (B : Strip P) : ∃ Q : Plain E (Option ι), Q.good = B.locus := by
  let d := B.poly.eval₂ P.cylBase.ψ (P.cylinder.X none)
  have ev (s : P.cylinder.H.Pt) : s d ≠ 0 ↔
      B.Good (P.cylBase.pt s) (P.cylinder.coord s none) := by
    change s.toRingHom (Polynomial.eval₂ _ _ _) ≠ 0 ↔ _
    rw [Polynomial.hom_eval₂, Polynomial.eval₂_eq_eval_map]
    rfl
  have lift (x : Option ι → ℂ) (hx : x ∈ B.locus) :
      ∃ s : P.cylinder.H.Pt, P.cylinder.coord s = x ∧ s d ≠ 0 := by
    obtain ⟨s,e,h⟩ := hx
    let t := P.cylinder.point x ((P.cylinder_good x).mpr (e ▸ P.good_coord s))
    have et : P.cylinder.coord t = x := P.cylinder.coord_point ..
    have eq : P.cylBase.pt t = s := P.injective_coord (by rw [P.cylBase_coord, et,e])
    exact ⟨t,et,(ev t).mpr (by rw [eq,et]; exact h)⟩
  have nz : d ≠ 0 := by
    obtain ⟨s,z,h⟩ := nonzero P B.poly B.ne
    obtain ⟨t,_,ht⟩ := lift (splice (P.coord s) z) ⟨s,rfl,h⟩
    intro e
    exact ht (by rw [e,map_zero])
  obtain ⟨Q,a,eq⟩ := exists_cut nz
  refine ⟨Q, Set.ext (fun x => ?_)⟩
  constructor
  · intro h
    let t := P.cylinder.point x (a h)
    have et : P.cylinder.coord t = x := P.cylinder.coord_point ..
    rw [← et]
    exact ⟨P.cylBase.pt t,P.cylBase_coord _, (ev t).mp ((eq t).mp (by rw [et]; exact h))⟩
  · intro h
    obtain ⟨s,rfl,hs⟩ := lift x h
    exact (eq s).mpr hs

end Existence

namespace Strip

variable {P : Plain E ι} (B : Strip P)

def total : Plain E (Option ι) := (strip_exists P B).choose

theorem total_good : B.total.good = B.locus := (strip_exists P B).choose_spec

def z : B.total.A := B.total.X none

def base : Hom B.total.H P.H :=
  P.liftHom B.total.H le_rfl (B.total.X ∘ some) (by
    refine (P.defined_iff ..).mpr (fun s => ?_)
    change B.total.coord s ∘ some ∈ P.good
    have h := B.total.good_coord s
    rw [B.total_good] at h
    obtain ⟨t,e,_⟩ := h
    exact e ▸ P.good_coord t)

theorem base_X (i : ι) : B.base.ψ (P.X i) = B.total.X (some i) := by
  unfold base; rw [liftHom_X]; rfl

theorem base_coord (s : B.total.H.Pt) :
    P.coord (B.base.pt s) = B.total.coord s ∘ some :=
  funext fun _ => congrArg s (B.base_X _)

theorem good_coord (s : B.total.H.Pt) :
    B.Good (B.base.pt s) (s B.z) := by
  have h := B.total.good_coord s
  rw [B.total_good] at h
  obtain ⟨t,e,g⟩ := h
  rw [P.injective_coord ((B.base_coord s).trans e.symm)]
  exact g

def make (s : P.H.Pt) (w : ℂ) (h : B.Good s w) : B.total.H.Pt :=
  B.total.point (splice (P.coord s) w) (by rw [total_good]; exact ⟨s,rfl,h⟩)

theorem make_coord (s w h) : B.total.coord (B.make s w h) = splice (P.coord s) w :=
  B.total.coord_point ..

theorem make_base (s w h) : B.base.pt (B.make s w h) = s :=
  P.injective_coord (by rw [B.base_coord,make_coord]; rfl)

theorem make_z (s w h) : B.make s w h B.z = w :=
  congrFun (B.make_coord s w h) none

def ringMap : Polynomial P.A →+* B.total.A :=
  Polynomial.eval₂RingHom B.base.ψ B.z

theorem ringMap_C (a : P.A) : B.ringMap (.C a) = B.base.ψ a :=
  Polynomial.eval₂_C ..

theorem ringMap_X : B.ringMap .X = B.z := Polynomial.eval₂_X ..

theorem ringMap_apply (s : B.total.H.Pt) (p : Polynomial P.A) :
    s (B.ringMap p) = (p.map (B.base.pt s).toRingHom).eval (s B.z) := by
  change s.toRingHom (Polynomial.eval₂ _ _ _) = _
  rw [Polynomial.hom_eval₂, Polynomial.eval₂_eq_eval_map]
  rfl

theorem unit : IsUnit (B.ringMap B.poly) := by
  refine (unit_hall B.total.H _).mpr (fun s => ?_)
  rw [B.ringMap_apply]
  exact B.good_coord s

variable {Q : Plain E ι}

def shrink (a : Q.Shrinks P) : Strip Q where
  poly := B.poly.map a.incl.ψ
  ne := (Polynomial.map_ne_zero_iff a.incl_injective).mpr B.ne

theorem shrink_eval (a : Q.Shrinks P) (s : Q.H.Pt) :
    (B.shrink a).eval s = B.eval (a.incl.pt s) := by
  change (B.poly.map a.incl.ψ).map s.toRingHom = _
  rw [Polynomial.map_map]
  rfl

theorem shrink_good (a : Q.Shrinks P) (s : Q.H.Pt) (z : ℂ) :
    (B.shrink a).Good s z ↔ B.Good (a.incl.pt s) z := by
  rw [Good, shrink_eval]; rfl

theorem shrink_total (a : Q.Shrinks P) : (B.shrink a).total.Shrinks B.total := by
  rw [Shrinks, total_good, total_good]
  rintro x ⟨s,e,h⟩
  exact ⟨_,(a.incl_coord s).trans e,(B.shrink_good ..).mp h⟩
