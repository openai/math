module
public import OAI.NumberTheory.BSD.AG.Curve.Theta
public import OAI.NumberTheory.BSD.AG.Rel.Detect
public import Mathlib.RingTheory.FiniteType

/-!
# Geometry of the curve, including charts and detection

* `chart E S false`: Z invertible.
* `chart E S true`: X invertible.
* `chartXY E S`: X, Y invertible.
* `GeometryAPI`: affine chart results, QCS, detection.
* `hom_ext`, `hom_ext_joint`: separatedness criteria.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BSD.AG.Curve

open RankCircuits.EC (Geo)

variable {S T : Space} {E : Geo}

section

variable [ThetaAPI]

omit [ThetaAPI] in
theorem unit_open {L : Line S} {t : Val S} (h : L.Section t) :
    IsOpen {p : Point S | IsUnit (t p.x)} :=
  isOpen_iff_mem_nhds.mpr (fun p hp => (h p).eventually_unit hp)

@[implicit_reducible]
def chart (E : Geo) (S : Space) : Bool → Open (Curve.over E S)
  | false => ⟨{p | IsUnit (Z E p.x.2)}, unit_open (section_pull_Z (Hom.snd _ _))⟩
  | true => ⟨{p | IsUnit (X E p.x.2)}, unit_open (section_pull_X (Hom.snd _ _))⟩

@[simp] theorem mem_chart_false (p : Point (Curve.over E S)) :
    p ∈ chart E S false ↔ IsUnit (Z E p.x.2) := Iff.rfl

@[simp] theorem mem_chart_true (p : Point (Curve.over E S)) :
    p ∈ chart E S true ↔ IsUnit (X E p.x.2) := Iff.rfl

@[simp] theorem bc_chart (E : Geo) (g : Hom S T) (r : Bool) :
    (bc E g).pre (chart E T r) = chart E S r := by cases r <;> rfl

@[implicit_reducible]
def chartXY (E : Geo) (S : Space) : Open (Curve.over E S) :=
  chart E S true ⊓ ⟨{p | IsUnit (Y E p.x.2)}, unit_open (section_pull_Y (Hom.snd _ _))⟩

@[simp] theorem mem_chartXY (p : Point (Curve.over E S)) :
    p ∈ chartXY E S ↔ IsUnit (X E p.x.2) ∧ IsUnit (Y E p.x.2) := Iff.rfl

theorem chartXY_le (E : Geo) (S : Space) :
    chartXY E S ≤ chart E S true := inf_le_left

@[simp] theorem bc_chartXY (E : Geo) (g : Hom S T) :
    (bc E g).pre (chartXY E T) = chartXY E S := rfl

variable [CoordAPI]

theorem origin_mem_chartXY (E : Geo) (p : Point S) :
    (origin E S).point p ∈ chartXY E S := by
  simp

theorem cover_chartXY (p : Point (Curve.over E S)) :
    p ∈ chart E S false ∨ p ∈ chartXY E S :=
  or_iff_not_imp_left.mpr (fun h =>
    ⟨((coord p.x.2).nonunit h).1, (coord p.x.2).raw.isUnit_y h⟩)

theorem cover_chart (p : Point (Curve.over E S)) :
    ∃ r, p ∈ chart E S r := by
  rcases cover_chartXY p with h|h
  · exact ⟨false,h⟩
  · exact ⟨true,h.1⟩

end

/-- Point over the identity, bundled. -/
@[implicit_reducible]
def totalPt {R : LR} (p : Curve E R) : Point (Curve.over E (Spec R)) :=
  ⟨R, atPt p⟩

class GeometryAPI : Prop where
  qcs {E : Geo} {S : Space} [QCS S] (h : GoodOn E S) : QCS (Curve.over E S)
  qcs_spec (E : Geo) (A : Type) [CommRing A] [Smooth E A] : QCS (Curve.over E (Spec A))
  affine_chart [ThetaAPI] {E : Geo} {S : Space} [Affine S] (h : GoodOn E S) (r : Bool) :
    Affine (chart E S r).space
  affine_chartXY [ThetaAPI] {E : Geo} {S : Space} [Affine S] (h : GoodOn E S) :
    Affine (chartXY E S).space
  finiteType_chart [ThetaAPI] (E : Geo) (A : Type) [CommRing A] [Smooth E A] (r : Bool) :
    Algebra.FiniteType A (O (chart E (Spec A) r).space)
  free_chart [ThetaAPI] (E : Geo) (A : Type) [CommRing A] [Smooth E A] (r : Bool) :
    Module.Free A (O (chart E (Spec A) r).space)
  detectZero {E : Geo} {K : Type} [Field K] [Smooth E K]
      {s : Set (Curve E (LR.of K))} (hs : s.Infinite) :
    DetectZero (totalPt '' s)
  infinite (E : Geo) (K : Type) [Field K] [IsAlgClosed K] [Smooth E K] :
    Infinite (Curve E (LR.of K))
  detectClosed (E : Geo) (K : Type) [Field K] [IsAlgClosed K] [Smooth E K] :
    DetectClosed (Set.range (totalPt (E := E) (R := LR.of K)))

variable {K : Type} [Field K]

theorem detectZero_k [GeometryAPI] [IsAlgClosed K] [Smooth E K] :
    DetectZero (Set.range (totalPt (E := E) (R := LR.of K))) := by
  have := GeometryAPI.infinite E K
  rw [← Set.image_univ]
  exact GeometryAPI.detectZero Set.infinite_univ

variable [CoordAPI] [ThetaAPI]

open Filter

theorem hom_ext {f g : Hom S (Curve E)}
    {s : Set (Point S)} (hs : DetectZero s) (h : ∀ p ∈ s, f p.x = g p.x) :
    f = g := by
  refine Hom.ext _ _ (fun {R} x => ?_)
  let p : Point S := ⟨R,x⟩
  let L := (θ E).pull (f-g)
  let t := (L.frame p)⁻¹
  have ht : RegAt p (t.val * (f-g).val (Z E)) :=
    section_pull_Z (f-g) p
  have e := hs.eq ht RegAt.zero (Eventually.of_forall fun q hq => by simp [h q hq])
  rw [Val.mul_apply, Val.zero_apply] at e
  have u : IsUnit (t.val p.x) := t.isUnit.map (Val.eval p.x)
  exact sub_eq_zero.mp (Z_eq_zero.mp (u.mul_right_eq_zero.mp e))

theorem hom_ext_joint {A : Type} [CommRing A] {f g : Hom (Spec A) (Curve E)}
    {ι : Sort*} (e : ι → Spec A (LR.of K))
    (hjoint : ∀ a, (∀ i, e i a = 0) → a = 0)
    (h : ∀ i, f (e i) = g (e i)) : f = g :=
  hom_ext (DetectZero.spec_range e hjoint) (by rintro _ ⟨i,rfl⟩; exact h i)

end OAI.NumberTheory.BSD.AG.Curve
