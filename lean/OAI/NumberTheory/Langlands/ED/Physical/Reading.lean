module

public import OAI.NumberTheory.Langlands.ED.Physical.Bridge
public import OAI.NumberTheory.Langlands.ED.Physical.Halcyon
import OAI.NumberTheory.Langlands.ED.AnomalyBasic
import OAI.NumberTheory.Langlands.ED.AnomalyProof

@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands.ED.Physical

open ArithmeticIntersections
open scoped ComplexConjugate

variable {d e f : Type} [Fintype d] [Fintype e] [Fintype f]
variable [Division] {R : Arith} {s : Scalar R}

/-- A test family (arbitrary completed domains), with tangent normalization. -/
structure Probes (s : Scalar R) (p : Tests R) : Prop where
  plumb q : Plumb s (p q)
  cycles : Cycles s (bank p)
  tangent : Tangent s p

/-- The quaternion form on a horizontal family, for coordinate system t. -/
def table (s : Scalar R) (t : Tint) (A : Diagram d R.B) (x y : d → ℂ) : Label :=
  tint t (horiz s A x y)

/-- Read contractions in a fixed orientation. -/
structure Reading (s : Scalar R) (p : Tests R) (t : Tint) : Prop where
  valid : s.Valid
  sunny {d : Type} [Fintype d] {A : Diagram d R.B} (ha : s.Horizontal A) :
    Sunny (table s t A)
  horizontal {d : Type} [Fintype d] {A : Diagram d R.B} (ha : s.Horizontal A)
      (x y : d → ℂ) (q : Labels) (W : Matrix d d ℂ) :
      let P := pair s (p q) ⟨Set.univ,A⟩
      shotAt x y P.rk W = 0 ∧
      shotAt x y P.deg W / brank (A 0) = (q.val * table s t A x y).halo
  vertical {d : Type} [Fintype d] {X : Cargo R d} (h : s.Vertical X.D X.A)
      (x y : d → ℂ) (q : Labels) :
      shot x y (pair s (p q) X).rk = (q.val * tint t (vert s X x y)).halo

variable [Division.Laws] [PencilExtension.{0}]

omit [Division.Laws] in
lemma Voyager.probes (v : s.Valid) {p : Tests R} (h : Voyager s p) : Probes s p :=
  ⟨fun q => (h.test q).plumb,h.cycles,(tangent_criterion ⟨h.test,h.cycles⟩ v).mpr h⟩

variable [R.Coherent]

theorem Probes.read (v : s.Valid) {p : Tests R} (h : Probes s p) :
    ∃ t, Reading s p t := by
  let := anomalyAPI
  obtain ⟨u,g,c,k⟩ := surface v p h.plumb
  obtain ⟨t,a⟩ := ((tangent_criterion (c.mp h.cycles) v).mp (k.mp h.tangent)).orientation v
  change Halcyon s u t at a
  refine ⟨t,v,fun ha => (Physical.sunny v ha).tinted t,?_,?_⟩
  · intro d _ A ha x y q W
    have j := (g q).jointly v (horiz_deep ha).refl
    dsimp only
    rw [← j.rank v,← j.degree v]
    exact a.horizontalAt v q ha x y W
  · intro d _ X hx x y q
    have j := (g q).jointly v (vert_deep hx).refl
    rw [← j.rank v]
    exact a.vertical q X hx x y

def noTint : Tint := ⟨1,norm_one⟩

omit [Division] [Division.Laws] [PencilExtension.{0}] in
lemma tint_noTint (q) : tint noTint q = q := by simp [tint,noTint]

omit [Division] [Division.Laws] [PencilExtension.{0}] in
lemma glow_noTint {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] (Q : QuatStr E) :
    glow Q noTint = Q := by
  have inj : Function.Injective (QuatStr.J (E := E)) := by
    rintro ⟨x,hx⟩ ⟨y,hy⟩ h
    change x = y at h
    subst y
    rfl
  apply inj
  ext
  rw [glow_J]
  exact one_smul ℂ _

theorem IsPhysical.read (v : s.Valid) {p : Tests R} (h : IsPhysical s p) :
    Reading s p noTint := by
  let := anomalyAPI
  refine ⟨v,fun ha => (Physical.sunny v ha).tinted _,?_,?_⟩
  · intro d _ A ha x y q W
    simpa only [table,tint_noTint] using h.horizontalAt v q ha x y W
  · intro d _ X hx x y q
    simpa only [tint_noTint] using h.vertical q X hx x y

variable (v : s.Valid) (t : Tint) {A : Diagram d R.B} {B : Diagram e R.B}
variable (ha : s.Horizontal A) (hb : s.Horizontal B)
include v ha hb

omit [R.Coherent] in
lemma table_compare {L : Matrix d e GaussRat} (c : Compares Set.univ A Set.univ B L)
    (x y : d → ℂ) :
    table s t A x y = table s t B (rowAct L x) (rowAct L y) := by
  simp only [table,horiz,ha.gram_compare v hb c,ha.homega_compare v hb c]

lemma table_product {X} (h : s.Product A B X) :
    (∀ x y, table s t X (leftRow x) (leftRow y) = table s t A x y) ∧
    (∀ x y, table s t X (rightRow x) (rightRow y) = table s t B x y) :=
  ⟨fun _ _ => by simp only [table,horiz,ha.gram_left v hb h,ha.homega_left v hb h],
    fun _ _ => by simp only [table,horiz,ha.gram_right v hb h,ha.homega_right v hb h]⟩

end OAI.NumberTheory.Langlands.ED.Physical
