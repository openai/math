module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Support.Grid
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Precision.Matrix
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Vol.Ban.Dilate
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Realization.Rigid.Fragment
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Probe.Up.UpSat

/-!
## Fresh tests: arbitrary positive coordinate bounds and projection

Exhausting by bounded tests.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Realization.Rigid
open _root_.CategoryTheory CategoryTheory Probe RAb P3.Mask P3.Vol P3.Support P3.Precision
open scoped ENNReal
variable (R : Realization)


abbrev Linear {m : Type} [Finite m] (L : (R.W.arch.pow m).obj.Part) :=
  ∀ a : ℝ, 0 < a → (R.W.arch.pow m).dilate a L ≤ L

abbrev Standard {m : Type} [Finite m] :=
  ((R.grid.kit R.W.finite).atArity m).Standard

/-- Bounded output, through a standard relation with
some positive coordinate bounds. -/
def Test (A : R.W.arch.obj.Part) : Prop :=
  A ≤ R.W.arch.ball 2 ∧
    ∃ (m : Type) (_ : Finite m) (L : (R.W.arch.pow m).obj.Part)
      (i : m) (w : m → R.W.arch.obj.Part),
      Linear R L ∧ Standard R L ∧
      (∀ j, w j = ⊤ ∨ ∃ r > 0, w j = R.W.arch.ball r) ∧
      A = (L ⊓ Part.pi w).image (proj _ i)

def Fresh (E : Set ℝ) (A : R.W.arch.obj.Part) : Prop :=
  Test R A ∧ Fixed R.axis R.archAction.toAction.partPerm Eᶜ A

abbrev cage {m : Type} (r : m → ℝ) := Part.pi fun j => R.W.arch.ball (r j)

def CutBounded (A : R.W.arch.obj.Part) : Prop :=
  ∃ (m : Type) (_ : Finite m) (L : (R.W.arch.pow m).obj.Part) (i : m) (r : m → ℝ),
    Linear R L ∧ Standard R L ∧ (∀ j, 0 < r j) ∧
    A = (L ⊓ cage R r).image (proj _ i)

variable {R} {P₀ : R.W.arch.obj.Part}

theorem Test.exhaust (h : Test R P₀) :
    ∃ S : Set.Ioi (0:ℝ) → R.W.arch.obj.Part, (P₀ = ⨆ r, S r) ∧ ∀ r, CutBounded R (S r) := by
  obtain ⟨m,fin,L,i,w,h,d,f,e⟩ := h.2
  rw [e]
  refine ⟨fun r => (L ⊓ Part.pi w ⊓ (R.W.arch.pow m).ball r).image (proj _ i),?_,?_⟩
  · rw [← Part.image_iSup, Tables.cut_exhaust]
  intro r
  have s (j) : ∃ t > 0, w j ⊓ R.W.arch.ball r = R.W.arch.ball t := by
    rcases f j with e | ⟨t,p,e⟩
    · exact ⟨_,r.property,by rw [e,top_inf_eq]⟩
    rw [e]
    rcases le_total t r with le|le
    · exact ⟨_,p,inf_eq_left.mpr (R.W.arch.gauge.ball_mono le)⟩
    · exact ⟨_,r.property,inf_eq_right.mpr (R.W.arch.gauge.ball_mono le)⟩
  choose t p e using s
  refine ⟨m,fin,L,i,t,h,d,p,?_⟩
  have eq : Part.pi w ⊓ (R.W.arch.pow m).ball r = cage R t := by
    ext U x
    rw [Ban.pi_ball_eq, Part.inf_apply, Part.pi_apply, Part.pi_apply, cage, Part.pi_apply]
    simp_rw [← e,Part.inf_apply,forall_and]
  dsimp only
  rw [inf_assoc,eq]

variable {m : Type} [Finite m]

theorem cage_dilate (r : m → ℝ) {a : ℝ} (ha : 0 ≤ a) :
    (R.W.arch.pow m).dilate a (cage R r) = cage R (fun j => a*r j) := by
  let f : R.W.arch.obj ⟶ R.W.arch.obj := R.W.arch.real.scalar a
  change (Part.pi _).image (piMap (fun _ => f)) = Part.pi _
  rw [Part.image_piMap]
  exact congrArg Part.pi (funext fun j => R.W.arch.dilate_ball ha (r j))

theorem Linear.eq {L : (R.W.arch.pow m).obj.Part} (h : Linear R L) {a : ℝ} (ha : 0 < a) :
    (R.W.arch.pow m).dilate a L = L := by
  have e := (R.W.arch.pow m).dilate_mono a (h _ (inv_pos.mpr ha))
  rw [← Ban.dilate_mul, mul_inv_cancel₀ ha.ne', Ban.dilate_one] at e
  exact le_antisymm (h _ ha) e

theorem CutBounded.dilate (h : CutBounded R P₀) {a : ℝ} (ha : 0 < a) :
    CutBounded R (R.W.arch.dilate a P₀) := by
  obtain ⟨m,fin,L,i,r,d,s,p,rfl⟩ := h
  refine ⟨m,fin,L,i,_,d,s,fun j => mul_pos ha (p j),?_⟩
  exact ((R.W.arch.pow m).dilate_image _ (Ban.π _ i) a).trans
    (by rw [Ban.dilate_inf,d.eq ha,cage_dilate _ ha.le]; rfl)

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Realization.Rigid
