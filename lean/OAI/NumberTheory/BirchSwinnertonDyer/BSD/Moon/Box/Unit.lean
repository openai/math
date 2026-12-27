module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Moon.Box.BoxMap
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Moon.Box.Gen

/-!
# Unit box

For the cotensor, take the constant box of PMod p. Left unit map is the
inclusion of termwise primary torsion.
-/

public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Moon.Box

open Plate CategoryTheory Modular.Auto

/-- The constant PMod p in degree zero. -/
@[instance_reducible, expose]
def U (p : Nat.Primes) (X : Land) := constant X (PMod p)

variable {p : Nat.Primes} {X Y : Land}

section

variable (p)

theorem pull_U (f : Y ⟶ X) : pull f (U p X) = U p Y := rfl

theorem stalk_U (x : X.Pt) : (U p X).stalk x = Udg p := rfl

theorem gl_U (f : Y ⟶ X) (t : PMod p) : (U p X).Gl f (fun _ => t) :=
  constant.gl f t

variable (X)

@[simp] theorem rawSingle_U : (U p X).RawSingle 0 := constant_rawSingle X _
@[simp] theorem rawPrimary_U : RawPrimary p (U p X) := fun _ => primary_pmod
@[simp] theorem primary_U : Primary p (U p X) := (rawPrimary_U p X).primary
@[simp] theorem isDivisible_U : IsDivisible (U p X) := fun _ => divisible_pmod

end

namespace boxdot

variable {A B : Box X}

variable (p A) in
private theorem passes_unit :
    Passes (boxdot p (U p X) A) A (fun _ => dgCot.unit p _) := by
  intro Y f s hs
  refine gl_map_of_realizes (fun x => dgCot.unit p (A.stalk x)) (fun _ => map_add _)
    (fun _ z => ∃ n a, Killed p n a ∧ z = Cot.sym p n (PMod.gen n) a) ?_ ?_ f s hs
  · intro x P pure add z
    exact dgCot.induction_unit (motive := P) z
      (fun _ _ _ ha _ => pure _ ⟨_,_,ha,rfl⟩) add
  · rintro Z g P k z _ ⟨n,a,ha,rfl⟩
    refine (pull g A).realizeKilled p n (fun z a => P z (Cot.sym p n (PMod.gen n) a)) ?_
      z a ha
    intro W i hi a ha
    have h : A.Gl (i ≫ g) a := a.gl
    exact k i hi _ ⟨(gl_U p _ _).dot_sym h (fun _ => killed_gen) (kill_at ha),
      h.congr fun z => (dgCot.unit_gen (kill_at ha z)).symm⟩

variable (p A) in
/-- Raw left unit map. -/
def unit : (boxdot p (U p X) A).raw A :=
  raw.ofHom (fun _ => dgCot.unit p _) (passes_unit p A)

theorem closed_unit : (unit p A).Closed 0 := raw.closed_ofHom ..

theorem unit_apply (x : X.Pt) :
    unit p A x = DG.iHom.ofHom (dgCot.unit p (A.stalk x)) := by rfl

theorem rp_unit (f : Y ⟶ X) : rp f (unit p A) = unit p (pull f A) := by rfl

theorem monic_unit : (unit p A).Monic := fun _ => dgCot.unit_injective

theorem mem_range_unit {x : X.Pt} {a : A.stalk x} :
    a ∈ Set.range (unit p A x) ↔ Tors p a := dgCot.mem_range_unit

theorem bij_unit (h : RawPrimary p A) : (unit p A).Bij :=
  monic_unit.bij (fun x a => mem_range_unit.mpr (h x a))

theorem unit_natural (u : A.raw B) :
    (unit p B).comp (whiskerLeft p (U p X) u) = u.comp (unit p A) := by
  refine raw.ext' fun x z => ?_
  simp only [raw.comp_apply, DG.iHom.comp_apply, unit_apply, whiskerLeft_apply]
  exact dgCot.unit_whiskerLeft (u x) z

end boxdot

/-! ## Integers in ℤ_p as central operators on U -/

variable (p X) in
/-- Scalar action, as raw map. -/
def uScale (r : ℤ_[p]) : (U p X).raw (U p X) :=
  constant.map X (DistribSMul.toAddMonoidHom _ r)

theorem closed_uScale (r : ℤ_[p]) : (uScale p X r).Closed 0 :=
  constant.closed_map X _

@[simp] theorem uScale_apply (r : ℤ_[p]) (x : X.Pt) (a : PMod p) :
    uScale p X r x a = r • a := by rfl

theorem rp_uScale (f : Y ⟶ X) (r : ℤ_[p]) :
    rp f (uScale p X r) = uScale p Y r := by rfl

@[simp] theorem uScale_zero : uScale p X 0 = 0 :=
  raw.ext' fun _ (a : PMod p) => zero_smul ℤ_[p] a

@[simp] theorem uScale_one : uScale p X 1 = rid _ :=
  raw.ext' fun _ (a : PMod p) => one_smul ℤ_[p] a

theorem uScale_add (r s : ℤ_[p]) :
    uScale p X (r+s) = uScale p X r + uScale p X s :=
  raw.ext' fun _ (a : PMod p) => add_smul r s a

theorem uScale_mul (r s : ℤ_[p]) :
    uScale p X (r*s) = (uScale p X r).comp (uScale p X s) :=
  raw.ext' fun _ (a : PMod p) => mul_smul r s a

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Moon.Box
