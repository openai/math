module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.LocalEps.Trio
public import Mathlib.LinearAlgebra.Pi

/-!
# Products of trios

`Trio.pi A`: product complex of `A i`. Comes with the expected
cohomology identification `piH0` etc.; e.g. to compute an
`x : (pi A).H1`, compute
`piH1 A x i` for each `i`, which simplifies to `(proj A i).h1 x`.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.LocalEps

namespace Trio

open Function

variable {R S : Type} [CommRing R] [CommRing S] {σ : R →+* S}
  {ι : Type}

section
variable (A : ι → Trio R)

/-- Product. -/
abbrev pi : Trio R where
  X0 := ∀ i, (A i).X0
  X1 := ∀ i, (A i).X1
  X2 := ∀ i, (A i).X2
  d0 := .piMap fun i => (A i).d0
  d1 := .piMap fun i => (A i).d1
  sq _ := funext fun i => (A i).sq _

@[simp] lemma pi_d0 (x i) : (pi A).d0 x i = (A i).d0 (x i) := rfl

@[simp] lemma pi_d1 (x i) : (pi A).d1 x i = (A i).d1 (x i) := rfl

def proj (i) : Hom (pi A) (A i) where
  f0 := .proj i
  f1 := .proj i
  f2 := .proj i
  comm0 _ := rfl
  comm1 _ := rfl

@[simp] lemma proj_f0 (i x) : (proj A i).f0 x = x i := rfl

@[simp] lemma proj_f1 (i x) : (proj A i).f1 x = x i := rfl

@[simp] lemma proj_f2 (i x) : (proj A i).f2 x = x i := rfl

/-! ### Cohomology -/

def piH0 : (pi A).H0 ≃ₗ[R] ∀ i, (A i).H0 :=
  { (LinearMap.pi fun i => (proj A i).h0) with
    invFun := fun x => ⟨fun i => (x i).1, funext fun i => (x i).2⟩
    left_inv _ := rfl
    right_inv _ := rfl }

def piZ : (pi A).Z ≃ₗ[R] ∀ i, (A i).Z :=
  { (LinearMap.pi fun i => (proj A i).z) with
    invFun := fun x => ⟨fun i => (x i).1, funext fun i => (x i).2⟩
    left_inv _ := rfl
    right_inv _ := rfl }

def piH1 : (pi A).H1 ≃ₗ[R] ∀ i, (A i).H1 :=
  LinearEquiv.ofBijective (LinearMap.pi fun i => (proj A i).h1) (by
    constructor
    · rw [injective_iff_map_eq_zero]
      intro x
      obtain ⟨x, rfl⟩ := (pi A).q1_surjective x
      intro h
      choose a ha using fun i => (A i).q1_eq_zero.mp (show (A i).q1 ((proj A i).z x) = 0 from congrFun h i)
      exact (pi A).q1_eq_zero.mpr ⟨a, funext ha⟩
    · intro y
      choose x hx using fun i => (A i).q1_surjective (y i)
      exact ⟨(pi A).q1 ((piZ A).symm x), funext hx⟩)

def piH2 : (pi A).H2 ≃ₗ[R] ∀ i, (A i).H2 :=
  LinearEquiv.ofBijective (LinearMap.pi fun i => (proj A i).h2) (by
    constructor
    · rw [injective_iff_map_eq_zero]
      intro x
      obtain ⟨x, rfl⟩ := (pi A).q2_surjective x
      intro h
      choose a ha using fun i => (A i).q2_eq_zero.mp (show (A i).q2 (x i) = 0 from congrFun h i)
      exact (pi A).q2_eq_zero.mpr ⟨a, funext ha⟩
    · intro y
      choose x hx using fun i => (A i).q2_surjective (y i)
      exact ⟨(pi A).q2 x, funext hx⟩)

@[simp] lemma piZ_apply (x i) : piZ A x i = (proj A i).z x := rfl

@[simp] lemma piH0_apply (x i) : piH0 A x i = (proj A i).h0 x := rfl

@[simp] lemma piH1_apply (x i) : piH1 A x i = (proj A i).h1 x := rfl

@[simp] lemma piH2_apply (x i) : piH2 A x i = (proj A i).h2 x := rfl

@[simp] lemma proj_piZ_symm (x i) : (proj A i).z ((piZ A).symm x) = x i := rfl

@[simp] lemma proj_piH0_symm (x i) : (proj A i).h0 ((piH0 A).symm x) = x i :=
  congrFun ((piH0 A).apply_symm_apply x) i

@[simp] lemma proj_piH1_symm (x i) : (proj A i).h1 ((piH1 A).symm x) = x i :=
  congrFun ((piH1 A).apply_symm_apply x) i

@[simp] lemma proj_piH2_symm (x i) : (proj A i).h2 ((piH2 A).symm x) = x i :=
  congrFun ((piH2 A).apply_symm_apply x) i

end

/-! ### Maps to the product -/

def slpi {X : Type} {Y : ι → Type} [AddCommGroup X] [Module R X]
    [∀ i, AddCommGroup (Y i)] [∀ i, Module S (Y i)]
    (f : ∀ i, X →ₛₗ[σ] Y i) :
    X →ₛₗ[σ] ∀ i, Y i where
  toFun x i := f i x
  map_add' x y := funext fun i => map_add (f i) x y
  map_smul' r x := funext fun i => (f i).map_smulₛₗ r x

variable {A : ι → Trio R} {B : ι → Trio S}

section
variable {C : Trio R} (f : ∀ i, Map σ C (B i))

def lift : Map σ C (pi B) where
  f0 := slpi fun i => (f i).f0
  f1 := slpi fun i => (f i).f1
  f2 := slpi fun i => (f i).f2
  comm0 x := funext fun i => (f i).comm0 x
  comm1 x := funext fun i => (f i).comm1 x

lemma proj_lift (i) : (proj B i).comp (lift f) = f i := by ext <;> rfl

@[simp] lemma lift_f0 (x i) : (lift f).f0 x i = (f i).f0 x := rfl

@[simp] lemma lift_h0 (x i) : (proj B i).h0 ((lift f).h0 x) = (f i).h0 x := by
  rw [← Map.comp_h0, proj_lift]

@[simp] lemma lift_f1 (x i) : (lift f).f1 x i = (f i).f1 x := rfl

@[simp] lemma lift_h1 (x i) : (proj B i).h1 ((lift f).h1 x) = (f i).h1 x := by
  rw [← Map.comp_h1, proj_lift]

@[simp] lemma lift_f2 (x i) : (lift f).f2 x i = (f i).f2 x := rfl

@[simp] lemma lift_h2 (x i) : (proj B i).h2 ((lift f).h2 x) = (f i).h2 x := by
  rw [← Map.comp_h2, proj_lift]

@[simp] lemma lift_z (x i) : (proj B i).z ((lift f).z x) = (f i).z x := rfl

end

section
variable (f : ∀ i, Map σ (A i) (B i))

def piMap : Map σ (pi A) (pi B) :=
  lift fun i => (f i).comp (proj A i)

@[simp] lemma piMap_f0 (x i) : (piMap f).f0 x i = (f i).f0 (x i) := rfl

@[simp] lemma piMap_h0 (x i) :
    (proj B i).h0 ((piMap f).h0 x) = (f i).h0 ((proj A i).h0 x) := by
  rw [piMap, lift_h0, Map.comp_h0]

@[simp] lemma piMap_f1 (x i) : (piMap f).f1 x i = (f i).f1 (x i) := rfl

@[simp] lemma piMap_h1 (x i) :
    (proj B i).h1 ((piMap f).h1 x) = (f i).h1 ((proj A i).h1 x) := by
  rw [piMap, lift_h1, Map.comp_h1]

@[simp] lemma piMap_f2 (x i) : (piMap f).f2 x i = (f i).f2 (x i) := rfl

@[simp] lemma piMap_h2 (x i) :
    (proj B i).h2 ((piMap f).h2 x) = (f i).h2 ((proj A i).h2 x) := by
  rw [piMap, lift_h2, Map.comp_h2]

@[simp] lemma piMap_z (x i) : (proj B i).z ((piMap f).z x) = (f i).z ((proj A i).z x) := rfl

lemma piMap_quasi (h : ∀ i, (f i).Quasi) : (piMap f).Quasi where
  bij0 := by
    have e : piH0 B ∘ (piMap f).h0 = Pi.map (fun i => (f i).h0) ∘ piH0 A :=
      funext fun x => funext fun i => piMap_h0 f x i
    rw [← (piH0 B).bijective.of_comp_iff', e, (piH0 A).bijective.of_comp_iff]
    exact Bijective.piMap fun i => (h i).bij0
  bij1 := by
    have e : piH1 B ∘ (piMap f).h1 = Pi.map (fun i => (f i).h1) ∘ piH1 A :=
      funext fun x => funext fun i => piMap_h1 f x i
    rw [← (piH1 B).bijective.of_comp_iff', e, (piH1 A).bijective.of_comp_iff]
    exact Bijective.piMap fun i => (h i).bij1
  bij2 := by
    have e : piH2 B ∘ (piMap f).h2 = Pi.map (fun i => (f i).h2) ∘ piH2 A :=
      funext fun x => funext fun i => piMap_h2 f x i
    rw [← (piH2 B).bijective.of_comp_iff', e, (piH2 A).bijective.of_comp_iff]
    exact Bijective.piMap fun i => (h i).bij2

end

section
variable [DecidableEq ι] (A) (i : ι)

def single : Hom (A i) (pi A) where
  f0 := LinearMap.single R (fun j => (A j).X0) i
  f1 := LinearMap.single R (fun j => (A j).X1) i
  f2 := LinearMap.single R (fun j => (A j).X2) i
  comm0 x := (Pi.single_op (fun j => (A j).d0) (fun _ => map_zero _) i x).symm
  comm1 x := (Pi.single_op (fun j => (A j).d1) (fun _ => map_zero _) i x).symm

@[simp] lemma single_f0 (x) : (single A i).f0 x = Pi.single i x := rfl

@[simp] lemma single_f1 (x) : (single A i).f1 x = Pi.single i x := rfl

@[simp] lemma single_f2 (x) : (single A i).f2 x = Pi.single i x := rfl

@[simp] lemma single_h0 (x j) :
    (proj A j).h0 ((single A i).h0 x) = (Pi.single i x : ∀ j, (A j).H0) j :=
  Subtype.ext (Pi.apply_single (fun i (x : (A i).H0) => x.val) (fun _ => rfl) i x j).symm

@[simp] lemma single_z (x j) :
    (proj A j).z ((single A i).z x) = (Pi.single i x : ∀ j, (A j).Z) j :=
  Subtype.ext (Pi.apply_single (fun i (x : (A i).Z) => x.val) (fun _ => rfl) i x j).symm

@[simp] lemma single_h1 (x j) :
    (proj A j).h1 ((single A i).h1 x) = (Pi.single i x : ∀ j, (A j).H1) j := by
  obtain ⟨x, rfl⟩ := (A i).q1_surjective x
  rw [Map.h1_q1, Map.h1_q1, single_z]
  exact Pi.apply_single (fun i => (A i).q1) (fun _ => map_zero _) i x j

@[simp] lemma single_h2 (x j) :
    (proj A j).h2 ((single A i).h2 x) = (Pi.single i x : ∀ j, (A j).H2) j := by
  obtain ⟨x, rfl⟩ := (A i).q2_surjective x
  rw [Map.h2_q2, Map.h2_q2, single_f2]
  exact Pi.apply_single (fun i => (A i).q2) (fun _ => map_zero _) i x j

lemma single_piMap (f : ∀ i, Map σ (A i) (B i)) :
    (single B i).comp (f i) = (piMap f).comp (single A i) := by
  apply Map.ext
  · exact LinearMap.ext fun x => Pi.single_op (fun j => (f j).f0) (fun _ => map_zero _) i x
  · exact LinearMap.ext fun x => Pi.single_op (fun j => (f j).f1) (fun _ => map_zero _) i x
  · exact LinearMap.ext fun x => Pi.single_op (fun j => (f j).f2) (fun _ => map_zero _) i x

end

end Trio
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.LocalEps
