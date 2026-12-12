module

public import OAI.AlgebraicGeometry.ZilberPink.FlagGeneration.CocycleAction.CrossedCocycle

/-!
# The conjugation action on crossed cocycles in coordinates
-/

@[expose] public section
noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink.FlagGeneration.CurveDetection.CocycleAction

open OAI.NumberTheory.Transcendence Set Filter _root_.Topology
open PeriodBounds MarkedSystems Matrix

variable {A n m l R : Type}

def stack (Z : A → Matrix n m R) : Matrix (A × n) m R :=
  of fun i j => Z i.1 i.2 j

variable [Ring R]

lemma stack_whole {S : Type} [CommRing S] [Algebra S R]
    {Z : A → Matrix n m R} (h : ∀ a, IntegralMatrix S (Z a)) : IntegralMatrix S (stack Z) :=
  (IntegralMatrix.iff _).mpr fun i _ => (IntegralMatrix.iff _).mp (h i.1) _ _

variable [DecidableEq A] [DecidableEq n]

def proj (n R : Type) [DecidableEq n] [Ring R] (a : A) : Matrix n (A × n) R :=
  (1 : Matrix (A × n) (A × n) R).submatrix (Prod.mk a) id

lemma proj_map {S : Type} [Ring S] (f : S →+* R) (a : A) :
    (proj n S a).map f = proj n R a := by
  ext i j
  simp [proj, Matrix.one_apply, apply_ite f]

variable [Fintype A] [Fintype n]

lemma proj_mul (M : Matrix (A × n) m R) (a : A) :
    proj n R a * M = M.submatrix (Prod.mk a) id := by
  ext i j
  exact congrFun (congrFun (Matrix.one_mul M) (a,i)) j

lemma unpack (Z : A → Matrix n m R) (a : A) : proj n R a * stack Z = Z a := by
  rw [proj_mul]; rfl

lemma proj_ext {M N : Matrix (A × n) m R}
    (h : ∀ a, proj n R a * M = proj n R a * N) : M = N := by
  ext ⟨a,i⟩ j
  have e := h a
  rw [proj_mul,proj_mul] at e
  exact congrFun (congrFun e i) j

lemma proj_vec (v : A × n → R) (a : A) (i) :
    (proj n R a *ᵥ v) i = v (a,i) :=
  congrFun (one_mulVec v) (a,i)

variable {G H : Type*} [Group G] [Group H]
  {p : G →* H} (u : A → p.ker) (ρ : G →* Matrix n n R)

def cob := stack (fun a => ρ (u a) - 1)

def run {ρ : G →* Matrix n n R} (Z : CrossedCocycle p ρ (A × n)) (g : G) :=
  stack (fun a => ρ g * Z.z (twist p g (u a)))

/-- Fox cocycle and action identities. -/
structure CocycleRepresentation extends CrossedCocycle p ρ (A × n) where
  base (a) : z (u a) = proj n R a
  cob_eq (k) : z k * cob u ρ = ρ k.val - 1
  run_eq (g k) : z k * run u toCrossedCocycle g = ρ g * z (twist p g k)

namespace CocycleRepresentation

omit [Fintype A] [DecidableEq A] in
lemma cob_whole {S : Type} [CommRing S] [Algebra S R] (h : ∀ g, IntegralMatrix S (ρ g)) :
    IntegralMatrix S (cob u ρ) :=
  stack_whole fun _ => (h _).sub IntegralMatrix.one

variable {ρ u} (D : CocycleRepresentation u ρ)

def rep : G →* Matrix (A × n) (A × n) R where
  toFun := run u D.toCrossedCocycle
  map_one' := proj_ext (fun a => by
    unfold run
    rw [unpack,map_one,Matrix.one_mul,Matrix.mul_one]
    rw [show twist p 1 (u a) = u a from Subtype.ext (show 1⁻¹ * _ * 1 = _ from by simp)]
    exact D.base a)
  map_mul' g h := proj_ext (fun a => by
    rw [← D.base, ← Matrix.mul_assoc, D.run_eq,D.run_eq,
      Matrix.mul_assoc,D.run_eq,twist_twice,map_mul,Matrix.mul_assoc])

lemma rep_apply (g) : D.rep g = stack (fun a => ρ g * D.z (twist p g (u a))) := rfl

lemma mul_cob (g) : D.rep g * cob u ρ = cob u ρ * ρ g := by
  refine proj_ext (fun a => ?_)
  rw [← D.base, D.rep_apply, ← Matrix.mul_assoc, show stack _ = run u D.toCrossedCocycle g from rfl,
    D.run_eq, Matrix.mul_assoc, D.cob_eq, ← Matrix.mul_assoc,D.cob_eq,
    Matrix.mul_sub, sub_mul, rho_twist]
  simp

lemma rep_ker (k : p.ker) : D.rep k = 1 + cob u ρ * D.z k := by
  refine proj_ext (fun a => ?_)
  have h := congrArg D.z (self_twist p (u a) k)
  rw [D.rule,D.rule] at h
  rw [D.rep_apply, unpack, Matrix.mul_add, Matrix.mul_one,
    ← Matrix.mul_assoc, ← D.base,D.cob_eq, Matrix.sub_mul, Matrix.one_mul]
  rw [← add_sub_assoc,h]
  abel

lemma rep_whole {S : Type} [CommRing S] [Algebra S R]
    (h : ∀ g, IntegralMatrix S (ρ g)) (hz : ∀ k, IntegralMatrix S (D.z k)) (g) : IntegralMatrix S (D.rep g) :=
  stack_whole fun a => (h g).mul (hz (twist p g (u a)))

variable {B : Type*} [Group B]
  (e : B ≃* FreeGroup A) (i : B →* p.ker)
  {Z : CrossedCocycle p ρ (A × n)} (hi : ∀ a, i (gen e a) = u a)
  (hz : ∀ a, Z.z (u a) = proj n R a)

include hi hz in
private lemma cobWords (b) : Z.z (i b) * cob u ρ = ρ (i b) - 1 :=
  (Z.post (cob u ρ)).eq_words (.delta p ρ) e i (fun a => by
    change Z.z _ * cob u ρ = _
    rw [hi,hz,cob,unpack]
    rfl) b

include hi hz in
private lemma runWords (g b) :
    Z.z (i b) * run u Z g = ρ g * Z.z (twist p g (i b)) :=
  (Z.post (run u Z g)).eq_words (Z.pre g) e i (fun a => by
    change Z.z _ * _ = _
    rw [hi,hz,run,unpack]
    rfl) b

lemma free (e : p.ker ≃* FreeGroup A) (ρ : G →* Matrix n n R) :
    Nonempty (CocycleRepresentation (gen e) ρ) := by
  obtain ⟨Z,h⟩ := CrossedCocycle.free p ρ e (proj n R)
  exact ⟨Z,h,cobWords e (.id _) (fun _ => rfl) h,runWords e (.id _) (fun _ => rfl) h⟩

lemma free_whole {S : Type} [CommRing S] [Algebra S R] {e : p.ker ≃* FreeGroup A}
    (D : CocycleRepresentation (gen e) ρ) (h : ∀ g, IntegralMatrix S (ρ g)) (k) : IntegralMatrix S (D.z k) :=
  D.toCrossedCocycle.whole h e (fun a => by
    rw [D.base]
    exact ⟨_,proj_map ..⟩) k

variable [TopologicalSpace G] [IsTopologicalGroup G]
  [TopologicalSpace R] [IsTopologicalRing R]

lemma cont (h : Continuous ρ) (c : Continuous D.z) : Continuous D.rep := by
  apply continuous_matrix
  rintro ⟨a,j⟩ k
  have cm := h.matrix_mul (c.comp ((continuous_twist p).comp
    (continuous_id.prodMk (continuous_const (y := u a)))))
  exact cm.matrix_elem j k

include hi hz in
lemma finish [T2Space R] (d : DenseRange i) (h : Continuous ρ) (c : Continuous Z.z) :
    ∃ D : CocycleRepresentation u ρ, D.toCrossedCocycle = Z := by
  refine ⟨⟨Z,hz,fun k => ?_,fun g k => ?_⟩,rfl⟩
  · induction k using d.induction_on with
    | hp =>
      exact isClosed_eq (c.matrix_mul continuous_const)
        ((h.comp continuous_subtype_val).sub continuous_const)
    | ih b => exact cobWords e i hi hz b
  · induction k using d.induction_on with
    | hp =>
      exact isClosed_eq (c.matrix_mul continuous_const)
        (continuous_const.matrix_mul
          (c.comp ((continuous_twist p).comp (continuous_const.prodMk continuous_id))))
    | ih b => exact runWords e i hi hz g b
