module

public import OAI.NumberTheory.Langlands.AG.KBase
public import OAI.NumberTheory.Langlands.AG.BComplex.Homology
import OAI.NumberTheory.Langlands.AG.BComplex.Cone

/-!
# Maps from a cell and the homology criterion
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

noncomputable section
namespace OAI.NumberTheory.Langlands.AG

open Fluid BComplex Function

namespace Net.K
variable {k : Type} [CommRing k] {A B C : CommAlgCat.{0} k}
  {P : BComplex A} {Q : BComplex B} {R : BComplex C}
  {φ : A ⟶ B} {ψ : B ⟶ C} {n : ℤ}

def runH (a : ArrK P Q) (n : ℤ) : P.H n → Q.H n := (rep a.el).H n

def onH (a : ArrK P Q) (e : ⌊a⌋ₐ = φ) (n : ℤ) : P.H n →ₛₗ[ring φ] Q.H n where
  toFun := runH a n
  map_add' := ((rep a.el).H n).map_add
  map_smul' := by cases e; exact ((rep a.el).H n).map_smulₛₗ

lemma onH_apply (a : ArrK P Q) (e : ⌊a⌋ₐ = φ) (x) : onH a e n x = runH a n x := rfl

lemma runH_hit (φ : A ⟶ B) (f : Map (ring φ) P Q) (x) :
    runH (hit φ f) n x = f.H n x := (rep_send _ _).H _

lemma onH_hit (φ : A ⟶ B) (f : Map (ring φ) P Q) :
    onH (hit φ f) (base_hit ..) n = f.H n := LinearMap.ext fun _ => runH_hit ..

lemma runH_comp (a : ArrK P Q) (b : ArrK Q R) (x) :
    runH (a ≫ₐ b) n x = runH b n (runH a n x) := by
  obtain ⟨_, _, rfl⟩ := hit_repr a
  obtain ⟨_, _, rfl⟩ := hit_repr b
  erw [hit_comp, runH_hit, runH_hit, runH_hit]; exact comp_H ..

def act (φ : A ⟶ B) (x : P.H n) : maps φ P Q →ₗ[B] Q.H n where
  toFun u := runH (launch u) _ x
  map_add' := add_of_send (F := fun u => runH (launch u) _ x) (by
    intro f g i e
    obtain ⟨y, h, rfl⟩ := exists_cl x
    simp only [launch_send, runH_hit, Map.H_cl]
    unfold cl
    rw [← map_add]
    exact congrArg _ (Subtype.ext (e y)))
  map_smul' b := smul_of_send (P := P) (Q := Q) (φ := φ)
    (F := fun u => runH (launch u) _ x) (G := (b • ·)) (by
    intro f g e
    obtain ⟨y, h, rfl⟩ := exists_cl x
    simp only [launch_send, runH_hit, Map.H_cl]
    unfold cl
    rw [← map_smul]
    exact congrArg _ (Subtype.ext (e y)))

variable {F : ModuleCat.{0} A}

set_option backward.isDefEq.respectTransparency.types false in
lemma from_cell (φ : A ⟶ B) (p : Module.Projective A F) (f : F →ₛₗ[ring φ] Q.H n) :
    ∃ a : ArrK (single F n) Q, ⌊a⌋ₐ = φ ∧ ∀ x, runH a n (singleH F n x) = f x := by
  obtain ⟨g, e⟩ := lift_semilinear (N := ModuleCat.of B _) p (Q.cls n) f (fun x => by
    obtain ⟨y, h, u⟩ := exists_cl (f x)
    exact ⟨⟨y, h⟩, u⟩)
  let u : Map (ring φ) (single F n) Q := {
    m := (Q.cycles n).subtype.comp g
    p_m := by
      intro i x
      refine (Cy.deg (g x).property |>.p i).trans ?_
      simp only [single]
      split; rfl; simp
    d_m := fun x => (Cy.d (g x).property).trans (map_zero _).symm }
  refine ⟨hit φ u, rfl, fun x => (runH_hit ..).trans ?_⟩
  exact e x

set_option backward.isDefEq.respectTransparency.types false in
lemma cell_ext (p : Module.Projective A F) {a b : ArrK (single F n) Q}
    (e : ⌊a⌋ₐ = ⌊b⌋ₐ)
    (h : ∀ x, runH a n (singleH F n x) = runH b n (singleH F n x)) :
    a = b := by
  obtain ⟨φ, g, rfl⟩ := hit_repr b
  obtain ⟨f, rfl⟩ := exists_hit a (φ := φ) e
  simp only [runH_hit] at h
  obtain ⟨s, r⟩ := lift_semilinear p Q.d (f.m - g.m) (fun x =>
    (cl_eq (h := (single_cy F n x).map f) (g := (single_cy F n x).map g)).mp (h x))
  refine (hit_eq φ).mpr ⟨(Q.p (n-1)).comp s, ?_, ?_⟩
  · intro i x
    erw [LinearMap.comp_apply, Q.p_p]
    simp only [single, show i = n-1 ↔ i+1=n by omega]
    split
    · rfl
    · simp
  · intro x
    simp only [single, LinearMap.comp_apply, LinearMap.zero_apply, map_zero, add_zero]
    rw [← Q.p_d, r, LinearMap.sub_apply, map_sub, f.p_m, g.p_m]
    simp [single]

abbrev bead (A : CommAlgCat.{0} k) (n : ℤ) := single (ModuleCat.of A A) n

def probe (φ : A ⟶ B) (n : ℤ) : maps φ (bead A n) Q →ₗ[B] Q.H n :=
  act φ (singleH (ModuleCat.of A A) n (1 : A))

lemma probe_bc (φ : A ⟶ B) (n : ℤ) : IsBC (probe (Q := Q) φ n) := by
  let F := ModuleCat.of A A
  have p : Module.Projective A F := inferInstanceAs (Module.Projective A A)
  let f (u : maps φ (bead A n) Q) :=
    (onH (launch u) (base_launch _) n).comp (singleH F n).toLinearMap
  rw [IsBC.bijective_iff]
  constructor
  · intro u v e
    change f u (1 : A) = f v (1 : A) at e
    refine launch_injective (cell_ext p rfl fun x => ?_)
    change f u x = f v x
    rw [show x = (x : A) • (1 : A) from (mul_one _).symm]
    erw [LinearMap.map_smulₛₗ, LinearMap.map_smulₛₗ, e]
  · intro y
    let g : A →ₛₗ[ring φ] Q.H n := {
      toFun := fun x => ring φ x • y
      map_add' := by intros; simp [add_smul]
      map_smul' := by intros; simp [mul_smul] }
    obtain ⟨a, e, h⟩ := from_cell φ p g
    obtain ⟨m, rfl⟩ := exists_hit a e
    exact ⟨send φ m, (h (1 : A)).trans (show ring φ 1 • y = y by simp)⟩

/-- Homology follows flat cartesian maps. -/
lemma onH_bc (a : ArrK P Q) (e : ⌊a⌋ₐ = φ) (ff : FF φ) (h : Cart a) (n) :
    IsBC (onH a e n) := by
  let p : (bead A n).IsPerf := FiniteProjective.of_instances A A
  apply (probe_bc (Q := P) (𝟙 A) n).of_comp
  have eq : (onH a e n).comp (probe (𝟙 A) n) =
      (probe φ n).comp (post a e (Category.id_comp _)) := by
    refine LinearMap.ext fun x => ?_
    let v := singleH (ModuleCat.of A A) n (1 : A)
    change runH a n (runH (launch x) n v) =
      runH (launch (post a e (Category.id_comp _) x)) n v
    rw [launch_post, runH_comp]
  rw [eq]
  exact (probe_bc ..).comp (post_bc p _ _ _ ff h)

lemma move (p : P.IsPerf) (φ : A ⟶ B) :
    ∃ Q, ∃ a : ArrK P Q, ⌊a⌋ₐ = φ ∧ Cart a ∧ Q.IsPerf := by
  obtain ⟨Q, f, hf⟩ := exists_bc P (ring φ)
  exact ⟨Q, hit φ f, rfl, (hit_cart ..).mpr (isCart_of_isBC hf), p.baseChange hf⟩

set_option backward.isDefEq.respectTransparency.types false in
lemma cart_of_onH (a : ArrK P Q) (e : ⌊a⌋ₐ = φ) (ff : FF φ)
    (p : P.IsPerf) (q : Q.IsPerf) (h : ∀ n, IsBC (onH a e n)) :
    Cart a := by
  obtain ⟨Y, u, m, c, y⟩ := move p φ
  obtain ⟨b, d, t⟩ := c.lift (𝟙 B) a (by rw [e, m, Category.comp_id])
  obtain ⟨f, rfl⟩ := exists_hit b d
  change Hom Y Q at f
  rw [← t]
  refine c.comp ((hit_cart ..).mpr (Map.IsEqv.cart (Map.QI.eqv ?_ y.projective q.projective)))
  intro n
  apply IsBC.bijective_iff.mp
  apply (onH_bc u m ff c n).of_comp
  have eq : (f.H n).comp (onH u m n) = onH a e n :=
    LinearMap.ext fun x => by rw [LinearMap.comp_apply, onH_apply, onH_apply,
      ← t, runH_comp, runH_hit]; rfl
  rw [eq]
  exact h n

end Net.K
end OAI.NumberTheory.Langlands.AG
