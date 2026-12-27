module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Vol.Ban.Basic
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Vol.Ban.ArrowRank
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Log.LogDefs

/-!
# Rank of matrices over a ring with a Banach realization

Evaluate on raw free objects to define the rank. For maps between raw
projectives the rank of the evaluated map equals the rank of its matrix;
similarly for scalars. Completeness in the endomorphism case is treated
separately.
-/

public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Vol.Ban
open CategoryTheory BSD.Log
universe u
variable {P : Probe.{u}} [P.Saturated] {𝕜 : Type} [RCLike 𝕜] {R : Type*} [Ring R]
variable {W : Ban 𝕜 P} (ρ : R →+* End W)

private abbrev matrixHom {m n : Shape} (x : Matrix m n R) : Raw.free R n ⟶ Raw.free R m :=
  Raw.hom x (Matrix.mul_one x) (Matrix.one_mul x)

variable {m n k : Type} [Fintype m] [Fintype n] [Fintype k]

private def via (x : Matrix m n R) :
    Raw.free R (@Shape.of n _ (Classical.typeDecidableEq _)) ⟶
    Raw.free R (@Shape.of m _ (Classical.typeDecidableEq _)) :=
  matrixHom x

/-- Rank by Banach evaluation. -/
def evalMatRank (x : Matrix m n R) : ℝ :=
  arrowRank ((evalRaw ρ).map (via x))

theorem evalMatRank_nonneg (x : Matrix m n R) : 0 ≤ evalMatRank ρ x :=
  arrowRank_nonneg _

variable (h : W.Finite)
include h

theorem evalMatRank_eq_zero_iff (inj : Function.Injective ρ) (x : Matrix m n R) :
    evalMatRank ρ x = 0 ↔ x = 0 := by
  have := faithful_evalRaw ρ inj
  rw [evalMatRank, arrowRank_eq_zero_iff (finite_evalRaw ρ h _),
    ←Functor.map_zero (evalRaw ρ), (evalRaw ρ).map_injective.eq_iff]
  exact ⟨fun e => congrArg Proj.Hom.matrix e, by rintro rfl; rfl⟩

theorem evalMatRank_add (x y : Matrix m n R) :
    evalMatRank ρ (x+y) ≤ evalMatRank ρ x + evalMatRank ρ y := by
  unfold evalMatRank
  rw [show via (x+y) = via x + via y from rfl, Functor.map_add]
  exact arrowRank_add (finite_evalRaw ρ h _) ..

theorem evalMatRank_mul_le_left (x : Matrix m n R) (y : Matrix n k R) :
    evalMatRank ρ (x*y) ≤ evalMatRank ρ x := by
  unfold evalMatRank
  rw [show via (x*y) = via y ≫ via x from rfl, Functor.map_comp]
  exact arrowRank_comp_le_right (finite_evalRaw ρ h _) (finite_evalRaw ρ h _) ..

theorem evalMatRank_mul_le_right (x : Matrix m n R) (y : Matrix n k R) :
    evalMatRank ρ (x*y) ≤ evalMatRank ρ y := by
  unfold evalMatRank
  rw [show via (x*y) = via y ≫ via x from rfl, Functor.map_comp]
  exact arrowRank_comp_le_left (finite_evalRaw ρ h _) ..

theorem evalMatRank_matrix {X Y : Raw R} (f : X ⟶ Y) :
    evalMatRank ρ f.matrix = arrowRank ((evalRaw ρ).map f) := by
  let ambient (Z : Raw R) :=
    Raw.free R (@Shape.of Z.shape _ (Classical.typeDecidableEq _))
  let i (Z : Raw R) : Z ⟶ ambient Z :=
    Raw.hom Z.proj Z.proj_idem (@Matrix.one_mul _ _ _ _ _ (Classical.typeDecidableEq _) Z.proj)
  let p (Z : Raw R) : ambient Z ⟶ Z :=
    Raw.hom Z.proj (@Matrix.mul_one _ _ _ _ _ (Classical.typeDecidableEq _) Z.proj) Z.proj_idem
  have ip Z : (evalRaw ρ).map (i Z) ≫ (evalRaw ρ).map (p Z) = 𝟙 _ := by
    have e : i Z ≫ p Z = 𝟙 Z := Proj.Hom.ext_matrix Z.proj_idem
    rw [←Functor.map_comp,e,(evalRaw ρ).map_id]
  have via_eq : via f.matrix = p X ≫ f ≫ i Y := by
    apply Proj.Hom.ext_matrix
    change f.matrix = Y.proj * f.matrix * X.proj
    simp
  rw [evalMatRank, via_eq,Functor.map_comp,Functor.map_comp,
    arrowRank_pre_retract (finite_evalRaw ρ h _) (finite_evalRaw ρ h _) _ _ (ip X)]
  exact arrowRank_post_retract (finite_evalRaw ρ h _) _ _ _ (ip Y)

theorem evalMatRank_proj (X : Raw R) :
    evalMatRank ρ X.proj = ((evalRaw ρ).obj X).dim := by
  simpa only [Proj.Hom.matrix_id,(evalRaw ρ).map_id,
    arrowRank_id (finite_evalRaw ρ h X)] using evalMatRank_matrix ρ h (𝟙 X)

theorem evalMatRank_scalar (r : R) :
    evalMatRank ρ (Matrix.of fun (_ _ : Unit) => r) = arrowRank (ρ r) := by
  let e : (evalRaw ρ).obj (Raw.unit R) ≅ W := (rawFrame ρ _).unitIso
  have comm : (evalRaw ρ).map (Raw.scalar R r) ≫ e.hom = e.hom ≫ ρ r :=
    (rawFrame ρ _).unitIso_scalar r
  refine (evalMatRank_matrix ρ h (Raw.scalar R r)).trans ?_
  rw [←arrowRank_post_iso (finite_evalRaw ρ h _) _ e.hom,comm,
    arrowRank_pre_iso (finite_evalRaw ρ h _) h]

theorem evalMatRank_one :
    evalMatRank ρ (1 : Matrix Unit Unit R) = W.dim := by
  have eq : (1 : Matrix Unit Unit R) = Matrix.of fun _ _ => 1 := by ext; simp
  rw [eq,evalMatRank_scalar ρ h,_root_.map_one]
  exact arrowRank_id h

theorem evalMatRank_map {R' : Type*} [Ring R'] (σ : R' →+* R) (x : Matrix m n R') :
    evalMatRank ρ (x.map σ) = evalMatRank (ρ.comp σ) x :=
  evalMatRank_matrix ρ h ((Raw.baseChange σ).map (via x))

theorem evalMatRank_matrix_frame {X Y : Raw R} (f : X ⟶ Y)
    (S : Raw.Frame ρ X) (T : Raw.Frame ρ Y) :
    evalMatRank ρ f.matrix = arrowRank (S.map T f) := by
  have b (A A' : Raw.Frame ρ X) (B B' : Raw.Frame ρ Y) :
      arrowRank (A.map B f) ≤ arrowRank (A'.map B' f) := by
    have e : A.map A' (𝟙 X) ≫ A'.map B' f ≫ B'.map B (𝟙 Y) = A.map B f := by
      simp [←Raw.Frame.map_comp]
    rw [←e]
    have h' := (frame_size ρ A' h).1
    exact (arrowRank_comp_le_right (frame_size ρ A h).1 h' ..).trans
      (arrowRank_comp_le_left h' ..)
  rw [evalMatRank_matrix ρ h]
  exact le_antisymm (b (rawFrame ρ X) S (rawFrame ρ Y) T) (b S _ T _)

@[expose] section
variable (hd : W.dim = 1) (inj : Function.Injective ρ)

/-- If the representation is faithful and its object has real dimension one,
the rank obtained by evaluation is a log ring rank. -/
def evalRank (ρ : R →+* End W) (h : W.Finite) (hd : W.dim = 1)
    (inj : Function.Injective ρ) : Rank R where
  mat := evalMatRank ρ
  nonneg := evalMatRank_nonneg ρ
  eq_zero_iff := evalMatRank_eq_zero_iff ρ h inj
  add_le := evalMatRank_add ρ h
  mul_le_left := evalMatRank_mul_le_left ρ h
  mul_le_right := evalMatRank_mul_le_right ρ h
  normalized := (evalMatRank_one ρ h).trans hd

theorem evalRank_mat (x : Matrix m n R) :
    (evalRank ρ h hd inj).mat x = evalMatRank ρ x := rfl

theorem evalRank_scalar (r : R) :
    (evalRank ρ h hd inj).scalar r = arrowRank (ρ r) :=
  evalMatRank_scalar ρ h r

theorem evalRank_matrix {X Y : Raw R} (f : X ⟶ Y) :
    (evalRank ρ h hd inj).mat f.matrix = arrowRank ((evalRaw ρ).map f) :=
  evalMatRank_matrix ρ h f

/-- Log rank of the endomorphism ring. -/
abbrev logRank (W : Ban 𝕜 P) (h : W.Finite) (hd : W.dim = 1) : Rank (End W) :=
  evalRank (RingHom.id _) h hd Function.injective_id

theorem logRank_scalar (f : End W) :
    (logRank W h hd).scalar f = arrowRank f :=
  evalRank_scalar _ h hd _ f

end
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Vol.Ban
