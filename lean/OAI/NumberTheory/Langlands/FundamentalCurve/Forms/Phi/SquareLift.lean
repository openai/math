module

public import OAI.NumberTheory.Langlands.FundamentalCurve.HeightAPI
public import OAI.Analysis.Langlands.Square

/-!
# Ordinary lifts on symmetric squares

Paper 3 §10 and §13. `Phi.LiftOf` is the relation on a tensor and a tropical term
given by a finite sum of lifts with rational coefficients, with rational principal
terms also allowed. This latter convention is redundant for the geometric instance:
lift the zero point using a frame tweaked by an arbitrary unit, and take rational
multiples.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Forms.Phi

open Analysis.Langlands

open CategoryTheory

variable {k : Type} [Field k] [Points k] {R S : CommAlgCat.{0} k}
variable {E F : Type*} [AddCommGroup E] [AddCommGroup F] [Module ℚ E] [Module ℚ F]

/-- Lifts on symmetric squares along the point map f. -/
inductive LiftOf (f : E →ₗ[ℚ] Phi R) : Square ℚ E → Trop k R → Prop
  | sq {p d} : Lift (f p) d → LiftOf f (Square.sq ℚ p) d
  | principal {d} : d ∈ Trop.principals k R → LiftOf f 0 d
  | add {x y d e} : LiftOf f x d → LiftOf f y e → LiftOf f (x+y) (d+e)
  | smul (c : ℚ) {x d} : LiftOf f x d → LiftOf f (c • x) (c • d)

/-- Ordinary lifts on Sym² Φ. -/
abbrev SquareLift : Square ℚ (Phi R) → Trop k R → Prop := LiftOf LinearMap.id

variable {f : E →ₗ[ℚ] Phi R} {x y : Square ℚ E} {d e : Trop k R}

lemma Lift.squareLift {p} (h : Lift p d) : SquareLift (Square.sq ℚ p) d := .sq h

namespace LiftOf

lemma zero : LiftOf f 0 0 := .principal (Submodule.zero_mem _)

lemma neg (hx : LiftOf f x d) : LiftOf f (-x) (-d) := by
  simpa only [neg_one_smul] using hx.smul (-1)

lemma sub (hx : LiftOf f x d) (hy : LiftOf f y e) : LiftOf f (x-y) (d-e) := by
  simpa only [sub_eq_add_neg] using hx.add hy.neg

lemma sum {ι : Type*} {s : Finset ι} {x : ι → Square ℚ E} {d : ι → Trop k R}
    (h : ∀ i ∈ s, LiftOf f (x i) (d i)) : LiftOf f (∑ i ∈ s, x i) (∑ i ∈ s, d i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using (zero (f := f))
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi]
    exact (h i (by simp)).add (ih fun j hj => h j (by simp [hj]))

lemma map (hx : LiftOf f x d) {g : F →ₗ[ℚ] Phi S} (l : E →ₗ[ℚ] F) (u : R ⟶ S)
    (hl : ∀ p, Phi.map u (f p) = g (l p)) :
    LiftOf g (Square.map l x) (Trop.map u.hom d) := by
  induction hx with
  | sq h =>
    rw [Square.map_sq]
    exact .sq (hl _ ▸ h.map u)
  | principal h => rw [map_zero]; exact .principal (Trop.map_mem_principals _ h)
  | add _ _ hx hy => rw [map_add, map_add]; exact hx.add hy
  | smul c _ hx => rw [map_smul, map_smul]; exact hx.smul _

lemma push (hx : LiftOf f x d) {g : F →ₗ[ℚ] Phi R} (l : E →ₗ[ℚ] F)
    (hl : ∀ p, f p = g (l p)) :
    LiftOf g (Square.map l x) d := by
  have := hx.map (g := g) l (𝟙 R) (by simpa using hl)
  simpa using this

lemma squareLift (hx : LiftOf f x d) : SquareLift (Square.map f x) d :=
  hx.push f fun _ => rfl

end LiftOf

lemma SquareLift.map {x} (hx : SquareLift x d) (u : R ⟶ S) :
    SquareLift (Square.map (Phi.map u) x) (Trop.map u.hom d) :=
  LiftOf.map hx _ _ fun _ => rfl

variable [Points.HeightAPI k]

/-- Principal-quotient identity. -/
lemma SquareLift.pic {x} (hx : SquareLift x d) (hR : IsFlatRing R) :
    Square.lift (picBil R) x = (Trop.principals k R).mkQ d := by
  induction hx with
  | sq h => rw [Square.lift_sq]; exact pic_lift hR h
  | principal h =>
    rw [map_zero]
    exact (LinearMap.mem_ker.mp (by rw [Submodule.ker_mkQ]; exact h)).symm
  | add _ _ hx hy => rw [map_add, map_add, hx, hy]
  | smul _ _ hx => rw [map_smul, map_smul, hx]

/-- Uniqueness modulo principal terms. -/
lemma LiftOf.sub_mem (hx : LiftOf f x d) (hy : LiftOf f x e) (hR : IsFlatRing R) :
    d - e ∈ Trop.principals k R := by
  rw [← Submodule.ker_mkQ (Trop.principals k R), LinearMap.mem_ker,
      map_sub, sub_eq_zero, ← hx.squareLift.pic hR, ← hy.squareLift.pic hR]

lemma exists_liftOf (hR : IsFlatRing R) (f : E →ₗ[ℚ] Phi R) (x : Square ℚ E) :
    ∃ d, LiftOf f x d := by
  induction x using Square.induction_on with
  | zero => exact ⟨0, .zero⟩
  | add x y hx hy =>
    obtain ⟨_, hx⟩ := hx
    obtain ⟨_, hy⟩ := hy
    exact ⟨_, hx.add hy⟩
  | mul p q =>
    obtain ⟨_, hp⟩ := exists_lift hR (f p)
    obtain ⟨_, hq⟩ := exists_lift hR (f q)
    obtain ⟨_, hpq⟩ := exists_lift hR (f (p + q))
    have h := ((((LiftOf.sq hpq).sub (.sq hq)).sub (.sq hp)).smul (2:ℚ)⁻¹)
    rw [Square.sq_add, add_sub_cancel_right, add_sub_cancel_left, inv_smul_smul₀ two_ne_zero] at h
    exact ⟨_, h⟩

lemma exists_squareLift (hR : IsFlatRing R) (x : Square ℚ (Phi R)) :
    ∃ d, SquareLift x d :=
  exists_liftOf hR _ _

theorem liftOf_iff (hR : IsFlatRing R) :
    LiftOf f x d ↔ SquareLift (Square.map f x) d := by
  refine ⟨LiftOf.squareLift, fun hx => ?_⟩
  obtain ⟨e, he⟩ := exists_liftOf hR f x
  have : d - e ∈ Trop.principals k R := hx.sub_mem he.squareLift hR
  simpa only [add_zero, add_sub_cancel] using he.add (.principal this)

theorem squareLift_iff (hR : IsFlatRing R) {x} :
    SquareLift x d ↔ Square.lift (picBil R) x = (Trop.principals k R).mkQ d := by
  refine ⟨fun h => h.pic hR, fun h => ?_⟩
  obtain ⟨e, he⟩ := exists_squareLift hR x
  have : d - e ∈ Trop.principals k R := by
    rw [← Submodule.ker_mkQ (Trop.principals k R), LinearMap.mem_ker,
      map_sub, sub_eq_zero, ← he.pic hR, h]
  simpa only [add_zero, add_sub_cancel] using he.add (.principal this)

/-- A price of an ordinary lift is the height contraction. -/
lemma SquareLift.q {x} (hx : SquareLift x d) (hR : Trop.ManyUnits k R) (a : Trop.Price k R) :
    Square.lift a.q.bil x = a d := by
  induction hx with
  | sq h => rw [Square.lift_sq, RatPSD.bil_diag]; exact a.q_lift hR h
  | principal h => rw [map_zero, a.eq_zero h]
  | add _ _ hx hy => rw [map_add, map_add, hx, hy]
  | smul _ _ hx => rw [map_smul, map_smul, hx]

end OAI.NumberTheory.Langlands.FundamentalCurve.Forms.Phi
