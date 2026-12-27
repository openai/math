module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Interp.Tower
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Exponential
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.GS.Lie.Norm

/-!
# Labels on division towers

Abstracting that a tower comes from division in a fixed semiabelian variety:
each nth division of a target point on O specifies a lift to X_n.
At complex embeddings we will also consider grid coordinates on lifts
of interpolation points.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open BSD.Common CategoryTheory

namespace BSD.P4.Interp

local notation "Ω" => AlgebraicClosure ℚ

structure Division (T : Tower) (G : GS ℚ) where
  f : T.O ⟶ (G.bc (algebraMap ℚ Ω)).space
  lift (n : ℕ+) {A : Type} [CommRing A] {a : Ω →+* A}
    (o : T.O.pt a) (y : (G.bc (algebraMap ℚ Ω)).pt a)
    (h : (n : ℕ) • y = f.app a o) : (T.X n).pt a
  natural (n : ℕ+) {A B : Type} [CommRing A] [CommRing B] {a : Ω →+* A} {b : Ω →+* B}
    (i : A →+* B) (hi : i.comp a = b) (o : T.O.pt a) y h h' :
    lift n (T.O.map i hi o) ((G.bc _).map i hi y) h' = (T.X n).map i hi (lift n o y h)
  proj (n : ℕ+) {A : Type} [CommRing A] {a : Ω →+* A} (o : T.O.pt a) y h :
    (T.p n).app a (lift n o y h) = T.j.app a o
  inj (n : ℕ+) (o : T.O.pts Ω) (y y' : G.pts Ω) (h h') :
    lift n o y h = lift n o y' h' → y = y'
  surj (n : ℕ+) (o : T.O.pts Ω) (x : (T.X n).pts Ω) :
    (T.p n).onPts Ω x = T.j.onPts Ω o → ∃ y : G.pts Ω, ∃ h, lift n o y h = x
  down {m n : ℕ+} (hmn : (m : ℕ) ∣ n) (o : T.O.pts Ω) (y : G.pts Ω) (h h') :
    (T.down hmn).onPts Ω (lift n o y h) = lift m o (((n : ℕ) / m) • y) h'

namespace Division

variable {T : Tower} {G : GS ℚ} (D : Division T G) {U : DivTable T} {m n : ℕ+}

abbrev target (a : U.I) : G.pts Ω :=
  D.f.onPts Ω (U.pt a)

/-- The division point corresponding to an interpolation point. -/
def divPoint (a : U.Index n) : G.pts Ω :=
  (D.surj n (U.pt a.base) a.pt a.over).choose

lemma divPoint_spec (a : U.Index n) : (n : ℕ) • D.divPoint a = D.target a.base :=
  (D.surj n (U.pt a.base) a.pt a.over).choose_spec.choose

@[simp] lemma lift_divPoint (a : U.Index n) :
    D.lift n (U.pt a.base) (D.divPoint a) (D.divPoint_spec a) = a.pt :=
  (D.surj n (U.pt a.base) a.pt a.over).choose_spec.choose_spec

lemma divPoint_eq (a : U.Index n) (y : G.pts Ω) (h : (n : ℕ) • y = D.target a.base) :
    D.divPoint a = y ↔ D.lift n (U.pt a.base) y h = a.pt := by
  constructor
  · rintro rfl; simp
  · intro hy
    exact D.inj n _ _ _ _ _ ((D.lift_divPoint _).trans hy.symm)

@[simp] lemma divPoint_down (hmn : (m : ℕ) ∣ n) (a : U.Index n) :
    D.divPoint (a.down hmn) = ((n : ℕ) / m) • D.divPoint a := by
  have h : (m : ℕ) • (((n : ℕ) / m) • D.divPoint a) = D.target a.base := by
    rw [← mul_smul, Nat.mul_div_cancel' hmn, divPoint_spec]
  refine (D.divPoint_eq _ _ h).2 ?_
  exact (D.down hmn _ _ (D.divPoint_spec a) h).symm.trans
    (congrArg ((T.down hmn).onPts Ω) (D.lift_divPoint a))

/-- Reindex by the division point. -/
def divEquiv : U.Index n ≃ (Σ a : U.I, {y : G.pts Ω // (n : ℕ) • y = D.target a}) where
  toFun a := ⟨_,D.divPoint a,D.divPoint_spec a⟩
  invFun a := ⟨a.1, D.lift n (U.pt a.1) a.2.val a.2.prop, D.proj ..⟩
  left_inv a := DivTable.Index.ext rfl (D.lift_divPoint _)
  right_inv := by
    rintro ⟨a,y,h⟩
    exact congrArg (Sigma.mk a) (Subtype.ext ((D.divPoint_eq _ _ h).2 rfl))

variable {ι : Type} [Fintype ι]

/-- Grid coordinates on lifts of interpolation points, with respect to
a fixed lattice basis. -/
structure Grid (b : Module.Basis ι ℤ G.betti) (σ : Ω →ₐ[ℚ] ℂ)
    (U : DivTable T) (n : ℕ+) where
  offset : U.I → G.LieOver ℂ
  label : U.Index n → ι → ℕ
  lt (a : U.Index n) (i : ι) : label a i < n
  exp (a : U.Index n) :
    G.expOver ℂ (((n : ℕ) : ℂ)⁻¹ • (offset a.base + ∑ i, label a i • (b i).val)) =
      G.mapPts σ (D.divPoint a)

variable {D} {b : Module.Basis ι ℤ G.betti} {σ : Ω →ₐ[ℚ] ℂ}

def Grid.patch (A : D.Grid b σ U n) (q : ℕ) (s : Set (ι → ℕ)) : Set (U.Index n) :=
  {a | (fun i => A.label a i / q) ∈ s}

def Grid.Bounded (A : D.Grid b σ U n) (B : ℝ) : Prop :=
  ∀ a, ‖A.offset a‖ ≤ B

end Division
end BSD.P4.Interp

end OAI.NumberTheory.BirchSwinnertonDyer
