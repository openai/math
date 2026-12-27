module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.CurveDefs
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Density


@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open BSD.Common CategoryTheory

namespace BSD.P4.Interp

local notation "Ω" => AlgebraicClosure ℚ


structure Tower where
  B : Curve Ω
  L : LineBundle B.toSch
  R : L.Section
  C : Curve Ω
  q : C.Hom B
  positive : 0 < (L.pull q).degree
  O : Sch Ω
  j : O ⟶ C.toSch
  j_open : AlgebraicGeometry.IsOpenImmersion j.scheme.left
  X : ℕ+ → Curve Ω
  p (n : ℕ+) : (X n).Hom C
  pdeg (n : ℕ+) : 0 < (p n).curveDegree
  pfinite (n : ℕ+) (c : C.pts Ω) : Finite {x // (p n).onPts Ω x = c}
  pram (n : ℕ+) (o : O.pts Ω) (x : (X n).pts Ω) :
    (p n).onPts Ω x = j.onPts Ω o → (p n).ramification x = 1
  i (n : ℕ+) : (X n).Hom (X n)
  i_sq (n : ℕ+) : i n ≫ i n = 𝟙 _
  i_over (n : ℕ+) : i n ≫ p n ≫ q = p n ≫ q
  down {m n : ℕ+} (h : (m : ℕ) ∣ n) : (X n).Hom (X m)
  down_p {m n : ℕ+} (h : (m : ℕ) ∣ n) : down h ≫ p m = p n

namespace Tower

variable (T : Tower)

abbrev toBase (n : ℕ+) := T.p n ≫ T.q

abbrev line (n : ℕ+) := T.L.pull (T.toBase n)

abbrev liftSection (n : ℕ+) (s : T.L.Section) : (T.line n).Section := s.pull (T.toBase n)

end Tower

structure DivTable (T : Tower) where
  U : T.L.Section
  I : Type
  [finite : Finite I]
  pt : I → T.O.pts Ω
  inj : Function.Injective fun i => T.j.onPts Ω (pt i)
  mult : I → ℕ
  pos (i : I) : 0 < mult i
  order (i : I) : (U.pull T.q).order (T.j.onPts Ω (pt i)) = ↑(mult i)
  all (x : T.C.pts Ω) : (U.pull T.q).app x = 0 → ∃ i, T.j.onPts Ω (pt i) = x
  nonzero (i : I) : (T.R.pull T.q).app (T.j.onPts Ω (pt i)) ≠ 0

attribute [instance] DivTable.finite

namespace DivTable

variable {T : Tower} (U : DivTable T)

abbrev center (a : U.I) : T.C.pts Ω := T.j.onPts Ω (U.pt a)

/-- Point labels at a higher level. -/
@[ext]
structure Index (n : ℕ+) where
  base : U.I
  pt : (T.X n).pts Ω
  over : (T.p n).onPts Ω pt = U.center base

/-- Used as the reference pencil for the involution argument.
All points of the lifted divisor fixed by the involution. -/
def Branch : Prop :=
  ∀ (n : ℕ+) (a : U.Index n), (T.i n).onPts Ω a.pt = a.pt

/-- Used as a table of paired interpolation points.
Points of the lifted divisor exchanged in pairs by the involution. -/
def Paired : Prop :=
  ∀ (n : ℕ+) (a : U.Index n), (T.i n).onPts Ω a.pt ≠ a.pt

namespace Index

variable {U} {m n : ℕ+}

abbrev mult (a : U.Index n) : ℕ := U.mult a.base

lemma pos (a : U.Index n) : 0 < a.mult := U.pos a.base

lemma pt_injective : Function.Injective (pt : U.Index n → _) := by
  intro a b h
  refine Index.ext (U.inj ?_) h
  change U.center a.base = U.center b.base
  rw [← a.over, h, b.over]

def sigmaEquiv : U.Index n ≃ (Σ b : U.I, {x // (T.p n).onPts Ω x = U.center b}) where
  toFun a := ⟨a.base, ⟨a.pt, a.over⟩⟩
  invFun b := ⟨b.1, b.2.1, b.2.2⟩

instance : Finite (U.Index n) := by
  have (b : U.I) := T.pfinite n (U.center b)
  exact Finite.of_equiv _ sigmaEquiv.symm

def down (h : (m : ℕ) ∣ n) (a : U.Index n) : U.Index m where
  base := a.base
  pt := (T.down h).onPts Ω a.pt
  over := by
    change (T.down h ≫ T.p m).onPts Ω a.pt = _
    rw [T.down_p]
    exact a.over

@[simp] lemma down_base (h : (m : ℕ) ∣ n) (a : U.Index n) : (a.down h).base = a.base := rfl
@[simp] lemma down_pt (h : (m : ℕ) ∣ n) (a : U.Index n) :
    (a.down h).pt = (T.down h).onPts Ω a.pt := rfl
@[simp] lemma down_mult (h : (m : ℕ) ∣ n) (a : U.Index n) : (a.down h).mult = a.mult := rfl

end Index
end DivTable
end BSD.P4.Interp

end OAI.NumberTheory.BirchSwinnertonDyer
