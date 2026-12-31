module

public import OAI.NumberTheory.Langlands.AG.VDivReal
public import OAI.NumberTheory.Langlands.AG.GD.Discrete

/-!
# Pulling divisors along non-equivariant maps

We keep the original groupoid on the source as a phantom argument for the
result. This simplifies transport statements when only part is equivariant.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.AG

open CategoryTheory
open scoped TensorProduct

variable {k : Type} [CommRing k] {X Y Z : Space k} {G : GD X} {H : GD Y} {I : GD Z}

def Parameter.bare (t : Parameter G) : Parameter (GD.discrete X) where
  val := t.val
  map := t.map
  inv h := congrArg t.val (h.src.symm.trans h.tgt)

variable {t : Parameter G} {u : Parameter H} {v : Parameter I}
  {f : X ⟶ Y} {g : Y ⟶ Z}

namespace VDiv

def barePull (h : t.Away u f) : VDiv u →+ VDiv t.bare :=
  pull (GD.fromDiscrete _ f) h

def bare : VDiv t →+ VDiv t.bare :=
  barePull (f := 𝟙 _) (fun _ _ h => h)

lemma effective_bare (x : VDiv t) : (bare x).Effective ↔ x.Effective := by
  induction x with
  | div L =>
    erw [bare,barePull,pull_div,effective_div,effective_div]
    rfl

lemma barePull_comp (h : t.Away u f) (j : u.Away v g) (x : VDiv v) :
    barePull (h.comp j) x = barePull (u := u.bare) h (barePull j x) := by
  induction x; rfl

end VDiv


namespace VDivR

def barePull (h : t.Away u f) : VDivR u →ₗ[ℝ] VDivR t.bare :=
  pull (GD.fromDiscrete _ f) h

def bare : VDivR t →ₗ[ℝ] VDivR t.bare :=
  barePull (f := 𝟙 _) (fun _ _ h => h)

@[simp] lemma barePull_of (h : t.Away u f) (a) :
    barePull h (RealCoeff.of a) = RealCoeff.of (VDiv.barePull h a) :=
  pull_of ..

@[simp] lemma bare_of (a : VDiv t) :
    bare (RealCoeff.of a) = RealCoeff.of (VDiv.bare a) := barePull_of ..

set_option backward.isDefEq.respectTransparency.types false in
lemma barePull_comp (h : t.Away u f) (j : u.Away v g) (x : VDivR v) :
    barePull (h.comp j) x = barePull (u := u.bare) h (barePull j x) :=
  DFunLike.congr_fun
    (show barePull (h.comp j) = (barePull (u := u.bare) h).comp (barePull j) from
      RealCoeff.ext (by simp [VDiv.barePull_comp h j])) x

lemma barePull_bare (h : t.Away u f) (x : VDivR u) :
    barePull (u := u.bare) h (bare x) = barePull h x := by
  exact
    (barePull_comp h (g := 𝟙 _) (fun _ _ i => i) x).symm


lemma eff_bare {x : VDivR t} (hx : RealCoeff.Rational x) : Eff (bare x) ↔ Eff x := by
  refine ⟨?_,fun h => h.pull ..⟩
  obtain ⟨n,hn,a,ha⟩ := hx
  rintro ⟨m,hm,b,hb,h⟩
  have e : RealCoeff.of (VDiv.bare (m • a)) = RealCoeff.of (n • b) := by
    rw [← bare_of,map_nsmul,← ha,map_nsmul,map_nsmul,smul_comm m n,h,map_nsmul]
  obtain ⟨r,hr,d⟩ := RealCoeff.of_eq_of.mp e
  refine ⟨r*(m*n),mul_pos hr (mul_pos hm hn),r • m • a,?_,?_⟩
  · rw [← VDiv.effective_bare,map_nsmul,d]; exact (hb.nsmul _).nsmul _
  · rw [mul_smul,mul_smul,ha,map_nsmul,map_nsmul]

end VDivR
end OAI.NumberTheory.Langlands.AG
