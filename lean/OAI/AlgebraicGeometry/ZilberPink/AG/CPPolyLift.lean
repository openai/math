module

public import OAI.AlgebraicGeometry.ZilberPink.AG.CPPoly

/-!
# Lift patch equations and fractions
-/

@[expose] public section
noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink.AG

open CategoryTheory _root_.AlgebraicGeometry Topology Set
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.Analytic

open PSpace MvPolynomial

variable {I R : Type} [CommSemiring R]

/-- Homogenize and multiply by extra variable, to vanish outside the patch. -/
def cpLift (i : I) (d : ℕ) (p : MvPolynomial I R) : MvPolynomial I R :=
  MvPolynomial.X i * homogenize i d p

variable {d : ℕ} {p q : MvPolynomial I R}

lemma homog_cpLift (i : I) (hp : p.totalDegree ≤ d) :
    (cpLift i d p).IsHomogeneous (1+d) :=
  (isHomogeneous_X ..).mul (homog_homogenize i hp)

variable [Algebra R ℂ] {i : I} {z : CP I}

lemma aeval_cpLift (h : InChart z i) :
    aeval (normVec i z) (cpLift i d p) = aeval (normVec i z) p := by
  rw [cpLift,map_mul,aeval_X,h.normVec_self,one_mul,aeval_homogenize h.normVec_self]

lemma mem_cpD_cpLift (hp : p.totalDegree ≤ d) :
    z ∈ cpD (cpLift i d p) ↔ InChart z i ∧ aeval (normVec i z) p ≠ 0 := by
  by_cases h : InChart z i
  · rw [mem_cpD (homog_cpLift i hp) h.rep,aeval_cpLift h,and_iff_right h]
  · rw [cpLift,cpD_mul (isHomogeneous_X ..),cpD_X]
    exact iff_of_false (fun k => h k.1) (fun k => h k.1)

lemma cpFrac_cpLift (hp : p.totalDegree ≤ d) (hq : q.totalDegree ≤ d) (h : InChart z i) :
    cpFrac (cpLift i d p) (cpLift i d q) z = aeval (normVec i z) p / aeval (normVec i z) q := by
  rw [cpFrac_eq (homog_cpLift _ hp) (homog_cpLift _ hq) h.rep,aeval_cpLift h,aeval_cpLift h]

end OAI.AlgebraicGeometry.ZilberPink.AG
