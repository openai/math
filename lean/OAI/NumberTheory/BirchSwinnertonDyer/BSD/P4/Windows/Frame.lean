module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Probe.Entropy
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.Adic.Basic
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.FM.Basic
public import Mathlib.Algebra.Homology.ShortComplex.HomologicalComplex

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory Limits CochainComplex HomologicalComplex Opposite
open BSD SharedCat
namespace BSD.P4.Windows

variable {P : Probe.{0}}

open FM Adic

structure Rack (G : ℕ → P.RAb) (A : P.RAb) where
  π : ∀ b, A ⟶ G b
  lim : IsLimit (Fan.mk A π)

structure Frame (p : ℕ) {U D : CochainComplex P.RAb ℤ} (grow : U ⟶ D) where
  G : ℤ → ℕ → P.RAb
  dry (i) : Rack (G i) (U.X i)
  wet (i) : Rack (G i) (D.X i)
  pulse (i j : ℤ) (h : i+1=j) (b : ℕ) : G i b ⟶ G j b
  back (i j : ℤ) (h : i+1=j) (b : ℕ) : G j b ⟶ G i b
  width : ℕ → ℕ
  zero : width 0 = 0
  mono : Monotone width
  wide (n) : n ≤ width n
  tf (i b) : TF p (G i b)
  complete (i b) : Complete p (G i b)
  small (i b n) : (Red (p^n) (G i b)).entropy ≠ ⊤
  gain (i b) : grow.f i ≫ (wet i).π b = p^b • (dry i).π b
  identity (i j k : ℤ) (h : i+1=j) (h' : j+1=k) (b : ℕ) (hb : b ≠ 0) :
    back i j h b ≫ pulse i j h b + pulse j k h' b ≫ back j k h' b = 𝟙 _

  delay (i j : ℤ) (h : i+1=j) (n : ℕ) (x : El (D.X i))
      (hx : ∀ b ≤ width n, ap ((wet i).π b) x = 0) (b : ℕ) :
    ∃ z, p^(n+1) • z = ap ((wet j).π b) (ap (D.d i j) x) -
      ap (pulse i j h b) (ap ((wet i).π b) x)

end BSD.P4.Windows

end OAI.NumberTheory.BirchSwinnertonDyer
