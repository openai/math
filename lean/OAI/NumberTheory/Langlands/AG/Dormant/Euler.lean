module

public import OAI.NumberTheory.Langlands.AG.Dormant.Dress
public import OAI.NumberTheory.Langlands.AG.KoszE

/-! # Euler sums -/

@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands.AG.Dormant
open Space _root_.CategoryTheory

universe v

variable {k : Type} [Field k]

abbrev Room.K (X : Room k) := WK X.cap X.gd.steps

variable (X : Room k)

def bill (P : X.Gen) : X.K := WK.of P.val P.property

variable {V : Type v} [AddCommGroup V]

structure Total (R : EQC X.gd → V) : Prop where
  van {M} (h : Van M) : R M = 0
  iso {M N} (m : Clad X M) (e : M ≅ N) : R M = R N
  ses {L M N} {f : L ⟶ M} {g : M ⟶ N}
    (l : Clad X L) (m : Clad X M) (n : Clad X N) (e : Short f g) :
    R M = R L + R N

def euler [Module ℚ V] (R : EQC X.gd → V) (P : X.Gen) :=
  ∑ᶠ n : ℤ, (-1 : ℚ)^n • R (coho P.val n)

def Reads (R : EQC X.gd → X.K) :=
  ∀ ⦃P⦄, Dress X P → euler X R P = bill X P

class EulerAPI (k : Type) [Field k] : Prop where
  record (X : Room k) :
    ∃ R, Total X R ∧ Reads X R
  line (X : Room k) (h : Set.univ ⊆ X.cap) (L : ELine X.gd) :
    ∃ P, Bare X P L.sheaf ∧ bill X P = WK.enlarge h (WK.LE L)
  slice (X : Room k) (L : ELine X.gd) (s : EStamp X.gd)
      (h : s.supp ⊆ X.cap) {d} (hd : X.Haze d) (hs : s.supp ⊆ d)
      {M} (m : Slice M L s) :
    ∃ P, Bare X P M ∧
      bill X P = WK.mul Set.inter_subset_right (WK.LE L) (WK.koszE s h)

class TriangleAPI (k : Type) [Field k] : Prop where
  triangle {X : Room k} {V : Type v} [AddCommGroup V] [Module ℚ V]
      {R : EQC X.gd → V} (t : Total X R) {P Q S : X.Gen}
      (p : Dress X P) (q : Dress X Q) (s : Dress X S)
      (e : WPerf.Triangle P.val Q.val S.val) :
    euler X R Q = euler X R P + euler X R S

alias Total.triangle := TriangleAPI.triangle

end OAI.NumberTheory.Langlands.AG.Dormant
