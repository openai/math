module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Ports.Plant
public import Mathlib.Analysis.SpecialFunctions.SmoothTransition


set_option autoImplicit false

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open CategoryTheory Limits
open scoped ENNReal

namespace BSDSpec.Ports
open Laurent


namespace Plant

/-- Rooted face, indexing the endpoint star here. -/
structure Port where
  face : Finset ℕ
  root : ℕ
  mem : root ∈ face

namespace Port

def leaves (a : Port) := a.face.erase a.root

def erase (a : Port) (i : ℕ) (h : i ∈ a.leaves) : Port :=
  ⟨a.face.erase i, a.root, Finset.mem_erase.mpr ⟨(Finset.mem_erase.mp h).1.symm, a.mem⟩⟩

def top (n : ℤ) (r : Finset.range n.toNat) : Port :=
  ⟨_, r, r.property⟩

/-- Window at each leaf (physical leaf units). -/
def wind (t : ℝ) : ℝ :=
  1 / 2 * (1 + 10 * Real.exp (-t)) *
    (Real.smoothTransition ((t + 0.1) / 0.05) *
     Real.smoothTransition ((horizon + 0.1 - t) / 0.05))

/-- Receivers for the limit. Keep root, may add leaves,
shrink windows on the original leaves. -/
def sends (a : Port) (b : Test) : Prop :=
  a.root = b.root ∧ a.face ⊆ b.face ∧ ∀ i ∈ a.leaves, b.wind i ≤ wind

end Port

variable {P : Plaza} {L : Alphabet P} {B : Board L ℂ} {D : Dock B}

/-- Endpoint stars, in one system. -/
structure Endpoints (Y : Test ⥤ D.Obj) where
  E : Port → D.Obj
  proj (a b) : Port.sends a b → (E a ⟶ Y.obj b)
  ins (a i h) : E (Port.erase a i h) ⟶ E a

  constant (a b h) : D.Constant (proj a b h)
  fixed (a i h) : D.Constant (ins a i h)
  cone (a) {b c} (g : b ⟶ c) (h k) : proj a b h ≫ Y.map g = proj a c k
  inserted (a i h b u v) :
    ins a i h ≫ proj a b u = proj (a.erase i h) b v

  /-- Two universal properties: over all receivers; over receivers
  with unchanged face. Even after additive realization. -/
  limit (a : Port) (p : Test → Prop)
    (hp : p = (fun _ => True) ∨ p = (fun b => b.face = a.face))
    (C : Type 1) [LargeCategory C] [Preadditive C] (H : D.Obj ⥤ C) [H.Additive]
    (Z : C) (w : ∀ b, a.sends b → p b → (Z ⟶ H.obj (Y.obj b)))
    (hw : ∀ {b c} (g : b ⟶ c) (h u k v), w b h u ≫ H.map (Y.map g) = w c k v) :
    ∃! e : Z ⟶ H.obj (E a), ∀ b h u, e ≫ H.map (proj a b h) = w b h u

/-- A lane is the (split) direct sum of quotients by leaf insertions. -/
structure Berth {Y : Test ⥤ D.Obj} (W : Endpoints Y) (n : ℤ) (R : D.Obj) where
  give (r) : W.E (.top n r) ⟶ R
  take (r) : R ⟶ W.E (.top n r)

  constant (r) : D.Constant (give r) ∧ D.Constant (take r)
  split : ∑ r, take r ≫ give r = 𝟙 R
  off (r s) : r ≠ s → give r ≫ take s = 0
  kills (r i h) : W.ins (.top n r) i h ≫ give r = 0

  quotient
    (C : Type 1) [LargeCategory C] [Preadditive C] (H : D.Obj ⥤ C) [H.Additive]
    (Z : C) (w : ∀ r, H.obj (W.E (.top n r)) ⟶ Z)
    (hw : ∀ r i h, H.map (W.ins (.top n r) i h) ≫ w r = 0) :
    ∃! e : H.obj R ⟶ Z, ∀ r, H.map (give r) ≫ e = w r

variable {M : Menu} {S : Finset Nat.Primes}

/-- Lanes pinned, naturally in coefficients. -/
def Berths (A : Plant M S D) : Prop :=
  ∃ (W : ∀ X, Endpoints (A.system.obj X))
    (Q : ∀ X n, Berth (W X) n ((A.ambient X).R n)),
    ∀ X Y f, ∃ g : ∀ a, (W X).E a ⟶ (W Y).E a,
      (∀ a b h, g a ≫ (W Y).proj a b h = (W X).proj a b h ≫ (A.star X Y f).app b) ∧
      ∀ n r,
        g _ ≫ (Q Y n).give r = (Q X n).give r ≫ A.lane X Y f n ∧
          (Q X n).take r ≫ g _ = A.lane X Y f n ≫ (Q Y n).take r

end Plant
end BSDSpec.Ports

end OAI.NumberTheory.BirchSwinnertonDyer
