module

public import OAI.NumberTheory.BSD.C02.Launch.Square
public import OAI.NumberTheory.BSD.C03.Place.Defs
public import OAI.NumberTheory.BSD.C03.Ops
public import OAI.NumberTheory.BSD.Cat.Mat.Defs

@[expose] public section
noncomputable section
open OAI.NumberTheory.ShaFiniteness Stage Obj OAI.NumberTheory.HeckeWeil.AR Filter
open scoped Topology

namespace OAI.NumberTheory.BSD.C02

namespace CoGraphs
variable {G : Stage} {X : G.Obj}

/-- Graph row `[id, f]`. -/
def row (f : X.End) : X ×ₒ X ⟶ₒ X := X.id.desc f

/-- Fork row `[id, f, id, g]`. -/
def fork (f g : X.End) : (X ×ₒ X) ×ₒ (X ×ₒ X) ⟶ₒ X :=
  (row f).desc (row g)

@[simp] theorem row_apply (f : X.End) (p) : row f p = p.1 + f p.2 := rfl
@[simp] theorem fork_apply (f g : X.End) (p) : fork f g p = row f p.1 + row g p.2 := rfl

end CoGraphs
open CoGraphs Graphs

structure CoGraphs (F : NF) {A : AC} [A.Tensor] (v : F.Pl → A.Place) where
  weight (p) : (v p).n = F.wt p
  coprime {p q} : p ≠ q → (v p).coprime (v q)
  U : Ultrafilter ℕ+
  large : (U : Filter ℕ+) ≤ Lit.dlarge

  B : ℕ → A.Bundle
  neutral (j) : (B j).Neutral
  rank (j) : (B j).rank = 1
  unitIso : B 0 ≅ᵦ A.unit
  tensIso {i j k : ℕ} (e : i + j = k) : B k ≅ᵦ B i ⊗ᵦ B j
  assoc {i j k ij jk ijk}
      (e₁ : i + j = ij) (e₂ : ij + k = ijk)
      (e₃ : j + k = jk) (e₄ : i + jk = ijk) :
    (B i).fiber.id ⊗ₕ (tensIso e₃).fiber.hom ∘ₒ (tensIso e₄).fiber.hom =
    (Obj.assoc _ _ _).hom ∘ₒ
      (tensIso e₁).fiber.hom ⊗ₕ (B k).fiber.id ∘ₒ (tensIso e₂).fiber.hom
  unitRight (i) :
    (B i).fiber.id = (Obj.unitRight _).hom ∘ₒ
      (B i).fiber.id ⊗ₕ unitIso.fiber.hom ∘ₒ (tensIso (Nat.add_zero i)).fiber.hom
  unitLeft (j) :
    (B j).fiber.id = (Obj.unitLeft _).hom ∘ₒ
      unitIso.fiber.hom ⊗ₕ (B j).fiber.id ∘ₒ (tensIso (Nat.zero_add j)).fiber.hom

  map (j : ℕ) : Sq F j →+* (B j).fiber.End
  tendsto_rank {j} (M : Sq F j) :
    Tendsto M.rank U (𝓝 (len (map j M).range))
  braid {i j k} (e : i + j = k) (e' : j + i = k) :
    (tensIso e').fiber.hom ∘ₒ map k (Sq.braid F e e') =
      (Obj.braid _ _).hom ∘ₒ (tensIso e).fiber.hom
  tens_nat {i j k} (e : i + j = k) (M : Sq F i) (N : Sq F j) :
    (tensIso e).fiber.hom ∘ₒ map k (M.tens e N) =
      map i M ⊗ₕ map j N ∘ₒ (tensIso e).fiber.hom

  graph_deg {j} {M : Sq F j} {b} : Growth M b →
    ↑(-b) ≤ (B j ×ᵦ B j).deg (row (map j M)).ker
  fork_deg {j} {M N : Sq F j} {b} : Growth M b → Growth N b →
    ↑(-b) ≤
      ((B j ×ᵦ B j) ×ᵦ (B j ×ᵦ B j)).deg (fork (map j M) (map j N)).ker
  depth {M : Sq F 0} {p} {t} : 0 < t → M.Deeper p t →
    (v p).spec t (B 0 ×ᵦ B 0) (row (map 0 M)).ker =
      (v p).spec t (B 0 ×ᵦ B 0) (fst ..).ker

end OAI.NumberTheory.BSD.C02
