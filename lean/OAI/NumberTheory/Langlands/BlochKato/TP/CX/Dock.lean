module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Fabric.Dot
public import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Fabric.Op.OpDelta
public import OAI.NumberTheory.Langlands.BlochKato.TP.Point.Ring

/-!
# Two arms of a map between spinning fabrics
-/

open OAI.NumberTheory.Langlands.BlochKato

variable {epochIndex : Unit} [epoch : TP.Epoch epochIndex]

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.CX

open Function Studio Studio.Fabric Scale DC


variable {E : Point} {I : Batch}
variable {K : Type} [Group K] [TopologicalSpace K] [IsTopologicalGroup K]
  [CompactSpace K] [MeasurableSpace K] [BorelSpace K]

variable (E I K) in
structure Hull where
  F : Fabric E.R (HD I K)
  spin : F.Spin

namespace Hull

variable (X : Hull E I K)

abbrev dot (s d i) := X.spin.dot s d i
abbrev co (s d i) := (X.F.slot s d).H i

end Hull

set_option backward.isDefEq.respectTransparency.types false in
structure Dock (U P X : Hull E I K) where
  p : U.F.Op P.F ∅ 0
  x : U.F.Op X.F ∅ 0

/-- Hot spots where the vertical laws are needed. -/
structure Pier (Use : Fabric E.R (HD I K) → Prop)
    (s : Set (HD I K)) (d : HD I K) (i : ℤ) : Prop where
  finite : s.Finite
  conc : ∀ F, Use F → F.Reg s ∧ (F.slot s d).Pure i


namespace Dock

variable {U P X : Hull E I K}
variable {s t : Set (HD I K)} {d e : HD I K} {i j : ℤ}
variable (m : Dock U P X)

abbrev pH (s d i) : U.co s d i →ₗ[E.R] P.co s d i := (m.p.every s d).H i
abbrev xH (s d i) : U.co s d i →ₗ[E.R] X.co s d i := (m.x.every s d).H i

structure Rocks (m : Dock U P X) (Use : Fabric E.R (HD I K) → Prop) : Prop where
  uUse : Use U.F
  pUse : Use P.F
  xUse : Use X.F
  pStirs : ∀ f, m.p.Stirs U.spin P.spin f
  xStirs : ∀ f, m.x.Stirs U.spin X.spin f
  inj : ∀ ⦃s d i⦄, Pier Use s d i → Injective (m.pH s d i)
  surj : ∀ ⦃s d i⦄, Pier Use s d i → Surjective (m.xH s d i)


/-- Underlying pairing before movement. -/
def Pair (a : P.co s d i) (b : X.co s d i) : Prop :=
  ∃ z, m.pH s d i z = a ∧ m.xH s d i z = b

def relation (s d i) : Submodule E.R (P.co s d i × X.co s d i) :=
  LinearMap.range ((m.pH s d i).prod (m.xH s d i))

theorem mem_relation {a : P.co s d i} {b : X.co s d i} :
    (a,b) ∈ m.relation s d i ↔ m.Pair a b := by
  simp [relation, Pair]

theorem paired (z : U.co s d i) : m.Pair (m.pH s d i z) (m.xH s d i z) :=
  ⟨z,rfl,rfl⟩

namespace Pair

variable {m} {a : P.co s d i} {b : X.co s d i}
variable {Use : Fabric E.R (HD I K) → Prop}

theorem up (h : m.Pair a b) (k : d ≤ e) :
    m.Pair ((P.F.up s k).H i a) ((X.F.up s k).H i b) := by
  obtain ⟨z,rfl,rfl⟩ := h
  exact ⟨_, square_H (m.p.every_up s k) i z, square_H (m.x.every_up s k) i z⟩

theorem res (h : m.Pair a b) (k : s ⊆ t) :
    m.Pair ((P.F.res k d).H i a) ((X.F.res k d).H i b) := by
  obtain ⟨z,rfl,rfl⟩ := h
  exact ⟨_, square_H (m.p.every_res k d) i z, square_H (m.x.every_res k d) i z⟩

theorem transport (h : m.Pair a b) (k : d ≤ e)
    (hu : U.F.To s d t e) (hp : P.F.To s d t e) (hx : X.F.To s d t e) :
    m.Pair (hp.map.H i a) (hx.map.H i b) := by
  obtain ⟨z,rfl,rfl⟩ := h
  exact ⟨_, square_H (m.p.every_to k hu hp) i z, square_H (m.x.every_to k hu hx) i z⟩

theorem delta (h : m.Pair a b)
    (hu : U.F.Row t s e d) (hp : P.F.Row t s e d) (hx : X.F.Row t s e d) (ij : i+1 = j) :
    m.Pair (P.F.delta t s e d i j a) (X.F.delta t s e d i j b) := by
  obtain ⟨z,rfl,rfl⟩ := h
  exact ⟨_, m.p.every_delta hu hp ij z, m.x.every_delta hu hx ij z⟩

theorem act (h : m.Pair a b) (k : m.Rocks Use) {f : I.Mix} (hd : Laid f d) :
    m.Pair ((P.spin.act f s d).H i a) ((X.spin.act f s d).H i b) := by
  obtain ⟨z,rfl,rfl⟩ := h
  exact ⟨_, (((k.pStirs f).cut _).H _ hd hd i z).symm,
    (((k.xStirs f).cut _).H _ hd hd i z).symm⟩

theorem mono (h : m.Pair a b) (k : m.Rocks Use) (hp : Pier Use s d i) (hz : a = 0) :
    b = 0 := by
  obtain ⟨z,rfl,rfl⟩ := h
  rw [k.inj hp (hz.trans (map_zero _).symm), map_zero]

end Pair
end Dock
end OAI.NumberTheory.Langlands.BlochKato.TP.CX
