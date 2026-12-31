module

public import OAI.NumberTheory.Langlands.BlochKato.Cart
public import OAI.NumberTheory.Langlands.BlochKato.Radar
public import OAI.NumberTheory.Langlands.BlochKato.Section.Scope.Pool
public import OAI.NumberTheory.Langlands.BlochKato.PhaseScript
public import OAI.NumberTheory.Langlands.BlochKato.Section.Paste
import OAI.NumberTheory.Langlands.BlochKato.Monomial

/-!
# Input kit for the P9 workshop

Generic cart, transverse radar, and small interaction subspaces for bad primes.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato

open Section ArithmeticIntersections.Packet Mark Lab EN _root_.Topology
open _root_.Filter (Tendsto atTop)

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
  {B : Surface G} {F : Fam B.D}

def Surface.far (B : Surface G) (i : Bool) (p : B.Bad) : B.D := B.pole i p.val 1

namespace Section.Fam

abbrev farScope (F : Fam B.D) (i) (p : B.Bad) := F.axisScope (B.far i p) F.free i

structure Model.Far (M : F.Model) (i : Bool) (p : B.Bad) : Prop where
  near : Near (B.far i p) F.free M
  adm : M.Admissible
  chi : M.chi = 0

end Section.Fam

structure Kit (F : Fam B.D) [Scene F] [Gates F] extends Cart F where
  radar : Radar F
  finite : Finite B.Bad
  small : ∀ i (p : B.Bad), (F.farScope i p).Pool

variable [Scene F] [Gates F]

structure Cart.FarOK (C : Cart F) {i} {p : B.Bad} (P : (F.farScope i p).Pool) : Prop where
  valid : P.Valid
  sun {s} (hs : IsReg s) (a) : (F.farScope i p).sun (C.amb.line s a).val ∈ P.set
  dense {x} (hx : x ∈ P.set) : ∃ M : ℕ → F.Model, (∀ n, (M n).Far i p) ∧
    Tendsto (fun n => (F.farScope i p).pt (M n)) atTop (𝓝 x)


def Kit.farSet (K : Kit F) : Finset (Bool × B.Bad) :=
  letI := K.finite
  letI := Fintype.ofFinite B.Bad
  Finset.univ

def Kit.deepSlot (K : Kit F) : B.D := ∑ a ∈ K.farSet, Function.uncurry B.far a

/-- Preliminaries to validity; `Kit.Valid` will add radar validity. -/
structure Kit.Basic (K : Kit F) : Prop extends K.toCart.Valid where
  ren (g : Sym) : K.radar.symm (F.ren g)
  gate (g : Circuit) : K.radar.symm (F.gate g)
  small (i) (p : B.Bad) : K.toCart.FarOK (K.small i p)


namespace Surface

variable (B)

theorem far_eq (i p) : B.far i p = B.axis i (B.prime p.val (Mask.const 1)) := rfl

theorem far_nonneg (i p) : 0 ≤ B.far i p := B.pole_nonneg _ _ zero_le_one

@[simp] theorem deg_far (i p) : B.D.deg (B.far i p) = wp i (logPrime p.val) 0 := by
  simp [far_eq]

theorem deg_far_pos (i p) : 0 < B.D.deg (B.far i p) i := by
  simpa using logPrime_pos p.val

@[simp] theorem age_far (i p) : B.age (B.far i p) = 0 := by simp [far_eq]

@[simp] theorem far_mem_pr (i p) : B.far i p ∈ B.D.pr := by simp [far_eq]

theorem depth_far_zero {j : Bool} {q : Nat.Primes} {i : Bool} {p : B.Bad}
    (h : ¬(j = i ∧ q = p.val)) : B.depth q (B.side j (B.far i p)) = 0 := by
  by_cases e : j = i
  · have e' : q ≠ p.val := fun x => h ⟨e,x⟩
    simp [far_eq, e, e']
  · simp [far_eq, e]

theorem separate_far_of {d} (hd : 0 ≤ d) {i} {p : B.Bad}
    (he : B.depth p.val (B.side i d) = 0) : Separate d (B.far i p) := by
  refine le_antisymm (B.le_iff.mpr ⟨?_,fun j => B.axis_le.mpr fun q => ?_⟩)
    (le_inf hd (B.far_nonneg _ _))
  · rw [map_inf, map_zero, age_far]; exact inf_le_right
  · rw [map_inf, map_inf, map_zero, map_zero]
    by_cases h : j = i ∧ q = p.val
    · rw [h.1, h.2, he]; exact inf_le_left
    · rw [B.depth_far_zero h]; exact inf_le_right

theorem separate_far {i j} {p q : B.Bad} (h : (i,p) ≠ (j,q)) :
    Separate (B.far i p) (B.far j q) := by
  refine B.separate_far_of (B.far_nonneg _ _) (B.depth_far_zero fun ⟨a,b⟩ => ?_)
  exact h (Prod.ext a.symm (Subtype.ext b.symm))

variable {B}

theorem Slot.separate_far {d} (hd : B.Slot d) (i) (p : B.Bad) : Separate d (B.far i p) :=
  B.separate_far_of hd.nonneg (hd.depth_bad i p.property)

end Surface

namespace Kit

variable (K : Kit F)

@[simp] theorem mem_farSet (a) : a ∈ K.farSet :=
  letI := K.finite
  letI := Fintype.ofFinite B.Bad
  Finset.mem_univ a

theorem split_far : Section.Split K.farSet (Function.uncurry B.far) where
  nonneg _ _ := B.far_nonneg _ _
  apart _ _ _ _ h := B.separate_far h

theorem deepSlot_nonneg : 0 ≤ K.deepSlot := K.split_far.total

@[simp] theorem age_deepSlot : B.age K.deepSlot = 0 := by
  simp [deepSlot, Function.uncurry]

@[simp] theorem deepSlot_mem_pr : K.deepSlot ∈ B.D.pr := by
  simp [B.mem_pr]

theorem separate_deepSlot {d} (hd : B.Slot d) : Separate d K.deepSlot :=
  Separate.sum hd.nonneg fun _ _ => hd.separate_far _ _

end Kit

end OAI.NumberTheory.Langlands.BlochKato
