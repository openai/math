module
public import OAI.NumberTheory.BirchSwinnertonDyer.CategoryTheory.ExactPair

/-!
# Filtrations by tails

A lightweight explicit interface for cellular filtrations. We include
graded pieces in the data (to facilitate calculations).
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat

open _root_.CategoryTheory CategoryTheory Category Limits

variable {C D : Type*} [Category* C] [Category* D] [Abelian C] [Abelian D]

/-- Decreasing filtration. -/
structure Tail (X : C) where
  F : ℤ → C
  G : ℤ → C
  inc (i) : F i ⟶ X
  weak {i j} (h : i ≤ j) : F j ⟶ F i
  weak_inc {i j} (h : i ≤ j) : weak h ≫ inc i = inc j
  proj (i) : F i ⟶ G i
  ses (i) : IsSES (weak (show i ≤ i+1 by omega)) (proj i)
  R : ℤ → C
  π (i) : X ⟶ R i
  row (i) : IsSES (inc i) (π i)

namespace Tail

attribute [reassoc (attr := simp)] weak_inc

variable {X Y : C} (T : Tail X) (U : Tail Y) {i j k : ℤ}

structure Finite : Prop where
  low : ∃ n, ∀ i ≤ n, IsIso (T.inc i)
  high : ∃ n, ∀ i ≥ n, IsZero (T.F i)

instance (i) : Mono (T.inc i) := (T.row i).mono

abbrev step (i) : T.F (i+1) ⟶ T.F i := T.weak (by omega)

instance (i) : Epi (T.proj i) := (T.ses i).epi

instance (h : i ≤ j) : Mono (T.weak h) := mono_of_mono_fac (T.weak_inc h)

@[simp] lemma weak_refl (i) : T.weak (le_refl i) = 𝟙 _ := by
  rw [← cancel_mono (T.inc i), weak_inc, id_comp]

@[reassoc]
lemma weak_weak (h : j ≤ k) (h' : i ≤ j) :
    T.weak h ≫ T.weak h' = T.weak (h'.trans h) := by
  rw [← cancel_mono (T.inc i)]
  simp

@[reassoc]
lemma step_proj (i) : T.step i ≫ T.proj i = 0 := (T.ses i).zero

@[reassoc]
lemma weak_proj (h : i < j) : T.weak h.le ≫ T.proj i = 0 := by
  rw [← T.weak_weak (show i+1 ≤ j by omega) (by omega), assoc, step_proj, comp_zero]


instance (i) : Epi (T.π i) := (T.row i).epi

/-- Graded piece as subobject of quotient. -/
def edge (i : ℤ) : T.G i ⟶ T.R (i+1) :=
  (T.ses i).desc (T.inc i ≫ T.π (i+1)) (by rw [weak_inc_assoc, (T.row _).zero])

@[reassoc]
lemma proj_edge (i) :
    T.proj i ≫ T.edge i = T.inc i ≫ T.π (i+1) := (T.ses i).g_desc _ _

/-- Filtered morphism. -/
structure Map (f : X ⟶ Y) where
  level (i : ℤ) : T.F i ⟶ U.F i
  level_inc (i : ℤ) : level i ≫ U.inc i = T.inc i ≫ f

variable {T U}

namespace Map

attribute [reassoc] level_inc

variable {f : X ⟶ Y} (m : T.Map U f)

@[reassoc]
lemma weak (h : i ≤ j) : T.weak h ≫ m.level i = m.level j ≫ U.weak h := by
  rw [← cancel_mono (U.inc i)]
  simp [m.level_inc]

def gr (i) : T.G i ⟶ U.G i :=
  (T.ses i).desc (m.level i ≫ U.proj i) (by
    rw [m.weak_assoc, U.step_proj, comp_zero])

@[reassoc]
lemma proj_gr (i) :
    T.proj i ≫ m.gr i = m.level i ≫ U.proj i := (T.ses i).g_desc _ _

def rem (i) : T.R i ⟶ U.R i :=
  (T.row i).desc (f ≫ U.π i) (by
    rw [← m.level_inc_assoc, (U.row i).zero, comp_zero])

@[reassoc]
lemma π_rem (i) : T.π i ≫ m.rem i = f ≫ U.π i := (T.row i).g_desc _ _

@[reassoc]
lemma edge_rem (i) :
    T.edge i ≫ m.rem (i+1) = m.gr i ≫ U.edge i := by
  rw [← cancel_epi (T.proj i), proj_edge_assoc, proj_gr_assoc, π_rem,
    proj_edge, m.level_inc_assoc]

end Map

variable (T) (H : C ⥤ D) [PreservesFiniteLimits H] [PreservesFiniteColimits H]

def map : Tail (H.obj X) where
  F i := H.obj (T.F i)
  G i := H.obj (T.G i)
  R i := H.obj (T.R i)
  inc i := H.map (T.inc i)
  π i := H.map (T.π i)
  proj i := H.map (T.proj i)
  weak h := H.map (T.weak h)
  weak_inc h := by rw [← H.map_comp, weak_inc]
  ses i := (T.ses i).map H
  row i := (T.row i).map H

set_option backward.isDefEq.respectTransparency false in
lemma map_edge (i) :
    (T.map H).edge i = H.map (T.edge i) := by
  rw [← cancel_epi ((T.map H).proj i), proj_edge]
  change H.map _ ≫ H.map _ = H.map _ ≫ H.map _
  rw [← H.map_comp, ← H.map_comp, proj_edge]

lemma Finite.map {T : Tail X} (h : T.Finite) : (T.map H).Finite := by
  constructor
  · obtain ⟨n, hn⟩ := h.low
    exact ⟨n, fun i hi => by
      have := hn i hi
      change IsIso (H.map (T.inc i)); infer_instance⟩
  · obtain ⟨n, hn⟩ := h.high
    exact ⟨n, fun i hi => H.map_isZero (hn i hi)⟩

lemma isZero_G (i) (h : IsZero (T.F i)) : IsZero (T.G i) :=
  IsZero.of_epi_eq_zero (T.proj i) (h.eq_of_src _ _)

lemma isZero_G_low (i) (h : IsIso (T.inc (i+1))) : IsZero (T.G i) := by
  apply (T.ses i).isIso_f_iff.mp
  have : Epi (T.inc i) := epi_of_epi_fac (T.weak_inc (show i ≤ i+1 by omega))
  have := isIso_of_mono_of_epi (T.inc i)
  rw [← isIso_comp_right_iff _ (T.inc i), T.weak_inc]
  exact h

lemma Finite.top {T : Tail X} (h : T.Finite) (P : ℤ → Prop)
    (base : ∀ i, IsZero (T.F i) → P i)
    (step : ∀ i, P (i+1) → P i) (i : ℤ) : P i := by
  obtain ⟨n, hn⟩ := h.high
  by_cases hi : i ≤ n
  · induction i, hi using Int.leInductionDown
    · exact base _ (hn n le_rfl)
    · exact step _ (by simpa)
  exact base _ (hn _ (by omega))

end Tail
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat
