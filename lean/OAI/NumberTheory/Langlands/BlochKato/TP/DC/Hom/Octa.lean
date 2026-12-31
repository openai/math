module

public import OAI.NumberTheory.Langlands.BlochKato.TP.DC.Diagram

/-!
# Triangle of cones for a composite
-/

@[expose] public section

noncomputable section

open Function

namespace OAI.NumberTheory.Langlands.BlochKato.TP
namespace DC

variable {R : Type} [Ring R]

namespace Hom

variable {X Y Z : DC R} (f : X ⟶d Y) (g : Y ⟶d Z)

/-- Map on cones by postcomposition. -/
def oct₁ : f.cone ⟶d (g.comp f).cone :=
  f.coneMap _ X.id g (fun _ ↦ rfl)

/-- Map on cones by varying source. -/
def oct₂ : (g.comp f).cone ⟶d g.cone :=
  coneMap _ _ f Z.id (fun _ ↦ rfl)

@[simp] theorem oct₁_f (w) : (oct₁ f g).f w = (w.1, g.f w.2) := rfl
@[simp] theorem oct₂_f (w) : (oct₂ f g).f w = (f.f w.1, w.2) := rfl

/-- Boundary in the octahedral LES. -/
def octδ (i j : ℤ) (h : i+1=j) : g.cone.H i →ₗ[R] f.cone.H j :=
  (f.coneIn.H j).comp (g.coneBd i j h)

theorem octδ_cls (i j) (h : i+1=j) {w} (dw : g.cone.d w = 0) :
    octδ f g i j h (g.cone.cls i w) = f.cone.cls j (0, w.1) := by
  have d₁ : Y.d w.1 = 0 := neg_eq_zero.mp (congrArg Prod.fst dw)
  rw [octδ, LinearMap.comp_apply, g.coneBd_cls i j h dw, f.coneIn.H_cls j d₁]
  rfl

/-- View cone(g) in cone(oct₁). -/
def octS : g.cone ⟶d (oct₁ f g).cone :=
  g.coneMap _ f.coneIn (g.comp f).coneIn (fun _ ↦ rfl)

@[simp] theorem octS_f (w) : (octS f g).f w = ((0,w.1), (0,w.2)) := rfl

theorem octS_quasi : (octS f g).Quasi :=
  (f.cone_short.cones (g.comp f).cone_short g (oct₁ f g) (DC.id _)
    (fun _ ↦ rfl) (fun _ ↦ rfl)).quasi_first.mpr ((quasi_iff _).mp (quasi_id _))

/-- Retract. -/
def octR : (oct₁ f g).cone ⟶d g.cone where
  f := {
    toFun := fun z ↦ (z.1.2 + f.f z.2.1, z.2.2)
    map_add' := by intros; ext <;> simp [add_assoc, add_left_comm]
    map_smul' := by intros; ext <;> simp [smul_add]
  }
  d_f z := by
    apply Prod.ext
    · simp
      rw [add_comm]
    · simp [add_assoc]
  p_f := by simp

@[simp] theorem octR_f (z) : (octR f g).f z = (z.1.2 + f.f z.2.1, z.2.2) := rfl

theorem octR_S : (octR f g).comp (octS f g) = g.cone.id := by ext <;> simp

theorem octR_quasi : (octR f g).Quasi :=
  Quasi.of_comp_right (by rw [octR_S]; exact quasi_id _) (octS_quasi f g)

theorem oct₂_eq : oct₂ f g = (octR f g).comp (oct₁ f g).coneIn := by ext <;> simp

theorem octδ_octR (i j) (h : i+1=j) (a) :
    octδ f g i j h ((octR f g).H i a) = (oct₁ f g).coneBd i j h a := by
  obtain ⟨b, rfl⟩ := (octS_quasi f g i).2 a
  rw [← LinearMap.comp_apply _ _ b, ← comp_H, octR_S, id_H, LinearMap.id_apply]
  obtain ⟨w, -, dw, rfl⟩ := g.cone.exists_cls b
  rw [octδ_cls _ _ _ _ _ dw, (octS f g).H_cls _ dw,
    coneBd_cls _ _ _ _ ((octS f g).cycle dw)]
  rfl

theorem exact_oct (i) : Exact ((oct₁ f g).H i) ((oct₂ f g).H i) := by
  intro y
  rw [← (oct₁ f g).exact_coneIn i, oct₂_eq, comp_H, LinearMap.comp_apply,
    ← (octR_quasi f g i).1.eq_iff (a := ((oct₁ f g).coneIn.H i) y), map_zero]

theorem exact_oct₂ (i j) (h : i+1=j) :
    Exact ((oct₂ f g).H i) (octδ f g i j h) := by
  intro b
  obtain ⟨a, rfl⟩ := (octR_quasi f g i).2 b
  rw [octδ_octR, (oct₁ f g).exact_coneBd i j h, oct₂_eq, comp_H]
  simp [Set.mem_range, (octR_quasi f g i).1.eq_iff]

theorem exact_oct₁ (i j) (h : i+1=j) :
    Exact (octδ f g i j h) ((oct₁ f g).H j) := by
  intro a
  rw [(oct₁ f g).exact_coneH i j h]
  constructor
  · rintro ⟨x, rfl⟩; exact ⟨_, octδ_octR f g i j h x⟩
  · rintro ⟨y, rfl⟩
    obtain ⟨x, rfl⟩ := (octR_quasi f g i).2 y
    exact ⟨_, (octδ_octR f g i j h x).symm⟩

theorem cone_van_comp (i) (hf : f.cone.Van i) (hg : g.cone.Van i) :
    (g.comp f).cone.Van i := van_middle (exact_oct f g i) hf hg

theorem cone_van_left (i) (hg : g.cone.Van (i-1)) (h : (g.comp f).cone.Van i) :
    f.cone.Van i :=
  van_middle (exact_oct₁ f g (i-1) i (by omega)) hg h

theorem cone_van_right (i) (h : (g.comp f).cone.Van i) (hf : f.cone.Van (i+1)) :
    g.cone.Van i :=
  van_middle (exact_oct₂ f g i _ rfl) h hf

end Hom

end DC
end OAI.NumberTheory.Langlands.BlochKato.TP
