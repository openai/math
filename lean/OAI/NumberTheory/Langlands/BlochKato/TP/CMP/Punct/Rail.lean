module

public import OAI.NumberTheory.Langlands.BlochKato.TP.CMP.Punct.Oven.Box
public import OAI.NumberTheory.Langlands.BlochKato.TP.CMP.Punct.Octave
public import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Triad
public import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Seam.SeamProfile

/-!
# Compact seams and guard rules input
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.CMP.Punct

open Studio
open scoped NNReal

@[ext]
structure Rail (K : Type) [Group K] [TopologicalSpace K] where
  val : Seam K
  nn : 0 ≤ val
  compact : HasCompactSupport val

namespace Rail

variable {K : Type} [Group K] [TopologicalSpace K]

instance : CoeFun (Rail K) (fun _ => TimeGroup K → ℝ) := ⟨fun u => u.val⟩

instance : Add (Rail K) where
  add u v := ⟨u.val + v.val, add_nonneg u.nn v.nn, u.compact.add v.compact⟩

instance : Zero (Rail K) where
  zero := ⟨0,le_rfl,HasCompactSupport.zero⟩

instance : SMul ℝ≥0 (Rail K) where
  smul r u := ⟨(r:ℝ) • u.val,fun z => mul_nonneg r.coe_nonneg (u.nn z),
    u.compact.mul_left (f := fun _ => (r:ℝ))⟩

instance : PartialOrder (Rail K) :=
  PartialOrder.lift val (fun _ _ => Rail.ext)

variable (u v : Rail K) (r : ℝ≥0)

theorem nonneg (z) : 0 ≤ u z := u.nn z

theorem eq (e : ∀ z, u z = v z) : u = v := Rail.ext (Seam.ext _ _ e)

@[simp] theorem zero_apply (z) : (0 : Rail K) z = 0 := rfl

@[simp] theorem add_apply (z) : (u+v) z = u z + v z := rfl

@[simp] theorem smul_apply (z) : (r • u) z = r * u z := rfl

variable [IsTopologicalGroup K] [CompactSpace K]

omit [IsTopologicalGroup K] [CompactSpace K] in
theorem boxed : ∃ a, u.val.InBox a := Seam.exists_box u.compact

def flip : Rail K := ⟨_,Seam.flip_nonneg.mpr u.nn,u.boxed.choose_spec.flip.compact⟩

variable [MeasurableSpace K] [BorelSpace K]

abbrev profile := u.val.profile u.nn u.boxed
abbrev mass := u.val.mass

@[simp] theorem mass_smul : (r • u).mass = r * u.mass :=
  Seam.mass.map_smul (r:ℝ) _

def cut (i j : ℕ) : Paint K := seam i j u.val

theorem cut_nonneg (i j) : 0 ≤ u.cut i j := seam_nonneg u.nn
theorem cut_mono (i j) {u v : Rail K} (h : u ≤ v) : u.cut i j ≤ v.cut i j :=
  seam_mono i j h

@[simp] theorem flip_cut (i j) : u.flip.cut i j = u.cut j i := Seam.seam_flip ..

@[simp] theorem zero_cut (i j) : (0 : Rail K).cut i j = 0 := map_zero (seam i j)

@[simp] theorem add_cut (i j) : (u+v).cut i j = u.cut i j + v.cut i j :=
  map_add (seam i j) ..

theorem axes {A : Finset ℕ} {i j} (hi : i ∈ A) (hj : j ∈ A) :
    (u.cut i j).axes ⊆ A := by
  by_cases e : i = j
  · simp [cut,e]
  by_cases h : u.val = 0
  · simp [cut,h]
  rw [cut,Twist.axes_seam e h]
  exact Finset.insert_subset hi (Finset.singleton_subset_iff.mpr hj)

end Rail
namespace Oven

variable {K : Type} [Group K] [TopologicalSpace K] [GalCompact K] [Stabilizers K]
  [MeasurableSpace K] [BorelSpace K] (F : Oven K)

def Suffices (a b c : Paint K) : Prop := F.F.Reg {a,b} ∧ F.F.Guard {a,b} c

def Miss (p q : Rail K) : Prop :=
  ∀ x : PlacePt K, x.rational = F.v → ∀ a b, a • x = b • x → 0 < p a → 0 < q b → False

/-- Guard input for the oven. -/
structure Oil : Prop where
  tri {i j k} {p q r : Rail K} :
    i ≠ j → i ≠ k → j ≠ k → Triad p.val q.val r.val →
      F.Suffices (p.cut i j) (q.cut i k) (r.cut j k)
  spray {i j} {p : Rail K} {a b} {s t : ℝ≥0} :
    i ≠ j → 0 ≤ a → 0 ≤ b → 0 < s → 0 < t → s+t=1 →
      ConeSpray (s⁻¹ • p.profile) (t⁻¹ • drop F.v a) (drop F.v b) →
      F.Suffices (p.cut i j) (F.pin j a) (F.pin i b)
  split {i j} {p q : Rail K} :
    i ≠ j → F.Miss p q →
    ∃ y, F.Abroad y ∧ F.Suffices (p.cut i j) (q.cut i j) (tack K j y)
  rules (x : PlacePt K) {p : Profile K} {d : ℝ} {X : Pin} :
    Continuous p → 0 < d → 0 ≤ X → SprayRules x p d X

end Oven
end OAI.NumberTheory.Langlands.BlochKato.TP.CMP.Punct
