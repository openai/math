module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Template.Reserve.Testable
public import OAI.NumberTheory.Langlands.Study
public import OAI.NumberTheory.Langlands.TiltOfCp

/-!
# Testability on a study

The parameter budget is a finite family of regular tilt scalars, accessed via
observations modulo the prime (at arbitrary perfection levels). A finite
budget allows choosing projected stars **before** the approximation
precision, in the interpolation comparison.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Template

open BLine Literal OC Oscillator Filter
open scoped Topology

abbrev FieldOf (p : ℕ) [Fact p.Prime] := Tilt p (Cp p)

variable {p : ℕ} [Fact p.Prime]

abbrev PointsOf (U : Set (BLine (FieldOf p))) := {z : FieldOf p // pt z ∈ U}

/-- A mod-p observation. -/
def observe (g : FieldOf p → FieldOf p) (n : ℕ) (z : FieldOf p) (v : QpBar p) : Prop :=
  ‖algebraMap _ _ v - (g z).val n‖ ≤ (p : ℝ)⁻¹

def observations {α : Type} (G : Set (FieldOf p → FieldOf p)) (z : α → FieldOf p) :
    Set (α → QpBar p → Prop) :=
  {o | ∃ g ∈ G, ∃ n, o = observe g n ∘ z}

variable {s : Scale} {N L M : Type} {D : ProbeData.{1}} {f : Frame s}
  {r : Reader s (QpBar p) N D} [Finite L]
  {S : Study (FieldOf p)} {U V : Set (BLine (FieldOf p))}
  {G H : Set (FieldOf p → FieldOf p)} {α β : Type}

namespace Reserve

variable (R : Reserve f r)

/-- The probe family needs only a finite observation budget for testability on U. -/
def Informed (S : Study (FieldOf p)) (U : Set (BLine (FieldOf p)))
    (y : FieldOf p → Probe D L) : Prop :=
  ∃ G : Set (FieldOf p → FieldOf p), G.Finite ∧ (∀ g ∈ G, S.RegOn U g) ∧
    R.Testable (observations G (Subtype.val : PointsOf U → _)) (y ∘ Subtype.val)

variable {R} {z : α → FieldOf p} {x y : FieldOf p → Probe D L}

lemma Testable.more {a : α → Probe D L} (h : R.Testable (observations G z) a)
    (i : G ⊆ H) : R.Testable (observations H z) a := by
  apply h.mono
  rintro _ ⟨g, hg, n, rfl⟩
  exact ⟨g, i hg, n, rfl⟩

lemma Testable.via {a : α → Probe D L} (h : R.Testable (observations G z) a) (u : β → α) :
    R.Testable (observations G (z ∘ u)) (a ∘ u) := by
  apply h.comp
  rintro _ ⟨g, hg, n, rfl⟩
  exact ⟨_, ⟨g, hg, n, rfl⟩, fun _ _ => id⟩

lemma Testable.informed (h : R.Testable (observations G id) y)
    (hG : G.Finite) (hreg : ∀ g ∈ G, S.RegOn U g) :
    R.Informed S U y :=
  ⟨G, hG, hreg, h.via Subtype.val⟩

namespace Informed

lemma const (law : R.Law) (P : Probe D L) : R.Informed S U (fun _ => P) :=
  (law.const P).informed Set.finite_empty (by simp)

lemma mono (h : R.Informed S U y) (i : V ⊆ U) : R.Informed S V y := by
  obtain ⟨G, hg, hr, h⟩ := h
  exact ⟨G, hg, fun _ e => (hr _ e).mono i,
    h.via (fun z : PointsOf V => ⟨z, i z.property⟩)⟩

lemma congr (h : R.Informed S U x) (he : ∀ z, pt z ∈ U → x z = y z) :
    R.Informed S U y := by
  obtain ⟨G, hg, hr, h⟩ := h
  refine ⟨G, hg, hr, ?_⟩
  have : x ∘ (Subtype.val : PointsOf U → _) = y ∘ Subtype.val :=
    funext fun t => he _ t.property
  rwa [← this]

lemma pull [Finite M] (h : R.Informed S U y) (law : R.Law) (F : M → L) :
    R.Informed S U (fun t => (y t).pull F) := by
  obtain ⟨G, hg, hr, h⟩ := h
  exact ⟨G, hg, hr, h.pull law F⟩

lemma mul [Helpers] (hx : R.Informed S U x) (hy : R.Informed S U y) (law : R.Law) :
    R.Informed S U (fun t => x t * y t) := by
  obtain ⟨G, hg, hr, hx⟩ := hx
  obtain ⟨H, hh, hr', hy⟩ := hy
  exact ⟨G ∪ H, hg.union hh, fun _ e => Or.elim e (hr _) (hr' _),
    (hx.more Set.subset_union_left).mul (hy.more Set.subset_union_right) law⟩

end Informed
end Reserve

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Template
