module

public import OAI.NumberTheory.Langlands.AffineEnd
import Mathlib.Analysis.InnerProductSpace.Continuous

/-! # Bundled finite nonempty catalogs of endpoints -/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.Bose

open Filter Topology


structure Fan (E : Type) where
  I : Type
  [finite : Fintype I]
  [nonempty : Nonempty I]
  e : I → AffineEnd E

attribute [instance] Fan.finite Fan.nonempty

namespace Fan

variable {E : Type}

instance : Membership (AffineEnd E) (Fan E) := ⟨fun f a => ∃ i, f.e i = a⟩

theorem mem (f : Fan E) (i) : f.e i ∈ f := ⟨_, rfl⟩

open Classical in
def set (f : Fan E) : Finset (AffineEnd E) := Finset.univ.image f.e

@[simp] theorem mem_set {f : Fan E} {a} : a ∈ f.set ↔ a ∈ f := by simp [set]; rfl

theorem nes (f : Fan E) : f.set.Nonempty := ⟨_, mem_set.mpr (f.mem (Classical.ofNonempty))⟩

def single (a : AffineEnd E) : Fan E := ⟨Unit, fun _ => a⟩

@[simp] theorem mem_single {a b : AffineEnd E} : b ∈ single a ↔ b = a :=
  ⟨fun ⟨_, e⟩ => e.symm, fun h => ⟨(), h.symm⟩⟩

instance : Max (Fan E) := ⟨fun f g => ⟨f.I ⊕ g.I, Sum.elim f.e g.e⟩⟩

@[simp] theorem mem_max {a} {f g : Fan E} : a ∈ f ⊔ g ↔ a ∈ f ∨ a ∈ g := Sum.exists

structure Peak (f : Fan E) (o : AffineEnd E) : Prop where
  mem : o ∈ f
  lt : ∀ a ∈ f, a = o ∨ a.2 < o.2

theorem peak_single (a : AffineEnd E) : Peak (single a) a := ⟨by simp, by simp⟩

variable [NormedAddCommGroup E]

def move (f : Fan E) (w : AffineEnd E) : Fan E := ⟨f.I, fun i => f.e i + w⟩

theorem mem_move {a w} {f : Fan E} : a ∈ f.move w ↔ ∃ b ∈ f, b + w = a := by
  constructor
  · rintro ⟨i, rfl⟩; exact ⟨_, f.mem i, rfl⟩
  · rintro ⟨_, ⟨i, rfl⟩, rfl⟩; exact (f.move w).mem i

instance : Add (Fan E) :=
  ⟨fun f g => ⟨f.I × g.I, fun i => f.e i.1 + g.e i.2⟩⟩

theorem mem_add {a} {f g : Fan E} : a ∈ f+g ↔ ∃ b ∈ f, ∃ c ∈ g, b+c = a := by
  constructor
  · rintro ⟨⟨i, j⟩, rfl⟩; exact ⟨_, f.mem i, _, g.mem j, rfl⟩
  · rintro ⟨_, ⟨i, rfl⟩, _, ⟨j, rfl⟩, rfl⟩; exact (f+g).mem (i, j)

variable [InnerProductSpace ℝ E]

def prof (f : Fan E) (z : E) : ℝ := f.set.sup' f.nes fun a => aff a z

variable {f g : Fan E} {a : AffineEnd E}

theorem le_prof (ha : a ∈ f) : aff a ≤ f.prof :=
  fun z => Finset.le_sup' (fun a => aff a z) (mem_set.mpr ha)

theorem fee_le (ha : a ∈ f) : a.2 ≤ f.prof 0 := by simpa using le_prof ha 0

theorem prof_le {z b} (h : ∀ a ∈ f, aff a z ≤ b) : f.prof z ≤ b :=
  Finset.sup'_le _ _ fun _ ha => h _ (mem_set.mp ha)

theorem prof_le_iff {z b} : f.prof z ≤ b ↔ ∀ a ∈ f, aff a z ≤ b :=
  ⟨fun h _ ha => (le_prof ha _).trans h, prof_le⟩

theorem exists_eq (f : Fan E) (z) : ∃ a ∈ f, f.prof z = aff a z := by
  simpa only [prof, mem_set] using Finset.exists_mem_eq_sup' f.nes (fun a => aff a z)

theorem exists_index (f : Fan E) (z) : ∃ i, f.prof z = aff (f.e i) z := by
  obtain ⟨_, ⟨i, rfl⟩, h⟩ := f.exists_eq z; exact ⟨i, h⟩

theorem prof_eq (f : Fan E) (z) : f.prof z = ⨆ i, aff (f.e i) z := by
  classical
  simp [prof, set, Finset.sup'_image, Finset.sup'_univ_eq_ciSup]

theorem convex (f : Fan E) : IsAffSup f.prof := by
  rw [funext f.prof_eq]
  exact IsAffSup.iSup (u := fun i => aff (f.e i)) (fun _ => .aff _)

theorem pl (f : Fan E) : IsPL f.prof := f.convex.isPL

@[simp] theorem prof_single (a : AffineEnd E) : (single a).prof = aff a := by
  ext; simp [prof_eq, single]

@[simp] theorem prof_max (f g : Fan E) (z) : (f ⊔ g).prof z = max (f.prof z) (g.prof z) := by
  apply eq_of_forall_ge_iff
  intro
  simp only [prof_le_iff, max_le_iff, mem_max, or_imp, forall_and]

@[simp] theorem prof_move (f : Fan E) (w z) :
    (f.move w).prof z = f.prof z + aff w z := by
  apply le_antisymm
  · refine prof_le fun a ha => ?_
    obtain ⟨b, h, rfl⟩ := mem_move.mp ha
    rw [aff_add]; exact add_le_add (le_prof h _) le_rfl
  · obtain ⟨a, h, e⟩ := f.exists_eq z
    rw [e, ← aff_add]
    exact le_prof (mem_move.mpr ⟨_, h, rfl⟩) _

@[simp] theorem prof_add (f g : Fan E) (z) :
    (f+g).prof z = f.prof z + g.prof z := by
  apply le_antisymm
  · refine prof_le fun a ha => ?_
    obtain ⟨b, h, c, k, rfl⟩ := mem_add.mp ha
    rw [aff_add]; exact add_le_add (le_prof h _) (le_prof k _)
  · obtain ⟨a, h, e⟩ := f.exists_eq z
    obtain ⟨b, k, d⟩ := g.exists_eq z
    rw [e, d, ← aff_add]
    exact le_prof (mem_add.mpr ⟨_, h, _, k, rfl⟩) _

theorem Peak.near (h : f.Peak a) : f.prof =ᶠ[𝓝 0] aff a := by
  have hi (i) : ∀ᶠ z in 𝓝 0, aff (f.e i) z ≤ aff a z := by
    rcases h.lt _ (f.mem i) with he|he
    · simp [he]
    have ca (e : AffineEnd E) : Continuous (aff e) := by unfold aff; fun_prop
    filter_upwards [(isOpen_lt (ca _) (ca _)).mem_nhds
      (show aff (f.e i) 0 < aff a 0 by simpa)] with z hz
    exact hz.le
  filter_upwards [eventually_all.mpr hi] with z hz
  refine le_antisymm (prof_le ?_) (le_prof h.mem z)
  rintro _ ⟨i, rfl⟩; exact hz i

theorem Peak.fee (h : f.Peak a) : f.prof 0 = a.2 := by
  simpa using h.near.self_of_nhds

theorem Peak.max (h : f.Peak a) (l : g.prof 0 < f.prof 0) : (f ⊔ g).Peak a := by
  rw [h.fee] at l
  refine ⟨mem_max.mpr (.inl h.mem), fun b hb => ?_⟩
  exact (mem_max.mp hb).elim (h.lt b) (fun m => .inr ((fee_le m).trans_lt l))

end Fan
end OAI.NumberTheory.Langlands.Bose
