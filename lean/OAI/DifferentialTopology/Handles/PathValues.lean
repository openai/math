module

public import OAI.DifferentialTopology.Handles.PathTransport

/-! Transport values along paths between two fixed endpoints. -/

namespace OAI

@[expose] public section

open Set Function Filter Topology TopologicalSpace Metric Module
set_option autoImplicit false
noncomputable section
namespace DifferentialTopology.Handles

variable {X Y : Type}
 [TopologicalSpace X]
 [TopologicalSpace Y]
variable {U : Set X} {G : Type} [Group G] {H : (timeParameter → X) → G}

def transportValues (U : Set X) (H : (timeParameter → X) → G) (x y : X) : Set G :=
   {a| ∃ p : timeParameter → X, ContinuousInto p U ∧ p 0 = x ∧ p 1 = y ∧ H p = a}

variable {x y z : X} {a b c : G}

lemma IsPathTransport.one_mem (h : IsPathTransport U H) (q : x ∈ U) : 1 ∈ transportValues U H x x :=
    ⟨_,.const q, rfl, rfl, h.const x q⟩

omit [Group G] in
lemma ContinuousInto.leads {p : timeParameter → X} (i : ContinuousInto p U) :
    H p ∈ transportValues U H (p 0) (p 1) :=
   ⟨_, i, rfl, rfl, rfl⟩

lemma IsPathTransport.chain (h : IsPathTransport U H)
   (i : a ∈ transportValues U H x y) (j : b ∈ transportValues U H y z) :
   a*b ∈ transportValues U H x z := by
   obtain ⟨_, p, rfl, rfl, rfl⟩ := i
   obtain ⟨_, q, u, rfl, rfl⟩ := j
   exact ⟨_, p.link q u.symm, concatPath_zero .., concatPath_one .., h.map_concat p q u.symm⟩

lemma IsPathTransport.inv_mem (h : IsPathTransport U H) (i : a ∈ transportValues U H x y) :
   a⁻¹ ∈ transportValues U H y x := by
   obtain ⟨_, p, rfl, rfl, rfl⟩ := i
   exact ⟨_, p.precomp unitInterval.continuous_symm, by simp, by simp, h.map_reverse p⟩

omit [Group G] in lemma transportValues_place {V : Set Y} {f : X → Y} {J : (timeParameter → Y) → G}
    (c : ContinuousOn f U) (d : MapsTo f U V) :
   transportValues U (fun p => J (f ∘ p)) x y ⊆ transportValues V J (f x) (f y) := by
    rintro _ ⟨_, p, rfl, rfl, rfl⟩
    exact ⟨_, p.comp c d, rfl, rfl, rfl⟩

omit [Group G] in lemma transportValues_mono {U': Set X} (s : U ⊆ U') :
   transportValues U H x y ⊆ transportValues U' H x y := by
    rintro _ ⟨_, p, rfl, rfl, rfl⟩
    exact ⟨_, p.mono s, rfl, rfl, rfl⟩

/-- Prefixing a loop's basing. -/
notation:72 x:73 " ◩ " y:72 => MulAut.conj x y

@[simp] lemma conj_one_left (a : G) : 1 ◩ a = a := by simp
lemma conj_mul (a b c : G) : (a*b) ◩ c = a ◩ b ◩ c := by rw[map_mul]; rfl
lemma IsPathTransport.conj_mem (h : IsPathTransport U H) (i : a ∈ transportValues U H x y)
    (j : b ∈ transportValues U H y y) :
    a ◩ b ∈ transportValues U H x x := h.chain (h.chain i j) (h.inv_mem i)

end DifferentialTopology.Handles

end

end

end OAI
