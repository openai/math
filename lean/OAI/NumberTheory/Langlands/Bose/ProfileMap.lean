module

public import OAI.NumberTheory.Langlands.Bose.Lens

@[expose] public section
noncomputable section

/-! # Clause profiles -/

namespace OAI.NumberTheory.Langlands.Bose.Clause

variable {E : Type}

theorem mem_endpoints (c : Clause E) : c.o ∈ c.endpoints :=
  List.mem_cons_self ..

variable [SeminormedAddCommGroup E] [InnerProductSpace ℝ E]

theorem le_profile (c : Clause E) {e} (he : e ∈ c.endpoints) (z : E) :
    aff e z ≤ c.profile z := by
  let : Finite {e // e ∈ c.endpoints} := c.endpoints.finite_toSet
  exact le_ciSup (f := fun e : {e // e ∈ c.endpoints} => aff e z)
    (Set.finite_range _).bddAbove ⟨e, he⟩

theorem profile_le {c : Clause E} {z : E} {r : ℝ}
    (h : ∀ e ∈ c.endpoints, aff e z ≤ r) :
    c.profile z ≤ r := by
  have : Nonempty {e // e ∈ c.endpoints} := ⟨⟨_, c.mem_endpoints⟩⟩
  exact ciSup_le fun e => h _ e.property

theorem profile_eq (c : Clause E) (z : E) :
    ∃ e ∈ c.endpoints, c.profile z = aff e z := by
  have : Nonempty {e // e ∈ c.endpoints} := ⟨⟨_, c.mem_endpoints⟩⟩
  let : Finite {e // e ∈ c.endpoints} := c.endpoints.finite_toSet
  obtain ⟨e, he⟩ := exists_eq_ciSup_of_finite
    (f := fun e : {e // e ∈ c.endpoints} => aff e z)
  exact ⟨e, e.property, he.symm⟩

end OAI.NumberTheory.Langlands.Bose.Clause
namespace OAI.NumberTheory.Langlands.Bose

variable {E : Type}

/-- The strict fee gap condition for clipping clauses. -/
def Clause.Steep (c : Clause E) : Prop :=
  ∀ e ∈ c.more, e.2 < c.o.2

variable [SeminormedAddCommGroup E] [InnerProductSpace ℝ E]

theorem Clause.Steep.at_zero {c : Clause E} (h : c.Steep) :
    c.profile 0 = c.o.2 := by
  rw [← aff_zero]
  refine le_antisymm (profile_le ?_) (le_profile c c.mem_endpoints _)
  intro e he
  rcases List.mem_cons.mp he with rfl | h'
  · exact le_rfl
  · simpa only [aff_zero] using (h e h').le

namespace Mask

@[simp] theorem valid_base (c : Clause E) : (base c).Valid := trivial

theorem valid_clip {m : Mask E} {c : Clause E} :
    (m.clip c).Valid ↔ m.Valid ∧ m.profile 0 < c.o.2 ∧ c.Steep :=
  Iff.rfl

@[simp] theorem profile_base (c : Clause E) :
    (base c).profile = c.profile := rfl

@[simp] theorem profile_clip (m : Mask E) (c : Clause E) (z : E) :
    (m.clip c).profile z = min (m.profile z) (c.profile z) := rfl

theorem clip_zero {m : Mask E} {c : Clause E} (h : (m.clip c).Valid) :
    (m.clip c).profile 0 = m.profile 0 := by
  obtain ⟨_, hmc, hc⟩ := valid_clip.mp h
  rw [profile_clip, hc.at_zero, min_eq_left hmc.le]

end Mask
end OAI.NumberTheory.Langlands.Bose

/-! ## Transport of profiles -/

namespace OAI.NumberTheory.Langlands.Bose

variable {E F : Type}

@[simp] theorem Clause.endpoints_map (c : Clause E) (f : AffineEnd E → AffineEnd F) :
    (c.map f).endpoints = c.endpoints.map f := rfl

@[simp] theorem Clause.o_map (c : Clause E) (f : AffineEnd E → AffineEnd F) :
    (c.map f).o = f c.o := rfl

@[simp] theorem Clause.more_map (c : Clause E) (f : AffineEnd E → AffineEnd F) :
    (c.map f).more = c.more.map f := rfl

@[simp] theorem Lens.map_nil (f : AffineEnd E → AffineEnd F) :
    nil.map f = nil := rfl
@[simp] theorem Lens.map_cons (m : Mask E) (l : Lens E) (f : AffineEnd E → AffineEnd F) :
    (l.cons m).map f = (l.map f).cons (m.map f) := rfl

variable [SeminormedAddCommGroup E] [InnerProductSpace ℝ E]
  [SeminormedAddCommGroup F] [InnerProductSpace ℝ F]
  {φ : AffineEnd E → AffineEnd F}

section

variable {x : E} {y : F} {u : ℝ → ℝ}
  (hu : Monotone u) (ha : ∀ e, aff (φ e) y = u (aff e x))

include hu ha

theorem Clause.profile_map (c : Clause E) :
    (c.map φ).profile y = u (c.profile x) := by
  apply le_antisymm
  · refine profile_le (fun e he => ?_)
    rw [endpoints_map] at he
    obtain ⟨d, hd, rfl⟩ := List.mem_map.mp he
    rw [ha]
    exact hu (c.le_profile hd x)
  · obtain ⟨e, he, h⟩ := c.profile_eq x
    rw [h, ← ha]
    exact le_profile _ (List.mem_map.mpr ⟨e, he, rfl⟩) y

theorem Mask.profile_map (m : Mask E) :
    (m.map φ).profile y = u (m.profile x) := by
  induction m with
  | base c => exact c.profile_map hu ha
  | clip m c ih => rw [map, profile_clip, profile_clip, ih, c.profile_map hu ha, hu.map_min]

theorem Lens.profile_map (l : Lens E) {f : E → ℝ} {g : F → ℝ}
    (h : g y = u (f x)) :
    (l.map φ).profile g y = u (l.profile f x) := by
  induction l using Lens.inductionOn with
  | nil => exact h
  | cons m l ih => rw [map_cons, profile_cons, profile_cons, ih, m.profile_map hu ha, hu.map_max]

end

section

variable {u : ℝ → ℝ} (hu : StrictMono u) (ha : ∀ e, (φ e).2 = u e.2)

include hu ha

theorem Mask.profile_map_zero (m : Mask E) :
    (m.map φ).profile 0 = u (m.profile 0) :=
  m.profile_map hu.monotone (by simpa only [aff_zero])

omit [SeminormedAddCommGroup E] [InnerProductSpace ℝ E]
  [SeminormedAddCommGroup F] [InnerProductSpace ℝ F] in
theorem Clause.Steep.map {c : Clause E} (h : c.Steep) : (c.map φ).Steep := by
  intro d hd
  rw [more_map] at hd
  obtain ⟨e, he, rfl⟩ := List.mem_map.mp hd
  rw [o_map, ha, ha]
  exact hu (h e he)

theorem Mask.Valid.map {m : Mask E} (h : m.Valid) : (m.map φ).Valid := by
  induction m with
  | base => trivial
  | clip m c ih =>
    obtain ⟨hm, hmc, hc⟩ := Mask.valid_clip.mp h
    rw [Mask.map, Mask.valid_clip, m.profile_map_zero hu ha, Clause.o_map, ha]
    exact ⟨ih hm, hu hmc, hc.map hu ha⟩

theorem Lens.Valid.map {l : Lens E} {r} (h : l.Valid r) : (l.map φ).Valid (u r) := by
  intro n hn
  obtain ⟨m, hm, rfl⟩ := List.mem_map.mp hn
  rw [m.profile_map_zero hu ha]
  exact ⟨(h m hm).1.map hu ha, hu (h m hm).2⟩

end

theorem Lens.Upgrade.map {l : Lens E} {f g} (h : l.Upgrade g f)
    (ψ : F → E) (hψ : ψ 0 = 0) (u : F → ℝ → ℝ) (hu : ∀ z, StrictMono (u z))
    (ha : ∀ e z, aff (φ e) z = u z (aff e (ψ z))) :
    (l.map φ).Upgrade (fun z => u z (g (ψ z))) (fun z => u z (f (ψ z))) := by
  refine ⟨?_, ?_⟩
  · simp only [hψ]
    exact h.1.map (hu 0) (fun e => by simpa only [aff_zero, hψ] using ha e 0)
  · rw [← h.2]
    funext z
    exact l.profile_map (hu z).monotone (fun e => ha e z) rfl

end OAI.NumberTheory.Langlands.Bose
