module

public import OAI.NumberTheory.BSD.RADCOM.C04.Lift.ValConeAPI

/-!
# API for limits in rank lattices

Specialization of the `ValCone` API (diagonal arguments, etc.) and convenience lemmas.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.RankCone
open OAI.NumberTheory.HeckeWeil.AR Filter
open scoped Topology

variable {ι : Type*} {l : Filter ι} {U : Ultrafilter ι}
variable {L : ι → Type*} {M : Type*} {r : ι → ℝ}

section Val
variable [∀ i, ValLat (L i)] [∀ i, BoundedOrder (L i)] [RankLat M]
variable (c : RankCone l L M r) (x y : ∀ i, L i)

theorem tendsto_gap :
    Tendsto (fun i => r i * gap (x i) (y i)) l (𝓝 (gap (c.lim x) (c.lim y))) :=
  c.valCone.tendsto_gap rfl rfl

theorem tendsto_d1 :
    Tendsto (fun i => r i * d1 (x i) (y i)) l (𝓝 (d1 (c.lim x) (c.lim y))) :=
  c.valCone.tendsto_d1 rfl rfl

include c in
theorem tendsto_len_top :
    Tendsto (fun i => r i * len (⊤ : L i)) l (𝓝 (total M)) :=
  c.valCone.tendsto_len c.lim_top

include c in
theorem tendsto_len_bot :
    Tendsto (fun i => r i * len (⊥ : L i)) l (𝓝 0) := by
  rw [← len_bot (L := M)]
  exact c.valCone.tendsto_len c.lim_bot

/-- Limit as a lattice hom on Pi. -/
def hom : BoundedLatticeHom (∀ i, L i) M where
  toFun := c.lim
  map_sup' := c.lim_sup
  map_inf' := c.lim_inf
  map_top' := c.lim_top
  map_bot' := c.lim_bot

theorem monotone : Monotone c.lim := OrderHomClass.monotone c.hom

theorem lim_finset_sup {κ : Type*} (s : Finset κ) (f : κ → ∀ i, L i) :
    c.lim (fun i => s.sup fun j => f j i) = s.sup fun j => c.lim (f j) := by
  simp_rw [← Finset.sup_apply]
  exact map_finset_sup c.hom s f

theorem lim_finset_inf {κ : Type*} (s : Finset κ) (f : κ → ∀ i, L i) :
    c.lim (fun i => s.inf fun j => f j i) = s.inf fun j => c.lim (f j) := by
  simp_rw [← Finset.inf_apply]
  exact map_finset_inf c.hom s f

section
variable [l.NeBot]

theorem le_iff :
    c.lim x ≤ c.lim y ↔ Tendsto (fun i => r i * gap (x i) (y i)) l (𝓝 0) :=
  c.valCone.le_iff rfl rfl

theorem eq_iff :
    c.lim x = c.lim y ↔ Tendsto (fun i => r i * d1 (x i) (y i)) l (𝓝 0) :=
  c.valCone.eq_iff rfl rfl

variable {x y}

theorem mono (h : ∀ᶠ i in l, x i ≤ y i) : c.lim x ≤ c.lim y :=
  c.valCone.le rfl rfl h

theorem congr (h : ∀ᶠ i in l, x i = y i) : c.lim x = c.lim y :=
  c.valCone.eq rfl rfl h

end

section Unit
variable (c : RankCone l L M) (x y : ∀ i, L i)

theorem tendsto_len' :
    Tendsto (fun i => len (x i)) l (𝓝 (len (c.lim x))) := by
  simpa only [one_mul] using c.tendsto_len x

theorem tendsto_d1' :
    Tendsto (fun i => d1 (x i) (y i)) l (𝓝 (d1 (c.lim x) (c.lim y))) := by
  simpa only [one_mul] using c.tendsto_d1 x y

theorem tendsto_gap' :
    Tendsto (fun i => gap (x i) (y i)) l (𝓝 (gap (c.lim x) (c.lim y))) := by
  simpa only [one_mul] using c.tendsto_gap x y

variable [l.NeBot]

theorem le_iff' :
    c.lim x ≤ c.lim y ↔ Tendsto (fun i => gap (x i) (y i)) l (𝓝 0) := by
  simpa only [one_mul] using c.le_iff x y

theorem eq_iff' :
    c.lim x = c.lim y ↔ Tendsto (fun i => d1 (x i) (y i)) l (𝓝 0) := by
  simpa only [one_mul] using c.eq_iff x y

end Unit

section Surjective
variable {x}

theorem exists_le (hs : Function.Surjective c.lim) {y : M} (hy : y ≤ c.lim x) :
    ∃ z, c.lim z = y ∧ z ≤ x := by
  obtain ⟨z, rfl⟩ := hs y
  exact ⟨_, (c.lim_inf z x).trans (inf_eq_left.mpr hy), fun _ => inf_le_right⟩

theorem exists_ge (hs : Function.Surjective c.lim) {y : M} (hy : c.lim x ≤ y) :
    ∃ z, c.lim z = y ∧ x ≤ z := by
  obtain ⟨z, rfl⟩ := hs y
  exact ⟨_, (c.lim_sup x z).trans (sup_eq_right.mpr hy), fun _ => le_sup_left⟩

end Surjective

section Free
variable [FreeUl U] (c : RankCone U L M r)

theorem isClosed_range : IsClosed (Set.range c.lim) :=
  (c.valCone.isComplete dist_eq_d1).isClosed

/-- Closed constraints on a cut in the limit plus an observable in the limit. -/
theorem isClosed_graph {T : Type*} [PseudoMetricSpace T]
    (ok : ∀ i, L i → Prop) (obs : ∀ i, L i → T) :
    IsClosed {p : M × T | ∃ x, c.lim x = p.1 ∧ (∀ᶠ i in U, ok i (x i)) ∧
      Tendsto (fun i => obs i (x i)) U (𝓝 p.2)} :=
  c.valCone.isClosed_graph dist_eq_d1 ok obs

end Free
end Val

section Rank
variable [∀ i, RankLat (L i)] [RankLat M]

section
variable (c : RankCone l L M r) (x y : ∀ i, L i)

theorem tendsto_dist :
    Tendsto (fun i => r i * dist (x i) (y i)) l (𝓝 (dist (c.lim x) (c.lim y))) := by
  simp_rw [dist_eq_d1]
  exact c.tendsto_d1 x y

theorem eq_iff_dist [l.NeBot] :
    c.lim x = c.lim y ↔ Tendsto (fun i => r i * dist (x i) (y i)) l (𝓝 0) := by
  simp_rw [dist_eq_d1]
  exact c.eq_iff x y

include c in
theorem tendsto_total : Tendsto (fun i => r i * total (L i)) l (𝓝 (total M)) :=
  c.tendsto_len_top

end

variable (c : RankCone l L M) (x y : ∀ i, L i)

theorem tendsto_dist' :
    Tendsto (fun i => dist (x i) (y i)) l (𝓝 (dist (c.lim x) (c.lim y))) := by
  simpa only [one_mul] using c.tendsto_dist x y

theorem eq_iff_dist' [l.NeBot] :
    c.lim x = c.lim y ↔ Tendsto (fun i => dist (x i) (y i)) l (𝓝 0) := by
  simpa only [one_mul] using c.eq_iff_dist x y

include c in
theorem tendsto_total' : Tendsto (fun i => total (L i)) l (𝓝 (total M)) := by
  simpa only [one_mul] using c.tendsto_total

end Rank

section Factor
variable {N : Type*}
variable [∀ i, ValLat (L i)] [∀ i, BoundedOrder (L i)] [RankLat M] [RankLat N]
variable (c : RankCone l L M r) (d : RankCone l L N r)
variable [l.NeBot]

/-- Universal property: factors through any surjective cone. -/
theorem exists_factor (hs : Function.Surjective c.lim) :
    ∃ f : BoundedLatticeHom M N,
      (∀ x, f (c.lim x) = d.lim x) ∧ (∀ x, len (f x) = len x) ∧ Isometry f := by
  choose g hg using id hs
  let f := fun x => d.lim (g x)
  have hf (x) : f (c.lim x) = d.lim x :=
    (d.eq_iff ..).mpr ((c.eq_iff ..).mp (hg _))
  let F : BoundedLatticeHom M N := {
    toFun := f
    map_sup' := by
      intro x y
      obtain ⟨x, rfl⟩ := hs x
      obtain ⟨y, rfl⟩ := hs y
      rw [← c.lim_sup, hf, hf, hf, d.lim_sup]
    map_inf' := by
      intro x y
      obtain ⟨x, rfl⟩ := hs x
      obtain ⟨y, rfl⟩ := hs y
      rw [← c.lim_inf, hf, hf, hf, d.lim_inf]
    map_top' := by rw [← c.lim_top, hf, d.lim_top]
    map_bot' := by rw [← c.lim_bot, hf, d.lim_bot]
  }
  refine ⟨F, hf, ?_, Isometry.of_dist_eq ?_⟩
  · intro x
    obtain ⟨x, rfl⟩ := hs x
    change len (f _) = _
    rw [hf]
    exact tendsto_nhds_unique (d.tendsto_len x) (c.tendsto_len x)
  · intro x y
    obtain ⟨x, rfl⟩ := hs x
    obtain ⟨y, rfl⟩ := hs y
    change dist (f _) (f _) = _
    rw [hf, hf, dist_eq_d1, dist_eq_d1]
    exact tendsto_nhds_unique (d.tendsto_d1 x y) (c.tendsto_d1 x y)

end Factor

end OAI.NumberTheory.BSD.RADCOM.RankCone
