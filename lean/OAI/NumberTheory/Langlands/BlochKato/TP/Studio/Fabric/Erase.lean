module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Fabric.CapCut

/-!
# Erasing directions of completion after a cut

A generalization of `CapCut.capRegular_of_guards`: when cutting
a multi-cap, before discarding some directions we only need a guard
*after taking windows in the remaining directions*, and the cost
may depend on those windows.

Example: on cap[x,y], imposing a seam between the two variables
lets one erase y, since the seam together with a pin cut on x
implies a cut on y.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Fabric

open Function DC Local

variable {R D : Type} [Ring R] [AddCommGroup D] [PartialOrder D] [IsOrderedAddMonoid D]
  {F : Fabric R D} {S T : List (ℝ →+o D)} {K : Set D} {c : D}

/-- As far as completion goes, list T is enough to capture S. -/
def CapErase (F : Fabric R D) (S T : List (ℝ →+o D)) (K : Set D) : Prop :=
  ∀ t, 0 ≤ t → ∃ u, 0 ≤ u ∧ ∀ e ∈ S, e ∉ T → F.Guard (panes T K t) (e u)

namespace CapErase

variable (h : F.CapErase S T K)
include h

theorem large {t : ℝ} (ht : 0 ≤ t) :
    ∃ u, 0 ≤ u ∧ ∀ e ∈ S, F.Guard (panes T K t) (e u) := by
  obtain ⟨u, hu, g⟩ := h t ht
  refine ⟨max t u, ht.trans (le_max_left ..), fun e he ↦ ?_⟩
  have bump {a b : ℝ} (p : a ≤ b) (q : F.Guard (panes T K t) (e a)) :
      F.Guard (panes T K t) (e b) :=
    ⟨q.nonneg.trans (e.monotone' p), fun d ↦
      (q.le d).trans (F.den_mono _ (add_le_add_right (e.monotone' p) d))⟩
  by_cases m : e ∈ T
  · have z : e t ∈ panes T K t := mem_panes.mpr (.inr ⟨e, m, rfl⟩)
    exact bump (le_max_left ..) (F.guard_mem z (map_nonneg e ht))
  exact bump (le_max_right ..) (g e he m)

theorem capTo (d : D) : F.CapTo S K d T K d := by
  refine ⟨le_rfl, fun t ht ↦ ?_⟩
  obtain ⟨u, hu, g⟩ := h.large ht
  exact ⟨u, hu, F.panesTo_of_guards _ (subset_panes ..) g d⟩

end CapErase

theorem CapErase.capRegular
    (h : F.CapErase S T (insert c K)) (sub : ∀ e ∈ T, e ∈ S)
    (m : ∀ t, 0 ≤ t → F.Monic (panes T K t) c) :
    F.CapRegular S K c := by
  refine ⟨(m 0 le_rfl).nonneg, fun d s hs ↦ ?_⟩
  -- Freeze panes of T at s, and apply the uniform version on this slot.
  let J := panes T K s
  obtain ⟨u, hu, g⟩ := h.large hs
  rw [panes_insert] at g
  have hJ : F.CapRegular S J c :=
    F.capRegular_of_guards S (T := []) (by simp) (fun _ _ ↦ m s hs) hu
      (fun e he _ ↦ g e he)
  obtain ⟨t, i, kill⟩ := hJ.pro d s hs
  refine ⟨t, i, fun x hx ↦ ?_⟩
  -- Switch to J, then back.
  have fwd (d) := F.to_res (panes_mono S (subset_panes T K s) t) d
  have sub' : panes S J s ⊆ panes S K s := by
    intro z hz
    apply mem_panes.mpr
    rcases mem_panes.mp hz with hz|hz
    · rcases mem_panes.mp hz with hz|⟨e, he, rfl⟩
      · exact .inl hz
      · exact .inr ⟨e, sub e he, rfl⟩
    · exact .inr hz
  have back := F.to_res sub' (d - c)
  let he := sub_le_self d hJ.nn
  change (F.to_up _ he).map.f x = 0 at hx
  have e : (F.panesTo S J _ hs i).map.f ((fwd (d - c)).map.f x) = 0 := by
    apply kill
    change (F.to_up _ he).map.f _ = 0
    rw [To.map_trans, ← To.map_trans (F.to_up _ he) (fwd d), hx, map_zero]
  rw [← To.map_trans (fwd (d - c)) ((F.panesTo S J _ hs i).trans back),
     ← To.map_trans (F.panesTo S J _ hs i) back, e, map_zero]

namespace CapErase
variable (h : F.CapErase S T (insert c K))
include h

theorem cutTo (d : D) : F.CapTo S K d T (insert c K) d :=
  (F.capResTo _ (Set.subset_insert ..) d).trans (h.capTo d)

theorem ses (sub : ∀ e ∈ T, e ∈ S)
    (m : ∀ t, 0 ≤ t → F.Monic (panes T K t) c) (d) :
    SES (F.capUp S K (sub_le_self d (m _ (le_refl 0)).nonneg)).f (h.cutTo d).map.f := by
  have p := (h.capRegular sub m).ses d
  have drop : F.CapTo T (insert c K) d S (insert c K) d := by
    apply capTo
    intro t _
    exact ⟨0, le_rfl, fun e he ne ↦ (ne (sub e he)).elim⟩
  have e x : (h.cutTo d).map.f x = (h.capTo d).map.f
      ((F.capRes S (Set.subset_insert c K) d).f x) :=
    ((F.capResTo _ (Set.subset_insert ..) _).map_trans (h.capTo d) x).symm
  have hi : Injective (h.capTo d).map.f :=
    LeftInverse.injective (g := drop.map.f) (fun x ↦
      ((h.capTo d).map_trans drop x).trans (CapTo.map_self _ x))
  refine ⟨p.inj, ?_, ?_⟩
  · intro x
    rw [← p.ex x, e, ← map_zero (h.capTo d).map.f]
    exact hi.eq_iff
  · intro y
    obtain ⟨x, hx⟩ := F.capRes_surj S (Set.subset_insert c K) d (drop.map.f y)
    exact ⟨x, by rw [e, hx, CapTo.map_trans, CapTo.map_self]⟩

end CapErase

omit [IsOrderedAddMonoid D]
theorem capErase_pair (F : Fabric R D) (e f : ℝ →+o D) (c : D)
    (g : ∀ t, 0 ≤ t → ∃ u, 0 ≤ u ∧ F.Guard (insert (e t) (insert c K)) (f u)) :
    F.CapErase [e, f] [e] (insert c K) := by
  intro t ht
  obtain ⟨u, hu, guard⟩ := g t ht
  refine ⟨u, hu, ?_⟩
  simpa using (show f ≠ e → F.Guard (panes [e] (insert c K) t) (f u) from fun _ ↦ guard)

theorem capErase_pin (F : Fabric R D) (e f : ℝ →+o D) {a : ℝ} (ha : 0 ≤ a) :
    F.CapErase [e, f] [e] (insert (f a) K) :=
  F.capErase_pair _ _ _ fun _ _ ↦ ⟨a, ha,
    F.guard_mem (Set.mem_insert_of_mem _ (Set.mem_insert ..)) (map_nonneg f ha)⟩

theorem CapErase.flip {e f : ℝ →+o D} (h : F.CapErase [e, f] T K) :
    F.CapErase [f, e] T K := fun t ht ↦ by
  obtain ⟨u, hu, g⟩ := h t ht
  exact ⟨u, hu, fun _ h ↦ g _ (by simpa [or_comm] using h)⟩

theorem capErase_sub (F : Fabric R D) (sub : ∀ e ∈ S, e ∈ T) (K) :
    F.CapErase S T K :=
  fun _ _ ↦ ⟨0, le_rfl, fun e he ne ↦ (ne (sub e he)).elim⟩

end OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Fabric
