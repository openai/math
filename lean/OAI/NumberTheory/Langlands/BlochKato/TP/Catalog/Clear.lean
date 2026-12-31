module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Solid
public import OAI.NumberTheory.Langlands.BlochKato.TP.Catalog.SeamDefs
public import OAI.NumberTheory.Langlands.BlochKato.TP.Catalog.Triangle

/-!
# Unifying seams on plates. Pullback in spectators.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.BlochKato.TP.Catalog

open Pad Fusion

variable {P L D : Type} [AddCommGroup P] [Lattice P] [Module ℝ P]
variable {A : Chart P} [CompleteLattice L]

/-- Sharpness seated at any active arithmetic pair. -/
def Clear (c : Catalog D P) (W : Cost P → L) (len : L → ℝ) (v : Aspect A) : Prop :=
  ∀ (i : Bool ↪ ℕ), v.Has (row i) → ∀ s, v.Zeroed (row i) s →
    c.Seated W len i s (v.rest (row i) s)

theorem Front.clear {c : Catalog D P} {W : Cost P → L} {len : L → ℝ} {w : Widths} {f : ℝ}
    (h : c.Front W A w len f) :
    c.Clear W len (Aspect.standard A w f) :=
  fun i _ => h i

variable {c : Catalog D P} {W : Cost P → L} {v : Aspect A} {len : L → ℝ}
variable [IsOrderedAddMonoid P]
variable {i : Bool ↪ ℕ} {d : D}

theorem Clear.pull (h : c.Clear W len v) (hv : v.Valid) (hi : v.Has (row i))
    (hd : c.Good d) (p : Cost P) {q} (hq : 0 ≤ q) :
    W p ⊓ c.seam W (i false) (i true) d (p + seat i q) =
      c.seam W (i false) (i true) d p := by
  obtain ⟨s,a,hs,rfl⟩ := hv.seat_row i p
  rw [add_assoc, ← map_add, ← z_seat, ← z_seat]
  exact (h i hi s hs).pull hd (le_add_of_nonneg_right hq)

omit [IsOrderedAddMonoid P] in
theorem Clear.high (h : c.Clear W len v) (hv : v.Valid) (hw : c.width = A.width)
    (hi : v.Has (row i)) (hd : c.Good d)
    {μ ν e r : ℝ} (hr : c.Rate d μ ν e r)
    {p : Cost P} (hx : r < v.side (i false) p) (hy : r < v.side (i true) p) :
    len (c.seam W (i false) (i true) d p) =
      ((v.side (i false) p - μ) * (v.side (i true) p - ν) - e) * v.rest (row i) p := by
  obtain ⟨s,a,hs,rfl⟩ := hv.seat_row i p
  rw [← z_seat, hv.add (on_seat ..)]
  simp only [hv.side_eq hs, ← hw] at hx hy ⊢
  exact (h i hi s hs).high hd hr hx hy

variable {x y z : ℕ} {p p' : Cost P}

theorem seam_mono (h : Monotone W) (hle : p ≤ p') :
    c.seam W x y d p ≤ c.seam W x y d p' :=
  (c.le_seam _).mpr ⟨(c.seam_le ..).trans (h hle), fun _ _ ht =>
    (c.seam_le_test _ ht).trans
      (sup_le_sup (h (sub_le_sub_right hle _)) (h (sub_le_sub_right hle _)))⟩

variable [PosSMulMono ℝ P] [IsModularLattice L]
variable {l : Length L}

private theorem spectator_term (h : v.Solid l W) (htwin : A.Twins)
    (hz : v.active (.inl z)) (p : Cost P) (r : P)
    {a b : Cost P} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (ha' : A.gw (.inl z) a = 0) (hb' : A.gw (.inl z) b = 0) :
    (W (p + poi z r - a) ⊔ W (p + poi z r - b)) ⊓ W p ≤
      W (p - a) ⊔ W (p - b) := by
  obtain ⟨s,u,hs,rfl⟩ := h.toValid.seat_one z p
  have xa : v.side z (s-a) = 0 := by rw [Aspect.side,h.toValid.wide_sub,ha',sub_zero]; exact hs
  have xb : v.side z (s-b) = 0 := by rw [Aspect.side,h.toValid.wide_sub,hb',sub_zero]; exact hs
  rw [add_assoc, ← map_add]
  simpa only [add_sub_right_comm] using
    (h.panels hz hs).pull (h.panels hz xa) (h.panels hz xb)
      (fun _ => h.mono (add_le_add (sub_le_self _ ha) le_rfl))
      (fun _ => h.mono (add_le_add (sub_le_self _ hb) le_rfl))
      htwin u (u+r)

open scoped NNReal

variable [AddCommMonoid D] [SMul ℝ≥0 D]

omit [IsOrderedAddMonoid P] in
theorem Triangular.test_nonneg (hc : c.Triangular) (hd : c.Good d)
    {a b : P} (ht : c.Test d a b) : 0 ≤ a ∧ 0 ≤ b := by
  obtain ⟨_,h⟩ := hc.pairs
  obtain ⟨u,v,s,t,hp,-,rfl,rfl⟩ := (h.test hd _ _).mp ht
  obtain ⟨hu,hv⟩ := h.nn hd hp
  change 0 ≤ (s:ℝ) • u ∧ 0 ≤ (t:ℝ) • v
  exact ⟨smul_nonneg s.coe_nonneg hu, smul_nonneg t.coe_nonneg hv⟩

/-- Pullback in an active spectator. -/
theorem Triangular.spectator_pull (hc : c.Triangular)
    (h : v.Solid l W) (htwin : A.Twins) (hd : c.Good d)
    (hz : v.active (.inl z)) (hx : z ≠ x) (hy : z ≠ y)
    (p : Cost P) {r : P} (hr : 0 ≤ r) :
    W p ⊓ c.seam W x y d (p + poi z r) = c.seam W x y d p := by
  refine le_antisymm ((c.le_seam W).mpr ⟨inf_le_left, fun a b ht => ?_⟩)
    (le_inf (c.seam_le ..) (seam_mono h.mono (le_add_of_nonneg_right (by simpa))))
  obtain ⟨ha,hb⟩ := hc.test_nonneg hd ht
  rw [inf_comm]
  exact le_trans (inf_le_inf_right _ (c.seam_le_test _ ht))
    (spectator_term h htwin hz _ _ (by simpa) (by simpa)
      (by rw [A.gw_poi, ite_eq_right (by simpa)]) (by rw [A.gw_poi, ite_eq_right (by simpa)]))

end OAI.NumberTheory.Langlands.BlochKato.TP.Catalog
