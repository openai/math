module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.PreForum.Seat
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.StageBudget
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.Cell.Subdivision
public import OAI.NumberTheory.Langlands.Profile.ZoomBasic
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.TestTransport
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.CellOps

/-!
# Bin supplies for seats
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet

open Set Filter TimeGroup _root_.MeasureTheory
open scoped Topology NNReal ENNReal

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [MeasurableSpace G] [BorelSpace G] [CompactSpace G]
variable {ι : Type} [LinearOrder ι] {S : Space}

namespace PreForum

variable (T : PreForum G ι S) (p : Pack)

/-- Matching an early strip by subdividing it. -/
def SeatsEarly (s : Strip G) (f : Profile G) (c : Cell G) (d : ℝ) : Prop :=
  ∃ D : s.cell.Subdivision, ∀ i, T.SeatEarly p ⟨D.part i, s.age, s.pos⟩ f c d

variable [T2Space G]
variable {f : Profile G}

/-- Supply of bins for projective columns. -/
theorem bins_early (hf : f.Jordan) :
    Bins f.dual (fun c d => ∀ᶠ s in thin 1, T.SeatEarly p s f c d) := by
  filter_upwards [hf.dual.lower_ae_eq] with y hy
  intro d hd e
  apply T.seatEarly_thin p hd.le
  rw [one_mul, scale_inv, div_inv_eq_mul, ← lt_div_iff₀ (scale_pos y),
    ← Profile.dual_apply, ← Profile.lower_dual]
  exact hy.symm ▸ e

theorem thin_late_at (x y : TimeGroup G) {d} (hd : 0 ≤ d)
    (e : d < (f.zoom x⁻¹).lower y) :
    ∀ᶠ c in Cell.near y, ∀ᶠ s in thin x, T.SeatLate p s f c d := by
  apply T.seatLate_thin p hd
  simpa only [div_lt_iff₀ (scale_pos x), Profile.lower_zoom, Profile.zoom_apply, inv_inv,
    scale_inv, div_inv_eq_mul] using e

/-- Supply for saving by fresh projection. -/
theorem bins_late (hf : f.Jordan) (x : TimeGroup G) :
    Bins (f.zoom x⁻¹) (fun c d => ∀ᶠ s in thin x, T.SeatLate p s f c d) := by
  filter_upwards [(hf.zoom x⁻¹).lower_ae_eq] with y hy
  intro d hd e
  exact T.thin_late_at p x y hd.le (hy.symm ▸ e)

theorem seatsEarly_local (s : Strip G) (y : TimeGroup G) {d} (hd : 0 ≤ d)
    (e : ∀ x ∈ closure s.cell.set,
      s.age + d / TimeGroup.scale (x * y⁻¹) < f.lower (x * y⁻¹)) :
    ∀ᶠ c in Cell.near y, T.SeatsEarly p s f c d := by
  have k : ∃ D : s.cell.Subdivision, ∀ i, ∀ᶠ c in Cell.near y,
      T.SeatEarly p ⟨D.part i, s.age, s.pos⟩ f c d := by
    apply Cell.exists_subdivision_local (P := fun C =>
      ∀ᶠ c in Cell.near y, T.SeatEarly p ⟨C, s.age, s.pos⟩ f c d)
    intro x hx
    obtain ⟨b, hb, U, u, V, v, k⟩ := T.seatEarly_local p s.pos.le hd (e x hx)
    exact ⟨U, u, fun C h => Cell.eventually_near.mpr
      ⟨V, v, fun c => k ⟨C, s.age, s.pos⟩ c hb.le h⟩⟩
  obtain ⟨D, k⟩ := k
  exact (eventually_all.mpr k).mono fun _ h => ⟨D, h⟩

/-- Simultaneous bins charging a test rectangle. -/
theorem bins_test (q : Pack) {x : TimeGroup G} {s t : Strip G}
    (h : Test (f.right x⁻¹) s t) :
    Bins (s.profile.zoom x⁻¹) (fun c d =>
      (∀ᶠ u in thin x, T.SeatLate p u s.profile c d) ∧ T.SeatsEarly q t f c d) := by
  filter_upwards [T.bins_late p s.jordan_profile x] with y hy
  intro d hd e
  apply (hy d hd e).and
  rw [Profile.zoom_apply, inv_inv, scale_inv, div_inv_eq_mul, s.profile_apply] at e
  by_cases m : x * y ∈ s.cell.set
  · rw [indicator_of_mem m] at e
    apply T.seatsEarly_local q t y hd.le
    intro v hv
    rw [test_iff_lt_lower, Profile.lower_right] at h
    have k := h (x * y) (subset_closure m) v hv
    rw [mul_inv_rev, ← mul_assoc, Profile.right_apply, inv_inv, inv_mul_cancel_right,
      scale_mul, scale_inv, ← div_eq_mul_inv, div_div_eq_mul_div] at k
    exact lt_trans (by gcongr; exact scale_pos _) k
  · simp [m] at e
    exact False.elim (hd.not_gt e)

/-- Depth divided between two matches. A zero allocation requires no match. -/
def SeatPair (q : Pack) (s t : Strip G) (f g : Profile G) (c : Cell G) (d : ℝ) : Prop :=
  ∃ a b : ℝ, 0 ≤ a ∧ 0 ≤ b ∧ d = a + b ∧ (0 < a → T.SeatLate p s f c a) ∧
    (0 < b → T.SeatLate q t g c b)

private theorem divide {d u v : ℝ} (hd : 0 < d) (h : d < u + v) :
    ∃ a b : ℝ, 0 ≤ a ∧ 0 ≤ b ∧ d = a + b ∧ (0 < a → a < u) ∧ (0 < b → b < v) := by
  by_cases e : d < u
  · exact ⟨d, 0, hd.le, le_rfl, (add_zero _).symm, fun _ => e, by simp⟩
  by_cases k : d < v
  · exact ⟨0, d, le_rfl, hd.le, (zero_add _).symm, by simp, fun _ => k⟩
  exact ⟨(d + u - v) / 2, (d + v - u) / 2, by linarith, by linarith, by ring,
    fun _ => by linarith, fun _ => by linarith⟩

private theorem thin_late_at' (x y : TimeGroup G) {d}
    (e : 0 < d → d < (f.zoom x⁻¹).lower y) :
    ∀ᶠ c in Cell.near y, ∀ᶠ s in thin x, 0 < d → T.SeatLate p s f c d := by
  by_cases h : 0 < d
  · simpa [h] using T.thin_late_at p x y h.le (e h)
  simp [h]

theorem bins_pair (q : Pack) {g : Profile G} (hf : f.Jordan) (hg : g.Jordan)
    (x z : TimeGroup G) :
    Bins (f.zoom x⁻¹ + g.zoom z⁻¹) (fun c d =>
      ∀ᶠ t in thin z, ∀ᶠ s in thin x, T.SeatPair p q s t f g c d) := by
  filter_upwards [(hf.zoom x⁻¹).lower_ae_eq, (hg.zoom z⁻¹).lower_ae_eq] with y e k
  intro d hd l
  obtain ⟨a, b, ha, hb, rfl, ea, eb⟩ :=
    divide hd (show d < (f.zoom x⁻¹).lower y + (g.zoom z⁻¹).lower y from by rw [e, k]; exact l)
  filter_upwards [T.thin_late_at' p x y ea, T.thin_late_at' q z y eb] with c u v
  filter_upwards [v] with t ht
  filter_upwards [u] with s hs
  exact ⟨a, b, ha, hb, rfl, hs, ht⟩

end PreForum

theorem Bins.and {f g : Profile G} {P Q : Cell G → ℝ → Prop} (u : Bins f P) (v : Bins g Q) :
    Bins (f ⊓ g) (fun c d => P c d ∧ Q c d) := by
  filter_upwards [u, v] with y m k
  intro d hd e
  exact (m d hd (lt_min_iff.mp e).1).and (k d hd (lt_min_iff.mp e).2)

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet
