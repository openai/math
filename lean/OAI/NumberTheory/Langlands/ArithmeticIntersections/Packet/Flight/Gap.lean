module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.Flight.InterpolationAPI
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.Flight.Single
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.Slots.TriangleKernel
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.ChartBasic
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.MP.MPMetric
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.BandBasic
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.CutSize

/-!
# Full seam: comparing fitted kernels and meeting many kernels
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet

open Set _root_.Filter TimeGroup _root_.MeasureTheory
open scoped Topology NNReal ENNReal

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [MeasurableSpace G] [BorelSpace G] [CompactSpace G]
variable {ι : Type} {S : Space}
variable {α : Type} {l : Filter α} {z : TimeGroup G} {f : α → Profile G} {m : α → ℝ}
variable {A : Slots G ι S}

namespace Flight

open Langlands

variable (F : Flight A l z f m)

variable {F}

structure Leg.Safe (p : F.Leg) : Prop where
  left : ∀ᶠ a in l, scale z * m a ≤ (F.P a).width - (p.X a).mass
  right : ∀ᶠ a in l, m a ≤ (F.Q a).width - (p.Y a).mass

lemma Leg.Safe.reaches {p : F.Leg} (h : p.Safe) : p.Reaches :=
  ⟨clears_of_le F.band.pos h.left, clears_of_le F.band.pos (by simpa using h.right)⟩

private lemma mount [Nonempty ι] {C : Chart G ι} {w : α → ℝ} {d : ℝ}
    (wC : C.width = d + 1) (ht : Tendsto w l (𝓝 d)) :
    ∃ (U : α → MP G ι) (u : MP G ι), Tendsto U l (𝓝 u) ∧
    ∀ᶠ a in l, C.width - (U a).mass = w a := by
  obtain ⟨u, hu⟩ := MP.exists_mass G ι zero_le_one
  refine ⟨fun a => (C.width - w a).toNNReal • u, u, ?_, ?_⟩
  · simpa [Function.comp_def, wC] using
      (((continuous_real_toNNReal.tendsto _).comp (ht.const_sub C.width)).smul
        (tendsto_const_nhds (x := u)))
  · filter_upwards [ht.eventually_lt_const (show d < C.width by rw [wC]; simp)] with a ha
    rw [MP.mass_smul, hu, mul_one, Real.coe_toNNReal _ (by linarith)]
    ring

/-- Kernel alignment even in varying charts (assuming width-invariance). -/
lemma gap [Infinite ι] (inv : GapInvariant A) {p q : F.Leg}
    (hp : p.Safe) (hq : q.Safe) (match_ : p.sum = q.sum) :
    Tendsto (fun a => (p.ker a).gap (q.ker a) / m a) l (𝓝 0) := by
  -- Use fixed charts a little wider and spend the extra width by an auxiliary cut.
  obtain ⟨C, D, wc, wd, sep⟩ := exists_pair (G := G) (ι := ι) (F.d + 1) (F.e + 1)
  obtain ⟨U, u, tu, eu⟩ := mount wc F.left
  obtain ⟨V, v, tv, ev⟩ := mount wd F.right
  have lift {r : F.Leg} (hr : r.Safe) : Knee l z m C.width D.width
      (fun a => U a + r.X a) (fun a => V a + r.Y a) (u + r.x) (v + r.y) := by
    refine ⟨tu.add r.left, tv.add r.right, ?_, ?_⟩
    · filter_upwards [eu, hr.left] with a e h
      rwa [MP.mass_add, ← sub_sub, e]
    · filter_upwards [ev, hr.right] with a e h
      rwa [MP.mass_add, ← sub_sub, e]
  have lift_sum (r : F.Leg) : u + r.x + (v + r.y).zoom z⁻¹ =
      (u + v.zoom z⁻¹) + r.sum := by rw [MP.zoom_add, Leg.sum, add_add_add_comm]
  have cg := F.seams.kernel_gap F.band sep
    (wc.symm ▸ add_pos F.pos_d zero_lt_one) (wd.symm ▸ add_pos F.pos_e zero_lt_one)
    (lift hp) (lift hq)
    (by rw [lift_sum, lift_sum, match_, tsub_self, MP.mass_zero])
  -- Project back and appeal to width-invariance.
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds cg
  · filter_upwards [F.band.pos] with a ha using div_nonneg (Cut.gap_nonneg _ _) ha.le
  · filter_upwards [F.band.pos, F.apart, eu, ev] with a ha apart eu ev
    apply div_le_div_of_nonneg_right _ ha.le
    rw [← Chart.width_cut] at eu ev
    rw [Leg.ker, Leg.ker, inv apart (by exact sep) eu.symm ev.symm,
      F.seams.kernel_cut sep, F.seams.kernel_cut sep]
    exact (Cut.gap_sup ..).trans (by simp)

/-! ## Extracting a safe subleg -/

private lemma split {p : F.Leg} {H : MP G ι} (h : H ≤ p.sum) :
    ∃ x ≤ p.x, ∃ y ≤ p.y, x + y.zoom z⁻¹ = H := by
  refine ⟨H ⊓ p.x, inf_le_right, (H - p.x).zoom z, ?_, ?_⟩
  · have hx : H - p.x ≤ p.y.zoom z⁻¹ := tsub_le_iff_right.mpr (by rwa [add_comm])
    have t := congrArg (fun x : MP G ι => x.zoom z) (inf_eq_left.mpr hx)
    rw [MP.zoom_inf, MP.zoom_zoom, mul_inv_cancel, MP.zoom_one] at t
    exact inf_eq_left.mp t
  · rw [MP.zoom_zoom, inv_mul_cancel, MP.zoom_one, add_comm, MP.sub_add_inf]

private lemma clip {U : α → MP G ι} {u x : MP G ι} (tu : Tendsto U l (𝓝 u))
    {d : ℝ} (hd : 0 < d) {w : α → ℝ} (tw : Tendsto w l (𝓝 d))
    (hx : x ≤ u) (mx : x.mass ≤ d) :
    ∃ X : α → MP G ι, Tendsto X l (𝓝 x) ∧ (∀ a, X a ≤ U a) ∧
      ∀ᶠ a in l, (X a).mass ≤ w a := by
  let s (a : α) := (w a / d).toNNReal
  have ts : Tendsto s l (𝓝 1) := by
    simpa only [s, Function.comp_def, div_self hd.ne', Real.toNNReal_one] using
      (continuous_real_toNNReal.tendsto _).comp (tw.div_const d)
  refine ⟨fun a => s a • x ⊓ U a, ?_, fun _ => inf_le_right, ?_⟩
  · simpa only [one_smul, inf_eq_left.mpr hx] using
      (ts.smul (tendsto_const_nhds (x := x))).inf_nhds tu
  · filter_upwards [tw.eventually_const_lt hd] with a ha
    refine (MP.mass_le_mass inf_le_left).trans ?_
    rw [MP.mass_smul]
    refine (mul_le_mul_of_nonneg_left mx (s a).coe_nonneg).trans ?_
    rw [show (s a : ℝ) = w a / d from Real.coe_toNNReal _ (by positivity),
      div_mul_cancel₀ _ hd.ne']

lemma Leg.subleg {p : F.Leg} {H : MP G ι} (h : H ≤ p.sum) :
    ∃ q : F.Leg, q.sum = H ∧ q.Safe ∧ ∀ a, q.ker a ≤ p.ker a := by
  obtain ⟨x, hx, y, hy, eq⟩ := split h
  have mx := (MP.mass_le_mass hx).trans p.fits_x
  have my := (MP.mass_le_mass hy).trans p.fits_y
  have tx := F.left.sub F.band.scale_mul
  have ty := F.right.sub F.band.tendsto
  rw [sub_zero] at tx ty
  obtain ⟨X, c, xu, xe⟩ := clip p.left F.pos_d tx hx mx
  obtain ⟨Y, k, yu, ye⟩ := clip p.right F.pos_e ty hy my
  exact ⟨⟨X, Y, x, y, c, k, mx, my⟩, eq, ⟨xe.mono fun _ => le_sub_comm.mp,
    ye.mono fun _ => le_sub_comm.mp⟩, fun a =>
      F.seams.mds.kernel_mono _ _ _ (xu a) (yu a)⟩

/-- Full conclusions given width-invariance. -/
theorem viaGapInvariant [Infinite ι] (inv : GapInvariant A) : F.Conclusions where
  total := F.total
  swap := F.swap
  single := F.single
  joint {κ} _ _ p H h := by
    classical
    let := Fintype.ofFinite κ
    obtain ⟨i⟩ := ‹Nonempty κ›
    -- Use a single safe reference leg of sum H.
    obtain ⟨q, eq, sq, -⟩ := Leg.subleg (h i)
    have meets (s : Finset κ) :
        ∃ t : α → Cut S,
          Tendsto (fun a => (F.box a).size (t a) / m a) l (𝓝 H.mass) ∧
          ∀ a, (F.box a).Has (t a) ∧ t a ≤ q.ker a ∧ ∀ i ∈ s, t a ≤ (p i).ker a := by
      induction s using Finset.induction with
      | empty =>
        rw [← eq]
        exact ⟨q.ker, F.single sq.reaches, fun a =>
          ⟨F.seams.mds.has_kernel _ _ _ _ _, le_rfl, by simp⟩⟩
      | @insert j s _ ih =>
        obtain ⟨t, tm, ub⟩ := ih
        refine ⟨fun a => t a ⊓ (p j).ker a, ?_, fun a => ⟨(ub a).1.inf
          (F.seams.mds.has_kernel _ _ _ _ _), inf_le_of_left_le (ub a).2.1,
          fun k hk => ?_⟩⟩
        · -- Meeting with a further kernel costs negligibly:
          -- it contains another such safe kernel.
          obtain ⟨r, er, sr, sub⟩ := Leg.subleg (h j)
          have tg : Tendsto (fun a => (t a).gap ((p j).ker a) / m a) l (𝓝 0) :=
            tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
              (gap inv sq sr (eq.trans er.symm))
              (F.band.pos.mono fun _ ha => div_nonneg (Cut.gap_nonneg ..) ha.le)
              (F.band.pos.mono fun a ha => div_le_div_of_nonneg_right
                (Cut.gap_mono (ub a).2.1 (sub a)) ha.le)
          have t' := tm.sub tg
          rw [sub_zero] at t'
          apply t'.congr
          intro a
          rw [← sub_div, (F.box a).gap_eq_size_sub_size, sub_sub_cancel]
        · rcases Finset.mem_insert.mp hk with rfl | hk
          · exact inf_le_right
          · exact inf_le_of_left_le ((ub a).2.2 k hk)
    obtain ⟨t, tm, u⟩ := meets Finset.univ
    exact ⟨t, tm, .of_forall fun a => ⟨(u a).1, fun i => (u a).2.2 i (Finset.mem_univ _)⟩⟩

end Flight

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet
