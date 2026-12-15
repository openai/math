module
public import OAI.NumberTheory.Beal.Profile.RasterLaws

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Beal.LocalModel
open OAI.NumberTheory.Beal.LocalModel.G Cone Profile ProbeCalculus MeasureTheory Filter Set
open scoped Topology ENNReal

variable {B : Type} [Field B] [CharZero B] {p : Nat.Primes}
variable {L : LocalModel B p} {I J : Sector} {S : Shape}
variable {a b h k s t : ℝ} {c : B} {f g : ℝ → ℝ}
variable [Bose]

namespace H

def transferred (k : ℝ) (f g : ℝ → ℝ) (r : ℝ) :=
  min (f r) (g r + k / r)

omit [Bose] in
lemma radial_transferred (hk : 0 ≤ k) (hf : Radial a f) (hg : Radial a g) :
    Radial a (transferred k f g) :=
  hf.of_le (hf.measurable.min (hg.measurable.add (measurable_const.div measurable_id')))
    (fun _ hr => le_min (hf.le hr) ((hg.le hr).trans (le_add_of_nonneg_right (div_nonneg hk hr.le))))
    (fun _ _ => min_le_left ..)

end H
open H

local notation "P" => L.raster I S

/-- Profile formula for transfer. -/
lemma raster_transfer (hf : Radial a f) (hg : Radial a g) (hc : Score L c k) :
    (P a f).transfer (sc L S c) (P a g) = P a (transferred k f g) := by
  have h := radial_transferred hc.nonneg hf hg
  have hl : P a (transferred k f g) ≤ P a f :=
    raster_mono h hf (fun _ _ => min_le_left ..)
  symm
  apply Probe.eq_of_len
  · rw [Probe.le_transfer_iff _ _ _ (tap_le_raster hg), raster_pull h le_rfl hc]
    exact ⟨hl, raster_mono (radial_bend h le_rfl hc.nonneg) hg
      (fun _ hr => max_le (hg.le hr) (sub_le_iff_le_add.mpr (min_le_right ..)))⟩
  · rw [Probe.len_transfer _ _ (tap_le_raster hg), eq_sub_iff_add_eq, ← eq_sub_iff_add_eq',
      ← Probe.defect_of_ge hl,
      raster_pull hf le_rfl hc, raster_defect hf h, raster_defect (radial_bend hf le_rfl hc.nonneg) hg]
    refine congrArg _ <| cost_congr _ fun r hr => ?_
    unfold bend transferred
    have := hg.le hr
    grind

lemma eventual_transfer (hc : Score L c k) (hs : 0 < s)
    (hm : Measurable f) (hf : ∀ b, Radial b (bend b k f)) :
    ∀ᶠ b in atBot,
      (P b (line b h s)).transfer (sc L S c) (P b (bend b k f)) ⊔ Probe.tap (up a) =
        P a (line a h s ⊓ fun r => max a (f r)) := by
  have hd : Radial a (line a h s) := radial_line hs
  obtain ⟨l, hl, he⟩ := hd.lower
  filter_upwards [eventually_le_atBot a, eventually_le_atBot (a - k / l)] with b ha hb
  have he' : Radial b (line b h s) := radial_line hs
  have hr : Radial a (line a h s ⊓ fun r => max a (f r)) :=
    hd.of_le (hd.measurable.min (measurable_const.max hm))
      (fun _ hp => le_min (hd.le hp) (le_max_left ..)) (fun _ _ => min_le_left ..)
  have ht := radial_transferred hc.nonneg he' (hf b)
  rw [raster_transfer he' (hf b) hc, raster_raise ht ha]
  refine raster_congr (ht.raise ha) hr fun r hp => ?_
  simp only [Pi.inf_apply, transferred, line, bend]
  rw [← max_add_add_right, sub_add_cancel, sup_inf_left, ← max_assoc a b, max_eq_left ha]
  rcases lt_or_ge r l with hlt | hrl
  · have : max a (h - s / r) = a := he r hp hlt
    rw [this, min_eq_left (le_max_left ..), min_eq_left (le_max_left ..)]
  · have : b + k / r ≤ a := (add_le_add le_rfl (div_le_div_of_nonneg_left hc.nonneg hl hrl)).trans
      (le_sub_iff_add_le.mp hb)
    rw [← max_assoc, max_eq_left this]

lemma eventual_transfer_le (hf : Radial a f) (hc : Score L c k) (hk : 0 < k) (hs : 0 < s) :
    ∀ᶠ b in atBot, (P b (line b h s)).transfer (sc L S c) (P b (bend b k f)) ≤ P a f := by
  filter_upwards [eventual_transfer (I := I) (S := S) (a := a) (h := h)
    hc hs hf.measurable (fun _ => radial_bend_pos hf hk)] with b hb
  refine (le_sup_left.trans_eq hb).trans (raster_mono ?_ hf ?_)
  · exact (radial_line hs).inf (hf.raise le_rfl)
  · exact fun _ hr => (min_le_right ..).trans (max_le (hf.le hr) le_rfl)

lemma eventual_transfer_lines (hc : Score L c k) (hs : 0 < s) (ht : 0 < t + k) {j : ℝ} :
    ∀ᶠ b in atBot,
      (P b (line b h s)).transfer (sc L S c) (P b (line b j (t + k))) ⊔ Probe.tap (up a) =
        P a (line a h s ⊓ line a j t) := by
  let f := fun r => j - t / r
  have he : ∀ b, bend b k f = line b j (t + k) := by
    intro b; funext r
    dsimp only [f, bend, line]
    rw [sub_sub, add_div]
  simpa only [he] using!
    eventual_transfer (I := I) (S := S) (a := a) (h := h) (f := f) hc hs (by fun_prop)
      (fun b => (he b).symm ▸ radial_line ht)

end OAI.NumberTheory.Beal.LocalModel
