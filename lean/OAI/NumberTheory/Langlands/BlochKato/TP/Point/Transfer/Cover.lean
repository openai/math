module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Forest
public import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Fabric.Loom

/-!
# Transfer of incidence properties to a fleet
-/

open OAI.NumberTheory.Langlands.BlochKato

variable {epochIndex : Unit} [epoch : TP.Epoch epochIndex]

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP

open Filter Scale Studio
open scoped ENNReal

variable {K : Type} [Group K] [TopologicalSpace K] [IsTopologicalGroup K]
  [CompactSpace K] [MeasurableSpace K] [BorelSpace K]
variable {I : ℕ → Type}
variable {c l : Set (HD I K)} {c' l' : RowSeq I (Set (Paint K))}
variable {d e : HD I K} {d' e' : RowSeq I (Paint K)}


namespace Point.Transfer

variable {E : ℕ → Point} {s : ℕ → ℝ≥0∞} {κ : ℕ → Cardinal.{0}}
  (T : Point.Transfer E uf.ultra s κ)
  (F : ∀ n, I n → Fabric (E n).R (Paint K))

lemma fleet_monic (hc : Cart c c') (hd : Draw d d')
    (h : ∀ᶠ n in uf.f, ∀ i, (F n i).Monic (c' n i) (d' n i)) :
    (T.fleet F).Monic c d := by
  have h0 := (draw_zero.le hd).mpr (h.mono fun _ h i => (h i).nonneg)
  rw [Fabric.monic_iff _ h0]
  intro z
  rw [DC.Sub.le_iff, DC.Sub.inf_space, T.fleet_w F ((draw z).sub hd),
    T.fleet_den F hc (draw z), T.fleet_den F hc ((draw z).sub hd), ← lane_inf]
  apply T.lane_mono
  exact h.mono fun _ h i => (Fabric.monic_iff _ (h i).nonneg _).mp (h i) _

lemma fleet_guard (hc : Cart c c') (hd : Draw d d')
    (h : ∀ᶠ n in uf.f, ∀ i, (F n i).Guard (c' n i) (d' n i)) :
    (T.fleet F).Guard c d where
  nonneg := (draw_zero.le hd).mpr (h.mono fun _ h i => (h i).nonneg)
  le z := by
    rw [DC.Sub.le_iff, T.fleet_w F (draw z), T.fleet_den F hc ((draw z).add hd)]
    exact T.lane_mono (h.mono fun _ h i => (h i).le _)

lemma fleet_crt (hd : Draw d d') (he : Draw e e')
    (h : ∀ᶠ n in uf.f, ∀ i, (F n i).CRT (d' n i) (e' n i)) :
    (T.fleet F).CRT d e where
  left := (draw_zero.le hd).mpr (h.mono fun _ h i => (h i).left)
  right := (draw_zero.le he).mpr (h.mono fun _ h i => (h i).right)
  inf z := by
    apply DC.Sub.ext
    rw [DC.Sub.inf_space, T.fleet_w F ((draw z).add hd), T.fleet_w F ((draw z).add he),
      T.fleet_w F (draw z), ← lane_inf]
    apply T.lane_congr
    exact h.mono fun _ h i => congrArg DC.Sub.space ((h i).inf _)
  sup z := by
    apply DC.Sub.ext
    rw [DC.Sub.sup_space, T.fleet_w F ((draw z).sub hd), T.fleet_w F ((draw z).sub he),
      T.fleet_w F (draw z), ← lane_sup]
    apply T.lane_congr
    exact h.mono fun _ h i => congrArg DC.Sub.space ((h i).sup _)

lemma fleet_covered (h : ∀ᶠ n in uf.f, ∀ i, (F n i).Covered) :
    (T.fleet F).Covered := by
  intro j p q hpq
  apply fleet_crt T F ((draw p).mark j) ((draw q).mark j)
  filter_upwards [h, (((draw p).inf (draw q)).eq draw_zero).mp hpq] with n h hpq i
  exact h i j (hpq i)

lemma fleet_reg_of_rigid (hc : Cart c c')
    (h : ∀ᶠ n in uf.f, ∀ i, (F n i).Reg (c' n i))
    (hr : ∀ᶠ n in uf.f, ∀ i, ∀ d ∈ c, ∀ e ∈ c, reps d n i ≠ 0 → reps d n i = reps e n i → d = e) :
    (T.fleet F).Reg c := by
  intro d hd l hl hn
  have kl := Cart.drop (hc.finite.subset hl) (fun _ hz => hc.nonneg _ (hl hz))
  apply T.fleet_monic F kl (draw d)
  filter_upwards [h, hr, hc.mem (draw d) hd, kl.subset hc hl] with n h hr hd' hl' i
  by_cases hz : reps d n i = 0
  · rw [hz, Fabric.monic_iff _ le_rfl]
    intro z
    simpa only [sub_zero] using inf_le_right
  · apply h i (hd' i) (hl' i)
    rintro ⟨e,he,eq⟩
    exact hn ((hr i _ hd _ (hl he) hz eq.symm).symm ▸ he)

lemma fleet_reg
    (h : ∀ᶠ n in uf.f, ∀ i, ∀ c, Forest (shortRoad K) c → (F n i).Reg c)
    (hc : Forest (hRoad I K) c) : (T.fleet F).Reg c := by
  obtain ⟨L,hL,rfl⟩ := hc
  refine T.fleet_reg_of_rigid F hL.cart ?_ hL.rigid
  filter_upwards [h, hL.drop] with n h hL i
  exact h i _ ⟨_, hL i, rfl⟩

end Point.Transfer
end OAI.NumberTheory.Langlands.BlochKato.TP
