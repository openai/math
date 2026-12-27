module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.CanvasModel
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.LengthBasic
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.PolesWidth

/-!
# Scores of ordinary pin depth
-/

public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2


open _root_.CategoryTheory CategoryTheory Limits SharedCat _root_.OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Count CountCat Filter Topology
namespace Count

/-- Construct a regular score family by continuity and endpoints. -/
theorem Regular.of_continuous {L : Type*} [CompleteLattice L] [MetricSpace L]
    [LengthLattice L] [CompleteSpace L] {g : ℝ → L}
    (ha : Antitone g) (hc : Continuous g)
    {l u : ℝ} (hl : g l = ⊤) (hu : g u = ⊥) : Regular g := by
  have hv : Score.Valid g := by
    apply Score.valid_of_limits ha (fun t => (hc.tendsto t).mono_left nhdsWithin_le_nhds)
    · apply tendsto_const_nhds.congr'
      filter_upwards [eventually_le_atBot l] with t ht
      exact (top_unique (hl.ge.trans (ha ht))).symm
    · apply tendsto_const_nhds.congr'
      filter_upwards [eventually_ge_atTop u] with t ht
      exact (bot_unique ((ha ht).trans hu.le)).symm
  let f := Score.ofValid g hv
  refine ⟨f, ⟨l, u, (Score.const_le_iff _).mpr hl, (Score.le_const_iff _).mpr ?_⟩, rfl⟩
  exact bot_unique ((f.strict_le_level u).trans hu.le)

variable {σ : Scale} {c : Coords σ} {F : Level} {p q r d : Pole}

theorem continuous_antitone {L : Type*} [CompleteLattice L] [MetricSpace L]
    [LengthLattice L] {g : ℝ → L} (ha : Antitone g)
    (hc : Continuous (fun t => size (g t))) : Continuous g := by
  have hd (x y : L) (h : x ≤ y) : dist (size x) (size y) = dist x y := by
    rw [dist_comm, Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr (size_mono h)),
      dist_comm, dist_eq_size_sub h]
  apply continuous_iff_continuousAt.mpr
  intro t
  refine tendsto_iff_dist_tendsto_zero.mpr
    ((tendsto_iff_dist_tendsto_zero.mp (hc.tendsto t)).congr fun s => ?_)
  rcases le_total t s with h | h
  · exact hd _ _ (ha h)
  · exact (dist_comm ..).trans ((hd _ _ (ha h)).trans (dist_comm ..))

theorem in_roomCut {I : Index} {x : Lists I c}
    (hp : p.Valid F) (hq : q.Valid F) (h : q ≤ p) (hx : BB σ F p x) :
    In (roomRead c F p I x) (roomCut c F p q) ↔
    ∃ y, cost σ (x-y) = 0 ∧ BB σ F q y := by
  rw [roomCut, in_image]
  constructor
  · rintro ⟨y,e⟩
    obtain ⟨y,hy,rfl⟩ := roomRead_surj hq y
    rw [roomIncl_read hq hp h hy] at e
    exact ⟨_, (roomRead_eq hp hx (hy.mono h)).mp e.symm, hy⟩
  · rintro ⟨y,e,hy⟩
    exact ⟨_, (roomIncl_read hq hp h hy).trans
      ((roomRead_eq hp hx (hy.mono h)).mpr e).symm⟩

theorem size_roomCut (hp : p.Valid F) (hq : q.Valid F) (h : q ≤ p) :
    size (roomCut c F p q) = c.volume * F.degree * q.width⁺ := by
  have := roomIncl_mono (c := c) hq hp h
  exact (rk_of_mono (roomIncl c F q p)).trans (len_room ..)

theorem roomCut_self (hp : p.Valid F) : roomCut c F p p = ⊤ :=
  (eq_of_le_of_size_le le_top (by rw [size_roomCut hp hp le_rfl, size_top, len_room]))

theorem roomCut_mono (hp : p.Valid F) (hq : q.Valid F) (hr : r.Valid F)
    (h : q ≤ r) (h' : r ≤ p) :
    roomCut c F p q ≤ roomCut c F p r := by
  apply le_of_in
  intro I x hx
  obtain ⟨y,rfl⟩ := in_image.mp hx
  rw [← roomIncl_comp hq hr hp h h', app_comp]
  exact in_image.mpr ⟨_,rfl⟩

theorem depress_le (p : Pole) (hd : 0 ≤ d) (t : ℝ) : p - t⁺ • d ≤ p :=
  sub_le_self _ (smul_nonneg (posPart_nonneg t) hd)

theorem regular_pin (hp : p.Valid F) (hd : d.Valid F) (h : 0 < d) :
    Regular (fun t => roomCut c F p (p - t⁺ • d)) := by
  let g (t : ℝ) := roomCut c F p (p - t⁺ • d)
  have hs (t : ℝ) : size (g t) = c.volume * F.degree * (p.width - t⁺ * d.width)⁺ := by
    rw [size_roomCut hp (hp.sub (hd.smul _)) (depress_le p h.le t),
      Pole.width_sub, Pole.width_smul]

  have ha : Antitone g := by
    intro s t hst
    exact roomCut_mono hp (hp.sub (hd.smul _)) (hp.sub (hd.smul _))
      (sub_le_sub_left (smul_le_smul_of_nonneg_right (posPart_mono hst) h.le) _)
      (depress_le p h.le s)
  have hc : Continuous g := by
    apply continuous_antitone ha
    simp_rw [hs, posPart_def]
    fun_prop
  apply Regular.of_continuous (l := 0) (u := p.width / d.width) ha hc
  · simpa [g] using roomCut_self (c := c) hp
  · have he : p.width ≤ (p.width / d.width)⁺ * d.width :=
      (div_le_iff₀ (Pole.width_pos h)).mp (le_posPart _)
    rw [← size_eq_zero, hs, posPart_of_nonpos (sub_nonpos.mpr he), mul_zero]

theorem pinScore_level (hp : p.Valid F) (hd : d.Valid F) (h : 0 < d) (t : ℝ) :
    (pinScore c F p d).level t = roomCut c F p (p - t⁺ • d) := by
  rw [pinScore, _root_.ite_eq_left ⟨hd.1,h⟩, (regular_pin hp hd h).level]

theorem pinScore_eq_zero (h : ¬ (d.IsPin ∧ 0 < d)) :
    pinScore c F p d = 0 :=
  _root_.ite_eq_right h

theorem pinScore_zero (hp : p.Valid F) (hd : d.Valid F) :
    (pinScore c F p d).level 0 = ⊤ := by
  by_cases h : d.IsPin ∧ 0 < d
  · simpa [pinScore_level hp hd h.2] using roomCut_self (c := c) hp
  · simp [pinScore_eq_zero h]

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Count
