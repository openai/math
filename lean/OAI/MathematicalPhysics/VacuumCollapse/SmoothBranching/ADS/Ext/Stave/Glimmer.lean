module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.BAxisBlind
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.BStaveRelief
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseArcTheory
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseArcMean
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseArcMore
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseFair

/-!
# Light, bands and lifts

Some tools for using a stave. We want to be able to perturb a position
where it's bright, and perturb in offset while retaining band conditions.
Also, lifting on a region of posed frames.

See `Stave.Law`, `Stave.Relief`.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Stave.Glimmer

set_option autoImplicit false

public section
noncomputable section

open ZoomCalc Wing DSL

variable [Zoom]

/-! ## Brightness -/

variable {a b : K}

theorem high_lt {p : ℝ} (ha : High p a) (hb : Low p b) (h : 0 < b) : |a| < b := by
  nth_rw 1 [← abs_of_pos h]
  exact ha.abs_lt hb

theorem exists_share {c : Chart K} (hl : c.Legal)
    {x} (hp : Bright (c.pad x)) : ∃ j, Bright (c.share j x) := by
  by_contra! h
  have lt (j) : c.share j x < 1 / 16 :=
    lt_of_not_ge fun ge => h j ⟨1 / 16, by norm_num, by
      rwa [map_div₀, map_one, map_ofNat]⟩
  have hh := Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty (fun j _ => lt j)
  rw [hl.sum_share (Bright.pos hp), Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul] at hh
  norm_num at hh

/-! ## Bands -/

variable {r : Gear} {l h L H z : K}

theorem band_mono (hr : r.Valid) (hl : L ≤ l) (hh : h ≤ H) :
    r.band l h ⊆ r.band L H := by
  unfold Gear.band
  split
  · rintro _ ⟨k, hk, hz⟩
    exact ⟨k, hk, (mul_le_mul_of_nonneg_right hl hr.port_pos.le).trans hz.1,
      hz.2.trans (mul_le_mul_of_nonneg_right hh hr.port_pos.le)⟩
  · exact Set.Subset.rfl

theorem margin (hr : r.Valid) (ha : Bright a) (hb : High r.offset b) :
    |b| < a * r.port :=
  high_lt hb (by simpa only [zero_add] using ha.low.mul hr.port_low)
    (mul_pos (Bright.pos ha) hr.port_pos)

theorem band_disc (hr : r.Valid) (hz : z ∈ r.band l h)
    (hl : Bright (l - L)) (hh : Bright (H - h)) :
    disc r.offset z ⊆ r.band L H := by
  unfold Gear.band at *
  split
  · rename_i he
    rw [ite_eq_left he] at hz
    obtain ⟨k, hk, hz⟩ := hz
    intro w hw
    have lo := (abs_lt.mp (margin hr hl (mem_disc.mp hw))).1
    have hi := (abs_lt.mp (margin hr hh (mem_disc.mp hw))).2
    refine ⟨k, hk, ?_, ?_⟩
    · rw [sub_mul] at lo
      linarith only [lo, hz.1]
    · rw [sub_mul] at hi
      linarith only [hi, hz.2]
  · exact Set.subset_univ _

theorem band_int {w} (hz : z ∈ r.band l h) (hw : IntK (w - z)) :
    w ∈ r.band l h := by
  unfold Gear.band at *
  split
  · rename_i he
    rw [ite_eq_left he] at hz
    obtain ⟨k, hk, hz⟩ := hz
    exact ⟨_, hw.add hk, by rwa [← sub_sub, sub_sub_cancel]⟩
  · exact Set.mem_univ _

theorem zero_band (hr : r.Valid) (hl : l ≤ 0) (hh : 0 ≤ h) : (0 : K) ∈ r.band l h := by
  unfold Gear.band
  split
  · refine ⟨_, IntK.zero, ?_⟩
    rw [sub_self]
    exact ⟨mul_nonpos_of_nonpos_of_nonneg hl hr.port_pos.le, mul_nonneg hh hr.port_pos.le⟩
  · exact Set.mem_univ _

theorem zero_window (hr : r.Valid) : (0 : K) ∈ r.window :=
  zero_band hr (by norm_num) (by norm_num)

theorem window_sub (hr : r.Valid) : r.window ⊆ r.band (-1) 1 :=
  band_mono hr (by norm_num) (by norm_num)

theorem window_disc (hr : r.Valid) (hz : z ∈ r.window) :
    disc r.offset z ⊆ r.band (-1) 1 :=
  band_disc hr hz
    ⟨1/20, by norm_num, by rw [map_div₀, map_one, map_ofNat]; norm_num⟩
    ⟨1/20, by norm_num, by rw [map_div₀, map_one, map_ofNat]; norm_num⟩

theorem band_positive (hr : r.Valid) (hl : 0 < l) (hh : h ≤ 1) :
    r.band l h ⊆ r.positive := by
  unfold Gear.band Gear.positive
  split
  · rintro _ ⟨k, hk, hz⟩
    exact ⟨k, hk, (mul_pos hl hr.port_pos).trans_le hz.1,
      hz.2.trans (mul_le_of_le_one_left hr.port_pos.le hh)⟩
  · exact Set.Subset.rfl

/-! ## Movement in a chart -/

theorem pad_lit {f : Wing K} (hc : f.chart.Legal)
    {y} (hy : f.Lit y) : Bright (f.chart.pad (f.chart.pos y)) :=
  hc.pad_at (Bright.pos hy) ▸ hy

theorem back_lit {f : Wing K} (hc : f.chart.Legal)
    {x j} (hp : Bright (f.chart.pad x)) (hs : Bright (f.chart.share j x)) :
    f.Lit (f.chart.back j x) :=
  show Bright _ by rw [hc.light_back (Bright.pos hp) (Bright.pos hs)]; exact hp

theorem mate_back {f : Wing K} (hc : f.chart.Legal)
    {y j} (hy : f.Lit y) (hs : Bright (f.chart.share j (f.chart.pos y))) :
    f.Mate y (f.chart.back j (f.chart.pos y)) := by
  have hp := pad_lit hc hy
  have hl := back_lit hc hp hs
  exact ⟨hy, hl, Bright.pos hy, Bright.pos hl, (hc.pos_back (Bright.pos hp) (Bright.pos hs)).symm⟩

section Arc
variable [ArcTheory]
variable {w η s : ℝ}

/-- Move preserving brightness of a marking-level field. -/
theorem move {A : Type} [AddCommGroup A] [Module K A] [Prices A] [Arcs A] [Cart A]
    {x y : A} {f : A → K} (hf : Hol f (disc w x))
    (hp : ∀ z, f z ∈ Set.Icc 0 1) (hx : Bright (f x)) (hy : y ∈ disc w x) :
    Bright (f y) :=
  hx.congr (hf.mapsTo_disc (fun z _ => Price.one.of_le (hp z).1 (hp z).2) hy)

variable {σ : Type} [Finite σ]
variable {c : (σ → K) → Chart K} {x y : (σ → K) × K4} {j : Branch}

theorem move_pad (hc : Chart.Quality w η c) (hp : Bright ((c x.1).pad x.2))
    (hy : y ∈ disc w x) :
    Bright ((c y.1).pad y.2) :=
  (move (hc.pad.hol x) (fun _ => (hc.legal _).pad _) hp hy : _)

theorem move_share (hc : Chart.Quality w η c) (hs : Bright ((c x.1).share j x.2))
    (hy : y ∈ disc w x) :
    Bright ((c y.1).share j y.2) :=
  (move ((hc.share j).hol x) (fun _ => (hc.legal _).share _ _) hs hy : _)

theorem back_disc (hc : Chart.Quality w η c)
    (hp : Bright ((c x.1).pad x.2)) (hs : Bright ((c x.1).share j x.2))
    (hw : w ≤ s) (hy : y ∈ disc s x) :
    (c y.1).back j y.2 ∈ disc (s - η) ((c x.1).back j x.2) := by
  rw [sub_eq_neg_add]
  exact ((hc.back j).hol x).high_sub_of_difZ
    (fun _ hz _ hv => hc.dif_back (Bright.pos (move_pad hc hp hz)) (Bright.pos (move_share hc hs hz)) hv)
    (disc_anti hw hy) mem_disc_self (mem_disc.mp hy)

end Arc

/-! ## Frame lifting -/

section Lift

variable [ArcTheory] {A R : Type} [Reps A R] {S : Set A}

section Matrix

variable {n : Type} [Fintype n] [DecidableEq n] {M : A → Matrix n n K}

theorem lifts_det (h : LiftsOn M S) : LiftsOn (fun x => (M x).det) S :=
  h.post Hol.id.detZ.lifts_univ

theorem lifts_adjugate (h : LiftsOn M S) : LiftsOn (fun x => (M x).adjugate) S :=
  h.post Hol.id.adjugateZ.lifts_univ

/-- Lift the inverse via determinant and adjugate. -/
theorem lifts_inv (h : LiftsOn M S) (hn : ∀ x ∈ S, (M x).det ≠ 0) :
    LiftsOn (fun x => (M x)⁻¹) S := by
  simp only [Matrix.inv_def, Ring.inverse_eq_inv]
  exact ((lifts_det h).inv hn).smul (lifts_adjugate h)

end Matrix

theorem lifts_frame {G : A → K4 → M4} {F : A → Wing K}
    {Z : A → K} {Y : A → Coord K}
    (hp : ∀ x ∈ S, (F x).Posed r (G x) (Z x) (Y x))
    (hj : LiftsOn (fun x => (F x).jac (Z x) (Y x)) S)
    (ha : LiftsOn (fun x => (F x).adapt (Z x) (Y x)) S) :
    LiftsOn (fun x => (F x).frame 0 (Z x) (Y x)) S := by
  simp only [frame, clipMat_zero_floor]
  apply hj.matMul
  apply lifts_inv ha
  intro x hx
  rw [(hp x hx).det_adapt]
  exact (hp x hx).opt_low.ne_zero

end Lift

/-! ## Moving the core frame -/

theorem nonneg (hr : r.Valid) : 0 ≤ r.b := hr.η_nonneg.trans hr.η_le

theorem zero_in (hr : r.Valid) : (0 : K) ∈ r.band (-1) 1 :=
  window_sub hr (zero_window hr)

variable [ArcTheory] {s : ℝ}

/-- Move the core frame in one snapshot. -/
theorem core_move {f : Wing K} {g : K4 → M4} (hf : f.Rich r g)
    {x y} (hx : f.Lit x) (hs : 100 * r.b ≤ s) (hy : y ∈ disc s x) :
    High (s - 103 * r.b) (f.frame 0 0 y - f.frame 0 0 x) := by
  have hol : Hol (f.frame 0 0) (disc (100 * r.b) x) :=
    fun _ hu hm => ((hf.posed_hol (zero_window hf.valid) hx).frame
      ((Arc.const 0).pair hu) (fun _ ht => ⟨mem_disc_self, hm ht⟩) : _)
  have hb : r.b ≤ 100 * r.b := by linarith only [nonneg hf.valid]
  have price := fun z (hz : z ∈ disc (100 * r.b) x) => (hf.posed (zero_in hf.valid)
    (hf.lit_disc hx (disc_anti hb hz))).frame
  have hh := hol.high_sub_disc price (disc_anti hs hy) mem_disc_self (mem_disc.mp hy)
  exact hh.mono (by linarith only)

/-- Move the core frame, including spectator. -/
theorem core_move_joint {σ : Type} [Finite σ] {f : (σ → K) → Wing K}
    {g : (σ → K) → K4 → M4}
    (hf : ∀ v, (f v).Rich r (g v)) (hv : Varies r g f)
    {x y : (σ → K) × Coord K}
    (hx : (f x.1).Lit x.2) (hs : 100 * r.b ≤ s) (hy : y ∈ disc s x) :
    High (s - 103 * r.b) ((f y.1).frame 0 0 y.2 - (f x.1).frame 0 0 x.2) := by
  have hr := (hf x.1).valid
  have hol : Hol (fun z => (f z.1).frame 0 0 z.2) (disc (100 * r.b) x) :=
    fun _ hu hm => ((hv.posed_hol (zero_window hr) hx).frame
      ((Arc.const 0).pair hu) (fun _ ht => ⟨mem_disc_self, hm ht⟩) : _)
  have hb : r.b ≤ 100 * r.b := by linarith only [nonneg hr]
  have price := fun z (hz : z ∈ disc (100 * r.b) x) =>
    ((hf z.1).posed (zero_in hr)
      (hv.motion hx (disc_anti hb hz) (mem_disc.mp hz).price).lit).frame
  have hh := hol.high_sub_disc price (disc_anti hs hy) mem_disc_self (mem_disc.mp hy)
  exact hh.mono (by linarith only)

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Stave.Glimmer
