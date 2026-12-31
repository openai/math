module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Gait.Desk.Prefix
import OAI.NumberTheory.Langlands.BlochKato.TP.ACloud.TempJoint
import OAI.NumberTheory.Langlands.BlochKato.TP.ACloud.PiRank

/-!
# Prefix sizes and detection

Length for viewing a prefix. Detection under temperature by such prefixes
at just one axis, using just the finite-place readings.
-/

public section
noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Gait.Desk

open Studio Scale Filter

lemma prefix_rank
    {K : Type} [Group K] [TopologicalSpace K] [GalCompact K] [Stabilizers K]
    [MeasurableSpace K] [BorelSpace K] [SecondCountableTopology K] [HasContact K]
    {d : Desk K} {D : Cadre K} {dye : D.Pigment} {B : Braid D dye}
    {T : TanShift D.E} (he : B.Endorsed T) (J : Type) [Fintype J] (x : ℕ) (u) :
    (d.prefixBox B T J x u).rank =
      ENNReal.ofReal ((Fintype.card J : ℝ) * 2 * boxVol D.b (d.pad x u)) := by
  have pi : (d.prefixBox B T J x u).rank = ∑ _ : J, (B.cloud T (d.pad x u)).rank :=
    ACloud.pi_rank _
  rw [pi, he.rank, Finset.sum_const, nsmul_eq_mul, Finset.card_univ,
    mul_assoc, ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_natCast]

variable {ep : Unit} [Epoch ep]
  {K : Type} [Group K] [TopologicalSpace K] [GalCompact K] [Stabilizers K]
  [MeasurableSpace K] [BorelSpace K] [SecondCountableTopology K] [HasContact K]
  {d : Desk K} {D : Cadre K} {dye : D.Pigment} {B : Braid D dye}
  {T : TanShift D.E} (he : B.Endorsed T) (U : Zoom T.target)

section Rank

variable (J : Type) [Fintype J]

include he in
lemma prefix_rank_fin (x : ℕ) (u) : (d.prefixBox B T J x u).rank ≠ ⊤ := by
  rw [prefix_rank he]
  exact ENNReal.ofReal_ne_top

omit [Stabilizers K] [SecondCountableTopology K] [HasContact K] in
private lemma vol_single_pad (h : d.Valid) (e : D.b = d.b)
    (v : d.v = 0) (x : ℕ) (unit : d.width x = 1) {u} (hu : d.Nice u) :
    boxVol D.b (d.pad x u) = Pole.width u := by
  have bx : d.b x = 1 := by simpa [width, v] using unit
  rw [e, boxVol, finprod_eq_single _ x]
  · rw [boxWidth, max_eq_left (h.pad_box x hu.1 x), pad_width, bx, div_one]
  · intro i ne
    have p : 0 < d.b i := e ▸ D.pos i
    have eq : boxWidth d.b (d.pad x u) i = d.b i := by
      simp [boxWidth, pad, zero, v, ne.symm]
    rw [eq, max_eq_left p.le, div_self p.ne']

include he in
theorem preview_size (h : d.Valid) (e : D.b = d.b)
    (v : d.v = 0) (x : ℕ) (unit : d.width x = 1) {t : ℝ} (ht : 1 ≤ t) :
    U.target.Stone ((d.prefixBox B T J x (d.tub x t)).Temp U) ∧
    U.target.length ((d.prefixBox B T J x (d.tub x t)).Temp U) =
      ENNReal.ofReal ((Fintype.card J : ℝ) * 2 * (d.S.card * t - 1)) := by
  have fin := prefix_rank_fin (d := d) he J x (d.tub x t)
  refine ⟨ACloud.temp_stone _ U fin, ?_⟩
  rw [ACloud.temp_length _ U fin, prefix_rank he, vol_single_pad h e v x unit
    (h.nice_tub (unit.le.trans ht)), tub, map_sub, banner_width, header_width, unit]

end Rank

variable {J : Type} [Fintype J] {r : Echo.Radar K J} {A : Finset ℕ}

include he in
theorem seen (h : d.Valid) (e : D.b = d.b) (av : Visit.Apparent d B T r)
    (big : 2 ≤ A.card) {x} (hx : x ∈ A)
    (fin : ((d.orchestra B T r).auditorium A).rank ≠ ⊤)
    (z : ((d.orchestra B T r).auditorium A).Temp U)
    (hz : ∀ t, d.width x ≤ t →
      d.preview B T r U x (d.flush x t) ((d.moor B T r A U).tag x z) = 0) :
    z = 0 := by
  let ix := Set.Ici (d.width x)
  let project := (d.concerto B T r).hallTag A (tests 0.06) x
  refine ACloud.tmap_joint _ U (fun t : ix ↦ d.prefixBox B T J x (d.flush x t))
    (fun t ↦ d.prefixRead B T r x _ ∘ₗ project) fin (fun _ ↦ prefix_rank_fin he J x _) ?_ z ?_
  · intro y hy
    refine Subtype.ext (av A big x hx _ y.property (Eventually.frequently ?_))
    filter_upwards [eventually_ge_atTop (d.width x)] with t ht
    have nice := h.nice_flush ht
    obtain ⟨k,hk⟩ := nice.le_run.exists
    refine ⟨k,hk, fun j ↦ ?_⟩
    have read : d.prefixRead B T r x (d.flush x t) (project y) = 0 := hy ⟨t,ht⟩
    have w := prefixRead_reads r h e he x nice k hk (project y) j
    rw [read] at w
    exact w.symm
  · intro t
    rw [ACloud.tmap_comp]
    exact hz _ t.property

end OAI.NumberTheory.Langlands.BlochKato.TP.Gait.Desk
