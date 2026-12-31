module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Light.Film.Drift
import OAI.NumberTheory.Langlands.BlochKato.TP.Pixel.Vessel

/-!
# AV Peel: hyphenation

For P9 TP.
-/

@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands.BlochKato.TP.Light.Film.Lit

open scoped NNReal

variable {K : Type} [Group K] [TopologicalSpace K] [GalCompact K] [Stabilizers K]
  [MeasurableSpace K] [BorelSpace K] [SecondCountableTopology K] [HasContact K]

variable {R : Rates K} {E : Point} {A : Type} [AddCommGroup A] [Module E.R A]
  {D : Type} [AddCommGroup D] {p : Film K E A D} {F G : Profile K}
variable (l : p.Lit R)

private lemma paid (R : Rates K) [R.Valid] (f : Gentle F) (g : Gentle G) (h : F ⊓ G = 0) :
    ∃ (y : Pin) (r : ℝ), 0 ≤ y ∧ R.catalog.PulseGuard
      (F, 0) (G, 0) (0, Pi.single false (Pole.pin K y)) r := by
  have hd : Pixel.Dry F.dual G.dual := by
    intro z hz hw
    have m : 0 < (F.dual ⊓ G.dual) z := lt_min hz hw
    simp [← Profile.dual_inf, h] at m
  obtain ⟨y, hy, b, _⟩ := Pixel.dry_gentle R f.dual g.dual hd
  obtain ⟨r, u⟩ := b.web Gentle.zero f.dual g.dual hd hy R
  exact ⟨y, r, hy, by simpa using Rates.pulse_flip u⟩

include l

private lemma hyphen_marked [R.Valid] (f : Gentle F) (g : Gentle G)
    (h : F ⊓ G = 0) (x : Anchor K) (hx : 0 ≤ x) :
    ∃ r, ∀ d, p.Wide r (d - p.x (Pole.anchor x)) →
      p.marked (F + G) (Pole.anchor x) d = p.marked F (Pole.anchor x) d ⊓
        p.marked G (Pole.anchor x) d := by
  have ha : 0 ≤ Pole.anchor x := by simpa using hx
  have fg := f.add g
  obtain ⟨y, s, hy, b⟩ := paid R f g h
  obtain ⟨u, fu⟩ := f.exists_rated R
  obtain ⟨v, gv⟩ := g.exists_rated R
  obtain ⟨z, fgz⟩ := fg.exists_rated R
  refine ⟨max (max s (Pole.width (Pole.pin K y))) (max (max u v) z), fun d w => ?_⟩
  have wp := w.mono (le_max_left ..)
  have wr := w.mono (le_max_right ..)
  have wb := l.widen_x ha (wp.mono (le_max_left ..))
  have sup : p.marked F (Pole.anchor x) d ⊔ p.marked G (Pole.anchor x) d = p.w d := by
    have guard := l.guard b f g Gentle.zero wb.1 wb.2
    simp only [l.z_zero, cut_zero, sub_zero, cut_x] at guard
    have cost : Pole.width (Pole.pin K y) ≤ p.u (d - p.x (Pole.anchor x)) :=
      (le_max_right ..).trans wp.1.le
    refine le_antisymm (sup_le (l.marked_le f ha d) (l.marked_le g ha d)) ?_
    exact (l.w_sup_x ((inf_comm ..).trans (pin_anchor hy hx))
      (by rw [l.u_x]; exact sub_nonneg.mpr cost)).ge.trans <| sup_le
        (le_sup_right.trans le_sup_left)
        (guard.trans (sup_le_sup le_sup_left le_sup_left))
  have := l.clear
  have pf := l.peb_marked f (Pole.anchor x) d
  have pg := l.peb_marked g (Pole.anchor x) d
  refine (l.peb_marked fg _ d).eq (pf.inf pg) (le_inf
    (l.marked_anti f fg le_self_add ..) (l.marked_anti g fg le_add_self ..)) ?_
  have val := pf.val pg
  rw [sup] at val
  have wfg := wr.mono (le_max_left ..)
  have h₁ := l.marked_len fu ha (wfg.mono (le_max_left ..))
  have h₂ := l.marked_len gv ha (wfg.mono (le_max_right ..))
  have h₃ := l.marked_len fgz ha (wr.mono (le_max_right ..))
  rw [Profile.moment_add] at h₃
  linarith only [h₁, h₂, h₃, val]

/-- Acknowledging both seam kernels along a dry split is acknowledging
the whole seam kernel. Tested here via anchor reads; on high anchor
marks split epimorphy follows by paying pins, then length gives exactness. -/
lemma hyphen [R.Valid] (f : Gentle F) (g : Gentle G) (h : F ⊓ G = 0) (d) :
    p.z (F + G) d = p.z F d ⊓ p.z G d := by
  have fg := f.add g
  apply le_antisymm (le_inf (l.z_anti f fg le_self_add d) (l.z_anti g fg le_add_self d))
  rintro z ⟨hf, hg⟩
  refine l.detect fg (l.z_le f _ hf) fun x hx => ?_
  obtain ⟨r, m⟩ := l.hyphen_marked f g h x hx
  obtain ⟨t, ht⟩ := exists_gt (max 0 (max (r - p.u d + Anchor.width x) (r - p.v d)))
  simp only [max_lt_iff] at ht
  let y := t • Pin.H
  have hy := smul_nonneg ht.1.le Pin.H_nonneg
  refine ⟨y, y, hy, hy, ?_⟩
  rw [m]
  · rw [add_assoc]
    have hb : 0 ≤ (fun _ : Bool => Pole.pin K y) := fun _ => (Pole.pin_nonneg _).mpr hy
    exact ⟨Submodule.mem_sup_left (l.z_grow f hb d hf),
      Submodule.mem_sup_left (l.z_grow g hb d hg)⟩
  · simp [Wide, l.u_x, l.v_x, l.u_add_y, l.v_add_y, l.u_add_x, l.v_add_x, y]
    exact ⟨by linarith [ht.2.1], by linarith [ht.2.2]⟩

lemma pullAway (f : Gentle F) (v d) :
    p.w d ⊓ p.zAway v F d = p.z F d := by
  apply le_antisymm _ (le_inf (l.z_le f _) le_zAway)
  rintro z ⟨a, b⟩
  obtain ⟨c, hc, h⟩ := (l.grows_z f).drift_mem b
  rw [← l.enlarge hc.nonneg f]
  exact ⟨a, h⟩

lemma hyphenAway [R.Valid] (f : Gentle F) (g : Gentle G) (h : F ⊓ G = 0) (v d) :
    p.zAway v (F + G) d = p.zAway v F d ⊓ p.zAway v G d := by
  apply le_antisymm (le_inf (l.zAway_anti f (f.add g) le_self_add ..)
    (l.zAway_anti g (f.add g) le_add_self ..))
  rintro z ⟨a, b⟩
  obtain ⟨c, hc, hz⟩ := (l.grows_z f).drift_mem a
  rw [← l.move_z g hc] at b
  apply le_drift_cut hc
  rw [l.hyphen f g h]
  exact ⟨hz, (l.pullAway g _ _).le ⟨l.z_le f _ hz, b⟩⟩

end OAI.NumberTheory.Langlands.BlochKato.TP.Light.Film.Lit
