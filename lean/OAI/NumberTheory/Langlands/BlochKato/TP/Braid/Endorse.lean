module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Meter
public import OAI.NumberTheory.Langlands.BlochKato.TP.Octave.Rehearsal
public import OAI.NumberTheory.Langlands.BlochKato.TP.ProLattice.Track

/-! # Endorsements for arch splitting -/

@[expose] public section

noncomputable section
open Set Filter
open scoped ENNReal

namespace OAI.NumberTheory.Langlands.BlochKato.TP

open Studio

variable {K : Type} [Group K] [TopologicalSpace K] [GalCompact K] [Stabilizers K]
  [MeasurableSpace K] [BorelSpace K] [SecondCountableTopology K] [HasContact K]
variable {D : Cadre K} {R : Rates K}

namespace Braid

variable {dye : D.Pigment} (B : Braid D dye) (T : TanShift D.E)
variable (he : D.Equipped R)
variable {i : ℕ} {a p : Pole K} {v d w : ℕ →₀ Pole K}

section

variable (hg : D.ScalarGood B.sm)
include he hg

lemma rehearsal_keys : B.keys.Rehearsal R where
  eqp := he
  rise hd l m _ _ hr x hx := (hg.rise hd l m hr x).mpr hx
  c := by
    simpa only [keys,dite_eq_left hg] using hg.cut.choose_spec.1
  cut s := by
    simp only [dite_eq_left hg]
    exact hg.cut.choose_spec.2 s

lemma reflect_boost (hd : BoxHigh D.b d) (l : d ≤ v) {r : ℝ} (hr : 1 ≤ r)
    {x} (hx : D.boost .simple d v x ∈ (B.alto v).ball r) :
    x ∈ (B.alto d).ball r := by
  rw [(B.alto_ok d).ball hr]
  intro m _
  have g := (B.alto_ok v).proj m hr hx
  rw [he.boost_proj _ l] at g
  exact (hg.rise hd l m hr _).mp g

theorem tuned : B.Tuned T where
  toSounds := (B.rehearsal_keys he hg).sounds T
  rank := B.alto_rank T he
  reflect {d v} hd l r hr x hx := by
    let A := B.keys
    have lip := (B.rehearsal_keys he hg).boost_lip hd l
    rw [ProLattice.cloud_ball _ T hr] at hx
    rw [ProLattice.cloud_ball _ T (by positivity)]

    have tr := (A.lattice d).track (A.lattice v) T (fun _ : Unit => D.boost .simple d v)
      (c := 0) ?_ one_pos (fun _ => lip) (A.loud_small d v) hr
    · rw [ENNReal.ofReal_zero,nonpos_iff_eq_zero] at tr
      exact (((A.cloud T d).stone).h_eq_zero_iff ((A.lattice d).disk_compact T _)).mp tr (fun _ => hx)
    · intro u hu
      rw [one_mul,ENNReal.ofReal_zero,nonpos_iff_eq_zero]
      exact ((A.lattice d).stone.h_eq_zero_iff ((A.ok d).ball_compact hu)).mpr
        (fun _ hx => B.reflect_boost he hg hd l hu (hx ()))

end

variable (ok : dye.OK)

omit [Stabilizers K] [SecondCountableTopology K] [HasContact K] in
include ok in
lemma strings_sane : dye.Sane B.strings.c := by
  simpa only [strings,dite_eq_left ok] using ok.choose_spec

include he ok

lemma rehearsal_strings : B.strings.Rehearsal R where
  eqp := he
  c := (B.strings_sane ok 1).one_le
  rise hd l m _ r hr x hx := by
    change (D.boxRise _ _ _ x).val ∈ dye.low m _ r
    rw [he.box_rise l]
    exact (B.strings_sane ok m).larger hd l hr hx
  cut s m _ _ _ hr hH _ hx := he.box_cut_fee s (B.strings_sane ok) m hr hH hx

lemma multi_pro (hv : BoxHigh D.b v) {g : Finset (Pole K)} (hg : Grid.Apart g)
    (hw : Pole.width (Grid.whole g) = boxWidth D.b v i)
    (s : ∀ p ∈ g, BoxSplit D.b i a p v d (v - Finsupp.single i p))
    {H r : ℝ} (hH : 2 ≤ H) (hr : 1 ≤ r) :
    D.E.h
      {x | ∀ p : g, D.shear .elliptic v d (v - Finsupp.single i (p : Pole K)) x ∈ (B.bass d).ball r}
      ((B.bass v).ball (H^B.strings.c*r)) ≤
        .ofReal (B.strings.c * boxVol D.b v / H) := by
  refine Point.Force.h_le fun x hx =>
    (B.bass_ok v).force (one_le_mul_of_one_le_of_one_le ((B.rehearsal_strings he ok).scale hH) hr)
      (fun m _ => ?_)
  refine he.box_cut_multi hv hg hw s (B.strings_sane ok) m hr hH _ (fun p hp => ?_)
  rw [← he.shear_proj .elliptic (s p hp)]
  exact (B.bass_ok d).proj m hr (hx ⟨p,hp⟩)

theorem endorsed : B.Endorsed T where
  toSounds := (B.rehearsal_strings he ok).sounds T
  rank := B.bass_rank T he
  multi {i a v d} hv g hg hw s r H hr hH := by
    simp only [ProLattice.cloud_ball _ T hr]
    rw [ProLattice.cloud_ball _ T (by positivity)]
    have tr := (B.bass v).track (B.bass d) T
      (fun p : g => D.shear .elliptic v d (v - Finsupp.single i (p : Pole K)))
      (fun _ => B.multi_pro he ok hv hg hw s hH)
      (by positivity)
      (fun p => (B.rehearsal_strings he ok).shear_lip (s p p.prop))
      (B.strings.loud_large v d hH) hr
    refine (T.target.h_mono ?_ Subset.rfl).trans
      (tr.trans (ENNReal.ofReal_le_ofReal (B.strings.loud_cost v hH)))
    exact fun _ hx p => hx p p.prop

end Braid
end OAI.NumberTheory.Langlands.BlochKato.TP
