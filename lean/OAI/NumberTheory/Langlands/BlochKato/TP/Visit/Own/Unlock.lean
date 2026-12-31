module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Visit.Own.Recording
import OAI.NumberTheory.Langlands.BlochKato.TP.Visit.Own.Evaporate
import OAI.NumberTheory.Langlands.BlochKato.TP.Visit.Own.Push
import OAI.NumberTheory.Langlands.BlochKato.TP.Visit.Own.Tiny
import OAI.NumberTheory.Langlands.BlochKato.TP.Visit.Own.Height
import OAI.NumberTheory.Langlands.BlochKato.TP.Gait.Desk.Dawn
import OAI.NumberTheory.Langlands.BlochKato.TP.Scale.Zoom.Blend
import OAI.NumberTheory.Langlands.BlochKato.TP.Gait.Station.Switch
import OAI.NumberTheory.Langlands.BlochKato.TP.Gait.Drive
import OAI.NumberTheory.Langlands.BlochKato.TP.Gait.Desk.Digit
import OAI.NumberTheory.Langlands.BlochKato.TP.Gait.Desk.Slice
import OAI.NumberTheory.Langlands.BlochKato.TP.Gait.Desk.Valid.Frequent

/-!
# Ownership via recordings

The two equations of Ownership, at zoom. Take bounded samples.
Bring in the skinny trial (`Height`); push the resulting match
(`Push`, `Tiny`). Using Dawn and slicer theory, convert this
algebraic statement at frame prices to the desired inverse-pitch accuracy.
Then use amplification (`Evaporate`) to return to actual equations.
-/

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP

namespace Visit.Own

open _root_.Filter Studio Scale Gait
open Amp
open scoped TargetRingTC NNReal
set_option autoImplicit false

variable {tick : Unit} [Epoch tick]
variable {K : Type} [Group K] [TopologicalSpace K] [GalCompact K] [Stabilizers K]
  [MeasurableSpace K] [BorelSpace K] [SecondCountableTopology K] [HasContact K]
  {d e : Desk K} {x y : ℕ} {S : Finset (Place ℚ)} {A A' : Finset ℕ}
  {D : Cadre K} {dye : D.Pigment} {W : D.Swivel dye} {B : Braid D dye}
  {T : TanShift D.E} {U : Zoom T.target}
  {R : Rates K} {I : Batch} {ℓ : LieQuotient K}
  {p : ℕ} [Fact p.Prime] {J : Type} [Fintype J] [DecidableEq J]
  {rot : Rotor K p J}

local notation "radar" => rot.radar R S
local notation:max "concert " d:arg => Desk.concerto d B T radar

variable {bat : Battery (W.aura (T.zoom U)) R ℓ S I}
variable {r : ℝ≥0} {k : ℕ → ℕ} {z : (d.concerto B T (rot.radar R S)).Signal U I}
variable {z' : (e.concerto B T (rot.radar R S)).Signal U I}

namespace Recording

abbrev readings (z : (concert d).Signal U I) := U.rep z

abbrev Samples (A : Finset ℕ) (r) (z : (concert d).Signal U I) :=
  ∀ᶠ ω in U.env, ∀ i, readings z ω i ∈ (concert d).Ball A (tests 0.06) r

abbrev Unseen (x) (z : (concert d).Signal U I) :=
  ∀ᶠ ω in U.env, ∀ i, readings z ω i ∈ dark B T radar d x

omit [DecidableEq J] in
lemma chip_room (hz : Samples A r z) (x) (hk : swift k) (j) :
    chip z x k j ∈ U.ice (B.troupe T I (d.sheetsSeq x k)) room :=
  (U.decant_ice I J (fun n => B.cloud T (d.sheetsSeq x k n)) _ _).mpr
    (pre_room hz x hk) j

variable (h : Recording d B T U rot bat)

section
include h

/-! ### Ownership -/

-- Blind y: pushing to the finite price over y.
lemma hill_zero (hz : Samples A r z) (b : Unseen y z) (hk : Tall k) :
    voiceUp (hk.hill I h.valid h.sees y) (stamp W z y k) = 0 := by
  funext j
  apply h.valid.dawn_zero h.eqb h.endorsed h.performing hk.swift hk.deep _
    (chip_room hz y hk.swift j)
  filter_upwards [b, rep_chip z y k j] with _ b rep i
  exact ⟨_, b i j, (rep i).symm⟩

-- At x price: zero implies accuracy, using compatibility to
-- replace a varying page by the fixed one.
lemma shade_accurate (hz : Samples A r z) (hk : Tall k)
    {t : ℝ} {m : ℕ} (ht : d.width x ≤ t) (le : d.flush x t ≤ d.run m)
    (zero : voiceUp (hk.bill I h.valid x t) (stamp W z x k) = 0) (j : J) :
    Evaporates U I (B.cloud T _)
      (fun ω i => shade B T radar d x t m j (readings z ω i)) := by
  refine ⟨d.rowSlicer B T U I x (fun _ => d.flush x t) (fun n => d.run (k n)) (chip z x k j),
    ?_, ?_⟩
  · have u := (h.valid.nice_flush ht).cutout I
    have v := d.cutout_stripe I hk.swift
    have uv := hk.flush I h.valid x t
    have p := chip_room hz x hk.swift j
    have s := h.valid.slicer_ice h.eqb h.endorsed W.P x u ((u.le v).mp uv) p
    have pe : B.Performing T U W R bat.a.toShines := h.performing
    have dn := pe (d := fun _ => d.pad x (d.flush x t))
      (h.valid.tableau_Pad h.eqb x u.neat.1 u.draw)
    refine (dn.ker s).mp ((h.framed.codec_bij x u.neat).1 ?_)
    rw [map_zero]
    refine (h.valid.slicer_digit h.eqb h.endorsed h.performing x u v uv p).symm.trans ?_
    -- Read one coordinate, a page codec class at page bill.
    have zz := congrFun zero j
    change ((((W.aura (T.zoom U)).dust I).X.up ∅ (hk.bill I h.valid x t)).H 1
      (d.pageCodec W R (chip z x k j))) = 0 at zz
    -- Unfold prices first for faster type comparison.
    unfold Desk.bill price Desk.pageCodec Desk.sheetsSeq Desk.page at zz
    unfold Desk.padLine
    exact zz
  · filter_upwards [
      rep_row U (fun n => d.slicer (B.cut T) x (d.flush x t) (d.run (k n))) (chip z x k j),
      rep_chip z x k j, U.eventually (hk.high m), rows_clips hz x j] with ω slice page bound c i
    refine (slice i).trans ?_
    erw [page]
    exact (h.valid.slicer_trans h.eqb h.endorsed x (h.valid.nice_flush ht) (d.nice_run m)
      le (d.run_mono bound) _).symm.trans (congrArg _ (c i bound))

theorem faint (xy : x ≠ y) (hx : x ∈ A) (hy : y ∈ A)
    {t : ℝ} {m : ℕ} (ht : d.width x + 2 ≤ t) (le : d.flush x t ≤ d.run m)
    {j : J} (hz : Samples A r z) (b : Unseen y z) :
    Evaporates U I (B.cloud T _)
      (fun ω i => shade B T radar d x t m j (readings z ω i)) := by
  have := h.forest
  have := h.palette
  obtain ⟨l, k, dr, hk, hk', sl⟩ := trial_tall W.P I (h.valid.warm y).le
  refine h.shade_accurate hz hk (by linarith) le ?_ j
  refine push_zero h.station xy dr sl (h.station.strong (dr.envoy I d.S xy))
    (h.test xy hx hy dr hz) h.sees (tiny bat.a h.eqb h.framed h.size)
    ht (reach_size I) _ (hk'.hill I h.valid h.sees y) ?_
  have hill := h.hill_zero hz b hk'
  unfold Desk.Hill at hill
  unfold finitePrice
  exact hill

end

/-! ### Suffix comparison -/

-- Sun pulses at fixed depth
def beam (z : (concert d).Signal U I) (x : ℕ) (t : ℝ) (j : J) :
    B.play T U I (fun _ => d.sun x t) :=
  row U I (fun _ => light B T radar d x t j) z

section
omit [DecidableEq J]

lemma rep_beam (z : (concert d).Signal U I) (x) (t) (j) :
    ∀ᶠ ω in U.env, ∀ i, U.rep (beam z x t j) ω i = light B T radar d x t j (readings z ω i) :=
  rep_row U (fun _ => light B T radar d x t j) z

lemma together (hz : Samples A r z) (b : Unseen x z) (k) (t) (j) :
    d.Together (chip z x k j) (beam z x t j) := by
  filter_upwards [rows_clips hz x j, b, rep_chip z x k j, rep_beam z x t j] with _ c b p q _ i
  exact ⟨_, c i, b i j, (p i).symm, (q i).symm⟩

lemma beam_accuracy {t t' : ℝ} {j : J}
    (ice : row U I (fun _ => B.rise T (d.sun x t) (e.sun x t')) (beam z x t j) -
      beam z' x t' j ∈ U.ice (B.troupe T I _) pitch⁻¹) :
    Evaporates U I (B.cloud T _)
      (fun ω i => glimmer B T radar d e x t t' j (readings z ω i, readings z' ω i)) := by
  let f := fun _ : ℕ => B.rise T (d.sun x t) (e.sun x t')
  refine ⟨_, ice, ?_⟩
  filter_upwards [U.rep_sub (row U I f (beam z x t j)) (beam z' x t' j),
    rep_row U f (beam z x t j), rep_beam z x t j, rep_beam z' x t' j] with ω sub rise p q i
  refine (congrFun sub i).trans ?_
  rw [Pi.sub_apply, rise, p, q]
  rfl

end

include h

theorem faint₂ (h' : Recording e B T U rot bat)
    (xy : x ≠ y) (hx : x ∈ A) (hy : y ∈ A) (hx' : x ∈ A') (hy' : y ∈ A')
    {t a : ℝ} (s : d.Suffix x a e) (ht : 0 ≤ t) {j : J}
    (hz : Samples A r z) (hz' : Samples A' r z')
    (hp : ∀ᶠ ω in U.env, ∀ i, (readings z ω i, readings z' ω i) ∈ dusk B T radar d e x y) :
    Evaporates U I (B.cloud T _)
      (fun ω i => glimmer B T radar d e x t (t + a) j (readings z ω i, readings z' ω i)) := by
  have := h.forest
  obtain ⟨l, k, dr, hk, hk', sl⟩ := trial_tall W.P I (h.valid.warm y).le
  have pv := hk.valley I h.valid h.sees x t
  have pv' := (hk.valley I h'.valid h'.sees x (t + a)).trans (s.valley I t).le
  have eq := push_eq h.station xy dr sl (h.station.strong (dr.envoy I d.S xy))
    (h.test xy hx hy dr hz) h'.station s.pins (h'.test xy hx' hy' dr hz') le_rfl
    (valley_le d I x ht _) (valley_rect ..) pv pv' _
    (h.stamp_rise hz hp (s.shared xy.symm) hk'.swift)
  have b : Unseen x z := hp.mono fun _ g i => (g i).1
  have b' : Unseen x z' := hp.mono fun _ g i => (g i).2.1
  exact beam_accuracy (h.valid.dawn_rise h.sees h.eqb h.endorsed h.performing
    hk.swift hk.deep hk.swift hk.deep ht s pv pv'
    (chip_room hz x hk.swift j) (together hz b k t j)
    (chip_room hz' x hk.swift j) (together hz' b' k (t + a) j)
    (congrFun eq j))

/-! ### Return from zoom -/

variable (h' : Recording e B T U rot bat)

local notation:max "hall " d:arg A:arg => Concerto.hall (concert d) A (tests 0.06)

lemma card : ∀ᶠ n in uf.f, n + 1 ≤ Nat.card (I n) :=
  .of_forall fun n => le_of_eq (by rw [Nat.card_eq_fintype_card, h.size])

theorem transmit
    (xy : x ≠ y) (hx : x ∈ A) (hy : y ∈ A)
    {z} (hz : z ∈ (hall d A).tame) (blind : z ∈ dark B T radar d y) :
    z ∈ dark B T radar d x := by
  intro j
  have cl := (concert d).mem_tune.mp
    ((concert d).stage_eval ((h.ready A).tame.mp hz).1 x)
  refine h.valid.of_frequent h.eqb h.endorsed x _ (compatible_clips cl.2 j) ?_
  refine (eventually_ge_atTop (d.width x + 2)).frequently.mono ?_
  intro t ht
  obtain ⟨k, hk⟩ := (h.valid.nice_flush (show d.width x ≤ t by linarith)).le_run.exists
  refine ⟨k, hk, ?_⟩
  apply evaporate U I (B.cloud T _) h.card (hall d A) _ (stable_dark B T radar d y)
    (shade B T radar d x t k j) (T.target.equivar_linearMap _) hz blind
  intro r u hu
  rw [(h.ready A).ball] at hu
  exact h.faint xy hx hy ht hk hu

include h'

theorem transmit₂
    (xy : x ≠ y) (hx : x ∈ A) (hy : y ∈ A) (hx' : x ∈ A') (hy' : y ∈ A')
    {t a : ℝ} (s : d.Suffix x a e) (ht : 0 ≤ t) (j : J)
    {z z'} (hz : z ∈ (hall d A).tame) (hz' : z' ∈ (hall e A').tame)
    (soon : (z, z') ∈ dusk B T radar d e x y) :
    glimmer B T radar d e x t (t + a) j (z, z') = 0 := by
  apply evaporate_pair U I (B.cloud T _) h.card (hall d A) (hall e A') _
    (stable_dusk B T radar d e x y) (glimmer B T radar d e x t (t + a) j)
    (T.target.equivar_linearMap _) hz hz' soon
  intro r u v hu hv
  rw [(h.ready A).ball] at hu
  rw [(h'.ready A').ball] at hv
  exact h.faint₂ h' xy hx hy hx' hy' s ht hu hv

end Recording

public theorem of_recordings (bat : Battery (W.aura (T.zoom U)) R ℓ S I)
    (h : ∀ d : Desk K, d.Plays D S → Recording d B T U rot bat) :
    Owns B T radar where
  own {d A z x y} pl hx hy hz blind := by
    by_cases eq : x = y
    · subst eq; exact blind
    exact (h _ pl).transmit eq hx hy hz blind
  dawnRise pl hx hy hz pl' hx' hy' hz' xy s ht b b' inc j :=
    sub_eq_zero.mp
      ((h _ pl).transmit₂ (h _ pl') xy hx hy hx' hy' s ht j hz hz' ⟨b, b', inc⟩)

end Visit.Own
end OAI.NumberTheory.Langlands.BlochKato.TP
