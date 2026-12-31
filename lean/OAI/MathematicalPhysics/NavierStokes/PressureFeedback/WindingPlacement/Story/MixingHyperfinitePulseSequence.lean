module

public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.WindingPlacement.Story.Storyboard
public import OAI.Analysis.AsymptoticField.Hyperfinite.Hyper.Closed
public import OAI.Analysis.AsymptoticField.SlackFactors

/-!
# Mixing a hyperfinite pulse sequence

Stitch along the evenly spaced timeline. Through the dip,
use quiet compilation before stitching. Every prefix
is priced separately, which the shelving estimates need.

Also: the drums, realizing increments of winding.
-/

open OAI.Analysis.AsymptoticField.Hyperfinite OAI.Analysis.AsymptoticField.PlanarIsometry
open OAI.Analysis.AsymptoticField.SeparatedParameters
open OAI.Analysis.AsymptoticField.SmoothRepresentative
open OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer
open OAI.MathematicalPhysics.NavierStokes.VorticityPreparation
open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section

namespace PressureFeedback.WindingPlacement.Story
open Analysis.AsymptoticField Asymptotic.Wind LaunchLabels LaunchLabels.Address Cadence
open BufferedCylinder LaunchDepth Set
open scoped FastCol Matrix Matrix.Norms.Elementwise

open Quiet (Sound Supported Grouped)

variable [Scale]

section

variable [w : Params] {a b : 𝓡} {P : Play} {T : ℝ}

/-! ## Retiming a solo -/

abbrev Audible := Quiet.Sound encoreW 1 neckT

theorem solo [Play.Laws] [Separated w] (h : Audible P)
    (ext : ∀ x, 1 < ‖x‖ → P.f 1 x = x) : Move (P.f 1) := by
  intro a b ab u
  have r := Sound.Works.unit h.good.time_pos ab u
  have e := (h.retime_after r (subset_thicken r.pos (self_mem_Ici (a := b)))).f
  exact ⟨Sound.retime a b P, {
    good := (h.retime_good r).space (Real.exp_pos _) (by tfast)
    before := h.retime_before r
    after ht := by rw [e]; exact h.retime_after r ht
    exterior hx := by rw [e]; exact ext _ hx
  }, e, by simp⟩

/-! ## Mixing -/

/-- Score: k pulses, workspace prefixes E. For the prefix cost
we don't require a uniform width (just at least the neck threshold). -/
structure Score (k : Hyper ℕ) (E : Hyper ℕ → AsymptoticVector3 ≃ AsymptoticVector3) : Prop where
  pos : 0 < k
  small : k.Small
  origin : E 0 = Equiv.refl _
  price {j} : j ≤ k → ∃ L, neckL ≤ L ∧ Play.Prefix L (E j) (E j).symm
  ni : NearlyInternalOn (fun p => E p.1 p.2) (Iic k ×ˢ univ)
  ni' : NearlyInternalOn (fun p => (E p.1).symm p.2) (Iic k ×ˢ univ)

/-- Pulse realization of the edges. -/
structure Played (k : Hyper ℕ) (E : Hyper ℕ → AsymptoticVector3 ≃ AsymptoticVector3)
    (T : ℝ) (Q : Hyper ℕ → Play) : Prop where
  family : Quiet.Grouped Q (Iio k)
  sound {j} : j < k → Quiet.Sound encoreW 1 T (Q j)
  edge {j} : j < k → (Q j).f 1 ∘ E j = ⇑(E (j + 1))

variable {j k : Hyper ℕ}

omit [Params] in
private theorem uniform (pos : 0 < k) (sm : k.Small) (ab : a < b) (u : ‖b - a‖ = 1) :
    ∃ A : Timeline, A.n = k ∧ A.start = a ∧ A.stop = b ∧
      ∀ i, i < A.n → ‖A.dur i‖ = 1 := by
  let g : Timeline.Grid := ⟨k, sm.poly, pos, a, b, ab⟩
  refine ⟨g.line, rfl, g.start, g.stop, fun i hi => ?_⟩
  rw [g.duration hi]
  change ‖(b - a) / k.colNat‖ = 1
  rw [norm_div, u, sm.norm_colNat pos, div_one]

/-- Score prefixes supported for the quiet compilation. -/
structure Treble (c : 𝓡) (k : Hyper ℕ)
    (E : Hyper ℕ → AsymptoticVector3 ≃ AsymptoticVector3) : Prop where
  size : 1 ≤ c
  norm : ‖c‖ ≤ 1
  small {i} : i ≤ k → Supported (c / 4) (E i)

variable {c : 𝓡} {E : Hyper ℕ → AsymptoticVector3 ≃ AsymptoticVector3} {Q : Hyper ℕ → Play}

omit [Params] in
theorem Treble.held (s : Treble c k E) (hj : j ≤ k) :
    Supported c (E j) :=
  (s.small hj).mono (by linarith only [s.size])

theorem Treble.support (s : Treble c k E) (q : Played k E T Q) (hj : j < k) :
    Supported c ((Q j).f 1) := by
  intro x hx
  have e := congrFun (q.edge hj) x
  rwa [Function.comp_apply, s.held hj.le hx, s.held (Hyper.hsucc_le hj) hx] at e

variable [Play.Laws]

/-- Mix an already muted score using Quiet's splice lemma `Bar.Fits`. -/
theorem Score.render (p : Score k E) (q : Played k E neckT Q)
    (s : Treble c k E)
    (muted : ∀ j, j < k → Quiet.Muted c encoreW 1 neckT (Q j)) :
    Move (E k) (some c) := by
  intro a b ab u
  obtain ⟨A, rfl, rfl, rfl, unit⟩ := uniform p.pos p.small ab u
  let bar : Quiet.Bar := ⟨Q, fun j => E j, fun j => (E j).symm⟩
  have h : bar.Fits A encoreW 1 neckT neckT neckL := {
    sound _ := q.sound
    edge _ := q.edge
    works _ hj := .unit (Real.exp_pos _) (A.step _ hj) (unit _ hj)
    start := congrArg Equiv.toFun p.origin
    space_pos := Real.exp_pos _
    price _ := p.price
    grouped := Quiet.Bar.grouped q.family p.ni p.ni'
  }
  have stop : (bar.mix A).f A.stop = ⇑(E A.n) := h.cut le_rfl
  refine ⟨_, {
    good := h.good
    before := h.before
    after ht := by rw [stop]; exact h.after ht
    exterior hx := by
      obtain ⟨_, _, pre⟩ := p.price le_rfl
      rw [stop]; exact pre.outside hx
  }, stop, ?_⟩

  -- Furnish a muffling certificate.
  rintro c' (hc : some c = some c')
  obtain rfl := Option.some.inj hc
  exact ⟨A, Q, {
    start := rfl
    stop := rfl
    sound := q.sound
    mute hj := muted _ hj
    plays {j} hj := {
      pos := A.dur_pos hj
      unit := (unit _ hj).le
      cover := fun _ ht => A.seg_subset hj (A.stamp_mem hj ht)
      seam := by
        rw [h.cut hj.le]
        exact (s.held hj.le).seal (E _).injective (zero_lt_one.trans_le s.size)
      map _ ht := by rw [h.cut hj.le]; exact (h.stamp hj ht).1
      cmd _ ht := (h.stamp hj ht).2
    }
  }⟩

variable [Quiet.API]

theorem Score.move_quiet (p : Score k E) (q : Played k E T Q)
    {r} (b : Play.Budget encoreW 1 T r) (lt : neckT < T)
    (s : Treble c k E) : Move (E k) (some c) := by
  -- Quiet decoration expects a full family; use pulse zero off the score.
  let cut j := if j < k then j else 0
  have ni : NearlyInternal cut := (NearlyInternalOn.cut_lt NearlyInternalOn.id
    (.const k)).ni_ite Model.Germ.hyper .id (.const 0)
  have ck j : cut j < k := by unfold cut; split; assumption; exact p.pos
  have gr := q.family.comp ni (fun _ _ => ck _)
  obtain ⟨P, f, g⟩ := Quiet.decorate b (Real.exp_pos _) lt s.size s.norm
    (Grouped.iff.mp gr) (fun _ => q.sound (ck _)) (fun j => s.support (j := cut j) q (ck _))
  have q' : Played k E neckT P := {
    family := (Grouped.iff.mpr f).via NearlyInternalOn.id
    sound := fun _ => (g _).1
    edge := by
      intro j hj
      rw [(g j).2.1, Function.comp_apply, show cut j = j from ite_eq_left hj, q.edge hj]
  }
  exact p.render q' s (fun _ _ => (g _).2.2)

end

/-!
## Playing a stride

The drum at setting n has wound through n elementary gears;
within one stride, relative increments are cheap exactly by
the warp bound applied to their length differences. Run
the pulses forward or backward with that prefix cost, using
quiet compilation. All prefixes fix the complement of a large
order ball of unit sharp norm, by saturation.

Tempo: `mic` for an elementary raw pulse, `neckT` for the mixed track.
-/

/-! ## A tight order bound -/

theorem tight {X : Type} {X₀ : ℕ → Type} [Model X X₀] {S : Set X}
    (op : OpenRep S) {f : X → 𝓡} (ni : NearlyInternalOn f S)
    (hf : ∀ x ∈ S, ‖f x‖ ≤ 1) :
    ∃ R : 𝓡, 1 ≤ R ∧ ‖R‖ ≤ 1 ∧ ∀ x ∈ S, f x ≤ R := by
  obtain ⟨g, hg⟩ := ni
  have closed : NClosed (fun r : RepresentativeSequence ℝ => ∀ y,
    Reps S y → Ev i, g i (y i) ≤ r i) := by
    have := op.nOpen
    ns_closed
    exact this.comp (fun _ => Prod.snd)
  obtain ⟨r, sl, h⟩ := closed.exists_slack (by
    rintro e he y ⟨x, hx, hy⟩
    have e' := (hg hx hy).eventually_lt ((hf x hx).trans_lt (Real.one_lt_exp_iff.mpr he))
    exact e'.mono fun i hi => le_trans (by simpa using le_abs_self _) hi.le)

  have g0 : r ≼ scalePower 0 := by simpa using sl.growth
  obtain ⟨R, hR⟩ := (poly_iff_represents (X := 𝓡)).mp ⟨_, g0⟩
  refine ⟨R, Represents.one.le hR (holds_of_all sl.one_le),
    by simpa using hR.norm_le_exp_iff.mpr g0, ?_⟩
  intro x hx
  obtain ⟨y, hy⟩ := exists_represents x
  exact (hg hx hy).le hR (h y ⟨x, hx, hy⟩)

variable [w : Params]

abbrev mic := Real.exp (-w.S 212.5)

class Funded : Prop where
  budget : Play.Budget encoreW 1 mic (w.S 214)

/-! ## Drum increments -/

abbrev Sequence := Hyper ℕ → AsymptoticVector3 ≃ AsymptoticVector3

/-- Relative increments. -/
def beat (A : Sequence) (i j) := (A i).symm.trans (A j)

omit [Params] in
theorem beat_trans (A : Sequence) (i j k) :
    beat A j k ∘ beat A i j = ⇑(beat A i k) := by
  ext x
  simp [beat]

/-- A full-length winding drum: pulse realization, warp pricing for increments. -/
structure Tuned (S : Single) (k : Hyper ℕ) (A : Sequence) : Prop where
  warp {i j} : i ≤ j → j ≤ k → Warp (beat A i j) ‖S.len (j - i)‖
  ni : NearlyInternalOn (fun p => A p.1 p.2) (Iic k ×ˢ univ)
  ni' : NearlyInternalOn (fun p => (A p.1).symm p.2) (Iic k ×ˢ univ)
  played : ∃ Q, Played k A mic Q
  zero : A 0 = Equiv.refl _

variable {S : Single} {A : Sequence} {k n m : Hyper ℕ} {c : 𝓡}

theorem Tuned.far (h : Tuned S k A) (hj : n ≤ k) (x : AsymptoticVector3) (hx : 1 < ‖x‖) :
    A n x = x := by
  have e := (h.warp (show 0 ≤ n from zero_le) hj).fixes x hx
  rw [beat, h.zero] at e
  exact e

theorem Tuned.support (h : Tuned S k A) :
    ∃ R, 1 ≤ R ∧ ‖R‖ ≤ 1 ∧ ∀ j, j ≤ k → Supported R (A j) := by
  have op := ((Hyper.openRep_Iic k).prod (OpenRep.univ (X := AsymptoticVector3))).inter_preimage
    (h.ni.sub NearlyInternalOn.id.snd) (OpenRep.compl_singleton 0)
  obtain ⟨R, r, s, g⟩ := tight op NearlyInternalOn.id.snd.clen (by
    intro x hx
    rw [norm_clen]
    exact le_of_not_gt (fun gt => hx.2 (sub_eq_zero.mpr (h.far hx.1.1 _ gt))))
  exact ⟨R, r, s, fun j hj x hx => by
    by_contra e
    exact hx.not_ge (g (j, x) ⟨⟨hj, trivial⟩, sub_ne_zero.mpr e⟩)⟩

omit [Params] in
theorem Treble.on (s : Treble c k A) (hn : n ≤ k) (hm : m ≤ k) :
    Supported (c / 4) (beat A n m) := by
  intro x hx
  rw [beat, Equiv.trans_apply, (A n).symm_apply_eq.mpr (s.small hn hx).symm, s.small hm hx]

omit [Params] in
theorem flip_sound [Play.Laws] {P : Play} {W ε T} (p : Quiet.Sound W ε T P)
    (c1 : 1 ≤ c) (cn : ‖c‖ ≤ 1) (s : Supported c (P.f 1)) :
    Quiet.Sound W ε T (Sound.flip P) :=
  Quiet.Sound.backward p ((Quiet.Sound.move p 1).of_supported (b := ⟨W, ε, T, c, c1, cn⟩) s)

/-! ## Through a stride -/

namespace Tuned

variable (h : Tuned S k A) (r : Stride S n m) (mk : m ≤ k)
include h r mk

private theorem cheap {i j} (hi : i ∈ Icc n m) (hj : j ∈ Icc n m) :
    Warp (beat A i j) (buckle ^ 2) := by
  have f {i j} (hi : i ∈ Icc n m) (hj : j ∈ Icc n m) (le : i ≤ j) :=
    (h.warp le (hj.2.trans mk)).mono
      ((S.norm_len_mono r.diff (tsub_le_tsub hj.2 hi.1)).trans r.small)
  exact (le_total i j).elim (f hi hj) (fun g => (f hj hi g).symm)

variable [Separated w] [Play.Laws] [Quiet.API] [Funded]

private theorem render (s : Treble c k A) {p : Hyper ℕ → Hyper ℕ} (idx : NearlyInternal p)
    (band : MapsTo p (Iic (m - n)) (Icc n m))
    {Q} (q : Played (m - n) (A ∘ p) mic Q) :
    Move (beat A (p 0) (p (m - n))) (some c) := by
  let E i := beat A (p 0) (p i)
  -- Price the prefixes relative to p 0; here we pay no cumulative cost.
  have pos {i} (hi : i ≤ m - n) : p i ≤ k := (band hi).2.trans mk
  have pp := h.warp (show 0 ≤ p 0 from zero_le) (pos zero_le)
  rw [beat, h.zero] at pp

  have np := pp.reg.ni
  have nq := pp.regular_symm.ni
  have sf : NearlyInternalOn id (Iic (m - n) ×ˢ (univ : Set AsymptoticVector3)) := NearlyInternalOn.id
  have idx' := idx.comp sf.fst (mapsTo_univ ..)
  have score : Score (m - n) E := {
    pos := r.pos
    small := r.diff.small
    origin := by ext; simp [E, beat]
    price := fun hj => ⟨_, by tfast,
      (h.cheap r mk (band (show 0 ≤ m - n from zero_le)) (band hj)).asPrefix⟩
    ni := h.ni.comp (idx'.prod (nq.comp sf.snd (mapsTo_univ ..)))
      (fun _ hx => ⟨pos hx.1, trivial⟩)
    ni' := np.comp (h.ni'.comp (idx'.prod sf.snd)
      (fun _ hx => ⟨pos hx.1, trivial⟩)) (mapsTo_univ ..)
  }
  have q' : Played (m - n) E mic Q := {
    family := q.family
    sound := q.sound
    edge := fun hj => funext fun x => congrFun (q.edge hj) ((A (p 0)).symm x)
  }
  exact score.move_quiet q' Funded.budget (by tfast)
    ⟨s.size, s.norm, fun hj => s.on (pos zero_le) (pos hj)⟩

theorem up (s : Treble c k A) : Move (beat A n m) (some c) := by
  let p i := n + i
  have idx : NearlyInternal p := NearlyInternalOn.hgmap₂ (· + ·)
    (NearlyInternalOn.const n) NearlyInternalOn.id
  have high {i} (hi : i < m - n) : p i < k := ((add_lt_add_right hi n).trans_eq r.add).trans_le mk

  obtain ⟨Q, q⟩ := h.played
  suffices Move (beat A (p 0) (p (m - n))) (some c) by
    unfold p at this; rwa [add_zero, r.add] at this
  exact h.render r mk s idx
    (fun i hi => ⟨le_add_of_nonneg_right zero_le, (add_le_add_right hi n).trans_eq r.add⟩)
    { family := q.family.comp (idx.mono (subset_univ _)) (fun _ => high)
      sound := fun hi => q.sound (high hi)
      edge := fun {i} hi => by
        change (Q (p i)).f 1 ∘ A (p i) = ⇑(A (n + (i + 1)))
        rw [← add_assoc]
        exact q.edge (high hi) }

theorem down (s : Treble c k A) : Move (beat A m n) (some c) := by
  let p i := m - i
  have idx : NearlyInternal p := NearlyInternalOn.hgmap₂ (· - ·)
    (NearlyInternalOn.const m) NearlyInternalOn.id
  have stop : p (m - n) = n := tsub_tsub_cancel_of_le r.lt.le
  have band : MapsTo p (Iic (m - n)) (Icc n m) :=
    fun _ hi => ⟨stop.ge.trans (tsub_le_tsub_left hi m), tsub_le_self⟩
  have plus {i} (hi : i < m - n) : p (i + 1) + 1 = p i := by
    unfold p; transfer j [hi]; omega
  have high {i} (hi : i < m - n) : p (i + 1) < k :=
    ((lt_add_one _).trans_eq (plus hi)).trans_le ((band hi.le).2.trans mk)
  suffices Move (beat A (p 0) (p (m - n))) (some c) by
    rwa [stop, show p 0 = m from tsub_zero _] at this

  obtain ⟨Q, q⟩ := h.played
  have nz : NearlyInternalOn (fun i => p (i + 1)) (Iio (m - n)) :=
    idx.comp (NearlyInternalOn.hgmap₂ (· + ·) NearlyInternalOn.id (.const 1)) (mapsTo_univ ..)
  exact h.render r mk s idx band {
    family := q.family.flip.comp nz (fun _ => high)
    sound := fun hi => flip_sound (q.sound (high hi)) s.size s.norm (s.support q (high hi))
    edge := fun {i} hi => by
      change (Sound.flip (Q (p (i + 1)))).f 1 ∘ A (p i) = ⇑(A (p (i + 1)))
      rw [(q.sound (high hi)).finishFlip, ← plus hi, ← q.edge (high hi)]
      exact funext fun _ => ((q.sound (high hi)).good.atAll 1).left _
  }

end Tuned

/-! ## Drum from deck -/

variable {D : LaunchDepth.Deck} {r : 𝓡} {W ε : ℝ}

/-- Drum from the ambient winding (no dial angles; fixed initial radius). -/
def dial (D : LaunchDepth.Deck) {r : 𝓡} (hr : ‖r‖ = 1) : Sequence :=
  fun j => withLens hr (-0) (D.twin.ambient (zeros j))

section
omit [Params]

theorem dial_gear (D : LaunchDepth.Deck) (hr : ‖r‖ = 1) (j) :
    ⇑(dial D hr j) = gear D r j := rfl

theorem beat_map (D : LaunchDepth.Deck) (hr : ‖r‖ = 1) (n m x) :
    beat (dial D hr) n m (gear D r n x) = gear D r m x := by
  rw [← dial_gear D hr, ← dial_gear D hr, beat, Equiv.trans_apply, Equiv.symm_apply_apply]

theorem beat_gear (d : D.Law W ε) (hr : ‖r‖ = 1)
    (hn : D.s.fits n) (hm : D.s.fits m) :
    ⇑(beat (dial D hr) n (n + m)) = gear D (r * D.s.size n) m := by
  funext x
  obtain ⟨y, rfl⟩ := (dial D hr n).surjective x
  rw [dial_gear, beat_map, gear_add d hr hn hm]
  rfl

theorem dial_warp (d : D.Law W ε) (hr : ‖r‖ = 1) (hm : D.s.fits m) :
    Warp (dial D hr m) ‖D.s.len m‖ := by
  obtain ⟨_, h⟩ := d.twin
  have e := (h.warp hm.zeros).rehearse hr (-0)
  rwa [zeros_length] at e

private theorem dial_ni_aux (hr : ‖r‖ = 1) (hk : S.fits k)
    (f : Hyper (List Ang) → AsymptoticVector3 ≃ AsymptoticVector3)
    (ni : NearlyInternalOn (fun p : Hyper (List Ang) × AsymptoticVector3 => f p.1 p.2)
      {p | S.fits p.1.length}) :
    NearlyInternalOn (fun p => withLens hr (-0) (f (zeros p.1)) p.2) (Iic k ×ˢ univ) := by
  simp only [withLens_apply, rehearse, neg_zero, O2.rotate, O2.proper_zero, O2.one_act]
  exact (NearlyInternalOn.const _).smul (ni.comp
    ((NearlyInternalOn.hgmap (List.replicate · 0) NearlyInternalOn.id.fst).prod
      ((NearlyInternalOn.const _).smul NearlyInternalOn.id.snd))
    (fun _ hx => (hk.mono hx.1).zeros))

private theorem ambient_one (d : D.Law W ε) (x) :
    D.twin.ambient (zeros 1) x = D.twin.move.f 1 x := by
  obtain ⟨_, h⟩ := d.twin
  have one : zeros 1 = zeros 0 ++ Hyper.pureList 0 := by
    unfold zeros; transfer i; rfl
  rw [one, h.recur D.s.fits_zero.zeros, Single.tilt, off_zero D.s.fits_zero,
    zeros_length, zeros_zero, h.nil]
  simp [rehearse, O2.rotate, O2.proper_zero]

theorem resize_map (P : Play) (r : 𝓡) (t x) :
    (P.conj 1 r).f t x = r • P.f t (r⁻¹ • x) := by
  simp only [Play.conj, inv_one, O2.one_act]

private theorem pulse_one (d : D.Law W ε) (r) :
    (D.pulse.conj 1 r).f 1 = gear D r 1 := by
  funext x
  rw [resize_map, (d.pulse.after (by norm_num)).f, gear, anchor_eq, ambient_one d]

theorem resize [Play.Laws] {P : Play} {T} (p : Quiet.Sound W ε T P) (hr : ‖r‖ = 1) :
    Quiet.Sound W ε T (P.conj 1 r) where
  good := p.good.conj 1 hr
  before _ ht := by
    simpa [smul_smul, unit_ne hr] using! (p.before ht).conj 1 r
  after _ ht := (p.after ht).conj 1 r

end

theorem dial_tuned [Separated w] [Play.Laws] (d : D.Law W ε)
    (hw : encoreW ≤ W) (he : ε ≤ 1) (ht : mic ≤ D.width)
    (hr : ‖r‖ = 1) (hk : D.s.fits k) :
    Tuned D.s k (dial D hr) := by
  obtain ⟨_, h⟩ := d.twin
  have rad {i} (hi : i ≤ k) : ‖r * D.s.size i‖ = 1 := by
    rw [norm_mul, hr, D.s.norm_size (hk.mono hi), mul_one]
  refine ⟨?_, dial_ni_aux hr hk D.twin.ambient h.ni, ?_, ?_, ?_⟩
  · intro i j ij hj
    have e := beat_gear d hr (hk.mono (ij.trans hj)) ((hk.mono hj).sub i)
    rw [add_tsub_cancel_of_le ij, ← dial_gear D (rad (ij.trans hj))] at e
    rw [Equiv.ext (congrFun e)]
    exact dial_warp d _ ((hk.mono hj).sub i)
  · simp only [dial, withLens_symm]
    exact dial_ni_aux hr hk (fun l => (D.twin.ambient l).symm) h.ni_symm
  · have p : D.pulse.Pulse encoreW 1 mic (D.twin.move.f 1) :=
      ⟨(d.pulse.good.relax (by tfast) hw he).time (Real.exp_pos _) ht,
        d.pulse.before, d.pulse.after⟩
    refine ⟨fun j => D.pulse.conj 1 (r * D.s.size j), ?_, fun hj => resize p.sound (rad hj.le), ?_⟩
    · exact Play.family_conj (p.good.family_const (Iio k)) (NearlyInternalOn.const _)
        ((NearlyInternalOn.const r).mul (D.s.ni_size.mono (fun _ hi => hk.mono (mem_Iio.mp hi).le)))
        (fun _ hj => rad (mem_Iio.mp hj).le)
    · intro j hj
      rw [dial_gear, dial_gear, pulse_one d, gear_add d hr (hk.mono hj.le) D.s.fits_one]
  exact Equiv.ext (congrFun ((dial_gear ..).trans (gear_zero d hr)))

end PressureFeedback.WindingPlacement.Story

end

end OAI.MathematicalPhysics.NavierStokes
