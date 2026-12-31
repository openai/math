module
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Focus.World
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Source.Config.SecondReady
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SecondAxisAPI -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SecondTubeAPI -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SecondVenueAPI -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Corner.Interface -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Corner.Radius -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Focus.PencilMaps -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Focus.Rows -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Focus.SecondConicVoiceAPI -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wedge.Drum.SecondTailStrip -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcSymAxes -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcSymComp

-- internal

/-!
# Looking into a corner

The unit-scaled wave pencil, phase equation, base phase and leading
amplitude can all be read off a corner solution in lab coordinates.
Here "lab": the aligned coordinates (still in wedge gauge!), as
opposed to the local node coordinates based on the axis. Cf.
`Second.Corner.Interface`. Used in `Sides` for the recurrence,
also for evaluation.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Focus

set_option autoImplicit false

public section
noncomputable section

open Veil ER
open Corner hiding Pt
open Rows Set Filter Topology

/-! ### Reading the outer solution -/

lemma slot_clear {h : Hub} {q : Coil} {t : Tone} {l : Strand} {x : Pt}
    (hs : SlotLaw h q l t) (hu : l.used t.k → t.k = 0) (hx : x ∈ l.zone h) :
    coef t (q l) x = if t.k = 0 then ((coef t (q l) x).re : ℂ) else 0 := /-impl-/ by
  split
  case isTrue hk =>
    have e := hs.1 _ hx
    rw [Tone.opp_eq_self.mpr hk] at e
    exact (Complex.conj_eq_iff_re.mp e.symm).symm
  case isFalse hk => exact hs.2 (fun h => hk (hu h)) _ hx

/-- Mean-only, real lab phase. -/
lemma phase_clear {h : Hub} {q : Coil} {t : Tone} {p x : Pt}
    (hs : ∀ B, SlotLaw h q (.front .outer (.chi B)) t) (hx : h.home p x ∈ h.punct) :
    coef t (q.labΦ h p none) x =
      if t.k = 0 then ((coef t (q.labΦ h p none) x).re : ℂ) else 0 := /-impl-/ by
  simp only [Coil.labΦ, Coil.choice, coef_mk, Coil.coef_mix, Coil.chi]
  rw [slot_clear (hs .incoming) id hx, slot_clear (hs .outgoing) id hx]
  by_cases hk : t.k = 0
  · by_cases he : t = 0 <;> simp [ite_eq_left hk, he, Complex.real_smul]
  · have he : t ≠ 0 := by rintro rfl; exact hk rfl
    simp [ite_eq_right hk, he]

/-! ### Lab coordinates -/

variable {c : Source.Config} [c.Ready] {j : Job c}

namespace Job.Venue

/-- Node coordinates at echo n. -/
@[expose] def into (v : j.Venue) (i : j.Id) (n : ℤ) : Pt → Pt :=
  (v.hub i 0).home (j.echo n 0)

/-- The coordinate diamond in actual coordinates. -/
@[expose] def roomFull (v : j.Venue) (i : j.Id) (n : ℤ) :=
  v.into i n ⁻¹' (v.hub i 0).dom

/-- Also omit the axis. -/
@[expose] def roomP (v : j.Venue) (i : j.Id) (n : ℤ) :=
  v.into i n ⁻¹' (v.hub i 0).punct

/-- Punctured phase workspace (the width is generous). -/
@[expose] def iris (v : j.Venue) (i : j.Id) (n : ℤ) :=
  v.roomP i n ∩ j.tubes (4*j.w)

-- Uniform assumptions (ready; in the Sound API, ground and sound):
-- even on elementary pieces where not required.

set_option linter.unusedSectionVars false

lemma echo_as_add (n : ℤ) (x : Pt) :
    j.echo n x = x + j.echo n 0 := /-impl-/ by
  simp only [echo, zero_add]

lemma into_eq (v : j.Venue) (i : j.Id) (n : ℤ) (x : Pt) :
    v.into i n x = (j.beam i).a.localize (j.echo (-n) x) := /-impl-/ by
  have he := j.echo_echo_neg n x
  rw [echo_as_add] at he
  change (j.beam i).a.localize (x - _) = _
  rw [show x - j.echo n 0 = j.echo (-n) x from (sub_eq_iff_eq_add).2 he.symm]

namespace Sound

variable {v : j.Venue} (hg : Ground j) (hv : v.Sound)
include hg hv
variable (i : j.Id) (n : ℤ)

lemma gem {x : Pt} (hx : x ∈ v.roomFull i n) :
    v.into i n x ∈ diamond (j.tv i) v.T := /-impl-/
  (v.hub i 0).dom_sub hx

lemma room_core {x : Pt} (hx : x ∈ v.roomFull i n) :
    j.echo (-n) x ∈ (j.beam i).core v.T := /-impl-/ by
  apply hv.core_iff.mpr
  rw [← into_eq v]
  exact hv.gem hg i n hx

lemma axis_core {x : Pt} (hx : x ∈ (j.beam i).core v.T) :
    (j.beam i).a.GoodAt j.G (x 0) := /-impl-/ by
  have H := (hv.heart i).axis_diamond (hv.core_iff.mp hx)
  rwa [Axis.localize_time] at H

lemma room_lab {x : Pt} (hx : x ∈ v.roomFull i n) :
    (j.beam i).a.lab (v.into i n x) = j.echo (-n) x := /-impl-/ by
  rw [into_eq]
  exact (hv.axis_core hg i (hv.room_core hg i n hx)).lab_localize

lemma here_into {x : Pt} (hx : x ∈ v.roomFull i n) :
    j.here i n (v.into i n x) = x := /-impl-/ by
  rw [here, hv.room_lab hg i n hx, echo_echo_neg]

lemma into_here {x : Pt} (hx : x ∈ (v.hub i 0).dom) :
    v.into i n (j.here i n x) = x := /-impl-/ by
  rw [into_eq, here, echo_neg_echo]
  have hd : x ∈ diamond (j.tv i) v.T := (v.hub i 0).dom_sub hx
  exact ((hv.heart i).axis_diamond hd).localize_lab

lemma roomFull_sub : v.roomFull i n ⊆ v.cores := /-impl-/
  fun _ hx => ⟨i, -n, hv.room_core hg i n hx⟩

lemma core_loc : COn ⊤ (j.beam i).a.localize ((j.beam i).core v.T) := /-impl-/
  fun _ hx => (hv.axis_core hg i hx).localize_reg

lemma into_smooth : COn ⊤ (v.into i n) (v.roomFull i n) := /-impl-/ by
  intro x hx
  rw [funext (into_eq v i n)]
  exact (hv.core_loc hg i _ (hv.room_core hg i n hx)).comp x (j.echo_reg _ _)

lemma roomFull_open : IsOpen (v.roomFull i n) := /-impl-/
  isOpen_iff_mem_nhds.2 fun x hx =>
    (hv.into_smooth hg i n x hx).continuousAt.preimage_mem_nhds
      ((v.hub i 0).open_dom.mem_nhds hx)

lemma roomP_open : IsOpen (v.roomP i n) := /-impl-/
  isOpen_iff_mem_nhds.2 fun x hx =>
    (hv.into_smooth hg i n x hx.1).continuousAt.preimage_mem_nhds
      ((v.hub i 0).open_punct.mem_nhds hx)

lemma into_est (k : ℋ ℤ) (x : ℋ Pt) (hx : Ev (x ∈ v.roomFull i k)) :
    ordinary.Sym ⊤ (v.into i k) x 1 1 := /-impl-/ by
  have he : ordinary.Safe ((j.beam i).core v.T) (x + j.echo (-k) 0) := by
    apply Gauge.Safe.of_compact (hv.core_compact i)
    evt [hx]
    rw [← echo_as_add]
    exact hv.room_core hg i k hx
  apply (he.sym (hv.core_loc hg i)).translate.congr
  evt []
  exact Eventually.of_forall fun y => by rw [into_eq, echo_as_add]

lemma roomFull_easy : ∀ x ∈ v.roomFull i n, j.cost x = 1 ∧ j.ρ x = 1 := /-impl-/ by
  intro x hx
  have ho := (hv.cores_subset hg.deck (hv.roomFull_sub hg i n hx)).2
  obtain ⟨_, sd⟩ := hg.deck.nest.sturdy
  have hs : x ∉ j.D.strip := fun h => ho (sd.toSound.strip_subset_cove h)
  exact ⟨ite_eq_right hs, ite_eq_right hs⟩

lemma room_tube {x : Pt} (hx : x ∈ v.roomP i n) {a : ℝ} (ha : a ≤ 32*j.w)
    (ht : x ∈ j.tubes a) :
    j.echo (-n) x ∈ (j.beam i).punct j.G a := /-impl-/ by
  have e := hv.tubes_diamond (hv.gem hg i n hx.1) hx.2 ha
  rw [hv.room_lab hg i n hx.1, j.echo_tubes] at e
  exact e.mp ht

lemma room_label {x : Pt} (hx : x ∈ v.roomP i n) {a : ℝ} (ha : a ≤ 32*j.w) (b : ℝ) :
    x ∈ j.tubes a ↔
      ∃ B : Branch, (v.hub i b).label B (v.into i n x) ∈ Labels (j.beam i).o a := /-impl-/ by
  have hx' := hv.gem hg i n hx.1
  rw [← hv.punct_diamond hx' hx.2 ha, ← hv.tubes_diamond hx' hx.2 ha,
      hv.room_lab hg i n hx.1, j.echo_tubes]

lemma room_ray {x : Pt} (hx : x ∈ v.roomP i n) {a : ℝ} (ha : a ≤ 32*j.w)
    (ht : (v.hub i 0).ray a (v.into i n x)) :
    x ∈ j.tubes a := /-impl-/ by
  obtain ⟨B, ht⟩ := ht
  exact (hv.room_label hg i n hx ha 0).mpr ⟨B, (v.hub i 0).cap_subset_labels a ht⟩

/-- Radiation in leading corner-normalization meets the trace
requirements of the corner builder. -/
lemma tip_ok {K : Scale} {b : ℝ} {u : ℋ (Harp j)} (e : Tick)
    (_hb : b ∈ Ico 0 (j.w/8)) (hu : Harp.OK j K b u) :
    Tip.OK (v.hub i b) K e (v.tip u i) := /-impl-/
  (hv.voice hg.deck).tip_OK hu i e

lemma hub_of {b : ℝ} (hb : b ∈ Ico 0 (j.w/8)) :
    (v.hub i b).Good := /-impl-/
  hv.hub_good hg.deck ⟨hb.1, hb.2.le.trans (by linarith only [hv.pos])⟩ i

lemma iris_label {x : Pt} (hx : x ∈ v.iris i n) (b : ℝ) :
    ∃ B : Branch, (v.hub i b).label B (v.into i n x) ∈ Labels (j.beam i).o (4*j.w) := /-impl-/
  (hv.room_label hg i n hx.1 (by linarith only [hv.pos]) b).mp hx.2

lemma iris_cap {b : ℝ} {B : Branch} {x : Pt}
    (hl : (v.hub i b).label B x ∈ Labels (j.beam i).o (4*j.w)) :
    (v.hub i b).label B x ∈ (v.hub i b).cap (1/4) := /-impl-/ by
  have h : 4*j.w ≤ 1/8 := by linarith only [hv.small, hv.narrow]
  rw [show (1 : ℝ)/4 = 2*(1/8) by norm_num]
  exact (v.hub i b).labels_subset_cap _ (labels_mono h hl)

lemma doorway {x : Pt} (hx : x ∈ v.roomFull i n) (b : ℝ) :
    (v.hub i b).ax.lab (v.into i n x) + j.echo n 0 = x := /-impl-/ by
  rw [← echo_as_add]
  exact hv.here_into hg i n hx

/-- Branch replacement on the mixed phase. -/
lemma iris_eik {b : ℝ} (hb : b ∈ Ico 0 (j.w/8))
    (q : Coil) {x : Pt} (hx : x ∈ v.roomP i n) (t : Tone)
    {B : Branch} (hl : (v.hub i b).label B (v.into i n x) ∈ Labels (j.beam i).o (4*j.w)) :
    coef t (q.labPen (v.hub i b) (j.echo n 0) none).eik x =
      coef t (q.labPen (v.hub i b) (j.echo n 0) (some B)).eik x := /-impl-/ by
  have eq (d g φ ψ a) (hp : ∀ u : Tone, coef u φ =ᶠ[𝓝 x] coef u ψ) :
      coef t (outer d g φ a).eik x = coef t (outer d g ψ a).eik x := by
    rw [← coef_atPtHom, ← coef_atPtHom, Pencil.map_eik, Pencil.map_eik]
    apply congrArg (coef t)
    unfold Pencil.eik
    apply congrArg (Raw.quad _)
    exact funext fun s => Rows.ext fun u => pd_congr s (hp u)
  apply eq
  intro u
  have hh := hv.hub_of hg i hb
  have h := hh.lab_ray hx (hv.iris_cap hg i hl) q (j.echo n 0) u
  rwa [hv.doorway hg i n hx.1] at h

attribute [local instance] branchFinite

/-- Recover base phase in the iris. -/
lemma iris_base {K : Scale} {b : ℝ} (hb : b ∈ Ico 0 (j.w/8)) (k : ℋ ℤ)
    (q : ℋ Coil) (ho : Coil.OuterGood (v.hub i b) K q 0) :
    Ev (EqOn (coef 0 (q.labΦ (v.hub i b) (j.echo k 0) none))
      (fun x => ((j.beam i).phase (j.echo (-k) x) : ℂ)) (v.iris i k)) := /-impl-/ by
  have he : Ev (∀ B, ∀ x ∈ (v.hub i b).punct, coef 0 (q.chi .outer B) x =
      ((v.hub i b).chi B x : ℂ)) := eventually_all.mpr fun B => ho.phase B rfl
  evt [he]
  intro x hx
  let y := v.into i k x
  obtain ⟨B, hl⟩ := hv.iris_label hg i k hx b
  have hc := (hv.hub_of hg i hb).mix_ray hx.1 (hv.iris_cap hg i hl) q 0
  have hp := hv.phase_germ (hv.gem hg i k hx.1.1) hx.1.2
    (labels_mono (by linarith only [hv.pos]) hl) |>.eq_of_nhds
  change (if (0 : Tone) = 0 then (y 0 : ℂ) else 0) +
    rad y • coef 0 (q.mix (v.hub i b) .outer) y = _
  rw [ite_eq_left rfl, hc.eq_of_nhds, he _ _ hx.1]
  rw [Function.comp_apply, hv.room_lab hg i k hx.1.1] at hp
  dsimp only
  rw [hp, Complex.real_smul, ← Complex.ofReal_mul, ← Complex.ofReal_add]
  apply congrArg Complex.ofReal
  rw [Hub.chi, Heart.phase, show (B.polar y).1 = B.sgn * rad y from rfl]
  dsimp only [y]
  ring

/-- Outer eikonal equations per branch give the lab equation
in the iris. -/
lemma lab_eik {K : Scale} {b : ℝ} (hb : b ∈ Ico 0 (j.w/8)) (k : ℋ ℤ)
    (q : ℋ Coil) {z : Tick} (hs : Ev (OuterSmooth (v.hub i b) q z))
    (t : Tone) (ht : t.tick ≤ z) (ho : Coil.OuterGood (v.hub i b) K q t) :
    Ev (EqOn (coef t (q.labPen (v.hub i b) (j.echo k 0) none).eik) 0 (v.iris i k)) := /-impl-/ by
  have he : Ev (∀ B, Vanishes (v.hub i b).punct (q.eik (v.hub i b) .outer B) t) :=
    eventually_all.mpr ho.eik
  evt [he, hs]
  intro x hx
  obtain ⟨B, hl⟩ := hv.iris_label hg i k hx b
  have hw := hs.eik (hv.hub_of hg i hb) ht hx.1 (j.echo k 0) B
  rw [he _ _ hx.1, hv.doorway hg i k hx.1.1] at hw
  exact (hv.iris_eik hg i k hb q hx.1 t hl).trans hw.symm

/-- Wave equation conversion on the whole off-axis room. -/
lemma wave_eq {b : ℝ} (hh : (v.hub i b).Good)
    (q : Coil) {z : Tick} (hs : OuterSmooth (v.hub i b) q z)
    (t : Tone) (ht : t.tick ≤ z) (l : IdS) {x : Pt} (hx : x ∈ v.roomP i n) :
    coef t (q.outerWave (v.hub i b) l) (v.into i n x) =
      rad (v.into i n x) ^ 2 • coef t ((q.labPen (v.hub i b) (j.echo n 0) none).wave l) x := /-impl-/ by
  rw [hs.wave hh ht hx (j.echo n 0), hv.doorway hg i n hx.1]

/-- Both branches get labels in the node unit. -/
lemma token {b : ℝ} {x : Pt} (hx : x ∈ (v.hub i b).punct) (B : Branch) :
    (v.hub i b).label B x ∈ (v.hub i b).unit := /-impl-/ by
  have hd : x ∈ diamond (j.tv i) v.T := (v.hub i b).dom_sub hx.1
  have hr : 0 < radius x := hx.2
  have h := hv.heart i
  exact ⟨h.clock_lt B hd hr, h.label B hd hr⟩

/-! ### Launch -/

/-- Wrong-branch lift invisible by support in cap. -/
lemma lift_zero {b : ℝ} {B : Branch} {x : Pt}
    (hx : x ∈ (v.hub i b).punct)
    (hl : (v.hub i b).label B x ∈ Labels (j.beam i).o (32*j.w))
    {T : Trace} (hs : ∀ y ∈ (v.hub i b).unit, T y ≠ 0 → y ∈ (v.hub i b).cap j.w)
    {B' : Branch} (hne : B' ≠ B) :
    liftTip (v.hub i b) B' T x = 0 := /-impl-/ by
  have e : T ((v.hub i b).label B' x) = 0 := by
    by_contra h
    have he := (v.hub i b).cap_subset_labels _ (hs _ (hv.token hg i hx B') h)
    exact hne (hv.branch_unique ((v.hub i b).dom_sub hx.1) hx.2 hl
      (labels_mono (by linarith only [hv.pos]) he)).symm
  rw [liftTip, e, Matrix.mulVec_zero, smul_zero]

/-- Opening amplitudes in the iris at the injection tick.
Only the correct-branch lift contributes; with the sign in
`strum_liftTip` this gives the strum value in lab scaling. -/
lemma lab_lead {K : Scale} {b : ℝ} (hb : b ∈ Ico 0 (j.w/8)) (k : ℋ ℤ)
    {q : ℋ Coil} {e : Tick} {u : ℋ (Harp j)}
    (hs : Coil.Starts (v.hub i b) q e (v.tip u i))
    (hu : Tip.OK (v.hub i b) K e (v.tip u i))
    (t : Tone) (ht : t.tick = e) :
    Ev (∀ x ∈ v.iris i k, ∀ l,
      coef t (q.labA (v.hub i b) (j.echo k 0) l) x =
        v.strum u i t.k (j.echo (-k) x) l) := /-impl-/ by
  have hw := eventually_all.mpr (fun l => hs.wave l t ht)
  have hv' : (v.hub i b).b < j.w := hb.2.trans (by linarith only [hv.pos])
  have hT := (hu.good t ht).support _ hv'
  evt [hw, hT]
  intro x hx l
  let y := v.into i k x
  have hy : y ∈ (v.hub i b).punct := hx.1
  obtain ⟨B, hl⟩ := hv.iris_label hg i k hx b
  have he := hv.strum_liftTip u i t.k b B y hy (labels_mono (by linarith only [hv.pos]) hl)
  rw [hv.room_lab hg i k hx.1.1] at he
  have hz {B' : Branch} := hv.lift_zero hg i (B' := B') hy
    (labels_mono (by linarith only [hv.pos]) hl) hT
  change (radius y)⁻¹ • coef t (q.amp .outer l) y = _
  rw [hw _ _ hy, inv_smul_eq_iff₀ (show radius y ≠ 0 from hy.2.ne'), ← Pi.smul_apply, he]
  cases B
  · rw [hz (B' := .outgoing) (by decide), Branch.sgn, neg_neg, one_smul,
      Pi.zero_apply, sub_zero]
  · rw [hz (B' := .incoming) (by decide), Branch.sgn, neg_one_smul,
      Pi.zero_apply, zero_sub, Pi.neg_apply]

/-!
### Reading node outer fields off axis

Regularity of the phase and amplitude after blending branches, undoing the
radial weights, and returning to aligned coordinates. Smoothness off axis;
symbol bounds away from axis. Used both for the recurrence in reference
coordinates (`Sides`) and for wide evaluation including echoes (`WideAPI`).

The two lemmas are in fact the same calculation; get `room_fields` from
`room_symbols` with constant sequences.
-/

open Gauge
variable {i}

theorem room_symbols (G : Gauge) (q : ℋ Coil) (t : ℋ Tone)
    {n : ℋ ℤ} {x : ℋ Pt} {d : ℝ} (hd : 0 < d)
    (hx : Ev (x ∈ v.roomFull i n ∧ d ≤ rad (v.into i n x)))
    (hf : ∀ l, G.Sym ⊤ (coef t (q (.front .outer l))) (v.into i n x) 1 1) :
    G.Sym ⊤ (fun y => (coef t (q.labΦ (v.hub i 0) (j.echo n 0) none) y).re) x 1 1 ∧
    G.Sym ⊤ (fun y l => coef t (q.labA (v.hub i 0) (j.echo n 0) l) y) x 1 1 := /-impl-/ by
  let z : ℋ Pt := v.into i n x
  have hp : G.Safe {y | 0 < rad y} z :=
    (Safe.of_compact
      ((diamond_compact _ _).inter_right (isClosed_le continuous_const continuous_rad))
      (hx.mono fun h => ⟨hv.gem hg i n h.1, h.2⟩)).mono (fun _ h => hd.trans_le h.2)
  have yr : G.Sym ⊤ rad z 1 1 := hp.sym fun _ hy => cat_rad hy
  have yi : G.Sym ⊤ (fun y => (rad y)⁻¹) z 1 1 :=
    hp.sym fun _ hy => (cat_rad hy).inv (ne_of_gt hy)
  have sel : G.Sym ⊤ (Face.outer.cut (v.hub i 0)) z 1 1 :=
    hp.sym fun _ hy => cat_selector hy
  have mix : G.Sym ⊤ (coef t (q.mix (v.hub i 0) .outer)) z 1 1 := by
    have m := (sel.smul (hf (.chi .incoming))).add
      (((Sym.fixed (1 : ℝ)).sub sel).smul (hf (.chi .outgoing)))
    simp only [one_mul] at m
    exact m.congr (Ev.all (Eventually.of_forall (Coil.coef_mix _ _ _ _)))
  have tm : G.Sym ⊤ (fun y => if t = 0 then (y 0 : ℂ) else 0) z 1 1 := by
    have idz : G.Sym ⊤ id z 1 1 := hp.sym fun _ _ => contDiffAt_id
    by_cases e : Ev (t = 0)
    · exact ((idz.apply 0).clm Complex.ofRealCLM).congr (e.mono fun h =>
        Eventually.of_forall fun _ => ite_eq_left h)
    · exact Sym.zero.congr ((Ev.not_iff.mpr e).mono fun h =>
        Eventually.of_forall fun _ => ite_eq_right h)
  have inv : G.Sym ⊤ (v.into i n) x 1 1 :=
    (hv.into_est hg i n x (hx.mono (·.1))).of_ordinary
  constructor
  · have h := yr.smul mix
    simp only [one_mul] at h
    exact ((tm.add h).comp (f := v.into i n) (x := x) inv.drift.fits_one).clm Complex.reCLM
  · refine Sym.pi fun l => ?_
    have h := yi.smul (hf (.amp l))
    simp only [one_mul] at h
    exact h.comp (f := v.into i n) (x := x) inv.drift.fits_one

theorem room_fields (q : Coil) (t : Tone) {n : ℤ} {x : Pt} (hx : x ∈ v.roomP i n)
    (hf : ∀ l, CAt ⊤ (coef t (q (.front .outer l))) (v.into i n x)) :
    CAt ⊤ (fun y => (coef t (q.labΦ (v.hub i 0) (j.echo n 0) none) y).re) x ∧
    CAt ⊤ (fun y l => coef t (q.labA (v.hub i 0) (j.echo n 0) l) y) x := /-impl-/ by
  have s := hv.room_symbols hg ordinary q t (x := x) (n := n) hx.2 (Ev.all ⟨hx.1, le_rfl⟩)
    (fun l => (Safe.const (Set.mem_singleton _)).sym (by rintro _ rfl; exact hf l))
  exact ⟨contDiffAt_infty.mpr fun k => Ev.const_iff.mp (s.1.uc k le_top),
    contDiffAt_infty.mpr fun k => Ev.const_iff.mp (s.2.uc k le_top)⟩

end Sound
end Job.Venue

namespace World

variable {v : j.Venue} {K : Scale} {b : ℝ} {e : Tick} {u : ℋ (Harp j)} {r : ℋ Target}
variable {w : ℋ (World j)}
variable (hg : Ground j) (hv : v.Sound) (hb : b ∈ Ico 0 (j.w/8))
include hg hv hb

variable (i : j.Id) (n : ℋ ℤ)

/-! ### In a solution

Lab fields in actual echo coordinates. Strum and beam phase are
compared with echo pulled back.
-/

theorem Opening.lead_corner (ho : Opening v K b e u w)
    (t : Tone) (ht : t.tick = e) :
    Ev (∀ x ∈ v.iris i n, ∀ l,
      coef t ((w.coil i n).labA (v.hub i b) (j.echo n 0) l) x =
        v.strum u i t.k (j.echo (-n) x) l) := /-impl-/
  hv.lab_lead hg i hb n (ho.starts i n) (ho.tip i) t ht

theorem Runs.base_corner {z : Tick} (hr : Runs v K b e u r w z) :
    Ev (EqOn (coef 0 ((w.coil i n).labΦ (v.hub i b) (j.echo n 0) none))
      (fun x => ((j.beam i).phase (j.echo (-n) x) : ℂ))
      (v.iris i n)) := /-impl-/
  hv.iris_base hg i hb n (w.coil i n) ((hr.works i n).outer 0 (Tick.zero_le z))

theorem Runs.lab_wave {z : Tick} (hr : Runs v K b e u r w z)
    (t : Tone) (ht : t.tick ≤ z) (l : IdS) :
    Ev (EqOn (coef t (((w.coil i n).labPen (v.hub i b) (j.echo n 0) none).wave l))
      0 (v.roomP i n)) := /-impl-/ by
  have hc := hr.works i n
  have hw : Ev (Vanishes (v.hub i b).punct ((w.coil i n).outerWave (v.hub i b) l) t) := by
    by_cases ht' : t.k = 0
    · exact hc.mean _ ht t rfl ht' l
    · exact (hc.outer t ht).fast l ht'
  have hs := hc.outerSmooth (z := z) fun _ => id
  evt [hw, hs]
  intro x hx
  have eq := hv.wave_eq hg i n (hv.hub_of hg i hb) _ hs t ht l hx
  exact (smul_eq_zero.mp (eq.symm.trans (hw _ hx))).resolve_left (pow_ne_zero _ hx.2.ne')

theorem Runs.lab_eik {z : Tick} (hr : Runs v K b e u r w z)
    (t : Tone) (ht : t.tick ≤ z) :
    Ev (EqOn (coef t ((w.coil i n).labPen (v.hub i b) (j.echo n 0) none).eik)
      0 (v.iris i n)) := /-impl-/
  hv.lab_eik hg i hb n (w.coil i n) ((hr.works i n).outerSmooth fun _ => id)
    t ht ((hr.works i n).outer t ht)

end World

end
end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Focus
