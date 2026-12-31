module
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.Beam.CovStateMarch
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcXLemmas
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcDominance

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.Parametrix.HalfOutput

/-!
# Right-parametrix identity per chunk

[V] D1.
`Bill.draw_leads` is the heart of it: `draw` of the local half-wave solution `half`
has principal `claim`. `Bill.localLR` gives the resulting price estimate, already
combining both branches.

Sketching the jets, we split off the homogeneous propagating terms (see `sound`,
`melody`). The rest contribute at principal order via a simple root secant formula,
so that the identity `via_right` applies.
-/

@[expose] public section
noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.Parametrix

set_option autoImplicit false

open scoped Dominance

open Beam Beam.Path Roll Semi Tay.Component
open Torus hiding Slow D
open Filter Topology
open scoped Accelerate ComplexConjugate

local notation "ii" => (Deck.spiral)
set_option synthInstance.maxSize 512 -- nested Pi spaces

attribute [local instance] Run.curr
open Gauge
open Stat
local notation "I" => (Complex.I)

-- Avoid unfolding the concrete slots (performance).

attribute [local irreducible] Beam.box

/-! ### Algebraic recurrence -/

section
variable [Trial] (j : Chunk) (g : Met) (p : Stage) (l : Column)

def note (w : List D) : Mat 4 :=
  ∑ i, via j g p l i • topRow j g w (p.1, p.2.tail) i

/-- Principal symbol recursion for `melody`; `note` is the symbol for `heard`. -/
def counterpoint : List D → Mat 4
  | [] => direct j g p l
  | a :: w => inkFreq p a • counterpoint w + pencil a p.1 0 • note j g p l w

lemma counter_zero (h : address j p = 0) :
    counterpoint j g p l = 0 := by
  obtain ⟨-, hd, hv, -⟩ := script_zero g h
  funext w
  induction w <;> simp [counterpoint, note, *]

lemma note_root (w : List D) :
    note j g p l w =
      traceRay (rootP g (torCell p.1, p.2.tail))
        (∑ i, via j g p l i • (deck j g).B (torCell p.1, p.2.tail) i) w := by
  rw [note, traceRay, Finset.smul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [topRow, P0_eq, frontJet, Pi.smul_apply, smul_comm]
  rfl

lemma hue_congr (z : X 4) {u v : List D → Mat 4}
    (h : ∀ w, w.length = 2 → u w = v w) :
    hue g z u = hue g z v := by
  apply Finset.sum_congr rfl
  intro j _
  split
  · rw [h _ ‹_›]
  rfl

/-- Thus second-jet principal is given by the direct path and the secant. -/
lemma counter_hue :
    let z := torCell p.1
    let ξ := covector z p.2
    let e := g (pun z)
    let B := ∑ i, via j g p l i • (deck j g).B (z, p.2.tail) i
    Temporal e → margin 4 p.1 = 1 →
    hue g p.1 (counterpoint j g p l) =
      ℓ g z ξ (direct j g p l) + ((u z)^2 * c⁻¹) • secant e ξ B := by
  intro z ξ e B ht hm
  let τ := axis (X 4) 0
  calc
    _ = hue g p.1
        (traceRay ξ (direct j g p l) +
          c⁻¹ • (traceRay (root e ξ + τ) B - traceRay (root e ξ) B +
            (gap e ξ - 1) • traceRay τ B)) := by
      refine hue_congr g _ fun w hw => ?_
      obtain ⟨a, b, rfl⟩ := List.length_eq_two.mp hw
      have hp (a : D) : pencil a p.1 0 = c⁻¹ * τ a := by
        change (margin 4 p.1 • dir a _ : X 4) 0 = _
        rw [hm, one_smul]
        cases a using Fin.cases <;> simp [τ, dir, Ne.symm (Fin.succ_ne_zero _)]
      simp only [counterpoint, note_root, hp, inkFreq_eq, hm, one_smul, ← root_covector,
        Pi.add_apply, Pi.smul_apply, Pi.sub_apply, traceRay, List.map,
        List.prod_cons, List.prod_nil]
      have hx (a : D) : ξ a = root e ξ a + gap e ξ * τ a :=
        congrFun (root_gap _ _).symm a
      dsimp only [ξ, e, B, z] at hx ⊢
      rw [hx a, hx b]
      module
    _ = _ := by
      simp only [(hue_linear g _).map_add, (hue_linear g _).map_sub, (hue_linear g _).map_smul,
        hue_freq (fun _ => ht), hm, one_smul, ℓ, secant]
      module

end

lemma counter_claim [Run] {g : ℋ Met} (hg : Climate g) (j) :
    Ev (∀ p l, hue g p.1 (counterpoint j g p l) = claim j g p • unit l) := by
  apply Ev.forall_iff.mpr
  intro p
  by_cases hp : Ev (address j p ≠ 0)
  · evt [address_region j hp, hg.temporal, zone_region 4, via_right hg j hp]
      with hr ht hm hv
    intro l
    rw [counter_hue j g p l (ht _ hr.large.ne).1 (hm _ hr), hv]
  · evt [Ev.not_iff.mpr hp] with hp
    simp only [not_not] at hp
    intro l
    rw [counter_zero j g p l hp, (script_zero g hp).1, (hue_linear _ _).map_zero, zero_smul]

/-! ### Defective row -/

section
variable [Trial] (j : Chunk) (g : Met) (ε : ℝ)

def cracked (i : Slot (size ε)) (z : X 4) : CX :=
  work j z • zone 4 z • defect ε g g (spool j g ε) i z

/-- Defect of homogeneous propagation, with time cutoff on working times and
the `zone 4` mask from `tint`. Tiled and remodulated. -/
def flaws (i : Slot (size ε)) (z : X 4) : CX :=
  phase i z • tile (cracked j g ε i) z

lemma cracked_zone (i : Slot (size ε)) :
    tsupport (cracked j g ε i) ⊆ tsupport (zone 4) :=
  (tsupport_smul_subset_right _ _).trans (tsupport_smul_subset_left _ _)

end

section
variable [Run]

namespace Bill
variable {p : ℝ} {ε : ℋ ℝ} {g : ℋ Met} (h : Bill p ε g) (j : Chunk)
include h

lemma cracked_air (i : ℋ (Slot (size ε))) (z : ℋ (X 4)) :
    Air z (ε^2) (cracked j g ε i) := by
  by_cases hu : Ev (z ∈ tsupport (cracked j g ε i))
  swap
  · exact Sym.zero.congr ((Ev.not_iff.mpr hu).mono fun hx =>
      notMem_tsupport_iff_eventuallyEq.mp hx)
  have hl : Ev (Large z) := by
    evt [zone_spec 4, hu] with hz hu
    exact hz.2.1 _ (cracked_zone _ _ _ _ hu)
  have hw : Ev (Roll.q (z 0) ∈ j.working) :=
    hu.mono fun hu => work_tsu j (tsupport_smul_subset_left _ _ hu)
  simpa only [one_mul] using! Sym.smul (work_f j (large_soft hl))
    ((zone_sym 4 z).smul (clean h.wl h.climate j i z hw))

lemma flaws_voice : Voiced N (flaws j g ε) (-2*p) := by
  refine voiced_of (show N.Bd (-2*p) (ε^2) by dominance only [h.wl.mag]) ?_ ?_
  · evt []
    intro i x k
    simp only [flaws, phase_per _ x k, tile_per _ x k]
  intro i z
  simp only [flaws, smul_smul, phase, conj_wave, wave_neg_mul, one_smul]
  refine sym_tile ?_ (h.cracked_air j i _)
  evt [zone_spec 4] with hz
  exact fun z ht => (hz.2.1 _ (cracked_zone _ _ _ _ ht)).norm_le.trans_lt room_lt

lemma flaws_at : Ev (∀ x i, flaws j g ε i x =
    work j (torCell x) • tint ε g x (fun w => part j g ε w i x)) := by
  evt [h.wl.pos] with he
  intro x i
  rw [flaws, ← per_cell (phase_per i)]
  change _ • work j (torCell x) • zone 4 (torCell x) • defect _ _ _ _ _ _ = _
  rw [smul_comm, smul_comm (phase i _)]
  simp only [defect, phase, conj_wave, smul_smul (wave _ _), wave_mul_neg, one_smul]
  exact congrArg (work j (torCell x) • ·)
    (tint_stroke x he.ne' g (fun w => (spool j g ε).stamp ε w i (torCell x))).symm

end Bill
end

/-! ### Some preliminaries -/

section
variable {M : ℕ} {v : Track M}

lemma track_per (hv : CPer (chorus v)) :
    Per (fun z : X 4 => v (z 0)) := by
  intro z n
  rw [← listen_chorus v hv]
  funext i
  simp only [listen_eq M hv, cons_step, hv.2 _ _]

lemma cast_per (hv : CPer (chorus v))
    {b : Slot M → Stereo} (hb : ∀ i, Per (b i)) :
    Per (castRow b v) := by
  intro z n
  simp only [castRow_run, track_per hv z n, hb _ z n]

end

/-! ### Playing

* `recording`: forcing in the state equation
* `playing`: evolved state
* `sound`: homogeneous jets, i.e., cast against stamps
* `heard`: similar cast using just the forcing, entering when adding a letter to `sound`
-/

section
variable [Trial] (j : Chunk) (g : Met) (ε : ℝ) (f : Stereo)

def sound (w : List D) := castRow (part j g ε w) (playing j g ε f)
def heard (w : List D) := castRow (part j g ε w) (recording j g ε f)

structure Nice : Prop where
  cp : CPer (forward j g ε f)
  gen : Continuous (rotor j g ε)
  rec_cont : Continuous (recording j g ε f)
  record : CPer (chorus (recording j g ε f))
  play : CPer (chorus (playing j g ε f))

variable {j g ε f}

/-- No state output where the work mask isn't one: no forcing has intervened
between launch and such a time. -/
lemma played_out (h : Nice j g ε f) {z : X 4}
    (ht : |z 0| ≤ 2.8) (hw : work j z ≠ 1) :
    playing j g ε f (z 0) = 0 := by
  refine march_unique (f := recording j g ε f) h.gen h.rec_cont (launch j) 0 rfl ht ?_
  intro t hseg
  have he : recording j g ε f t = 0 := by
    refine listen_slice_zero h.cp ?_ ?_
    · exact abs_le.mpr ((Set.ordConnected_Icc.uIcc_subset
        (abs_le.mp ((launch_abs j).trans (by norm_num))) (abs_le.mp ht)) hseg)
    intro x hx he
    apply matrixOp_zero
    intro ζ a
    have hv : address j (x, ζ) = 0 := by
      by_contra hn
      have := paper_over (address_mem hn).1
      simp only [torCell_eq hx, he] at this
      exact off_work hw hseg this
    funext i
    simp [(script_zero g hv).2.2.1]
  rw [he, Pi.zero_apply, ← actC_apply, map_zero, add_zero]
  exact hasDerivAt_const t 0

end

namespace Bill
section
variable [Run] {p : ℝ} {ε : ℋ ℝ} {g : ℋ Met} (h : Bill p ε g) (j : Chunk)
include h

/-- When measuring defect after casting, we can insert the work mask. -/
lemma tint_sound :
    Ev (∀ f, Nice j g ε f → ∀ x,
      tint ε g x (fun w => sound j g ε f w x) =
        castRow (flaws j g ε) (playing j g ε f) x) := by
  evt [margin_large 4, h.flaws_at j, h.mute j 4 (by decide)] with hz hat hv
  intro f hf x
  rw [show (fun w => sound j g ε f w x) =
      ∑ i, playing j g ε f (x 0) i • (fun w => part j g ε w i x) from
      funext fun _ => by rw [sound, castRow_run, Finset.sum_apply]; rfl,
    (tint_linear ..).map_sum, castRow_run]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [(tint_linear ..).map_smul, hat]
  by_cases hm : margin 4 x ≠ 1
  · have he : (fun w => part j g ε w i x) = 0 := funext fun w => hv x hm w i
    rw [he, (tint_linear ..).map_zero, smul_zero, smul_zero, smul_zero]
  by_cases hw : work j (torCell x) = 1
  · rw [hw, one_smul]
  rw [← per_cell (track_per hf.play) x, played_out hf _ hw,
    Pi.zero_apply, zero_smul, zero_smul]
  exact (hz _ (not_not.mp hm)).time.trans (by norm_num)

end
end Bill

/-! ### Mark action -/

lemma cast_part_near [Trial] (j g ε w t) {z : X 4} (hz : ‖z‖ < Real.pi) :
    castRow (part j g ε w) t =ᶠ[𝓝 z]
      (-I)^w.length • castRow ((spool j g ε).stamp ε w) t := by
  filter_upwards [continuous_norm.continuousAt.eventually (gt_mem_nhds hz)] with y hy
  rw [Pi.smul_apply, castRow_run, castRow_run, Finset.smul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [part, tile_eq _ (mem_cube_of_lt hy), runInk, smul_comm]

namespace Bill
variable [Run] {p : ℝ} {ε : ℋ ℝ} {g : ℋ Met} (h : Bill p ε g) (j : Chunk)
include h

attribute [local instance] slot_nonempty

lemma stamp_c (w : List D) :
    Ev (∀ z (i : Slot (size ε)), CAt 1 ((spool j g ε).stamp ε w i) z) := by
  apply Ev.forall_iff.mpr; intro z
  apply Ev.forall_dep.mpr; intro i
  have hp := h.press j
  evt [((hp.expansion (z := z) w i).whole hp.tempo).uc 1 le_top] with hs
  rw [signal_stamp]
  simp only [Nat.cast_one] at hs
  refine ContDiffAt.smul (show CAt 1 (ph w.length i) z from ?_) hs
  unfold ph phase wave X.tail dotProduct
  apply ContDiff.contDiffAt
  simp only [← Complex.ofRealCLM_apply]
  fun_prop

/-- Extra contribution to the signed jet from the forcing: key identity
to handle inhomogeneous propagation. -/
lemma mark_sound (a : D) (w : List D) :
    Ev (∀ f, Nice j g ε f → ∀ x,
      mark ε a w.length (sound j g ε f w) x =
        sound j g ε f (a::w) x +
        ii ε • pencil a x 0 • heard j g ε f w x) := by
  have hcont : Ev (Continuous (margin 4)) := by
    simp only [continuous_iff_continuousAt, Ev.forall_iff]
    exact fun x => (((ribbon_margin 4).calm x).uc 0 le_top).mono fun h => h.continuousAt
  evt [h.stamp_c j w, h.mute j 4 (by decide), margin_large 4, hcont] with hc hv hl hcont
  intro f hf x
  by_cases hm : margin 4 x ≠ 1
  · -- Locally all casts are zero.
    have he v t : castRow (part j g ε v) t =ᶠ[𝓝 x] 0 := by
      filter_upwards [hcont.continuousAt.eventually (eventually_ne_nhds hm)] with y hy
      rw [castRow_run, Pi.zero_apply]
      exact Finset.sum_eq_zero fun i _ => by rw [hv y hy, smul_zero]
    simp [sound, heard, mark, (he _ _).fderiv_eq, (he _ _).eq_of_nhds]
  -- Reduce to the cell, now strictly inside and in the useful time interval.
  have hp v : Per (sound j g ε f v) := cast_per hf.play (fun _ => tile_per _)
  have hk : Per (heard j g ε f w) := cast_per hf.record (fun _ => tile_per _)
  rw [← per_cell (mark_per (hp w) _ _ _) x, ← per_cell (hp _) x,
    ← per_cell hk x, ← per_cell (show Per (pencil a) from tile_per _) x]
  set z := torCell x
  have hz : z ∈ Torus.cube 4 := torCell_cube x
  have hb := hl x (not_not.mp hm)
  have ht : |z 0| < 2.8 := hb.time.trans_lt (by norm_num)
  have hm : zone 4 z = 1 := not_not.mp hm
  let R (v) := (spool j g ε).stamp (M := size ε) ε v
  let t := playing j g ε f
  let r := recording j g ε f
  have he v t := cast_part_near j g ε v t (hb.norm_le.trans_lt room_lt)
  -- The homogeneous step contributes sound of order one higher;
  -- the forcing step contributes heard.
  have hd : ink ε a w.length (castRow (R w) t) z =
      castRow (R (a :: w)) t z + (ε * dir a z 0) • castRow (R w) r z :=
    ink_EV ε a w.length (hc z) (march_deriv hf.gen (launch j) hf.rec_cont ht)
  rw [sound, sound, heard, mark_ink hz hm (he w t), hd, (he _ t).eq_of_nhds, (he w r).eq_of_nhds]
  rw [pencil, stageMask, tile_eq _ hz, hm, one_smul, Deck.spiral, mul_smul (-I), as_complex]
  simp only [List.length_cons, pow_succ, Pi.smul_apply]
  module

end Bill

/-! ### Homogeneous subtraction -/

/-- Jet of the solution minus the homogeneous jet. -/
def melody [Trial] (j : Chunk) (g : Met) (ε : ℝ) (f : Stereo) (w : List D) :=
  sketch ε (half j g ε f) w - (ii ε)⁻¹ • sound j g ε f w

lemma sketch_decomp [Trial] (j g ε f w) :
    sketch ε (half j g ε f) w =
      melody j g ε f w + (ii ε)⁻¹ • sound j g ε f w :=
  (sub_add_cancel ..).symm

lemma mark_combo [Trial] {f g : Stereo} (hf : Differentiable ℝ f) (hg : Differentiable ℝ g)
    (t : ℂ) (ε a n x) :
    mark ε a n (f+t • g) x = mark ε a n f x + t • mark ε a n g x := by
  simp only [mark, fderiv_add (hf x) ((hg x).const_smul t), fderiv_const_smul_field,
    add_apply, smul_apply, Pi.add_apply, Pi.smul_apply]
  module

namespace Bill
variable [Run] {p : ℝ} {ε : ℋ ℝ} {g : ℋ Met} (h : Bill p ε g) (j : Chunk)
  {s : Studio} {m : Mode} (hm : m ≠ .sup)
  {e : ℝ} {r : Screen s ε p m e Column}
  {f : ℋ (s.Fields CX)} (hf : Leads r f (fun _ l => promote (unit l)))
include h hf

lemma send_leads :
    Leads r (fun t i k => forward j g ε (f t i k)) (fun z l => amp (via j g z l)) :=
  matrixOp_basic (forward_film h.climate j) hf

include hm

lemma record_price :
    SPrice N p m e (fun t i k => recording j g ε (f t i k)) :=
  h.ear hm (h.send_leads j hf).price

lemma played_price :
    SPrice N p m e (fun t i k => playing j g ε (f t i k)) :=
  h.march_price j hm (h.record_price j hm hf)

lemma nice :
    Ev (∀ t i k, Nice j g ε (f t i k)) := by
  have hr := h.record_price j hm hf
  evt [(h.send_leads j hf).price.tone.cper, (h.powered j).uc 0, hr.to_cont, hr.tone.cper,
    (h.played_price j hm hf).tone.cper] with h₁ h₂ h₃ h₄ h₅
  exact fun t i k => ⟨h₁ .., h₂.continuous, h₃ .., h₄ .., h₅ ..⟩

lemma sound_price (w) :
    PriceT N 0 p m e (fun t i k => sound j g ε (f t i k) w) := by
  simpa only [add_zero] using! (h.played_price j hm hf).castRow h.wl.exponent (size_bd h.wl)
    hm (h.part_voice j w) (.inl rfl)

lemma heard_leads (w) :
    Leads r (fun t i k => heard j g ε (f t i k) w) (fun z l => promote (note j g z l w)) := by
  refine ((h.top_spatial j w).leads_approx hm (h.send_leads j hf) _ (h.part_error j w)).congr
    (Ev.all rfl) ?_
  evt []
  simp only [note, amp_eq, as_complex, map_sum, map_smul]

lemma melody_leads (w) :
    Leads r (fun t i k => melody j g ε (f t i k) w)
      (fun z l => promote (counterpoint j g z l w)) := by
  induction w with
  | nil =>
    have hv := matrixOp_basic (jump_film h.climate j) hf
    refine hv.congr ?_ (Ev.all rfl)
    evt []
    simp only [melody, sketch, sound, part_nil, half_eq, add_sub_cancel_right]
    rfl
  | cons a w ih =>
    refine ((leads_mark ih a w.length).add (leads_mul_real
      ((ribbon_pencil a).clm (.proj 0)) (h.heard_leads j hm hf w))).congr ?_ ?_
    · evt [h.mark_sound j a w, h.nice j hm hf, price_diff ih.price,
        price_diff (h.sound_price j hm hf w), (spiral_mag h.wl).2.ne_zero] with hr hn hi hs he
      funext t i k x
      conv_rhs => rw [melody]
      rw [sketch, sketch_decomp, Pi.sub_apply,
        mark_combo (hi t i k) (hs t i k), hr _ (hn t i k), smul_add,
        inv_smul_smul₀ he, Pi.smul_apply, add_comm ((ii ε)⁻¹ • _),
        ← add_assoc, add_sub_cancel_right]
      rfl
    · evt []
      simp only [counterpoint, map_add, map_smul]
      rfl

lemma draw_leads :
    Leads r (fun t i k => draw g ε (half j g ε (f t i k)))
      (fun z l => promote (claim j g z • unit l)) := by
  have hv := leads_tint (b := fun z l => counterpoint j g z l)
    (h.melody_leads j hm hf) h.climate
  have hu := priceTwist ((h.played_price j hm hf).castRow h.wl.exponent (size_bd h.wl)
    hm (h.flaws_voice j) (.inl rfl)) (show N.Bd p ((ii ε)⁻¹) by dominance only [spiral_mag h.wl])
  rw [show p+(e+ -2*p) = e-p by ring] at hu
  refine (hv.add (Leads.at_zero.mpr hu)).congr ?_ ?_
  · evt [h.tint_sound j, h.nice j hm hf] with ht hn
    funext t i k x
    rw [← ht _ (hn t i k), ← (tint_linear ..).map_smul, ← (tint_linear ..).map_add, draw]
    congr 1
    funext w
    rw [sketch_decomp]
    rfl
  · evt [counter_claim h.climate j] with hc
    simp only [add_zero, hc]
    rfl

end Bill

/-! ### Recombining future and past -/

def blob (ε : ℝ) :=
  Semi.op ε (spanBox ε) (fun p => (domeRing p.2 : ℂ))

def leaf (ε : ℝ) (f : Met) : Met :=
  fun x a b => (blob ε (fun y => f y a b) x).re

section
variable [Trial]

/-- Reconstruction goal in this chunk: paper weight times filter on the given shell. -/
def ideal (ε : ℝ) (j : Chunk) (f : Met) : Met :=
  fun x => tile (paper j) x • leaf ε f x

/-- Promise of the half-wave solution: applying `draw` to it will give this
operator up to errors. -/
def promise (ε : ℝ) (j : Chunk) (g : Met) (f : Stereo) : Stereo :=
  fun x a b => Semi.op ε (spanBox ε) (fun p => (claim j g p : ℂ)) (fun y => f y a b) x

omit [Trial] in
lemma plane_re_neg {f : X 4 → ℝ} (hf : Continuous f) (k : Z 4) (x) :
    (plane (-k) (Semi.note (-k) (fun y => f y)) x).re =
      (plane k (Semi.note k (fun y => f y)) x).re := by
  have he := congrFun (fc_conj (fun y => f y)) (-k)
  simp only [Complex.conj_ofReal, conjD, neg_neg] at he
  have hc : Continuous (fun y => (f y : ℂ)) := by fun_prop
  rw [note_eq _ hc, note_eq _ hc,
    he, plane, plane, lat_neg, ← conj_wave, ← map_mul]
  rfl

omit [Trial] in
lemma pair_box (ε : ℝ) (f : Z 4 → ℝ) :
    2 * ∑ k ∈ spanBox ε, f k = ∑ k ∈ spanBox ε, (f k + f (-k)) := by
  have h : ∀ k ∈ spanBox ε, -k ∈ spanBox ε := by simp [spanBox, grid_mem, lat_neg]
  rw [two_mul, Finset.sum_add_distrib]
  congr 1
  symm
  exact Finset.sum_nbij' _ _ h h (by simp) (by simp) (by simp)

lemma promise_twice (ε j g) {f : Met} (hf : Continuous f) :
    twice (promise ε j g (stereo f)) = ideal ε j f := by
  funext x a b
  let r (y) := f y a b
  change 2 * (Semi.op ε (spanBox ε) (fun p => (claim j g p : ℂ)) (fun y => r y) x).re =
    paper j (torCell x) * (blob ε (fun y => r y) x).re
  have hc : Continuous r := (continuous_apply _).comp ((continuous_apply _).comp hf)
  simp only [blob, op_apply, smul_eq_mul, Complex.re_sum, Complex.mul_re, Complex.ofReal_re,
    Complex.ofReal_im, mul_zero, sub_zero]
  rw [pair_box, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [plane_re_neg hc, ← mul_add, lat_neg, smul_neg, claim_pair, address, mul_left_comm]

end

namespace Bill
variable [Run] {p : ℝ} {ε : ℋ ℝ} {g : ℋ Met} (h : Bill p ε g) (j : Chunk)
include h

lemma half_frame :
    Ev (∀ f, frameIn 1 (half j g ε f) = half j g ε f) := by
  evt [zone_spec 1, h.mute j 1 (by decide), hub_region] with hz hr ht
  intro f
  funext x
  rw [frameIn]
  by_cases hm : margin 1 x = 1
  · rw [hm, one_smul]
  have hd (ζ) : direct j g (x, ζ) = 0 := by
    refine (script_zero g ?_).2.1
    by_contra ha
    have hu := paper_hub _ (subset_tsupport _ (address_mem ha).1)
    exact hm ((hz.2.2.1 _ (ht _ hu)).self_of_nhds)
  have hi (i) : departure j g ε i x = 0 := by rw [← part_nil, hr x hm]
  have he : jump j g ε f x = 0 := matrixOp_zero _ (fun ζ a => by rw [hd]; rfl) _
  simp only [half_eq, castRow_run, Pi.add_apply, he, Pi.smul_apply, hi, smul_zero,
    Finset.sum_const_zero, add_zero]

variable {s : Studio} {m : Mode} {e : ℝ} {r : Screen s ε p m e Column}

lemma promise_leads {f : ℋ (s.Fields CX)}
    (hf : Leads r f (fun _ l => promote (unit l))) :
    Leads r (fun t i k => promise ε j g (f t i k))
      (fun z l => promote (claim j g z • unit l)) := by
  have hc := (films h.climate j).1.clm Complex.ofRealCLM
  refine Leads.pi fun a => Leads.pi fun b =>
    (((hf.apply a).apply b).read (op_principal r.wl.soft hc.slow
      (hc.boxed r.wl).wrapped)).congr (Ev.all rfl) ?_
  evt []
  funext z l
  rw [map_smul, smul_eq_mul, mul_comm, Complex.ofRealCLM_apply]
  rfl

/-- Single-shell LR identity, after summing over both branches. -/
lemma localLR (hm : m ≠ .sup) {f : ℋ (s.Fields (Mat 4))}
    (hf : PriceT N 0 p m e f) :
    PriceT N 0 p m (e-p) (fun t i k =>
      deposit g ε (half j g ε (stereo (f t i k))) - ideal ε j (f t i k)) := by
  obtain ⟨r, hv⟩ := leads_basic (f := fun t i k => stereo (f t i k)) h.wl (hf.clm promote)
  have hx := (h.draw_leads j hm hv).sub (h.promise_leads j hv)
  simp only [sub_self] at hx
  refine ((Leads.at_zero.mp hx).clm double).congr ?_
  evt [h.half_frame j, hf.tone.cper] with hm hc
  funext t i k x
  rw [map_sub, deposit, hm, ← promise_twice ε j g (hc ..).1]
  rfl

end Bill

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.Parametrix
