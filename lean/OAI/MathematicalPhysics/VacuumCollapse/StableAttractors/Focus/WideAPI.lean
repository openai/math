module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Focus.Wide
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Focus.Oculus
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Accelerate -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcBoundary -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Scale.CalcLog -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcPD -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcSymAlgebra -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SecondAxisAPI -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Focus.SecondConicVoiceAPI -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Corner.Eval -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Corner.Interface -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Focus.Job.SecondFlightAPI -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Focus.BookAPI -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Focus.Health -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Focus.Job.NearVertices -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Focus.PencilPoly -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Focus.ScrollEst -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SecondTubeAPI -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SecondVenueAPI -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Cyl.SixthCoordsAPI

-- internal

/-!
# Splicing on the overlap — API

`Atlas.display`: exact gluing for a world (formal focused solution).
In the language of `Wide`.
No residual estimates yet. Highlights:

* Geometry (`Geo`): in a room (doubled box), away from limiting
  vertices, we have either a positive standard lower bound for
  radius, or a time gap from the duty zone (`apart`). This uses
  compactness in a fixed diamond, after the echo translation. In
  the presence of a gap a clock estimate rules out beam activity.
* Splice algebra, internal (pointwise in a sequence). `Wrap`:
  finite sheets, synchronization and smoothness. In a room,
  off-axis, the wide amplitudes equal the corner ones (outer face,
  radius factor undone); the phase does too around the beam. Also
  check evaluation preserves primal, past and echo identities.
* `Stage`: exact agreement methods for both splices. In the
  time-gap region both metrics reduce to the regular metric,
  and under the radius bound the outer formula applies with no
  singular part and amplitudes vanish wherever phases might disagree.
  We also get coefficient estimates including all hyper-tones.
* Around lit points, thick sets on which formal equations hold,
  up to each standard tick. Use locality of the pencil via a
  PolyRel of coefficient agreement on an open set.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Focus

set_option autoImplicit false

noncomputable section

open Veil ER
open Corner hiding Pt
open Rows Set Filter Topology

variable {c : Source.Config} {j : Job c} {v : j.Venue}

-- begin internal

open scoped Accelerate

-- end internal

/-! ### Rooms and the literal exterior region -/
namespace Job.Venue

-- begin internal

/-- Space to use the literal exterior formula in a germ. -/
def clear (v : j.Venue) : Set Pt := interior (j.boxes v.half)ᶜ

lemma clear_nhds {x : Pt} (hx : x ∈ v.clear) : ∀ᶠ y in 𝓝 x, y ∉ j.boxes v.half :=
  mem_interior_iff_mem_nhds.mp hx

-- end internal

namespace Sound
set_option linter.unusedSectionVars false -- uniform geometry hypotheses

variable (hg : Ground j) (hv : v.Sound)
include hg hv

public theorem open_room (i : j.Id) (n : ℤ) : IsOpen (v.wideRoom i n) := /-impl-/
  (hv.spot_open le_rfl i).preimage <| continuous_iff_continuousAt.mpr
    fun p => (j.echo_reg (-n) p).continuousAt

public theorem room_subset (i : j.Id) (n : ℤ) : v.wideRoom i n ⊆ j.arena := /-impl-/
  fun _ hx => (j.echo_arena hg.deck (-n)).mp <| interior_subset <|
    (hv.core i <| interior_subset <| hv.spot_core le_rfl (subset_closure hx)).1

variable [c.Ready]

public theorem room_full {i : j.Id} {n : ℤ} : v.wideRoom i n ⊆ v.roomFull i n := /-impl-/ by
  intro x hx
  change v.into i n x ∈ (v.hub i 0).dom
  rw [v.into_eq]
  exact hv.spot_dom le_rfl (subset_closure hx) _

-- begin internal

lemma exterior_house {b : ℝ} (hb : b < j.w/8) {x : ℋ Pt} (hx : Ev (x ∈ v.exterior)) :
    j.House b x :=
  ⟨hx.mono fun h => h.1, (hv.exterior_away hg.deck hx).mono
    (vertices_mono (by linarith only [hb, hv.pos]))⟩

lemma clear_margin {x : Pt} (hx : x ∈ j.arena) (h : x ∉ j.boxes (1.5 * v.half)) :
    x ∈ v.exterior ∩ v.clear := by
  have h' : x ∈ v.clear := by
    rw [clear, interior_compl]
    exact fun m => h (hv.larger_boxes hg.deck (by linarith only [hv.half_pos])
      (by linarith only [hv.half_pos]) m)
  exact ⟨⟨hx, interior_subset h'⟩, h'⟩

lemma pick_room (x : ℋ Pt) (hx : Ev (x ∈ j.boxes (1.5*v.half))) :
    ∃ (i : j.Id) (n : ℋ ℤ), Ev (x ∈ v.wideRoom i n) := by
  have : Ev (∃ i n, j.echo n x ∈ j.spot i (2*v.half)) := by
    evt [hx]
    exact boxes_mono (by linarith only [hv.half_pos]) hx
  obtain ⟨i, hi⟩ := Ev.exists_finite.mp this
  obtain ⟨n, hn⟩ := Ev.exists_iff.mp hi
  refine ⟨i, -n, ?_⟩
  evt [hn]
  simpa [wideRoom]

lemma regions {x : ℋ Pt} (hx : Ev (x ∈ j.arena)) :
    Ev (x ∈ v.exterior ∩ v.clear) ∨
    ∃ (i : j.Id) (n : ℋ ℤ), Ev (x ∈ v.wideRoom i n) := by
  by_cases h : Ev (x ∈ j.boxes (1.5*v.half))
  · exact .inr (hv.pick_room hg x h)
  left
  evt [hx, Ev.not_iff.mpr h] with hx h
  exact hv.clear_margin hg hx h

lemma lit_regions {x : ℋ Pt} (hl : v.Lit x) :
    Ev (x ∈ v.exterior ∩ v.clear) ∨
    j.Optic x ∧ ∃ (i : j.Id) (n : ℋ ℤ), Ev (x ∈ v.wideRoom i n) := by
  rcases hl with o | h
  · exact (hv.regions hg o.1.1).imp_right (And.intro o)
  · exact .inl (h.mono fun h => hv.clear_margin hg h.1 h.2)

-- end internal

public theorem lit_house {b : ℝ} (hb : b < j.w/8) {x : ℋ Pt} (hx : v.Lit x) :
    j.House b x := /-impl-/ by
  rcases hv.lit_regions hg hx with h | ⟨o, -⟩
  · exact hv.exterior_house hg hb (h.mono fun h => h.1)
  · exact ⟨o.1.1, o.2.1.mono (vertices_mono (by linarith only [hb, hv.pos]))⟩

public theorem room_of_not_lit {x : ℋ Pt} (hx : Ev (x ∈ j.arena)) (hl : ¬ v.Lit x) :
    ∃ (i : j.Id) (n : ℋ ℤ), Ev (x ∈ v.wideRoom i n) := /-impl-/
  hv.pick_room hg x <| by
    by_contra h
    exact hl (.inr (hx.and (Ev.not_iff.mpr h)))

end Sound
end Job.Venue

namespace World

/-- For the probe job: the quarter-turn pairing passes to wide amplitudes. -/
public theorem Pair.wide (v : j.Venue) {w d : World j} (h : Pair w d) (t : Tone) :
    (wide v d).A t = t.cis (-Real.pi / 2) • (wide v w).A t := /-impl-/ by
  funext x l
  simp only [Scroll.A, World.wide, coef_mk, Pi.smul_apply, Job.Venue.patchwork]
  split
  · simp only [Coil.labA, coef_mk, h.amp, Pi.smul_apply]
    rw [smul_comm]
  · exact congrFun (congrFun (h.notes t) x) l

variable {K : Scale} {pin : Bool} {b : ℝ} {e : Tick} {u : ℋ (Harp j)}

-- begin internal

section
variable {r0 : ℋ Target} {w : ℋ (World j)}

open Job

-- Throughout geometry, wrap and stage use uniform hypotheses (including readiness).

set_option linter.unusedSectionVars false

/-! ### Room geometry -/

structure Geo (v : j.Venue) : Prop extends v.Sound where
  g : Ground j

/-- Doubled box, with radius lower bound (we'll use standard `d > 0`). -/
structure FarPoint (v : j.Venue) (i : j.Id) (n : ℤ) (d : ℝ) (x : Pt) : Prop where
  room : x ∈ v.wideRoom i n
  punct : x ∈ v.roomP i n
  bound : d < rad (v.into i n x)

def gap (i : j.Id) (y : Pt) : ℝ := |y 0 - j.tv i| - 2 * rad y

lemma gap_cont (i : j.Id) : Continuous (gap i) :=
  ((continuous_apply 0).sub continuous_const).abs.sub
    (continuous_const.mul continuous_rad)

namespace Geo
variable [c.Ready] (s : Geo v)
include s

variable {i : j.Id}

section
variable {n : ℤ} {x : Pt} (hx : x ∈ v.wideRoom i n)
include hx

lemma arena : x ∈ j.arena := s.room_subset s.g i n hx

lemma full : x ∈ v.roomFull i n := s.room_full s.g hx

lemma dom (b : ℝ) : v.into i n x ∈ (v.hub i b).dom := s.full hx

lemma core_mem : j.echo (-n) x ∈ (j.beam i).core v.T := s.room_core s.g i n (s.full hx)

lemma smooth : CAt ⊤ (v.into i n) x := s.into_smooth s.g i n _ (s.full hx)

lemma lab : j.here i n (v.into i n x) = x := s.here_into s.g i n (s.full hx)

lemma near : ∀ᶠ y in 𝓝 x, y ∈ v.wideRoom i n := (s.open_room s.g i n).mem_nhds hx

lemma clock {d} (hd : d ≤ 32*j.w) (ht : x ∈ j.tubes d) :
    gap i (v.into i n x) ≤ d := by
  obtain ⟨m, k, h⟩ := ht
  obtain ⟨rfl, rfl⟩ := s.unique_echo (.inr (s.core_mem hx)) (.inl (Beam.tube_mono hd h))
  obtain ⟨-, y, hy, eq⟩ := h
  have ht : |y 0 - j.tv i| ≤ d := labels_time hy
  have width := ht.trans hd
  obtain ⟨h, -⟩ := (s.heart i).radius_fire hy.1
    (width.trans s.narrow_T.le) (s.core_time (s.core_mem hx))
  rw [eq] at h
  rw [gap, v.into_eq, Axis.localize_time]
  unfold rad
  unfold radius at h
  linarith only [ht, h, abs_sub_le (j.echo (-n) x 0) (y 0) (j.tv i)]

end

lemma margin : j.w ≤ 32*j.w := by linarith only [s.pos]

lemma near_far {n d x} (h : FarPoint v i n d x) :
    ∀ᶠ y in 𝓝 x, FarPoint v i n d y := by
  filter_upwards [s.near h.room, (s.roomP_open s.g i n).mem_nhds h.punct,
    (continuous_rad.continuousAt.comp (s.smooth h.room).continuousAt).eventually
      (lt_mem_nhds h.bound)] using fun _ hr hp hb => ⟨hr, hp, hb⟩

lemma far_iris {n d x} (h : FarPoint v i n d x)
    (ht : x ∈ j.tubes (2*j.w)) : x ∈ v.iris i n :=
  ⟨h.punct, tubes_mono (by linarith only [s.pos]) ht⟩

variable {n : ℋ ℤ} {x : ℋ Pt}

/-- Look at the limit point in node coordinates. Away prevents
landing on the axis within duty time: the un-echoed point would
then be tending to the corresponding vertex. -/
lemma apart (hx : Ev (x ∈ v.wideRoom i n)) (h : Away (j.vertices b) x) :
    (∃ d > 0, Ev (FarPoint v i n d x)) ∨
    (∃ d > b, Ev (d < gap i (v.into i n x))) := by
  obtain ⟨y, hy, cv⟩ := exists_cv_mem (diamond_compact ..)
    (hx.mono fun h => s.gem s.g i n (s.full h))
  by_cases hp : 0 < rad y
  · obtain ⟨d, h0, hd⟩ := exists_between hp
    refine .inl ⟨d, h0, ?_⟩
    evt [hx, (cv.post continuous_rad.continuousAt).ev (lt_mem_nhds hd)] with hx hr
    exact ⟨hx, ⟨s.dom hx 0, h0.trans hr⟩, hr⟩
  right
  suffices b < gap i y from
    let ⟨d, hb, hd⟩ := exists_between this
    ⟨d, hb, (cv.post (gap_cont i).continuousAt).ev (lt_mem_nhds hd)⟩
  by_contra! hf
  have rz : rad y = 0 := le_antisymm (not_lt.mp hp) (radius_nonneg y)
  have yt : |y 0 - j.tv i| ≤ b := by simpa [gap, rz] using hf
  have yz : X.tail y = 0 := not_ne_iff.mp (mt radius_pos.mpr hp)
  have yy : X.cons (y 0) 0 = y := by rw [← yz]; exact Fin.cons_self_tail _
  have yl : (j.beam i).a.lab y ∈ j.vertices b := by
    rw [← yy, Axis.lab_zero]
    exact pos_vertices yt
  refine (h.echo (-n)).limit_notMem ?_ yl
  exact (cv.post ((s.heart i).axis_diamond hy).lab_reg.continuousAt).congr_ev
    (hx.mono fun h => s.room_lab s.g i n (s.full h))

lemma optic_far (hx : Ev (x ∈ v.wideRoom i n)) (ho : j.Optic x) :
    ∃ d > 0, Ev (FarPoint v i n d x) := by
  refine (s.apart hx ho.2.1).resolve_right ?_
  rintro ⟨d, hd, h⟩
  apply Ev.const_iff.mp
  evt [hx, ho.2.2, h] with hx ht h
  exact (hd.trans h).not_ge (s.clock hx s.margin ht)

lemma tube_in (ho : j.Optic x) : Ev (x ∈ interior (j.tubes (2*j.w))) := by
  obtain ⟨d, hd, a⟩ := ho.2.1
  evt [ho.1.1, ho.2.2, a] with hx ht a
  exact s.tubes_interior s.g.deck (by linarith only [s.pos]) (b := j.w) (by linarith only [s.pos])
    ⟨⟨ht, hx⟩, fun h => (hd.trans_le (a x h)).ne' (dist_self x)⟩

/-- Echo labels of the box chosen by patchwork. -/
lemma chosen {p : Pt} (hp : p ∈ j.boxes v.half) :
    p ∈ v.wideRoom hp.choose (-hp.choose_spec.choose) := by
  simp only [Venue.wideRoom, mem_ofPred_eq, neg_neg]
  exact s.larger_spot le_rfl (by linarith only [s.half_pos])
    (subset_closure hp.choose_spec.choose_spec)

lemma has_room {p : Pt} (hp : p ∈ j.boxes v.half) : ∃ i k, p ∈ v.wideRoom i k :=
  ⟨_, _, s.chosen hp⟩

lemma boxPatch {E : Type} {p : Pt} {k : ℤ} {f : Pt → E} {g : j.Id → ℤ → Pt → E}
    (hp : p ∈ v.wideRoom i k) (h : p ∈ j.boxes v.half) :
    v.patchwork f g p = g i k p := by
  obtain ⟨e, d⟩ := s.unique_echo (.inr (s.core_mem hp)) (.inr (s.core_mem (s.chosen h)))
  rw [Venue.patchwork, dite_eq_left h, e, d]

end Geo

/-! ### Pointwise coefficient algebra

`readA` (tone-wise) and `readΦ` (whole sheet): corner readings in lab
coordinates, including echo. In these formulas and other internal
equalities we freely use hub width 0 as a dummy (definitionally the
same expressions if we used the actual width b).
-/

section
variable (v) (q : World j) (i : j.Id) (n : ℤ)

abbrev readA (t : Tone) (p : Pt) : Ten ℂ :=
  fun l => coef t ((q.coil i n).labA (v.hub i 0) (j.echo n 0) l) p

abbrev readΦ : Sheet :=
  (q.coil i n).labΦ (v.hub i 0) (j.echo n 0) none

lemma readA_eq (t : Tone) (x : Pt) (l : IdS) :
    readA v q i n t x l =
      (rad (v.into i n x))⁻¹ • coef t ((q.coil i n).amp .outer l) (v.into i n x) := rfl

lemma readΦ_eq (t : Tone) (x : Pt) :
    coef t (readΦ v q i n) x =
      (if t = 0 then (v.into i n x 0 : ℂ) else 0) +
      rad (v.into i n x) • coef t ((q.coil i n).mix (v.hub i 0) .outer) (v.into i n x) := rfl

variable {v q i n} {x : Pt}

lemma out_A (hx : x ∉ j.boxes v.half) (t : Tone) :
    (wide v q).A t x = q.scroll.A t x :=
  funext fun _ => dite_eq_right hx

lemma out_phase (hx : x ∉ j.boxes v.half) (z : Tick) :
    (wide v q).phase z x = q.scroll.phase z x :=
  dite_eq_right hx

lemma out_Φ (hx : x ∉ j.boxes v.half) (t : Tone) :
    coef t (wide v q).phase.sheet x = coef t q.scroll.phase.sheet x := by
  simp only [Book.coef_sheet]
  split
  · simp only [out_phase hx]
  · rfl

lemma out_metric (hx : x ∉ j.boxes v.half) (k y : ℝ) :
    (mock v k q).metric y x = q.scroll.evaluated k y x :=
  dite_eq_right hx

namespace Geo
variable [c.Ready] (s : Geo v)
include s

lemma in_A (hx : x ∈ v.wideRoom i n) (h : x ∈ j.boxes v.half) (t : Tone) :
    (wide v q).A t x = readA v q i n t x :=
  funext fun _ => by simp only [Scroll.A, wide, coef_mk, s.boxPatch hx h]

lemma in_phase (hx : x ∈ v.wideRoom i n) (h : x ∈ j.boxes v.half) (z : Tick) :
    (wide v q).phase z x = (cell z.n 0 z.δ (readΦ v q i n) x).re := by
  simp only [wide, s.boxPatch hx h]

lemma in_metric (hx : x ∈ v.wideRoom i n) (h : x ∈ j.boxes v.half) (k y b : ℝ) :
    (mock v k q).metric y x =
      (q.coil i n).metric (v.hub i b) k y (v.into i n x) := by
  simp only [mock, s.boxPatch hx h]
  rfl

-- Off axis use laws on the punctured diamond. On axis use radius factors.

lemma axis_or_punct (hx : x ∈ v.wideRoom i n) :
    rad (v.into i n x) = 0 ∨ x ∈ v.roomP i n :=
  (radius_nonneg _).eq_or_lt.imp Eq.symm (fun h => ⟨s.dom hx 0, h⟩)

lemma readA_zero (hx : x ∈ v.wideRoom i n) {t : Tone}
    (ha : ∀ l, x ∈ v.roomP i n → coef t ((q.coil i n).amp .outer l) (v.into i n x) = 0) :
    readA v q i n t x = 0 := by
  funext l
  rw [readA_eq]
  rcases s.axis_or_punct hx with hz | hp
  · simp [hz]
  rw [ha _ hp, smul_zero]
  rfl

lemma kill_A {t : Tone} (ho : q.scroll.A t = 0)
    (hi : ∀ i n l, Vanishes (v.hub i 0).punct ((q.coil i n).amp .outer l) t) :
    (wide v q).A t = 0 := by
  funext x
  by_cases h : x ∈ j.boxes v.half
  · rw [s.in_A (s.chosen h) h]
    exact s.readA_zero (s.chosen h) (fun l hp => hi _ _ _ _ hp)
  · rw [out_A h, ho]

lemma kill_phase {z : Tick} (hne : z ≠ 0) (ho : q.scroll.phase z = 0)
    (hi : ∀ (t : Tone), t.tick = z → t.k = 0 → t ≠ 0 →
      ∀ i n B, Vanishes (v.hub i 0).punct ((q.coil i n).chi .outer B) t) :
    (wide v q).phase z = 0 := by
  funext x
  by_cases h : x ∈ j.boxes v.half
  · obtain ⟨i, n, hx⟩ := s.has_room h
    rw [s.in_phase hx h]
    unfold cell
    split
    · rename_i ha
      have ht : (Tone.ofNK z.n 0 z.δ).tick = z := Tick.ext (Tone.n_ofNK ha _) rfl
      have hne' := mt (fun e => ht.symm.trans (Tone.tick_eq_zero.mpr e)) hne
      rw [readΦ_eq, ite_eq_right hne']
      rcases s.axis_or_punct hx with hz | hp
      · simp [hz]
      have he := fun B => hi _ ht (Tone.k_ofNK ha _) hne' i n B _ hp
      simp [Coil.coef_mix, he]
    · simp
  · rw [out_phase h, ho]

lemma support_A {t : Tone} (h : q t.tick = 0) :
    (wide v q).A t = 0 :=
  s.kill_A (congrArg (fun x => x.notes t.k) h)
    (fun i n l x _ => congrFun (coil_zero h i n (.front .outer (.amp l))) x)

lemma support_phase {z : Tick} (hz : z ≠ 0) (h : q z = 0) :
    (wide v q).phase z = 0 := by
  apply s.kill_phase hz (congrArg Leaf.phase h)
  rintro t rfl _ _ i n B x _
  exact congrFun (coil_zero h i n (.front .outer (.chi B))) x

lemma support {z : Tick} (hz : z ≠ 0)
    (hm : (wide v q).Touched z) : q z ≠ 0 := by
  intro h
  rcases hm with m | p | ⟨t, rfl, a⟩
  · exact m (congrArg Leaf.chord h)
  · exact p (s.support_phase hz h)
  · exact a (s.support_A h)

lemma solo (h : Solo v q) :
    (∀ z, z ≠ 0 → (wide v q).phase z = 0) ∧
    ∀ t, ¬ Allowed t → (wide v q).A t = 0 := by
  constructor
  · intro z hz
    exact s.kill_phase hz (h.quiet z hz).2.2 (fun t _ _ ht i n B => h.chi i n B t ht)
  · intro t ht
    exact s.kill_A (h.notes t ht) (fun i n l => h.amp i n .outer l t ht)

end Geo
end

/-- Internal facts on a world, before concerning ourselves with the
width and support estimates or equations. -/
structure Wrap (v : j.Venue) (q : World j) : Prop extends Geo v where
  neat : Scroll.Neat v q.scroll
  finite : (Function.support q).Finite
  sync (t : Tone) : Sync v q t
  slot (t : Tone) (i : j.Id) (n : ℤ) (l : Front) :
    SlotLaw (v.hub i 0) (q.coil i n) (.front .outer l) t ∧
    COn ⊤ (coef t (q.coil i n (.front .outer l))) (v.hub i 0).punct

namespace Wrap
variable [c.Ready] {q : World j} (s : Wrap v q)
include s

lemma fin (i : j.Id) (n : ℤ) (l : Strand) : Rows.Finite (q.coil i n l) :=
  finite_rows s.finite (fun _ h => coil_zero h i n l)

lemma ok : (wide v q).OK := by
  refine ⟨s.neat.ok.toOK, ⟨(s.finite.insert 0).subset ?_, ?_⟩, ?_, ?_, ?_⟩
  · intro z p
    exact or_iff_not_imp_left.mpr (fun hz h => p (s.support_phase hz h))
  · intro z hz
    have ne : z ≠ 0 := by rintro rfl; simp at hz
    apply s.kill_phase ne (s.neat.ok.phase.2 z hz)
    rintro t rfl h
    exact False.elim ((Nat.not_even_iff_odd.mpr hz) ((Tick.exists_mean _).mp ⟨t, rfl, h⟩))
  · intro l
    exact finite_rows s.finite (fun t h => funext fun x => congrFun (congrFun (s.support_A h) x) l)
  · intro l t
    funext x
    change (wide v q).A t.opp x l = star ((wide v q).A t x l)
    by_cases h : x ∈ j.boxes v.half
    · obtain ⟨i, n, hx⟩ := s.has_room h
      rw [s.in_A hx h, s.in_A hx h, readA_eq, readA_eq, star_smul, star_trivial]
      rcases s.axis_or_punct hx with hz | hp
      · simp [hz]
      congr 1
      exact (s.slot t i n (.amp l)).1.1 _ hp
    · rw [out_A h, out_A h]
      exact congrFun (s.neat.ok.reality l t) x
  · intro l t ht
    suffices (wide v q).A t = 0 from funext fun x => congrFun (congrFun this x) l
    apply s.kill_A
    · exact funext fun x => funext fun m => congrFun (s.neat.ok.mean m t ht) x
    · intro i n m
      exact (s.slot t i n (.amp m)).1.2 (fun h => h ht)

/-! ### Passage through the gate -/

variable {i : j.Id} {n : ℤ} {d : ℝ} {x : Pt} (hx : FarPoint v i n d x)
include hx

/-- Amplitude agreement off axis in a room, crossing the seam.
Outside the box this is the sync on the gate. -/
lemma room_A (t : Tone) :
    (wide v q).A t x = readA v q i n t x := by
  by_cases h : x ∈ j.boxes v.half
  · exact s.in_A hx.room h t
  rw [out_A h]
  exact funext fun l => (s.sync t).1 i n l ⟨⟨s.arena hx.room, h⟩, hx.room, hx.punct⟩

/-- Phase too agrees around the beam. Inside the box check we recover
the whole phase sheet from its real means. -/
lemma room_Φ (ht : x ∈ j.tubes (2*j.w)) (t : Tone) :
    coef t (wide v q).phase.sheet x = coef t (readΦ v q i n) x := by
  by_cases h : x ∈ j.boxes v.half
  · refine Eq.trans ?_ (phase_clear (fun B => (s.slot t i n (.chi B)).1) hx.punct).symm
    rw [Book.coef_sheet]
    split
    · rename_i h0
      beta_reduce
      rw [s.in_phase hx.room h, Tone.tick_n, Tone.tick_δ, ← h0, cell_self]
    · rfl
  have he : x ∈ v.exterior := ⟨s.arena hx.room, h⟩
  exact (out_Φ h t).trans ((s.sync t).2 i n ⟨⟨he, hx.room, hx.punct⟩, he, ht⟩)

lemma germ_A (t : Tone) : (wide v q).A t =ᶠ[𝓝 x] readA v q i n t := by
  filter_upwards [s.near_far hx] with p hx
  exact s.room_A hx t

lemma cat_A (t : Tone) : CAt ⊤ ((wide v q).A t) x :=
  CAt.congr
    (s.room_fields s.g _ t hx.punct (fun l => (s.slot t i n l).2 _ hx.punct)).2
    (s.germ_A hx t)

variable (ht : x ∈ interior (j.tubes (2*j.w)))
include ht

lemma germ_phase (t : Tone) (h : t.k = 0) :
    (wide v q).phase t.tick =ᶠ[𝓝 x] (fun y => (coef t (readΦ v q i n) y).re) := by
  filter_upwards [s.near_far hx, mem_interior_iff_mem_nhds.mp ht] with p hx ht
  rw [← s.room_Φ hx ht t, Book.coef_sheet, ite_eq_left h]
  rfl

lemma cat_phase (z : Tick) : CAt ⊤ ((wide v q).phase z) x := by
  rcases Nat.even_or_odd z.n with h | h
  · obtain ⟨t, rfl, h0⟩ := z.exists_mean.mpr h
    exact CAt.congr
      (s.room_fields s.g _ t hx.punct (fun l => (s.slot t i n l).2 _ hx.punct)).1
      (s.germ_phase hx ht t h0)
  rw [s.ok.phase.2 z h]
  exact contDiffAt_const

end Wrap

/-! ### Evaluating pointwise identities -/

section
variable {f g : Sheet} {x y : Pt} {p q : ℝ × ℝ}

def MonoEq (z : Tick) (p q : ℝ × ℝ) (a b : ℂ) : Prop :=
  (z.mono p : ℂ) * a = z.mono q * b

lemma eval_eq (hf : Rows.Finite f) (hg : Rows.Finite g)
    (h : ∀ t, MonoEq t.tick p q (coef t f x) (coef t g y)) (θ : ℝ) :
    f.eval p θ x = g.eval q θ y := by
  rw [Sheet.eval_eq hf, Sheet.eval_eq hg]
  refine congrArg Complex.re (finsum_congr fun t => ?_)
  simp only [smul_eq_mul, mul_comm _ (t.cis θ), mul_assoc]
  exact congrArg (t.cis θ * ·) (h t)

lemma eval_rel (hf : Rows.Finite f) (hg : Rows.Finite g) (a b : ℝ)
    (h : ∀ t, coef t f x = (if t = 0 then (a : ℂ) else 0) + b • coef t g y)
    (θ : ℝ) :
    f.eval p θ x = a + b * g.eval p θ y := by
  obtain ⟨n, hf⟩ := hf.degreeLE
  obtain ⟨m, hg⟩ := hg.degreeLE
  unfold Sheet.eval
  rw [evalC_through _ _ (hf.mono (le_max_left _ m)),
    evalC_through _ _ (hg.mono (le_max_right n _))]
  simp only [Finset.sum_apply, Pi.smul_apply, h, smul_eq_mul, mul_add, mul_ite, mul_zero,
    Finset.sum_add_distrib, Complex.real_smul,
    mul_left_comm _ (b : ℂ), ← Finset.mul_sum]
  simp [Tick.mono]

lemma eval_zero (hf : Rows.Finite f) (h : ∀ t, coef t f x = 0) (θ : ℝ) :
    f.eval p θ x = 0 := by
  simpa using eval_rel (p := p) (x := x) (y := x) hf hf 0 0 (by simp [h]) θ

end

lemma evaluated_eq {s : Scroll c} (h : s.OK) (k y : ℝ) (x : Pt) (l : IdS) :
    s.evaluated k y x l =
    Sheet.eval (a k, y) 0 (s.G l) x +
    k⁻¹ * Sheet.eval (a k, y) (k * s.phase.sheet.eval (a k, y) 0 x) (s.amp l) x := by
  unfold Logbook.G
  rw [Book.sheet_eval (h.metric.field l), Book.eval_field h.metric, Book.sheet_eval h.phase]
  rfl

lemma scroll_eq {s d : Scroll c} (hs : s.OK) (hd : d.OK) {k y z : ℝ} {x p : Pt}
    (m : ∀ l t, MonoEq t.tick (a k, y) (a k, z) (coef t (s.G l) x) (coef t (d.G l) p))
    (a' : ∀ l t, MonoEq t.tick (a k, y) (a k, z) (coef t (s.amp l) x) (coef t (d.amp l) p))
    (b : ∀ t, MonoEq t.tick (a k, y) (a k, z) (coef t s.phase.sheet x) (coef t d.phase.sheet p)) :
    s.evaluated k y x = d.evaluated k z p := by
  funext l
  rw [evaluated_eq hs, evaluated_eq hd]
  rw [eval_eq (hs.G_finite l) (hd.G_finite l) (m l),
      eval_eq (Book.sheet_finite hs.phase) (Book.sheet_finite hd.phase) b,
      eval_eq (hs.finite l) (hd.finite l) (a' l)]

lemma coil_eq {s d : Coil}
    (fs : ∀ l, Rows.Finite (s l)) (fd : ∀ l, Rows.Finite (d l))
    (h : Hub) {k y z : ℝ} {x : Pt}
    (m : ∀ l t, MonoEq t.tick (a k, y) (a k, z)
      (coef t (s (.bg (.bulk l))) x) (coef t (d (.bg (.bulk l))) x))
    (p : ∀ f l t e, MonoEq t.tick (a k, y) (a k, z)
      (coef t (s (.front f l)) e) (coef t (d (.front f l)) e)) :
    s.metric h k y x = d.metric h k z x := by
  have blend (l : Front) (θ : ℝ) : s.blend k y l θ x = d.blend k z l θ x := by
    unfold Coil.blend
    simp only [show stepSize k = a k from rfl]
    rw [eval_eq (fs _) (fd _) (fun t => p .inner l t _),
        eval_eq (fs _) (fd _) (fun t => p .outer l t _)]
  funext l
  unfold Coil.metric Coil.regular Coil.phase
  simp only [blend, show stepSize k = a k from rfl]
  rw [eval_eq (fs _) (fd _) (m l)]

lemma Wrap.out [c.Ready] {q : World j} (s : Wrap v q) {x : Pt}
    (hx : x ∉ j.boxes v.half) (k y : ℝ) :
    (mock v k q).metric y x = (wide v q).evaluated k y x := by
  rw [out_metric hx]
  exact scroll_eq s.neat.ok s.ok (fun _ _ => rfl)
    (fun l t => congrArg _ (congrFun (out_A hx t).symm l))
    (fun t => congrArg _ (out_Φ hx t).symm)

/-! ### Primal evaluation -/

section
variable (q : World j)

lemma eval_mask {f g : Sheet} {k y : ℝ}
    (h : ∀ t, coef t f = if t.δ then 0 else coef t g) (θ : ℝ) :
    f.eval (k, y) θ = g.eval (k, 0) θ := by
  suffices evalC (k, y) θ f = evalC (k, 0) θ g by funext x; simp only [Sheet.eval, this]
  refine finsum_congr fun t => ?_
  cases hd : t.δ <;> simp [h, Tick.mono, hd]

lemma book_mask {E : Type} [AddCommGroup E] [Module ℝ E] (b : Book E) (k y : ℝ) :
    Book.eval (k, y) (fun t => if t.δ then 0 else b t) = b.eval (k, 0) :=
  finsum_congr fun t => by cases hd : t.δ <;> simp [Tick.mono, hd]

lemma eval_primal (s : Scroll c) (k y : ℝ) :
    s.primal.evaluated k y = s.evaluated k 0 := by
  funext x l
  change Book.eval _ s.primal.metric x l + k⁻¹ *
    Sheet.eval _ (k * s.primal.phase.eval (a k, y) x) (s.primal.amp l) x = _
  rw [eval_mask (f := s.primal.amp l) (g := s.amp l) (fun _ => rfl)]
  simp only [Scroll.primal, book_mask]
  rfl

lemma primal_metric (i : j.Id) (n : ℤ) (h : Hub) (k y : ℝ) :
    (q.primal.coil i n).metric h k y = (q.coil i n).metric h k 0 := by
  have e (l) (θ) : Sheet.eval (stepSize k, y) θ (q.primal.coil i n l) =
      Sheet.eval (stepSize k, 0) θ (q.coil i n l) := by
    apply eval_mask
    intro t
    split
    · exact coil_zero (ite_eq_left ‹_›) i n l
    · exact coil_congr (ite_eq_right ‹_›) i n l
  funext x l
  simp only [Coil.metric, Coil.regular, Coil.phase, Coil.blend, e]

lemma primal_mock (v : j.Venue) (k : ℝ) : mock v k q.primal = (mock v k q).primal := by
  simp only [mock, Mock.primal, scroll_primal, eval_primal, primal_metric]

end

/-! ### Echo and past comparisons -/

/-- Parameter pair for comparing points separated by `n` echoes. If
pinning, compare with the primal on the right; allow the left-hand
side to vary in the past. -/
def Times (j : Job c) (pin : Bool) (x : Pt) (n : ℤ) (y z : ℝ) : Prop :=
  if pin then z = 0 ∧ (y = 0 ∨ j.echo n x 0 ≤ 0)
  else y = z

namespace Times
variable {x : Pt} {n : ℤ} {y z : ℝ} (h : Times j pin x n y z)
include h

/-- Monomial-by-monomial comparison, from a repetition rule
(`early` if pinned variation; `same` otherwise). -/
lemma monoEq {t : Tick} {k : ℝ} {a b : ℂ} {early same : Prop}
    (r : if pin && t.δ then early else same)
    (past : early → pin = true → j.echo n x 0 ≤ 0 → a = 0)
    (sync : same → a = b) :
    MonoEq t (k, y) (k, z) a b := by
  cases pin
  · rw [show y = z from h, sync r]
    rfl
  obtain ⟨rfl, ht⟩ : z = 0 ∧ _ := h
  unfold MonoEq Tick.mono
  cases hd : t.δ
  · simp [sync (by simpa [hd] using r)]
  · rcases ht with rfl | ht
    · simp
    · rw [past (by simpa [hd] using r) rfl ht]
      simp

variable {s : Scroll c} (r : Scroll.Rhythm v pin s) (k : ℝ)
include r

lemma G (l : IdS) (t : Tone) : MonoEq t.tick (a k, y) (a k, z)
    (coef t (s.G l) (j.echo n x)) (coef t (s.G l) x) := by
  simp only [Logbook.G, Book.coef_sheet]
  split
  · beta_reduce
    change MonoEq _ _ _ ((s.chord t.tick).metric _ l) ((s.chord t.tick).metric _ l)
    apply h.monoEq (r.chord _)
    · intro g _ ht
      simp [g.metric _ ht]
    · intro r
      exact congrArg Complex.ofReal (congrFun (r.metric.int_mul n x) l)
  · simp [MonoEq]

lemma scroll (hs : s.OK) (hd : j.root.Deck j.D) (hx : x ∈ v.exterior) :
    s.evaluated k y (j.echo n x) = s.evaluated k z x := by
  have he := (v.echo_exterior hd n).mpr hx
  refine scroll_eq hs hs (h.G r k) ?_ ?_
  · intro l t
    change MonoEq _ _ _ (s.A t _ l) (s.A t _ l)
    apply h.monoEq (t := t.tick) (r.amp t)
    · exact fun a _ ht => congrFun (a _ he ht) l
    · intro a; rw [a _ hx]
  · intro t
    simp only [Book.coef_sheet]
    split
    · beta_reduce
      apply h.monoEq (r.phase _)
      · intro a _ ht; simp [a _ he ht]
      · intro a; rw [a _ hx]
    · simp [MonoEq]

end Times

lemma Geo.neg [c.Ready] (s : Geo v) (ha : v.Seams) {i : j.Id} {m : ℤ} {x : Pt}
    (hx : x ∈ v.wideRoom i m) (ht : x 0 ≤ 0) : m < 0 := by
  have h := abs_le.mp (s.core_time (s.core_mem hx))
  rw [echo_time, Int.cast_neg] at h
  by_contra! hp
  have hL : 0 ≤ j.root.L := s.g.deck.good.bg.geometry.geo.pos.le
  linarith only [ha.inside i, h, ht, mul_nonneg (Int.cast_nonneg (R := ℝ) hp) hL]

lemma Wrap.rhythm [c.Ready] {q : World j} (s : Wrap v q) (ha : pin = true → v.Seams)
    (hr : Scroll.Rhythm v pin q.scroll)
    (he : ∀ t, Echoing j (pin && t.δ) (q t).fork) (k : ℝ)
    {x : Pt} (hx : x ∈ j.arena) {n : ℤ} {y z : ℝ} (h : Times j pin x n y z) :
    (mock v k q).metric y (j.echo n x) = (mock v k q).metric z x := by
  by_cases hs : x ∈ j.boxes v.half
  swap
  · rw [out_metric hs, out_metric ((j.echo_boxes n).not.mpr hs)]
    exact h.scroll hr k s.neat.ok s.g.deck ⟨hx, hs⟩
  obtain ⟨i, m, hy⟩ := s.has_room hs
  have eq : j.echo (-(n+m)) (j.echo n x) = j.echo (-m) x := by
    rw [← j.echo_add, show -(n+m)+n = -m by omega]
  have hn : j.echo n x ∈ v.wideRoom i (n+m) := by
    simpa only [Venue.wideRoom, mem_ofPred_eq, eq] using hy
  have e : v.into i (n+m) (j.echo n x) = v.into i m x := by simp only [Venue.into_eq, eq]
  rw [s.in_metric hy hs k z 0, s.in_metric hn ((j.echo_boxes n).mpr hs) k y 0, e]
  apply coil_eq (s.fin i _) (s.fin i _)
  · intro l t
    have eq : j.here i (n+m) (v.into i m x) = j.echo n x := e ▸ s.lab hn
    simp only [coil, coef_mk, s.lab hy, eq]
    exact h.G hr k l t
  -- For fronts this works over both faces since echoing holds
  -- even as function equality in node variables.
  intro f l t p
  simp only [coil, coef_mk]
  apply h.monoEq (he t.tick)
  · intro a hp ht
    rw [a i _ (s.neg (ha hp) hn ht)]
    rfl
  · intro a
    rw [a i (n + m), a i m]

/-! ### Assemble a display -/

structure Stage (v : j.Venue) (K : Scale) (pin : Bool) (b : ℝ) (e : Tick) (u : ℋ (Harp j))
    (r : ℋ Target) (w : ℋ (World j)) : Prop extends Geo v where
  seams : pin = true → v.Seams
  hb : b ∈ Ico 0 (j.w / 8)
  hu : Harp.OK j K b u
  a : Atlas v K pin b e u r w

namespace Stage

variable [c.Ready] (s : Stage v K pin b e u r0 w)
include s

lemma narrow_b : b < j.w / 2 := by linarith only [s.pos, s.hb.2]

lemma below : b < 32*j.w := by linarith only [s.pos, s.hb.2]

lemma hub (i : j.Id) : (v.hub i b).Good := s.hub_good s.g.deck ⟨s.hb.1, s.below.le⟩ i

lemma wrap : Ev (Wrap v w) := by
  have sync := Ev.forall_iff.mpr (fun t => (s.a.lite t).sync)
  have slot : Ev (∀ t i n l, SlotLaw (v.hub i 0) (w.coil i n) (.front .outer l) t ∧
      COn ⊤ (coef t (w.coil i n (.front .outer l))) (v.hub i 0).punct) := by
    refine Ev.forall_iff.mpr fun t => Ev.forall_finite.mpr fun i =>
      Ev.forall_iff.mpr fun n => Ev.forall_finite.mpr fun l => ?_
    have r := (s.a.lite t).slim i n
    exact (r.slot (.front .outer l)).and (r.smooth (.front .outer l))
  evt [s.a.neat, s.a.finite, sync, slot] with neat fin sy sl
  exact ⟨s.toGeo, neat, fin, sy, sl⟩

lemma depth (z : ℋ Tick) (hz : Ev ((wide v w).Touched z)) :
    K.Bd 0 (fun [Cur] => (z.n : ℝ)) := by
  by_cases h : Ev (z ≠ 0)
  · apply s.a.depth
    evt [h, hz]
    exact s.support h hz
  refine (K.const_bd (0 : ℝ)).mono_left ?_
  evt [Ev.not_iff.mpr h] with h
  rw [not_not.mp h]; simp

lemma mute : Ev (∀ t : Tone, t.tick < e → (wide v w).A t = 0) := by
  refine ev_tones_lt fun t ht => ?_
  have a : Ev (∀ i n l, Vanishes (v.hub i 0).punct ((w.coil i n).amp .outer l) t) := by
    refine Ev.forall_finite.mpr fun i => Ev.forall_iff.mpr fun n =>
      Ev.forall_finite.mpr fun l => ?_
    exact (s.a.opening.starts i n).lower (.front .outer (.amp l)) t ht
  evt [s.a.opening.mute t ht, a] with o a
  exact s.kill_A o a

lemma quiet : Ev (∀ z ≤ e, z ≠ 0 → (wide v w).phase z = 0) := by
  refine ev_ticks_le fun z l => Ev.imp_iff.mpr fun h => ?_
  have hz := Ev.const_iff.mp h
  have p : Ev (∀ t : Tone, t.tick = z → ∀ i n B,
      Vanishes (v.hub i 0).punct ((w.coil i n).chi .outer B) t) := by
    have := branchFinite
    refine ev_tones fun t ht => Ev.forall_finite.mpr fun i =>
      Ev.forall_iff.mpr fun n => Ev.forall_finite.mpr fun B => ?_
    subst z
    have r := s.a.opening.starts i n
    have a : Coil.Agrees (v.hub i b) (w.coil i n) (Coil.rest (v.hub i b))
        (.front .outer (.chi B)) t := by
      rcases lt_or_eq_of_le l with l | l
      · exact r.lower _ _ l
      · exact r.quiet _ (by simp) t l
    evt [a]
    intro x hx
    refine (a hx).trans ?_
    simp [Coil.rest, Face.const, mt Tone.tick_eq_zero.mpr hz]
  evt [s.a.opening.quiet z l hz, p] with q p
  exact s.kill_phase hz q.2.1 fun t ht _ _ => p t ht

/-! ### Support -/

/-- Amplitude germ support, even at the seam. -/
lemma aim {d : ℝ} (hd : b < d) :
    Ev (∀ x ∈ j.arena, x ∉ j.tubes d → ∀ t, (wide v w).A t =ᶠ[𝓝 x] 0) := by
  let r := min d (32*j.w)
  have r1 : r ≤ d := min_le_left ..
  have r2 : r ≤ 32*j.w := min_le_right ..
  have hr : b < r := lt_min hd s.below
  have eq : Ev (∀ t, ∀ p ∈ v.exterior, p ∉ j.tubes r → w.scroll.A t =ᶠ[𝓝 p] 0) :=
    Ev.forall_iff.mpr (fun t => (s.a.ampFine t).aim.tubes hr)
  have rays : Ev (∀ t i n l, ∀ x ∈ (v.hub i 0).punct,
      coef t ((w.coil i n).amp .outer l) x ≠ 0 → (v.hub i 0).ray r x) :=
    Ev.forall_iff.mpr fun t => Ev.forall_finite.mpr fun i => Ev.forall_iff.mpr fun n =>
      Ev.forall_finite.mpr fun l => ((s.a.lite t).slim i n).rays l r hr
  evt [eq, rays]
  intro x hx hm t
  have h : x ∉ j.tubes r := fun h => hm (tubes_mono r1 h)
  -- Scroll formula goes dark on nearby points off boxes: if x
  -- itself is in the boxes this is vacuous.
  have out : ∀ᶠ y in 𝓝 x, y ∉ j.boxes v.half → w.scroll.A t y = 0 := by
    by_cases hp : x ∈ j.boxes v.half
    · have op := s.boxes_open (show v.half ≤ 2*v.half by linarith only [s.half_pos])
      filter_upwards [op.mem_nhds hp] with y hy
      exact fun h => False.elim (h hy)
    filter_upwards [eq t x ⟨hx, hp⟩ h] with y hy using fun _ => hy
  have far : x ∉ closure (j.tubes r) := fun c => h (s.tubes_closed s.g.deck r2 ⟨c, hx.2⟩)
  filter_upwards [out, isClosed_closure.isOpen_compl.mem_nhds far] with y out far
  by_cases hp : y ∈ j.boxes v.half
  · obtain ⟨i, n, hy⟩ := s.has_room hp
    rw [s.in_A hy hp]
    apply s.readA_zero hy
    intro l hy'
    by_contra h
    exact far (subset_closure (s.room_ray s.g i n hy' r2 (rays t i n l _ hy' h)))
  rw [out_A hp]
  exact out hp

/-! ### Germ agreement of metric expansions

Shorthand from now on: room R at i and echo n; Y maps from lab
coordinates into that node; H is the hub there (width b), Q the
coil. S is the wide scroll.
-/

variable {i : j.Id} {n : ℋ ℤ} {x : ℋ Pt} {d : ℝ}

local notation "k" => K.val
local notation "R" => v.wideRoom i n
local notation "Y" => v.into i n
local notation "H" => v.hub i b
local notation "Q" => w.coil i n
local notation "S" => wide v w

lemma far_slow (hd : 0 < d) :
    Ev (∀ p, FarPoint v i n d p → ∀ t l,
      coef t ((S).G l) p = coef t ((Q).slow .outer l) (Y p)) := by
  have h : Ev (∀ t l y, y ∈ (H).punct →
      coef t ((Q).sing .outer l) y ≠ 0 → rad y ≤ d) :=
    Ev.forall_iff.mpr fun t => Ev.forall_finite.mpr fun l =>
      ((s.a.lite t).slim i n).localized l d hd
  evt [h]
  intro p hp t l
  have hz := not_ne_iff.mp (mt (h t l (Y p) hp.punct) hp.bound.not_ge)
  simp only [Coil.slow, Face.ofSmooth, id, coef_add, Pi.add_apply, hz, add_zero]
  simp only [Coil.bulk, coil, coef_mk, s.lab hp.room]
  rfl

/-- Sufficient time gap. Amplitudes vanish in germ; both evaluations
use only the regular metric. -/
lemma dark_core (hd : b < d) :
    Ev (∀ p ∈ R, d < gap i (Y p) →
        (∀ t, (S).A t =ᶠ[𝓝 p] 0) ∧
        ∀ z, (S).evaluated k z p = (Q).metric H k z (Y p)) := by
  evt [(s.a.ready i n).dark (s.hub i) d hd, s.aim (lt_min hd s.below), s.wrap] with h aim pack
  intro p hp hr
  have hz := aim p (s.arena hp) (fun ht =>
    hr.not_ge ((s.clock hp (min_le_right ..) ht).trans (min_le_left ..)))
  refine ⟨hz, fun z => ?_⟩
  funext l
  rw [evaluated_eq pack.ok,
      h _ (s.dom hp b) (lt_sub_iff_add_lt.mp hr),
      eval_zero (pack.ok.finite l) (fun t => congrFun (hz t).eq_of_nhds l), mul_zero, add_zero]
  refine eval_eq (pack.ok.G_finite l) (pack.fin i n (.bg (.bulk l))) (fun t => ?_) _
  simp only [coil, coef_mk, s.lab hp]; rfl

omit s [c.Ready] in
lemma small (K₀ : Scale) (hd : 0 < d) :
    Ev (2 * stepSize K₀.val ^ 3 < d) := by
  have e : Cv (stepSize K₀.val) 0 := by
    exact (tendsto_rpow_neg_atTop (show 0 < (1/4 : ℝ) by norm_num)).comp K₀.tendsto
  exact ((e.pow 3).const_mul 2).eventually (gt_mem_nhds (by simpa))

/-- Under the radius bound, compare directly with the corner outer formula. -/
lemma far_core (hd : 0 < d) :
    Ev (∀ p, FarPoint v i n d p → ∀ z,
      (S).evaluated k z p = (Q).metric H k z (Y p)) := by
  have bw : b < 2*j.w := by linarith only [s.pos, s.hb.2]
  evt [(s.a.ready i n).outside (s.hub i) _ bw, s.aim bw, s.wrap,
    small K hd, s.far_slow (i := i) (n := n) hd] with h aim pack small slow
  intro p hp z
  let y := Y p
  let P := (stepSize k, z)
  funext l
  let mf := (Q).mix H .outer
  let θ := k * (y 0 + rad y * mf.eval P 0 y)
  have fa := pack.ok.finite l
  have fg : Rows.Finite ((Q).slow .outer l) :=
    (pack.fin _ _ (.bg (.bulk l))).add (pack.fin _ _ (.front .outer (.sing l)))
  -- Slow field agrees termwise, by localization of the singular mean.
  rw [evaluated_eq pack.ok, h _ hp.punct (.inl (small.trans hp.bound).le)]
  refine congrArg₂ (· + ·)
    (eval_eq (pack.ok.G_finite l) fg (fun t => by rw [slow p hp t l]; rfl) _) ?_
  -- Wide amplitude recovers outer, at the right-hand angle.
  have az : Sheet.eval P θ ((S).amp l) p =
      (rad y)⁻¹ * Sheet.eval P θ ((Q).amp .outer l) y := by
    rw [eval_rel (x := p) (y := y) fa (pack.fin i n (.front .outer (.amp l))) 0 (rad y)⁻¹]
    · rw [zero_add]; rfl
    intro t
    simp only [Complex.ofReal_zero, ite_self, zero_add]
    exact congrFun (pack.room_A hp t) l
  rw [div_eq_mul_inv, mul_assoc]
  refine congrArg (k⁻¹ * ·) (Eq.trans ?_ az)
  -- Now the angle. Need actual phase matching only around the beam;
  -- otherwise wide amplitude is angle-independent (zero).
  by_cases ht : p ∈ j.tubes (2*j.w)
  · have fm : Rows.Finite mf := by
      have f (B) := pack.fin i n (.front .outer (.chi B))
      have c : Rows.Finite (Face.const (Face.outer.cut H)) := .C _
      have one : Rows.Finite (1 : Sheet) := .oneAt 0 1
      exact (c.mul (f .incoming)).add ((one.sub c).mul (f .outgoing))
    rw [eval_rel (x := p) (y := y) (Book.sheet_finite pack.ok.phase) fm (y 0) (rad y)]
    · rfl
    exact pack.room_Φ hp ht
  have hz := fun t => congrFun (aim p (s.arena hp.room) ht t).eq_of_nhds l
  rw [eval_zero fa hz, eval_zero fa hz]

/-- Wide and corner evaluations agree throughout a House germ in a room. -/
lemma core_house (hx : Ev (x ∈ R)) (ha : Away (j.vertices b) x) :
    Ev (∀ᶠ p in 𝓝 x, ∀ z,
      (S).evaluated k z p = (Q).metric H k z (Y p)) := by
  rcases s.apart hx ha with ⟨d, hd, hr⟩ | ⟨d, hd, hr⟩
  · evt [hr, s.far_core (i := i) (n := n) hd] with hr h
    filter_upwards [s.near_far hr] using h
  evt [hx, hr, s.dark_core (i := i) (n := n) hd] with hx hr h
  filter_upwards [s.near hx, ((gap_cont i).continuousAt.comp
    (s.smooth hx).continuousAt).eventually (lt_mem_nhds hr)] using fun p hp hr => (h p hp hr).2

/-- Thus through entire doubled box we can use corner evaluation.
Indeed on the overlap we're exterior, so house; there the wide
evaluation agrees both with mock (literal exterior) and corner. -/
lemma room :
    Ev (∀ x ∈ R, ∀ z, (mock v k w).metric z x = (Q).metric H k z (Y x)) := by
  refine Ev.forall_iff.mpr fun x => Ev.imp_iff.mpr fun hx => ?_
  by_cases ha : Ev (x ∈ j.boxes v.half)
  · evt [hx, ha]
    exact fun z => s.in_metric hx ha k z b
  have away : Away (j.vertices b) x := by
    refine (s.exterior_house s.g s.hb.2 ?_).2
    evt [hx, Ev.not_iff.mpr ha] with hx ha
    exact ⟨s.arena hx, ha⟩
  evt [Ev.not_iff.mpr ha, s.core_house hx away, s.wrap] with h r p
  exact fun z => (p.out h k z).trans (r.self_of_nhds z)

lemma house (hx : j.House b x) :
    Ev (∀ᶠ p in 𝓝 x, ∀ y, (mock v k w).metric y p = (S).evaluated k y p) := by
  rcases s.regions s.g hx.1 with h | ⟨j', m, h⟩
  · evt [h, s.wrap] with h a
    filter_upwards [Venue.clear_nhds h.2] using fun _ g y => a.out g k y
  evt [h, s.room (i := j') (n := m), s.core_house h hx.2] with h r g
  filter_upwards [s.near h, g] with p hp hg
  exact fun y => (r p hp y).trans (hg y).symm

lemma metric_smooth :
    Ev (COn ⊤ (Function.uncurry (mock v k w).metric) (univ ×ˢ j.arena)) := by
  unfold COn
  refine Ev.forall_iff.mpr fun p => Ev.imp_iff.mpr fun hp => ?_
  have hp : Ev (p.2 ∈ j.arena) := hp.mono fun h => h.2
  rcases s.regions s.g hp with h | ⟨j', m, h⟩
  · evt [h, s.a.neat] with h a
    have he := h.1
    have g : Function.uncurry (mock v k w).metric =ᶠ[𝓝 p]
        Function.uncurry (w.scroll.evaluated k) := by
      filter_upwards [continuous_snd.continuousAt.eventually (Venue.clear_nhds h.2)]
        using fun y hy => out_metric hy k y.1
    apply CAt.congr _ g
    let m (z : ℝ × Pt) := (stepSize k, z.1)
    have cm : CAt ⊤ m p := contDiffAt_const.prodMk contDiffAt_fst
    have d := cm.prodMk contDiffAt_snd
    have θ := ContDiffAt.comp p (f := fun y => (m y, y.2)) (a.phi_c _ he) d
    have v := ContDiffAt.comp p (f := fun y => (m y, y.2, k * w.scroll.phi (m y) y.2))
      (a.V_c _ he _) (cm.prodMk (contDiffAt_snd.prodMk
        (contDiffAt_const.mul θ)))
    exact (ContDiffAt.comp p (f := fun y => (m y, y.2)) (a.metric_c _ he.1) d).add (v.const_smul _)
  evt [h, s.room (i := j') (n := m), (s.a.ready j' m).smooth (s.hub j')] with h g c
  let map (z : ℝ × Pt) := (z.1, v.into j' m z.2)
  have d : CAt ⊤ map p := contDiffAt_fst.prodMk ((s.smooth h).chain contDiffAt_snd)
  refine ((c (map p) ⟨mem_univ _, s.dom h b⟩).chain d).congr ?_
  filter_upwards [continuous_snd.continuousAt.eventually (s.near h)] with y hy
  exact g _ hy _

lemma emits : Emits v K pin b w := by
  have e : Ev (∀ t, Echoing j (pin && t.δ) (w t).fork) :=
    Ev.forall_iff.mpr fun t => (s.a.safe t).echo
  refine ⟨s.metric_smooth, Ev.all (fun _ _ h => out_metric h.2 k _), ?_, ?_, ?_,
    (fun _ h => s.house h), Ev.all (primal_mock ..)⟩
  · refine Ev.forall_finite.mpr fun j' => Ev.forall_iff.mpr fun m => ?_
    evt [s.room (i := j') (n := m)] with h
    exact fun y x hx => h x hx y
  · evt [s.wrap, s.a.rhythm, e] with p r e
    intro y hy x hx n
    apply p.rhythm s.seams r e k hx
    cases pin
    · rfl
    · simp only [Bool.true_eq_false, false_or] at hy
      exact ⟨hy, Or.inl hy⟩
  · rintro rfl
    evt [s.wrap, s.a.rhythm, e] with p r e
    intro y x hx ht
    have h : Times j true x 0 y 0 :=
      ⟨rfl, Or.inr (by rwa [echo_zero])⟩
    simpa only [echo_zero] using p.rhythm s.seams r e k hx h

/-! ### Outer coefficient bounds -/

open Gauge

section
open scoped EvRW
variable (hd : 0 < d) (hx : Ev (FarPoint v i n d x))
include hd hx

lemma far_symbols (t : ℋ Tone) :
    K.g.Sym ⊤ (fun p => (coef t (readΦ v w i n) p).re) x (j.cost x) 1 ∧
    K.g.Sym ⊤ ((S).A t) x (j.cost x) (j.ρ x ^ j.m) := by
  have h : Ev (x ∈ v.roomFull i n ∧ d ≤ rad (Y x)) :=
    hx.mono fun h => ⟨h.punct.1, h.bound.le⟩
  obtain ⟨c, m⟩ := Ev.and_iff.mp (h.mono fun h => s.roomFull_easy s.g i n x h.1)
  evrw [c, m]
  simp only [Real.one_rpow]
  obtain ⟨p, a⟩ := s.room_symbols s.g K.g Q t hd h
    (fun l => (s.a.lite t).far i n l d hd _ h)
  refine ⟨p, a.congr ?_⟩
  evt [hx, s.wrap] with hx pack
  exact pack.germ_A hx t

lemma far_phase (ht : Ev (x ∈ interior (j.tubes (2*j.w)))) (z : ℋ Tick) :
    K.g.Sym ⊤ ((S).phase z) x (j.cost x) 1 := by
  rcases Ev.or_iff.mp (Ev.all (Nat.even_or_odd z.n)) with he | ho
  swap
  · apply Sym.zero.congr
    evt [ho, s.wrap] with ho p
    rw [p.ok.phase.2 z ho]
    exact EventuallyEq.refl ..
  obtain ⟨t, e⟩ := Ev.exists_iff.mp (he.mono fun h => z.exists_mean.mpr h)
  apply (s.far_symbols hd hx t).1.congr
  evt [hx, ht, e, s.wrap] with hx ht he pack
  rw [← he.1]
  exact pack.germ_phase hx ht t he.2

end

lemma amp_house (hx : j.House b x) (t : ℋ Tone) :
    K.g.Sym ⊤ ((S).A t) x (j.cost x) (j.ρ x ^ j.m) ∧ Ev (CAt ⊤ ((S).A t) x) := by
  rcases s.regions s.g hx.1 with h | ⟨i, n, h⟩
  · have he : Ev (x ∈ v.exterior ∧ x 0 ∈ univ) := h.mono fun h => ⟨h.1, mem_univ _⟩
    have g : Ev ((S).A t =ᶠ[𝓝 x] w.scroll.A t) := by
      evt [h]
      filter_upwards [Venue.clear_nhds h.2] using fun _ a => out_A a t
    refine ⟨(((s.a.packed s.narrow_b).amp t).now x he).congr g, ?_⟩
    evt [s.a.neat, he, g] with p h g
    exact (p.samp t _ h.1).congr g
  rcases s.apart h hx.2 with ⟨d, hd, hr⟩ | ⟨d, hd, hr⟩
  · refine ⟨(s.far_symbols hd hr t).2, ?_⟩
    evt [hr, s.wrap] with hr a
    exact a.cat_A hr _
  have z : Ev ((S).A t =ᶠ[𝓝 x] 0) := by
    evt [h, hr, s.dark_core (i := i) (n := n) hd] with h hr a
    exact (a x h hr).1 _
  exact ⟨Sym.zero.congr z, z.mono fun g => CAt.congr contDiffAt_const g⟩

lemma phase_lit (hl : v.Lit x) (z : ℋ Tick) :
    K.g.Sym ⊤ ((S).phase z) x (j.cost x) 1 := by
  rcases s.lit_regions s.g hl with h | ⟨ho, i, n, h⟩
  · apply (((s.a.packed s.narrow_b).phase z).now x
      (h.mono fun h => ⟨h.1, mem_univ _⟩)).congr
    evt [h]
    filter_upwards [Venue.clear_nhds h.2] using fun _ a => out_phase a z
  obtain ⟨d, hd, hr⟩ := s.optic_far h ho
  exact s.far_phase hd hr (s.tube_in ho) z

/-! ### Equations via locality

For each panel use an open set where the pencil sheets agree
coefficient-wise with the comparison pencil. Exterior comparison:
equations only required on a thick subset of that open set,
to stay in the exterior. Corner comparison: equations throughout
an open neighborhood of the optical point.
-/

section
omit s [c.Ready]

def Match (U : Set Pt) (f g : Sheet) :=
  ∀ t, EqOn (coef t f) (coef t g) U

def poly (U : Set Pt) : PolyRel Unit Sheet Sheet where
  rel _ f g := Match U (f ()) g
  zero _ _ _ _ := rfl
  rat _ _ _ _ := rfl
  add h m t x hx := congrArg₂ (· + ·) (h t hx) (m t hx)
  mul h m t x hx := by
    simp only [coef_mul, Finset.sum_apply, Pi.mul_apply]
    exact Finset.sum_congr rfl fun _ _ => congrArg₂ (· * ·) (h _ hx) (m _ hx)

lemma match_pen {U : Set Pt} (ho : IsOpen U)
    {P P' : Ports Sheet} {G G' A A' : Ten Sheet} {f g : Sheet}
    (hp : ∀ l, Match U (P l) (P' l)) (hg : ∀ l, Match U (G l) (G' l))
    (hf : Match U f g)
    (ha : ∀ l, Match U (A l) (A' l)) :
    ∀ l, Match U (outer P G f A l) (outer P' G' g A' l) := by
  have D (l) {a b} (h : Match U a b) : Match U (sdiff l a) (sdiff l b) :=
    fun t _ hx => pd_congr l (mem_of_superset (ho.mem_nhds hx) fun _ h' => h t h')
  exact pencil.polyrel (poly U) (fun _ => sdiff) sdiff (fun i {_ _} h => D i h)
    (fun _ => 0) 0 (fun _ _ _ _ => rfl) (fun _ => angDer) angDer (fun h t _ hx =>
      congrArg (fun z => (Complex.I * t.k) • z) (h t hx))
    (fun _ => period) period (fun _ _ _ => rfl)
    (fun _ => P) P' hp (fun _ => G) G' hg
    (fun _ i => sdiff i f) (fun i => sdiff i g) (fun i => D i hf)
    (fun _ => A) A' ha

def Solves (z : Tick) (want : Prop) (q : Pencil Sheet) (V : Set Pt) : Prop :=
  ∀ t : Tone, t.tick ≤ z →
    (∀ l, EqOn (coef t (q.wave l)) 0 V) ∧
    (want → EqOn (coef t q.eik) 0 V)

lemma solves_of_match {z : Tick} {want : Prop} {q m : Pencil Sheet} {U V : Set Pt}
    (hm : ∀ l, Match U (m l) (q l)) (sub : V ⊆ U) (h : Solves z want q V) :
    Solves z want m V := by
  intro t lt
  obtain ⟨wave, eik⟩ := h t lt
  constructor
  · intro l x hx
    exact (Pencil.wave.polyrel (poly U) (fun _ => m) q hm l t (sub hx)).trans (wave l hx)
  · intro w x hx
    exact (Pencil.eik.polyrel (poly U) (fun _ => m) q hm t (sub hx)).trans (eik w hx)

end

lemma panel_out (hx : Ev (x ∈ v.exterior ∩ v.clear)) (z : Tick) :
    Ev (∃ V, LocalPanel j x (S) w.ink z (j.Optic @x) V) := by
  have h : Ev (∀ t : Tone, t.tick ≤ z → Wave v w t ∧ Eik v w t) :=
    ev_tones_le fun t _ => ((s.a.runs t.tick).wave t rfl).and ((s.a.runs t.tick).eik t rfl)
  let U := v.clear ∩ {p | j.Optic @x → p ∈ interior (j.tubes (2 * j.w))}
  have op : IsOpen U := by
    refine isOpen_interior.inter ?_
    by_cases hh : j.Optic x <;> simp [hh, isOpen_interior]
  have tube : Ev (j.Optic @x → x ∈ interior (j.tubes (2 * j.w))) :=
    Ev.imp_iff.mpr (fun h => s.tube_in (Ev.const_iff.mp h))
  evt [hx, tube, s.a.neat, h] with hx tube a h
  have out {p} (hp : p ∈ U) : p ∉ j.boxes v.half := interior_subset hp.1
  have m : ∀ l, Match U ((S).pen w.ink l) (w.pen l) :=
    match_pen op (fun _ _ _ _ => rfl) (fun _ _ _ _ => rfl)
      (fun t _ hp => out_Φ (out hp) t)
      (fun l t _ hp => congrFun (out_A (out hp) t) l)
  have solved : Solves z (j.Optic @x) ((S).pen w.ink) (U ∩ v.exterior) :=
    solves_of_match m inter_subset_left fun t lt =>
      ⟨fun l _ hp => (h t lt).1 l hp.2,
        fun ho _ hp => (h t lt).2 ⟨hp.2, interior_subset (hp.1.2 ho)⟩⟩
  refine ⟨U ∩ v.exterior, ⟨⟨hx.2, tube⟩, hx.1⟩, ?_, (fun _ hp => hp.2.1), ?_, ?_,
    (fun t lt => (solved t lt).1), (fun t lt => (solved t lt).2)⟩
  · rw [interior_inter, op.interior_eq]
    exact fun _ hp => op.inter_closure ⟨hp.1, s.exterior_dense s.g.deck hp.2⟩
  · intro t p hp
    apply (a.sphase t p hp.2).congr
    filter_upwards [op.mem_nhds hp.1] using fun _ h => out_phase (out h) t
  · intro t p hp
    apply (a.samp t p hp.2).congr
    filter_upwards [op.mem_nhds hp.1] using fun _ h => out_A (out h) t

lemma panel_room (hx : Ev (x ∈ R)) (ho : j.Optic x) (z : Tick) :
    Ev (∃ V, LocalPanel j x (S) w.ink z (j.Optic @x) V) := by
  obtain ⟨d, hd, hr⟩ := s.optic_far hx ho
  have t := s.tube_in ho
  let pen : ℋ (Pencil Sheet) := (Q).labPen H (j.echo n 0) none
  have solved : Ev (Solves z (j.Optic @x) pen (v.iris i n)) := by
    have r := s.a.runs z
    unfold Solves
    refine ev_tones_le fun t lt => Ev.and_iff.mpr ⟨Ev.forall_finite.mpr fun l => ?_, ?_⟩
    · exact (r.lab_wave s.g s.toSound s.hb i n t lt l).mono fun h => h.mono inter_subset_left
    · exact (r.lab_eik s.g s.toSound s.hb i n t lt).mono fun h _ => h
  evt [hr, t, solved, s.wrap, s.far_slow (i := i) (n := n) hd] with hr t solved a slow
  let V := {p | FarPoint v i n d p} ∩ interior (j.tubes (2*j.w))
  have o : IsOpen V :=
    (isOpen_iff_mem_nhds.mpr fun _ => s.near_far).inter isOpen_interior
  have hi : V ⊆ v.iris i n := fun _ h => s.far_iris h.1 (interior_subset h.2)
  have m : ∀ l, Match V ((S).pen w.ink l) (pen l) := by
    refine match_pen o ?_ (fun l t p h => slow p h.1 t l)
      (fun t _ h => a.room_Φ h.1 (interior_subset h.2) t)
      (fun l t _ h => congrFun (a.room_A h.1 t) l)
    intro l t p h
    exact congrArg (coef t (w.ink.P l)) (s.lab h.1.room).symm
  have sv : Solves z (j.Optic @x) ((S).pen w.ink) V :=
    solves_of_match m subset_rfl fun t l =>
      ⟨fun i => ((solved t l).1 i).mono hi, fun h => ((solved t l).2 h).mono hi⟩
  exact ⟨V, ⟨hr, t⟩, by rw [o.interior_eq]; exact subset_closure,
    fun _ h => s.arena h.1.room,
    fun t _ h => a.cat_phase h.1 h.2 t,
    fun t _ h => a.cat_A h.1 t,
    fun t l => (sv t l).1, fun t l => (sv t l).2⟩

lemma panel (hl : v.Lit x) (z : Tick) :
    Ev (∃ V, LocalPanel j x (S) w.ink z (j.Optic @x) V) := by
  rcases s.lit_regions s.g hl with h | ⟨ho, i, n, h⟩
  · exact s.panel_out h z
  · exact s.panel_room h ho z

/-! ### Leading data, including boundary jets -/

def Leads (v : j.Venue) (e : Tick) (u : Harp j) (q : Scroll c) (i : j.Id)
    (n : ℤ) (p : Pt) : Prop :=
  JEq p ⊤ (q.phase 0) ((j.beam i).phase ∘ j.echo (-n)) ∧
  ∀ t : Tone, t.tick = e → JEq p ⊤ (q.A t) (v.strum u i t.k ∘ j.echo (-n))

-- In a room get the leading expressions in a whole germ.

lemma leads_room (hx : Ev (x ∈ R)) (ho : j.Optic x) :
    Ev (Leads v e u (S) i n x) := by
  obtain ⟨d, hd, hr⟩ := s.optic_far hx ho
  have p := (s.a.runs e).base_corner s.g s.toSound s.hb i n
  have l : Ev (∀ t : Tone, t.tick = e →
      ∀ y ∈ v.iris i n, readA v w i n t y = v.strum u i t.k (j.echo (-n) y)) := by
    refine ev_tones fun t ht => ?_
    evt [s.a.opening.lead_corner s.g s.toSound s.hb i n t ht] with h
    exact fun y hy => funext (h y hy)
  evt [hr, s.tube_in ho, p, l, s.wrap] with hr ht p l a
  have g := mem_interior_iff_mem_nhds.mp ht
  constructor
  · apply JEq.of_eq (a.cat_phase hr ht 0)
    filter_upwards [s.near_far hr, g] with y hy ht
    have f := (a.room_Φ hy ht 0).trans (p (s.far_iris hy ht))
    simpa [Book.coef_sheet] using f
  · intro t te
    apply JEq.of_eq (a.cat_A hr t)
    filter_upwards [s.near_far hr, g] with y hy ht
    exact (a.room_A hy t).trans (l t te y (s.far_iris hy ht))

-- In exterior this needs the thickness argument for jets at boundaries.

lemma leads_out (hx : Ev (x ∈ v.exterior)) (ho : j.Optic x)
    (ht : Ev (j.echo (-n) x ∈ (j.beam i).tube j.G j.w)) :
    Ev (Leads v e u (S) i n x) := by
  have l : Ev (∀ t : Tone, t.tick = e →
      EqOn (w.scroll.A t ∘ j.echo n) (v.strum u i t.k)
        (v.exterior ∩ (j.beam i).tube j.G (2*j.w)) ∧ COn ⊤ (u i t.k) {y | Label y}) :=
    ev_tones fun t te => (s.a.opening.enters t te i n).and (s.hu.smooth i t.k)
  evt [hx, ht, l, s.a.fundamental, s.panel (.inl ho) e] with hx ht l base panel
  obtain ⟨_, p⟩ := panel
  have y := j.echo_reg (-n) x
  have he := (v.echo_exterior s.g.deck (-n)).mpr hx
  have gb := s.beam_of s.margin i
  have hp := s.exterior_punct s.margin ht he
  have near : ∀ᶠ p in 𝓝 x, j.echo (-n) p ∈ (j.beam i).tube j.G (2*j.w) := by
    have g2 := s.beam_of (show 2*j.w ≤ _ by linarith only [s.pos]) i
    have h := g2.punct_interior (by linarith only [s.pos]) hp (gb.time_lt ht (subset_closure he.1))
    exact y.continuousAt.eventually (mem_interior_iff_mem_nhds.mp (interior_mono Beam.punct_tube h))
  have d := s.exterior_dense s.g.deck hx
  constructor
  · refine JEq.of_closure (p.phase 0 _ p.mem) ((gb.phase_reg hp).comp x y) (thick_nhds d ?_)
    filter_upwards [near] with z hz hz'
    rw [out_phase hz'.2]
    exact base i (-n) z hz' (Beam.tube_mono (by linarith only [s.pos]) hz)
  intro t te
  have ureg := ((l t te).2 _ (gb.mem hp).1).comp _ (gb.dec_reg hp)
  have vreg := (s.voice s.g.deck).regular i _
    ⟨he.1, Beam.punct_mono (by linarith only [s.pos]) hp⟩
  have reg : CAt ⊤ (v.strum u i t.k) (j.echo (-n) x) := blend.reg vreg ureg
  refine JEq.of_closure (p.amp t _ p.mem) (reg.comp x y) (thick_nhds d ?_)
  filter_upwards [near] with z hz hz'
  rw [out_A hz'.2]
  simpa [echo_echo_neg] using (l t te).1 ⟨(v.echo_exterior s.g.deck (-n)).mpr hz', hz⟩

lemma leads (ho : j.Optic x) (ht : Ev (j.echo (-n) x ∈ (j.beam i).tube j.G j.w)) :
    Ev (Leads v e u (S) i n x) := by
  rcases s.lit_regions s.g (.inl ho) with h | ⟨-, m, r, h⟩
  · exact s.leads_out (h.mono fun h => h.1) ho ht
  apply s.leads_room _ ho
  evt [h, ht]
  obtain ⟨ei, en⟩ := s.unique_echo (.inr (s.core_mem h)) (.inl (Beam.tube_mono s.margin ht))
  rwa [← ei, ← en]

lemma display : Display v K pin b e u w where
  toEmits := s.emits
  ok := s.wrap.mono fun p => p.ok
  depth := s.depth
  amp _ hx t := (s.amp_house hx t).1
  amp_smooth _ hx := Ev.forall_iff.mpr fun t => (s.amp_house hx t).2
  aim x hx _ h out := by
    evt [s.aim h, hx.1, out] with a hx out
    exact a x hx out
  phase _ := s.phase_lit
  panel _ := s.panel
  mute := s.mute
  quiet := s.quiet
  lead _ ho _ _ := s.leads ho
  phase_ext := Ev.all (fun t _ hx => out_phase hx.2 t)
  amp_ext := Ev.all (fun t _ hx => out_A hx.2 t)
  solo h := h.mono fun h => s.solo h

end Stage

end

-- end internal

variable {r : ℋ Target} {w : ℋ (World j)}

/-- Exact splice properties of a formal solution (`Atlas`). -/
public theorem Atlas.display [c.Ready]
    (hg : Ground j) (hv : v.Sound) (hs : pin = true → v.Seams)
    (hb : b ∈ Ico 0 (j.w / 8)) (hu : Harp.OK j K b u)
    (a : Atlas v K pin b e u r w) :
    Display v K pin b e u w := /-impl-/
  Stage.display ⟨⟨hv, hg⟩, hs, hb, hu, a⟩

end World

end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Focus
