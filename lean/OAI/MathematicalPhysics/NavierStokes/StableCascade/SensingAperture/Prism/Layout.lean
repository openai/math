module

public import OAI.MathematicalPhysics.NavierStokes.StableCascade.SensingAperture.Central
public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.TwoRegionControl.Kick.Statement
import OAI.MathematicalPhysics.NavierStokes.StableCascade.SensingAperture.Prism.Budget
import OAI.Analysis.AsymptoticField.Tropical.Matrix
import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.TwoRegionControl.Active

/-!
# Building the CW dwell and proving the nominal scan geometry

Visit each design in turn. At a visit the local geometry is just what
was designed — between short outward and return moves. This gives
the specific geometry needed by the sensing argument. The main
theorem `layout` packages the dwell with the illumination guarantee,
uniform in how the rest of the scene is set up. This independence
will let us fix the dwell before committing to all the parameters.

## Dwell tapes

Apply pulse synthesis to movements to/from visits, and paste tapes
with no loss in geometry: we paste trajectories in common labels.
-/

open OAI.Analysis AsymptoticField.Flow
open AsymptoticField.SeparatedParameters AsymptoticField.Tropical
open Harmonic.SolidHarmonic OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer
open scoped NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

noncomputable section
namespace StableCascade.SensingAperture.Prism

open AsymptoticField StableCascade TwoRegionControl Set Metric Function
open scoped FastCol Matrix Matrix.Norms.Elementwise FastMatrix

variable [Scale] [p : Params]

section
open Program TwoRegionControl.Kick

structure Block (l r : 𝓡) (w : TwoRegionControl.Dwell) : Prop where
  joint (i) : Joint (Icc l r) (base i) w.chart
  sized (i) {t} : t ∈ Icc l r → Sized i (w.chart t) (TwoRegionControl.e 201)
  traj (i) {x} : x ∈ base i → CTraj w.velocity (fun t => w.chart t x) (Icc l r)

abbrev Map3 := AsymptoticVector3 → AsymptoticVector3

structure Tape (l r : 𝓡) (F G : Map3) (w : TwoRegionControl.Dwell) : Prop extends Block l r w where
  le : l ≤ r
  active : TwoRegionControl.Active l r w.pulse (TwoRegionControl.e 172)
  start (i) : EqOn (w.chart l) F (base i)
  finish (i) : EqOn (w.chart r) G (base i)

variable {l r t : 𝓡} {w v : TwoRegionControl.Dwell} {F G H : Map3}

lemma Tape.flows (h : Tape TwoRegionControl.tDwell TwoRegionControl.tTurn id id w) (i) :
    Dwell.Flows w (base i) where
  ni := (h.joint i).ni
  reg _ ht := (h.sized i ht).reg
  traj _ hx := h.traj i hx
  jet _ ht _ hx := (h.sized i ht).jet hx
  bilip _ ht _ _ hx hy := ⟨(h.sized i ht).lip hx hy, (h.sized i ht).co hx hy⟩
  det _ ht _ hx := (h.sized i ht).det hx
  start := h.start i
  finish := h.finish i

lemma Tape.good (h : Tape TwoRegionControl.tDwell TwoRegionControl.tTurn id id w) : w.Good where
  active := h.active
  side := h.flows true
  main := h.flows false
  side_norm _ ht _ hx := (h.sized true ht).maps hx
  main_norm _ ht _ hx := (h.sized false ht).maps hx

lemma Block.congr (h : Block l r w) (pulses : EqOn v.pulse w.pulse (Icc l r))
    (charts : ∀ i, ∀ s ∈ Icc l r, EqOn (v.chart s) (w.chart s) (base i)) :
    Block l r v where
  joint i := (h.joint i).congr (charts i)
  sized i _ hs := (h.sized i hs).congr (charts i _ hs)
  traj i _ hx :=
    ((h.traj i hx).congr (fun s hs => charts i s hs hx)).congr_field fun s hs => by
      rw [Dwell.velocity, Dwell.velocity, pulses hs]

lemma Block.join (h : Block l t w) (g : Block t r w) : Block l r w where
  joint i := NearlyInternalOn.Icc_prod_union (h.joint i).ni (g.joint i).ni
  sized i _ hs :=
    (le_total _ t).elim (h.sized i ⟨hs.1, ·⟩) (g.sized i ⟨·, hs.2⟩)
  traj i _ hx := (h.traj i hx).Icc_union (g.traj i hx)

lemma Tape.join (h : Tape l t F G w) (g : Tape t r G H v) :
    ∃ u, Tape l r F H u ∧
      (∀ s ∈ Icc l t, EqOn (u.chart s) (w.chart s) Dwell.sideBall) ∧
      (∀ s ∈ Icc t r, EqOn (u.chart s) (v.chart s) Dwell.sideBall) := by
  let u : TwoRegionControl.Dwell :=
    ⟨w.pulse + v.pulse, fun s => if s ≤ t then w.chart s else v.chart s⟩
  have L i : ∀ s ∈ Icc l t, EqOn (u.chart s) (w.chart s) (base i) :=
    fun _ hs _ _ => by simp [u, hs.2]
  have R i : ∀ s ∈ Icc t r, EqOn (u.chart s) (v.chart s) (base i) := by
    intro s hs x hx
    change (if s ≤ t then w.chart s else v.chart s) x = _
    split
    · rename_i le
      obtain rfl := le.antisymm hs.1
      exact (h.finish i hx).trans (g.start i hx).symm
    · rfl
  exact ⟨u, ⟨(h.toBlock.congr (fun _ hs => by simp [u, g.active.before hs.2]) L).join
    (g.toBlock.congr (fun _ hs => by simp [u, h.active.after hs.1]) R),
    h.le.trans g.le, h.active.join g.active h.le g.le,
    fun i => (L i _ ⟨le_rfl, h.le⟩).trans (h.start i),
    fun i => (R i _ ⟨g.le, le_rfl⟩).trans (g.finish i)⟩, L true, R true⟩

/-- Exact still. -/
lemma still [HarmCol] (le : l ≤ r) (sized : ∀ i, Sized i F (TwoRegionControl.e 201)) :
    Tape l r F F ⟨0, fun _ => F⟩ where
  le := le
  active := Active.zero (Real.exp_pos _).le
  start _ := fun _ _ => rfl
  finish _ := fun _ _ => rfl
  joint i := (sized i).reg.ni.liftRight
  sized i _ _ := sized i
  traj i x _ := by
    refine ⟨.const (F x), fun t _ => ?_⟩
    simp [Dwell.velocity]
    exact hasDerivWithinAt_const ..

/-! ## Postmap geometry -/

variable [FarApart]

private lemma maps_goal {P} (p : MinusSize P) (ht : t ∈ I) (i) :
    MapsTo (P t) (goal i) (goal i) := by
  intro x hx
  have up := p.upper t ht x (goal_sub i hx)
  have lo := p.lower t ht x (goal_sub i hx)
  cases i
  · change ‖P t x‖ = 1
    trop [up, lo, show ‖x‖ = 1 from hx]
  · exact up.trans (max_le hx (by trop []))

private lemma post_size {P u u' i} (f : Sized i F (TwoRegionControl.e 211))
    (post : Post u u' P minusBall (TwoRegionControl.e 205)) (size : MinusSize P) (ht : t ∈ I) :
    Sized i (P t ∘ F) (TwoRegionControl.e 201) := by
  have m := f.maps.mono_right (goal_sub _)
  refine ⟨(maps_goal size ht i).comp f.maps, (post.reg _ ht).comp f.reg m,
    fun hx => (post.jet t ht _ (m hx)).comp
      (((f.jet hx).map.mono um_box_eq.le).narrow_ball (by trop []) (by trop []) (by trop [])),
    ?_, ?_, ?_⟩
  · intro x hx
    rw [jacobianWithin_comp (post.jet t ht _ (m hx)).reg.diff (f.jet hx).reg.diff,
      Matrix.det_mul, post.det t ht _ (m hx), f.det hx, mul_one]
  · intro x y hx hy
    exact (post.lip t ht (m hx) (m hy)).trans (by trop [f.lip hx hy])
  · intro x y hx hy
    rw [comp_apply, comp_apply]
    trop [post.co t ht (m hx) (m hy), f.co hx hy]

/-! ## Single connector -/

lemma Design.connect [Kick.API] (d : Design) (b : Bool) (gap : r - l = TwoRegionControl.apTime) :
    ∃ w, Tape l r (d.tour b 0) (d.tour b 1) w := by
  obtain ⟨u, m, tr⟩ := d.drive b
  have lt : l < r := sub_pos.mp (gap.symm ▸ TwoRegionControl.apTime_pos)
  have span : (TwoRegionControl.e 184)⁻¹ ≤ ‖r - l‖ := by rw [gap]; trop []
  have ps : ‖TwoRegionControl.pSide‖ ≤ ‖TwoRegionControl.rSide‖ := (Pi.norm_single _).le
  have price : Kick.Rates (TwoRegionControl.e 211) (TwoRegionControl.e 205) := .inl ⟨rfl, rfl⟩
  obtain ⟨k⟩ := API.minus price lt span (by trop []) (by trop []) ps
  obtain ⟨P, post, size⟩ := k.post m
  let w : TwoRegionControl.Dwell :=
    ⟨k.control u, fun s => P (TwoRegionControl.untick l r s) ∘ d.tour b
      (TwoRegionControl.untick l r s)⟩
  have tick_eq s x :
      w.chart (TwoRegionControl.tick l r s) x = P s
        (d.tour b s x) := by simp [w, TwoRegionControl.untick_tick lt]
  have maps i s := (d.sized_tour b i s).maps.mono_right (goal_sub _)
  refine ⟨w,
    { le := lt.le
      active := (k.active m).weaken (by trop [])
      joint := ?_
      sized := fun i s hs => post_size (F := d.tour b (TwoRegionControl.untick l r s))
        (d.sized_tour b i _) post size (TwoRegionControl.untick_mem lt hs)
      traj := ?_
      start := ?_
      finish := ?_ }⟩
  · intro i
    have j : Joint I minusBall P := post.ni
    exact (j.after (d.joint b i) (fun s _ => maps i s)).app
      ((TwoRegionControl.ni_untick l r).after NearlyInternalOn.id.fst) NearlyInternalOn.id.snd
      (fun _ h => ⟨TwoRegionControl.untick_mem lt h.1, h.2⟩)
  · intro i x hx
    apply (TwoRegionControl.ctraj_tick lt).mp
    exact (post.tracks Subset.rfl ordConnected_Icc (fun s => d.tour b s x)
      (fun _ _ => maps _ _ hx) (tr i x hx)).congr (fun s _ => tick_eq s x)
  · intro i x hx
    rw [show w.chart l x = _ from (TwoRegionControl.tick_zero l r) ▸ tick_eq 0 x]
    exact post.start (maps _ _ hx)
  · intro i x hx
    rw [show w.chart r x = _ from (TwoRegionControl.tick_one l r) ▸ tick_eq 1 x]
    exact post.finish (maps _ _ hx)

/-- A visit: connector, still, connector. -/
lemma visit [Kick.API] [HarmCol] (d : Design) {s}
    (outward : s - l = TwoRegionControl.apTime) (wait : s ≤ t)
      (homeward : r - t = TwoRegionControl.apTime) :
    ∃ w, Tape l r id id w ∧
      ∀ z ∈ Icc s t, EqOn (w.chart z) (d.here 1) Dwell.sideBall := by
  obtain ⟨w, h⟩ := d.connect false outward
  obtain ⟨v, g⟩ := d.connect true homeward
  simp [Design.tour, play, d.mount_zero] at h g
  have ready i : Sized i (d.mount 1) (TwoRegionControl.e 201) :=
    (d.sized norm_one.le i).weaken (by trop []) (by trop [])
  obtain ⟨_, k, -, c⟩ := h.join (still wait ready)
  obtain ⟨_, done, b, -⟩ := k.join g
  exact ⟨_, done, fun z hz =>
    ((b z (Icc_subset_Icc h.le le_rfl hz)).trans (c z hz)).trans (d.side 1)⟩

end

/-!
## Inspecting visits

On an exact chart still, all through the aperture the low jets of
the nominal reel are very close to designed center jets. Check each
visit of focus or ordinary type gives the heat and coverage transition.
-/

open MaterialKernel.Dwell
variable [FarApart] [Capacity]

namespace Watch

/-- An exact still in the chart, for this design. -/
structure Sees (w : Watch) (d : Design) (t : 𝓡) : Prop where
  time : t ∈ times
  eqn : ∀ x ∈ a.domain, w.scene.X t x = center + d.Y 1 x

variable {w : Watch} {d : Design} {t : 𝓡}

namespace Sees

variable (s : w.Sees d t)
include s

lemma chart :
    EqOn (jac w.scene.toScript.X t) (jacobianWithin univ (d.Y 1)) a.domain := by
  intro x hx
  rw [jac, jacobianWithin_congr (Filter.mem_of_superset (a.isOpen_domain.mem_nhds hx) s.eqn)]
  exact jacobianWithin_const_add ..

lemma sep :
    JetBound raysWide (fun y => w.r.A t y - jacobianWithin univ (d.Y 1) y) w.x (V (-0.9)) := by
  refine ((w.r.A_sep s.time).jet _ w.hx).congr
    (Filter.eventually_of_mem (a.isOpen_domain.mem_nhds w.hx) fun y hy => ?_)
  beta_reduce
  rw [s.chart hy]

lemma close : ‖w.A t - d.map‖ ≤ TwoRegionControl.wi 0.64 := by
  have g := d.est_A (w.hx.1.trans (by trop []))
  exact um_trans (s.sep.norm.trans (by trop [])) g

lemma size : ‖w.A t‖ ≤ ‖ε‖⁻¹ := by trop [s.close, d.map_bounds]

lemma inv_close : ‖(w.A t)⁻¹ - d.map⁻¹‖ ≤ TwoRegionControl.wi 0.63 := by
  have eq := SL.unit d.det_map
  have u : IsUnit (w.A t).det := w.r.ok.unit s.time w.hx
  trop [MatRules.inv_sub _ _ u eq, s.close, d.map_bounds]

lemma inv_size : ‖(w.A t)⁻¹‖ ≤ ‖ε‖⁻¹ := by trop [s.inv_close, d.map_bounds]

lemma velocity {v} (hv : ‖v‖ ≤ 1) :
    ‖dirDerivWithin univ v (w.r.A t) w.x - d.map * d.memory v‖ ≤ TwoRegionControl.wi 0.64 := by
  have q := (s.sep.dirDerivWithin_of_ball_subset (Real.exp_pos (-2 * qp)) um_box_eq.ge v).norm
  have f : RegularAt (w.r.A t) w.x := (w.r.ok.regAt s.time w.hx).cjac
  have g := ((d.skin (t := 1) norm_one.le).jet _ (w.hx.1.trans (by trop []))).reg.cjac
  rw [f.cdr.dirDerivWithin_sub g.cdr] at q
  exact um_trans (q.trans (by trop [hv])) (d.est_dirDerivWithin (w.hx.1.trans (by trop [])) hv)

open scoped MatRules

lemma bend_close {v} (hv : ‖v‖ ≤ 1) :
    ‖w.bendAt t v - d.memory v‖ ≤ ‖η‖ := by
  have e : d.map⁻¹ * (d.map * d.memory v) = d.memory v := by
    rw [← mul_assoc, inv_mul_of_det_one d.det_map, one_mul]
  rw [← e]
  change ‖(w.A t)⁻¹ * dirDerivWithin univ v (w.r.A t) w.x - _‖ ≤ _
  trop [s.inv_close, s.velocity hv, d.norm_memory hv, d.map_bounds]

lemma bend_unit {v} (hv : ‖v‖ ≤ 1) : ‖w.bendAt t v‖ ≤ 1 := by
  trop [s.bend_close hv, d.norm_memory hv]

lemma heat_close : ‖w.totals t - heat d.map‖ ≤ ‖η‖ := by
  unfold totals heat
  trop [s.inv_close, s.inv_size, d.map_bounds]

lemma heat_size : ‖w.totals t‖ ≤ ‖ε‖⁻¹ ^ 2 := by
  unfold totals heat; trop [s.inv_size]

lemma open_ray {c} (h : 1 ≤ ‖d.map *ᵥ axis c‖) : w.OpenRay c t := by
  unfold OpenRay
  rw [← sub_add_cancel (w.A t *ᵥ axis c) (d.map *ᵥ axis c), ← Matrix.sub_mulVec]
  trop [h, s.close, s.size, norm_axis c]

end Sees

namespace Sees

variable {c : Case} (s : w.Sees (focus c) t)
include s

open scoped MatRules

lemma curve {v} (hv : ‖v‖ ≤ 1) :
    ‖c.ξ ⬝ᵥ (w.bendAt t v *ᵥ c.X) - c.h * (c.ξ ⬝ᵥ v)‖ ≤ ‖η‖ := by
  apply um_via (ray c ⬝ᵥ ((focus c).memory v *ᵥ axis c))
  · trop [um_symm (axis_close c), um_symm (ray_close c),
      norm_axis c, c.norm_ξ, s.bend_close hv, s.bend_unit hv]
  · rw [signal, ← mul_sub, ← sub_dotProduct]
    trop [hv, c.norm_h, ray_close c]

lemma spot (heat : ‖w.cum t - target c.group‖ ≤ ‖η‖) : w.Spot c t := by
  refine ⟨?_, ?_, ?_, fun _ => s.bend_unit, fun _ => s.curve, heat⟩
  · change ‖ε⁻¹ • (w.A t *ᵥ axis c) - asymptoticUnitVec 0‖ ≤ ‖η‖
    rw [show asymptoticUnitVec (0 : Fin 3) = ε⁻¹ • ((focus c).map *ᵥ axis c) by
      rw [short, inv_smul_smul₀ ε_pos.ne'], ← smul_sub, ← Matrix.sub_mulVec]
    trop [s.close, norm_axis c]
  · change ‖ε • w.A t - _‖ ≤ ‖η‖
    refine um_trans ?_ (long c)
    rw [← smul_sub]; trop [s.close]
  · change ‖ε • (w.A t)⁻¹ - _‖ ≤ ‖η‖
    refine um_trans ?_ (edge c)
    rw [← smul_sub]; trop [s.inv_close]

end Sees

variable {l r : 𝓡}

lemma inspect (c : Case) (gap : r - l = ε ^ 3)
    (see : ∀ t ∈ Icc l r, w.Sees (focus c) t) :
    w.Passage l r (target c.group) (target c.group) {c} := by
  intro h
  have le : l ≤ r := sub_nonneg.mp (gap.symm ▸ pow_nonneg ε_pos.le _)
  have L := (see _ (left_mem_Icc.mpr le)).time
  have bb := right_mem_Icc.mpr le
  have R := (see _ bb).time
  have stay t (ht : t ∈ Icc l r) : ‖w.cum t - target c.group‖ ≤ ‖η‖ := by
    have sub : uIcc l t ⊆ Icc l r := by
      rw [uIcc_of_le ht.1]; exact Icc_subset_Icc le_rfl ht.2
    refine w.hold L (see t ht).time (fun z hz => (see z (sub hz)).heat_size) ?_ h
    have d := AsymptoticField.norm_mono (sub_nonneg.mpr ht.1) (sub_le_sub_right ht.2 l)
    rw [gap] at d; trop [d]
  refine ⟨stay _ bb, ⟨?_, ?_⟩⟩
  · intro k hk
    obtain rfl := mem_singleton_iff.mp hk
    exact ⟨l, L, r, R, gap, fun t ht => (see t ht).spot (stay t ht), .refl, .refl⟩
  · intro k ne
    exact w.broad L R le fun t ht => (see t ht).open_ray
      (long_pair _ _ (Ne.symm (mt mem_singleton_iff.mpr ne)))

lemma flat_back (b : Bridge) (le : l ≤ r)
    (see : ∀ t ∈ Icc l r, w.Sees (flat b) t) (c) :
    w.Back c l r := by
  refine w.broad (see _ (left_mem_Icc.mpr le)).time (see _ (right_mem_Icc.mpr le)).time le
    fun t ht => (see t ht).open_ray ?_
  simpa only [norm_axis, one_pow, one_mul] using
    norm_le_mulVec (by rw [(flat b).det_map, norm_one]) (flat_norm b) (axis c)

lemma daylight (k : Fin 6) (gap : r - l = duration)
    (see : ∀ t ∈ Icc l r, w.Sees (flat (lamp k)) t) :
    w.Passage l r (target k.castSucc) (target k.succ) ∅ := by
  intro h
  have le : l ≤ r := sub_nonneg.mp (by rw [gap]; norm_num [duration])
  refine ⟨?_, Shows.blank (flat_back _ le see)⟩
  rw [target_succ, ← gap]
  exact w.add (see _ (left_mem_Icc.mpr le)).time (see _ (right_mem_Icc.mpr le)).time
    (fun t ht => (see t (by rwa [uIcc_of_le le] at ht)).heat_close)
    (by rw [gap, duration_norm, one_mul]) h

end Watch

/-!
## Laying out the focusing schedule

Visit a finite set in each group (in any order), interleave heat
visits, fill with idle time. Compose two guarantees:

* exact tapes, by synthesis
* heat state and coverage, in any later observation where this part
  of the tape was used
-/

/-- The scene of this observation used that stretch of tape in its
base dwell chart. -/
def Plays (w : Watch) (l r : 𝓡) (u : TwoRegionControl.Dwell) :=
  ∀ t ∈ Icc l r, EqOn (w.scene.base.dwell.chart t) (u.chart t) Dwell.sideBall

lemma plays_see {w : Watch} {t} (ht : t ∈ Dwell.window) (d : Design)
    (e : EqOn (w.scene.base.dwell.chart t) (d.here 1) Dwell.sideBall) :
    w.Sees d t where
  time := middle_times (dwell_middle ht)
  eqn x hx := by
    have h := domain_deck hx
    have c := w.r.script.sweep.dwell t ht (w.r.script.slot h)
    rw [Script.X, move, c, e (deck_side h), Design.here, axes_axesT, loc, axes_axesT]

/-- Can schedule this heat transition and case set, in the given
duration modulo infinitesimals. -/
def Can (time : 𝓡) (g k : AsymptoticMatrix3) (S : Set Case) :=
  ∀ l, ∃ r, ‖r - l - time‖ < 1 ∧
    ∃ u, Tape l r id id u ∧
      (Range l r → ∀ w, Plays w l r u → w.Passage l r g k S)

variable {time time' : 𝓡} {g k m : AsymptoticMatrix3} {S T : Set Case}

lemma Can.union (h : Can time g k S) (j : Can time' k m T)
    (d : Disjoint S T) : Can (time + time') g m (S ∪ T) := by
  intro l
  obtain ⟨b, i, u, p, w⟩ := h l
  obtain ⟨r, i', u', p', w'⟩ := j b
  obtain ⟨v, t, a, a'⟩ := p.join p'
  refine ⟨r, ?_, v, t, fun range x hx =>
    (w (range.sub le_rfl p'.le) x (fun z hz =>
      (hx z (Icc_subset_Icc le_rfl p'.le hz)).trans (a z hz))).union
      (w' (range.sub p.le le_rfl) x (fun z hz =>
        (hx z (Icc_subset_Icc p.le le_rfl hz)).trans (a' z hz))) d⟩
  rw [show r - l - (time + time') = (b - l - time) + (r - b - time') by ring]
  trop [i, i']

variable [HarmCol]

lemma empty (g) : Can 0 g g ∅ :=
  fun l => ⟨l, by simp, _, still le_rfl (fun i => home i (by trop [])),
    fun _ _ _ h => ⟨h, Watch.Shows.blank fun _ => .refl⟩⟩

variable [Kick.API]

lemma booking (d : Design) {span : 𝓡} (nonneg : 0 ≤ span)
    (short : ‖span - time‖ < 1)
    (probe : ∀ (w : Watch) (s t : 𝓡), t - s = span →
      (∀ z ∈ Icc s t, w.Sees d z) →
      w.Passage s t g k S) : Can time g k S := by
  intro l
  let s := l + TwoRegionControl.apTime
  let t := s + span
  let r := t + TwoRegionControl.apTime
  have gap : s - l = TwoRegionControl.apTime := add_sub_cancel_left ..
  have length : t - s = span := add_sub_cancel_left ..
  have gap' : r - t = TwoRegionControl.apTime := add_sub_cancel_left ..
  have ls : l ≤ s := le_add_of_nonneg_right TwoRegionControl.apTime_pos.le
  have st : s ≤ t := le_add_of_nonneg_right nonneg
  have tr : t ≤ r := le_add_of_nonneg_right TwoRegionControl.apTime_pos.le
  obtain ⟨u, p, e⟩ := visit d gap st gap'
  refine ⟨r, ?_, u, p, ?_⟩
  · rw [show r - l - time = (span - time) + TwoRegionControl.apTime +
      TwoRegionControl.apTime by unfold r t s; abel]
    trop [short]
  · intro range w h
    have sub := Icc_subset_Icc ls tr
    have a := w.connector gap (range.sub le_rfl (st.trans tr)) g
    have b := probe w s t length fun z hz =>
      plays_see (range (sub hz)) d ((h z (sub hz)).trans (e z hz))
    have c := w.connector gap' (range.sub (ls.trans st) le_rfl) k
    simpa using (a.union b (by simp)).union c (by simp)

lemma single (c : Case) : Can 0 (target c.group) (target c.group) {c} :=
  booking (focus c) (pow_nonneg ε_pos.le 3) (by trop []) fun _ _ _ => Watch.inspect c

lemma warmup (k : Fin 6) : Can duration (target k.castSucc) (target k.succ) ∅ :=
  booking (flat (lamp k)) (show 0 ≤ duration by norm_num [duration]) (by simp)
    fun _ _ _ => Watch.daylight k

lemma group (k : Fin 7) : Can 0 (target k) (target k) {c | c.group = k} := by
  suffices ∀ S : Set Case, (∀ c ∈ S, c.group = k) → Can 0 (target k) (target k) S from
    this _ (fun _ h => h)
  intro S
  induction S, (toFinite S) using Set.Finite.induction_on with
  | empty => exact fun _ => empty _
  | @insert c S ne _ ih =>
    intro all
    have h := single c
    rw [all c (mem_insert ..)] at h
    simpa using h.union (ih fun _ hc => all _ (.inr hc)) (by simpa)

lemma groups (k : Fin 7) :
    Can (k.val * duration) 0 (target k) {c | c.group ≤ k} := by
  induction k using Fin.induction with
  | zero => simpa [target_zero] using group 0
  | succ k ih =>
    have h := ih.union (warmup k) (by simp)
    rw [union_empty] at h
    have eq : k.succ.val = k.castSucc.val + 1 := rfl
    have r := h.union (group k.succ)
      (disjoint_left.mpr fun c (hc : c.group ≤ k.castSucc) (he : c.group = k.succ) => by omega)
    have e : {c : Case | c.group ≤ k.succ} =
        {c | c.group ≤ k.castSucc} ∪ {c | c.group = k.succ} := by
      ext c; simp only [mem_ofPred, mem_union]; omega
    rw [e]; simpa [add_mul] using r

/-- Ready dwell input and schedule certificate for any resulting reel. -/
public theorem layout :
    ∃ v : TwoRegionControl.Dwell, v.Good ∧
      ∀ {c : Scene}, c.base.dwell = v → ∀ r : Reel c, MaterialKernel.Illuminates a r.motion := by
  obtain ⟨t, len, u, p, cert⟩ := groups 6 TwoRegionControl.tDwell
  have le : t ≤ TwoRegionControl.tTurn := by
    by_contra! bad
    refine len.not_ge (gap_lower ?_)
    norm_num [TwoRegionControl.tTurn, TwoRegionControl.tDwell, duration] at bad ⊢
    linarith
  obtain ⟨v, both, left, right⟩ := p.join (still le (fun i => home i (by trop [])))
  refine ⟨v, both.good, ?_⟩
  intro c e r
  refine ⟨setup, ?_⟩
  intro k x hx
  let w : Watch := ⟨c, r, x, hx⟩
  have play : Plays w TwoRegionControl.tDwell t u :=
    fun z hz => by rw [show w.scene.base.dwell = v from e]; exact left z hz
  obtain ⟨-, s⟩ := cert (Icc_subset_Icc le_rfl le) w play (by rw [w.zero]; trop [])
  have hit := s.hit (show k.group ≤ 6 from Fin.le_last _)
  refine Watch.schedule (hit.right (Watch.flat_back idle le ?_ k))
  intro z hz
  apply plays_see (Icc_subset_Icc p.le le_rfl hz)
  rw [show w.scene.base.dwell = v from e]
  intro y hy
  rw [right z hz hy, Design.here, idle_final, axesT_axes]
  rfl

end StableCascade.SensingAperture.Prism

end

end OAI.MathematicalPhysics.NavierStokes
