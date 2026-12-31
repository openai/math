module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Kit.Encounter.Pilot
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcDot
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcEstCLM
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcEstPi
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcMVT
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.VDom
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcXLemmas
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Gauge.Adm
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoRaySize
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Kit.Spacing

/-!
# Comparing chords from a common event

Sharpening encounter estimates
from power- to width-scale at the visited vertices.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Kit.Encounter

set_option autoImplicit false

@[expose] public section
noncomputable section

open scoped Dominance VDom

open Ep Kit Set
open scoped Accelerate FastAdditive

/-! ## Comparing chords

For rays leaving the same point (up to width errors) in different
directions, an encounter at width scale is only possible within width
time of launch.

More precisely each chord is traversed in a possibly different clock.
But the velocity normalized in cylinder time stays close to a certain
reference ray velocity for the entire (very short) traversal. Test the
chords against the covector of the ray that travels for shorter time.
-/

/-- Abstract description of a chord from `e` to `x` in duration `w`.
After projection by any (subpower-bounded) covector, we have a secant
formula up to width errors (`Bd d`); the slope is bounded below
at unit scale (up to subpowers) iff that's true of the same
projection of the reference velocity.
Use a scalar mean value theorem, sampling one intermediate time that
can depend on the covector. See `of_curve`. -/
structure Trace (g : ℋ (Mat 4)) (e x : ℋ (X 4)) (w : ℋ ℝ) (p : ℋ (X 3)) (d : ℝ) : Prop where
  unit : Ev (len p = 1)
  scalar (L : ℋ (X 4 →L[ℝ] ℝ)) : K.Bd 0 L →
    ∃ r : ℋ ℝ, (K.Lo 0 r ↔ K.Lo 0 (L (vector g p))) ∧ K.Bd d (L x - L e - r * w)

namespace Trace

variable {g : ℋ (Mat 4)} {e x y : ℋ (X 4)} {w u : ℋ ℝ} {p q : ℋ (X 3)} {d : ℝ}

private lemma test_est {L : ℋ (X 4 →L[ℝ] ℝ)} (hb : K.Bd 0 L)
    (h : K.Bd d (x - y)) : K.Bd d (L x - L y) := by
  simpa only [map_sub, zero_add] using hb.clm_apply h

lemma of_curve (hp : Ev (len p = 1)) (F : ℋ (ℝ → X 4)) (a b : ℋ ℝ)
    (ha : K.Bd d (F a - e)) (hb : K.Bd d (F b - x))
    (tan : ∀ t : ℋ ℝ, Ev (t ∈ uIcc a b) →
      ∃ (v : ℋ (X 4)) (s : ℋ ℝ), Close v (vector g p) ∧ K.Mag 0 s ∧
        Ev (HasDerivAt F (s • v) t)) :
    Trace g e x (b - a) p d := by
  refine ⟨hp, fun L hL => ?_⟩
  have hd : Ev (∀ t ∈ uIcc a b, HasDerivAt (L ∘ F) (L (deriv F t)) t) := by
    refine Ev.forall_iff.mpr fun t => Ev.imp_iff.mpr fun ht => ?_
    obtain ⟨_, _, _, _, h⟩ := tan t ht
    evt [h] with h
    rw [h.deriv]
    exact L.hasFDerivAt.comp_hasDerivAt t h
  obtain ⟨t, ht⟩ := Ev.exists_iff.mp (hd.mono fun h => mvt_uIcc h)
  refine ⟨L (deriv F t), ?_, ?_⟩
  · obtain ⟨v, s, hv, hs, h⟩ := tan t (ht.mono And.left)
    have he : Ev (L (deriv F t) = s * L v) := h.mono fun h => by rw [h.deriv, map_smul]; rfl
    have hv' : ¬ K.Lo 0 (L v - L (vector g p)) := by
      vdom [hL, hv, Ev.all (fun [_] => L.le_opNorm (v - vector g p))]
    constructor <;> intro h <;> dominance only [h, hv', he, hs]
  · simp only [Function.comp_apply] at ht
    vdom -operators -products [ht.mono And.right, test_est hL ha, test_est hL hb]

lemma unit_mag (hp : Ev (len p = 1)) : K.Mag 0 p :=
  .of_len (by dominance only [hp])

private lemma separates (hp : Ev (len p = 1)) (hq : Ev (len q = 1))
    (hg : K.g.Adm g) (h : K.Lo 0 (dist p q)) :
    ∃ L : ℋ (X 4 →L[ℝ] ℝ), K.Bd 0 L ∧
      (¬ K.Lo 0 (L (vector g p))) ∧ K.Lo 0 (L (vector g q)) := by
  let L : ℋ (X 4 →L[ℝ] ℝ) := dotCLM _ (Ray.cov g 0 p)
  have hz : K.g.Dom (L (vector g p)) (dist p p ^ 2) := (hg.angle_gap (hp.and hp)).1
  have ht : K.g.Dom (dist p q ^ 2) (L (vector g q)) := (hg.angle_gap (hp.and hq)).2
  refine ⟨L, ?_, by vdom [hz], by dominance only [h, ht]⟩
  have hp' := (unit_mag hp).1
  have hc : K.Bd 0 (Ray.cov g 0 p) := .cons (by dominance only [hg.ham p, hp']) hp'
  have hb : K.Bd 0 (dotCLM (Fin 4)) := by dominance only
  simpa only [zero_add] using hb.clm_apply hc

private lemma narrow_aux (hx : Trace g e x w p d) (hy : Trace g e y u q d)
    (hg : K.g.Adm g) (hpq : K.Lo 0 (dist p q)) (hxy : K.Bd d (x - y))
    (hwu : K.g.Dom w ‖u‖) : K.Bd d u := by
  obtain ⟨L, hL, hp, hq⟩ := separates hx.unit hy.unit hg hpq
  obtain ⟨r, hr, h1⟩ := hx.scalar L hL
  obtain ⟨s, hs, h2⟩ := hy.scalar L hL
  have h3 : K.Bd d (r * w - s * u) := by
    vdom -products -operators [h1, h2, test_est hL hxy]
  dominance only [h3, hwu, mt hr.mp hp, hs.mpr hq]

lemma narrow (hx : Trace g e x w p d) (hy : Trace g e y u q d)
    (hg : K.g.Adm g) (hpq : K.Lo 0 (dist p q)) (hxy : K.Bd d (x - y)) :
    K.Bd d w ∧ K.Bd d u := by
  by_cases h : K.g.Dom w ‖u‖
  · have h' := narrow_aux hx hy hg hpq hxy h
    exact ⟨by dominance only [h, h'], h'⟩
  · have h' := narrow_aux hy hx hg (by vdom [hpq]) (by vdom [hxy]) (by dominance only [h])
    exact ⟨h', by dominance only [h, h']⟩

end Trace

/-! ## Rays in ducts -/

lemma vector_close {g g' : ℋ (Mat 4)} (hg : K.g.Adm g) (hg' : K.g.Adm g')
    {p p' : ℋ (X 3)} (hp : Ev (len p = 1)) (hp' : Ev (len p' = 1))
    (h : Close g g') (h' : Close p p') :
    Close (vector g p) (vector g' p') := by
  apply cons_close (by vdom)
  vdom [h, h', (hg.direction_lip hg' (Trace.unit_mag hp) (Trace.unit_mag hp')).2]

section
variable [Epoch] [Background]

lemma station_adm (x : ℋ (X 4)) : K.g.Adm (stationI x) := by
  obtain ⟨ht, hs⟩ := Ray.dom_of_regular (P := K.g) station_reg x
  exact (Ray.dom_of_size ht hs).1

lemma station_close {x y : ℋ (X 4)} (h : Close x y) :
    Close (stationI x) (stationI y) := by
  vdom [h, Ray.lip_of_regular (P := K.g) station_reg x y]

end

variable [Epoch] {p : ℋ Port} {i : ℋ ℤ} {x : ℋ (X 4)}
local notation "D" => duct p i

/-- At birth or on the final portion. Here the local track
is always described by a stem. -/
def Spur (p : ℋ Port) (i : ℋ ℤ) (T : ℋ ℝ) : Prop :=
  Ev (T = birth i) ∨ Ev (birth (i + board.shift p) ≤ T)

/-- Duct contact at a common event; accurate enough to launch chords. -/
structure Anchor (p : ℋ Port) (i : ℋ ℤ) (e : ℋ (X 4)) (T : ℋ ℝ) : Prop
    extends Pilot p i where
  here : Duct.Here (duct p i) (X.cons T 0)
  center : K.Bd (-a) ((duct p i).emb (X.cons T 0) - e)
  spur : Spur p i T

namespace Anchor

variable {e : ℋ (X 4)} {T : ℋ ℝ} {d : ℝ} (h : Anchor p i e T)
include h

lemma close_x (hc : Close x e) : Close (x 0) T := by
  have h' := (h.good.clear.sound h.here).clock
  simp only [Duct.cyl, X.cons_zero] at h'
  vdom! [hc, h.center, a_pos, h']

lemma path (hx : Duct.Inside D x) {s : ℋ ℝ}
    (hs : Ev (s ∈ uIcc T ((D).time x))) :
    Duct.Here D (X.cons s ((D).labels x)) :=
  hx.here.time_between h.here (hs.mono fun h => uIcc_comm T ((D).time x) ▸ h)

omit h in
lemma endpoint (hx : Duct.Inside D x) :
    Ev ((D).emb (X.cons ((D).time x) ((D).labels x)) = x) := by
  simpa only [Duct.time, Duct.labels, X.cons_tail] using hx.eq

lemma travel {s : ℋ ℝ} {l : ℋ (X 3)} (hs : Duct.Here D (X.cons s l)) :
    K.g.Dom ((D).emb (X.cons s l) - e) (max (K.val ^ (-a)) (max ‖s - T‖ ‖l‖)) := by
  vdom! [cons s T l 0, h.good.clear.lip h.here hs, h.center]

lemma width_x (hx : Duct.Inside D x) (hd : -a ≤ d) (hl : K.Bd d ((D).labels x))
    (ht : K.Bd d ((D).time x - T)) : K.Bd d (x - e) := by
  vdom [h.travel (h.path hx (Ev.all right_mem_uIcc)), hd, hl, ht, endpoint hx]

variable [Background]

lemma local_cast :
    ∃ c : ℋ Cast, ∀ x : ℋ (X 4), Duct.Inside D x → Close x e → Follow p i x c (x 0) := by
  rcases h.spur with ht | ht
  · exact ⟨_, fun _ hx hc => h.early hx (by vdom [ht, h.close_x hc])⟩
  · obtain ⟨_, -, -, -, hf⟩ := h.final_stem
    exact ⟨_, fun _ hx hc => hf _ hx (by vdom [ht, h.close_x hc])⟩

lemma dir_close {y : ℋ (X 4)} (hx : Duct.Inside D x) (hy : Duct.Inside D y)
    (h1 : Close x e) (h2 : Close y e) : Close (dir p i x) (dir p i y) := by
  obtain ⟨_, hf⟩ := h.local_cast
  have ht : Close (x 0) (y 0) := by vdom [h.close_x h1, h.close_x h2]
  have f := hf x hx h1
  vdom [(Background.spacing.cast_close f.here.ok ht).2, f.angle, (hf _ hy h2).angle]

/-- Use the duct clock and chord ending at `x`, starting at reference time
`T`. All along this short chord we have geometric control: nearby
velocity, normalized in cylinder time, is predicted by the same local
cast (and by `x`'s direction). -/
lemma trace {g : ℋ (Mat 4)} (hg : K.g.Adm g)
    (hgap : ∀ y : ℋ (X 4), Close y e → Close (ER.tensor g0 y) g)
    (hx : Duct.Inside D x) (hc : Close x e) (hd : -a ≤ d)
    (hl : K.Bd d ((D).labels x)) :
    Trace g e x ((D).time x - T) (dir p i x) d := by
  refine Trace.of_curve (h.dir_unit hx) (fun t => (D).emb (X.cons t ((D).labels x))) T _
    (by vdom [h.travel (h.path hx (Ev.all left_mem_uIcc)), hd, hl])
    (by vdom [endpoint hx]) ?_
  intro t ht
  have hq := h.path hx ht
  have hs := h.good.clear.sound hq
  let y : ℋ (X 4) := (D).emb (X.cons t ((D).labels x))
  have hy : Duct.Inside D y := h.good.clear.inside hq
  have hc' : Close y e := by
    simp only [mem_uIcc] at ht
    unfold y
    vdom [h.travel hq, h.close_x hc, h.clock hx, h.thin hx, ht, a_pos]
  have hadm : K.g.Adm (ER.tensor g0 y) :=
    ⟨hs.works.mono fun h => h.temporal, by unfold y; dominance only [hs.temporal]⟩
  exact ⟨_, _, vector_close hadm hg (h.dir_unit hy) (h.dir_unit hx)
    (hgap _ hc') (h.dir_close hy hx hc' hc), hs.speed, h.deriv hq⟩

end Anchor

end
end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Kit.Encounter
