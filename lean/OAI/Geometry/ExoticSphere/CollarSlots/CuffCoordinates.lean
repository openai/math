import OAI.Geometry.ExoticSphere.CollarSlots.ProfilePlacements

/-!
Cuff coordinates identify the vertex compression with the placement defining a leg action.
-/

namespace OAI.Geometry.ExoticSphere

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option genInjectivity false

namespace CollarSlots

open Set Function Filter _root_.Topology
open Manifold.Gluing Manifold.Cutting Manifold.TorusGluing
open Incidence
open Decomposition SlotAction

variable {r : HeightSplitting} {p : SeamDecomposition r} {O : WestComplement p}

namespace Leg

abbrev leg : Set ℝ := Ioo (-(3/4)) 0

abbrev outward : Set ℝ := Ioo (-(3/4)) 2

/-- Turn for changing between slot and leg coordinates. -/
def flip (i : Seam) (s : Slot) : TorusMatrix :=
  if lo s = i then 1 else flipSlot s

def fromJoint (i : Seam) (s : Slot) (w : ℝ) : ℝ :=
  if lo s = i then w-1 else 1-w

def toJoint (i : Seam) (s : Slot) (w : ℝ) : ℝ :=
  if lo s = i then w+1 else 1-w

lemma flip_twice (i s) : flip i s * flip i s = 1 := by
  unfold flip flipSlot
  split
  · rfl
  split <;> rfl

lemma flip_cancel (i s z) : (flip i s).act ((flip i s).act z) = z := by
  rw [← TorusMatrix.mul_act, flip_twice, TorusMatrix.one_act]

lemma flip_det (i s) :
    (flip i s).det = if lo s = i then 1 else -1 := by
  unfold flip flipSlot
  split
  · rfl
  split <;> rfl

lemma from_to (i s w) : fromJoint i s (toJoint i s w) = w := by
  unfold fromJoint toJoint; split <;> ring

lemma to_from (i s w) : toJoint i s (fromJoint i s w) = w := by
  unfold fromJoint toJoint; split <;> ring

lemma compatibleHeight_fromJoint (i s) : CompatibleHeight (flip i s) (fromJoint i s) := by
  unfold fromJoint
  constructor
  · split <;> fun_prop
  · intro x
    rw [flip_det]
    split <;> simp

lemma runs_to (i s) : CompatibleHeight (flip i s) (toJoint i s) := by
  unfold toJoint
  constructor
  · split <;> fun_prop
  · intro x
    rw [flip_det]
    split <;> simp

lemma leg_iff (i s w) : fromJoint i s w ∈ openSlot (.vertex i) s ↔ w ∈ leg := by
  simp only [fromJoint, openSlot, left, right, leg, collarLength]
  split <;> rw [mem_Ioo, mem_Ioo] <;> constructor <;> rintro ⟨_, _⟩ <;>
    constructor <;> linarith

lemma leg_to (i s w) : toJoint i s w ∈ leg ↔ w ∈ openSlot (.vertex i) s := by
  rw [← leg_iff i s, from_to]

lemma slot_iff (i s w) :
    fromJoint i s w ∈ Band ↔ w ∈ Ioo 0 2 := by
  unfold fromJoint
  split <;> constructor <;> rintro ⟨_, _⟩ <;> constructor <;> linarith

lemma fromJoint_mem_aperture {b i s} (hi' : i ∈ live b) (hs : Incident i s) {w}
    (hw : w ∈ outward) : fromJoint i s w ∈ openSlot (.ambient b) s := by
  obtain ⟨l, r⟩ := hw
  cases b <;> simp only [openSlot, left, right, collarLength, fromJoint]
  · by_cases e : hi s = 3
    · rcases hs with h|h
      · rw [ite_eq_left h, ite_eq_left e]
        constructor <;> linarith
      · exact (hi' (h.symm.trans e)).elim
    · rw [ite_eq_right e]
      split <;> constructor <;> linarith
  · split <;> constructor <;> linarith

lemma pointLabel_cuff (W : SlotAtlas O) {i} (d : IncidentSlots i) (z : Angles)
    (h : OpenUnit) (hh : h.val < 3/4) :
    W.pointLabel (.vertex i) (cuff p d z h) =
      .tube d ((flip i d).act z) (fromJoint i d (-h)) := by
  obtain ⟨s,e|e⟩ := d
  · subst i
    simpa [flip, fromJoint, show -h.val-1 = -1-h.val by ring]
      using W.lo_name s z h hh
  · subst i
    let z' := (flip (hi s) s).act z
    have hz : (flipSlot s).act z' = z := by
      have e := flip_cancel (hi s) s z
      change (flip (hi s) s).act z' = z at e
      rwa [flip, ite_eq_right (lo_lt s).ne] at e
    have h' := W.hi_name s z' h hh
    rw [hz] at h'
    simpa [fromJoint, (lo_lt s).ne] using h'

end Leg

namespace Leg
variable {i : Seam}

def bend (i : Seam) (s : Slot) (f : ℝ → ℝ) :=
  fromJoint i s ∘ f ∘ toJoint i s

lemma bend_from (i s f w) :
    bend i s f (fromJoint i s w) = fromJoint i s (f w) := by
  simp only [bend, comp_apply, to_from]

lemma bend_runs (i s) (q : Manifold.Collars.IncreasingDiffeo) :
    CompatibleHeight 1 (bend i s q) := by
  have :=
    (compatibleHeight_fromJoint i s).comp ((CompatibleHeight.profile det_unit q).comp (runs_to i s))
  rwa [TorusMatrix.left_one, flip_twice] at this

lemma bend_admissible {s c} (hs : Incident i s) (hi' : i ∈ vertices c)
    (q : Manifold.Collars.IncreasingDiffeo)
    (hm : MapsTo (fromJoint i s ∘ q) leg (openSlot c s))
    (hg : q.fn =ᶠ[𝓝 (- (3/4) : ℝ)] id) :
    Admissible (.vertex i) c s s 1 (bend i s q) := by
  have eg : bend i s q =ᶠ[𝓝 (fromJoint i s (-(3/4)))] id := by
    rw [← to_from i s (-(3/4))] at hg
    filter_upwards [(runs_to i s).smooth.continuous.continuousAt.eventually hg]
      with w ew
    exact (congrArg _ ew).trans (from_to i s w)
  refine ⟨hs, ?_, bend_runs _ _ q, fun _ hw => hm ((leg_to _ _ _).mpr hw),
    fun _ => ⟨rfl, rfl⟩, ?_, ?_⟩
  · rw [slots_iff (vertices_nonP hi')]
    rcases hs with e|e
    · subst i; left; exact hi'
    · subst i; right; exact hi'
  · rintro (e : lo s = i)
    subst i
    have : -collarLength = fromJoint (lo s) s (-(3/4)) := by norm_num [collarLength,fromJoint]
    exact ⟨hi', this.symm ▸ eg⟩
  · rintro (e : hi s = i)
    subst i
    have : collarLength = fromJoint (hi s) s (-(3/4)) :=
      by norm_num [collarLength,fromJoint,(lo_lt s).ne]
    exact ⟨hi', this.symm ▸ eg⟩

lemma half_exists :
    ∃ q : Manifold.Collars.IncreasingDiffeo, q 0 = -(1/2) ∧ q.fn =ᶠ[𝓝 (- (3/4) : ℝ)] id := by
  obtain ⟨q, l, u, hl, hu, el, eu⟩ := Manifold.Collars.IncreasingDiffeo.refl.splice
    (.translate (-(1/2))) (show -(3/4) < (0 : ℝ) by norm_num)
    (by norm_num [Manifold.Collars.IncreasingDiffeo.refl, Manifold.Collars.IncreasingDiffeo.translate])
  refine ⟨q, (eu _ hu.le).trans (zero_add _), ?_⟩
  filter_upwards [eventually_lt_nhds hl] with x hx
  exact el x hx.le

def halfQ := half_exists.choose

lemma half_zero : halfQ 0 = -(1/2) :=
  half_exists.choose_spec.1

lemma half_id : halfQ.fn =ᶠ[𝓝 (- (3/4) : ℝ)] id :=
  half_exists.choose_spec.2

lemma half_maps (w) : halfQ w ∈ Ioo (-(3/4)) (-(1/2)) ↔ w ∈ leg :=
  halfQ.maps_Ioo (half_id.eq_of_nhds) half_zero _

def clasp (d : IncidentSlots i) : Reparametrization (.vertex i) (.vertex i) where
  heightMap s := if s = d then bend i s halfQ else id
  admissible s hs := by
    split
    · refine bend_admissible hs (by rfl) _ ?_ half_id
      intro x hx
      rw [comp_apply, leg_iff]
      obtain ⟨hl, hr⟩ := (half_maps _).mpr hx
      exact ⟨hl, by linarith⟩
    · exact Admissible.refl hs

lemma clasp_here (d : IncidentSlots i) :
    (clasp d).heightMap d = bend i d halfQ :=
  ite_eq_left rfl

lemma clasp_else (d : IncidentSlots i) {s : Slot} (h : s ≠ d) :
    (clasp d).heightMap s = id :=
  ite_eq_right h

def halfTorusCylinder (i : Seam) (s : Slot) (w : ℝ) :=
  fromJoint i s ((w-1)/4)

lemma half_admissible (d : IncidentSlots i) :
    Admissible .band (.vertex i) 0 d (flip i d) (halfTorusCylinder i d) := by
  refine .torusCylinder d.prop ?_ ?_
  · have f : CompatibleHeight 1 (fun w : ℝ => (w-1)/4) := by
      refine ⟨by fun_prop, fun x => ?_⟩
      norm_num [det_unit]
    have := (compatibleHeight_fromJoint i d).comp f
    rw [TorusMatrix.right_one] at this
    exact this
  · rintro w ⟨l, r⟩
    rw [halfTorusCylinder, leg_iff]
    exact ⟨by linarith, by linarith⟩

lemma clasp_lt (d : IncidentSlots i) {wv wp}
    (hv : wv ∈ openSlot (.vertex i) d) (hp : wp ∈ Band) :
    if lo d = i then
      (clasp d).heightMap d wv < halfTorusCylinder i d wp
    else
      halfTorusCylinder i d wp < (clasp d).heightMap d wv := by
  have hv' := ((half_maps _).mpr ((leg_to ..).mpr hv)).2
  obtain ⟨hp, _⟩ := hp
  rw [clasp_here, bend, halfTorusCylinder, comp_apply, comp_apply]
  unfold fromJoint
  split <;> linarith

def quarterGap (w : Band) : OpenUnit := ⟨(1-w.val)/4, by
  obtain ⟨l,r⟩ := w.prop; exact ⟨by linarith,by linarith⟩⟩

lemma quarterGap_lt (w) : (quarterGap w).val < 3/4 := by
  obtain ⟨l, _⟩ := w.prop; dsimp [quarterGap]; linarith

end Leg

namespace SlotAtlas
open Leg

variable (W : SlotAtlas O) {i : Seam}

def armInclusion (d : IncidentSlots i) :
    Manifold.Collars.OrientedEmbedding (vertex p i).inside (vertex p i).inside :=
  W.stretch (clasp d)

def halfCollarEmbedding (d : IncidentSlots i) :
    Manifold.Collars.OrientedEmbedding torusCylinder.inside (vertex p i).inside :=
  W.reparametrizeTube (half_admissible d)

lemma halfCollarEmbedding_pointLabel (d : IncidentSlots i) (z w) :
    W.pointLabel (.vertex i) ((W.halfCollarEmbedding d).f (z, w)) =
      .tube d ((flip i d).act z) (halfTorusCylinder i d w) :=
  (W.reparametrizeTube_realizesSlot (half_admissible d)).tube (W.torusCylinder_name z w)

lemma placements_disjoint (d : IncidentSlots i) :
    Disjoint (range (W.armInclusion d).f) (range (W.halfCollarEmbedding d).f) := by
  rw [disjoint_right]
  rintro _ ⟨⟨z, w⟩, rfl⟩ hx
  obtain ⟨a, ha, h⟩ := (W.range_stretch (clasp d) _).mp hx
  rw [halfCollarEmbedding_pointLabel] at h
  cases a with
  | core _ _ => cases h
  | tube s z' w' =>
    simp only [Reparametrization.mapLabel, PointLabel.tube.injEq] at h
    obtain ⟨rfl, _, he⟩ := h
    have := clasp_lt d ha.2 w.prop
    rw [he] at this
    simp at this

lemma halfCollarEmbedding_cuff (d : IncidentSlots i) (z w) :
    (W.halfCollarEmbedding d).f (z, w) = cuff p d z (quarterGap w) := by
  apply W.pointLabel_inj (.vertex i)
  rw [halfCollarEmbedding_pointLabel, pointLabel_cuff W d z (quarterGap w) (quarterGap_lt w)]
  rw [halfTorusCylinder, show - (quarterGap w).val = (w.val-1)/4 by dsimp [quarterGap]; ring]

lemma placements_chamber (d : IncidentSlots i) (z) (w : Band) :
    ∃ h : Half, h.val = (1-w.val)/4 ∧
      (vertex p i).interiorInclusion ((W.halfCollarEmbedding d).f (z, w)) =
        (vertex p i).collar ((p.seamBoundary i).chart d z) h := by
  rw [halfCollarEmbedding_cuff]
  exact ⟨toHalf (quarterGap w), rfl, (vertex p i).body.map_innerCollar _⟩

lemma armInclusion_cuff (d : IncidentSlots i) (z : Angles) (h : OpenUnit)
    (hh : h.val < 3/4) :
    ∃ h' : OpenUnit, h'.val < 3/4 ∧ h'.val = -halfQ (-h.val) ∧
      (W.armInclusion d).f (cuff p d z h) = cuff p d z h' := by
  have ht : -h.val ∈ leg := ⟨by linarith, neg_lt_zero.mpr h.prop.1⟩
  obtain ⟨l, r⟩ := (half_maps _).mpr ht
  let h' : OpenUnit := ⟨-halfQ (-h.val), by constructor <;> linarith⟩
  refine ⟨h', by dsimp [h']; linarith, rfl, W.pointLabel_inj (.vertex i) ?_⟩
  rw [armInclusion, pointLabel_stretch, pointLabel_cuff W _ _ _ hh,
    pointLabel_cuff W _ _ h' (by dsimp [h']; linarith)]
  rw [Reparametrization.mapLabel, clasp_here, bend_from]
  rw [show -h'.val = halfQ (-h.val) from neg_neg _]

lemma armInclusion_else (d : IncidentSlots i) {x}
    (hx : ∀ z (h : OpenUnit), h.val < 3/4 → x ≠ cuff p d z h) :
    (W.armInclusion d).f x = x := by
  apply W.pointLabel_inj (.vertex i)
  rw [armInclusion, pointLabel_stretch]
  have hv := W.pointLabel_valid (.vertex i) x
  cases he : W.pointLabel (.vertex i) x with
  | core _ _ => rfl
  | tube s z w =>
    by_cases e : s = d
    · subst s
      rw [he] at hv
      obtain ⟨l, r⟩ := (leg_to ..).mpr hv.2
      let h : OpenUnit := ⟨-toJoint i d w, by constructor <;> linarith⟩
      have hh : h.val < 3/4 := by dsimp [h]; linarith
      exfalso
      apply hx ((flip i d).act z) h hh
      apply W.pointLabel_inj (.vertex i)
      rw [he, pointLabel_cuff W _ _ _ hh, flip_cancel,
        show -h.val = toJoint i d w from neg_neg _, from_to]
    · rw [Reparametrization.mapLabel, clasp_else d e]; rfl

lemma armInclusion_commutes (d : IncidentSlots i)
    (g : (vertex p i).inside.X → (vertex p i).inside.X)
    (hg : Injective g)
    (m : Angles → Angles) (hm : Surjective m)
    (act : ∀ z (h : OpenUnit), h.val < 3/4 → g (cuff p d z h) = cuff p d (m z) h)
    (x) :
    (W.armInclusion d).f (g x) = g ((W.armInclusion d).f x) := by
  by_cases hx : ∀ z (h : OpenUnit), h.val < 3/4 → x ≠ cuff p d z h
  · rw [W.armInclusion_else d hx]
    apply W.armInclusion_else
    intro z h hh
    obtain ⟨z, rfl⟩ := hm z
    rw [← act z h hh]
    exact hg.ne (hx z h hh)
  push Not at hx
  obtain ⟨z, h, hh, rfl⟩ := hx
  obtain ⟨h', hh', eh, e⟩ := W.armInclusion_cuff d z h hh
  obtain ⟨k, _, ek, f⟩ := W.armInclusion_cuff d (m z) h hh
  obtain rfl : h' = k := Subtype.ext (eh.trans ek.symm)
  rw [act z h hh, f, e, act z h' hh']

end SlotAtlas
end CollarSlots

end

end OAI.Geometry.ExoticSphere
