module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Bichar.Ray
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.JGrow
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Rig.RigMCoreFlightDefs
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Rig.RigMCoreZoom
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.Implicit
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.UltraChord

/-!
# Ray comparison along a controlled flight (interface)

Mild growth assumptions on the linearized transport along one flight (the
Bounds test) let us control the ray flow between all points on the flight,
including under perturbations. See Mb, Mj2 and Ml3.2; this works up to the
finite stop.

* `Trail` and `Hop`: the propagation and local flow bounds. `Arc` takes
  the subpower cost, as used along the long archives.
* `TrailTheory` constructs these. No deep-scale assumption required.

The geometry is in physical coordinates; momentum measured in reciprocal
units, always nonzero. Ray over `Cyl.X`.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Rig.Flight

set_option autoImplicit false
@[expose] public section
noncomputable section

open scoped VacuumCollapse.Extensions.Matrix Ultra.Grow Ultra.JGrow

open Ultra Bichar Set Filter
open scoped Matrix.Norms.Elementwise FastInstances FastInstances.Elementwise Topology
sb_fix_matrix

/-! ## Following a ray -/

def mom (g : Met) (x : V 4) (p : V 3) (q : ℝ) : V 3 :=
  (ray g (x 0) (sp x, p) q).2

def Reach (g : Met) (x : V 4) (p : V 3) (q : ℝ) : Prop :=
  Through g Cyl.X (x 0) (sp x,p) q

section

variable {g : Met} {x : V 4} {p : V 3} {q a b : ℝ}

lemma pos_time : pos g x p q 0 = q := rfl
lemma pos_start : pos g x p (x 0) = x := by simp [pos]
lemma mom_start : mom g x p (x 0) = p := by simp [mom]

lemma phase_eq :
    (sp (pos g x p q), mom g x p q) = ray g (x 0) (sp x, p) q := by
  simp [pos,mom]

namespace Reach

variable (hq : Reach g x p q)
include hq

lemma through : Through g Cyl.X (x 0) (sp x,p) q := hq
lemma lives : Lives g (x 0) (sp x,p) q := hq.through.lives
lemma start : x ∈ Cyl.X := by simpa using hq.through.start
lemma finish : pos g x p q ∈ Cyl.X := hq.through.finish
lemma regular : Regular g x := by simpa using hq.lives.start.1
lemma nonzero : p ≠ 0 := hq.lives.start.2

lemma sub (ha : a ∈ uIcc (x 0) q) : Reach g x p a := hq.through.sub ha

lemma mem (ha : a ∈ uIcc (x 0) q) : pos g x p a ∈ Cyl.X := (hq.sub ha).finish

lemma reverse : Reach g (pos g x p q) (mom g x p q) (x 0) := by
  rw [Reach, pos_time, phase_eq]
  exact hq.through.rev

lemma trans (ha : Reach g (pos g x p q) (mom g x p q) a) : Reach g x p a := by
  rw [Reach, pos_time, phase_eq] at ha
  exact hq.through.trans ha

lemma changeStart (ha : Reach g x p a) : Reach g (pos g x p q) (mom g x p q) a := by
  rw [Reach, pos_time, phase_eq]
  exact hq.through.changeStart ha.through

lemma restrict (ha : a ∈ uIcc (x 0) q) (hb : b ∈ uIcc (x 0) q) :
    Reach g (pos g x p a) (mom g x p a) b :=
  (hq.sub ha).changeStart (hq.sub hb)

lemma pos_go (ha : Reach g x p a) :
    pos g (pos g x p q) (mom g x p q) a = pos g x p a := by
  rw [pos, pos_time, phase_eq, hq.lives.comp ha.lives]
  rfl

lemma mom_go (ha : Reach g x p a) :
    mom g (pos g x p q) (mom g x p q) a = mom g x p a := by
  rw [mom, pos_time, phase_eq, hq.lives.comp ha.lives]
  rfl

lemma pos_back : pos g (pos g x p q) (mom g x p q) (x 0) = x :=
  (hq.pos_go (hq.sub left_mem_uIcc)).trans pos_start

lemma mom_back : mom g (pos g x p q) (mom g x p q) (x 0) = p :=
  (hq.mom_go (hq.sub left_mem_uIcc)).trans mom_start

lemma deriv :
    HasDerivAt (pos g x p) (tang (g (pos g x p q)) (mom g x p q)) q :=
  hq.lives.base_deriv

end Reach

lemma reach_smul (ha : 0 < a) :
    Reach g x (a • p) q ↔ Reach g x p q :=
  through_rescale (e := (sp x,p)) ha

lemma Reach.smul (h : Reach g x p q) (ha : 0 < a) : Reach g x (a • p) q :=
  (reach_smul ha).mpr h

lemma pos_smul (ha : 0 < a) : pos g x (a • p) q = pos g x p q := by
  change tx q (ray g _ (rescale a (sp x,p)) q).1 = _
  rw [ray_rescale ha]
  rfl

lemma mom_smul (ha : 0 < a) : mom g x (a • p) q = a • mom g x p q :=
  congrArg Prod.snd (ray_rescale (e := (sp x,p)) ha)

end

/-! ## The endpoint and sub-flight estimates -/

/-- Endpoint scale. -/
def radius (g : Met) (x : V 4) (p : V 3) (q : ℝ) : ℝ :=
  rad (pos g x p q)

/-- A ray propagates from `x` to time `q` with controlled endpoint jets.
Input perturbations in local units. Momentum has dimension length⁻¹.
Photons keep controlled frequency (including lower bound) in these units. -/
structure Hop (β : Budget) (g : Hy Met) (x : Hy (V 4)) (p : Hy (V 3)) (q : Hy ℝ) : Prop where
  baseBand : rad x * rad p ≐[β] 1
  endBand : radius g x p q * rad (mom g x p q) ≐[β] 1
  nearby {x' : Hy (V 4)} {p' : Hy (V 3)} {q' : Hy ℝ} :
    ‖x' - x‖ ≺[β] rad x → ‖p' - p‖ ≺[β] (rad x)⁻¹ →
    q' - q ≺[β] radius g x p q →
    Ev (Reach g x' p' q')
  steady {β' : Budget} : β ≤ β' →
    ∀ {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
      {X : Hy (E → V 4)} {P : Hy (E → V 3)} {Q : Hy (E → ℝ)} {z : Hy E},
      ‖X z - x‖ ≺[β] rad x → ‖P z - p‖ ≺[β] (rad x)⁻¹ →
      Q z - q ≺[β] radius g x p q →
      AllJetAt β' (rad x) X z → AllJetAt β' (rad x)⁻¹ P z →
      AllJetAt β' (radius g x p q) Q z →
      AllJetAt β' (radius g x p q) (fun t => pos g (X t) (P t) (Q t)) z ∧
        AllJetAt β' (radius g x p q)⁻¹ (fun t => mom g (X t) (P t) (Q t)) z

structure Trail (β : Budget) (g : Hy Met) (x : Hy (V 4)) (p : Hy (V 3)) (q : Hy ℝ) : Prop
    extends Hop β g x p q where
  part {a b : Hy ℝ} :
    Ev (a ∈ uIcc (x 0) q) → Ev (b ∈ uIcc (x 0) q) →
    Hop β g (pos g x p a) (mom g x p a) b

abbrev Arc [Zoom] := Trail Zoom.subp

variable {β β' : Budget} {g : Hy Met} {x x' : Hy (V 4)} {p p' : Hy (V 3)} {q q' : Hy ℝ}

namespace Hop

variable (h : Hop β g x p q)
include h

lemma mono (le : β ≤ β') : Hop β' g x p q where
  baseBand := by ugrow [h.baseBand, le]
  endBand := by ugrow [h.endBand, le]
  nearby hx hp hq := h.nearby (by ugrow [le, hx]) (by ugrow [le, hp]) (by ugrow [le, hq])
  steady hl _ _ _ _ _ _ _ hx hp hq :=
    h.steady (le.trans hl) (by ugrow [le, hx]) (by ugrow [le, hp]) (by ugrow [le, hq])

lemma start_pos : Ev (0 < rad x) := by
  ugrow [h.baseBand, show Ev (0 ≤ rad x) from .of_forall (rad_nonneg _)]

lemma end_pos : Ev (0 < radius g x p q) := by
  ugrow [h.endBand, show Ev (0 ≤ radius g x p q) from .of_forall (rad_nonneg _)]

lemma reach : Ev (Reach g x p q) := by
  apply h.nearby
  · simp only [sub_self, norm_zero]
    ugrow [h.start_pos]
  · simp only [sub_self, norm_zero]
    ugrow [h.start_pos]
  · ugrow [h.end_pos]

lemma plot {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {X : Hy (E → V 4)} {P : Hy (E → V 3)} {Q : Hy (E → ℝ)} {z : Hy E}
    (hx : Ev (X z = x)) (hp : Ev (P z = p)) (hq : Ev (Q z = q)) :
    AllJetAt β (rad x) X z → AllJetAt β (rad x)⁻¹ P z →
    AllJetAt β (radius g x p q) Q z →
    AllJetAt β (radius g x p q) (fun t => pos g (X t) (P t) (Q t)) z ∧
      AllJetAt β (radius g x p q)⁻¹ (fun t => mom g (X t) (P t) (Q t)) z := by
  apply h.steady le_rfl
  · ugrow [show Ev (‖X z - x‖ = 0) from hx.mono (by intro _ e; simp [e]), h.start_pos]
  · ugrow [show Ev (‖P z - p‖ = 0) from hp.mono (by intro _ e; simp [e]), h.start_pos]
  · ugrow [hq, h.end_pos]

lemma base_sizes : ‖x‖ ≲[β] rad x ∧ ‖p‖ ≲[β] (rad x)⁻¹ ∧ q ≲[β] radius g x p q := by
  ugrow [show Ev (‖x‖ ≤ rad x ∧ ‖p‖ ≤ rad p ∧ |q| ≤ radius g x p q)
         from .of_forall ⟨norm_le_rad _, norm_le_rad _, (norm_le_pi_norm (pos g x p q) 0).trans (norm_le_rad _)⟩, h.baseBand]

omit h
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {e : Hy ℝ}

private lemma bridge {u v : Hy E} {a : Hy ℝ}
    (hu : ‖u‖ ≲[β] a) (hv : ‖v - u‖ ≲[β] e*a) (ha : Ev (0 < a)) :
    ∃ f : Hy (ℝ → E), Ev (f 0 = u) ∧ Ev (f e = v) ∧ ∀ t : Hy ℝ, t ≺[β] 1 →
      ‖f t - u‖ ≺[β] a ∧ AllJetAt β a f t := by
  refine ⟨fun t => u + t • (e⁻¹ • (v-u)), .of_forall (by simp), ?_, fun t ht => ⟨?_,?_⟩⟩
  · filter_upwards [show Ev (e = 0 → ‖v-u‖ = 0) from ev_imp.mpr fun h => by ugrow [hv,h]] with _ he
    by_cases h : e = 0
    · have := norm_eq_zero.mp (he h)
      rw [sub_eq_zero.mp this]
      simp
    rw [smul_inv_smul₀ h, add_sub_cancel]
  · simp only [add_sub_cancel_left, norm_smul]
    ugrow [hv, ht, ha]
  · have : ‖e⁻¹ • (v-u)‖ ≲[β] a := by simp only [norm_smul]; ugrow [hv]
    jgrow [this, ht, hu]

lemma lip {f : Hy (ℝ → E)} {a : Hy ℝ} (he : e ≺[β] 1)
    (hj : ∀ t : Hy ℝ, t ≺[β] 1 → AllJetAt β a f t) :
    ‖f e - f 0‖ ≲[β] e * a := by
  let g' : Hy (ℝ → E) := fun t => a⁻¹ • f t
  have h := lip_of_halo_jet (b := β) (f := g') (x := 0) (y := e) (fun t ht =>
    (show AllJetAt β 1 g' t by unfold g'; jgrow [hj t (by ugrow [ht])]) 1)
    (by ugrow [he])
  simp only [g', ← smul_sub, norm_smul] at h
  ugrow [h, (hj 0 (by ugrow [])).val, (hj e he).val,
    show Ev (‖f e - f 0‖ ≤ ‖f e‖ + ‖f 0‖) from .of_forall (norm_sub_le ..)]

include h

lemma follow (he : e ≺[β] 1)
    (hx : ‖x'-x‖ ≲[β] e * rad x) (hp : ‖p'-p‖ ≲[β] e * (rad x)⁻¹)
    (hq : q'-q ≲[β] e * radius g x p q) :
    ‖pos g x' p' q' - pos g x p q‖ ≲[β] e * radius g x p q ∧
      ‖mom g x' p' q' - mom g x p q‖ ≲[β] e * (radius g x p q)⁻¹ := by
  obtain ⟨X,x0,xe,bx⟩ := bridge h.base_sizes.1 hx h.start_pos
  obtain ⟨P,p0,pe,bp⟩ := bridge h.base_sizes.2.1 hp (by ugrow [h.start_pos])
  obtain ⟨Q,q0,qe,bq⟩ := bridge (E := ℝ) (u := q) (v := q') h.base_sizes.2.2.abs hq.abs h.end_pos
  have k := fun (t : Hy ℝ) (ht : t ≺[β] 1) => h.steady (X := X) (P := P) (Q := Q) (z := t) le_rfl
    (bx t ht).1 (bp t ht).1 (by ugrow [(bq t ht).1])
    (bx t ht).2 (bp t ht).2 (bq t ht).2
  constructor
  · refine Budget.Bound.trans (.of_ev_eq ?_)
      (lip (f := fun t => pos g (X t) (P t) (Q t)) he fun t ht => (k t ht).1)
    filter_upwards [x0,xe,p0,pe,q0,qe] with _ x0 xe p0 pe q0 qe
    rw [x0,xe,p0,pe,q0,qe]
  · refine Budget.Bound.trans (.of_ev_eq ?_)
      (lip (f := fun t => mom g (X t) (P t) (Q t)) he fun t ht => (k t ht).2)
    filter_upwards [x0,xe,p0,pe,q0,qe] with _ x0 xe p0 pe q0 qe
    rw [x0,xe,p0,pe,q0,qe]

lemma follow_near
    (hx : ‖x'-x‖ ≺[β] rad x) (hp : ‖p'-p‖ ≺[β] (rad x)⁻¹)
    (hq : q'-q ≺[β] radius g x p q) :
    ‖pos g x' p' q' - pos g x p q‖ ≺[β] radius g x p q ∧
      ‖mom g x' p' q' - mom g x p q‖ ≺[β] (radius g x p q)⁻¹ := by
  obtain ⟨e,he,hx,hp,hq⟩ : ∃ e : Hy ℝ, e ≺[β] 1 ∧ ‖x'-x‖ ≲[β] e * rad x ∧
      ‖p'-p‖ ≲[β] e * (rad x)⁻¹ ∧ q'-q ≲[β] e * radius g x p q := by
    use ‖x'-x‖ / rad x + ‖p'-p‖ * rad x + |q'-q| / radius g x p q
    ugrow [hx, hp, hq, h.start_pos, h.end_pos]
  ugrow [he, h.follow he hx hp hq, h.end_pos]

omit h
lemma radial {n : ℕ} (x : Hy (V n)) :
    ‖x‖ ≐ rad x := by
  ugrow [show Ev (‖x‖ ≤ rad x ∧ rad x ≤ √n * ‖x‖)
    from .of_forall ⟨norm_le_rad _, rad_le _⟩]

lemma change_rad {n : ℕ} {x y : Hy (V n)} (hy : ‖y-x‖ ≺[β] rad x) :
    rad y ≐[β] rad x := by
  have h : Ev (|rad y - rad x| ≤ rad (y-x)) := .of_forall (abs_rad_sub_rad_le ..)
  ugrow [radial (y-x), h, hy]

omit [NormedSpace ℝ E] in
lemma drift {u v w : Hy E} {a b : Hy ℝ}
    (hu : ‖v-u‖ ≺[β] a) (hv : ‖w-v‖ ≺[β] b) (hb : b ≐[β] a) :
    ‖w-u‖ ≺[β] a := by
  ugrow [hu,hv,hb,
    show Ev (‖w-u‖ ≤ ‖w-v‖ + ‖v-u‖) from .of_forall (norm_sub_le_norm_sub_add_norm_sub ..)]

lemma drift' {u v w a b : Hy ℝ}
    (hu : v-u ≺[β] a) (hv : w-v ≺[β] b) (hb : b ≐[β] a) :
    w-u ≺[β] a := by
  ugrow [hu,hv,hb,
    show Ev (w-u = w-v+(v-u)) from .of_forall (sub_add_sub_cancel ..).symm]

include h

lemma rebase
    (hx : ‖x'-x‖ ≺[β] rad x) (hp : ‖p'-p‖ ≺[β] (rad x)⁻¹)
    (hq : q'-q ≺[β] radius g x p q) :
    Hop β g x' p' q' := by
  have a := change_rad hx
  obtain ⟨hy,hw⟩ := h.follow_near hx hp hq
  have b : radius g x' p' q' ≐[β] radius g x p q := change_rad hy
  refine ⟨?_,?_,?_,?_⟩
  · have : rad p' ≐[β] rad p := change_rad (by ugrow [hp, h.baseBand])
    ugrow [a, this, h.baseBand]
  · have : rad (mom g x' p' q') ≐[β] rad (mom g x p q) :=
      change_rad (by ugrow [hw, h.endBand])
    ugrow [b, this, h.endBand]
  · intro x'' p'' q'' k l j
    exact h.nearby (drift hx k a) (drift hp l (by ugrow [a])) (drift' hq j b)
  · intro β' le E _ _ X P Q z k l j Xj Pj Qj
    obtain ⟨m,n⟩ := h.steady (X := X) (P := P) (Q := Q) (z := z) le
      (drift hx k a) (drift hp l (by ugrow [a])) (drift' hq j b)
      (Xj.mono (by ugrow [a,le])) (Pj.mono (by ugrow [a,le])) (Qj.mono (by ugrow [b,le]))
    exact ⟨m.mono (by ugrow [b,le]), n.mono (by ugrow [b,le])⟩

lemma congr (hx : Ev (x=x')) (hp : Ev (p=p')) (hq : Ev (q=q')) :
    Hop β g x' p' q' := by
  refine h.rebase ?_ ?_ (by ugrow [hq,h.end_pos])
  · ugrow [show Ev (‖x'-x‖=0) from hx.mono fun e => by simp [e], h.start_pos]
  · ugrow [show Ev (‖p'-p‖=0) from hp.mono fun e => by simp [e], h.start_pos]

end Hop

namespace Trail

variable {s t : Hy ℝ} (h : Trail β g x p q)
include h

lemma mono (le : β ≤ β') : Trail β' g x p q :=
  ⟨h.toHop.mono le, fun ha hb => (h.part ha hb).mono le⟩

lemma sub (ht : Ev (t ∈ uIcc (x 0) q)) : Trail β g x p t where
  toHop := (h.part (.of_forall left_mem_uIcc) ht).congr (.of_forall pos_start)
    (.of_forall mom_start) (.of_forall rfl)
  part ha hb := h.part
    ((ht.and ha).mono fun h => uIcc_subset_uIcc_left h.1 h.2)
    ((ht.and hb).mono fun h => uIcc_subset_uIcc_left h.1 h.2)

lemma restrict (hs : Ev (s ∈ uIcc (x 0) q)) (ht : Ev (t ∈ uIcc (x 0) q)) :
    Trail β g (pos g x p s) (mom g x p s) t where
  toHop := h.part hs ht
  part {a b} ha hb := by
    have ha : Ev (a ∈ uIcc (x 0) q) := by
      filter_upwards [hs,ht,ha] with _ hs ht ha using uIcc_subset_uIcc hs ht ha
    have hb : Ev (b ∈ uIcc (x 0) q) := by
      filter_upwards [hs,ht,hb] with _ hs ht hb using uIcc_subset_uIcc hs ht hb
    refine (h.part ha hb).congr ?_ ?_ (.of_forall rfl)
    · filter_upwards [(h.sub hs).reach,(h.sub ha).reach] with _ h k using (h.pos_go k).symm
    · filter_upwards [(h.sub hs).reach,(h.sub ha).reach] with _ h k using (h.mom_go k).symm

lemma reverse : Trail β g (pos g x p q) (mom g x p q) (x 0) :=
  h.restrict (.of_forall right_mem_uIcc) (.of_forall left_mem_uIcc)

lemma congr (hx : Ev (x=x')) (hp : Ev (p=p')) (hq : Ev (q=q')) :
    Trail β g x' p' q' where
  toHop := h.toHop.congr hx hp hq
  part {a b} ha hb := by
    have ha : Ev (a ∈ uIcc (x 0) q) := by
      filter_upwards [hx,hq,ha] with _ h k ha
      rwa [h,k]
    have hb : Ev (b ∈ uIcc (x 0) q) := by
      filter_upwards [hx,hq,hb] with _ h k hb
      rwa [h,k]
    refine (h.part ha hb).congr ?_ ?_ (.of_forall rfl)
    · filter_upwards [hx,hp] with _ h k
      rw [h,k]
    · filter_upwards [hx,hp] with _ h k
      rw [h,k]

end Trail

/-! ## Background, constructors -/

/-- Controlled rays at infinitesimal level: the field generating
the flow has controlled jets. Frequencies and scales arbitrary. -/
structure Air (β : Budget) (g : Hy Met) : Prop where
  reg : Ev (∀ x ∈ Cyl.X, Regular g x)
  wav_norm {x : Hy (V 4)} {p : Hy (V 3)} : Ev (x ∈ Cyl.X) →
    Ev (p ≠ 0) → ‖wav (g x) p‖ ≐[β] rad p
  symbol {β' : Budget} : β ≤ β' →
    ∀ {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
      {X : Hy (E → V 4)} {P : Hy (E → V 3)} {z : Hy E}
      {a b : Hy ℝ},
      Ev (X z ∈ Cyl.X) → Ev (P z ≠ 0) →
      rad (X z) ≐[β'] a → rad (P z) ≐[β'] b →
      AllJetAt β' a X z → AllJetAt β' b P z →
      AllJetAt β' b (fun t => wav (g (X t)) (P t)) z ∧
        AllJetAt β' 1 (fun t => Bichar.vel (g (X t)) (P t)) z ∧
        AllJetAt β' (b/a) (fun t => force g (X t) (P t)) z

lemma Air.mono (h : Air β g) (le : β ≤ β') : Air β' g where
  reg := h.reg
  wav_norm hx hp := by ugrow [h.wav_norm hx hp, le]
  symbol hβ := h.symbol (le.trans hβ)

class TrailTheory : Prop where
  air {g : Hy Met} {n : ℕ} {C : Hy (Set (Mat 4 4))} :
    Std n C →
    Ev (IsCompact C ∧ (∀ z ∈ C, Sliced z) ∧ ∀ x ∈ Cyl.X, g x ∈ C) →
    (∀ x : Hy (V 4), Ev (x ∈ Cyl.X) →
      AllJetAt (Budget.level n) 1 (fun y => g (x + rad x • y)) 0) →
    Air (Budget.level n) g
  trail {β : Budget} {g : Hy Met} {x : Hy (V 4)} {p : Hy (V 3)} {q B ν : Hy ℝ}
    (hg : Air β g)
    (hr : Ev (Reach g x p q))
    (hp : rad x * rad p ≐[β] 1)
    (hb : Ev (∀ t ∈ uIcc (x 0) q, Bounds B ν g x p t))
    (hB : B ≲[β] 1)
    (ha : age x q ≲[β] 1)
    (hc : cost B ν x q ≲[β] 1) :
    Trail β g x p q
  atStart {β : Budget} {g : Hy Met} {x : Hy (V 4)} {p : Hy (V 3)}
    (hg : Air β g) (hp : rad x * rad p ≐[β] 1) :
    Hop β g x p (x 0)

export TrailTheory (air)

namespace Air
export TrailTheory (trail atStart)
end Air

lemma radius_start {g : Met} {x : V 4} {p : V 3} : radius g x p (x 0) = rad x := by
  rw [radius, pos_start]

namespace Hop

lemma short (h : Hop β g x p (x 0)) (hq : q - x 0 ≺[β] rad x) :
    Trail β g x p q := by
  have aux {t : Hy ℝ} (ht : Ev (t ∈ uIcc (x 0) q)) :
      t - x 0 ≺[β] radius g x p (x 0) := by
    simp only [radius_start]
    ugrow [hq, show Ev (|t - x 0| ≤ |q - x 0|) from
      ht.mono fun e => abs_sub_le_of_uIcc_subset_uIcc
        (uIcc_subset_uIcc_left e)]
  have hx : ‖x-x‖ ≺[β] rad x := by simp only [sub_self,norm_zero]; ugrow [h.start_pos]
  have hp : ‖p-p‖ ≺[β] (rad x)⁻¹ := by simp only [sub_self,norm_zero]; ugrow [h.start_pos]
  refine ⟨h.rebase hx hp (aux (.of_forall right_mem_uIcc)), fun {a b} ha hb => ?_⟩
  have g := h.follow_near hx hp (aux ha)
  simp only [pos_start, radius_start, mom_start] at g
  exact h.rebase g.1 g.2 (aux hb)

end Hop

variable [TrailTheory]

lemma Air.short (hg : Air β g) (hp : rad x * rad p ≐[β] 1)
    (hq : q - x 0 ≺[β] rad x) : Trail β g x p q :=
  (hg.atStart hp).short hq

open Zoom

section
variable [Zoom] [Depth] [Early] [Slow] {B ν : Hy ℝ}

omit [TrailTheory] in
lemma cost_bound (hB : B ≲[subp] 1) (hν : ν ≲ rate S)
    (hq : age x q ≲ T) : cost B ν x q ≲[subp] 1 :=
  (hB.mul (exp_short (x := ν * age x q) (by unfold rate at hν; ugrow [hν,hq])).1).trans (by ugrow [])

lemma Air.arc (hg : Air subp g)
    (hr : Ev (Reach g x p q)) (hp : rad x * rad p ≐[subp] 1)
    (hb : Ev (∀ t ∈ uIcc (x 0) q, Bounds B ν g x p t))
    (hB : B ≲[subp] 1) (hν : ν ≲ rate S) (ha : age x q ≲ T) :
    Arc g x p q :=
  hg.trail hr hp hb hB (by ugrow [ha,T_tick]) (cost_bound hB hν ha)

end

/-! ## Only varying end time -/

def terminal (g : Met) (x : V 4) (p : V 3) (q : ℝ) : V 4 :=
  wav (g (pos g x p q)) (mom g x p q)

omit [TrailTheory] in
lemma Hop.terminal_size (h : Hop β g x p q) (hg : Air β g) :
    ‖terminal g x p q‖ * radius g x p q ≐[β] 1 := by
  have s := hg.wav_norm (h.reach.mono Reach.finish)
    (p := mom g x p q) (h.reach.mono fun e => e.reverse.nonzero)
  unfold terminal
  ugrow [s,h.endBand]

namespace Air

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {Q : Hy (E → ℝ)} {z : Hy E}

lemma qPlot (hg : Air β g) (hr : Ev (Reach g x p q))
    (hw : radius g x p q * rad (mom g x p q) ≐[β] 1)
    (hq : Ev (Q z = q))
    (hj : AllJetAt β (radius g x p q) Q z) :
    AllJetAt β (radius g x p q) (fun t => pos g x p (Q t)) z ∧
      AllJetAt β (radius g x p q)⁻¹ (fun t => mom g x p (Q t)) z ∧
      AllJetAt β (radius g x p q)⁻¹ (fun t => terminal g x p (Q t)) z := by
  let y : Hy (V 4) := pos g x p q
  let w : Hy (V 3) := mom g x p q
  have h : Hop β g y w (y 0) := hg.atStart hw
  have m := h.plot (X := fun _ => y) (P := fun _ => w) (Q := Q) (z := z)
    (.of_forall rfl) (.of_forall rfl) hq (.const h.base_sizes.1) (.const h.base_sizes.2.1)
  simp only [radius_start] at m
  have ok : Ev (∀ᶠ t in 𝓝 z, Reach g x p (Q t)) := by
    filter_upwards [hr,hq,(hj 0).cd] with _ hr hq hj
    apply ((tendsto_const_nhds (x := x 0)).prodMk_nhds
      ((tendsto_const_nhds (x := (sp x,p))).prodMk_nhds hj.continuousAt)).eventually
      (p := fun v => Through g Cyl.X v.1 v.2.1 v.2.2)
    rw [hq]
    exact hr.through.eventually Cyl.isOpen_X
  have h₁ : AllJetAt β (radius g x p q) (fun t => pos g x p (Q t)) z :=
    (m hj).1.congr ((hr.and ok).mono fun h => h.2.mono fun _ k => (h.1.pos_go k).symm)
  have h₂ : AllJetAt β (radius g x p q)⁻¹ (fun t => mom g x p (Q t)) z :=
    (m hj).2.congr ((hr.and ok).mono fun h => h.2.mono fun _ k => (h.1.mom_go k).symm)
  have ok' := ok.mono Eventually.self_of_nhds
  refine ⟨h₁, h₂, (hg.symbol (X := fun t => pos g x p (Q t))
    (P := fun t => mom g x p (Q t)) (z := z) le_rfl
    (ok'.mono Reach.finish) (ok'.mono fun e => e.reverse.nonzero) ?_ ?_ h₁ h₂).1⟩
  · ugrow [show Ev (rad (pos g x p (Q z)) = radius g x p q)
      from hq.mono fun e => by rw [e]; rfl]
  · ugrow [show Ev (rad (mom g x p (Q z)) = rad (mom g x p q))
      from hq.mono fun e => by rw [e], hw]

end Air

/-! ## Comparing launch angles -/
omit [TrailTheory]
namespace Hop
variable {e d : Hy ℝ}

private lemma mixed {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {F : Hy (ℝ × ℝ → E)} {B : Hy ℝ} (he : e ≺[β] 1) (hd : d ≺[β] 1)
    (hj : ∀ s t : Hy ℝ, s ≺[β] 1 → t ≺[β] 1 → AllJetAt β B F (s,t)) :
    ‖F (e,d) - F (0,d) - (F (e,0) - F (0,0))‖ ≲[β] d * (B * e) := by
  apply lip (f := fun t => F (e,t) - F (0,t)) hd
  intro t ht
  refine AllJetAt.comp_sub (f := fun s => (e,s)) (g := fun s => (0,s))
    (h := F) (x := t) ?_ (by jgrow [he,ht]) (by jgrow [ht]) ?_
  · simp only [Prod.mk_sub_mk, sub_zero, sub_self]
    exact AllJetAt.prodMk (by jgrow []) (by jgrow [])
  · intro z hz
    have hr : Ev (|z.1| ≤ |e| ∧ z.2 = t) := by
      filter_upwards [hz] with _ hz
      obtain ⟨a,b,ha,hb,hs,he⟩ := hz
      rw [← he]
      change |a * e + b * 0| ≤ |e| ∧ a * t + b * t = t
      rw [mul_zero,add_zero,abs_mul,abs_of_nonneg ha, ← add_mul, hs, one_mul]
      exact ⟨mul_le_of_le_one_left (abs_nonneg _) (by linarith only [hb,hs]), rfl⟩
    exact hj z.1 z.2 (by ugrow [hr,he]) (by ugrow [hr,ht])

variable (h : Hop β g x p q)
include h

lemma corner (he : e ≺[β] 1) (hp : ‖p'-p‖ ≲[β] e * (rad x)⁻¹) :
    ‖pos g x p' q - pos g x p q‖ ≲[β] e * (q - x 0) := by
  let a : Hy ℝ := radius g x p q
  let d : Hy ℝ := (q - x 0) / a
  by_cases k : a ≲[β] q - x 0
  · refine (h.follow he ?_ hp (by ugrow [])).1.trans (by ugrow [k])
    simp only [sub_self,norm_zero]
    ugrow []
  have ha : Ev (0 < a) := h.end_pos
  have hd : d ≺[β] 1 := by
    change _ ≺[β] a at k
    unfold d
    ugrow [k,ha]
  obtain ⟨P,p0,pe,bp⟩ := bridge h.base_sizes.2.1 hp (h.start_pos.mono (inv_pos.mpr ·))
  have hq : x 0 - q ≲[β] d * a := by
    unfold d
    ugrow [ha, show Ev (x 0 - q = -(q - x 0)) from .of_forall (neg_sub ..).symm]
  obtain ⟨Q,q0,qd,bq⟩ := bridge (E := ℝ) (u := q) (v := x 0) h.base_sizes.2.2.abs hq.abs ha
  let F : Hy (ℝ × ℝ → V 4) := fun z => pos g x (P z.1) (Q z.2)
  have j : ∀ s t : Hy ℝ, s ≺[β] 1 → t ≺[β] 1 → AllJetAt β a F (s,t) := by
    intro s t hs ht
    have v : AllJetAt β 1 (fun z => z) (s,t) :=
      .id (by
        ugrow [hs,ht,
          show Ev (‖(s,t)‖ ≤ ‖s‖ + ‖t‖) from .of_forall (max_le (le_add_of_nonneg_right (norm_nonneg _))
            (le_add_of_nonneg_left (norm_nonneg _)))])
    have hx : ‖x-x‖ ≺[β] rad x := by simp only [sub_self,norm_zero]; ugrow [h.start_pos]
    have cp : AllJetAt β (rad x)⁻¹ (fun z => P z.1) (s,t) :=
      v.fst.comp_left (bp s hs).2
    have cq : AllJetAt β a (fun z => Q z.2) (s,t) :=
      v.snd.comp_left (bq t ht).2
    exact (h.steady (E := ℝ × ℝ) (X := fun _ => x) (P := fun z => P z.1) (Q := fun z => Q z.2)
      (z := (s,t)) le_rfl hx (bp s hs).1 (by ugrow [(bq t ht).1])
      (.const h.base_sizes.1) cp cq).1
  refine Budget.Bound.trans (.of_ev_eq ?_) ((mixed he hd j).trans (by unfold d; ugrow [ha]))
  filter_upwards [p0,pe,q0,qd] with _ p0 pe q0 qd
  dsimp only [F]
  rw [p0,pe,q0,qd,pos_start,pos_start,sub_self,zero_sub,norm_neg]

/-- Compare with a ray launched in a nearby direction at the same point.
Two bounds on endpoint gap: at short durations, use the one with the
additional duration factor. -/
lemma turn (he : e ≺[β] 1) (hp' : Ev (p' ≠ 0)) (hd : ‖dir p' - dir p‖ ≲[β] e) :
    Ev (Reach g x p' q) ∧
      ‖pos g x p' q - pos g x p q‖ ≲[β] e * radius g x p q ∧
      ‖pos g x p' q - pos g x p q‖ ≲[β] e * (q - x 0) := by
  let P : Hy (V 3) := rad p • dir p'
  have hp : ‖P - p‖ ≲[β] e * (rad x)⁻¹ := by
    ugrow [hd, h.baseBand, show Ev (‖P-p‖ = |rad p| * ‖dir p' - dir p‖)
      from .of_forall (by intro; rw [← Real.norm_eq_abs, ← norm_smul, smul_sub, rad_smul_dir])]
  have hx : ‖x-x‖ ≺[β] rad x := by simp only [sub_self,norm_zero]; ugrow [h.start_pos]
  have hx' : ‖x-x‖ ≲[β] e * rad x := by simp only [sub_self,norm_zero]; ugrow []
  have hh : Ev (Reach g x P q) := h.nearby hx (by ugrow [hp,he,h.start_pos]) (by ugrow [h.end_pos])
  have sc : Ev (Reach g x p' q ∧
      ‖pos g x p' q - pos g x p q‖ = ‖pos g x P q - pos g x p q‖) := by
    filter_upwards [hh,hp',h.reach] with _ hh hp h
    let c := rad p / rad p'
    have hc : 0 < c := div_pos (rad_pos_iff.mpr h.nonzero) (rad_pos_iff.mpr hp)
    have hp : P = c • p' := by simp only [P,dir,c,smul_smul,div_eq_mul_inv]
    rw [hp] at hh ⊢
    rw [pos_smul hc]
    exact ⟨(reach_smul hc).mp hh, rfl⟩
  exact ⟨sc.left, Budget.Bound.trans (.of_ev_eq sc.right) (h.follow he hx' hp (by ugrow [])).1,
    Budget.Bound.trans (.of_ev_eq sc.right) (h.corner he hp)⟩

end Hop

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Rig.Flight
