import OAI.Geometry.Skein.CylinderDecorations
import OAI.Geometry.Skein.CylinderSubstitution

/-!
The inputs used by a cylinder operation form an ordered list without repetitions. Their pushed
boundary labels are composable after adjusting the phases.
-/

/-! Re-anchor an edge along matching start points, or shift the end phase by a sheet. -/

namespace OAI.Geometry.Skein.Cylinder

noncomputable section

set_option backward.isDefEq.respectTransparency false

open Manifold.Gluing Manifold.Cutting Set Filter Function _root_.Topology
open TangleCategory EnhancedSewing FramedFamily PhasedTangle

open OAI.Topology.HermitianLine

variable {k n : ℕ} {P : OpenManifold k} {s : Set P.X} {h : PhaseMode}

section
variable {A : OpenManifold n}

/-- Phase multiplication only. -/
abbrev multiplyPhase (g : A.X → Circle) (a : Field A) := makeField a.frame (g * a.phase)

lemma multiplyPhase_zero {g : A.X → Circle} {a : Field A} {x : A.X}
    (hg : g x = 1) (ha : a x = 0) : multiplyPhase g a x = 0 := by
  apply Fiber.ext
  · exact without_expected_type congrArg Fiber.frame ha
  change g x * _ = _
  rw [hg, one_mul]
  exact congrArg Fiber.phase ha

lemma hasPhase_multiplyPhase {L M : A.X → LocalPhases} {a : Field A} {g : A.X → Circle}
    (ha : CompatibleField h A L a) (hg : GaugeOn h L M g univ) :
    CompatibleField h A M (multiplyPhase g a) := by
  intro x
  refine ⟨(ha x).regularFrame, fun e => ?_, fun e => ?_⟩
  · change g x * a.phase x = 1
    rw [hg.unphased e (mem_univ x), (ha x).unphased e, mul_one]
    rfl
  · have H := (hg.phased e x trivial).mul ((ha x).phased e)
    rw [← mul_assoc, div_mul_cancel] at H
    exact H

lemma phaseFamily_multiplyPhase {L M : P.X → A.X → LocalPhases} {a : P.X → Field A}
    {g : P.X → A.X → Circle}
    (ha : CompatibleFamily h P A s L a)
    (hg : GaugeOn h (uncurry L) (uncurry M) (uncurry g) (Prod.fst ⁻¹' s)) :
    CompatibleFamily h P A s M (fun p => multiplyPhase (g p) (a p)) := by
  intro z hz
  refine ⟨(ha z hz).regularFrame, fun e => ?_, fun e => ?_⟩
  · change uncurry g z * (a z.1).phase z.2 = 1
    rw [hg.unphased e (show z ∈ Prod.fst ⁻¹' s from hz), (ha z hz).unphased e, mul_one]
    rfl
  · have H := (hg.phased e z hz).mul ((ha z hz).phased e)
    rw [← mul_assoc, div_mul_cancel] at H
    exact H

theorem phaseCompatible_cont {X : Type} [TopologicalSpace X] {L : X → LocalPhases} {s : Set X}
    {g : X → Circle} (hg : ContinuousOn g s)
    (hb : h = .bare → EqOn g 1 s) : GaugeOn h L L g s where
  unphased := hb
  phased _ x hx := by rw [div_self']; exact Line.within_one.mpr (hg x hx)

end

variable {Y : Manifold.Collars.OrientedManifold 2} {Q : Topology.Prism}

lemma Boundary.anchor_ext {a b : Cylinder.Boundary h Y} (hs : a.src = b.src)
    (ht : a.t = b.t) (hu : a.phase = b.phase) : a = b := by
  rw [Boundary.phase, Boundary.phase, hs] at hu
  exact Cylinder.Boundary.ext hs (PhasedTangle.Boundary.ext
    (Field.ext (congrArg FramedPoints.w ht) (div_left_inj.mp hu))
    (by rw [a.same,b.same,hs]))

lemma BoundaryPrism.anchor_ext {a b : BoundaryPrism h Y Q} (hs : a.src = b.src)
    (ht : a.t = b.t) (hu : a.phase = b.phase) : a = b :=
  BoundaryPrism.ext fun p => Boundary.anchor_ext (congrArg (fun x => x.get p) hs)
    (congrArg (fun x => x.p p) ht) (congrFun hu p)

lemma markedPoint_phaseCompat (p q : Endpoint h Y) (he : p.points = q.points) :
    GaugeOn h p.phases q.phases (q.phase / p.phase) univ :=
  gauge_compatible p.compatible q.compatible (congrArg FramedPoints.w he)

lemma markedPoint_phaseCompat_family {p q : P.X → Endpoint h Y} (hp : BoundaryFamilyOn P s p)
    (hq : BoundaryFamilyOn P s q)
    (he : ∀ z, (p z).points = (q z).points) :
    GaugeOn h (fun z : P.X × Y.X => (p z.1).phases z.2)
      (fun z => (q z.1).phases z.2)
      (fun z => (q z.1).phase z.2 / (p z.1).phase z.2)
      (Prod.fst ⁻¹' s) :=
  gauge_compatibleFamily hp.compatible hq.compatible (funext fun z => congrArg FramedPoints.w
      (he z))

def Boundary.anchor (a : Cylinder.Boundary h Y) (p : Endpoint h Y) (he : a.s = p.points) :
    Cylinder.Boundary h Y where
  src := p
  tgt := {
    points := a.t
    phases := p.phases
    phase := (p.phase / a.src.phase) * a.tgt.phase
    regularBackground := p.regularBackground
    compatible := hasPhase_multiplyPhase a.tgt.compatible (by rw [a.same]; exact markedPoint_phaseCompat _ _ he)
    trivialAtInfinity := by
      filter_upwards [a.src.trivialAtInfinity, p.trivialAtInfinity, a.tgt.trivialAtInfinity] with y
        hs hp ht
      exact ⟨hp.1, multiplyPhase_zero (g := p.phase / a.src.phase)
        (div_eq_one.mpr (congrArg Fiber.phase (hp.2.trans hs.2.symm))) ht.2⟩
  }
  same := rfl

lemma Boundary.phase_anchor (a : Cylinder.Boundary h Y) (p : Endpoint h Y) (he : a.s = p.points) :
    (a.anchor p he).phase = a.phase := by
  change p.phase / a.src.phase * a.tgt.phase / p.phase = a.tgt.phase / a.src.phase
  rw [div_mul_eq_mul_div, mul_comm, div_right_comm, mul_div_cancel_right]

lemma BoundaryFamily.anchor {a : P.X → Cylinder.Boundary h Y} (ha : Cylinder.BoundaryFamily P s a)
    {p : P.X → Endpoint h Y} (hp : BoundaryFamilyOn P s p)
    (he : ∀ z, (a z).s = (p z).points) :
    Cylinder.BoundaryFamily P s (fun z => (a z).anchor (p z) (he z)) where
  src := hp
  tgt := {
    regularBackground := hp.regularBackground
    compatible := phaseFamily_multiplyPhase (g := fun z => (p z).phase / (a z).src.phase) ha.tgt.compatible (by
      rw [show (fun z => (a z).tgt.phases) = (fun z => (a z).src.phases) from funext
          fun _ => (a _).same]
      exact markedPoint_phaseCompat_family ha.src hp he)
    trivialAtInfinity := by
      filter_upwards [ha.src.trivialAtInfinity, hp.trivialAtInfinity,
          ha.tgt.trivialAtInfinity] with y hs hp ht z hz
      exact ⟨(hp z hz).1, multiplyPhase_zero (g := (p z).phase / (a z).src.phase)
        (div_eq_one.mpr (congrArg Fiber.phase ((hp z hz).2.trans (hs z hz).2.symm))) (ht z hz).2⟩
  }

def BoundaryPrism.anchor (a : BoundaryPrism h Y Q) (p : EndpointFamily h Y Q)
    (he : a.s = p.forget) :
    BoundaryPrism h Y Q where
  get z := (a.get z).anchor (p.get z) (congrArg (fun x => x.p z) he)
  piecewiseSmooth := boundary_plotFilter.mpr (((boundary_plotFilter.mp a.piecewiseSmooth).and (markedPoint_plotFilter.mp p.piecewiseSmooth)).mono
    fun q hk => hk.1.anchor hk.2
      (fun z => congrArg (fun x => x.p (q.r z)) he))

lemma BoundaryPrism.phase_anchor (a : BoundaryPrism h Y Q) (p : EndpointFamily h Y Q)
    (he : a.s = p.forget) :
    (a.anchor p he).phase = a.phase :=
  funext fun z => Boundary.phase_anchor _ _ (congrArg (fun x => x.p z) he)

open OAI.Topology.AffinePlot
variable {m : Mode}

abbrev GoodPhaseLog (h : PhaseMode) (m : Mode) (K : LogField Y) :=
  PhaseLogFamily h m (vec ℝ) {(0 : ℝ)} (fun _ => K)

lemma PhaseLogPiecewiseSmooth.point {K : Q → LogField Y} (hk : PhaseLogPiecewiseSmooth h m Q K)
    (p : Q) :
    GoodPhaseLog h m (K p) :=
  at_plotFilter p hk

namespace LogField

def endPhase (K : LogField Y) (y : Y.X) := Circle.exp (K y 1)

lemma endPhase_zero : endPhase (0 : LogField Y) = 1 :=
  funext fun _ => Circle.exp_zero

lemma endPhase_compatible {K : LogField Y} (hk : GoodPhaseLog h m K) {L : Y.X → LocalPhases} :
    GaugeOn h L L (endPhase K) univ := by
  apply phaseCompatible_cont
  · exact Circle.exp.continuous.comp_continuousOn (hk.ct.comp
      (f := fun y => ((0 : ℝ),y,(1:ℝ))) (by fun_prop) (fun _ _ => rfl))
  · intro e y _
    exact (congrArg Circle.exp (hk.bare e (0 : ℝ) rfl y 1)).trans Circle.exp_zero

end LogField

def Boundary.shift (a : Cylinder.Boundary h Y) {K : LogField Y} (hk : GoodPhaseLog h m K) :
    Cylinder.Boundary h Y where
  src := a.src
  tgt := {
    points := a.t
    phases := a.tgt.phases
    phase := K.endPhase * a.tgt.phase
    regularBackground := a.tgt.regularBackground
    compatible := hasPhase_multiplyPhase a.tgt.compatible (LogField.endPhase_compatible hk)
    trivialAtInfinity := by
      filter_upwards [a.tgt.trivialAtInfinity, hk.small] with y ht hK
      exact ⟨ht.1, multiplyPhase_zero (g := K.endPhase)
        ((congrArg Circle.exp (hK (0 : ℝ) rfl 1)).trans Circle.exp_zero) ht.2⟩
  }
  same := a.same

lemma Boundary.phase_shift (a : Cylinder.Boundary h Y) {K : LogField Y} (hk : GoodPhaseLog h m K) :
    (a.shift hk).phase = a.phase * K.endPhase := by
  change K.endPhase * a.tgt.phase / a.src.phase = _
  rw [mul_div_assoc, mul_comm]; rfl

lemma BoundaryFamily.shift {a : P.X → Cylinder.Boundary h Y} (ha : Cylinder.BoundaryFamily P s a)
    {K : P.X → LogField Y} (hk : PhaseLogFamily h m P s K) (hK : ∀ p, GoodPhaseLog h m (K p)) :
    Cylinder.BoundaryFamily P s (fun p => (a p).shift (hK p)) where
  src := ha.src
  tgt := {
    regularBackground := ha.tgt.regularBackground
    compatible := by
      apply phaseFamily_multiplyPhase (g := fun p => (K p).endPhase) ha.tgt.compatible
      apply phaseCompatible_cont
      · exact Circle.exp.continuous.comp_continuousOn (hk.ct.comp
          (f := fun z : P.X × Y.X => (z.1,z.2,(1:ℝ))) (by fun_prop) (fun _ h => h))
      · intro e z hz
        exact (congrArg Circle.exp (hk.bare e z.1 hz z.2 1)).trans Circle.exp_zero
    trivialAtInfinity := by
      filter_upwards [ha.tgt.trivialAtInfinity, hk.small] with y ht hK p hp
      exact ⟨(ht p hp).1, multiplyPhase_zero (g := (K p).endPhase)
        ((congrArg Circle.exp (hK p hp 1)).trans Circle.exp_zero) (ht p hp).2⟩
  }

def BoundaryPrism.shift (a : BoundaryPrism h Y Q) {K} (hk : PhaseLogPiecewiseSmooth h m Q
      (Y := Y) K) :
    BoundaryPrism h Y Q where
  get p := (a.get p).shift (hk.point p)
  piecewiseSmooth := boundary_plotFilter.mpr (((boundary_plotFilter.mp a.piecewiseSmooth).and hk).mono
    fun q k => k.1.shift k.2 (fun z => hk.point (q.r z)))

lemma BoundaryPrism.phase_shift (a : BoundaryPrism h Y Q) {K}
    (hk : PhaseLogPiecewiseSmooth h m Q (Y := Y) K) (p : Q) :
    (a.shift hk).phase p = a.phase p * (K p).endPhase :=
  Boundary.phase_shift _ (hk.point p)

lemma PhaseLogFamily.reparam {K : P.X → LogField Y} (hk : PhaseLogFamily h m P s K)
    {P' : OpenManifold n} {s' : Set P'.X} {f : P'.X → P.X} (hf : SmoothChangeOn P' P s' s f) :
    PhaseLogFamily h m P' s' (K ∘ f) where
  ct := hk.ct.comp
    ((hf.cts.comp continuousOn_fst (fun _ => id)).prodMk continuousOn_snd)
    (fun _ hz => hf.maps hz)
  small := hk.small.mono fun _ hs _ hz => hs _ (hf.maps hz)
  collar := let ⟨_, he, h⟩ := hk.collar; ⟨_, he, fun _ hz => h _ (hf.maps hz)⟩
  spaced e _ hz := hk.spaced e _ (hf.maps hz)
  unspaced e _ hz := hk.unspaced e _ (hf.maps hz)
  bare e _ hz := hk.bare e _ (hf.maps hz)

lemma PhaseLogFamily.scale {K : P.X → LogField Y} (hk : PhaseLogFamily h m P s K)
    {c : P.X → ℝ} (hc : ContinuousOn c s) :
    PhaseLogFamily h m P s (fun p => c p • K p) where
  ct := (hc.comp continuousOn_fst (fun _ => id)).mul hk.ct
  small := hk.small.mono fun _ hs p hp t =>
    (congrArg (c p * ·) (hs p hp t)).trans (mul_zero _)
  collar := by
    obtain ⟨_, he, h⟩ := hk.collar
    exact ⟨_, he, fun p hp y t =>
      ⟨fun ht => congrArg (c p * ·) ((h p hp y t).1 ht),
       fun ht => congrArg (c p * ·) ((h p hp y t).2 ht)⟩⟩
  spaced e p hp y := (congrArg (c p * ·) (hk.spaced e p hp y)).trans (mul_zero _)
  unspaced e p hp y t := congrArg (c p * ·) (hk.unspaced e p hp y t)
  bare e p hp y t := (congrArg (c p * ·) (hk.bare e p hp y t)).trans (mul_zero _)

lemma ct_plotFilter (Q : Topology.Prism) : ∀ᶠ p in plotFilter Q.s, ContinuousOn p.r p.s := by
  refine plotFilter_iff.mpr (.of_forall fun q p hp => ?_)
  have h : ContinuousOn (Subtype.val ∘ p.r) p.s :=
    SmoothChangeOn.cts (P := p.P) (Q := vec _) (t := univ) ⟨mapsTo_univ .., hp.smooth⟩
  exact continuousOn_iff_continuous_domRestrict.mpr (h.domRestrict.subtype_mk
      (fun x => (p.r x.1).2))

lemma PhaseLogPiecewiseSmooth.scale {K : Q → LogField Y} (hk : PhaseLogPiecewiseSmooth h m Q K)
    {c : Q → ℝ} (hc : Continuous c) :
    PhaseLogPiecewiseSmooth h m Q (fun p => c p • K p) :=
  (hk.and (ct_plotFilter Q)).mono fun _ h => h.1.scale (hc.comp_continuousOn h.2)

lemma PhaseLogPiecewiseSmooth.neg {K : Q → LogField Y} (hk : PhaseLogPiecewiseSmooth h m Q K) :
    PhaseLogPiecewiseSmooth h m Q (-K) := by
  have k := hk.scale (c := fun _ => -1) continuous_const
  simp only [neg_one_smul] at k
  exact k

lemma PhaseLogPiecewiseSmooth.sub {K L : Q → LogField Y} (hk : PhaseLogPiecewiseSmooth h m Q K)
    (hl : PhaseLogPiecewiseSmooth h m Q L) : PhaseLogPiecewiseSmooth h m Q (K-L) :=
  sub_eq_add_neg K L ▸ hk.add hl.neg

/-- Change the sheet of a term by shifting the output color. -/
def Composition.replaceLog {ι : Type} {X : ι → Manifold.Collars.OrientedManifold 2}
    {a : ∀ i, BoundaryPrism h (X i) Q}
    {b : BoundaryPrism h Y Q} (t : Composition m a b) {K : Q → LogField Y}
      (hk : PhaseLogPiecewiseSmooth h m Q K) :
    Composition m a (b.shift (hk.sub t.valid)) where
  tiles := t.tiles
  phaseLog := K
  fit := t.fit
  composableAlong := t.composableAlong
  valid := hk
  phase_eq p y := by
    rw [BoundaryPrism.phase_shift, Pi.mul_apply, t.phase_eq, LogField.endPhase, Pi.sub_apply,
        Pi.sub_apply,
      Pi.sub_apply, Circle.exp_sub, mul_assoc]
    congr 1
    rw [mul_comm, div_mul_cancel]

lemma BoundaryPrism.shift_zero (a : BoundaryPrism h Y Q) {K : Q → LogField Y}
    (hk : PhaseLogPiecewiseSmooth h m Q K)
    (e : K = 0) : a.shift hk = a := by
  cases e
  refine anchor_ext rfl rfl (funext fun p => ?_)
  rw [phase_shift, Pi.zero_apply, LogField.endPhase_zero, mul_one]

end

end OAI.Geometry.Skein.Cylinder

namespace OAI.Geometry.Skein.Cylinder

noncomputable section

set_option backward.isDefEq.respectTransparency false

open Manifold.Gluing Manifold.Cutting Set Filter Function _root_.Topology
open TangleCategory EnhancedSewing FramedFamily PhasedTangle

variable {P : Topology.Prism} {h : PhaseMode} {m : Mode} {Y : Manifold.Collars.OrientedManifold 2}
variable {ι κ : Type} {X : ι → Manifold.Collars.OrientedManifold 2}

theorem ComposableAlong.swap {V : Type} {s t s' t' : ι → V} {p q : V} {l}
    (h : ComposableAlong s t p l q) (hs : ∀ i ∈ l, s' i = s i) (ht : ∀ i ∈ l, t' i = t i) :
    ComposableAlong s' t' p l q := by
  simpa only [List.map_id, id_eq] using (h.map id id (s' := s') (t' := t') hs ht)

abbrev composableBoundaries (d : ι → BoundaryPrism h Y P) :=
  ComposableAlong (fun i => (d i).src) (fun i => (d i).tgt)

namespace BoundaryPrism

def seq (a b : BoundaryPrism h Y P) (e : a.tgt = b.src) : BoundaryPrism h Y P :=
  band a.src b.tgt (by rw [b.same, ← e, a.same])

lemma phase_seq (a b : BoundaryPrism h Y P) (e : a.tgt = b.src) :
    (a.seq b e).phase = a.phase * b.phase := by
  funext p y
  change (b.tgt.get p).phase y / (a.src.get p).phase y =
    ((a.tgt.get p).phase y / (a.src.get p).phase y) *
     ((b.tgt.get p).phase y / (b.src.get p).phase y)
  rw [e, mul_comm, div_mul_div_cancel]

lemma stitch_tail (a : ι → BoundaryPrism h Y P) (p : EndpointFamily h Y P) (l : List ι)
    (r : EndpointFamily .bare Y P)
    (hn : l.Nodup)
    (hw : ComposableAlong (fun i => (a i).s) (fun i => (a i).t) p.forget l r) :
    ∃ (d : ι → BoundaryPrism h Y P) (c : BoundaryPrism h Y P),
      (∀ i, (d i).s = (a i).s ∧ (d i).t = (a i).t ∧ (d i).phase = (a i).phase) ∧
      c.src = p ∧ c.t = r ∧ composableBoundaries d p l c.tgt ∧
      (∀ p y, c.phase p y = (l.map (fun i => (a i).phase p y)).prod) := by
  classical
  induction l generalizing p with
  | nil =>
    exact ⟨a, .unit p, (fun _ => ⟨rfl, rfl, rfl⟩), rfl, hw, rfl, fun x y =>
      div_self' ((p.get x).phase y)⟩
  | cons i l ih =>
    rcases List.nodup_cons.mp hn with ⟨ni, n⟩
    let b := (a i).anchor p hw.1.symm
    obtain ⟨d, c, f, e, k, g, w⟩ := ih b.tgt n hw.2
    refine ⟨update d i b, b.seq c e.symm, ?_, rfl, k, ?_, ?_⟩
    · intro j
      by_cases h : j = i
      · subst j
        rw [update_self]
        exact ⟨hw.1, rfl, phase_anchor ..⟩
      · rw [update_of_ne h]; exact f j
    · simp only [composableBoundaries, ComposableAlong, update_self]
      have hj (j) (hj : j ∈ l) : update d i b j = d j :=
        update_of_ne (fun h : j = i => ni (h ▸ hj)) ..
      exact ⟨rfl, g.swap
        (fun j hj' => congrArg src (hj j hj'))
        (fun j hj' => congrArg tgt (hj j hj'))⟩
    · intro x y
      rw [phase_seq, Pi.mul_apply, Pi.mul_apply,
        show b.phase = (a i).phase from phase_anchor .., w]
      rfl

end BoundaryPrism

variable {a : ∀ i, BoundaryPrism h (X i) P} {b : BoundaryPrism h Y P}

namespace Composition

structure InputList (t : Composition m a b) (f : κ → ι)
    (r : ∀ j, RectPrism P (X (f j)) Y) (l : List κ) : Prop where
  full : ∀ j, j ∈ l
  tiles : t.tiles = l.map fun j => ⟨f j, r j⟩

lemma label_unique (t : Composition m a b) {u v} (hu : u ∈ t.tiles)
    (hv : v ∈ t.tiles) (e : u.i = v.i) : u = v :=
  List.inj_on_of_nodup_map t.fit.distinct hu hv e

lemma box_exists (t : Composition m a b) (i : t.used) :
    ∃ r : RectPrism P (X i) Y, (⟨i.val, r⟩ : InputRect P X Y) ∈ t.tiles := by
  obtain ⟨i, h⟩ := i
  obtain ⟨⟨j, r⟩, hu, e⟩ := (InputRect.mem_used _ _).mp h
  cases e
  exact ⟨_, hu⟩

def box (t : Composition m a b) (i : t.used) := (t.box_exists i).choose

lemma box_mem (t : Composition m a b) (i : t.used) :
    (⟨i.val, t.box i⟩ : InputRect P X Y) ∈ t.tiles :=
  (t.box_exists i).choose_spec

lemma box_eq (t : Composition m a b) (i : t.used) (r : RectPrism P (X i) Y)
    (hr : (⟨i.val, r⟩ : InputRect P X Y) ∈ t.tiles) : t.box i = r := by
  cases t.label_unique (t.box_mem i) hr rfl
  rfl

def line (t : Composition m a b) : List t.used :=
  t.tiles.attach.map fun u => ⟨u.val.i, (InputRect.mem_used ..).mpr ⟨_, u.property, rfl⟩⟩

lemma inputList (t : Composition m a b) : t.InputList Subtype.val t.box t.line where
  full i := List.mem_map.mpr ⟨⟨_, t.box_mem i⟩, List.mem_attach .., rfl⟩
  tiles := by
    rw [Composition.line, List.map_map]
    refine (List.attach_map_subtype_val t.tiles).symm.trans (List.map_congr_left fun u _ => ?_)
    exact t.label_unique u.property (t.box_mem _) rfl

variable {t : Composition m a b}
variable {f : κ → ι} {r : ∀ j, RectPrism P (X (f j)) Y} {l : List κ}

namespace InputList

lemma order (hs : t.InputList f r l) : t.order = l.map f := by
  rw [Composition.order, InputRect.order, hs.tiles, List.map_map]; rfl

lemma nodup (hs : t.InputList f r l) : l.Nodup := by
  have h : t.order.Nodup := t.fit.distinct
  rw [hs.order] at h
  exact h.of_map _

lemma used (hs : t.InputList f r l) : t.used = range f := by
  ext i
  change i ∈ t.order ↔ _
  rw [hs.order, List.mem_map]
  simp [hs.full, mem_range]

lemma injective (hs : t.InputList f r l) : Injective f := by
  have h : t.order.Nodup := t.fit.distinct
  rw [hs.order] at h
  intro i j e
  exact List.inj_on_of_nodup_map h (hs.full i) (hs.full j) e

lemma box (hs : t.InputList f r l) (j : κ) :
    t.box ⟨f j, hs.used.symm ▸ mem_range_self _⟩ = r j :=
  t.box_eq _ _ (hs.tiles.symm ▸ List.mem_map.mpr ⟨j, hs.full _, rfl⟩)

lemma finite (hs : t.InputList f r l) : Finite κ :=
  have h : (univ : Set κ) ⊆ {i | i ∈ l} := fun i _ => hs.full i
  Set.finite_univ_iff.mp ((List.finite_toSet l).subset h)

lemma spaced (hs : t.InputList f r l) (hm : m = .spaced) :
    l.Pairwise (fun i j => CouponArray.away (r i).height (r j).height) := by
  have h := t.fit.spaced hm
  rw [hs.tiles, List.pairwise_map] at h
  exact h

end InputList

abbrev pushedBoundary (a : ∀ i, BoundaryPrism h (X i) P) (f : κ → ι)
    (r : ∀ j, RectPrism P (X (f j)) Y) (j : κ) :=
  (r j).placementPrism.boundaryPrism (a (f j))

lemma InputList.composableAlong (hs : t.InputList f r l) :
    ComposableAlong (fun j => (pushedBoundary a f r j).s) (fun j => (pushedBoundary a f r j).t) b.s
      l b.t := by
  simp only [pushedBoundary, PlacementPrism.s_boundaryPrism, PlacementPrism.t_boundaryPrism]
  have h := t.composableAlong
  rw [hs.tiles, ComposableAlong.map_iff] at h
  exact h

lemma InputList.anchor (hs : t.InputList f r l) :
    ∃ (d : κ → BoundaryPrism h Y P) (c : BoundaryPrism h Y P),
      (∀ j, (d j).s = (pushedBoundary a f r j).s ∧ (d j).t = (pushedBoundary a f r j).t ∧
        (d j).phase = (pushedBoundary a f r j).phase) ∧
      c.src = b.src ∧ c.t = b.t ∧ composableBoundaries d c.src l c.tgt ∧
      (∀ p, b.phase p = c.phase p * (t.phaseLog p).endPhase) := by
  obtain ⟨d, c, g, e, k, w, h⟩ :=
    BoundaryPrism.stitch_tail _ b.src l b.t hs.nodup hs.composableAlong
  refine ⟨d, c, g, e, k, by rw [e]; exact w, fun p => funext fun y => ?_⟩
  rw [t.phase_eq, Pi.mul_apply, h, InputRect.phases, hs.tiles, List.map_map]
  rfl

end Composition

end

end OAI.Geometry.Skein.Cylinder
