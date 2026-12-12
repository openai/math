import OAI.Geometry.ExoticSphere.Disk.LocalPhases

/-!
An explicit meridional phase compares a reversed strand with two positive strands to a single
positive strand in a tube.
-/

/-! ## Closed flip -/

namespace OAI.Geometry.ExoticSphere

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option genInjectivity false

namespace Disk
open Set Filter _root_.Topology Skein.FramedCurve
open Function hiding support
open Manifold.Gluing Skein Skein.TangleCategory Skein.FramedFamily
open Manifold.Cutting
open OAI.Topology.HermitianLine OAI.Topology.HermitianLine.Hc Diagram Barrel

open Skein.SeparatingCut.Phases PageFibration Manifold.Surface

lemma Writhe.winding_sweep {X : Manifold.Collars.OrientedManifold 3} {w}
    (n : CompactFraming X.toOpenManifold w)
    {f} (r : OrientedLoop X.orientation w f) (full : support w = range f)
    {u} (ct : ContinuousOn u (support w)) :
    AngleChange (u ∘ f ∘ spin) (Writhe.winding X.orientation w u : ℝ) := by
  have g := Writhe.orientedCurve_isClosedCurve X.orientation n
  obtain ⟨L, p⟩ := g.potential ct
  obtain ⟨h, c, e, k⟩ := p.exists_lift_sum_jumps g (Writhe.circuitPeriodicChart r n)
  rw [Writhe.winding, p.total_eq g]
  refine ⟨h, c, fun _ _ => (e _).symm, k.trans ?_⟩
  rw [show range (f ∘ spin) = (Writhe.orientedCurve X.orientation w).s from by
    rw [range_comp, spin_surj.range_eq, image_univ]
    exact full.symm]

def Writhe.StrandExchange.cutoff (a p : Skein.Euclidean 2) :=
  Real.smoothTransition (( (‖a‖+1)/2 - ‖p‖) / ((1 - ‖a‖)/4))

def Writhe.StrandExchange.field (a p : Skein.Euclidean 2) :=
  p - Writhe.StrandExchange.cutoff a p • a

def Writhe.StrandExchange.localPhase (a p : Skein.Euclidean 2) := unitDirection (field a p)

variable {a p : Skein.Euclidean 2}

lemma Writhe.StrandExchange.cutoff_one (ma : ‖a‖ < 1) (le : ‖p‖ ≤ (3*‖a‖+1)/4) :
    Writhe.StrandExchange.cutoff a p = 1 :=
  Real.smoothTransition.one_of_one_le ((le_div_iff₀ (by linarith)).mpr (by linarith))

lemma Writhe.StrandExchange.localPhase_near (ma : ‖a‖ < 1) :
    Writhe.StrandExchange.localPhase a =ᶠ[𝓝 a] fun p => unitDirection (p-a) := by
  filter_upwards [continuous_norm.continuousAt.eventually
    (eventually_lt_nhds (show ‖a‖ < (3*‖a‖+1)/4 by linarith))]
    with p le
  simp [Writhe.StrandExchange.localPhase, field, cutoff_one ma le.le]

lemma Writhe.StrandExchange.localPhase_continuousOn (ma : ‖a‖ < 1) (h : p ≠ a) :
    ContinuousAt (Writhe.StrandExchange.localPhase a) p := by
  have c : Continuous (field a) :=
    continuous_id.sub ((Real.smoothTransition.continuous.comp (by fun_prop)).smul continuous_const)
  have ne : field a p ≠ 0 := by
    intro z
    have e : p = Writhe.StrandExchange.cutoff a p • a := sub_eq_zero.mp z
    have le : ‖p‖ ≤ ‖a‖ := by
      conv => lhs; rw [e, norm_smul]
      rw [Writhe.StrandExchange.cutoff, Real.norm_of_nonneg (Real.smoothTransition.nonneg _)]
      exact mul_le_of_le_one_left (norm_nonneg _) (Real.smoothTransition.le_one _)
    rw [cutoff_one ma (by linarith), one_smul] at e
    exact h e

  exact (contAt_unitDirection ne).comp c.continuousAt

lemma Writhe.StrandExchange.localPhase_far (ma : ‖a‖ < 1) (le : (‖a‖+1)/2 ≤ ‖p‖) :
    Writhe.StrandExchange.localPhase a p = unitDirection p := by
  have z : Writhe.StrandExchange.cutoff a p = 0 :=
    Real.smoothTransition.zero_of_nonpos ((div_le_iff₀ (by linarith)).mpr (by linarith))
  simp [Writhe.StrandExchange.localPhase, field, z]

structure Writhe.StrandExchange.Tube (X : Manifold.Collars.OrientedManifold 3) where
  f : SolidTorusChart.X → X.X
  pos (x) : x ∈ coilBore → Manifold.Orientation.PreservesOrientationAt solidTorusWindingNumber X.orientation f x
  inj : InjOn f coilBore

variable {X : Manifold.Collars.OrientedManifold 3} (c : Writhe.StrandExchange.Tube X)
variable {z : SolidTorusChart.X} {y : X.X}

abbrev Writhe.StrandExchange.patch := c.f '' coilBore

def Writhe.StrandExchange.coordinates : X.X → SolidTorusChart.X :=
  letI : Nonempty SolidTorusChart.X := ⟨((1, 0) : Circle × Skein.Euclidean 2)⟩
  invFunOn c.f coilBore

lemma Writhe.StrandExchange.coordinates_eq : LeftInvOn (coordinates c) c.f coilBore :=
  letI : Nonempty SolidTorusChart.X := ⟨((1, 0) : Circle × Skein.Euclidean 2)⟩
  c.inj.leftInvOn_invFunOn

lemma Writhe.StrandExchange.bore_op : IsOpen coilBore :=
  isOpen_lt (continuous_norm.comp continuous_snd) continuous_const

lemma Writhe.StrandExchange.chart (m : z ∈ coilBore) :
    LocalDiffeoAt SolidTorusChart X.toOpenManifold c.f z :=
  (c.pos _ m).regular

lemma Writhe.StrandExchange.patch_op : IsOpen (patch c) :=
  LocalDiffeoAt.isOpen_image _ bore_op fun _ => chart c

lemma Writhe.StrandExchange.coordinates_left (m : z ∈ coilBore) :
    coordinates c ∘ c.f =ᶠ[𝓝 z] id :=
  mem_of_superset (bore_op.mem_nhds m) (fun _ h => coordinates_eq c h)

lemma Writhe.StrandExchange.coordinates_here (m : z ∈ coilBore) :
    LocalDiffeoAt X.toOpenManifold SolidTorusChart (coordinates c) (c.f z) :=
  (chart c m).of_left (coordinates_left c m)

abbrev Writhe.StrandExchange.transverseCoord (x : X.X) : Skein.Euclidean 2 := (coordinates c x).2

lemma Writhe.StrandExchange.transverseCoord_smoothAt (m : z ∈ coilBore) :
    SmoothAt X.toOpenManifold (TangleCategory.Euclidean 2) (transverseCoord c) (c.f z) :=
  smoothAt_snd.comp (coordinates_here c m).smoothAt

open Classical in
def Writhe.StrandExchange.extendedPhase (a : Skein.Euclidean 2) : X.X → Circle :=
  (patch c).piecewise (Writhe.StrandExchange.localPhase a ∘ transverseCoord c) 1

lemma Writhe.StrandExchange.extendedPhase_eq (a : Skein.Euclidean 2) (m : z ∈ coilBore) :
    extendedPhase c a (c.f z) = Writhe.StrandExchange.localPhase a z.2 := by
  classical
  rw [extendedPhase, piecewise_eq_of_mem (patch c) _ _ (mem_image_of_mem _ m), comp_apply,
      transverseCoord, coordinates_eq c m]

abbrev Writhe.StrandExchange.core (a : Skein.Euclidean 2) (t : Circle) := c.f (t, a)

variable {w : Frame X.toOpenManifold}

lemma Writhe.StrandExchange.axis_jet (p : ParallelFraming c.f a true w) (t) :
    pullFrame SolidTorusChart c.f w (t, a) = .snd ℝ _ _ := by
  refine DFunLike.ext _ _ fun v => ?_
  ext i
  fin_cases i
  · exact p.first t v
  exact p.second t v

lemma Writhe.StrandExchange.axis_circuit (p : ParallelFraming c.f a true w) (ma : ‖a‖ < 1) :
    OrientedLoop X.orientation w (core c a) := by
  have m (t) : (t, a) ∈ coilBore := ma
  have e t := chart c (m t)
  have sil (t) : SmoothAt smoothCircle SolidTorusChart (fun x => (x, a)) t :=
    smoothAt_id.pair (smoothAt_const _)
  exact ⟨fun t => (e t).smoothAt.comp (sil t), fun _ _ eq =>
      (Prod.mk.inj (c.inj (m _) (m _) eq)).1, fun t =>
    (CompatibleOrientation.post_iff _ _ (sil t) (c.pos _ (m t))).mpr
      (CompatibleOrientation.standard _ _ _ _ (axis_jet c p t))⟩

lemma Writhe.StrandExchange.core_transverseCoord (ma : ‖a‖ < 1) (t) :
    transverseCoord c (core c a t) = a :=
  congrArg Prod.snd (coordinates_eq c (show (t, a) ∈ coilBore from ma))

lemma Writhe.StrandExchange.transverseCoord_normal (p : ParallelFraming c.f a true w) (ma : ‖a‖ < 1)
    (t) :
    EnhancedSewing.NormalEquation w (core c a t) (fun x => transverseCoord c x - a) := by
  have m : (t, a) ∈ coilBore := ma
  have s := transverseCoord_smoothAt c m
  refine ⟨(s.sub (smoothAt_const _)).cOneAt, ?_, ?_⟩
  · rw [p.support]
    exact Eventually.of_forall fun y h =>
      let ⟨_, e⟩ := h; e ▸ sub_eq_zero.mpr (core_transverseCoord c ma _)
  change derivAt X.toOpenManifold (TangleCategory.Euclidean 2) (fun x => transverseCoord c x -
      a) _ = _
  erw [s.d_sub (smoothAt_const a), d_const, sub_zero]

  apply ((chart c m).cancel (b := fun x => derivAt X.toOpenManifold (TangleCategory.Euclidean 2)
        (transverseCoord c) x)).mp
  rw [axis_jet c p t]
  have e : transverseCoord c ∘ c.f =ᶠ[𝓝 (t, a)] Prod.snd :=
    (coordinates_left c m).mono fun _ e => congrArg Prod.snd e
  exact (s.d_comp (chart c m).smoothAt).symm.trans ((d_congr e).trans d_snd)

lemma Writhe.StrandExchange.extendedPhase_axis (p : ParallelFraming c.f a true w) (ma : ‖a‖ < 1)
    (n : CompactFraming X.toOpenManifold w) (hy : y ∈ patch c) :
    (phaseLine X.toOpenManifold w).SectionAt (extendedPhase c a) y := by
  classical
  have hsmooth : SmoothAt X.toOpenManifold (TangleCategory.Euclidean 2) (transverseCoord c) y := by
    obtain ⟨z, m, rfl⟩ := hy
    exact transverseCoord_smoothAt c m
  have e : extendedPhase c a =ᶠ[𝓝 y] Writhe.StrandExchange.localPhase a ∘ transverseCoord c :=
    mem_of_superset ((patch_op c).mem_nhds hy) fun _ hx => piecewise_eq_of_mem (patch c) _ _ hx
  by_cases h : y ∈ support w
  · have := h
    rw [p.support] at this
    obtain ⟨t, rfl⟩ := this
    have q := core_transverseCoord c ma t
    have near :
        extendedPhase c a =ᶠ[𝓝 (core c a t)] unitDirection ∘ (fun x => transverseCoord c x - a) :=
      e.trans ((localPhase_near ma).comp_tendsto (by simpa only [ContinuousAt, q] using (show ContinuousAt _ (core c a t) from hsmooth.continuous)))

    exact ((n.frameRegularity _).phase h (transverseCoord_normal c p ma t)).congr
      (nhdsWithin_le_nhds near) near.eq_of_nhds
  have ne : transverseCoord c y ≠ a := by
    obtain ⟨⟨t, b⟩, m, rfl⟩ := hy
    intro eq
    have : b = a := (congrArg Prod.snd (coordinates_eq c m)).symm.trans eq
    subst b
    exact h (by rw [p.support]; exact ⟨_, rfl⟩)
  apply (phaseLine_off h).sectionWithinAt_iff_ratio.mpr
  rw [div_one]
  exact (((localPhase_continuousOn ma ne).comp hsmooth.continuous).congr e.symm).continuousWithinAt

lemma Writhe.StrandExchange.extendedPhase_ratio_tail {b : Skein.Euclidean 2} (ma : ‖a‖ < 1)
    (mb : ‖b‖ < 1) :
    ∃ K ⊆ patch c, IsCompact K ∧ EqOn (extendedPhase c a) (extendedPhase c b) Kᶜ := by
  classical
  let S := (univ : Set Circle) ×ˢ
    Metric.closedBall (0 : Skein.Euclidean 2) (max ((‖a‖+1)/2) ((‖b‖+1)/2))
  have sub : S ⊆ coilBore := fun z m => show ‖z.2‖ < 1 from
    lt_of_le_of_lt (by simpa [Metric.mem_closedBall] using m.2)
      (max_lt (by linarith) (by linarith))
  refine ⟨_, image_mono sub, (isCompact_univ.prod (isCompact_closedBall ..)).image_of_continuousOn
    (fun z m => (chart c (sub m)).continuous.continuousWithinAt), fun y h => ?_⟩

  by_cases hy : y ∈ patch c
  · obtain ⟨z, m, rfl⟩ := hy
    have nz : z ∉ S := fun q => h ⟨_, q, rfl⟩
    have h : max ((‖a‖+1)/2) ((‖b‖+1)/2) < ‖z.2‖ := by
      by_contra! le
      exact nz ⟨trivial, Metric.mem_closedBall.mpr (by simpa using le)⟩
    have nz := max_lt_iff.mp h
    rw [extendedPhase_eq c a m, extendedPhase_eq c b m, localPhase_far ma nz.1.le,
        localPhase_far mb nz.2.le]
  · simp [extendedPhase, hy]

variable {b : Skein.Euclidean 2}

lemma Writhe.StrandExchange.compactTrivialization_ratio (ma : ‖a‖ < 1) (mb : ‖b‖ < 1)
    (n : CompactFraming X.toOpenManifold w) (p : ParallelFraming c.f a true w)
    {v} (k : CompactFraming X.toOpenManifold v) (q : ParallelFraming c.f b true v) :
    Writhe.CompactTrivialization (phaseLine X.toOpenManifold w / phaseLine X.toOpenManifold v)
      (extendedPhase c a / extendedPhase c b) := by
  obtain ⟨K, sub, cp, e⟩ := extendedPhase_ratio_tail c ma mb
  have e' : EqOn (extendedPhase c a / extendedPhase c b) 1 Kᶜ := fun _ m =>
    div_eq_one.mpr (e m)
  refine ⟨fun x => ?_, mem_of_superset cp.compl_mem_cocompact e'⟩
  by_cases mx : x ∈ patch c
  · exact (extendedPhase_axis c p ma n mx).div (extendedPhase_axis c q mb k mx)
  have ow : x ∉ support w := by
    rw [p.support]
    rintro ⟨t, rfl⟩
    exact mx ⟨(t, a), ma, rfl⟩
  have ov : x ∉ support v := by
    rw [q.support]
    rintro ⟨t, rfl⟩
    exact mx ⟨(t, b), mb, rfl⟩
  have one := (phaseLine_off ow).div (phaseLine_off ov)
  rw [div_one] at one
  have mk : x ∈ Kᶜ := fun m => mx (sub m)
  exact one.congr (nhdsWithin_le_nhds (mem_of_superset
    (cp.isClosed.isOpen_compl.mem_nhds mk) e')) (e' mk)

structure Writhe.StrandExchange.Pair (a b : Skein.Euclidean 2)
    (m n : ColoredLink X.toOpenManifold) :
    Prop where
  ma : ‖a‖ < 1
  mb : ‖b‖ < 1
  blue : ParallelFraming c.f a true n.blue
  red : ParallelFraming c.f b true m.red
  negative : m.blue = reverse n.blue
  zero : n.red = 0

variable {c}
variable {m n s : ColoredLink X.toOpenManifold}

abbrev Writhe.StrandExchange.phaseRatio (c : Writhe.StrandExchange.Tube X)
    (a b : Skein.Euclidean 2) :=
  (extendedPhase c b / extendedPhase c a) * (extendedPhase c b / extendedPhase c a)

lemma Writhe.StrandExchange.Pair.ratio (p : Pair c a b m n) :
    Writhe.CompactTrivialization (Writhe.phaseBundle m / Writhe.phaseBundle n)
      (phaseRatio c a b) := by
  have q :=
    compactTrivialization_ratio c p.mb p.ma m.compactFramingRed p.red n.compactFramingBlue p.blue
  rw [show Writhe.phaseBundle m / Writhe.phaseBundle n =
      (phaseLine X.toOpenManifold m.red / phaseLine X.toOpenManifold n.blue) *
    (phaseLine X.toOpenManifold m.red / phaseLine X.toOpenManifold n.blue) by
      rw [Writhe.phaseBundle, Writhe.phaseBundle, p.negative, p.zero,
          reverse_normalMap n.compactFramingBlue.frameRegularity, phaseLine_zero]
      simp only [mul_one, div_eq_mul_inv]
      ac_rfl]
  exact q.mul q

lemma Writhe.StrandExchange.Pair.weight (p : Pair c a b m n) : m.charge = n.charge :=
  sub_eq_zero.mp (((Writhe.phaseBundle_pic m).div (Writhe.phaseBundle_pic n)).eq_zero.mpr
      ⟨_, p.ratio⟩)

abbrev Writhe.StrandExchange.longitudinalPhase (c : Writhe.StrandExchange.Tube X) (u : X.X → Circle)
    (v : Skein.Euclidean 2) :=
  u ∘ core c v ∘ spin

variable {u v : X.X → Circle} {r : ℝ}

lemma Writhe.StrandExchange.sweep_longitudinalPhase {k : Circle}
    (p : AngleChange (longitudinalPhase c u a) r)
    (e : ∀ t, v (c.f (t, a)) = k * u (c.f (t, a))) :
    AngleChange (longitudinalPhase c v a) r :=
  (p.const_mul k).congr fun _ _ => (e _).symm

lemma Writhe.StrandExchange.sweep_across (ma : ‖a‖ < 1) (mb : ‖b‖ < 1)
    (ct : ContinuousOn u (patch c)) (p : AngleChange (longitudinalPhase c u a) r) :
    AngleChange (longitudinalPhase c u b) r := by
  let v (t : ℝ) := (1-t) • a + t • b
  have le t (m : t ∈ seg) : ‖v t‖ < 1 := by
    simpa only [Metric.mem_ball, dist_zero_right] using
      (convex_ball (0 : Skein.Euclidean 2) 1
        (show a ∈ Metric.ball 0 1 from by simpa using ma)
        (show b ∈ Metric.ball 0 1 from by simpa using mb)
        (sub_nonneg.mpr m.2) m.1 (sub_add_cancel ..))

  have v0 : v 0 = a := by simp [v]
  have v1 : v 1 = b := by simp [v]
  rw [← v0] at p
  rw [← v1]
  refine AngleChange.homotopy (h := fun t => longitudinalPhase c u (v t)) p ?_ ?_
  · exact (ct.comp (s := coilBore) (fun z m => (chart c m).continuous.continuousWithinAt)
      (fun _ m => ⟨_, m, rfl⟩)).comp ((spin_cont.comp continuous_snd).prodMk
      (show Continuous (v ∘ Prod.fst) from (show Continuous v by unfold v; fun_prop).comp continuous_fst)
      |>.continuousOn) (fun z m => le _ m.1)
  · simp [longitudinalPhase, spin_zero, spin_one]

lemma Writhe.StrandExchange.sweep_inv_axis (r : OrientedLoop X.orientation w (core c a))
    (full : support w = range (core c a))
    (n : CompactFraming X.toOpenManifold w) (ct : ContinuousOn u (support w)) :
    AngleChange (longitudinalPhase c u a) (-(Writhe.winding X.orientation (reverse w) u : ℝ)) := by
  have k := r.rev
  have eq : support (reverse w) = range (fun t => core c a t⁻¹) := by
    rw [supp_reverse, full]
    exact (range_comp (core c a) Inv.inv).trans
      (by rw [(show Surjective (Inv.inv : Circle → Circle) from inv_surjective).range_eq, image_univ]) |>.symm
  apply (Writhe.winding_sweep n.reverse k eq (supp_reverse w ▸ ct)).reverse.congr
  intro t _
  simp [longitudinalPhase, spin_sub, spin_one]

variable {d : Disjoint m.s s.s} {e : Disjoint n.s s.s}

lemma Writhe.StrandExchange.Pair.continuousOn_quotient (p : Pair c a b m n)
    (sep : Disjoint s.s (patch c))
    (h : Writhe.Phase (n.union s e) u) :
    ContinuousOn (u / extendedPhase c a) (patch c) := by
  intro x mx
  have off := Set.disjoint_left.mp sep.symm mx
  have t := h.1 x
  unfold Line.SectionAt Line.SectionWithinAt at t
  rw [Writhe.phaseBundle_union, map_mul, Writhe.phaseBundle_off off, mul_one, Writhe.phaseBundle,
      p.zero, phaseLine_zero, mul_one, mul_one] at t
  have q : (phaseLine X.toOpenManifold n.blue).SectionAt u x := t
  have r := q.continuous (extendedPhase_axis c p.blue p.ma n.compactFramingBlue mx)
  rw [continuousWithinAt_univ] at r
  exact r.continuousWithinAt

lemma Writhe.StrandExchange.phaseRatio_longitudinalPhase (ma : ‖a‖ < 1)
    (p : AngleChange (longitudinalPhase c u a) r) (v w : Skein.Euclidean 2) :
    AngleChange (longitudinalPhase c (phaseRatio c v w * u) a) r := by
  let k := Writhe.StrandExchange.localPhase w a / Writhe.StrandExchange.localPhase v a
  refine sweep_longitudinalPhase (k := k * k) p (fun t => ?_)
  have m : (t, a) ∈ coilBore := ma
  simp [phaseRatio, k, extendedPhase_eq c _ m]

lemma Writhe.StrandExchange.Pair.writhe (S : RedCorrectionInvariant) (p : Pair c a b m n)
    (sep : Disjoint s.s (patch c))
    (z : (m.union s d).charge = 0) :
    Writhe.writhe X (m.union s d) = Writhe.writhe X (n.union s e) := by
  obtain ⟨u, h⟩ := (Writhe.phase_iff (n.union s e)).mp (by
    rw [ColoredLink.charge_union, ← p.weight, ← ColoredLink.charge_union d]; exact z)
  have k : Writhe.Phase (m.union s d) (phaseRatio c a b * u) := by
    have h' := p.ratio.mul h
    rw [Writhe.phaseBundle_union, ← mul_assoc, div_mul_cancel,
        ← Writhe.phaseBundle_union _ _ d] at h'
    exact h'
  rw [Writhe.writhe_eq S h, Writhe.writhe_eq S k, Writhe.weightedWinding_union h.continuousOn,
      Writhe.weightedWinding_union k.continuousOn]
  have cu := h.continuousOn
  have cv := k.continuousOn
  rw [ColoredLink.union_s] at cu cv
  have eq : Writhe.weightedWinding X s (phaseRatio c a b * u) = Writhe.weightedWinding X s u :=
    Writhe.weightedWinding_congr (cv.mono subset_union_right) (fun x mx => by
      simp [phaseRatio, extendedPhase, Set.disjoint_left.mp sep mx])
  rw [eq, add_left_inj, Writhe.weightedWinding, Writhe.weightedWinding, p.zero, Writhe.winding_zero]
  have la := axis_circuit c p.blue p.ma
  have cu' := (cu.mono subset_union_left).mono subset_union_left
  have pa := Writhe.winding_sweep n.compactFramingBlue la p.blue.support cu'
  have qa :
      AngleChange (longitudinalPhase c (u / extendedPhase c a) a)
        (Writhe.winding X.orientation n.blue u : ℝ) := by
    refine sweep_longitudinalPhase (k := (Writhe.StrandExchange.localPhase a a)⁻¹) pa (fun t => ?_)
    rw [Pi.div_apply, extendedPhase_eq c a (show (t, a) ∈ coilBore from p.ma)]
    exact div_eq_inv_mul ..

  have qb := sweep_across p.ma p.mb (p.continuousOn_quotient sep h) qa
  have pb : AngleChange (longitudinalPhase c u b) (Writhe.winding X.orientation n.blue u : ℝ) := by
    refine sweep_longitudinalPhase (k := Writhe.StrandExchange.localPhase a b) qb (fun t => ?_)
    rw [Pi.div_apply, extendedPhase_eq c a (show (t, b) ∈ coilBore from p.mb),
      div_eq_inv_mul, mul_inv_cancel_left]
  have blue :
      (-Writhe.winding X.orientation m.blue (phaseRatio c a b * u)) =
        Writhe.winding X.orientation n.blue u := by
    have cb := (cv.mono subset_union_left).mono subset_union_left
    rw [p.negative, supp_reverse] at cb
    rw [p.negative]
    exact_mod_cast (sweep_inv_axis la p.blue.support n.compactFramingBlue cb).unique
      (phaseRatio_longitudinalPhase p.ma pa a b)
  have red :
      Writhe.winding X.orientation m.red (phaseRatio c a b * u) =
        Writhe.winding X.orientation n.blue u := by
    have cb := (cv.mono subset_union_left).mono subset_union_right
    exact_mod_cast (Writhe.winding_sweep m.compactFramingRed (axis_circuit c p.red p.mb) p.red.support cb).unique
      (phaseRatio_longitudinalPhase p.mb pb a b)
  omega

lemma Writhe.StrandExchange.coil_plane_norm (r : ℝ) : ‖coilPlane r‖ = |r| := by
  rw [show coilPlane r = EuclideanSpace.single 1 r from by
    ext i; fin_cases i <;> simp [coilPlane, zip2_fst, zip2_snd]]
  simp

variable {f : SolidTorusChart.X → X.X} {r t : ℝ}

lemma Writhe.StrandExchange.pair (h : StrandExchange X.orientation f r t m n s) :
    Pair ⟨f, h.pos, h.inj⟩ (coilPlane r) (coilPlane t) m n := by
  have ma := (coil_plane_norm r).trans_lt h.short_r
  refine ⟨ma, (coil_plane_norm t).trans_lt h.short_t, h.aligned, h.positive, ?_, h.off⟩
  funext x
  by_cases mx : x ∈ support m.blue
  · rw [h.negative.support] at mx
    obtain ⟨v, rfl⟩ := mx
    apply (LocalDiffeoAt.cancel (h.pos (v, coilPlane r) ma).regular).mp
    rw [← reverse_back]
    refine DFunLike.ext _ _ (fun z => ?_)
    rw [reverse_apply]
    ext i
    fin_cases i
    · exact (h.negative.first v z).trans
        ((flip_fst _).trans (h.aligned.first v z)).symm
    · exact (h.negative.second v z).trans
        ((flip_snd _).trans (congrArg Neg.neg (h.aligned.second v z))).symm
  rw [zero_of_off mx]
  rw [h.negative.support, ← h.aligned.support, ← supp_reverse] at mx
  rw [zero_of_off mx]

lemma Barrel.StrandExchange.weight_eq (h : StrandExchange X.orientation f r t m n s) :
    m.charge = n.charge :=
  (Writhe.StrandExchange.pair h).weight

lemma Writhe.StrandExchange.writhe_contra (S : RedCorrectionInvariant)
    (h : StrandExchange X.orientation f r t m n s)
    (z : (m.union s d).charge = 0) :
    Writhe.writhe X (m.union s d) = Writhe.writhe X (n.union s e) :=
  (pair h).writhe S h.red_eq_zero z

end Disk

end

end OAI.Geometry.ExoticSphere
