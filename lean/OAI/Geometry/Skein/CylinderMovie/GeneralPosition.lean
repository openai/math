import OAI.Geometry.Skein.CylinderMovie.Families
import OAI.Geometry.Skein.CylinderMovie.MovingPlacements
import OAI.Geometry.Skein.FramedFamily.DiffeomorphismStability
import OAI.Topology.IntervalSubdivision

/-!
Tilting the time coordinate avoids triple singular events in a smooth one-parameter family of
movies.
-/

namespace OAI.Geometry.Skein.CylinderMovie

noncomputable section

set_option backward.isDefEq.respectTransparency false

open Manifold.Gluing Manifold.Cutting Set Filter Function _root_.Topology _root_.Manifold
open Skein TangleCategory EnhancedSewing FramedFamily PhasedTangle BallGerm

variable {h : PhaseMode} {K : BallOperations}
variable {M N : Manifold.Collars.CollaredPiece 2} {b : Background h M} {c : Background h N}
variable {k : ℕ} {P : OpenManifold k} {s : Set P.X}
variable {x y : DecoratedTangle b}

def singularPoints (a : Picture K M) (t : OpenUnit) : Set M.inside.X :=
  {q | ¬ CylinderMovie.RegularAt a (q,t)}

def AtMostTwoSingular (a : Picture K M) : Prop :=
  ∀ t, (singularPoints a t).encard ≤ 2

lemma Regular.singularPoints {a : Picture K M} {t} (h : CylinderMovie.Regular a t) :
    singularPoints a t = ∅ :=
  eq_empty_iff_forall_notMem.mpr fun q hq => hq (h q)

lemma atMostTwoSingular_regular {a : Picture K M} (h : ∀ t, CylinderMovie.Regular a t) :
    AtMostTwoSingular a := by intro t; simp [(h t).singularPoints]

lemma AtMostTwoSingular.reorderPins {a a' : Picture K M} (h : AtMostTwoSingular a)
    {d} (e : SignedPermutation a d a') : AtMostTwoSingular a' :=
  fun t => (encard_mono (b := singularPoints a t)
    (fun _ h => mt e.goodAt h)).trans (h t)

lemma TimePullback.singularPoints {x' y' : DecoratedTangle b} {a : Movie K x y} {v : Movie K x' y'}
    {f} (h : TimePullback f a.val v.val) (t) :
    singularPoints v.val (f t) = singularPoints a.val t :=
  Set.ext fun _ => not_congr h.regularAt

lemma Spliced.atMostTwoSingular {z : DecoratedTangle b} {a : Movie K y z} {a' : Movie K x y}
    {v : Movie K x z}
    (h : Spliced a.val y a'.val v.val) (ha : AtMostTwoSingular a.val)
      (ha' : AtMostTwoSingular a'.val) :
    AtMostTwoSingular v.val := by
  intro t
  rcases lt_trichotomy t midTime with e|rfl|e
  · obtain ⟨u, rfl⟩ := via_lower e
    rw [h.timePullbackL.singularPoints]
    exact ha' _
  · simp [h.seam_rest.regular.singularPoints]
  · obtain ⟨u, rfl⟩ := via_upper e
    rw [h.timePullbackU.singularPoints]
    exact ha _

lemma PlacedAlong.atMostTwoSingular_iff {p q : DecoratedTangle c} {a : Movie K x y}
    {v : Movie K p q}
    {f : OpenUnit → Unary b c} (d : PlacedAlong f a.val v.val) (hf : OperationFamily f) :
    AtMostTwoSingular v.val ↔ AtMostTwoSingular a.val := by
  have e t : singularPoints v.val t = frameMap (f t) '' singularPoints a.val t := by
    ext r
    constructor
    · intro h
      obtain ⟨r, rfl⟩ := by_contradiction fun hr => h (d.regular_out hr)
      exact ⟨r, mt (d.regularAt hf).mpr h, rfl⟩
    · rintro ⟨r, h, rfl⟩
      exact mt (d.regularAt hf (z := (r, t))).mp h
  unfold AtMostTwoSingular
  refine forall_congr' fun t => ?_
  rw [e, InjOn.encard_image]
  exact ((f t).placements ()).inj.injOn

section Stability
variable {n : ℕ} {A B : OpenManifold n} {p : P.X}

lemma positive_near_relative
    {f : P.X × A.X → B.X} {w : A.X} (hp : p ∈ s)
    (hf : SmoothGermWithin (P.prod A) B f (Prod.fst ⁻¹' s) (p, w))
    {u : Orientation.Field A} {v : Orientation.Field B}
      (h : Manifold.Orientation.PreservesOrientationAt u v (fun x => f (p, x)) w) :
    ∀ᶠ z in fiberNhds s (p, w), Manifold.Orientation.PreservesOrientationAt u v
      (fun x => f (z.1, x)) z.2 := by
  obtain ⟨g, hg, e⟩ := hf
  have j := h.germ (e.symm.comp_tendsto (tends_slice hp))
  have t := Manifold.Orientation.stable_positiveAt (P := P.prod A) u v (fun z x => g (z.1, x))
    Prod.snd (p := (p, w))
    (SmoothAt.comp (g := g) (f := fun z : (P.X × A.X) × A.X => (z.1.1, z.2))
      (B := P.prod A) (A := (P.prod A).prod A)
      (x := ((p, w), w)) hg (smoothAt_fst.fst.pair smoothAt_snd)).atPoint smoothAt_snd.atPoint j.regular
  filter_upwards [(t.and (localDiffeoAt_slice_near hg j.regular)).filter_mono nhdsWithin_le_nhds,
    self_mem_nhdsWithin, eventually_eventually_nhdsWithin.mpr e]
    with z a hz ez
  exact ((a.1 a.2).mpr j).germ ((show g =ᶠ[fiberNhds s z] f from ez).comp_tendsto (tends_slice hz))

lemma crown_positive [T2Space A.X] (u : Orientation.Field A)
    {f : P.X × A.X → A.X} (hp : p ∈ s)
    (hf : ∀ w, SmoothGermWithin (P.prod A) A f (Prod.fst ⁻¹' s) (p, w))
    (base : ∀ w, f (p, w) = w)
    {D : Set A.X} (hD : IsCompact D)
    (fixed : ∀ᶠ q in 𝓝[s] p, ∀ x ∉ D, f (q, x) = x) :
    ∀ᶠ q in 𝓝[s] p,
      Manifold.Orientation.PreservesOrientation u u (fun x => f (q, x)) ∧
        Bijective (fun x => f (q, x)) := by
  have pos :
      ∀ᶠ q in 𝓝[s] p, ∀ x ∈ D, Manifold.Orientation.PreservesOrientationAt u u
        (fun y => f (q, y)) x :=
    compact_uniform hD (fun w _ => positive_near_relative hp (hf w)
      (by simp only [base]; exact (Manifold.Orientation.PreservesOrientation.identity u).pointwise w))
  filter_upwards [fixed, pos, diffeoNearId_open hp hf base hD fixed] with q h j e
  obtain ⟨g, hg⟩ := e
  refine ⟨Manifold.Orientation.positive_of fun x => ?_, by simp_rw [← hg]; exact g.bijective⟩
  by_cases hx : x ∈ D
  · exact j x hx
  exact ((Manifold.Orientation.PreservesOrientation.identity u).pointwise x).germ
    (mem_of_superset (hD.isClosed.isOpen_compl.mem_nhds hx)
      (fun _ hy => (h _ hy).symm))

end Stability

lemma slant_id {a v : Picture K M} (r : Placed id 1 [] [] a v) : v = a :=
  GermDiagram.ext ((gaugePull_id v.field).symm.trans r.field) (by rw [r.labeledGerms, LabeledGerm.map_id]; simp)

lemma slant_event {e : Manifold.Collars.OrientedEmbedding (CylinderMovie.cylinder M)
      (CylinderMovie.cylinder M)}
    {a v : Movie K x y} (r : Placed e.f 1 [] [] a.val v.val) {z}
    (hz : ¬ CylinderMovie.RegularAt v.val (e.f z)) :
    z ∈ a.val.centers ∨
      ¬ Manifold.TransverseHeight.TransverseAt (Ambient M) a.val.w (timeCoord ∘ e.f) z := by
  by_cases he : e.f z ∈ v.val.centers
  · left
    rw [r.centers, centers_nil, empty_union, union_empty] at he
    obtain ⟨w, hw, eq⟩ := he
    exact e.inj eq ▸ hw
  · right
    have wn : pullFrame (Ambient M) e.f v.val.w = a.val.w := congrArg Field.frame r.field
    rw [← wn, Manifold.TransverseHeight.transverseAt_pullback (place_here e z) smooth_height]
    exact fun h => hz ⟨he, (lit_iff_clear (v.admissible.phaseCompatible _ he).regularFrame).mpr h⟩

section
variable {b : P.X → Background h M} {x y : ∀ p, DecoratedTangle (b p)}
  {a : ∀ p, Movie K (x p) (y p)}

lemma PictureFamily.slant (ha : PictureFamily P s a)
    (e : P.X → Manifold.Collars.OrientedEmbedding (CylinderMovie.cylinder M)
        (CylinderMovie.cylinder M))
    (hsmooth : ∀ p ∈ s, ∀ z, SmoothGermWithin (P.prod (Ambient M)) (Ambient M)
      (fun w => (e w.1).f w.2) (Prod.fst ⁻¹' s) (p, z))
    (surj : ∀ p ∈ s, Surjective (e p).f)
    (vert : ∀ p ∈ s, ∀ z, ((e p).f z).1 = z.1)
    (off : ∀ᶠ z in cocompact (CylinderMovie.cylinder M).X, ∀ p ∈ s, (e p).f z = z) :
    ∃ v : ∀ p, Movie K (x p) (y p), PictureFamily P s v ∧
      ∀ p ∈ s, Placed (e p).f 1 [] [] (a p).val (v p).val := by
  classical
  choose g r _ using fun p => exists_placed (e p) 1 [] [] (a p).val (a p).val.field
  let L p := ambientWeight (b p)
  have pe : GaugedPlacementFamily h P s L L e 1 :=
    ⟨hsmooth, GaugeOn.refl.congr (L := uncurry L) (fun _ _ => rfl)
      (fun z hz => congrArg (b z.1).phases (vert _ hz z.2).symm) (fun _ _ => rfl)⟩

  have gs : DiagramFamily h P s L g :=
    ha.regularFamily.map pe (fun p _ => (r p).field)
      (fun p _ => by rw [(r p).labeledGerms]; simp)
      (fun p hp y h => (h (surj p hp y)).elim)

  have gt :
      ∀ᶠ z in cocompact (CylinderMovie.cylinder M).X, ∀ p ∈ s, (g p).field z =
        (a p).val.field z := by
    let := (CylinderMovie.cylinder M).hausdorff
    obtain ⟨D, hD, h⟩ := mem_cocompact.mp off
    filter_upwards [hD.compl_mem_cocompact] with z hz p hp
    have he : (e p).f =ᶠ[𝓝 z] id :=
      mem_of_superset (hD.isClosed.isOpen_compl.mem_nhds hz)
        (fun _ hw => h hw p hp)
    rw [← (r p).field, gaugePull_germ _ he (g' := 1) rfl, gaugePull_id]

  let v (p : P.X) : Movie K (x p) (y p) :=
    if hp : p ∈ s then
      ⟨g p, gs.admissible p hp, (strip (x p) (y p)).change (a p).property.2
        (gt.mono fun _ hw => (hw p hp).symm)⟩
    else a p
  have ev p (hp : p ∈ s) : (v p).val = g p := by simp [v,hp]
  exact ⟨v, ha.compact_change (gs.congr (fun p hp => (ev p hp).symm) (fun _ _ => rfl))
    (gt.mono fun z hw p hp => (congrArg (fun t => t.field z) (ev p hp)).trans (hw p hp)),
    fun p hp => by rw [ev p hp]; exact r p⟩

end
open OAI.Analysis.Transversality.JetInterpolation

variable {W : Type} [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]

lemma stud_specks {U : Manifold.Collars.OrientedManifold 4} {i : ChartFamily K R U} {s} {w}
    (h : ConeFamily s i w) :
    Manifold.TransverseHeight.LocallyInSmoothGraph U.toOpenManifold {z | z.1 ∈ s ∧ z.2 = i.center z.1} := by
  rintro ⟨p, z⟩ ⟨hp, _⟩
  obtain ⟨g, hg, e⟩ := (h.smooth p hp).comp (f := fun p => (p, 0)) (x := p)
      (s := s) (A := R) (B := R.prod (TangleCategory.Euclidean 4))
    (smoothAt_id.pair (smoothAt_const _)).smoothGermWithin hp self_mem_nhdsWithin
  have t : Tendsto Prod.fst (𝓝 (p, z)) (𝓝 p) := continuous_fst.continuousAt
  exact ⟨g, hg, (t.eventually (eventually_nhdsWithin_iff.mp e)).mono
    fun _ he m => Eq.trans (he m.1) m.2.symm⟩

section
variable {U : Manifold.Collars.OrientedManifold 4}

private def exceptional (s : Set ℝ) (a : ℝ → GermDiagram K U)
    (D : ℝ × U.X → Manifold.TransverseHeight.PerturbationData W) (q : QuinticCoeffs W) (p : ℝ)
      (z : U.X) : Prop :=
  p ∈ s ∧ (z ∈ (a p).centers ∨
    ¬ Manifold.TransverseHeight.TransverseAt U.toOpenManifold (a p).w (fun y => Manifold.TransverseHeight.perturb q (D (p, y))) z)

private theorem exceptional_dense {a : ℝ → GermDiagram K U} {L s} (ha : DiagramFamily h R s L a)
    (D : ℝ × U.X → Manifold.TransverseHeight.PerturbationData W) :
    Dense (Manifold.TransverseHeight.tripleLocus U.toOpenManifold D (exceptional s a D))ᶜ := by
  obtain ⟨l, hl⟩ := ha.chartsRepresent
  let J := {i // i ∈ l}
  let : Finite J := l.finite_toSet
  let := U.secondCountable
  let e (j : Option J) q p z :=
    match j with
    | none => p ∈ s ∧ RegularFamilyAt R U.toOpenManifold s (fun p => (a p).w) (p,z) ∧
        ¬ Manifold.TransverseHeight.TransverseAt U.toOpenManifold (a p).w (fun y => Manifold.TransverseHeight.perturb q (D (p, y))) z
    | some i => p ∈ s ∧ z = i.val.center p
  have hc (j : Option J) :
      Manifold.TransverseHeight.HasCriticalCharts U.toOpenManifold D (e j) := by
    cases j with
    | none => exact Manifold.TransverseHeight.hasCriticalCharts_nontransverse (n := 2) s (fun p => (a p).w)
    | some i => exact (stud_specks (hl.coneFamily _ i.property)).hasCriticalCharts

  refine (Manifold.TransverseHeight.dense_compl_of_dimH (Manifold.TransverseHeight.dimH_tripleLocus
        hc)).mono ?_
  refine compl_subset_compl.mpr ?_
  rintro q ⟨p, t, x, xinj, h⟩
  refine ⟨p, t, x, xinj, fun j => ⟨(h j).1, ?_, (h j).2.2⟩⟩
  obtain ⟨hp, bad⟩ := (h j).2.1
  by_cases hd : x j ∈ (a p).centers
  · obtain ⟨i, m, eq⟩ := (hl.mem_dot hp).mp hd
    exact ⟨some ⟨i, m⟩, hp, eq⟩
  · exact ⟨none, hp, (ha.phaseCompatible p hp _ hd).regularFrame, bad.resolve_left hd⟩

end

private lemma d_untouched
    {f g : P.X → ℝ} {w : P.X → W} {z : P.X}
    (hf : SmoothAt P R f z) (hg : SmoothAt P R g z)
    (hw : SmoothAt P (.self W rfl) w z)
    (hz : g z = 0) (q : QuinticCoeffs W) :
    derivAt P R (fun y => Manifold.TransverseHeight.perturb q (f y, g y * g y, w y)) z =
      derivAt P R f z := by
  let j y := Manifold.TransverseHeight.perturb q (0, g y, w y)
  have hj : SmoothAt P R j z :=
    Manifold.TransverseHeight.smooth_perturb (smoothAt_const (B := .self (QuinticCoeffs W) rfl) q)
      ((smoothAt_const (B := R) 0).pair (hg.pair hw))
  have jz : j z = 0 := by simp [j,Manifold.TransverseHeight.perturb,weightedEval,hz]
  rw [show (fun y => Manifold.TransverseHeight.perturb q (f y, g y * g y, w y)) = f + g *
      j from funext fun y => by
    simp [Manifold.TransverseHeight.perturb, weightedEval, j, mul_assoc]]
  have mul := hg.diff.hasMFDerivAt.mul (p := g) (q := j)
    (p' := derivAt P R g z) (q' := derivAt P R j z) hj.diff.hasMFDerivAt
  erw [hz, jz, zero_smul, zero_smul, add_zero] at mul
  have add := hf.diff.hasMFDerivAt.add (f := f) (f' := derivAt P R f z) mul
  erw [add_zero] at add
  exact add.mfderiv

open Classical in
private def toTime (t : ℝ) : OpenUnit :=
  if h : t ∈ OpenUnit then ⟨t, h⟩ else midTime

private lemma toTime_val {t} (h : t ∈ OpenUnit) : (toTime t).val = t := by simp [toTime, h]

private lemma smooth_toTime {t} (h : t ∈ OpenUnit) : SmoothAt R openUnitInterval toTime t := by
  have r := pos_localDiffeo ⟨t, h⟩
  refine r.localDiffeoAt_inv.smoothAt.congr ?_
  exact (r.right.and (show ∀ᶠ x in 𝓝 t, x ∈ OpenUnit from isOpen_Ioo.mem_nhds h)).mono
    fun _ ⟨e, m⟩ => Subtype.ext (e.trans (toTime_val m).symm)

private theorem slant_at (f : P.X × (CylinderMovie.cylinder M).X → ℝ) (p : P.X)
    (base : ∀ z, f (p, z) = timeCoord z)
    (hsmooth : ∀ z, SmoothAt (P.prod (Ambient M)) R f (p, z))
    {L : Set (CylinderMovie.cylinder M).X} (hL : IsCompact L)
    (off : ∀ q z, z ∉ L → f (q, z) = timeCoord z) :
    ∀ᶠ q in 𝓝 p, ∃ e : Manifold.Collars.OrientedEmbedding (CylinderMovie.cylinder M)
      (CylinderMovie.cylinder M), Surjective e.f ∧
      ∀ z, (e.f z).1 = z.1 ∧ timeCoord (e.f z) = f (q, z) := by
  let := (CylinderMovie.cylinder M).hausdorff
  have m z : f (p, z) ∈ OpenUnit := (base z).symm ▸ z.2.property
  have d : ∀ᶠ q in 𝓝 p, ∀ z ∈ L, f (q, z) ∈ OpenUnit :=
    hL.eventually_forall_of_forall_eventually fun z _ =>
      (hsmooth z).continuous (isOpen_Ioo.mem_nhds (m z))

  let g : P.X × (CylinderMovie.cylinder M).X → (CylinderMovie.cylinder M).X :=
    fun w => (w.2.1, toTime (f w))
  have sg z : SmoothAt (P.prod (Ambient M)) (Ambient M) g (p, z) :=
    smoothAt_snd.fst.pair ((smooth_toTime (m z)).comp (hsmooth z))
  have eq q z (h : f (q, z) = timeCoord z) : g (q, z) = z :=
    Prod.ext rfl (Subtype.ext (by rw [show _ = (toTime (f (q,z))).val from rfl,h,
      toTime_val z.2.property]))
  have near :=
    crown_positive (CylinderMovie.cylinder M).orientation (mem_univ p)
      (fun z => (sg z).smoothGermWithin)
    (fun z => eq p z (base z)) hL
    (.of_forall fun q z hz => eq q z (off q z hz))
  rw [nhdsWithin_univ] at near
  filter_upwards [d, near] with q d h
  refine ⟨⟨_, h.1, h.2.1⟩, h.2.2, fun z => ⟨rfl, toTime_val ?_⟩⟩
  by_cases mz : z ∈ L
  · exact d z mz
  rw [off q z mz]
  exact z.2.property

private def IsHeight (f : (CylinderMovie.cylinder M).X → ℝ) : Prop :=
  ∃ e : Manifold.Collars.OrientedEmbedding (CylinderMovie.cylinder M) (CylinderMovie.cylinder M),
    Surjective e.f ∧
    ∀ z, (e.f z).1 = z.1 ∧ timeCoord (e.f z) = f z

private def exceptionalSet (a : Picture K M) (f : (CylinderMovie.cylinder M).X → ℝ) (t : ℝ) :=
  {z | (z ∈ a.centers ∨ ¬ Manifold.TransverseHeight.TransverseAt (Ambient M) a.w f z) ∧ f z = t}

section Slant
variable {b : P.X → Background h M} {x y : ∀ p, DecoratedTangle (b p)}
  {a : ∀ p, Movie K (x p) (y p)}

private theorem slant_by (ha : PictureFamily P s a)
    (r : Set P.X) (f : P.X × (CylinderMovie.cylinder M).X → ℝ)
    (hsmooth : ∀ w, SmoothAt (P.prod (Ambient M)) R f w)
    (climbs : ∀ p ∈ s, IsHeight (fun z => f (p, z)))
    (off : ∀ᶠ z in cocompact (CylinderMovie.cylinder M).X, ∀ p, f (p, z) = timeCoord z)
    (keep : ∀ p ∈ r, ∀ z, f (p, z) = timeCoord z)
    (two : ∀ p ∈ s, p ∉ r → ∀ t,
      (exceptionalSet (a p).val (fun z => f (p, z)) t).encard ≤ 2) :
    ∃ v : ∀ p, Movie K (x p) (y p), PictureFamily P s v ∧
      (∀ p ∈ s, p ∈ r → v p = a p) ∧
      ∀ p ∈ s, p ∉ r → AtMostTwoSingular (v p).val := by
  let :
      Nonempty (Manifold.Collars.OrientedEmbedding (CylinderMovie.cylinder M)
          (CylinderMovie.cylinder M)) := ⟨.refl _⟩

  choose! e surj eq using climbs
  dsimp only at eq
  have fix p (hp : p ∈ s) z (h : f (p, z) = timeCoord z) : (e p).f z = z :=
    Prod.ext (eq p hp z).1 (Subtype.ext ((eq p hp z).2.trans h))

  obtain ⟨v, hv, r⟩ := ha.slant e (fun p hp z => by
    have m p (hp : p ∈ s) z : f (p, z) ∈ OpenUnit := by
      rw [← (eq p hp z).2]; exact ((e p).f z).2.property
    have sg : SmoothAt (P.prod (Ambient M)) (Ambient M)
        (fun w => (w.2.1, toTime (f w))) (p, z) :=
      smoothAt_snd.fst.pair ((smooth_toTime (m p hp z)).comp (hsmooth (p, z)))
    refine sg.smoothGermWithin.congr ?_
    filter_upwards [self_mem_nhdsWithin] with w hw
    exact Prod.ext (eq w.1 hw w.2).1.symm
      (Subtype.ext ((toTime_val (m w.1 hw w.2)).trans (eq w.1 hw w.2).2.symm)))
    surj (fun p hp z => (eq p hp z).1)
    (off.mono fun z h p hp => fix p hp z (h p))
  refine ⟨v, hv, ?_, ?_⟩
  · intro p hp pp
    have g : (e p).f = id := funext fun z => fix p hp z (keep p pp z)
    exact Subtype.ext (slant_id (g ▸ r p hp))
  · intro p hp pp t
    refine (encard_mono ?_).trans ((encard_image_le Prod.fst _).trans (two p hp pp t))
    intro x h
    obtain ⟨z, hz⟩ := surj p hp (x, t)
    exact ⟨z,⟨by rw [← funext (fun y => (eq p hp y).2)]; exact slant_event (r p hp) (hz.symm ▸ h),
      by dsimp only; rw [← (eq p hp z).2,hz]⟩,
      (eq p hp z).1.symm.trans (congrArg Prod.fst hz)⟩

end Slant

section
variable {b : ℝ → Background h M} {x y : ∀ p, DecoratedTangle (b p)}
  {a : ∀ p, Movie K (x p) (y p)} {s : Set ℝ}

/-- Perturbation in a rolling family, relative to a closed set of parameters. Bound on events
claimed away from that set. -/
theorem PictureFamily.atMostTwoSingular_relative (ha : PictureFamily R s a) (hs : IsCompact s)
    {r : Set ℝ} (hr : IsClosed r) :
    ∃ v : ∀ p, Movie K (x p) (y p), PictureFamily R s v ∧
      (∀ p ∈ s, p ∈ r → v p = a p) ∧
      ∀ p ∈ s, p ∉ r → AtMostTwoSingular (v p).val := by
  let := (CylinderMovie.cylinder M).hausdorff
  let := (CylinderMovie.cylinder M).secondCountable
  let := locallyCompact (Ambient M)
  obtain ⟨L, hL, cov⟩ := exists_compact_superset
    ((ha.singularLocus_compact hs).image continuous_snd)
  obtain ⟨N, w, sw, iw, jw⟩ :=
    Manifold.TransverseHeight.exists_injective_immersion_on_compact (Ambient M) hL
  let : T2Space (R.prod (Ambient M)).X :=
    inferInstanceAs (T2Space (ℝ × (CylinderMovie.cylinder M).X))
  let : SecondCountableTopology (R.prod (Ambient M)).X :=
    inferInstanceAs (SecondCountableTopology (ℝ × (CylinderMovie.cylinder M).X))
  obtain ⟨g, sg, _, gone, _⟩ := exists_smooth_separator (R.prod (Ambient M))
    ((hr.preimage continuous_fst).union
      (isOpen_interior.isClosed_compl.preimage continuous_snd))
    (s := Prod.fst ⁻¹' r ∪ Prod.snd ⁻¹' (interior L)ᶜ)
    isClosed_empty (disjoint_empty _)
  let D (y : ℝ × (CylinderMovie.cylinder M).X) := (timeCoord y.2, g y * g y, w y.2)
  have sd y :
      SmoothAt (R.prod (Ambient M)) (Manifold.TransverseHeight.perturbationSpace
          (Skein.Euclidean N)) D y :=
    (smooth_height.comp smoothAt_snd).pair
      (((sg y).mul (sg y)).pair (SmoothAt.comp (sw _) smoothAt_snd))
  let f q y := Manifold.TransverseHeight.perturb q (D y)
  have fix q p z (h : p ∈ r ∨ z ∉ interior L) :
      f q (p, z) = timeCoord z := by
    simp [f, Manifold.TransverseHeight.perturb, D, weightedEval, (gone (p, z)).mp h]

  let Q := OpenManifold.self (QuinticCoeffs (Skein.Euclidean N)) rfl
  have climbs : ∀ᶠ q in 𝓝 0, ∀ p ∈ s, IsHeight (fun z => f q (p, z)) := by
    refine hs.eventually_forall_of_forall_eventually (fun p _ => ?_)
    exact slant_at (P := Q.prod R) (fun y => f y.1.1 (y.1.2, y.2))
      (0, p) (fun z => Manifold.TransverseHeight.perturb_zero _)
      (fun z => Manifold.TransverseHeight.smooth_perturb smoothAt_fst.fst (SmoothAt.comp (sd _) (smoothAt_fst.snd.pair smoothAt_snd)))
      hL (fun _ _ h => fix _ _ _ (.inr (fun g => h (interior_subset g))))

  obtain ⟨q, safe, climb⟩ := (exceptional_dense ha.regularFamily D).inter_nhds_nonempty climbs
  refine slant_by ha r (f q)
    (fun y => Manifold.TransverseHeight.smooth_perturb (smoothAt_const (B := Q) q) (sd y))
    climb (mem_of_superset hL.compl_mem_cocompact
      (fun z hz p => fix q p z (.inr (fun g => hz (interior_subset g)))))
    (fun p hp z => fix q p z (.inl hp)) ?_

  intro p hp pp t

  have inside : exceptionalSet (a p).val (fun z => f q (p, z)) t ⊆ interior L := by
    intro z mz
    by_contra hz
    have bad : ¬ CylinderMovie.RegularAt (a p).val z := by
      rcases mz.1 with d|d
      · exact fun h => h.avoid d
      · intro h
        apply d
        have h' :=
          (lit_iff_clear ((a p).admissible.phaseCompatible _ h.avoid).regularFrame).mp h.lit
        unfold Manifold.TransverseHeight.TransverseAt Manifold.TransverseHeight.RegularOnKernel
        have gz := (gone (p, z)).mp (.inr hz)
        have dz : derivAt (Ambient M) R (fun z => f q (p, z)) z =
            derivAt (Ambient M) R timeCoord z :=
          d_untouched smooth_height (sg (p, z)).slice (sw z) gz q
        rw [dz]
        exact h'
    exact hz (cov ⟨(p, z), ⟨hp, bad⟩, rfl⟩)

  refine Manifold.TransverseHeight.encard_le_two safe p t (jw.mono (inside.trans interior_subset))
    ?_
  intro z mz
  have nz : g (p, z) ≠ 0 :=
    fun h => ((gone (p, z)).mpr h).elim pp (fun hh => hh (inside mz))
  exact ⟨⟨sd _, mul_ne_zero nz nz, iw z (interior_subset (inside mz))⟩,
    ⟨hp, mz.1⟩, mz.2⟩

end

theorem atMostTwoSingular_motion (a : Movie K x y) :
    ∃ v : Movie K x y, AtMostTwoSingular v.val ∧ Motion h (ambientWeight b) a.val v.val := by
  obtain ⟨g, hg, e, t⟩ :=
    (PictureFamily.const (s := unitIntervalSet) (P := R) a).atMostTwoSingular_relative
    isCompact_Icc (r := {0}) isClosed_singleton
  refine ⟨g 1, t 1 (right_mem_Icc.mpr zero_le_one) one_ne_zero, ?_⟩
  rw [← e 0 (left_mem_Icc.mpr zero_le_one) rfl]
  exact hg.motion

theorem pictureFamily_atMostTwoSingular {a v : Movie K x y}
    (ta : AtMostTwoSingular a.val) (tv : AtMostTwoSingular v.val)
    (hm : Motion h (ambientWeight b) a.val v.val) :
    ∃ g : ℝ → Movie K x y, g 0 = a ∧ g 1 = v ∧ PictureFamily R unitIntervalSet g ∧
      ∀ p ∈ unitIntervalSet, AtMostTwoSingular (g p).val := by
  obtain ⟨f, rfl, rfl, hf⟩ := motion_iff_pictureFamily.mp hm
  obtain ⟨g, hg, e, t⟩ := hf.atMostTwoSingular_relative isCompact_Icc
    (r := {0, 1}) ((finite_singleton _).insert _).isClosed
  refine ⟨g, e 0 (left_mem_Icc.mpr zero_le_one) (by simp),
    e 1 (right_mem_Icc.mpr zero_le_one) (by simp),hg,?_⟩
  intro p hp
  by_cases m : p ∈ ({0, 1} : Set ℝ)
  · rw [e p hp m]
    change p = 0 ∨ p = 1 at m
    rcases m with rfl|rfl <;> assumption
  exact t p hp m

end

end OAI.Geometry.Skein.CylinderMovie
