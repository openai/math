import OAI.Geometry.Skein.CupCap.NestedProfiles
import OAI.Geometry.Skein.CupCap.StripCoordinates
import OAI.Geometry.Tangle.BoundaryCharge
import OAI.Topology.AlexanderSpanier.ProductEuler

/-!
The support and orientation of the marks in a cup or cap determine the degree of its associated
morphism.
-/

namespace OAI.Geometry.Skein.CupCap

noncomputable section

set_option backward.isDefEq.respectTransparency false

open Manifold.Gluing Set Filter Function _root_.Topology FramedFamily

variable {b : ℝ × ℝ → ℝ} {c finish : ℝ} {z : ℝ × ℝ}

private lemma between (a b : ℝ) (i : unitInterval) :
    (1-i.val)*a + i.val*b ∈ uIcc a b := by
  rw [← segment_eq_uIcc, segment_eq_image]
  exact ⟨_, i.prop, rfl⟩

private lemma contractible_of_line_segments (s : Set (ℝ × ℝ)) (c r : ℝ) (p : (c, r) ∈ s)
    (v : ∀ x t, (x, t) ∈ s → ∀ z ∈ uIcc t r, (x, z) ∈ s)
    (w : ∀ x, (x, r) ∈ s → ∀ z ∈ uIcc x c, (z, r) ∈ s) :
    ContractibleSpace s := by
  have top (x : s) : (x.val.1, r) ∈ s := v _ _ x.prop r right_mem_uIcc
  let f : C(s, s) := ⟨fun x => ⟨_, top x⟩,
    (continuous_subtype_val.fst.prodMk continuous_const).subtype_mk _⟩
  let a : C(unitInterval × s, s) := ⟨fun z => ⟨_, v _ _ z.2.prop _ (between _ _ z.1)⟩, by fun_prop⟩
  let b : C(unitInterval × s, s) := ⟨fun z => ⟨_, w _ (top z.2) _ (between _ _ z.1)⟩, by fun_prop⟩
  apply (contractible_iff_id_nullhomotopic s).mpr
  exact ⟨⟨_, p⟩, ContinuousMap.Homotopic.trans (g := f)
    ⟨⟨a,by simp [a],by simp [a,f]⟩⟩ ⟨⟨b,by simp [b,f],by simp [b]⟩⟩⟩

namespace CupCoordinates

lemma lower (h : CupCoordinates b c finish) {q : ℝ} (q0 : -1 < q) :
    ContractibleSpace (square ∩ b ⁻¹' Iio q : Set _) := by
  obtain ⟨d, hd, col⟩ := h.collar
  obtain ⟨m, hm, u⟩ := exists_between (max_lt hd zero_lt_one)
  have mr : -m ∈ Band :=
    ⟨neg_lt_neg u, by linarith [(le_max_right d 0).trans_lt hm]⟩
  have lo (x) : b (x, -m) = -1 :=
    ((col x _).1 (neg_le_neg ((le_max_left ..).trans hm.le))).trans (h.low x)
  refine contractible_of_line_segments _ c (-m) ⟨⟨h.center, mr⟩, (lo c).trans_lt q0⟩ ?_ ?_
  · rintro x t ⟨⟨hx, ht⟩, i : b (x, t) < q⟩ z hz
    refine ⟨⟨hx, ordConnected_Ioo.uIcc_subset ht mr hz⟩, ?_⟩
    rcases mem_uIcc.mp hz with k|k
    · exact (h.mono x k.2).trans_lt ((lo x).trans_lt q0)
    · exact (h.mono x k.2).trans_lt i
  · rintro x ⟨⟨hx, _⟩, _⟩ z hz
    exact ⟨⟨ordConnected_Ioo.uIcc_subset hx h.center hz, mr⟩, (lo z).trans_lt q0⟩

lemma upper (h : CupCoordinates b c finish) {q : ℝ} (q0 : q < 1) :
    ContractibleSpace (square ∩ b ⁻¹' Ioi q : Set _) := by
  obtain ⟨r, hr, late⟩ := h.stationaryTail
  have mr : r ∈ Band := ⟨hr.1, hr.2.trans_le h.fin.2⟩
  obtain ⟨_, hp, peak⟩ := h.peak
  have hi : b (c, r) = 1 := (late _ _ le_rfl).trans (peak c (by simpa using hp.le))
  refine contractible_of_line_segments _ c r ⟨⟨h.center, mr⟩, q0.trans_eq hi.symm⟩ ?_ ?_
  · rintro x t ⟨⟨hx, ht⟩, i : q < b (x, t)⟩ z hz
    refine ⟨⟨hx, ordConnected_Ioo.uIcc_subset ht mr hz⟩, ?_⟩
    rcases mem_uIcc.mp hz with k|k
    · exact i.trans_le (h.mono x k.1)
    · exact (i.trans_le (h.mono x ht.2.le)).trans_eq (late _ _ k.1).symm
  · rintro x ⟨⟨hx, _⟩, i : q < b (x, r)⟩ z hz
    refine ⟨⟨ordConnected_Ioo.uIcc_subset hx h.center hz, mr⟩, ?_⟩
    rcases mem_uIcc.mp hz with k|k
    · exact i.trans_le (h.west _ (k.1.trans k.2) k.2 k.1)
    · exact i.trans_le (h.east _ k.1 (k.1.trans k.2) k.2)

end CupCoordinates

end

end OAI.Geometry.Skein.CupCap

namespace OAI.Geometry.Skein.CupCap

noncomputable section

set_option backward.isDefEq.respectTransparency false

open Manifold.Gluing Set Filter Function _root_.Topology FramedFamily

variable {b : ℝ × ℝ → ℝ} {c finish : ℝ} {z : ℝ × ℝ}

open TopologicalSpace OAI.Topology.AlexanderSpanier

variable {X : Type} [TopologicalSpace X] {n : ℤ}

abbrev Counts (s : Set X) (i : ℤ) := HasEuler s i

lemma counts_moves {Y : Type} [TopologicalSpace Y] {s : Set X} {t : Set Y}
    (count : Counts t n) (f : X → Y) (g : Y → X)
    (mf : MapsTo f s t) (mg : MapsTo g t s)
    (cf : ContinuousOn f s) (cg : ContinuousOn g t)
    (l : LeftInvOn g f s) (r : LeftInvOn f g t) :
    Counts s n :=
  hasEuler_homeomorph
    ⟨⟨mg.restrict _ _ _, mf.restrict _ _ _, fun y => Subtype.ext (r y.prop),
      fun x => Subtype.ext (l x.prop)⟩,
      cg.domRestrict.subtype_mk _, cf.domRestrict.subtype_mk _⟩ count

/-- Adjoin two disjoint open patches with overlaps. -/
private lemma ends [MetrizableSpace X] {S U V W : Set X} {u v : ℤ}
    (hs : IsLocallyClosed S) (hu : IsOpen U) (hv : IsOpen V) (hw : IsOpen W)
    (cover : S ⊆ W ∪ U ∪ V) (dj : Disjoint U V)
    (core : Counts (S ∩ W) n)
    (left : Counts (S ∩ U) u) (left' : Counts (S ∩ U ∩ W) u)
    (right : Counts (S ∩ V) v) (right' : Counts (S ∩ V ∩ W) v) :
    Counts S n := by
  have k := ((Euler.cover_open hw hu).restrict hs).union core left (i := u) (by
    rw [show (S ∩ W) ∩ (S ∩ U) = S ∩ U ∩ W by grind]
    exact left')
  rw [← inter_union_distrib_left, add_sub_cancel_right] at k
  have p := ((Euler.cover_open (hw.union hu) hv).restrict hs).union k right (i := v) (by
    rw [Set.disjoint_left] at dj
    rw [show (S ∩ (W ∪ U)) ∩ (S ∩ V) = S ∩ V ∩ W by grind]
    exact right')
  rw [← inter_union_distrib_left, inter_eq_self_of_subset_left cover, add_sub_cancel_right] at p
  exact p

def pullbackSupport (A : Set (X × ℝ)) (b : ℝ × ℝ → ℝ) :=
  {z : X × ℝ × ℝ | z.2 ∈ square ∧ (z.1,b z.2) ∈ A}

private def region (b : ℝ × ℝ → ℝ) (k : Set ℝ) :=
  {z : X × ℝ × ℝ | b z.2 ∈ k}

namespace CupCoordinates

variable {A : Set (X × ℝ)}

private lemma activeRegion (h : CupCoordinates b c finish) (nA : Counts (A ∩ Prod.snd ⁻¹' Band) n) :
    Counts (pullbackSupport A b ∩ region b Band) n := by
  let S := pullbackSupport A b ∩ region b Band
  let T := (A ∩ Prod.snd ⁻¹' Band) ×ˢ Ioo (-6 : ℝ) 6
  have input (z) (hz : z ∈ S) : z.2 ∈ strip b := ⟨hz.1.1, hz.2⟩
  have output (w) (hw : w ∈ T) : (w.1.2, w.2) ∈ longStrip := ⟨hw.1.2, hw.2⟩
  refine counts_moves (t := T) (Euler.prod_Ioo nA (by norm_num))
    (fun z => ((z.1, b z.2), h.len z.2))
    (fun w => (w.1.1, h.invCoords (w.1.2, w.2))) ?_ ?_ ?_ ?_ ?_ ?_
  · exact fun z hz => ⟨⟨hz.1.2, hz.2⟩, (h.coords_maps (input z hz)).2⟩
  · intro w hw
    have hl := h.invCoords_maps (output w hw)
    exact ⟨⟨hl.1, show (_, b _) ∈ A from
      by rw [h.width_invCoords (output w hw)]; exact hw.1.1⟩,hl.2⟩
  · exact ((continuous_fst.prodMk (h.smooth.continuous.comp continuous_snd)).prodMk
      (h.isLengthCoordinate.smooth.continuous.comp continuous_snd)).continuousOn
  · exact fun w hw => (continuousAt_fst.fst.prodMk
      ((h.invCoords_here (output w hw)).continuous.comp (x := w) (f := fun w : (X × ℝ) × ℝ => (w.1.2, w.2))
        (continuousAt_fst.snd.prodMk continuousAt_snd))).continuousWithinAt
  · exact fun z hz => Prod.ext rfl (h.invCoords_coords (input z hz))
  · exact fun w hw => Prod.ext (Prod.ext rfl (h.width_invCoords (output w hw)))
      (h.len_invCoords (output w hw))

private lemma side (h : CupCoordinates b c finish) {L : Set X} (nL : Counts L n)
    (k : Set ℝ) (agree : ∀ r ∈ k, ∀ x, (x, r) ∈ A ↔ x ∈ L)
    (cap : ContractibleSpace (square ∩ b ⁻¹' k : Set _))
    (collar : ContractibleSpace (k ∩ Band : Set _)) :
    Counts (pullbackSupport A b ∩ region b k) n ∧
      Counts (pullbackSupport A b ∩ region b k ∩ region b Band) n := by
  have p : pullbackSupport A b ∩ region b k = pullbackSupport (L ×ˢ k) b :=
    Set.Subset.antisymm
      (fun _ hz => ⟨hz.1.1, (agree _ hz.2 _).mp hz.1.2, hz.2⟩)
      (fun _ hz => ⟨⟨hz.1, (agree _ hz.2.2 _).mpr hz.2.1⟩, hz.2.2⟩)
  rw [p]
  constructor
  · rw [show pullbackSupport (L ×ˢ k) b = L ×ˢ (square ∩ b ⁻¹' k) from
      Set.ext fun _ => and_left_comm]
    exact Euler.prod_hasEuler nL cap
  · apply activeRegion h
    rw [show L ×ˢ k ∩ Prod.snd ⁻¹' Band = L ×ˢ (k ∩ Band) from
      Set.ext fun _ => and_assoc]
    exact Euler.prod_hasEuler nL collar

theorem count [MetrizableSpace X] (h : CupCoordinates b c finish)
    (closed : IsClosed A)
    (nA : Counts (A ∩ Prod.snd ⁻¹' Band) n)
    {d : ℝ} (d0 : 0 < d) (d1 : d < 1) {L R : Set X}
    (left : ∀ r ≤ -d, ∀ x, (x, r) ∈ A ↔ x ∈ L)
    (right : ∀ r, d ≤ r → ∀ x, (x, r) ∈ A ↔ x ∈ R)
    {i j : ℤ} (nL : Counts L i) (nR : Counts R j) :
    Counts (pullbackSupport A b) n := by
  have dl := neg_lt_neg d1
  have lo := side h nL (Iio (-d)) (fun r hr => left r (le_of_lt hr)) (h.lower dl) (by
    obtain ⟨x, hx, hx'⟩ := exists_between dl
    exact ((convex_Iio _).inter (convex_Ioo _ _)).contractibleSpace
      ⟨x,hx',hx,by linarith⟩)
  have hi := side h nR (Ioi d) (fun r hr => right r (le_of_lt hr)) (h.upper d1) (by
    obtain ⟨x, hx, hx'⟩ := exists_between d1
    exact ((convex_Ioi _).inter (convex_Ioo _ _)).contractibleSpace
      ⟨x,hx,by linarith,hx'⟩)
  have cf : Continuous (fun z : X × ℝ × ℝ => b z.2) :=
    h.smooth.continuous.comp continuous_snd
  refine ends ?_ (isOpen_Iio.preimage cf) (isOpen_Ioi.preimage cf)
    (isOpen_Ioo.preimage cf) ?_ ?_ (activeRegion h nA) lo.1 lo.2 hi.1 hi.2
  · exact (open_square.preimage continuous_snd).isLocallyClosed.inter
      (closed.preimage (continuous_fst.prodMk cf)).isLocallyClosed
  · intro z _
    rcases lt_or_ge (b z.2) (-d) with p|p
    · exact .inl (.inr p)
    rcases lt_or_ge d (b z.2) with q|q
    · exact .inr q
    exact .inl (.inl ⟨dl.trans_le p, q.trans_lt d1⟩)
  · exact disjoint_left.mpr (fun z (_ : b z.2 < -d) (_ : d < b z.2) => by linarith)

end CupCoordinates

end

end OAI.Geometry.Skein.CupCap

/-!
## Grades

The strip count and tangle double give the support Euler characteristic as half the total
number of ends. Net charge conservation rewrites this in terms of positive ends.
-/

namespace OAI.Geometry.Skein.CupCap

noncomputable section

set_option backward.isDefEq.respectTransparency false

open Manifold.Gluing Manifold.Cutting Set Filter Function _root_.Topology
open Skein TangleCategory EnhancedSewing FramedFamily PhasedTangle Cylinder BallGerm CylinderMovie
open LittleDisks CylinderReparam
open scoped ContDiff

variable {h : PhaseMode} {Y : Manifold.Collars.OrientedManifold 2} {K : BallOperations}

open OAI.Topology.AlexanderSpanier

variable {e : Cylinder.Boundary h Y} {s : SmoothCutoff}

def total (p : Configuration Y) : ℤ := p.sites.card

def half (e : Cylinder.Boundary h Y) : ℤ := (total e.s + total e.t) / 2

lemma boundary_count (e : Cylinder.Boundary h Y) :
    ((TangleCategory.support e.signature.boundary.points.w).ncard : ℤ) = total e.s + total e.t := by
  rw [spot_support, Set.ncard_coe_finset]
  change ((e.s.sites.disjSum e.t.sites).card : ℤ) = _
  rw [Finset.card_disjSum, Nat.cast_add]
  rfl

lemma degreeCorrection_unit (p : PhasedTangle.Boundary h Y.toOpenManifold) :
    boundaryShift (Boundary.unit p).signature = (0, total p.points) := by
  rw [boundaryShift, boundary_count]
  change ((0 : ℤ), (total p.points + total p.points)/2) = _
  exact Prod.ext rfl (show (total p.points + total p.points)/2 = total p.points by omega)

lemma charge_eq (p : Configuration Y) :
    charge p = 2 * CupCap.positiveCount p - total p := by
  have g : charge p = ∑ x ∈ p.sites, ((if positiveAt p x then 2 else 0) - 1) := by
    unfold charge
    apply Finset.sum_congr rfl
    intros; split <;> norm_num
  rw [g, Finset.sum_sub_distrib, ← Finset.sum_filter, Finset.sum_const, Finset.sum_const,
    nsmul_eq_mul, nsmul_eq_mul, mul_one, mul_comm _ (2 : ℤ)]
  rfl

lemma degreeShift_eq (x : DecoratedTangle e.signature) :
    degreeShift e = total e.s - half e := by
  have h : charge e.s = charge e.t := CylinderTangle.charge_eq x.tangle
  rw [charge_eq, charge_eq] at h
  rw [degreeShift, half]
  omega

private lemma open_here {k l} {A : OpenManifold k} {B : OpenManifold l} {f : A.X → B.X}
    (h : ∀ z, LocalDiffeoAt A B f z) (i : Injective f) :
    IsOpenEmbedding f :=
  isOpenEmbedding_iff_continuous_injective_isOpenMap.mpr
    ⟨continuous_iff_continuousAt.mpr (fun z => (h z).continuous), i,
      fun s hs => LocalDiffeoAt.isOpen_image s hs (fun z _ => h z)⟩

abbrev markSupport (x : DecoratedTangle e.signature) := TangleCategory.support x.flat.field.frame

lemma rib_markSupport (x : DecoratedTangle e.signature) (z : (TangleCategory.cylinder Y).X) :
    bandIncl z ∈ markSupport x ↔ z ∈ TangleCategory.support x.tangle.w := by
  have h : gaugePull (TangleCategory.cylinder Y) bandIncl 1 x.flat.field = x.field :=
    congrArg DecoratedTangle.field x.flat_decoratedTangle
  change _ ↔ z ∈ TangleCategory.support x.field.frame
  rw [← h]
  exact (bandIncl_here z).supp_iff.symm

lemma markSupport_count (x : DecoratedTangle e.signature) :
    Counts (markSupport x ∩ Prod.snd ⁻¹' Band) (half e) := by
  have i : IsOpenEmbedding (bandIncl (Y := Y)) :=
    open_here bandIncl_here
      (fun _ _ h => Prod.ext (without_expected_type congrArg Prod.fst h) (Subtype.ext (congrArg Prod.snd h)))
  have h : bandIncl '' TangleCategory.support x.tangle.w = markSupport x ∩ Prod.snd ⁻¹' Band := by
    apply Subset.antisymm
    · rintro _ ⟨z, hz, rfl⟩
      exact ⟨(rib_markSupport x z).mpr hz, z.2.prop⟩
    · rintro z ⟨hz, hb⟩
      exact ⟨(z.1, ⟨z.2, hb⟩), (rib_markSupport x _).mp hz, rfl⟩
  rw [← h, half, ← boundary_count]
  exact hasEuler_image i.isEmbedding (ExoticSphere.SurfaceDegree.tangle_hasEuler x.tangle)

private lemma markSupport_site (x : DecoratedTangle e.signature)
    (p : PhasedTangle.Boundary h Y.toOpenManifold)
    {y : Y.X} {r : ℝ}
    (eq : x.flat.field (y, r) = gaugePull (infiniteCylinder Y) Prod.fst 1 p.field (y, r)) :
    (y, r) ∈ markSupport x ↔ y ∈ (p.points.sites : Set Y.X) := by
  rw [← spot_support]
  change (x.flat.field (y, r)).frame ≠ 0 ↔ _
  rw [eq]
  exact not_congr (cancel_d (A := infiniteCylinder Y) (b := p.field.frame) (b' := 0)
    (x := (y, r)) surj_fst)

lemma cupFlow_count (x : DecoratedTangle e.signature) (s : SmoothCutoff) (g : OrderedPair) :
    Counts (pullbackSupport (markSupport x) (s.cupFlow g)) (half e) := by
  have := ExoticSphere.SurfaceDegree.metrizable Y
  obtain ⟨d, u, t, p⟩ := x.flat.constantEnds
  exact (s.cup_coords g.l.neg_one_le_lo g.r.hi_le_one g.le).count
    (closed_of_regularFrameAt (fun z => (x.flat.phaseCondition z).regularFrame))
    (markSupport_count x)
    u t
    (fun _ h _ => markSupport_site x e.src (p.west _ h))
    (fun _ h _ => markSupport_site x e.tgt (p.east _ h))
    (Euler.finite_hasEuler e.s.sites.finite_toSet)
    (Euler.finite_hasEuler e.t.sites.finite_toSet)

private lemma markSupport_mirror (x : DecoratedTangle e.signature) (y : Y.X) (r : ℝ) :
    (y, r) ∈ markSupport x.mirror ↔ (y, -r) ∈ markSupport x := by
  rw [markSupport, extendedDecoration_mirror]
  exact (flipInfiniteCylinder_here (Y := Y) (y, r)).supp_iff

lemma capFlow_count (x : DecoratedTangle e.signature) (s : SmoothCutoff) (g : OrderedPair) :
    Counts (pullbackSupport (markSupport x) (s.capFlow g)) (half e.rev) := by
  let f (z : Y.X × ℝ × ℝ) := (z.1, z.2.1, -z.2.2)
  have ff (z) : f (f z) = z := by simp [f]
  have cf : Continuous f := by unfold f; fun_prop
  have eq (z) : f z ∈ pullbackSupport (markSupport x.mirror) (s.cupFlow g) ↔
      z ∈ pullbackSupport (markSupport x) (s.capFlow g) := by
    have v : (-z.2.2 ∈ Band) ↔ (z.2.2 ∈ Band) := by
      constructor <;> rintro ⟨a, b⟩ <;> exact ⟨by linarith, by linarith⟩
    have e : -(s.cupFlow g (z.2.1, -z.2.2)) = s.capFlow g z.2 := by
      dsimp only [SmoothCutoff.cupFlow, SmoothCutoff.capFlow, SmoothCutoff.cup, SmoothCutoff.cap,
          SmoothCutoff.sweep]
      rw [s.step_neg]; ring
    exact and_congr (and_congr Iff.rfl v)
      ((markSupport_mirror x z.1 _).trans (by rw [e]))
  exact counts_moves (cupFlow_count x.mirror s g) f f
    (fun z hz => (eq z).mpr hz)
    (fun z hz => (eq (f z)).mp (by rw [ff]; exact hz))
    cf.continuousOn cf.continuousOn (fun _ _ => ff _) (fun _ _ => ff _)

lemma bandTime_mem (t : OpenUnit) : bandTime t ∈ Band := by
  rcases t with ⟨t, h, k⟩
  exact ⟨by dsimp [bandTime]; linarith, by dsimp [bandTime]; linarith⟩

lemma field_open : IsOpenEmbedding (field (Y := Y)) := by
  refine open_here here_field ?_
  rintro ⟨⟨y, ⟨x, _⟩⟩, ⟨t, _⟩⟩ ⟨⟨y', ⟨x', _⟩⟩, ⟨t', _⟩⟩ h
  change (y, x, 2*t-1) = (y', x', 2*t'-1) at h
  simp only [Prod.mk.injEq] at h
  obtain ⟨rfl, rfl, e⟩ := h
  obtain rfl : t = t' := by linarith
  rfl

lemma field_range (z : Y.X × ℝ × ℝ) : z ∈ range field ↔ z.2 ∈ square := by
  constructor
  · rintro ⟨⟨⟨_, x⟩, t⟩, rfl⟩
    exact ⟨x.prop, bandTime_mem t⟩
  · rintro ⟨x, a, b⟩
    refine ⟨((z.1, ⟨_, x⟩), ⟨(z.2.2+1)/2, by linarith, by linarith⟩), ?_⟩
    exact Prod.ext rfl (Prod.ext rfl (by dsimp [field, bandTime]; ring))

lemma field_image (x : DecoratedTangle e.signature) {b} (hb : Flow b) :
    field '' TangleCategory.support (restrictDomain (pullFlow x.flat b)).frame = pullbackSupport
      (markSupport x) b := by
  have i (z) : z ∈ TangleCategory.support (restrictDomain (pullFlow x.flat b)).frame ↔
      ((field z).1, b (field z).2) ∈ markSupport x :=
    (here_field z).supp_iff.trans (pullFlow_supp x.flat hb.smooth hb.sub _ _)
  apply Subset.antisymm
  · rintro _ ⟨z, hz, rfl⟩
    exact ⟨(field_range _).mp ⟨_, rfl⟩, (i z).mp hz⟩
  · rintro z ⟨hz, t⟩
    obtain ⟨z, rfl⟩ := (field_range _).mpr hz
    exact ⟨z, (i z).mpr t, rfl⟩

lemma degree_of_negativeFlow (K : BallOperations) (x : DecoratedTangle e.signature) {b}
    (hb : Flow b) {n : ℤ}
    (hn : Counts (pullbackSupport (markSupport x) b) n) :
    (negative K x b).degree = (0, -n) := by
  rw [← field_image x hb] at hn
  have e := ((Euler.image_iff field_open.isEmbedding).mp hn).2
  change 0 + (0, -χ (TangleCategory.support (restrictDomain (pullFlow x.flat b)).frame)) = _
  rw [zero_add, e]

variable [IntervalOperations]

lemma degree_cupSmoothCutoff (K : BallOperations) (x : DecoratedTangle e.signature)
    (g : OrderedPair) (hs : Covers s x.flat) :
    CylinderMovie.degree (cupSmoothCutoff K x g hs) = (0, degreeShift e) := by
  change (negative K x (s.cupFlow g)).degree + boundaryShift (Boundary.unit e.src).signature = _
  rw [degree_of_negativeFlow K x (s.cupFlow_regular g) (cupFlow_count x s g), degreeCorrection_unit,
      degreeShift_eq x]
  exact Prod.ext rfl (show -half e + total e.s = _ from
    (add_comm ..).trans (sub_eq_add_neg ..).symm)

lemma degree_capSmoothCutoff (K : BallOperations) (x : DecoratedTangle e.signature)
    (g : OrderedPair) (hs : Covers s x.flat) :
    CylinderMovie.degree (capSmoothCutoff K x g hs) = (0, -degreeShift e) := by
  change (negative K x (s.capFlow g)).degree + boundaryShift (Boundary.unit e.tgt).signature = _
  rw [degree_of_negativeFlow K x (s.capFlow_regular g) (capFlow_count x s g),
    degreeCorrection_unit, ← degreeShift_rev, degreeShift_eq x.mirror]
  exact Prod.ext rfl (show -half e.rev + total e.t = _ from
    (add_comm ..).trans (sub_eq_add_neg ..).symm)

theorem degreeLaw : DegreeLaw where
  cup _ _ _ := degree_cupSmoothCutoff ..
  cap _ _ _ := degree_capSmoothCutoff ..

end

end OAI.Geometry.Skein.CupCap
