import OAI.Geometry.ExoticSphere.Annulus.LocalLabels

/-!
Replace a group of insertion slots by one slot and relate the filling labels before and after
regrouping.
-/

namespace OAI.Geometry.ExoticSphere

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option genInjectivity false

namespace Annulus.MixedDiagrams.LocalEvaluation
open Set Function Filter _root_.Topology
open Skein.TangleCategory Skein.FramedFamily Diagram Skein.FramedCurve Disk.Barrel Disk.CouponChart
  Disk.Matching Disk.WritheRelations Skein.EnhancedSewing
open Skein.PhasedTangle hiding Fiber LocalPhases SmoothChangeOn
open OAI.Algebra.BigradedComplex (Degree)
open AnnularWords (writheShift)
attribute [local irreducible] CategoryTheory.BigradedDG.Morita.QuasiFunctor.mapCohomology
  CategoryTheory.BigradedDG.Morita.QuasiFunctor.compose
  CategoryTheory.BigradedDG.Morita.QuasiFunctor.tensor
  CategoryTheory.BigradedDG.Morita.Bimodule.comp
open OAI.CategoryTheory.BigradedDG.Morita.BundledCategory.Dotted

variable {h : PhaseMode} {M : Manifold.Collars.CollaredPiece 2}
variable {I : Type} {c : I → InhabitedPort}

abbrev portSites (h : PhaseMode) (c : I → InhabitedPort) := fun i => (c i).site h

abbrev portSignatures (h : PhaseMode) (c : I → InhabitedPort) := fun i => (c i).sig h

abbrev SlotOp (c : I → InhabitedPort) (k : Background h M) := Insertion (portSignatures h c) k

abbrev PortLabels (h : PhaseMode) (c : I → InhabitedPort) := ∀ i, DecoratedTangle ((c i).sig h)

variable {k : Background h M}
  {d : I → Chart M.inside.orientation} {w : Frame (Inner M)}

abbrev RealizesExterior (d : I → Chart M.inside.orientation) (w : Frame (Inner M))
    (p : SlotOp c k) :=
  RepresentsSlots (p := fun i => (c i).port) d w p.forget

structure LocalPresentation (c : I → InhabitedPort) (d : I → Chart M.inside.orientation)
    (w : Frame (Inner M)) :
    Prop where
  regular : CompactFraming (Inner M) w
  load : DisjointSlots (fun i => (c i).port) d w

def CutMatches (d : I → Chart M.inside.orientation) (w : Frame (Inner M)) (a : PortLabels h c) :
    Prop :=
  ∀ i, cut ((d i).read w) = (a i).tangle.w

lemma LocalPresentation.jig (r : LocalPresentation c d w) (i : I) :
    Disk.Barrel.Tangle (c i).port ((d i).read w) :=
  (d i).tangle (r.load.hems i) (fun _ _ => r.regular.frameRegularity _)

lemma LocalPresentation.cutMatches (r : LocalPresentation c d w) (h : PhaseMode) :
    ∃ a : PortLabels h c, CutMatches d w a := by
  choose a ea using fun i => (c i).act h (r.jig i).diskTangle
  exact ⟨a, fun i => by rw [ea i]; rfl⟩

lemma RealizesExterior.hit {p : SlotOp c k} (g : RealizesExterior d w p) {a : PortLabels h c}
    (ha : CutMatches d w a) :
    (p.insert a).tangle.w = w := by
  rw [p.underlying_insert]
  exact g.frame_eq (fun i => (a i).tangle) (fun _ _ => rfl) ha

lemma RealizesExterior.target {p : SlotOp c k} (g : RealizesExterior d w p) :
    p.placements = targets d := g.aim

lemma RealizesExterior.of_hit {p : SlotOp c k} (e : p.placements = targets d)
    (a : PortLabels h c) (hit : (p.insert a).tangle.w = w) :
    RealizesExterior d w p := by
  refine representsSlots_of_sample (f := p.forget) e (fun i => (a i).tangle) ?_
  rw [p.underlying_insert] at hit
  exact fun _ _ => congrFun hit _

lemma RealizesExterior.bare_eq {k : Background .bare M} {p q : SlotOp c k}
    (g : RealizesExterior d w p) (f : RealizesExterior d w q) : p = q := by
  have t := g.unique f
  have u := congrArg Insertion.insertRaw t
  exact Insertion.unphased_ext (fun i => by rw [g.target, f.target])
    u

lemma LocalPresentation.find [Finite I] (r : LocalPresentation c d w) {a : PortLabels h c}
    (ha : CutMatches d w a) (v : DecoratedTangle k) (hit : v.tangle.w = w) :
    ∃ p : SlotOp c k, RealizesExterior d w p ∧ p.insert a = v := by
  have read i :
      pullFrame (Inner Manifold.Collars.planeCylinder) ((targets d) i).f v.tangle.w =
        (a i).tangle.w := by
    rw [hit, ← ha i]
    exact (d i).read_place _
  obtain ⟨p, e, hv⟩ := (insertionSample_insertion _ r.load.target_apart a v read).exists
  exact ⟨p, .of_hit e a (by rw [hv, hit]), hv⟩

lemma LocalPresentation.exists_iff [Finite I] (r : LocalPresentation c d w) (k : Background h M) :
    (∃ p : SlotOp c k, RealizesExterior d w p) ↔ ∃ v : DecoratedTangle k, v.tangle.w = w := by
  obtain ⟨a, ha⟩ := r.cutMatches h
  constructor
  · rintro ⟨_, g⟩
    exact ⟨_, g.hit ha⟩
  · rintro ⟨v, t⟩
    obtain ⟨p, u, -⟩ := r.find ha v t
    exact ⟨p, u⟩

section

structure GroupedSlots (d : I → Chart M.inside.orientation) (w : Frame (Inner M))
    (D : Chart M.inside.orientation)
    {B : InhabitedPort} (q : SlotOp c (B.sig h)) : Prop where
  pos (i) : ((q.placements i).comp D.place) = (d i).place
  hit (a : PortLabels h c) : CutMatches d w a → cut (D.read w) = (q.insert a).tangle.w

variable {J : Type} {K : J → Type} {r : ∀ j, K j → I}
  {B : J → InhabitedPort} {D : J → Chart M.inside.orientation}
  {q : ∀ j, SlotOp (c ∘ r j) ((B j).sig h)}

lemma RealizesExterior.subst {p : SlotOp B k} (hp : RealizesExterior D w p)
    (inner : LocalPresentation c d w)
    (hr : InputPartition r)
    (hq : ∀ j, GroupedSlots (d ∘ r j) w (D j) (B := B j) (q j)) :
    RealizesExterior d w (p.subst (portSignatures h c) hr q) := by
  obtain ⟨a, ha⟩ := inner.cutMatches h
  refine .of_hit ?_ a ?_
  · funext i
    obtain ⟨⟨j, u⟩, rfl⟩ := hr.surjective i
    change (p.subst (portSignatures h c) hr q).placements (r j u) = _
    rw [Insertion.placements_subst, hp.target]
    exact (hq j).pos u
  · exact hp.hit (fun j => (hq j).hit _ (fun u => ha _))

lemma RealizesExterior.as_subst [Finite J] {f : SlotOp c k} (hf : RealizesExterior d w f)
    (inner : LocalPresentation c d w) (outer : LocalPresentation B D w) (hr : InputPartition r)
    (hq : ∀ j, GroupedSlots (d ∘ r j) w (D j) (B := B j) (q j)) :
    ∃ p : SlotOp B k, RealizesExterior D w p ∧ f = p.subst (portSignatures h c) hr q := by
  obtain ⟨a, ha⟩ := inner.cutMatches h
  let b : PortLabels h B := fun j => (q j).insert (fun u => a (r j u))
  have hb : CutMatches D w b := fun j => (hq j).hit _ (fun u => ha _)
  obtain ⟨p, hp, e⟩ := outer.find hb _ (hf.hit ha)
  exact ⟨p, hp, Insertion.insertionSample_ext
    (hf.target.trans (hp.subst inner hr hq).target.symm) a e.symm⟩

end

lemma GroupedSlots.of_sample {D : Chart M.inside.orientation} {B : InhabitedPort}
    {q : SlotOp c (B.sig h)}
    (e : ∀ i, (q.placements i).comp D.place = (d i).place) (b : PortLabels h c)
    (hit : cut (D.read w) = (q.insert b).tangle.w) : GroupedSlots d w D (B := B) q := by
  constructor
  · exact e
  intro a ha
  rw [hit, q.underlying_insert, q.underlying_insert]
  suffices t : (fun i => (a i).tangle) = (fun i => (b i).tangle) by rw [t]
  funext i
  apply tangle_ext
  have g := q.pull_insertRaw (fun i => (b i).tangle) i
  rw [← q.underlying_insert, ← hit, ← D.read_place] at g
  rw [← ha, ← Chart.read_place, ← e, ← g]
  exact funext fun x => ((place_here (q.placements i) x).smoothAt.pullFrame_comp
      (place_here D.place _).smoothAt w).symm

abbrev port (c : I → InhabitedPort) := fun i => (c i).port

lemma GroupedSlots.case_op [Finite I] (h : PhaseMode) {D : Chart M.inside.orientation}
    {B : InhabitedPort}
    {g : I → Inset} (k : Disk.Barrel.Configuration (port c) B.port g (D.read w))
    (r : ∀ i, EqOn (D.f ∘ (g i).f) (d i).f bore) :
    ∃ q : SlotOp c (B.sig h), GroupedSlots d w D (B := B) q ∧ q.forget = k.op := by
  choose b eb using fun i => (c i).act h (k.tangle i).diskTangle
  obtain ⟨v, ev⟩ := B.act h k.toTangle.diskTangle

  have hv : k.op.insert (fun i => (b i).forget) = v.forget := by
    refine Eq.trans ?_ (k.action_eq.trans (DecoratedTangle.unphased_ext ev.symm))
    exact congrArg k.op.insert (funext fun i => DecoratedTangle.unphased_ext (eb i))
  obtain ⟨q, f, hv⟩ := (lift_insertion (c := B.sig h) b k.op v hv).exists
  refine ⟨q, .of_sample ?_ b (by rw [hv, ev]; rfl), f⟩
  intro i
  change (q.forget.placements i).comp _ = _
  rw [f]
  refine Manifold.Collars.OrientedEmbedding.ext_fun (funext fun x => ?_)
  change D.f (chamberCoords ((k.op.placements i).f x)) = _
  rw [k.projection_commutes]
  exact r i (chamberCoords_mem x)

lemma GroupedSlots.unit {D : Chart M.inside.orientation} (B : InhabitedPort) :
    GroupedSlots (h := h) (fun _ : Unit => D) w D (B := B)
      (c := fun _ => B) (.unit _ ()) :=
  ⟨fun | () => Manifold.Collars.OrientedEmbedding.ext_fun rfl, fun _ ha => ha ()⟩

variable {F : Skein.TangleOperad}

section

def adjust {S : CategoryTheory.BigradedDG.Morita.BundledCategory} {x y : S} {d e : Degree}
    (p : S.ShiftedIso x y d) (t : d = e) :
    S.ShiftedIso x y e := t ▸ p

variable (i : Skein.TangleOperad.Color h M)

def ShiftCorrespondence (A B : Set (F.category i)) (n : Degree) : Prop :=
  ∀ ⦃x y⦄, (F.category i).ShiftedIso y x n → (x ∈ A ↔ y ∈ B)

namespace ShiftCorrespondence
variable {i} {A B C : Set (F.category i)} {n m : Degree}

lemma symm (p : ShiftCorrespondence i A B n) : ShiftCorrespondence i B A (-n) :=
  fun _ _ c => (p (adjust c.symm (neg_neg _))).symm

lemma trans (p : ShiftCorrespondence i A B n) (q : ShiftCorrespondence i B C m) :
    ShiftCorrespondence i A C (n + m) := by
  intro x y c
  let t := (F.shift i).iso m y
  exact (p (adjust (t.symm.trans c) (by abel))).trans (q t)

lemma cast (p : ShiftCorrespondence i A B n) (e : n = m) : ShiftCorrespondence i A B m := e ▸ p

lemma eq (p : ShiftCorrespondence i A B 0) : A = B :=
  Set.ext fun _ => p (.refl ..)

end ShiftCorrespondence
end

namespace DotEvaluation

variable (R : DotEvaluation F) (i : Skein.TangleOperad.Color h M)

variable [Finite I] {L L' : I → Type}

abbrev DottedInputs (F : Skein.TangleOperad) (h : PhaseMode) (c : I → InhabitedPort)
    (L : I → Type) :=
  ∀ t, ((c t).category F h).Dotted (L t)

abbrev readout (p : SlotOp c i.background) (x : DottedInputs F h c L) :=
  R.diagramSystem.insertDots (portSites h c) i p x

def substitutionValues (d : I → Chart M.inside.orientation) (w : Frame (Inner M))
    (x : DottedInputs F h c L) :
    Set (F.category i) :=
  {u | i.background.Closed ∧ ∃ p : SlotOp c i.background, RealizesExterior d w p ∧ (R.readout i p x).Reduction u}

def pinned (d : I → Chart M.inside.orientation) (w : Frame (Inner M)) (x : DottedInputs F h c L)
    (u : Sigma L) : Prop :=
  ∀ p : SlotOp c i.background, RealizesExterior d w p → (R.readout i p x).HasDotProjector u

variable {x : DottedInputs F h c L} {y : DottedInputs F h c L'}

lemma substitutionValues_shiftCorrespondence {n : Degree} (t : ∀ p : SlotOp c i.background,
      RealizesExterior d w p →
      (R.readout i p y).ReducedIsomorphic (R.readout i p x) n) :
    ShiftCorrespondence i (R.substitutionValues i d w x) (R.substitutionValues i d w y) n := by
  intro _ _ e
  constructor
  · rintro ⟨cl, p, hp, h⟩
    exact ⟨cl, p, hp, ((t p hp).reduction_iff e).mpr h⟩
  · rintro ⟨cl, p, hp, h⟩
    exact ⟨cl, p, hp, (t p hp).reduction e h⟩

lemma substitutionValues_refl (d : I → Chart M.inside.orientation) (w : Frame (Inner M))
    (x : DottedInputs F h c L) :
    ShiftCorrespondence i (R.substitutionValues i d w x) (R.substitutionValues i d w x) 0 :=
  R.substitutionValues_shiftCorrespondence i (fun _ _ => .refl _)

lemma substitutionValues_cuts [∀ j, Finite (L j)] [∀ j, Finite (L' j)]
    (t : ∀ j, (x j).ReducedIsomorphic (y j) 0) :
    R.substitutionValues i d w x = R.substitutionValues i d w y :=
  (R.substitutionValues_shiftCorrespondence i (x := y) (y := x)
    (fun p _ => (R.diagramSystem.onMorphisms (portSites h c) i p).reducedIsomorphic_zero t)).eq.symm

lemma substitutionValues_here [∀ j, Finite (L j)] [∀ j, Finite (L' j)]
    {n : Degree} (j : I) (t : (y j).ReducedIsomorphic (x j) n) (u : ∀ k ≠ j,
        (y k).ReducedIsomorphic (x k) 0) :
    ShiftCorrespondence i (R.substitutionValues i d w x) (R.substitutionValues i d w y) n :=
  R.substitutionValues_shiftCorrespondence i
    (fun p _ => (R.diagramSystem.onMorphisms (portSites h c) i p).reducedIsomorphic_here
        (fun _ => F.closedUnderConesAndRetracts _) j t u)

def Regroup
    {J : Type} [Finite J] {B : J → InhabitedPort} {L' : J → Type}
    (d : I → Chart M.inside.orientation) (w : Frame (Inner M)) (x : DottedInputs F h c L)
    (D : J → Chart M.inside.orientation) (v : Frame (Inner M)) (y : DottedInputs F h B L')
    (r : Sigma L → Sigma L') : Prop :=
  R.substitutionValues i d w x = R.substitutionValues i D v y ∧
  ∀ s, (R.pinned i d w x s ↔ R.pinned i D v y (r s))

lemma regroup_pick (r : ∀ j, L j → L' j) (bij : ∀ j, Bijective (r j))
    (g : ∀ j, (x j).DotIsomorphic ((y j).reindexDots (r j))) :
    R.Regroup i d w x d w y (fun u => ⟨u.1, r u.1 u.2⟩) := by
  let e := Equiv.sigmaCongrRight (fun j => Equiv.ofBijective _ (bij j))
  have cpy (p : SlotOp c i.background) :
      (R.readout i p x).DotIsomorphic ((R.readout i p y).reindexDots e) :=
    (R.diagramSystem.onMorphisms _ _ p).dotIsomorphic g
  constructor
  · exact (R.substitutionValues_shiftCorrespondence i
      (fun p _ => (ReducedIsomorphic.reindexDots _ e.bijective).diagonalRetract (cpy p).reducedIsomorphic.inv)).eq
  · intro u
    exact forall_congr' (fun p =>
      forall_congr' (fun _ =>
        ((cpy p).hasDotProjector_iff u).trans (hasDotProjector_reindexDots _ e.bijective u)))

variable {J : Type} [Finite J] {B : J → InhabitedPort} {LJ : J → Type}
  {D : J → Chart M.inside.orientation} {v : Frame (Inner M)} {z : DottedInputs F h B LJ}

lemma regroup (e : Sigma L → Sigma LJ) (bij : Bijective e)
    (l : ∀ p : SlotOp c i.background, RealizesExterior d w p →
      ∃ q : SlotOp B i.background, RealizesExterior D v q ∧
       (R.readout i p x).DotIsomorphic ((R.readout i q z).reindexDots e))
    (r : ∀ q : SlotOp B i.background, RealizesExterior D v q →
      ∃ p : SlotOp c i.background, RealizesExterior d w p ∧
       (R.readout i p x).DotIsomorphic ((R.readout i q z).reindexDots e)) :
    R.Regroup i d w x D v z e := by
  constructor
  · ext u
    constructor
    · rintro ⟨cl, p, hp, h⟩
      obtain ⟨q, hq, t⟩ := l p hp
      exact ⟨cl, q, hq, (t.reducedIsomorphic.diagonalRetract
            (ReducedIsomorphic.reindexDots _ bij).inv).reduction_identity.mp h⟩
    · rintro ⟨cl, q, hq, h⟩
      obtain ⟨p, hp, t⟩ := r q hq
      exact ⟨cl, p, hp, (t.reducedIsomorphic.diagonalRetract
            (ReducedIsomorphic.reindexDots _ bij).inv).reduction_identity.mpr h⟩
  · intro u
    constructor
    · intro h q hq
      obtain ⟨p, hp, t⟩ := r q hq
      exact ((t.hasDotProjector_iff u).trans (hasDotProjector_reindexDots _ bij u)).mp (h p hp)
    · intro h p hp
      obtain ⟨q, hq, t⟩ := l p hp
      exact ((t.hasDotProjector_iff u).trans (hasDotProjector_reindexDots _ bij u)).mpr (h q hq)

lemma regroup_congr {D : I → Chart M.inside.orientation}
    (t : ∀ p : SlotOp c i.background, RealizesExterior d w p ↔ RealizesExterior D v p) :
    R.Regroup i d w x D v x id :=
  R.regroup i _ bijective_id
    (fun p g => ⟨p, (t p).mp g, .refl _⟩)
    (fun p g => ⟨p, (t p).mpr g, .refl _⟩)

variable {K : J → Type} [∀ j, Finite (K j)] {r : ∀ j, K j → I}

abbrev regroupedLabels
    (r : ∀ j, K j → I) (B : J → InhabitedPort)
    (q : ∀ j, SlotOp (c ∘ r j) ((B j).sig h)) (x : DottedInputs F h c L) :
    DottedInputs F h B (fun j => Sigma (L ∘ r j)) :=
  fun j => R.readout ((B j).site h) (q j) (fun u => x (r j u))

lemma regroup_groupedSlots (inner : LocalPresentation c d w) (outer : LocalPresentation B D w)
    (hr : InputPartition r) {q : ∀ j, SlotOp (c ∘ r j) ((B j).sig h)}
    (hq : ∀ j, GroupedSlots (d ∘ r j) w (D j) (B := B j) (q j))
    (x : DottedInputs F h c L) :
    R.Regroup i D w (R.regroupedLabels r B q x) d w x (hr.marks L) := by
  refine R.regroup i _ (hr.marks L).bijective ?_ ?_
  · exact fun p hp => ⟨_, hp.subst inner hr hq,
      (R.diagramSystem.subst_dotted (portSites h B) i p (portSites h c) hr q x).symm⟩

  · intro f hf
    obtain ⟨p, hp, rfl⟩ := hf.as_subst inner outer hr hq
    exact ⟨p, hp, (R.diagramSystem.subst_dotted (portSites h B) i p (portSites h c) hr q x).symm⟩

lemma in_unit (A : Type) : Bijective (fun a => (⟨(), a⟩ : Σ _ : Unit, A)) :=
  ⟨fun _ _ e => congrArg Sigma.snd e, fun | ⟨(),a⟩ => ⟨a,rfl⟩⟩

lemma regroup_index (inner : LocalPresentation c d w) {s : J → I} (bij : Bijective s)
    (x : DottedInputs F h c L) :
    R.Regroup i (d ∘ s) w
      (show DottedInputs F h (c ∘ s) (L ∘ s) from fun j => x (s j))
      d w x (fun u => ⟨s u.1, u.2⟩) := by
  have outer : LocalPresentation (c ∘ s) (d ∘ s) w :=
    ⟨inner.regular, (fun _ _ n => inner.load.apart (bij.injective.ne n)),
      fun j => inner.load.hems (s j)⟩
  let t := fun j (_ : Unit) => s j
  have ht : InputPartition t :=
    bij.comp (Equiv.sigmaUnique J (fun _ => Unit)).bijective
  let f := fun (j : J) =>
    Insertion.unit (portSignatures h (c ∘ t j)) ()
  have a := R.regroup_groupedSlots i inner outer ht (q := f)
    (fun j => .unit (h := h) (w := w) (D := d (s j)) (c (s j))) x
  have b := R.regroup_pick i (c := c ∘ s) (d := d ∘ s) (w := w)
    (x := fun j => x (s j)) (y := R.regroupedLabels t (c ∘ s) f x)
    _ (fun _ => in_unit _) (fun j =>
      (R.diagramSystem.unit_dotted (portSites h (c ∘ t j)) () (fun u => x (t j u))).symm)
  exact ⟨b.1.trans a.1, fun u => (b.2 u).trans (a.2 _)⟩

lemma regroup_patch {D : I → Chart M.inside.orientation}
    (e : ∀ j, (d j).f =ᶠ[𝓝ˢ barrel] (D j).f)
    (f : EqOn w v (exterior d)) :
    R.Regroup i d w x D v x id := by
  refine R.regroup_congr i (fun p => ?_)
  have t : targets d = targets D :=
    funext fun j => Manifold.Collars.OrientedEmbedding.ext_fun (funext fun z =>
      subset_of_mem_nhdsSet (e j) (chamberCoords_barrel z))
  have g : exterior d = exterior D := by
    unfold exterior
    congr 1
    refine iUnion_congr (fun j => ?_)
    rw [← Chart.range_place, ← Chart.range_place]
    exact congrArg (fun m => Set.range (Manifold.Collars.OrientedEmbedding.f m)) (congrFun t j)
  constructor
  · intro h
    exact ⟨h.target.trans t, fun a => g ▸ (h.ext a).trans f⟩
  · intro h
    exact ⟨h.target.trans t.symm, fun a => (g.symm ▸ h.ext a : EqOn _ _ (exterior d)).trans f.symm⟩

lemma expansion [Finite (Sigma L)]
    (r : ∀ j, L j → L' j) (j : I) (n : L' j)
    (bij : Bijective (fun a : Option (Sigma L) =>
      a.elim (⟨j, n⟩ : Sigma L') (fun u => ⟨u.1, r u.1 u.2⟩)))
    (slot : (x j).AdmitsDelooping ((y j).reindexDots (fun a => a.elim n (r j))))
    (other : ∀ k, k ≠ j → (x k).DotIsomorphic ((y k).reindexDots (r k))) :
    R.substitutionValues i d w x = R.substitutionValues i d w y ∧
    R.pinned i d w y ⟨j, n⟩ ∧
    ∀ u : Sigma L, R.pinned i d w y ⟨u.1, r u.1 u.2⟩ → R.pinned i d w x u := by
  let s (a : Option (Sigma L)) :=
    a.elim (⟨j, n⟩ : Sigma L') (fun u => ⟨u.1, r u.1 u.2⟩)
  have g (p : SlotOp c i.background) :
      (R.readout i p x).AdmitsDelooping ((R.readout i p y).reindexDots s) :=
    (R.diagramSystem.onMorphisms _ _ p).admitsDelooping r j n slot other
  refine ⟨(R.substitutionValues_shiftCorrespondence i
    (fun p _ => (g p).reducedIsomorphic.diagonalRetract (ReducedIsomorphic.reindexDots _ bij).inv)).eq.symm,
    fun p _ => (hasDotProjector_reindexDots _ (r := s) bij none).mp (g p).hasDotProjector,
    fun u f p hp => (g p).forgetProjector u ?_⟩
  exact (hasDotProjector_reindexDots _ bij (some u)).mpr (f p hp)

end DotEvaluation
end Annulus.MixedDiagrams.LocalEvaluation

end

end OAI.Geometry.ExoticSphere
