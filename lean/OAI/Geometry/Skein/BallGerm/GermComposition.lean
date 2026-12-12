import OAI.Geometry.Skein.BallGerm.DiagramIsotopy
import OAI.Geometry.Skein.PhasedTangle.Placements

/-!
Compatible lists of labeled germs form diagrams under concatenation and insertion. Varying a
placement transports the induced diagram.
-/

namespace OAI.Geometry.Skein.BallGerm

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option genInjectivity false

open Manifold.Gluing Manifold.Cutting Set Filter Function _root_.Topology _root_.Manifold
open Skein TangleCategory EnhancedSewing FramedFamily PhasedTangle

variable {h : PhaseMode} {K : BallOperations} {U V W : Manifold.Collars.OrientedManifold 4}
variable {k l : ℕ} {P : OpenManifold k} {Q : OpenManifold l} {s : Set P.X} {t : Set Q.X}
variable {D : BoundaryCondition h W}

structure CompatibleGerms (h : PhaseMode) (P : OpenManifold k) (s : Set P.X)
    (pen : P.X → Field W.toOpenManifold)
    (l : P.X → List (LabeledGerm K W)) : Prop where
  localReplacement : ∀ p ∈ s, ∀ i ∈ l p, i.Fits (pen p).frame
  distinctCenters : ∀ p ∈ s, DistinctCenters (l p)
  bare : h = .bare → ∀ p ∈ s, ∀ x ∈ centers (l p), (pen p).phase x = 1
  chartsRepresent : ∃ st, ChartsRepresent s (fun p => ⟨pen p, l p⟩) st

variable {a : P.X → GermDiagram K W} {L : P.X → W.X → LocalPhases}

lemma DiagramFamily.compatibleGerms (ha : DiagramFamily h P s L a) :
    CompatibleGerms h P s (fun p => (a p).field) (fun p => (a p).labeledGerms) :=
  ⟨fun p hp => (ha.admissible p hp).fits, fun p hp => (ha.admissible p hp).distinctCenters,
    fun e p hp x _ => congrFun ((ha.admissible p hp).bare e) x, ha.chartsRepresent⟩

lemma diagramFamily_mk
    (block : CompatibleGerms h P s (fun p => (a p).field) (fun p => (a p).labeledGerms))
    (glow : ∀ p ∈ s, ∀ x ∉ (a p).centers,
      FamilyCompatibleAt h P W.toOpenManifold s L (fun p => (a p).field) (Prod.fst ⁻¹' s) (p, x)) :
    DiagramFamily h P s L a :=
  .of block.localReplacement block.distinctCenters block.bare glow block.chartsRepresent

variable {pen pen' : P.X → Field W.toOpenManifold} {l₁ l₂ : P.X → List (LabeledGerm K W)}

lemma CompatibleGerms.nil : CompatibleGerms h P s pen (fun _ => ([] : List (LabeledGerm K W))) :=
  ⟨by simp, by simp [DistinctCenters], by simp [centers_nil], [], fun _ _ => rfl, by simp⟩

lemma CompatibleGerms.append (h₁ : CompatibleGerms h P s pen l₁) (h₂ : CompatibleGerms h P s pen l₂)
    (hd : ∀ p ∈ s, Disjoint (centers (l₁ p)) (centers (l₂ p))) :
    CompatibleGerms h P s pen (fun p => l₁ p ++ l₂ p) where
  localReplacement p hp i hi := (List.mem_append.mp hi).elim (h₁.localReplacement p hp i) (h₂.localReplacement p hp i)
  distinctCenters p hp := apart_append.mpr ⟨h₁.distinctCenters p hp, h₂.distinctCenters p hp, hd p hp⟩
  bare e p hp x hx := (mem_union _ _ _ |>.mp (by rw [← centers_append]; exact hx)).elim (h₁.bare e p hp x) (h₂.bare e p hp x)
  chartsRepresent := by
    obtain ⟨r, f⟩ := h₁.chartsRepresent; obtain ⟨s, g⟩ := h₂.chartsRepresent
    refine ⟨r ++ s, ?_, fun i hi => (List.mem_append.mp hi).elim (f.coneFamily i) (g.coneFamily i)⟩
    intro p hp
    rw [List.map_append, ← f.labeledGerms p hp, ← g.labeledGerms p hp]

lemma CompatibleGerms.congr_list (h₁ : CompatibleGerms h P s pen l₁) (he : EqOn l₁ l₂ s) :
    CompatibleGerms h P s pen l₂ where
  localReplacement p hp := he hp ▸ h₁.localReplacement p hp
  distinctCenters p hp := he hp ▸ h₁.distinctCenters p hp
  bare e p hp := he hp ▸ h₁.bare e p hp
  chartsRepresent := let ⟨_, h⟩ := h₁.chartsRepresent; ⟨_, h.congr (fun _ hp => congrArg _ (he hp))⟩

lemma CompatibleGerms.congr (h₁ : CompatibleGerms h P s pen l₁)
    (he : ∀ p ∈ s, ∀ x ∈ centers (l₁ p), uncurry pen' =ᶠ[fiberNhds s (p, x)] uncurry pen) :
    CompatibleGerms h P s pen' l₁ where
  localReplacement p hp i hi := (h₁.localReplacement p hp i hi).congr
    (((he p hp _ ⟨_, hi, rfl⟩).comp_tendsto (tends_slice hp)).fun_comp Fiber.frame)
  distinctCenters := h₁.distinctCenters
  bare e p hp x hx :=
    (congrArg Fiber.phase ((he p hp x hx).eq_of_nhdsWithin hp)).trans (h₁.bare e p hp x hx)
  chartsRepresent :=
    let ⟨st, f⟩ := h₁.chartsRepresent
    ⟨st, f.labeledGerms, fun j hj => (f.coneFamily j hj).congr (fun p hp => (he p hp _ (f.dot hp hj)).fun_comp Fiber.frame)⟩

lemma CompatibleGerms.split
    (b : CompatibleGerms h P s pen (fun p => l₁ p ++ l₂ p))
    (hl : ∃ n, ∀ p ∈ s, (l₁ p).length = n) :
    CompatibleGerms h P s pen l₁ ∧ CompatibleGerms h P s pen l₂ := by
  obtain ⟨n, hn⟩ := hl
  obtain ⟨st, f⟩ := b.chartsRepresent
  constructor
  · exact
      ⟨fun p hp i hi => b.localReplacement p hp i (List.mem_append_left _ hi),
        fun p hp => (apart_append.mp (b.distinctCenters p hp)).1,
        fun e p hp x hx => b.bare e p hp x (by rw [centers_append]; exact .inl hx),
        st.take n,
        fun p hp => by
          rw [List.map_take, ← f.labeledGerms p hp]
          change l₁ p = (l₁ p ++ l₂ p).take n
          rw [← hn p hp, List.take_left],
        fun _ hj => f.coneFamily _ (List.mem_of_mem_take hj)⟩
  · exact
      ⟨fun p hp i hi => b.localReplacement p hp i (List.mem_append_right _ hi),
        fun p hp => (apart_append.mp (b.distinctCenters p hp)).2.1,
        fun e p hp x hx => b.bare e p hp x (by rw [centers_append]; exact .inr hx),
        st.drop n,
        fun p hp => by
          rw [List.map_drop, ← f.labeledGerms p hp]
          change l₂ p = (l₁ p ++ l₂ p).drop n
          rw [← hn p hp, List.drop_left],
        fun _ hj => f.coneFamily _ (List.mem_of_mem_drop hj)⟩

lemma CompatibleGerms.length (b : CompatibleGerms h P s pen l₁) :
    ∃ n, ∀ p ∈ s, (l₁ p).length = n := by
  obtain ⟨st, f⟩ := b.chartsRepresent
  exact ⟨_, fun p hp => (congrArg List.length (f.labeledGerms p hp)).trans (List.length_map ..)⟩

/-- A smooth family of gauge embeddings from L to M. -/
structure GaugedPlacementFamily (h : PhaseMode) (P : OpenManifold k) (s : Set P.X)
    (L : P.X → W.X → LocalPhases) (M : P.X → V.X → LocalPhases)
    (e : P.X → Manifold.Collars.OrientedEmbedding W V) (g : P.X → W.X → Circle) : Prop where
  smooth : ∀ p ∈ s, ∀ x, SmoothGermWithin (P.prod W.toOpenManifold) V.toOpenManifold
    (fun z => (e z.1).f z.2) (Prod.fst ⁻¹' s) (p, x)
  gaugeCompatible : GaugeOn h (uncurry L) (fun z => M z.1 ((e z.1).f z.2))
    (uncurry g) (Prod.fst ⁻¹' s)

variable {M : P.X → V.X → LocalPhases} {e : P.X → Manifold.Collars.OrientedEmbedding W V}
  {g : P.X → W.X → Circle}

lemma GaugedPlacementFamily.fiber (pe : GaugedPlacementFamily h P s L M e g) {p} (hp : p ∈ s) (x) :
    FiberwiseDiffeoAt P W.toOpenManifold V.toOpenManifold (fun z => (e z.1).f z.2) s (p, x) :=
  ⟨hp, pe.smooth p hp x, place_here (e p) x⟩

lemma GaugedPlacementFamily.const {L : W.X → LocalPhases} {M : V.X → LocalPhases}
    {e : Manifold.Collars.OrientedEmbedding W V} {g : W.X → Circle}
      (hg : GaugeOn h L (M ∘ e.f) g univ) :
    GaugedPlacementFamily h P s (fun _ => L) (fun _ => M) (fun _ => e) (fun _ => g) where
  smooth p _ x :=
    ((place_here e x).smoothAt.comp (A := P.prod W.toOpenManifold) (f := Prod.snd)
      (x := (p, x)) smoothAt_snd).smoothGermWithin
  gaugeCompatible := hg.comp continuousOn_snd (mapsTo_univ ..)

variable {v : P.X → Field V.toOpenManifold}

def Match {X : Type} (s : Set X) (e : X → Manifold.Collars.OrientedEmbedding W V)
    (g : X → W.X → Circle)
    (u : X → Field W.toOpenManifold) (v : X → Field V.toOpenManifold) : Prop :=
  ∀ p ∈ s, gaugePull W.toOpenManifold (e p).f (g p) (v p) = u p

lemma GaugedPlacementFamily.transport_phase (pe : GaugedPlacementFamily h P s L M e g)
    (hm : Match s e g pen v)
    {p} (hp : p ∈ s) {x}
    (hw : FamilyCompatibleAt h P W.toOpenManifold s L pen (Prod.fst ⁻¹' s) (p, x)) :
    FamilyCompatibleAt h P V.toOpenManifold s M v (Prod.fst ⁻¹' s) (p, (e p).f x) := by
  refine compatibleAt_rise (pe.fiber hp x) (area hp) (pe.fiber hp x).map
    (pe.gaugeCompatible.loc hp) ?_
  exact hw.congr (area hp) .rfl
    (mem_of_superset self_mem_nhdsWithin (fun z hz => congrFun (hm _ hz).symm z.2))

lemma Match.w (hm : Match s e g pen v) {p} (hp : p ∈ s) :
    pullFrame W.toOpenManifold (e p).f (v p).frame = (pen p).frame :=
  congrArg Field.frame (hm p hp)

lemma CompatibleGerms.map (b : CompatibleGerms h P s pen l₁)
    (pe : GaugedPlacementFamily h P s L M e g) (hm : Match s e g pen v) :
    CompatibleGerms h P s v (fun p => (l₁ p).map (LabeledGerm.map V (e p).f)) where
  localReplacement p hp j hj := by
    obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hj
    exact (b.localReplacement p hp i hi).map ((e p).preservesOrientation.pointwise _)
      (EventuallyEq.of_eq (hm.w hp))
  distinctCenters p hp := (b.distinctCenters p hp).map (e p).inj
  bare he p hp y hy := by
    rw [centers_map] at hy
    obtain ⟨x, hx, rfl⟩ := hy
    have eq : (v p).phase ((e p).f x) / g p x = 1 :=
      (congrArg Fiber.phase (congrFun (hm p hp) x)).trans (b.bare he p hp x hx)
    exact (div_eq_one.mp eq).trans (pe.gaugeCompatible.unphased he (show (p, x) ∈
          Prod.fst ⁻¹' s from hp))
  chartsRepresent := by
    obtain ⟨st, f⟩ := b.chartsRepresent
    refine ⟨st.map (ChartFamily.map V (fun p => (e p).f)), ?_, ?_⟩
    · intro p hp
      change (l₁ p).map _ = _
      rw [show l₁ p = _ from f.labeledGerms p hp, List.map_map, List.map_map]
      rfl
    · intro j hj
      obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hj
      exact (f.coneFamily i hi).map
        (fun p hp => pe.smooth p hp _)
        (fun _ _ => mem_of_superset self_mem_nhdsWithin (fun z hz => congrFun (hm.w hz) z.2))

variable {b : P.X → GermDiagram K V}

lemma DiagramFamily.map (ha : DiagramFamily h P s L a)
    (pe : GaugedPlacementFamily h P s L M e g)
    (hm : Match s e g (fun p => (a p).field) (fun p => (b p).field))
    (pins : ∀ p ∈ s, (b p).labeledGerms = (a p).labeledGerms.map (LabeledGerm.map V (e p).f))
    (out : ∀ p ∈ s, ∀ y ∉ range (e p).f, FamilyCompatibleAt h P V.toOpenManifold s M
        (fun p => (b p).field)
      (Prod.fst ⁻¹' s) (p, y)) :
    DiagramFamily h P s M b := by
  refine diagramFamily_mk ((ha.compatibleGerms.map pe hm).congr_list (fun p hp => (pins p hp).symm))
    ?_
  intro p hp y hy
  by_cases hr : y ∈ range (e p).f
  · obtain ⟨x, rfl⟩ := hr
    refine pe.transport_phase hm hp (ha.phaseCompatible p hp x (fun h => hy ?_))
    rw [GermDiagram.centers, pins p hp, centers_map]
    exact ⟨_, h, rfl⟩
  exact out p hp y hr

section
variable (e₀ : Manifold.Collars.OrientedEmbedding W V) (g₀ : W.X → Circle)
  (l r : List (LabeledGerm K V))

private def singletonPlacement : GaugedPlacements (fun _ : Unit => W) V :=
  ⟨fun _ => e₀, fun _ _ h => (h rfl).elim, fun _ => g₀⟩

lemma exists_field (u : Field W.toOpenManifold) (base : Field V.toOpenManifold) :
    ∃ v : Field V.toOpenManifold, gaugePull W.toOpenManifold e₀.f g₀ v = u ∧
      EqOn v base (range e₀.f)ᶜ := by
  have h := (singletonPlacement e₀ g₀).extendsFields (fun _ => u) base
  exact ⟨_, h.read (), h.off.mono (compl_subset_compl.mpr (iUnion_subset (fun _ => Subset.rfl)))⟩

lemma exists_placed (a : GermDiagram K W) (base : Field V.toOpenManifold) :
    ∃ b, Placed e₀.f g₀ l r a b ∧ EqOn b.field base (range e₀.f)ᶜ := by
  obtain ⟨v, h, o⟩ := exists_field e₀ g₀ a.field base
  exact ⟨⟨v, _⟩, ⟨h, rfl⟩, o⟩

variable {e₀ g₀ l r} {a₁ a₂ : GermDiagram K W} {b₁ b₂ : GermDiagram K V}

lemma Placed.eq_at (h₁ : Placed e₀.f g₀ l r a₁ b₁) (h₂ : Placed e₀.f g₀ l r a₂ b₂) (x) :
    b₁.field (e₀.f x) = b₂.field (e₀.f x) ↔ a₁.field x = a₂.field x := by
  rw [← gaugePull_cancel (g := g₀) (place_here e₀ x).bij.2, h₁.field, h₂.field]

lemma Placed.off (h₁ : Placed e₀.f g₀ l r a₁ b₁) (h₂ : Placed e₀.f g₀ l r a₂ b₂)
    (ho : EqOn b₁.field b₂.field (range e₀.f)ᶜ) {s : Set W.X} (he : EqOn a₁.field a₂.field sᶜ) :
    EqOn b₁.field b₂.field (e₀.f '' s)ᶜ := by
  intro y hy
  by_cases h : y ∈ range e₀.f
  · obtain ⟨x, rfl⟩ := h
    exact (h₁.eq_at h₂ x).mpr (he (fun hx => hy ⟨_, hx, rfl⟩))
  exact ho h

lemma Placed.eq_tail (h₁ : Placed e₀.f g₀ l r a₁ b₁) (h₂ : Placed e₀.f g₀ l r a₂ b₂)
    (ho : EqOn b₁.field b₂.field (range e₀.f)ᶜ) (he : a₁.field =ᶠ[cocompact W.X] a₂.field) :
    b₁.field =ᶠ[cocompact V.X] b₂.field := by
  obtain ⟨_, hc, hi⟩ := mem_cocompact.mp he
  exact mem_cocompact.mpr ⟨_, hc.image (continuous_iff_continuousAt.mpr
        (fun x => (place_here e₀ x).continuous)),
    h₁.off h₂ ho hi⟩

lemma Placed.unique (h₁ : Placed e₀.f g₀ l r a₁ b₁) (h₂ : Placed e₀.f g₀ l r a₁ b₂)
    (ho : EqOn b₁.field b₂.field (range e₀.f)ᶜ) :
    b₁ = b₂ := by
  refine GermDiagram.ext (funext (fun y => ?_)) (h₁.labeledGerms.trans h₂.labeledGerms.symm)
  by_cases h : y ∈ range e₀.f
  · obtain ⟨x, rfl⟩ := h
    exact (h₁.eq_at h₂ x).mpr rfl
  exact ho h

end

structure PlacedFamily {X : Type} (s : Set X) (e : X → Manifold.Collars.OrientedEmbedding W V)
    (g : X → W.X → Circle)
    (l r : X → List (LabeledGerm K V)) (a : X → GermDiagram K W) (b : X → GermDiagram K V) :
      Prop where
  placed : ∀ p ∈ s, Placed (e p).f (g p) (l p) (r p) (a p) (b p)
  outside : ∀ p ∈ s, Disjoint (range (e p).f) (centers (l p ++ r p))
  llen : ∃ n, ∀ p ∈ s, (l p).length = n
  rlen : ∃ n, ∀ p ∈ s, (r p).length = n

variable {l r : P.X → List (LabeledGerm K V)}

lemma CompatibleGerms.split' (b : CompatibleGerms h P s pen (fun p => l₁ p ++ l₂ p))
    (hl : ∃ n, ∀ p ∈ s, (l₂ p).length = n) :
    CompatibleGerms h P s pen l₁ ∧ CompatibleGerms h P s pen l₂ := by
  obtain ⟨m, hm⟩ := b.length
  obtain ⟨n, hn⟩ := hl
  exact b.split ⟨m-n, fun p hp => by
    rw [← hn p hp, ← hm p hp, List.length_append, Nat.add_sub_cancel]⟩

lemma PlacedFamily.blocks (hh : PlacedFamily s e g l r a b) (hb : DiagramFamily h P s M b) :
    CompatibleGerms h P s (fun p => (b p).field) l ∧ CompatibleGerms h P s
      (fun p => (b p).field) r := by
  obtain ⟨u, v⟩ :=
    (hb.compatibleGerms.congr_list (fun p hp => (hh.placed p hp).labeledGerms)).split' hh.rlen
  exact ⟨(u.split hh.llen).1, v⟩

lemma Placed.centers {e : Manifold.Collars.OrientedEmbedding W V} {g : W.X → Circle}
    {l r : List (LabeledGerm K V)} {a b}
    (h : Placed e.f g l r a b) :
    b.centers = centers l ∪ (e.f '' a.centers) ∪ centers r := by
  rw [GermDiagram.centers, h.labeledGerms, centers_append, centers_append, centers_map]

variable {a₀ : P.X → GermDiagram K W} {b₀ : P.X → GermDiagram K V}

lemma DiagramFamily.graft
    (hb₀ : DiagramFamily h P s M b₀) (ha : DiagramFamily h P s L a)
    (pe : GaugedPlacementFamily h P s L M e g) (hh : PlacedFamily s e g l r a₀ b₀)
    (hp : ∀ p ∈ s, Placed (e p).f (g p) (l p) (r p) (a p) (b p))
    (near : ∀ p ∈ s, ∀ y ∉ range (e p).f,
      (fun z => (b z.1).field z.2) =ᶠ[fiberNhds s (p, y)] fun z => (b₀ z.1).field z.2) :
    DiagramFamily h P s M b := by
  obtain ⟨bl, br⟩ := hh.blocks hb₀
  have dis (p) (h : p ∈ s) :
      Disjoint (centers (l p)) (range (e p).f) ∧ Disjoint (range (e p).f) (centers (r p)) := by
    have w := hh.outside p h
    rw [centers_append] at w
    exact ⟨w.symm.mono_left subset_union_left, w.mono_right subset_union_right⟩
  have m : Match s e g (fun p => (a p).field) (fun p => (b p).field) :=
    fun p h => (hp p h).field
  apply diagramFamily_mk
  · have xl : CompatibleGerms h P s (fun p => (b p).field) l :=
      bl.congr (fun p h y hy => near p h y (disjoint_left.mp (dis p h).1 hy))
    have xr : CompatibleGerms h P s (fun p => (b p).field) r :=
      br.congr (fun p h y hy => near p h y (disjoint_right.mp (dis p h).2 hy))
    have xm := ha.compatibleGerms.map pe m
    refine ((xl.append xm ?_).append xr ?_).congr_list (fun p h => (hp p h).labeledGerms.symm)
    · intro p h
      rw [centers_map]
      exact (dis p h).1.mono_right (image_subset_range ..)
    · intro p h
      rw [centers_append, centers_map, disjoint_union_left]
      have a := hb₀.compatibleGerms.distinctCenters p h
      rw [(hh.placed p h).labeledGerms, apart_append, centers_append] at a
      exact ⟨a.2.2.mono_left subset_union_left, (dis p h).2.mono_left (image_subset_range ..)⟩
  · intro p h y hy
    rw [(hp p h).centers] at hy
    by_cases hr : y ∈ range (e p).f
    · obtain ⟨x, rfl⟩ := hr
      exact pe.transport_phase m h (ha.phaseCompatible p h x
          (fun hx => hy (.inl (.inr ⟨_, hx, rfl⟩))))
    refine (hb₀.phaseCompatible p h y ?_).congr (area h) .rfl (near p h y hr).symm
    rw [(hh.placed p h).centers]
    rintro ((hl|⟨_,_,rfl⟩)|hr)
    · exact hy (.inl (.inl hl))
    · exact hr ⟨_, rfl⟩
    · exact hy (.inr hr)

/-- Avoid compact subsets of a slot near the exterior. -/
lemma avoid_compact {X Y Z : Type} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
    [T2Space Z] {s : Set X} {A : Set Y} {f : X × Y → Z}
    (hf : ContinuousOn f (Prod.fst ⁻¹' s)) (hc : IsCompact A)
    {x : X} (hx : x ∈ s) {z : Z} (hz : z ∉ (fun y => f (x, y)) '' A) :
    ∀ᶠ q : X × Z in fiberNhds s (x, z), q.2 ∉ (fun y => f (q.1, y)) '' A := by
  let R := {q : (X × Z) × Y | q.1.1 ∈ s}
  let g : (X × Z) × Y → X × Y := fun q => (q.1.1, q.2)
  have h : ∀ᶠ q : X × Z in 𝓝 (x, z), ∀ y ∈ A, q.1 ∈ s → f (q.1, y) ≠ q.2 := by
    refine hc.eventually_forall_of_forall_eventually (fun y hy => ?_)
    have a : ContinuousWithinAt (f ∘ g) R ((x, z), y) :=
      (hf.comp ((continuous_fst.fst.prodMk continuous_snd).continuousOn)
        (fun _ h => h)) ((x, z), y) hx
    exact eventually_nhdsWithin_iff.mp
      ((a.prodMk continuous_fst.snd.continuousWithinAt) (isClosed_diagonal.isOpen_compl.mem_nhds
        (show f (x, y) ≠ z from fun e => hz ⟨y, hy, e⟩)))
  filter_upwards [h.filter_mono nhdsWithin_le_nhds, self_mem_nhdsWithin] with q h hq
  exact fun ⟨_, hy, e⟩ => h _ hy hq e

lemma DiagramFamily.vary
    (hb₀ : DiagramFamily h P s M b₀) (ha : DiagramFamily h P s L a)
    (pe : GaugedPlacementFamily h P s L M e g) (hh : PlacedFamily s e g l r a₀ b₀)
    (hp : ∀ p ∈ s, Placed (e p).f (g p) (l p) (r p) (a p) (b p))
    (ho : ∀ p ∈ s, EqOn (b p).field (b₀ p).field (range (e p).f)ᶜ)
    (hs : ∀ᶠ x in cocompact W.X, ∀ p ∈ s, (a p).field x = (a₀ p).field x) :
    DiagramFamily h P s M b := by
  obtain ⟨A, hA, hb⟩ := mem_cocompact.mp hs
  refine hb₀.graft ha pe hh hp (fun p h y hy => ?_)
  have av := avoid_compact (f := fun z => (e z.1).f z.2)
    (fun z hz => (pe.smooth z.1 hz z.2).continuous hz) hA h
    (show y ∉ _ from fun ⟨_, _, e⟩ => hy ⟨_, e⟩)
  filter_upwards [av, self_mem_nhdsWithin] with z hz ht
  exact (hp _ ht).off (hh.placed _ ht) (ho _ ht) (fun _ hx => hb hx _ ht) hz

variable {e : Manifold.Collars.OrientedEmbedding W V} {L : W.X → LocalPhases}
  {M : V.X → LocalPhases} {g : W.X → Circle}
    {l r : List (LabeledGerm K V)} {a₀ a : GermDiagram K W} {b₀ b : GermDiagram K V}

lemma PlacedFamily.const {X : Type} {s : Set X} (p₀ : Placed e.f g l r a₀ b₀)
    (d : Disjoint (range e.f) (centers (l ++ r))) :
    PlacedFamily s (fun _ => e) (fun _ => g) (fun _ => l) (fun _ => r) (fun _ => a₀)
      (fun _ => b₀) :=
  ⟨fun _ _ => p₀, fun _ _ => d, ⟨_, fun _ _ => rfl⟩, ⟨_, fun _ _ => rfl⟩⟩

lemma Admissible.vary
    (hb₀ : Admissible h M b₀) (ha : Admissible h L a)
    (shine : GaugeOn h L (M ∘ e.f) g univ)
    (p₀ : Placed e.f g l r a₀ b₀)
    (d : Disjoint (range e.f) (centers (l ++ r)))
    (p : Placed e.f g l r a b)
    (ho : EqOn b.field b₀.field (range e.f)ᶜ)
    (hs : a.field =ᶠ[cocompact W.X] a₀.field) : Admissible h M b :=
  (DiagramFamily.vary (P := R) (s := univ) (b := fun _ => b) hb₀.const ha.const
    (.const shine) (.const p₀ d) (fun _ _ => p) (fun _ _ => ho)
    (hs.mono fun _ h _ _ => h)).admissible (0 : ℝ) trivial

lemma Motion.vary (hm : Motion h L a₀ a)
    (hb₀ : Admissible h M b₀)
    (shine : GaugeOn h L (M ∘ e.f) g univ)
    (p₀ : Placed e.f g l r a₀ b₀)
    (d : Disjoint (range e.f) (centers (l ++ r)))
    (p : Placed e.f g l r a b)
    (ho : EqOn b.field b₀.field (range e.f)ᶜ) :
    Motion h M b₀ b := by
  obtain ⟨c, rfl, rfl, hc, hs⟩ := hm
  choose y hy yo using fun t => exists_placed e g l r (c t) b₀.field
  refine ⟨y, (hy 0).unique p₀ (yo 0), (hy 1).unique p ((yo 1).trans ho.symm),
    DiagramFamily.vary hb₀.const hc (.const shine) (.const p₀ d)
      (fun _ _ => hy _) (fun _ _ => yo _) hs, ?_⟩
  obtain ⟨A, k, m⟩ := mem_cocompact.mp hs
  exact mem_cocompact.mpr
    ⟨e.f '' A, k.image (continuous_iff_continuousAt.mpr (fun _ => (place_here e _).continuous)),
      fun _ hz t ht => (hy t).off p₀ (yo t) (fun _ hx => m hx t ht) hz⟩

variable {E : BoundaryCondition h V}

lemma exists_inducedByPlacement {a₀ : BallGerm.Generator K D} {b₀ : BallGerm.Generator K E}
    (shine : GaugeOn h D.L (E.L ∘ e.f) g univ)
    (p₀ : Placed e.f g l r a₀.val b₀.val)
    (d : Disjoint (range e.f) (centers (l ++ r))) :
    ∃ F : BallGerm.Generator K D → BallGerm.Generator K E, InducedByPlacement e F ∧ F a₀ = b₀ ∧
      ∀ a, Placed e.f g l r a.val (F a).val := by
  have step (a : BallGerm.Generator K D) :
      ∃ b : BallGerm.Generator K E, Placed e.f g l r a.val b.val ∧
        EqOn b.val.field b₀.val.field (range e.f)ᶜ := by
    obtain ⟨b, p, ho⟩ := exists_placed e g l r a.val b₀.val.field
    have hs := D.agreeAtInfinity a.prop.2 a₀.prop.2
    exact ⟨⟨b, b₀.prop.1.vary a.prop.1 shine p₀ d p ho hs,
      E.change b₀.prop.2 (p.eq_tail p₀ ho hs).symm⟩, p, ho⟩
  choose F hF o using step
  exact ⟨F, ⟨⟨_, _, _, shine, d, hF⟩, fun a b => (o a).trans (o b).symm⟩,
    Subtype.ext ((hF a₀).unique p₀ (o a₀)), hF⟩

lemma InducedByPlacement.motion {F : BallGerm.Generator K D → BallGerm.Generator K E}
    (hf : InducedByPlacement e F) {a b : BallGerm.Generator K D}
    (hm : Motion h D.L a.val b.val) :
    Motion h E.L (F a).val (F b).val := by
  obtain ⟨_, _, _, s, d, p⟩ := hf.spec
  exact hm.vary (F a).prop.1 s (p a) d (p b) (hf.out b a)

end

end OAI.Geometry.Skein.BallGerm
