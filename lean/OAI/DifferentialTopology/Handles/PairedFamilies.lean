module

public import OAI.DifferentialTopology.Handles.NewCap

/-! Paired boundary data for constructing disjoint capped towers. -/

namespace OAI

@[expose] public section

open Set Function Filter Topology TopologicalSpace Metric Module
open scoped ContDiff
set_option autoImplicit false
noncomputable section
namespace DifferentialTopology.Handles

variable {V W U : Set complexTwoSpace}
variable {a b : Collar V} {x t y : CollaredTower V}

/-- Capped tower supports admissible as obstacles for meridians along W. -/
def admissibleObstacles (t : CollaredTower V) (W : Set complexTwoSpace) : Set (Set complexTwoSpace) :=
  {Y|∃ d : t.TerminalFamily, t.AdmissibleCaps d ∧ t.singletonFamily.cappedSupport d = Y ∧ Disjoint W Y}

lemma admissibleObstacles.supportConditions
    (o : IsOpen V) (i : W ⊆ V) (u : IsOpen (V\W)) :
     SupportConditions V W (admissibleObstacles t W) :=
  ⟨o, i, u, by rintro _ ⟨_, s, rfl,-⟩; exact s.terminals.proper o,
   by rintro _ ⟨_,-,-, w⟩; exact w⟩

/-- Conditions on the first collar relative to the second. -/
structure PairedBoundaryData {V : Set complexTwoSpace} (a b : Collar V) : Prop where
  openDomain : IsOpen V
  boundaryContractible : TrivialBoundaryTransport V a.boundary.circle → HasInessentialNeighborhoods V a.support
  extensionProperty :∀ {t : CollaredTower V}, t.collar = b →∀ {d : t.TerminalFamily}, t.AdmissibleCaps d →
    Disjoint a.support (t.singletonFamily.cappedSupport d) →
    TrivialBoundaryTransport (V\t.singletonFamily.cappedSupport d) a.boundary.circle →
       LiftsMeridians (V\t.singletonFamily.cappedSupport d) V
  obstructionProperty :∀ {t : CollaredTower V}, t.collar = b →∀ {d : t.TerminalFamily}, t.AdmissibleCaps d →
     ∀ {W : Set complexTwoSpace}, a.support ⊆ W → IsOpen (V\W) →
        (∃ K ⊆ V, IsCompact K ∧ W ⊆ a.support ∪ K) → Disjoint W (t.singletonFamily.cappedSupport d) →
        (a.interiorSupport ⊆ regularLocus W) → AgreeNear a.interiorSupport a.interiorSupport W →
      HasFiniteDisjointSupports V W (admissibleObstacles t W) a.interiorSupport

variable {d : t.TerminalFamily} {l k : List StageType}
lemma Collar.support_eq_collar (a : Collar V) :
    a.terminalTower.singletonFamily.support = a.support := by
 rw [CollaredTower.singletonFamily_w, a.terminalTower.support_eq, Collar.terminalTower]
 simp

lemma Collar.boundaryCircle_mapsTo (a : Collar V) : ContinuousInto a.boundary.circle a.support :=
   ⟨a.boundary.continuous_circle, fun i => a.containsBoundary (a.boundary.circle_mem_image i)⟩

namespace PairedBoundaryData
/-- The empty tower satisfies the exterior condition relative to an admissible capped tower. -/
lemma strong_of_empty_tower
    (b1 : PairedBoundaryData a b)
    (u : t.collar = b) (s : t.AdmissibleCaps d)
    (v : Disjoint a.support (t.singletonFamily.cappedSupport d))
    (h : TrivialBoundaryTransport (V\t.singletonFamily.cappedSupport d) a.boundary.circle) :
   a.terminalTower.singletonFamily.ExteriorCondition (t.singletonFamily.cappedSupport d) := by
 have r := s.terminals.proper b1.openDomain
 refine ⟨CollaredTower.apart_singletonFamily _, r, a.support_eq_collar.symm ▸ v,
   a.support_eq_collar.symm ▸ b1.boundaryContractible (h.mono sdiff_subset),
   LiftsMeridians.trans ((a.terminalTower.apart_singletonFamily).loose r
    (small_proper (a.terminalTower.singletonFamily.proper b1.openDomain) r sdiff_subset)
    (subset_sdiff.mpr ⟨a.terminalTower.singletonFamily.support_subset_ambient, a.support_eq_collar.symm ▸ v⟩) ?_)
    (b1.extensionProperty u s v h)⟩
 intro _
 simp [Collar.terminalTower]

lemma hasFiniteDisjointSupports
   {c : x.TerminalFamily}
   (b1 : PairedBoundaryData a b)
   (p : x.collar = a) (u : t.collar = b)
   (v : x.singletonFamily.TerminalDisks c) (s : t.AdmissibleCaps d)
   (y : Disjoint (x.singletonFamily.cappedSupport c) (t.singletonFamily.cappedSupport d)) :
    HasFiniteDisjointSupports V (x.singletonFamily.cappedSupport c) (admissibleObstacles t (x.singletonFamily.cappedSupport c)) (regularLocus (x.singletonFamily.cappedSupport c)) := by
 subst a
 have j : x.collar.support ⊆ x.singletonFamily.cappedSupport c := (x.singletonFamily_w.symm ▸ x.collarAgreement : x.collar.support ⊆ x.singletonFamily.support).trans
    subset_union_left
 have g := b1.obstructionProperty u s j (v.proper b1.openDomain)
   (by
     refine ⟨_, union_subset (x.image.trans x.support_subset_ambient) v.sub, x.tower.compact_support.union v.compact_support,?_⟩
     rw[TowerFamily.cappedSupport, CollaredTower.singletonFamily_w, CollaredTower.support, union_assoc])
     y (v.propagates.collar_subset_regularLocus ()) (v.propagates.area ())
 apply v.propagates.regularLocus_hasFiniteDisjointSupports (admissibleObstacles.supportConditions b1.openDomain v.support_subset_ambient (v.proper b1.openDomain))
 simpa [iUnion_const] using g

lemma pulls_back_transport
   {c : x.TerminalFamily} (b1 : PairedBoundaryData a b)
   (p : x.collar = a) (u : t.collar = b)
   (v : x.singletonFamily.TerminalDisks c) :
    ∀ Y ∈ admissibleObstacles t (x.singletonFamily.cappedSupport c), LiftsMeridians (V\Y) V := by
   rintro _ ⟨s, w, rfl, m⟩
   subst a
   exact b1.extensionProperty u w (m.mono_left
      ((x.collarAgreement.trans (x.singletonFamily.wall ())).trans subset_union_left))
      ((v.inlet_trivialBoundaryTransport ()).mono <| subset_sdiff.mpr ⟨v.support_subset_ambient, m⟩)

lemma exists_strong_caps
   (b1 : PairedBoundaryData a b)
   (p : x.collar = a) (u : t.collar = b)
   (s : t.AdmissibleCaps d)
   (g : x.singletonFamily.ExteriorCondition (t.singletonFamily.cappedSupport d))
   (m : x.tower.HasLevels k)
   (l : List StageType) :
   ∃ x : CollaredTower V, x.collar = a ∧ x.tower.HasLevels (k++l) ∧
      ∃ d : t.TerminalFamily, t.AdmissibleCaps d ∧ x.singletonFamily.ExteriorCondition (t.singletonFamily.cappedSupport d) := by
 induction l generalizing k d x with
 | nil => exact ⟨x, p, by simpa, _, s, g⟩
 | cons j l ih =>
   obtain ⟨c, v, y⟩ := g.exists_diskFamily_disjoint b1.openDomain
   obtain ⟨_, ⟨h, e, rfl, _⟩, z, c', n, q⟩ := v.exists_resolved_family g.inessential (admissibleObstacles.supportConditions b1.openDomain v.support_subset_ambient (v.proper b1.openDomain))
      (b1.hasFiniteDisjointSupports p u v s y) (b1.pulls_back_transport p u v) j
   let r := c'.extend ()
   have h : r.singletonFamily = c'.extend := rfl
   simpa [List.append_assoc] using
     ih (x := r) p e (h.symm ▸ q) (c'.grade () m n)

lemma exists_disjoint_caps
    (b1 : PairedBoundaryData a b)
    (u : t.collar = b) (s : t.AdmissibleCaps d)
    (v : Disjoint a.support (t.singletonFamily.cappedSupport d))
    (h : TrivialBoundaryTransport (V\t.singletonFamily.cappedSupport d) a.boundary.circle)
    (l : List StageType) :
   ∃ x : CollaredTower V, x.collar = a ∧ x.tower.HasLevels l ∧ HasInessentialNeighborhoods V x.support ∧
       ∃ d : t.TerminalFamily, t.AdmissibleCaps d ∧ Disjoint x.support (t.singletonFamily.cappedSupport d) := by
  obtain ⟨x, e, m, _, s, y⟩ := b1.exists_strong_caps rfl u s (b1.strong_of_empty_tower u s v h) (k :=[]) (by simp [Collar.terminalTower]) l
  exact ⟨_, e, m, x.singletonFamily_w ▸ y.inessential, _, s, x.singletonFamily_w ▸ y.avoidsObstacles⟩

variable {z : CollaredTower V}

/-- Iterating the paired construction through the prescribed sequence of stages. -/
lemma exists_paired_inessential_towers {ps : List StageType}
    (b1 : PairedBoundaryData a b) (a1 : PairedBoundaryData b a)
    (p : x.collar = a) (q : y.collar = b)
    (tx : x.tower.HasLevels ((.uncapped::ps++[.partiallyCapped])++[.partiallyCapped]))
    (ty : y.tower.HasLevels ((.uncapped::ps++[.partiallyCapped])++[.partiallyCapped]))
    (d : Disjoint x.support y.support)
    (l : List StageType) :
    ∃ u v : CollaredTower V, u.collar = a ∧ v.collar = b ∧
       u.tower.HasLevels (.uncapped::l) ∧ v.tower.HasLevels (.uncapped::l) ∧
       Disjoint u.support v.support ∧
       HasInessentialNeighborhood V u.tower.support ∧ HasInessentialNeighborhood V v.tower.support := by
  obtain ⟨z, r, u, g, w⟩ := CollaredTower.inessentialNeighborhood_truncate ty
    (l := (.uncapped::ps++[.partiallyCapped])) (k :=[.partiallyCapped]) (by simp) b1.openDomain

  obtain ⟨t, e, _, f, n, j⟩ := CollaredTower.exists_admissibleCaps g w b1.openDomain x.proper
     (l := ps) (subset_sdiff.mpr ⟨z.support_subset_ambient, d.symm.mono_left u⟩)
  have dx : Disjoint x.support (t.singletonFamily.cappedSupport f) := disjoint_right.mpr fun _ a => (j a).2
  obtain ⟨c, m, t1, t2, y', n', fl⟩ := b1.exists_disjoint_caps (e.trans (r.trans q)) n
    (p ▸ dx.mono_left x.collarAgreement)
    (p ▸ CollaredTower.trivialBoundaryTransport tx (by simp) (subset_sdiff.mpr ⟨x.support_subset_ambient, dx⟩))
    ((.uncapped::l)++[.partiallyCapped])

  obtain ⟨u, a, k, d', s', h'⟩ := CollaredTower.exists_admissibleCaps t1 (t2 _ c.image c.tower.compact_support) a1.openDomain
    (n'.terminals.proper a1.openDomain) (subset_sdiff.mpr ⟨c.support_subset_ambient, fl⟩)
  have et : t.collar = b := e.trans (r.trans q)
  have yu : Disjoint (t.singletonFamily.cappedSupport y') (u.singletonFamily.cappedSupport d') := disjoint_right.mpr fun _ i => (h' i).2
  obtain ⟨v, v1, v2, v3, _, s, w⟩ := a1.exists_disjoint_caps (a.trans m) s'
    (et ▸ yu.mono_left ((t.collarAgreement.trans (t.singletonFamily.wall ())).trans subset_union_left))
    (et ▸ (n'.terminals.inlet_trivialBoundaryTransport ()).mono (subset_sdiff.mpr ⟨n'.terminals.support_subset_ambient, yu⟩))
     (.uncapped::l)

  exact ⟨u, v, a.trans m, v1, k, v2,
     w.symm.mono_left ((u.singletonFamily.wall ()).trans subset_union_left),
     s.inessentialNeighborhood.smaller subset_union_left, v3 _ v.image v.tower.compact_support⟩

end PairedBoundaryData

end DifferentialTopology.Handles

end

end

end OAI
