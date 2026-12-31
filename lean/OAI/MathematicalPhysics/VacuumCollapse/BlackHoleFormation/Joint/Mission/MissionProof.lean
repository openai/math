module

public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Joint.Mission.Shadow
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CausalClassical
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Lor.LorGeoAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.LorSurfaceDefs
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.LorVacuumIso
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Lor.LorPathIso

/-!
# Identification of domains of dependence

Use the SB embedding theorem for restricted data. To see the map takes
domain into domain: the part of the interval from a given source point to
the slice maps onto *at least* the corresponding interval in the target,
by compactness and openness. Embedding both ways suffices by rigidity.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation

set_option autoImplicit false

noncomputable section
section
namespace Joint.Mission
open SmoothBranching
open Set Filter Topology SmoothBranching.Lor
open scoped ContDiff

variable {X Y : Mission} {E : Set (V 3)} {f : X.M → Y.M} {g : Y.M → X.M}

/-- Isometry to the full target, respecting the markings on E. -/
private structure Step (X Y : Mission) (E : Set (V 3)) (f : X.M → Y.M) : Prop where
  v : X.Valid
  w : Y.Valid
  op : IsOpen E
  conn : IsConnected E
  iso : X.g.IsoEmb Y.g ∞ (X.domain E) Y.U f
  marking {p} : p ∈ E → f (X.σ p) = Y.σ p

variable [PathTheory] [LimitAPI]

/-- An embedding carrying a Cauchy set into an acausal set pulls back all
signals to that target set. Indeed take the compact region between x and
the slice; its image cannot be left between f(x) and a target-slice point,
as checked locally. -/
private lemma pull_slice {M N : Mfd 4} {a : Lor M} {b : Lor N}
    {U S : Set M} {W T : Set N} {i : M → N} {x : M} {y : N}
    (iso : a.IsoEmb b ∞ U W i) (ha : a.GoodOn U)
    (hs : a.Cauchy U S) (ht : b.Acausal W T) (m : MapsTo i S T)
    (hx : x ∈ U) (hy : y ∈ T) (k : b.Causal W (i x) y) :
    ∃ z ∈ S, i z = y ∧ a.Causal U x z := by
  let : Nonempty M := ⟨x⟩
  have past {z : M} (hz : z ∈ U) (l : b.Causal W (i z) y) :
      z ∈ a.past U S := by
    rcases hs.past_or_future ha iso.isOpen hz with h|⟨s, h, d⟩
    · exact h
    have e := ht (m h) hy (iso.map_causal d) l
    exact iso.injOn d.left_mem hz e ▸ subset_past hs.subset h
  let K := a.future U {x} ∩ a.past U S
  have hc : IsCompact K := hs.isCompact_future_inter_past ha iso.isOpen
    isCompact_singleton (singleton_subset_iff.mpr hx)
  have hk : K ⊆ U := inter_subset_left.trans future_subset
  have hclosed := (hc.image_of_continuousOn (iso.continuousOn.mono hk)).isClosed
  have here : i x ∈ i '' K := mem_image_of_mem _
    ⟨mem_future_singleton.mpr (.refl hx), past hx k⟩
  have lift : y ∈ i '' K := by
    refine (k.of_local (fun u v => b.Causal W u v ∧
      (b.Causal W v y → u ∈ i '' K → v ∈ i '' K)) ?_ ?_).2 (.refl k.right_mem) here
    · exact fun p q => ⟨p.1.trans q.1, fun l h => q.2 l (p.2 (q.1.trans l) h)⟩
    intro u _
    by_cases h : u ∈ i '' K
    · refine ⟨_, iso.isOpen_image.mem_nhds (image_mono hk h), ?_⟩
      intro v w p
      refine ⟨p.mono inter_subset_left, fun l => ?_⟩
      rintro ⟨t, tt, rfl⟩
      obtain ⟨s, ss, rfl⟩ := p.right_mem.2
      have d := iso.invFunOn.map_causal (p.mono inter_subset_right)
      rw [iso.injOn.leftInvOn_invFunOn (hk tt), iso.injOn.leftInvOn_invFunOn ss] at d
      exact mem_image_of_mem _ ⟨d.mem_future tt.1, past ss l⟩
    · exact ⟨_, hclosed.isOpen_compl.mem_nhds h, fun _ _ p =>
        ⟨p.mono inter_subset_left, fun _ m => (p.left_mem.2 m).elim⟩⟩
  obtain ⟨z, ⟨q, s, hs, l⟩, rfl⟩ := lift
  exact ⟨s, hs, (ht.eq hy (m hs) (iso.map_causal l)).symm,
    (mem_future_singleton.mp q).trans l⟩

namespace Step
variable (t : Step X Y E f) {x : X.M} {p : V 3}
include t

omit [PathTheory] [LimitAPI] in
private lemma maps_slice : MapsTo f (X.σ '' E) Y.slice := by
  rintro _ ⟨p, hp, rfl⟩
  exact ⟨p, (t.marking hp).symm⟩

private lemma before (hx : x ∈ X.domain E) :
    Y.g.Causal Y.U (f x) (Y.σ p) ↔ X.g.Causal X.U x (X.σ p) := by
  constructor
  · intro k
    obtain ⟨_, ⟨q, hq, rfl⟩, e, d⟩ := pull_slice t.iso (t.v.toGoodOn.mono domain_sub)
      t.v.cauchy_domain t.w.cauchy.acausal t.maps_slice hx (mem_range_self _) k
    rw [t.marking hq] at e
    exact (t.w.embedding.injective e) ▸ d.mono domain_sub
  · intro k
    have hp := hx.2 (Or.inr k)
    rw [← t.marking hp]
    exact t.iso.map_causal ((domain_causal hx (t.v.domain_mark.mpr hp)).mpr k)

private lemma after (hx : x ∈ X.domain E) :
    Y.g.Causal Y.U (Y.σ p) (f x) ↔ X.g.Causal X.U (X.σ p) x := by
  constructor
  · intro k
    obtain ⟨_, ⟨q, hq, rfl⟩, e, d⟩ := pull_slice t.iso.reverse (t.v.toGoodOn.reverse.mono domain_sub)
      t.v.cauchy_domain.reverse t.w.cauchy.acausal.reverse t.maps_slice hx (mem_range_self _) k.reverse
    rw [t.marking hq] at e
    exact (t.w.embedding.injective e) ▸ d.of_reverse.mono domain_sub
  · intro k
    have hp := hx.2 (Or.inl k)
    rw [← t.marking hp]
    exact t.iso.map_causal ((domain_causal (t.v.domain_mark.mpr hp) hx).mpr k)

private lemma shadow (hx : x ∈ X.domain E) :
    Y.shadow (f x) = X.shadow x :=
  Set.ext fun _ => or_congr (t.after hx) (t.before hx)

private lemma domain_iso : X.g.IsoEmb Y.g ∞ (X.domain E) (Y.domain E) f :=
  t.iso.mono t.iso.isOpen Subset.rfl fun _ hx =>
    ⟨t.iso.mapsTo hx, (t.shadow hx).trans_subset hx.2⟩

variable [GeoAPI] [SurfaceAPI] (s : Step Y X E g)
include s

private lemma left : LeftInvOn g f (X.domain E) := by
  have c := t.v.connected_domain t.op t.conn
  have r : X.g.Regular 2 (X.domain E) :=
    (t.v.toRegular.of_le (by decide)).mono t.iso.isOpen domain_sub
  have i := (s.domain_iso.comp t.domain_iso).toLocalIso.of_le (k' := 1) (by decide)
  have j := (r.of_le (k' := 1) (by decide)).isoEmb_id.toLocalIso
  obtain ⟨q, hq⟩ := t.conn.nonempty
  have eq : (g ∘ f) ∘ X.σ =ᶠ[𝓝 q] id ∘ X.σ := by
    filter_upwards [t.op.eventually_mem hq] with _ hp
    exact (congrArg g (t.marking hp)).trans (s.marking hp)
  have h := t.v.domain_mark.mpr hq
  have d := i.jac_eq_of_slice j (r.good _ (i.mapsTo h))
    (cdOn_univ.mp (t.v.cd.of_le (by decide)) _) h h (t.v.spacelike q) eq
  exact fun _ hx =>
    (i.rigid j r r Subset.rfl c.isPreconnected h eq.self_of_nhds d hx).self_of_nhds

private lemma link : X.Link Y E f where
  iso := t.domain_iso
  marking _ := t.marking
  shadow := t.shadow
  after hx := by simp only [Mission.after, Lor.future, slice, mem_ofPred, exists_range_iff, t.after hx]
  before hx := by simp only [Mission.before, Lor.past, slice, mem_ofPred, exists_range_iff, t.before hx]
  causal hx hz := by
    rw [← domain_causal (t.domain_iso.mapsTo hx) (t.domain_iso.mapsTo hz), ← domain_causal hx hz]
    refine ⟨fun k => ?_, t.domain_iso.map_causal⟩
    rw [← t.left s hx, ← t.left s hz]
    exact s.domain_iso.map_causal k
  chron hx hz := by
    rw [← t.w.domain_chron (t.domain_iso.mapsTo hx) (t.domain_iso.mapsTo hz), ← t.v.domain_chron hx hz]
    refine ⟨fun k => ?_, t.domain_iso.map_chron⟩
    rw [← t.left s hx, ← t.left s hz]
    exact s.domain_iso.map_chron k

end Step

variable [Cau.CBG40] [CurvatureAPI]

private lemma one_way (v : X.Valid) (w : Y.Valid) (ho : IsOpen E) (hc : IsConnected E)
    (he : EqOn X.data Y.data E) : ∃ f, Step X Y E f := by
  have vac := v.toVacuum.mono (v.open_domain ho) domain_sub (v.connected_domain ho hc)
  obtain ⟨f, i, h⟩ := w.mg40.partial_terminal (vac.of_le (by decide)) ho
    ((v.cd.of_le (by decide)).mono (subset_univ E))
    (v.embedding.comp IsEmbedding.subtypeVal) v.cauchy_domain he
  exact ⟨f, v, w, ho, hc,
    (i.of_le (by decide)).upgrade (by decide) vac.toRegular w.toRegular, fun hp => h hp⟩

public theorem provider [SurfaceAPI] [GeoAPI] : API where
  links v w _ ho hc he := by
    obtain ⟨f, t⟩ := one_way v w ho hc he
    obtain ⟨g, s⟩ := one_way w v ho hc he.symm
    exact ⟨f, g, t.link s, s.link t, t.left s, s.left t⟩

end Joint.Mission
end

public section
namespace Assembly.Joint
attribute [scoped instance] BlackHoleFormation.Joint.Mission.provider
end Assembly.Joint

end
end

end OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation
