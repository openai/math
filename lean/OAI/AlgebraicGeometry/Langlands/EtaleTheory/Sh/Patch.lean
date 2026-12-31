module

public import OAI.AlgebraicGeometry.Langlands.EtaleTheory.Probe
public import OAI.AlgebraicGeometry.Langlands.EtaleTheory.Sh.Part
public import OAI.AlgebraicGeometry.Langlands.EtaleTheory.Basis
public import OAI.NumberTheory.Langlands.AG.Spectral
import OAI.NumberTheory.Langlands.CategoryTheory.IsPullback.PointPullback
import OAI.NumberTheory.Langlands.AG.SpaceScheme

/-! # If a stalk vanishes, sections can be supported away from its location -/

namespace OAI.AlgebraicGeometry.Langlands.EtaleTheory.Sh

open NumberTheory.Langlands

open _root_.CategoryTheory Site AG Space

variable {S : Site} [S.Spatial] {X : Spc} (F : Sh S X)

public lemma pt_single {p q : S.Pt X} (e : p.loc = q.loc)
    (h : Subsingleton (F.pt p)) : Subsingleton (F.pt q) := by
  obtain ⟨a⟩ := (probe_point p.probe).1
  obtain ⟨b⟩ := (probe_point q.probe).1
  rw [p.loc_eq a, q.loc_eq b] at e
  obtain ⟨x,-⟩ := (pb.isPullback p.x q.x).exists_pt a b e
  obtain ⟨r,-⟩ := S.loc_surjective _ x
  have h' : Subsingleton (F.pt (r.map (pb.fst p.x q.x ≫ p.x))) :=
    (F.step_bijective (p := p) (.into _ (r.map (pb.fst p.x q.x)))).2.subsingleton
  rw [pb.condition] at h'
  change Subsingleton (F.pt ((r.map (pb.snd p.x q.x)).map q.x)) at h'
  exact (F.step_bijective (p := q) (.into _ (r.map (pb.snd p.x q.x)))).1.subsingleton

private lemma support {U} {u : U ⟶ X} {s} (hs : F.Mem u s) :
    IsClosed {z | ∃ r, r.loc = z ∧ s r ≠ 0} := by
  constructor
  refine isOpen_iff_forall_mem_open.mpr (fun z hz => ?_)
  obtain ⟨r,rfl⟩ := S.loc_surjective U z
  have e : s r = 0 := by_contra fun h => hz ⟨_,rfl,h⟩
  obtain ⟨_,v,hv,eq,r,rfl⟩ := F.zero_local hs _ e
  refine ⟨_,?_,(S.isOpenMap_ptMap hv).isOpen_range,_,(r.loc_map v).symm⟩
  rintro _ hm ⟨t,rfl,ne⟩
  obtain ⟨t,rfl⟩ := S.map_lift hv t hm
  exact ne (eq t)

private def Found (p q : S.Pt X) (x : F.pt q) :=
  ∃ Z : Set X.Pt, PatchClosed Z ∧ p.loc ∉ Z ∧ x ∈ (F.part (Pt.loc ⁻¹' Z)).pt q

variable [QcqsScheme X]

private lemma found_qc (p : S.Pt X) (h : Subsingleton (F.pt p))
    {U} [QcqsScheme U] {u : U ⟶ X} (hu : S.Chart u) {s} (hs : F.Mem u s) (r) :
    Found F p (r.map u) (s r) := by
  have := pt_spectral U
  refine ⟨_,(PatchClosed.of_closed (F.support hs)).pt_image u,?_,F.part_mem _ hu hs ?_ _⟩
  · rintro ⟨_,⟨t,rfl,ne⟩,e⟩
    exact ne ((F.pt_single ((t.loc_map u).trans e).symm h).allEq _ _)
  · intro t ht
    by_contra ne
    exact ht ⟨_,⟨_,rfl,ne⟩,(t.loc_map u).symm⟩

public lemma patch_zero (p : S.Pt X) (h : Subsingleton (F.pt p)) :
    ∀ q (x : F.pt q), ∃ Z : Set X.Pt, PatchClosed Z ∧ p.loc ∉ Z ∧
      x ∈ (F.part (Pt.loc ⁻¹' Z)).pt q := by
  refine F.induction_pt (Found F p) ?_
  intro U u hu s hs r
  have := S.chart_scheme hu
  obtain ⟨V,v,hv,⟨ha,-⟩,t,rfl⟩ := Site.near_affine (p := r) (P := fun _ => True)
    (fun _ _ => trivial) (.id trivial)
  have := ha.qcqs
  exact F.found_qc p h (S.comp hv hu) (F.mem_pull hs v) t

end OAI.AlgebraicGeometry.Langlands.EtaleTheory.Sh
