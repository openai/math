module

public import OAI.NumberTheory.Langlands.AG.ChowBuild.Geometry
public import OAI.NumberTheory.Langlands.AG.Locus
public import OAI.NumberTheory.Langlands.AG.CarrierAPI

/-!
# Closed loci for Chow theory
-/

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Limits

namespace OAI.NumberTheory.Langlands.AG

namespace ChowBuild

open Space

variable {k : Type} [Field k] [ChowField k]
local notation "p" => ringChar k

variable {X Y Z S T U : Space k}

variable {f : X ⟶ Y} {s : Set X.Pt}

variable (k) in
/-- Closed subsets of QP schemes. -/
class RedAPI : Prop where
  closed {X : Space k} [QP X] {s : Set X.Pt} (hs : IsClosed s) :
    ClosedImm (X.red s).ι
  qp {X : Space k} [QP X] {s : Set X.Pt} (hs : IsClosed s) :
    QP (X.red s).space

omit [ChowField k] in
lemma locus_zariski [Zariski X] (s : Set X.Pt) : Zariski (locus s) := by
  apply Zariski.of_mono (locus.incl s)
  intro A x h
  refine ⟨⟨x,?_⟩,rfl⟩
  intro q
  obtain ⟨_,φ,t,rfl,_,y,hy⟩ := h.fpqc.exists_flat q
  rw [← point_map, ← hy]
  exact y.property t

lemma carrierAPI [ChowBM k] [BMLaws (Space k)] [ChowModelAPI k] : CarrierAPI k := by
  constructor
  intro X Y f h
  refine ⟨h.pt.isClosed_range, fun x => ⟨x,rfl⟩, ChowModelAPI.perfect_equiv (ClosedImm.perfect_locus p h rfl) ?_⟩
  exact BProper.rep (BProper.of_comp_mono (g := locus.incl _) h.bproper)

private lemma locus_pe_iff [Zariski X] [Zariski Y] (h : PerfectEquiv p f)
    {s : Set X.Pt} {t : Set Y.Pt} (e : ptMap f ⁻¹' t = s) :
    (Nice (locus s) ∧ UniversallyClosed (locus.incl s)) ↔
      (Nice (locus t) ∧ UniversallyClosed (locus.incl t)) := by
  subst s
  have := locus_zariski t
  have := locus_zariski (ptMap f ⁻¹' t)
  have s := locus.pb f t
  have g := h.base s
  rw [Nice.pe g, ← uc_right h, s.w, uc_left g]

lemma locus_qp [RedAPI k] [QP X] (hs : IsClosed s) :
    Nice (locus s) ∧ UniversallyClosed (locus.incl s) := by
  have := locus_zariski s
  have := RedAPI.qp hs
  refine ⟨(Nice.pe (locus.perfect_redMap p s)).mp (Nice.qp _),?_⟩
  rw [← uc_left (locus.perfect_redMap p s), locus.redMap_incl]
  exact (RedAPI.closed hs).universallyClosed

lemma locus_nice [RedAPI k] (h : Nice X) (hs : IsClosed s) :
    Nice (locus s) ∧ UniversallyClosed (locus.incl s) := by
  have := h.1
  obtain ⟨M⟩ := h.2
  have r := PerfectEquiv.proj p M.S
  apply (locus_pe_iff M.pe rfl).mp
  have t := hs.preimage (continuous_ptMap M.m)
  exact (locus_pe_iff r (Set.preimage_image_eq _ r.isHomeomorph.injective)).mpr
    (locus_qp (r.isHomeomorph.isClosedMap _ t))

lemma Nice.closed [RedAPI k] (hf : ClosedImm f) (hy : Nice Y) : Nice X := by
  have := hy.1
  have hx := hf.affine.representable.relZariski.dom
  have := locus_zariski (Set.range (ptMap f))
  exact (pe (ClosedImm.perfect_locus p hf rfl)).mpr (locus_nice hy hf.pt.isClosed_range).1

variable [BM (Space k)] [ChowModelAPI k]

lemma good_iff (X : Space k) : Good X ↔ Nice X := by
  rw [ChowModelAPI.good_iff p]
  constructor
  · rintro ⟨hz,S,_,m,h⟩
    exact ⟨hz,⟨S,inferInstance,m,h⟩⟩
  · rintro ⟨hz,⟨M⟩⟩
    exact ⟨hz,M.S,inferInstance,M.m,M.pe⟩

variable [BMLaws (Space k)]

lemma proper_of_test (h : ∀ (T U : Space k) [Good T]
    (u : T ⟶ Y) (v : U ⟶ X) (r : U ⟶ T), IsPullback v r f u → BProper r) :
    BProper f := by
  refine ChowModelAPI.proper_test p (fun _ _ _ _ _ _ s => (h _ _ _ _ _ s).rep.source) ?_
  intro T U _ u v r s
  have b := h _ _ _ _ _ s
  have := b.rep.source
  exact b.uc

variable [RedAPI k]

lemma proper_closed (hs : IsClosed s) : BProper (locus.incl s) := by
  apply proper_of_test
  intro T U _ u v r t
  obtain ⟨a,b⟩ := locus_nice ((good_iff T).mp inferInstance)
    (hs.preimage (continuous_ptMap u))
  have := (good_iff _).mpr a
  rw [← t.isoIsPullback_hom_snd _ _ (locus.pb u s).flip]
  exact (BProper.iso _).comp ((ChowModelAPI.proper_good _).mpr b)

lemma good_closed [Good X] (hs : IsClosed s) : Good (locus s) :=
  (proper_closed hs).rep.source

lemma proper_locus_map (hf : BProper f) (hs : IsClosed s) {t : Set Y.Pt}
    (h : Set.MapsTo (ptMap f) s t) : BProper (locus.map f h) :=
  BProper.of_comp_mono (g := locus.incl t) ((proper_closed hs).comp hf)

end ChowBuild
end OAI.NumberTheory.Langlands.AG
