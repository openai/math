module

public import OAI.AlgebraicGeometry.Langlands.EtaleTheory.Sh.Lisse
public import OAI.AlgebraicGeometry.Langlands.EtaleTheory.Site.Locus
import OAI.NumberTheory.Langlands.CategoryTheory.IsPullback.PointPullback
import OAI.NumberTheory.Langlands.AG.UniversallyClosed

/-!
# Finite local constancy descends
-/

@[expose] public section

noncomputable section

namespace OAI.AlgebraicGeometry.Langlands.EtaleTheory

open NumberTheory.Langlands

set_option autoImplicit false

open _root_.CategoryTheory Topology AG Space

namespace Site

variable {S : Site} [S.Spatial] {X Y : Spc} {f : X ⟶ Y}

/-- A probe predicate invariant under steps is invariant on location fibers. -/
private lemma step_sat (s : Set (S.Pt Y))
    (h : ∀ p : S.Pt Y, ∀ r : S.Pt (S.space p.probe), r.map p.x ∈ s ↔ p ∈ s)
    {p q : S.Pt Y} (e : p.loc = q.loc) : p ∈ s ↔ q ∈ s := by
  obtain ⟨i⟩ := (probe_point p.probe).1
  obtain ⟨j⟩ := (probe_point q.probe).1
  rw [p.loc_eq i, q.loc_eq j] at e
  obtain ⟨z,-⟩ := (pb.isPullback p.x q.x).exists_pt _ _ e
  obtain ⟨r,_⟩ := S.loc_surjective _ z
  rw [← h p (r.map (pb.fst p.x q.x)), ← h q (r.map (pb.snd p.x q.x))]
  change r.map (pb.fst _ _ ≫ p.x) ∈ s ↔ _
  rw [pb.condition]
  rfl

lemma quotient_pt (hf : IsQuotientMap (ptMap f))
    (surj : Function.Surjective (Pt.map (S := S) · f)) :
    IsQuotientMap (Pt.map (S := S) · f) where
  surjective := surj
  eq_coinduced := by
    ext s
    symm
    change IsOpen ((Pt.map · f) ⁻¹' s) ↔ _
    refine ⟨fun h => ?_, fun h => h.preimage (Pt.continuous f)⟩
    have sat (p : S.Pt Y) : p.loc ∈ Pt.loc '' s ↔ p ∈ s := by
      refine ⟨?_,fun hp => ⟨_,hp,rfl⟩⟩
      rintro ⟨q,hq,e⟩
      refine (step_sat s ?_ e).mp hq
      intro a
      obtain ⟨b,rfl⟩ := surj a
      intro r
      exact (Pt.insep (p := r.map b.x) (q := b) (by erw [Pt.loc_map]; exact (b.loc_eq _).symm))
        |>.mem_open_iff h
    refine (S.loc_isInducing Y).isOpen_iff.mpr ⟨Pt.loc '' s,?_, Set.ext sat⟩
    refine (hf.comp (S.loc_quotient X)).isOpen_preimage.mp ?_
    convert h using 1
    ext p
    change ptMap f p.loc ∈ Pt.loc '' s ↔ _
    rw [← Pt.loc_map]
    exact sat _

end Site

variable {S : Site} [S.Spatial] {X Y : Spc} {f : X ⟶ Y}

lemma Sh.FinLisse.of_integral (hf : IntegralMap f)
    (surj : Function.Surjective (ptMap f)) {F : Sh S Y}
    (h : (F.pull f).FinLisse) : F.FinLisse := by
  refine descend ?_ h
  intro U u hu
  have sp : Function.Surjective (ptMap (pb.fst u f)) := by
    intro x
    obtain ⟨y,e⟩ := surj (ptMap u x)
    obtain ⟨z,hz,_⟩ := (pb.isPullback u f).exists_pt x y e.symm
    exact ⟨z,hz⟩
  have hi := hf.pb_fst u
  exact Site.quotient_pt
    (hi.universallyClosed.isClosedMap.isQuotientMap (continuous_ptMap _) sp)
    (fun p => S.lift_integral hi p (sp _))

end OAI.AlgebraicGeometry.Langlands.EtaleTheory
