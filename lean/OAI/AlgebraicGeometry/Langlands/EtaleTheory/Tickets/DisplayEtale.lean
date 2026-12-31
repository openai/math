module

public import OAI.NumberTheory.Langlands.AG.MorphismsFpqc
public import OAI.NumberTheory.Langlands.AG.Partition
public import OAI.AlgebraicGeometry.Langlands.EtaleTheory.Tickets.DisplayFpqc
import OAI.NumberTheory.Langlands.AG.Smooth
import OAI.NumberTheory.Langlands.AG.OpenPartition.SplitEtale

import OAI.NumberTheory.Langlands.AG.Affine

/-!
# Representing spaces of tickets are étale
-/

@[expose] public section

noncomputable section

namespace OAI.AlgebraicGeometry.Langlands.EtaleTheory

set_option autoImplicit false
open CategoryTheory Site Filter Topology NumberTheory.Langlands.AG Space

namespace Tickets.Display

open NumberTheory.Langlands

variable {S : Site} [S.Spatial] {X U V : Spc} {I : Type 1}
    {T : Tickets S X I} (D : T.Display)

variable {u : U ⟶ X} {a : V ⟶ D.Y} {b : V ⟶ U}

omit [S.Spatial] in
private lemma ext_sq (sq : IsPullback a b D.f u) {W} (g h : W ⟶ V)
    (eb : g ≫ b = h ≫ b)
    (et : ∀ p : S.Pt W, D.taut (p.map (g ≫ a)) = D.taut (p.map (h ≫ a))) :
    g = h :=
  sq.hom_ext (D.ext (by rw [Category.assoc,Category.assoc,sq.w,
    ← Category.assoc,eb,Category.assoc]) et) eb

private lemma sheet (sq : IsPullback a b D.f u)
    {t} (h : T.Mem u t) :
    ∃ s : U ⟶ V, OpenImm s ∧ s ≫ b = 𝟙 _ ∧
      (∀ p : S.Pt U, D.taut (p.map (s ≫ a)) = t p) ∧
      ∀ p : S.Pt V, p.loc ∈ Set.range (ptMap s) ↔ D.taut (p.map a) = t (p.map b) := by
  obtain ⟨g,e,k⟩ := D.lift h
  let s := sq.lift g (𝟙 _) e
  have sb : s ≫ b = 𝟙 _ := sq.lift_snd ..
  have z (p : S.Pt U) : D.taut (p.map (s ≫ a)) = t p := by
    rw [show s ≫ a = g from sq.lift_fst ..]; exact k p
  have m := T.pull D.mem a
  rw [sq.w] at m
  obtain ⟨L,o,r⟩ := (S.loc_isInducing _).isOpen_iff.mp (T.agree m (T.pull h b))
  have loc (p : S.Pt V) :
      p.loc ∈ L ↔ D.taut (p.map a) = t (p.map b) :=
    Set.ext_iff.mp r p

  have fac {W} (f : W ⟶ V) (l : ∀ p, ptMap f p ∈ L) :
      (f ≫ b) ≫ s = f := by
    refine D.ext_sq sq _ _ (by rw [Category.assoc,sb]; rfl) fun p => ?_
    exact (z (p.map (f ≫ b))).trans ((loc (p.map f)).mp (by rw [Pt.loc_map]; exact l _)).symm

  have rng : Set.range (ptMap s) = L := by
    ext x
    constructor
    · rintro ⟨x,rfl⟩
      obtain ⟨p,rfl⟩ := S.loc_surjective _ x
      rw [← p.loc_map,loc]
      change D.taut (p.map (s ≫ a)) = t (p.map (s ≫ b))
      rw [sb]; exact z p
    · obtain ⟨p,rfl⟩ := S.loc_surjective _ x
      intro hp
      have eq := fac p.x (fun x => (p.loc_eq x) ▸ hp)
      obtain ⟨x⟩ := (probe_point p.probe).1
      exact ⟨ptMap (p.x ≫ b) x, by rw [← ptMap_comp,eq, p.loc_eq x]⟩
  refine ⟨s,⟨⟨?_⟩, rng.symm ▸ o, ?_⟩,sb,z,rng.symm ▸ loc⟩
  · intro _ g h k
    rw [← Category.comp_id g, ← Category.comp_id h, ← sb,
      ← Category.assoc,k,Category.assoc]
  · intro A y hy
    rw [rng] at hy
    have eq := fac (ofPoint y) (fun p => by rw [ptMap_ofPoint]; exact hy _)
    refine ⟨((ofPoint y) ≫ b).app (𝟙 _), ?_⟩
    exact (congrArg (fun f => f.app (𝟙 _)) eq).trans (V.map_id _)

/-- Over a frame the cover splits into open sheets, indexed by the frame. -/
lemma partition (sq : IsPullback a b D.f u) {e} (he : T.Frame u e) :
    ∃ s : I → (U ⟶ V), OpenPartition s ∧ (∀ i, s i ≫ b = 𝟙 _) ∧
      ∀ i (p : S.Pt U), D.taut (p.map (s i ≫ a)) = e p i := by
  choose s o sb z r using fun i => D.sheet sq (he i)
  refine ⟨s,⟨o,?_,?_⟩,sb,z⟩
  · intro x
    obtain ⟨p,rfl⟩ := S.loc_surjective _ x
    obtain ⟨i,h⟩ := (e (p.map b)).surjective (D.taut (p.map a))
    exact ⟨i, (r i p).mpr h.symm⟩
  · intro i j x y h
    obtain ⟨p,k⟩ := S.loc_surjective _ (ptMap (s i) x)
    exact (e (p.map b)).injective (((r i p).mp ⟨_,k.symm⟩).symm.trans
      ((r j p).mp ⟨y,(k.trans h).symm⟩))

variable [IsScheme X]

lemma _root_.OAI.AlgebraicGeometry.Langlands.EtaleTheory.Tickets.frames_affine (T : Tickets S X I) :
    ∃ (A : X.Pt → CommAlgCat.{0} ℤ) (f : ∀ x, Spec (A x) ⟶ X),
      FpqcJoint f ∧ (∀ x, S.Chart (f x)) ∧ ∀ x, ∃ e, T.Frame (f x) e := by
  have step (x : X.Pt) : ∃ (A : CommAlgCat.{0} ℤ) (f : Spec A ⟶ X),
      S.Chart f ∧ x ∈ Set.range (ptMap f) ∧ ∃ e, T.Frame f e := by
    obtain ⟨p,rfl⟩ := S.loc_surjective _ x
    obtain ⟨_,u,hu,⟨e,h⟩,q,rfl⟩ := T.frames (𝟙 _) p
    have := (Spatial.et hu).representable.scheme
    obtain ⟨c,k⟩ := AG.Chart.cover q.loc
    rw [← c.range_ptMap] at k
    obtain ⟨y,k⟩ := k
    exact ⟨_,_, S.comp (Spatial.chart c.openImm) hu,
      ⟨y, by rw [ptMap_comp,k,Pt.loc_map]⟩, _, T.frame_pull h c.ι⟩
  choose A f g k h using step
  exact ⟨A,f,.of_flat_lfp
    (fun x => (Spatial.et (g x)).smooth.flat)
    (fun x => (Spatial.et (g x)).smooth.locallyFinitePresentation)
    (fun x => ⟨x,k x⟩),g,h⟩

/-- Finite étale covers realize finite tickets, assuming fpqc descent
for finite étale morphisms. -/
theorem finite_etale [FpqcLocal (k := ℤ) (fun f => FiniteMap f ∧ Etale f)]
    [Finite I] : FiniteMap D.f ∧ Etale D.f := by
  let P : MorProp ℤ := fun f => FiniteMap f ∧ Etale f
  have : BaseStable P :=
    ⟨fun h sq => ⟨BaseStable.base (P := FiniteMap) h.1 sq, h.2.base sq⟩⟩
  have := D.fpqcSheaf
  obtain ⟨_,f,hf,_,he⟩ := T.frames_affine
  refine FpqcLocal.of_joint P (relFpqc _) hf (fun x => ?_)
  have sq := pb.isPullback D.f (f x)
  have := FpqcSheaf.of_isPullback sq
  obtain ⟨_,hp,k,_⟩ := D.partition sq (he x).choose_spec
  exact hp.sheeted _ k

end Tickets.Display
end OAI.AlgebraicGeometry.Langlands.EtaleTheory
