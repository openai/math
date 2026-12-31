module

public import OAI.NumberTheory.Langlands.AG.Pearl.Character
public import OAI.NumberTheory.Langlands.AG.Pearl.API
public import OAI.NumberTheory.Langlands.AG.Pearl.Ordinary
public import OAI.NumberTheory.Langlands.AG.G.RREtale

public import OAI.NumberTheory.Langlands.AG.CarrierAPI
import OAI.NumberTheory.Langlands.AG.UnramDiag

/-!
# Reading supported characters
-/

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Limits

namespace OAI.NumberTheory.Langlands.AG

namespace Pearl

open Space Orbit ChowBuild ChowRat
variable {k : Type} [Field k] [ChowBM k] [Biv (Space k)] [Orientation k] [ChowModelAPI k]
  [FlatAPI k] [QPFlatAPI k] [AffineHomotopyAPI k] [BranchExcisionAPI k]
  [BranchAPI k] [AffineEtaleAPI k]

variable {X Z E : Space k} [QP X] [QP Z] {d : ℕ}
  {f : Z ⟶ X} {i : Z ⟶ E} {π : E ⟶ X}
  (h : IsEnvelope f i π)

include h in
lemma detect (c : Cross k) (hx : BSmooth (toPt X) d) (α β : Op i)
    (g : ∀ {B U : Space k} [QP B]
      {v : B ⟶ E} {a : U ⟶ Z} {j : U ⟶ B}
      (s : IsPullback a j i v), α.act s (rrClass B) = β.act s (rrClass B)) :
    α = β := by
  obtain ⟨α,rfl⟩ := h.bijective_pick.surjective α
  obtain ⟨β,rfl⟩ := h.bijective_pick.surjective β
  obtain ⟨_,l,_,_,ha,hl,t⟩ := AffineHomotopyAPI.affine_cover X
  obtain ⟨_,_,_,r⟩ := obtain_pb f l
  have := (c.calcTor r).2.1
  obtain ⟨_,b,v,j,e,w,u,s⟩ := h.affine_test r ha
  have m := ((IsAffine.spec _).affine ha _).bsmooth_etale e
  have d := m.comp (hl.comp hx)
  obtain ⟨_,hs,hd⟩ := (QPFlatAPI.smooth_pt ..).mp d
  have rf := BRep.of_good f
  congr 1
  apply (t.bhomotopy.bijective rf r).injective
  apply (Op.bijective_pick_smooth u (rf.base r) m e.etale_diag).injective
  apply (c.character hs hd _).1.injective
  have z := g s
  rw [← Op.base_eval,← Op.base_eval,α.pick_base h.w rf h.diagonal s r u w,
    β.pick_base h.w rf h.diagonal s r u w] at z
  exact z

variable [ChowCharge k]

def EtaleRR (k : Type) [Field k] [ChowBM k] [Biv (Space k)] [Orientation k] [ChowModelAPI k] :=
  ∀ {A B : Space k} [QP A] [QP B] {g : A ⟶ B}, Etale g →
    ∀ z, G.rr A (G.pull g _ _ z) = (flatOp g).eval (G.rr B z)

lemma realizes [GComparison k] (c : Cross k) (r : AnchorRR k) (e : EtaleRR k)
    (hs : Smooth (toPt X)) (hd : PureDim X d)
    (α : Op f) (ξ) (z : α.eval (rrClass X) = G.rr Z ξ) (P) :
    Realizes f i π ξ P ↔ charge i (Set.range (ptMap i)) P = α.pick h.w := by
  have sheet {B U S : Space k} [QP B] [QP U]
      {v : B ⟶ E} {u : B ⟶ X} (ev : v ≫ π = u)
      {a : U ⟶ Z} {j : U ⟶ B} (s : IsPullback a j i v)
      {b : S ⟶ Z} {q : S ⟶ B} (t : IsPullback b q f u)
      (g : U ⟶ S) (ea : g ≫ b = a) (ej : g ≫ q = j) {D} (hD : diagonalClass D) :
      OpenImm g ∧ (α.pick h.w).act s (rrClass B) =
        G.rr U (G.pull g _ _ (diagTor t D ξ)) := by
    obtain ⟨o,n⟩ := α.pick_base_any h.w (.of_good _) h.diagonal s t ev g ea ej
    have := (c.calcTor t).2.1
    refine ⟨o,?_⟩
    rw [e o.etale,← Op.base_eval,n,Op.thenAs_eval _ _ _ (.of_good _),
      Op.base_eval, c.pullback hs hd t α ξ z D hD]
  obtain ⟨D,hD⟩ := (c.diag hs).2.2.2.exists
  constructor
  · intro R
    apply detect h c (hs.bsmooth_pt hd)
    intro B U _ v a j s
    obtain ⟨_,_,_,t⟩ := obtain_pb f (v ≫ π)
    obtain ⟨g,ea,ej⟩ := t.exists_lift a j (by rw [← Category.assoc,←s.w,Category.assoc,h.w])
    obtain ⟨_,_,_,m⟩ := R v rfl s t g ea ej D hD
    rw [(r.pullback h.closedImm rfl s P).2.2.2,m,(sheet rfl s t g ea ej hD).2]
  · intro eq B U S _ v u ev a j s b q t g ea ej D hD
    obtain ⟨qu,cl,-,m⟩ := r.pullback h.closedImm rfl s P
    obtain ⟨o,n⟩ := sheet ev s t g ea ej hD
    exact ⟨qu,cl,o,(GComparison.rr_bijective U).injective (by rw [←m,eq,n])⟩

def WindowExists (k : Type) [Field k] : Prop :=
  ∀ {X Z E : Space k} [QP X]
    {f : Z ⟶ X} {i : Z ⟶ E} {π : E ⟶ X}, IsClassifier f i π →
    ∃ (A : CommAlgCat.{0} k) (u : Spec A ⟶ E),
      Etale u ∧ Function.Surjective (ptMap u) ∧ Etale (u ≫ π)

variable [BMLaws (Space k)] [CycleAPI k] [GradeLaw (Space k)] [HomogeneousSeeds (Space k)]
  [ChargeAPI k]
variable [OrdinaryAPI k] [ChartedAPI k] [SmoothModelAPI k] [MixedAPI k] [WK.EGAPI k]
  [RegSmoothAPI k] [GComparison k] [AmpleAPI] [EulerAPI k] [BranchGeometryAPI k]
  [CarrierAPI k]
variable (p : ℕ) [Fact p.Prime] [CharP k p] [PerfectRing k p]

include p in
lemma character (atlas : WindowExists k) (c : Cross k) (r : AnchorRR k)
    (e : EtaleRR k) : BranchCharacter k where
  ordinary hs hd _ _ _ h := by
    obtain ⟨_,u,hu,b,g⟩ := atlas h
    have v : FpqcJoint (fun _ : Unit => u) :=
      .of_flat_lfp (fun _ => hu.smooth.flat) (fun _ => hu.smooth.locallyFinitePresentation)
        (fun y => ⟨(),b y⟩)
    obtain ⟨_,_,⟨_,m⟩,-⟩ := seed_pt k p
    have l := ordinary_gold p (hs.bsmooth_pt hd) h.toIsEnvelope
      ⟨_,u,hu.smooth.flat,fun _ x => (v x).mono (fun _ ⟨_,h⟩ => h),
        _,inferInstance,_,_,m,g.smooth.comp hs⟩
    exact ⟨h.closedImm.carries.ch_bijective_iff.mp l.bij, realizes h.toIsEnvelope c r e hs hd⟩
  perfected m _ _ _ h := by
    obtain ⟨s,v,-⟩ := seed_and_atlas m h
    exact h.closedImm.carries.ch_bijective_iff.mp (gold s h.toIsEnvelope v).bij

end Pearl
end OAI.NumberTheory.Langlands.AG
