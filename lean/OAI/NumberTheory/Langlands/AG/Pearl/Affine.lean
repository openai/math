module

public import OAI.NumberTheory.Langlands.AG.Pearl.Setting
public import OAI.NumberTheory.Langlands.AG.Pearl.MixedAPI.Mixed
public import OAI.NumberTheory.Langlands.AG.Orbit.Sleek
public import OAI.NumberTheory.Langlands.AG.Classifier
public import OAI.NumberTheory.Langlands.AG.Excision
public import OAI.NumberTheory.Langlands.AG.AffineEtale
public import OAI.NumberTheory.Langlands.AG.Locus
public import OAI.NumberTheory.Langlands.AG.Cartesian

/-!
# The affine mixed-base case of calibration of envelopes
-/

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Limits

namespace OAI.NumberTheory.Langlands.AG

namespace Pearl
open Space Orbit

variable {k : Type} [Field k] {X Y E Z W : Space k}

open locus in
lemma excision_change (p : ℕ) [Fact p.Prime] [ZeroCast k p]
    {i : Z ⟶ E} (hi : ClosedImm i) {c : Y ⟶ E} (hc : Etale c) {j : Z ⟶ Y}
    (r : IsPullback (𝟙 _) j i c)
    {w : W ⟶ E} (e : Set.range (ptMap w) = Set.range (ptMap i)) :
    ∃ u, IsPullback (𝟙 _) u w c := by
  let s := Set.range (ptMap i)
  let a : Z ⟶ locus s := lift i (fun x => ⟨x,rfl⟩)
  obtain ⟨b,d,h⟩ := (locus.pb c s).exists_lift j a
    (by rw [← r.w,Category.id_comp]; exact (lift_incl ..).symm)
  have t : IsPullback (𝟙 _) b a (preMap c s) := by
    refine .of_bot ?_ (by rw [h,Category.id_comp]) (locus.pb c s).flip
    rw [d]
    exact r
  have g : PerfectEquiv p a := hi.perfect_locus p rfl
  have m : PerfectEquiv p (preMap c s) := .of_comp_left (by rw [h]; exact g) (g.base t)
  have := m.isIso_etale (hc.base (locus.pb c s))
  let v : W ⟶ locus s := lift w (fun x => e.subset ⟨x,rfl⟩)
  have l : IsPullback (𝟙 _) (v ≫ inv (preMap c s)) v (preMap c s) :=
    .of_horiz_isIso (by simp)
  exact ⟨_, l.paste_vert (locus.pb c s).flip⟩

variable {d e : ℕ} [ChowBM k] [Biv (Space k)] [Orientation k] [FlatBasic k]

lemma bsmooth_graph {c : Y ⟶ E} {π : E ⟶ X}
    (h : BSmooth (c ≫ π) 0) (o : OpenImm (Space.diagonal π)) : BSmooth c 0 := by
  have r := Diag.graph OpenImm o (Category.id_comp (c ≫ π))
  simpa only [pb.lift_snd] using (r.bsmooth.comp (h.base (pb.isPullback _ _)))

def Seed (p : ℕ) [Fact p.Prime] [ZeroCast k p] [PerfectRing k p]
    (X : Space k) : Prop :=
  PerfectLocal p X ∧ PerfectQP X ∧ (∃ d, SmoothModel p X d) ∧ LiveAtlas p X

variable {p : ℕ} [Fact p.Prime] [ZeroCast k p] [PerfectRing k p]
lemma Seed.reg [QPFlatAPI k] [SmoothModelAPI k] [RegSmoothAPI k]
    (h : Seed p X) {f : Y ⟶ X} (hf : BSmooth f e) : RegAtlas Y :=
  (h.2.2.2.source (sleek hf h.2.1)).reg

variable [ChowCharge k]

omit [FlatBasic k] in
lemma Seed.gold [MixedAPI k] (h : Seed p X) {f : Y ⟶ X} (hf : BSmooth f e) {s : Set Y.Pt} (hs : IsClosed s) :
    Gold s := by
  obtain ⟨_,-,⟨_,m⟩,-⟩ := h
  exact MixedAPI.gold m hf hs

variable [BMLaws (Space k)] [CycleAPI k] [GradeLaw (Space k)] [HomogeneousSeeds (Space k)]
  [ChargeAPI k]
variable [QPFlatAPI k] [SmoothModelAPI k]
variable [MixedAPI k] [WK.EGAPI k] [RegSmoothAPI k]

variable [BranchAPI k] [BranchExcisionAPI k] [AffineEtaleAPI k]

lemma affine_gold (h : Seed p X) {g : Y ⟶ X} (hg : BSmooth g e) (hy : IsAffine Y)
    {f : Z ⟶ Y} {i : Z ⟶ E} {π : E ⟶ Y}
    (a : IsEnvelope f i π) (r : RegAtlas E)
    {w : W ⟶ E} (b : Setting w (Set.range (ptMap i))) :
    Gold (Set.range (ptMap i)) := by
  obtain ⟨_,c,_,hc,hπ,t⟩ := a.affine_lift hy
  have m := (IsAffine.affine (.spec _) hy (c ≫ π)).bsmooth_etale hπ
  obtain ⟨_,t'⟩ := excision_change p a.closedImm hc t b.range
  exact Gold.of_pull b.closed rfl
    (BranchExcisionAPI.locus_excision a.closedImm t (bsmooth_graph m a.diagonal) rfl)
    (b.excise t' hc.smooth.flat r (h.reg (m.comp hg)))
    (h.gold (m.comp hg) (b.closed.preimage (continuous_ptMap c)))

end Pearl
end OAI.NumberTheory.Langlands.AG
