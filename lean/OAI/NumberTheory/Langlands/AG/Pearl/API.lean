module

public import OAI.NumberTheory.Langlands.AG.Pearl.Gold
public import OAI.NumberTheory.Langlands.AG.Orbit.Free
public import OAI.NumberTheory.Langlands.AG.EOShell

/-!
# Equivariant calibration for shells
-/

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Limits

namespace OAI.NumberTheory.Langlands.AG

namespace Pearl

open Langlands

open Space Orbit
variable {k : Type} [Field k]

section Atlas

variable {B X : Space k} {G : GD B} {P : Probe G} {U : Nest G} {q : U.space ⟶ X}

set_option backward.isDefEq.respectTransparency.types false in
lemma transfer (a : Atlas U q) (d : GD.Map (GD.pair q) U.gd (𝟙 _))
    {T} {r : (P.on U).space ⟶ T}
    (e : let H := (P.action.pull (d.trans U.root)).gd
         H.src ≫ r = H.tgt ≫ r) :
    (P.on U).gd.src ≫ r = (P.on U).gd.tgt ≫ r := by
  apply hom_ext
  rintro A ⟨⟨b,x⟩,h⟩
  obtain ⟨c,rfl⟩ := onto b
  let H := (P.action.pull (d.trans U.root)).gd
  let y : H.arr A := ⟨⟨c,x⟩,(d.src c).symm.trans h⟩
  rw [comp_app,comp_app]
  refine (show _ = r.app (H.tgt.app y) from congrArg (·.app y) e).trans (congrArg r.app ?_)
  apply Subtype.ext
  apply Prod.ext
  · rfl
  · exact (d.tgt c).symm
where
  onto {A} (b : U.gd.arr A) : ∃ c, d.arr.app c = b := by
    refine ⟨⟨⟨_,_⟩,a.pair.w_app b⟩,a.pair.app_ext (d.src _) (d.tgt _)⟩

variable [TargetLocal (k := k) Branch] [ClassifierExists k]

lemma descend (a : Atlas U q) [Zariski X] {s} (h : IsShell P.action s) :
    ∃ (Z E : Space k) (f : Z ⟶ X) (i : Z ⟶ E) (π : E ⟶ X)
      (r : (P.on U).space ⟶ E),
      IsClassifier f i π ∧ Atlas (P.on U) r ∧
      ptMap r ⁻¹' Set.range (ptMap i) = ptMap (P.see U).obj ⁻¹' s := by
  obtain ⟨d⟩ := a.pairMap
  obtain ⟨_,_,_,_,_,_,c,sq,e,g⟩ := h.descend (d.trans U.root) a.cover
  exact ⟨_,_,_,_,_,_,c,a.source (P.cart U) sq
    (transfer (P := P) a d e),g⟩

end Atlas

variable [ChartedAPI k]

lemma seed_and_atlas [BranchGeometryAPI k] {p : ℕ} [Fact p.Prime] [ZeroCast k p] [PerfectRing k p]
    {X Z E : Space k} [PerfectLocal p X] {n} (m : SmoothModel p X n)
    {f : Z ⟶ X} {i : Z ⟶ E} {π : E ⟶ X}
    (c : IsClassifier f i π) :
    Seed p X ∧ LiveAtlas p E ∧ Zariski E := by
  have g := pqp m
  have := g.qcSepScheme
  obtain ⟨_,_,et,r⟩ := exists_affine_atlas X
  obtain ⟨e,_,u,-,hu,ru,j⟩ := c.charted g
  refine ⟨⟨inferInstance,g,⟨_,m⟩,
      _,_,et.smooth.flat,r,_,inferInstance,_,_,m,et.smooth⟩,
    ⟨_,_,hu.smooth.flat,?_,_,inferInstance,_,_,m,j.smooth⟩,by have := e.fpqcSheaf; infer_instance⟩
  have v : FpqcJoint (fun _ : Unit => u) :=
    .of_flat_lfp (fun _ => hu.smooth.flat) (fun _ => hu.smooth.locallyFinitePresentation)
      (fun y => ⟨(),ru y⟩)
  intro _ x
  exact (v x).mono (fun _ ⟨_,h⟩ => h)

variable (k) [ChowBM k] [Biv (Space k)] [ChowCharge k] [Orientation k]
  [ChargeAPI k] [BMLaws (Space k)] [WK.StackAPI k]
  [TargetLocal (k := k) Branch] [ClassifierExists k]
variable [FlatBasic k] [QPFlatAPI k] [SmoothModelAPI k]
variable [MixedAPI k] [WK.EGAPI k] [RegSmoothAPI k]
variable [BranchAPI k] [BranchExcisionAPI k] [AffineEtaleAPI k] [BranchGeometryAPI k]
  [CycleAPI k] [GradeLaw (Space k)] [HomogeneousSeeds (Space k)]
  [EulerAPI k] [AffineHomotopyAPI k]

lemma eoShellAPI : EOShellAPI k where
  calibratedOnFree := by
    intro p _ _ _ _ _ G _ A _ h _ _ _ b hb
    obtain ⟨_,_,_,q,m,hq,sq⟩ := hb
    have := m.1
    let U : Nest G := ⟨_,_,_,b⟩
    let P : Probe G := ⟨_,_,A⟩
    obtain ⟨_,_,_,_,_,_,c,a,e⟩ := descend (P := P) (U := U) ⟨hq,sq⟩ h
    obtain ⟨s,r,_⟩ := seed_and_atlas m c
    exact (gold s c.toIsEnvelope r).present c.closedImm.pt.isClosed_range
      (GD.Kernel.map a.pair.w) a.cover a.pair e

end Pearl
end OAI.NumberTheory.Langlands.AG
