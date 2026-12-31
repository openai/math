module

public import OAI.NumberTheory.Langlands.AG.Pearl.Affine
public import OAI.NumberTheory.Langlands.AG.BranchGeometry
public import OAI.NumberTheory.Langlands.AG.ChowHomotopy
public import OAI.NumberTheory.Langlands.AG.RelativeProp

import OAI.NumberTheory.Langlands.AG.AffineDescent

/-!
# Calibration on envelopes
-/

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Limits

namespace OAI.NumberTheory.Langlands.AG

namespace Pearl

open Langlands

open Space Orbit SupOp
variable {k : Type} [Field k] {X Y E Z W V : Space k} {d e : ℕ}

lemma square {w : W ⟶ E} {π : E ⟶ X} {f : W ⟶ X} (g : Y ⟶ X) (e : w ≫ π = f) :
    ∃ i, IsPullback (pb.fst f g) i w (pb.fst π g) := by
  obtain ⟨i,a,b⟩ := (pb.isPullback π g).exists_lift (pb.fst f g ≫ w) (pb.snd _ _)
    (by rw [Category.assoc,e,pb.condition])
  exact ⟨i,.of_bot (by rw [b,e]; exact pb.isPullback ..) a.symm (pb.isPullback π g)⟩

variable [ChowBM k] [Biv (Space k)] [Orientation k]
variable {p : ℕ} [Fact p.Prime] [ZeroCast k p] [PerfectRing k p]

lemma jou [AffineHomotopyAPI k] [FlatBasic k] (h : PerfectQP X) :
    ∃ (Y : Space k) (g : Y ⟶ X) (d : ℕ), IsAffine Y ∧ BSmooth g d ∧ BHomotopy g := by
  obtain ⟨q,_,_,_,Z,_,⟨i⟩⟩ := h
  obtain ⟨_,b,_,-,a,hb,t⟩ := AffineHomotopyAPI.affine_cover Z
  have m := (BaseStable.of_iso Affine i.hom).comp (perfection.affine_proj q Z)
  have sq := pb.isPullback b (i.hom ≫ perfection.proj q Z)
  exact ⟨_,_,_,(m.base sq.flip).isAffine a,hb.base sq,t.bhomotopy.base sq⟩

variable [ChowCharge k] [ChargeAPI k] [BMLaws (Space k)]
variable [FlatBasic k] [QPFlatAPI k] [SmoothModelAPI k]
variable [MixedAPI k] [WK.EGAPI k] [RegSmoothAPI k]
variable {T : Space k} {x : X ⟶ T} {n : ℕ}

lemma wk_bij [CycleAPI k] (h : Seed p T) (hx : BSmooth x n)
    {g : Y ⟶ X} (hg : BSmooth g d) (b : Sleek g) (t : BHomotopy g)
    {π : E ⟶ X} (r : LiveAtlas p E)
    {w : W ⟶ E} {s} (hw : Setting w s)
    {v : V ⟶ X} (hv : BSmooth v e) {j : W ⟶ V} {u} (hj : Setting j u)
    (m : j ≫ v = w ≫ π) :
    Function.Bijective (WK.pull (pb.fst π g)
      (Set.Subset.refl (ptMap (pb.fst π g) ⁻¹' s))) := by
  obtain ⟨D⟩ := WK.EGAPI.nonempty (k := k)
  have c := b.base (pb.isPullback π g).flip
  have l := (hg.base (pb.isPullback v g).flip).comp (hv.comp hx)
  obtain ⟨_,sq⟩ := square (w := w) (π := π) g rfl
  obtain ⟨_,sq'⟩ := square g m
  rw [← hw.criterion D sq c.smooth.flat r.reg (r.source c).reg,
    hj.criterion D sq' (b.base (pb.isPullback v g).flip).smooth.flat (h.reg (hv.comp hx)) (h.reg l)]
  have n := hj.closed.preimage (continuous_ptMap (pb.fst v g))
  exact (bij_iff (h.gold (hv.comp hx) hj.closed).bij (h.gold l n).bij
    (fun x => (pull_ch hj.closed (pb.fst v g) rfl x).symm)).mpr
    ((t.base (pb.isPullback v g).flip).bijective (Carries.of_closed hj.closed).rep (EO.change ..))

variable [BranchAPI k] [BranchExcisionAPI k] [AffineEtaleAPI k]
  [CycleAPI k] [GradeLaw (Space k)] [HomogeneousSeeds (Space k)]

lemma gold_transfer (h : Seed p T) (hx : BSmooth x n)
    {g : Y ⟶ X} (hg : BSmooth g d) (b : Sleek g) (t : BHomotopy g) (hy : IsAffine Y)
    {f : Z ⟶ X} {i : Z ⟶ E} {π : E ⟶ X}
    (a : IsEnvelope f i π) (r : LiveAtlas p E)
    {w : W ⟶ E} (hw : Setting w (Set.range (ptMap i)))
    {v : V ⟶ X} (hv : BSmooth v e) {j : W ⟶ V} {u} (hj : Setting j u)
    (m : j ≫ v = w ≫ π) :
    Gold (Set.range (ptMap i)) := by
  have sq := (pb.isPullback π g).flip
  obtain ⟨_,sq'⟩ := square (w := w) (π := π) g rfl
  refine Gold.of_pull hw.closed rfl
    ((t.base sq).bijective (Carries.of_closed hw.closed).rep (EO.change _ rfl))
    (wk_bij h hx hg b t r hw hv hj m) ?_
  have e := (a.sq_baseMark (pb.isPullback f g)).flip.range_ptMap
  rw [← e]
  exact affine_gold h (hg.comp hx) hy (a.baseChange (pb.isPullback f g))
    (r.source (b.base sq)).reg (e.symm ▸ hw.base sq')

variable [BranchGeometryAPI k] [EulerAPI k] [AffineHomotopyAPI k]

lemma gold (h : Seed p X)
    {f : Z ⟶ X} {i : Z ⟶ E} {π : E ⟶ X}
    (a : IsEnvelope f i π) (r : LiveAtlas p E) :
    Gold (Set.range (ptMap i)) := by
  obtain ⟨_,w,_,_,j,c,d,n,-,-,b,m,c',d'⟩ := a.thickening h.2.1
  have hw : Setting w _ := ⟨c,d,n⟩
  have hj : Setting j _ := ⟨c',d',rfl⟩
  obtain ⟨_,g,_,hy,hg,t⟩ := jou h.2.1
  exact gold_transfer h (.iso (𝟙 _)) hg (sleek hg h.2.1) t hy a r hw b.bsmooth hj m

end Pearl
end OAI.NumberTheory.Langlands.AG
