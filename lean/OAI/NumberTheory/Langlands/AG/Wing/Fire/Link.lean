module

public import OAI.NumberTheory.Langlands.AG.Wing.Lit
public import OAI.NumberTheory.Langlands.AG.Cy.EulerLift
public import OAI.NumberTheory.Langlands.AG.CarrierAPI
public import OAI.NumberTheory.Langlands.AG.Chern
public import OAI.NumberTheory.Langlands.AG.QIdeal.Stamp.Regular
import OAI.NumberTheory.Langlands.AG.Wing.Char

/-! # Euler cut along the joint -/

public section
noncomputable section
namespace OAI.NumberTheory.Langlands.AG.Wing.Fire
open _root_.CategoryTheory QC Space

variable {k : Type} [Field k] [ChowBM k] [Biv (Space k)] [Orientation k]
    [CycleAPI k] [FlatAPI k] [EulerAPI k]
  {p : ℕ} [Fact p.Prime] [CharP k p] [PerfectRing k p]
  {X T : Space k} {ι : Type} {u : Stem X ι} (F : Fire p u T)

lemma spokes [Good (u.Q.perfection p)] (b : u.Bright p)
    (hd : BProper (u.dq.perfection p)) (r : ℚ) :
    A.cap (𝟙 _) (c1 (F.stamp.L.pull F.rq))
        (Cy.classMap _ (r • Cy.fundPerf p u.Q)) =
      push (u.dq.perfection p) (Cy.classMap _ (r • Cy.fundPerf p u.D)) := by
  have := hd.rep.source
  have h : Cy.eCut (F.b.pull F.rq) (r • Cy.fundPerf p u.Q) =
      Cy.push (u.dq.perfection p) (r • Cy.fundPerf p u.D) := by
    rw [map_smul,map_smul]
    exact congrArg (r • ·) b.cut_dq
  rw [A.cap_id, ← Cy.classMap_push hd, ← h]
  exact (Cy.classMap_eCut (F.v.L.pull F.rq).isLine _ _).symm

variable [ChernAPI k] [CarrierAPI k] [EulerOnAPI k]

lemma strict_euler [Good (u.S.perfection p)] (b : u.Bright p) (hf : F.Foot)
    (r : ℚ) (w : QIdeal.Stamp (u.S.perfection p)) (hw : w.Regular)
    (e : (F.stamp.pull F.rs).ideal = w.ideal) :
    A.pull (u.ds.perfection p) (c1 w.L) =
        A.pull (u.dq.perfection p) (c1 (F.stamp.L.pull F.rq)) ∧
    (eulerAt w.sec (u.ds.perfection p)).eval (Cy.classMap _ (r • Cy.fundPerf p u.S)) =
      Cy.classMap _ (r • Cy.fundPerf p u.D) := by
  let t := F.stamp.pull F.rs
  constructor
  · have l : c1 (F.stamp.L.pull F.rs) = c1 w.L := c1_iso (hw.iso e)
    rw [← l,c1_pull,c1_pull,← A.pull_comp,← A.pull_comp,F.diamond]
  have hc : Carries (u.ds.perfection p) t.sec.zeroSet := by
    have a := hf.bubble.closed.carries
    rw [← hf.bubble.range] at a
    change Carries _ (F.stamp.sec.pull F.rs).zeroSet
    rw [Sec.zeroSet_pull]
    exact a.base hf.diamond_isPullback.flip
  let i := dualIso t.L.bund w.L.bund (hw.iso e)
  have g : t.sec.map i.hom = w.sec :=
    Sec.ext fun _ x => congrArg (fun f => QC.Hom.appL f x) (hw.iso_inv e)
  rw [← g,eulerAt_iso t.L.dual.isLine w.L.dual.isLine _ hc le_rfl]
  let π := perfection.proj p u.S
  obtain ⟨j,q⟩ := F.rs_stamp
  have z : (u.stamp.sec.pull π).zeroSet ⊆ t.sec.zeroSet := by
    change _ ⊆ (F.stamp.sec.pull F.rs).zeroSet
    rw [← q,Sec.zeroSet_iso]
  change (eulerAt (F.stamp.sec.pull F.rs) _).eval _ = _
  rw [← q,eulerAt_iso (u.stamp.L.dual.isLine.pull π) (F.stamp.L.dual.isLine.pull F.rs) _ hc z]
  exact Cy.eulerAt_eval (u.stamp.L.dual.isLine.pull π) hc z
    (by rw [map_smul,map_smul,b.cut_ds])

end OAI.NumberTheory.Langlands.AG.Wing.Fire
