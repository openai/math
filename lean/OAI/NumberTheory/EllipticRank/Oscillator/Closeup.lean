module
public import OAI.NumberTheory.EllipticRank.Oscillator.Gobo
public import OAI.NumberTheory.EllipticRank.Oscillator.Bottle

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.Archive
open Square Igneous NSA Growth HX
set_option synthInstance.maxSize 4096

variable {z : Archive}

theorem bottled_off_scrKey (P : z.k.mat z.Spect z.Spect)
    (i j)
    (h : z.scrKey (actorTag z.E) i ≠ z.scrKey (actorTag z.E) j) :
    z.main.bottled (z.k.strand _ P) i j = 0 := by
  apply z.main.bottled_off
  standardize with h
  classical
  rw [Pas.strand_apply, ite_eq_right]
  exact fun e => h (by simp only [e])

open Arena

/-- Lift with zero leak for sufficiently cheap spectator tests. -/
theorem Gobo.closeup {x : z.Z.Pt} (u : z.Gobo (actorTag z.E) x)
    {g : Scale} (e : topS ≤ g ∧ g ≤ z.main.G) :
    ∃ y : (z.Z.refine e).Pt,
      y.Fits gS ∧ z.Z.drop e y = x ∧
      ∀ P : z.k.mat z.Spect z.Spect, NF.OK P → NF.ht P / z.main.n ≺ₐ[g.v] hiSlot.mu →
        y.leak (z.main.ver hiSlot (z.k.strand _ P)) y = 0 := by
  obtain ⟨X,p,b,c⟩ := u
  have sg : gS ≤ g := by trop
  let q := (z.Z.refine e).projects_project X (b.up sg)
  refine ⟨_,z.Zg.fits_refine ⟨sg,e.2⟩ q b,?_,?_⟩
  · rw [z.Z.drop_project e p.fits]
    exact p.eq
  intro P ok h
  let A : z.main.mat := z.k.strand _ P
  have a : z.main.OK A := (z.k.clones_strand ..).ok ok
  have t : z.main.ht A ≺ₐ[g.v] hiSlot.mu := by
    have f : NF.ht A ≤ NF.ht P := (z.k.clones_strand ..).ht P
    have : 0 ≤ NF.ht A := by standardize; exact rowHt_nonneg _
    unfold Params.ht
    trop only [this,f,h]
  have k : z.main.price A ≺ₐ[g.v] hiSlot.mu := by trop [z.main.price_le a]
  have r : z.scope.Reads (z.Z.refine e).obs := by
    change hiSlot.mu ≼ₐ[g.v] z.High.unit.val
    rw [z.unit_High]
    rtrop only
  have btl := z.scope.tender_ok (o := (z.Z.refine e).obs) a t
  let y := (z.Z.refine e).project X (b.up sg)
  refine (Arena.Pt.leak_congr_obs y y (z.main.ver_project z.main_slots r k btl)).trans ?_
  exact (q.leak _ q).eq (Arena.Obj.reads_zero _)
    (HX.Obj.Flag.leak_eq_zero _ _ _ fun d => c d _ btl.focused (bottled_off_scrKey P))

end OAI.NumberTheory.RankCircuits.Archive
