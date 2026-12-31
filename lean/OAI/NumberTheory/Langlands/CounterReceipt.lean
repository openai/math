module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Counter.Extent
public import OAI.NumberTheory.Langlands.AG.GD.Trim

/-! # Receipts for vertical fees on the special fiber -/

@[expose] public noncomputable section
open CategoryTheory OAI.NumberTheory.Langlands.AG Space

lemma OAI.NumberTheory.Langlands.AG.QIdeal.range_zeros {k : Type} [CommRing k] {X : Space k} (I : QIdeal X) :
    Set.range (ptMap I.zeros.ι) = I.vanishing := by
  apply Set.Subset.antisymm
  · rintro _ ⟨p,rfl⟩
    induction p with
    | point A x p =>
      rw [ptMap_point, I.mem_vanishing]
      exact le_trans x.property.le bot_le
  · intro p
    induction p using Pt.inductionField with
    | point K x =>
      intro h
      rw [I.mem_vanishing] at h
      exact ⟨point ⟨x,bot_unique h⟩ ⊥,rfl⟩

namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall.Counter
open Farm Lab

variable {R : Roster} {S : Shape R} {σ : Type}

structure Receipt (Q : Counter S σ) where
  d : Q.E
  stamp : EStamp Q.gd
  extent : Q.extent d = stamp.stamp.ideal.vanishing
  cl : EPicR.cls stamp.L = -Q.M.cl (Q.costs.eCost d)

namespace Receipt
variable {Q : Counter S σ} (r : Q.Receipt)

abbrev ideal := r.stamp.stamp.ideal

lemma level : Q.M.Level r.ideal := ⟨r.stamp.stamp.fg,r.stamp.invariant⟩

lemma wt [Finite σ] : Q.H (-Q.desk.v r.d) = EPicR.cls r.stamp.L := by
  rw [map_neg,Q.H_v,r.cl]

end Receipt

namespace Battalion

variable {B : Battalion S σ} {i j : B.I} [B.Rich]

lemma receipt_now {J} (h : (B.q i).M.Level J) :
    ∃ j, ∃ f : B.Move i j, ∃ r : (B.q j).Receipt,
      r.ideal = J.pull f.ref.sp ∧ f.ref.Virtue ((B.q j).costs.eCost r.d) := by
  obtain ⟨j,g,m,d,c,v⟩ := Rich.tiny i J h
  obtain ⟨d,rfl⟩ := (B.healthy j).full.range_eCost c.eff
  obtain ⟨s,k,l⟩ := c.stamp
  refine ⟨j,⟨g,m⟩,⟨d,s,?_,l⟩,k,v⟩
  rw [k,QIdeal.vanishing_pull]
  simpa [QIdeal.range_zeros] using! c.supp

variable [Finite σ]

def Move.receipt (f : B.Move i j) (r : (B.q i).Receipt) : (B.q j).Receipt where
  d := f.depth r.d
  stamp := r.stamp.pull f.ref.map
  extent := by
    rw [f.extent_depth,r.extent]
    exact (r.ideal.vanishing_pull f.ref.sp).symm
  cl := by
    rw [f.eCost_depth, f.nice.cl, ← map_neg, ← r.cl]
    simp [EStamp.pull]

lemma later_receipt {J} (h : (B.q i).M.Level J) :
    Later i (fun j f => ∃ r : (B.q j).Receipt, r.ideal = J.pull f.ref.sp) := by
  intro j f
  obtain ⟨k,g,r,u,_⟩ := receipt_now (i:=j) ⟨h.1.pull _,h.2.map f.ref.map⟩
  refine ⟨k,g,fun _ a => ⟨a.receipt r, ?_⟩⟩
  change r.ideal.pull a.ref.sp = _
  rw [u]; rfl

end Battalion
end OAI.NumberTheory.Langlands.LatticeModifications.Wall.Counter
