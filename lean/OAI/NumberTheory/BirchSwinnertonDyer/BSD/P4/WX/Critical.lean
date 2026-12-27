module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.WX.Quiet
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Critical

/-!
Critical leaves at boxes.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.WX

open _root_.CategoryTheory CategoryTheory Limits P2 SharedCat LegTwist

variable {C : Context} {W : WX C}

/-- Uncut critical-leaf acyclicity. The incident seams must be null
except edges into a smaller set. -/
lemma critical {w} (hw : W.Valid w) (g : Glass C.R) {d : W.T} {U V : Set W.I}
    (disj : Disjoint U V) (card : V.ncard < U.ncard)
    (lo : ∀ i ∈ U, d.twist.width i ≤ -(W.margins hw d.leg i))
    (hi : ∀ i ∈ U, W.margins hw d.leg i ≤ d.twist.width i)
    (seam : ∀ i ∈ U, ∀ j ∉ V, d.twist.seam i j ∈ nulls W.S) :
    ((RΓ (W.XG g w)).obj d).Acyclic :=
  have f := W.frameG g hw d.leg
  f.toInertia.critical f.cr disj card lo hi seam

namespace Box

/-- A critical leaf away from cuts. -/
structure CriticalAt (x : W.Box) (V : Set W.I) (i : W.I) : Prop where
  away : Away x.ps i
  width : x.d.twist.width i = 0
  leg : x.d.leg i = 0
  margin (a) : (x.w a).margin C.model.cost i = 0
  seam : ∀ j ∉ V, x.d.twist.seam i j ∈ nulls W.S

/-- More critical leaves than remaining neighbors. -/
structure Critical (x : W.Box) (U V : Set W.I) : Prop where
  disj : Disjoint U V
  card : V.ncard < U.ncard
  crit : ∀ i ∈ U, CriticalAt x V i

variable {x : W.Box} {U V : Set W.I} {i j : W.I}

lemma Critical.one (h : x.CriticalAt ∅ i) : x.Critical {i} ∅ :=
  ⟨by simp,by simp,by simpa⟩

lemma Critical.two {r} (m : i ≠ r) (n : j ≠ r) (l : i ≠ j)
    (h : x.CriticalAt {r} i) (k : x.CriticalAt {r} j) :
    x.Critical {i,j} {r} :=
  ⟨by simp [m.symm,n.symm],by simp [Set.ncard_insert_of_notMem,l],by simpa [h]⟩

lemma CriticalAt.corners (h : x.CriticalAt V i) (hw : W.Valid x.w) :
    Corners x.ps x.d (fun d => d.twist.width i = 0 ∧ W.margins hw d.leg i = 0 ∧
      ∀ j ∉ V, d.twist.seam i j ∈ nulls W.S) := by
  refine (h.away.corners _).mono fun d m =>
    ⟨m.2.2.2.trans h.width,?_,fun j a => m.2.1 j ▸ h.seam j a⟩
  ext
  simp [margins,m.2.2.1,h.leg,h.margin]

lemma Critical.corners (h : x.Critical U V) (hw : W.Valid x.w) (g : Glass C.R) :
    Corners x.ps x.d (fun d => ((RΓ (W.XG g x.w)).obj d).Acyclic) := by
  intro qs t
  have m := fun i a => (h.crit i a).corners hw qs t
  exact critical hw g h.disj h.card
    (fun i a => by rw [(m i a).1,(m i a).2.1,neg_zero])
    (fun i a => by rw [(m i a).1,(m i a).2.1])
    (fun i a => (m i a).2.2)

lemma Critical.acyclic (h : x.Critical U V) (hw : W.Valid x.w) (g : Glass C.R) :
    ((KSlot (RΓ (W.XG g x.w)) x.ps).obj x.d).Acyclic :=
  KSlot.acyclicCorners (h.corners hw g)

lemma Critical.soundG (h : x.Critical U V) {g} (b : x.BlankG g) :
    x.SoundG g :=
  ⟨b,b.regular.concentrated_iff.mpr
    ((CochainComplex.isLE_iff ..).mpr (fun i _ => h.acyclic b.valid g i))⟩

lemma Critical.isZero (h : x.Critical U V) {g} (b : x.BlankG g) :
    IsZero (x.secG g) :=
  b.regular.Γ_zero
    ((CochainComplex.isGE_iff ..).mpr (fun i _ => h.acyclic b.valid g i)) zero_lt_one

end Box

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.WX
