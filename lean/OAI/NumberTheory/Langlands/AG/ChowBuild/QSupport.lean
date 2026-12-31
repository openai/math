module

public import OAI.NumberTheory.Langlands.AG.ChowBuild.QCompat
public import OAI.NumberTheory.Langlands.AG.ChowBuild.Closed
public import OAI.NumberTheory.Langlands.AG.SupCarries
public import OAI.NumberTheory.Langlands.AG.ClosedReduced
public import OAI.NumberTheory.Langlands.AG.Finite

/-!
# Supported charge on QP schemes
-/

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Limits

namespace OAI.NumberTheory.Langlands.AG

open Space
variable {k : Type} [Field k]
variable {X Y Z T : Space k}

namespace ChowBuild

lemma Holds.red [ChowField k] [RedAPI k] [QP X] {s : Set X.Pt} (hs : IsClosed s) :
    Holds (X.red s).ι s :=
  ⟨RedAPI.closed hs,range_red _,(RedAPI.closed hs).finiteMap.proper⟩

variable [ChowBM k] [Biv (Space k)]
variable {s t : Set X.Pt} {i : Y ⟶ X}

omit [Biv (Space k)] in
lemma Holds.carries [CarrierAPI k] (hi : Holds i s) : Carries i s :=
  hi.range ▸ hi.immersion.carries

def schUnit [BMLaws (Space k)] (X : Space k) : SupOp (X := X) Set.univ :=
  (Carries.id X).send (Op.unit X)

variable (k) [BMLaws (Space k)] in
class QSupport where
  cls {X : Space k} [QP X] {s : Set X.Pt} (hs : IsClosed s) :
    WK s →ₗ[ℚ] SupOp s
  base {X T : Space k} [QP X] [QP T] (f : T ⟶ X) {s t}
      (hs : IsClosed s) (ht : IsClosed t) (e : ptMap f ⁻¹' s = t) (x) :
    SupOp.pull f e (cls hs x) = cls ht (WK.pull f e.subset x)
  enlarge {X : Space k} [QP X] {s t : Set X.Pt}
      (hs : IsClosed s) (ht : IsClosed t) (h : s ⊆ t) (x) :
    cls ht (WK.enlarge h x) = SupOp.enlarge h (cls hs x)
  mult {X : Space k} [QP X] {s t : Set X.Pt}
      (hs : IsClosed s) (ht : IsClosed t) (x) (y) :
    cls (hs.inter ht) (WK.mul .rfl x y) = SupOp.mult .rfl (cls hs x) (cls ht y)
  unit (X : Space k) [QP X] :
    cls isClosed_univ 1 = schUnit X

variable [ChowField k] [BMLibrary k]

variable (k) [QSupport k] in
class QBears : Prop where
  holds {X Y : Space k} [QP X] [QP Y] {s} {i : Y ⟶ X}
    (hi : Holds i s) (x) : QSupport.cls hi.closed x = hi.carries.send (qCharge i s x)

variable [QP X] [QP Y] [QP T]
variable [Refinement k] [QOps k] [RedAPI k]

private def cl (hs : IsClosed s) : WK s →ₗ[ℚ] SupOp s := by
  have := RedAPI.qp hs
  exact (Holds.red hs).carries.send.comp (Holds.red hs).qChargeₗ

private lemma cl_apply (hs : IsClosed s) (x) :
    letI := RedAPI.qp hs
    cl hs x = (Holds.red hs).carries.send (qCharge (X.red s).ι s x) := rfl

variable [GPushAPI k] [CapAPI k]

private lemma Holds.cl_enlarge (hi : Holds i t) (hs : IsClosed s) (h : s ⊆ t) (x) :
    hi.carries.send (qCharge i t (WK.enlarge h x)) = SupOp.enlarge h (cl hs x) := by
  obtain ⟨f,e⟩ := hi.immersion.exists_lift (reduced_red s) (X.red s).ι (by rw [range_red,hi.range]; exact h)
  have := RedAPI.qp hs
  have hj := Holds.red hs
  have hf : Proper f := Proper.of_comp (by rw [e]; exact hj.proper) hi.proper.separated
  rw [← hj.qCharge_post hi hf e, hj.carries.send_post hi.carries h,cl_apply]

private lemma Holds.cl_eq (hi : Holds i s) (x) :
    cl hi.closed x = hi.carries.send (qCharge i s x) := by
  have a : WK.enlarge .rfl x = x := by
    induction x using WK.inductionOn <;> simp [*]
  have b : SupOp.enlarge .rfl (cl hi.closed x) = cl hi.closed x :=
    (cl hi.closed x).post_id (Carries.of_closed hi.closed).rep
  rw [← b,← hi.cl_enlarge,a]

private lemma cl_base (f : T ⟶ X) {t} (hs : IsClosed s) (ht : IsClosed t)
    (e : ptMap f ⁻¹' s = t) (x) :
    SupOp.pull f e (cl hs x) = cl ht (WK.pull f e.subset x) := by
  subst t
  have := RedAPI.qp hs
  have hi := Holds.red hs
  obtain ⟨_,_,_,sq⟩ := obtain_pb (X.red s).ι f
  have := Refinement.pullback sq
  have hj := hi.base sq
  rw [hi.cl_eq,hj.cl_eq,← hi.carries.send_base sq rfl hj.carries,hi.qCharge_base sq rfl]

variable [CapProjectionAPI k]

private lemma Holds.cl_mult (hi : Holds i s) (ht : IsClosed t) (x) (y) :
    cl (hi.closed.inter ht) (WK.mul .rfl x y) =
    SupOp.mult .rfl (cl hi.closed x) (cl ht y) := by
  have ht' := ht.preimage (continuous_ptMap i)
  have := RedAPI.qp ht'
  have hj := Holds.red ht'
  have hl := hi.comp hj
  have e := cl_base i ht ht' rfl y
  rw [hl.cl_eq,hi.cl_eq,hi.qCharge_mul hj rfl]
  exact hi.carries.send_mult ht hj.carries rfl hl.carries _ _ _ (e.trans (hj.cl_eq _))

theorem qSupport : ∃ _support : QSupport k, QBears k := by
  let : QSupport k :=
    { cls := cl
      base := fun f _ _ hs ht => cl_base f hs ht
      enlarge := by
        intro _ _ _ _ hs ht h x
        have := RedAPI.qp ht
        exact (Holds.red ht).cl_enlarge hs h x
      mult := by
        intro _ _ _ _ hs ht x y
        have := RedAPI.qp hs
        exact (Holds.red hs).cl_mult ht x y
      unit := by
        intro X _
        rw [(Holds.id X).cl_eq,qCharge_one]
        rfl }
  exact ⟨inferInstance,⟨fun hi x => hi.cl_eq x⟩⟩

end ChowBuild
end OAI.NumberTheory.Langlands.AG
