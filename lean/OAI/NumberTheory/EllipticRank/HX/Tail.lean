module
public import OAI.NumberTheory.EllipticRank.HX.Splice
public import OAI.NumberTheory.RankCircuits.NSA.IPredTelescope

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.inferInstanceAs.wrap.reuseSubInstances false

namespace OAI.NumberTheory.RankCircuits.HX

open NSA
set_option synthInstance.maxSize 4096

variable {G : Scale} {kx : Sig G} {C : HX G kx} {s : Obs G} {I J K : NSA.Obj.{0}}

open IPred

def before₀ (ι : Type) (i : ι) (j : ι) : Prop :=
  letI : LinearOrder ι := WellOrderingRel.isWellOrder.linearOrder
  j < i

/-- Strict initial segment in a fixed internal linear order. -/
@[internal] def before (i : I) : IPred I := ★(before₀ I i)

@[simp] theorem not_before (i : I) : i ∉ before i := by
  standardize
  let : LinearOrder I := WellOrderingRel.isWellOrder.linearOrder
  unfold before₀
  exact lt_irrefl _

variable [G.Small I]

theorem sum_before (f : IPred I → G.R) (hf : Legal f := by legal) :
    Scale.sum (fun i => f (before i) - f (plus i (before i))) =
      f emptyP - f fullP := by
  have t := sum_chain before not_before
    (by
      standardize
      let : LinearOrder I := WellOrderingRel.isWellOrder.linearOrder
      unfold before₀
      exact fun _ _ _ => lt_trans)
    (by
      standardize
      let : LinearOrder I := WellOrderingRel.isWellOrder.linearOrder
      unfold before₀
      exact fun _ _ a b => le_antisymm (le_of_not_gt b) (le_of_not_gt a))
    (fun p => -f p)
  simpa only [neg_sub_neg] using t

namespace Obj.Sub

variable {A : I → C.Obj} (T : (Πₕ i, A i).Sub)

open Classical in
/-- Inside a product, the part of `T` vanishing on `p` (legal product, top precision). -/
def tail (p : IPred I) := T ⊓ pi (fun i => if i ∈ p then ⊥ else ⊤)

/-- Possible leading slot at `i` when all preceding slots are zero
  (legal product, top precision). -/
def fragment (i : I) : (A i).Sub :=
  (Hom.eval _ i).image (T.tail (before i))

@[legal] theorem legal_tail : Legal (@tail G kx C) := by unfold tail; legal
@[legal] theorem legal_fragment : Legal (@fragment G kx C) := by unfold fragment; legal

theorem tail_fullP : T.tail fullP = ⊥ := by simp [tail]
theorem tail_emptyP (hA : Legal A := by legal) : T.tail emptyP = T := by
  simp [tail,pi_top hA]

theorem tail_le (p : IPred I) : T.tail p ≤ T := inf_le_left

theorem fragment_mono {T W : (Πₕ i, A i).Sub} (h : T ≤ W) (i : I) :
    T.fragment i ≤ W.fragment i :=
  (Hom.eval _ i).image_mono (inf_le_inf h le_rfl)

theorem mem_tail {p : IPred I} {x : (Πₕ i, A i).El ⊤} (hA : Legal A := by legal) :
    x ∈ₕ T.tail p ↔ x ∈ₕ T ∧ ∀ i ∈ p, x.eval i = 0 := by
  simp (disch := licit) [tail]
  congr! with i
  split <;> simp [*]

theorem tail_plus (i : I) (p : IPred I) (hA : Legal A := by legal) :
    T.tail (plus i p) = T.tail p ⊓ (Hom.eval _ i).ker := by
  ext
  simp (disch := licit) [mem_tail,or_imp,forall_and]
  tauto

theorem inject_tail_pi (U : ∀ i, (A i).Sub) (i : I)
    (hA : Legal A := by legal) (hU : Legal U := by legal) :
    (Hom.single A i).image (U i) ≤ (pi U).tail (before i) := by
  rw [Hom.image_le_iff]
  intro x hx
  exact (mem_tail ..).mpr ⟨(Hom.single_mem_pi ..).mpr hx,
    fun j hj => Hom.eval_single_of_ne (by rintro rfl; simp at hj)⟩

theorem fragment_pi (U : ∀ i, (A i).Sub) (i : I)
    (hA : Legal A := by legal) (hU : Legal U := by legal) :
    (pi U).fragment i = U i := by
  apply le_antisymm
  · exact le_trans ((Hom.eval _ i).image_mono (tail_le ..)) (Hom.image_eval_pi ..).le
  · have h := (Hom.eval _ i).image_mono (inject_tail_pi U i)
    have e : (Hom.eval A i).comp (Hom.single A i) = Hom.id _ := by
      ext; simp (disch := licit)
    rwa [←Hom.image_comp,e,Hom.id_image] at h
