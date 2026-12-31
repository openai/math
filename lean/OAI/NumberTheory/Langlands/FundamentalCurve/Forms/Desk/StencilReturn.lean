module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Forms.StencilSeat
import OAI.NumberTheory.Langlands.FundamentalCurve.CrossMap
import OAI.NumberTheory.Langlands.FundamentalCurve.Shadow.Stage.FoldBasic

/-!
# Return to the chart

A stencil representing an invariant orbit column at a state can be
reconstituted back on the chart with the same profile.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Forms.Desk

open CategoryTheory Shadow Filter Cardinal Via Stencil

variable {k : Type} [Field k] (X : Desk k)

@[implicit_reducible] def cutView (A : X.B.State) (s : Set X.pool.I) : Oculus (X.state A) where
  A := X.state (A.cut s)
  f := CommAlgCat.ofHom (Stage.State.inclusion (A.cut_le s))
  inj := fun _ _ h => Subtype.ext (congrArg (fun x : A.R => x.val) h)

lemma exists_cutView {A : X.B.State} {P : Oculus (X.state A) → Prop}
    (h : ∀ᶠ v in views (X.state A), P v) :
    ∃ s : Set X.pool.I, #s ≤ 𝔠 ∧ P (X.cutView A s) := by
  obtain ⟨t,ht,H⟩ := Oculus.event_iff.mp h
  choose g hg using fun x : t => A.cover x.val
  refine ⟨⋃ x, (g x : Set X.pool.I), (mk_iUnion_le _).trans
    ((mul_le_mul' ht (ciSup_le' (fun _ => mk_le_aleph0.trans aleph0_le_continuum))).trans
      (by simp)), H _ ?_⟩
  intro x hx
  exact ⟨⟨x.val, A.mem_cut x.property ⟨_,Set.subset_iUnion (fun i => (g i : Set X.pool.I)) ⟨x,hx⟩, hg ⟨x,hx⟩⟩⟩,rfl⟩

variable {X} [Points k] [X.Geared] [Points.HeightAPI k] [HaveOmega k]
variable {ι : Type} [Fintype ι] [DecidableEq ι] {n m : ℕ}
variable {z : Col ι X.d.O} {ε : ℝ} {P : (ℕ → ℝ) → Prop} {A : X.B.State}

private lemma cut (hz : X.invariant z)
    {s : Set X.pool.I} (hs : #s ≤ 𝔠)
    {p : Stencil (X.decoration (A.cut s)) ι n m}
    (hp : p.Show (X.placed (A.cut s) z))
    (h : p.Profile (X.see (A.cut s)) ε P) :
    ∃ q : Stencil X.d ι n m, q.Show z ∧ q.Profile X.probe ε P := by
  obtain ⟨f,_,hf,_,_,r⟩ := X.gear.merges.return_ A s ∅ hs
    (lt_of_le_of_lt (by simp) X.pool.large) (by simp)
  let g : X.state (A.cut s) ⟶ X.R := CommAlgCat.ofHom r.map
  have e : X.put (A.cut s) ≫ g = X.fold f := rfl
  have ok : (X.decoration (A.cut s)).Hom X.d g := Deco.hom_of_push (by
    rw [decoration,Deco.push_push,e,X.fold_backward])
  refine ⟨_, (hp.map ok).change ?_,h.push ok (roll_of_through
    (X.gear.rational_see _) X.rat (X.through_fold hf) (fun _ => rfl))⟩
  rw [placed,cols_two]
  exact hz.fixed _ (X.matched_fold f)

variable [Points.AccessAPI k] [HaveComponent k]

private lemma closed (hz : X.invariant z) (hc : FppfClosed (X.state A))
    {p : Stencil (X.decoration A) ι n m} (hp : p.Show (X.placed A z))
    (h : p.Profile (X.see A) ε P) :
    ∃ q : Stencil X.d ι n m, q.Show z ∧ q.Profile X.probe ε P := by
  obtain ⟨_,approved,_⟩ := X.gear.marked.clocks
  let r : Rooted (X.decoration A) := ⟨hc,_,X.d,⟨_,approved⟩,X.put A,rfl⟩
  obtain ⟨s,hs,H⟩ := X.exists_cutView (Rooted.sees_stencil (r := r) (z := z) hp)
  let w : r.Lift (X.cutView A s) := ⟨X.put (A.cut s),rfl,X.decoration (A.cut s),rfl⟩
  obtain ⟨q,rfl,hq⟩ := H w
  exact cut hz hs hq (h.reflect w.hom (roll_of_through (X.gear.rational_see _)
    (X.gear.rational_see _) X.through_id (fun _ => rfl)) (fun _ => id) (X.cutView A s).inj)

lemma return_chart (hz : X.invariant z)
    {p : Stencil (X.decoration A) ι n m} (hp : p.Show (X.placed A z))
    (h : p.Profile (X.see A) ε P) :
    ∃ q : Stencil X.d ι n m, q.Show z ∧ q.Profile X.probe ε P := by
  obtain ⟨i,B,j,hc⟩ := X.gear.close A
  let f : X.state A ⟶ X.state B := CommAlgCat.ofHom j.map
  have hm : X.Matched (X.put A ≫ f) (X.put B) :=
    ⟨1,i,by rw [show X.row 1 = 𝟙 X.R from CommAlgCat.hom_ext
      (AlgHom.ext X.B.rowMap_one),Category.id_comp]; rfl⟩
  exact closed hz hc ((hp.map (place_ok hm)).change (hz.placed hm))
    (h.push _ (roll_of_through (X.gear.rational_see _) (X.gear.rational_see _)
      (X.s.through_move (X.B.rowMove i)) (fun _ => rfl)))

end OAI.NumberTheory.Langlands.FundamentalCurve.Forms.Desk
