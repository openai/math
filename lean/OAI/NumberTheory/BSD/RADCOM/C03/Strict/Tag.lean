module
public import OAI.NumberTheory.BSD.RADCOM.C03.Strict.Draft
public import OAI.NumberTheory.BSD.RADCOM.Cat.Maps.Tensor

/-!
# Strictification: new tags

Just tag by generic relabeling, including tagging the roof domain.
To check apartness use comparison, reducing the nonbundle case to
the bundle case via the roof.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.Coh.SF
open Sheet Sheet.Ob Sheet.Arr

namespace Draft
variable {W : Coh} {D : Sheet} [D.Tensor] (R : Draft W D)

variable [Std W]

/-- Choose entering arrows. Roof law phrased against any choice
entering at the roof domain (these choices are unique there). -/
theorem exists_entry (X : D.Ob) (r : ℝ) :
    ∃ f : D.Arr, f.src = X ∧ f.Iso ∧
      R.eta.arr f = (R.eta.ob X).enter r ∧
      ∀ g : D.Arr, g.src = (R.roof X).src → g.Iso →
        R.eta.arr g = (R.eta.ob (R.roof X).src).enter r →
        (R.roof f.tgt).src = g.tgt ∧ R.roof f.tgt ⊚ g = f ⊚ R.roof X := by
  obtain ⟨k,t,i,e⟩ := R.rename_iso (X := (R.roof X).src) (by wt)
    (iso_enter (R.eta.ob (R.roof X).src) r)
  obtain ⟨f,s,j,v,q⟩ := R.rename (p := R.roof X ⊚ k.inv) (by wt)
    (by
      rw [src_comp, src_inv]
      exact (R.good_iso (by wt) i).mp (R.roof_good X))
    (iso_enter (R.eta.ob X) r) (by wt)
  rw [tgt_comp,R.roof_tgt] at s q
  refine ⟨f,s,j,v, fun g sg ig vg => ?_⟩

  by_cases b : R.Good X
  · rw [R.roof_id b,src_id] at sg vg
    have : f = g := R.good_unique (by wt) j ig (v.trans vg.symm) (by rwa [s])
    subst g
    rwₒ [R.roof_id b,R.roof_id ((R.good_iso (by wt) j).mp b),src_id,id_comp,comp_id]
    exact ⟨rfl,rfl⟩
  · have : g = k := R.good_unique (by wt) ig i (vg.trans e.symm)
      (by rw [sg]; exact R.roof_good X)
    rwₒ [this,← q b,src_comp,src_comp,src_inv,comp_assoc,comp_assoc,i.inv_comp,comp_id]
    exact ⟨rfl,rfl⟩

def entry (X : D.Ob) (r : ℝ) : D.Arr := (R.exists_entry X r).choose

variable (X Y : D.Ob)

theorem eta_entry (r : ℝ) :
    R.eta.arr (R.entry X r) = (R.eta.ob X).enter r :=
  (R.exists_entry X r).choose_spec.2.2.1

theorem eta_tgt_entry (r : ℝ) :
    R.eta.ob (R.entry X r).tgt = (R.eta.ob X).tag r := by
  rw [← Map.tgt_arr,R.eta_entry,tgt_enter]

theorem roof_entry (r : ℝ) :
    (R.roof (R.entry X r).tgt).src = (R.entry (R.roof X).src r).tgt ∧
    R.roof (R.entry X r).tgt ⊚ R.entry (R.roof X).src r = R.entry X r ⊚ R.roof X := by
  have h := (R.exists_entry (R.roof X).src r).choose_spec
  exact (R.exists_entry X r).choose_spec.2.2.2 _ h.1 h.2.1 h.2.2.1


omit [Std W] in
theorem apart_aux (h : (R.eta.ob X).Apart (R.eta.ob Y))
    (q : ¬R.Good (X * Y) → X.swap Y ⊚ R.roof (X * Y) = R.roof (Y * X)) :
    X.Apart Y := by
  rw [Apart, ← src_swap]
  apply R.compare (by wt)
  · rwₒ [Map.arr_swap,h.swap,src_swap,Map.ob_mul]
  · rw [src_swap,tgt_swap]
    exact q

theorem apart (h : (R.eta.ob X).Apart (R.eta.ob Y))
    (k : (R.eta.ob (R.roof X).src).Apart (R.eta.ob (R.roof Y).src)) :
    X.Apart Y := by
  apply R.apart_aux X Y h
  intro nb
  have nb' := (R.good_iso (swap_on ..) (iso_swap ..)).not.mp nb
  have a := R.apart_aux _ _ k (fun n =>
    (n (R.good_mul (R.roof_good X) (R.roof_good Y))).elim)
  rwₒ [R.roof_mul nb,R.roof_mul nb', swap_nat_of_tgt,a.swap,a.eq,comp_id]

@[instance_reducible] def tag : D.Tag where
  tagged X r := (R.entry X r).tgt
  enter := R.entry
  enter_on X r := ⟨(R.exists_entry X r).choose_spec.1,rfl⟩
  enter_iso X r := (R.exists_entry X r).choose_spec.2.1
  apart X Y r s h := by
    apply R.apart
    · rw [eta_tgt_entry,eta_tgt_entry]
      exact tag_apart _ _ h
    · rw [(R.roof_entry ..).1,(R.roof_entry ..).1,eta_tgt_entry,eta_tgt_entry]
      exact tag_apart _ _ h


theorem strictTag : let := R.tag; R.eta.StrictTag := by
  let := R.tag
  exact ⟨fun X r _ => R.eta_entry X r⟩

end Draft
end OAI.NumberTheory.BSD.RADCOM.Coh.SF
