module
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.WX.Services
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.WX.Invoice.Bill
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.WX.TaggedMap
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.TxnG

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.WX.FiRear
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Ample
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.WX.Step.StepPeer

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.WX

open P2 SharedCat _root_.CategoryTheory CategoryTheory Log

variable {C : Context}

variable {W : WX C} {ps : List (Cut W.T)} {V : Primary} {x y : W.I} {c d : ℝ}

namespace Invoice
variable (j : W.Invoice ps V x y c d) (r : W.Rear)

variable {U : WX C} (s : W.Step U) {qs : List (Cut U.T)} (p : (ps.map s.tm.cut).Perm qs)
variable (l : U.b.Light) (f : U.Forest true qs)

def step (p : (ps.map s.tm.cut).Perm qs) (l : U.b.Light) (f : U.Forest true qs) :
    U.Invoice qs V (s.e x) (s.e y) c d :=
  { j with
    fromTag := j.fromTag.step s p.subset l f
    toTag := j.toTag.step s p.subset l f
    distinct := s.e.injective.ne j.distinct
    binds := by
      obtain ⟨a,b,ac,bd,m,n,h,k,t⟩ := j.binds
      exact ⟨a,b,ac,bd,m,n,s.vis_becomes p.subset l h,s.vis_becomes p.subset l k,t⟩ }


private theorem cancelMove {I J : Type*} [Finite I] [LinearOrder I] [Finite J] [LinearOrder J]
    {T : Type*} [AddCommGroup T] [Preorder T] [IsOrderedAddMonoid T]
    {V : Type*} [AddCommGroup V] [Preorder V] [IsOrderedAddMonoid V]
    {C D : Type*} [Category* C] [Category* D] [Abelian C] [Abelian D]
    {F : C ⥤ D} {τ : TMap T V}
    {X Y Z : Sh I T C} {x y z : Sh J V D}
    {S : Txn F τ X x} {R : Txn F τ Y y} {P : Txn F τ Z z}
    {d e} {f : Sat Y Z d} {g : Sat y z e}
    {a : X ⟶ Y} {b : x ⟶ y}
    (hf : f.IsInvertible) (h : R.Rel P f g) (k : S.Rel P (f.prepend a) (g.prepend b)) :
    S.NatRel R a b := by
  intro t
  have m : IsIso ((R.app t).hom ≫ g.Γ.app _ _ (h.fee (le_refl (t+d)))) := by
    rw [← h.comm _ _ le_rfl]
    have : IsIso (f.Γ.app t _ le_rfl) := (hf.map (sections _ _)).app₀ t
    infer_instance
  have u := k.comm t _ le_rfl
  rw [Sat.Γ_prepend,Sat.prepend_app,Sat.Γ_prepend,Sat.prepend_app,
    F.map_comp,Category.assoc,h.comm] at u
  have : IsIso (g.Γ.app _ _ (h.fee (le_refl (t+d)))) := IsIso.of_isIso_comp_left (R.app t).hom _
  rwa [← cancel_mono (g.Γ.app _ _ (h.fee (le_refl (t+d)))), Category.assoc,Category.assoc]

lemma works_op : W.station.Works j.gate j.fee (j.op r) :=
  r.works (Station.Transport.tranSign (.plus V) y x (fun _ => j.top) (fun _ => c) j.seam true
    _ j.wf (fun _ => j.forward) (fun _ => j.pays) (W.voice_ok V y j.top j.toTag.light)
      (W.voice_ok V x c j.fromTag.light))

lemma works_raise : W.station.Works j.gate 0 (j.raise r) :=
  (r.ascend_works y V j.toTag.light j.le_top).of_glob j.wf

private lemma matches_op :
    s.Matches j.cuts (j.step s p l f).cuts (j.op r) ((j.step s p l f).op (s.rear r)) := by
  refine .of_works (j.works_op r) ((j.step s p l f).works_op _) (fun _ => rfl) ?_
  obtain ⟨_ | _,_⟩ := r <;> intros <;> rfl

private lemma cuts_step : (j.cuts.map s.tm.cut).Perm (j.step s p l f).cuts := by
  rw [j.cuts_eq,(j.step s p l f).cuts_eq]
  simp only [List.map_cons,List.map_nil,Step.tm_edgeCut]
  exact .refl _

private lemma fee_step : s.tm.lin j.fee = (j.step s p l f).fee := by
  rw [fee,s.tm_unary]; rfl


private lemma matches_raise :
    s.Matches j.cuts (j.step s p l f).cuts (j.raise r) ((j.step s p l f).raise (s.rear r)) := by
  refine .of_works (j.works_raise r) ((j.step s p l f).works_raise _) (fun _ => rfl) ?_
  obtain ⟨_ | _,_⟩ := r <;> intros <;> rfl


theorem step_move_rear :
    (s.slotTxnG (j.fromTag.blank (r.voice_ok V x c j.fromTag.light))
      ((j.step s p l f).fromTag.blank ((s.rear r).voice_ok V (s.e x) c l)) ⟨s.rear_voice r,p⟩).NatRel
    (s.slotTxnG (j.toTag.blank (r.voice_ok V y d j.toTag.light))
      ((j.step s p l f).toTag.blank ((s.rear r).voice_ok V (s.e y) d l)) ⟨s.rear_voice r,p⟩)
    (j.move r) ((j.step s p l f).move (s.rear r)) := by
  let k := j.step s p l f
  let R := s.rear r
  let P := s.slotTxnG (j.toTag.blank (r.voice_ok V y j.top j.toTag.light))
    (k.toTag.blank (R.voice_ok V (s.e y) k.top l)) ⟨s.rear_voice r,p⟩
  refine cancelMove (P := P) (j.invertible_total r j.bound)
    (g := k.total R k.bound) ?_ ?_
  · have h := (j.matches_raise r s p l f).rel_evalG (.rat _)
      (j.works_raise _).has (k.works_raise _).has
      ⟨s.rear_voice r,j.cuts_step s p l f⟩ ⟨s.rear_voice r,j.cuts_step s p l f⟩ (by simp)
    exact s.rel_descend (h.relax j.nonneg k.nonneg
      (Txn.fee_iff.mpr (j.fee_step s p l f).ge)) _ _ _ _ _ _ _ _ _ _
  · rw [paid,k.paid]
    exact s.rel_descend ((j.matches_op r s p l f).rel_evalG (.rat _)
      (j.works_op _).has (k.works_op _).has
      ⟨s.rear_voice r,j.cuts_step s p l f⟩ ⟨s.rear_voice r,j.cuts_step s p l f⟩
      (j.fee_step s p l f).ge) _ _ _ _ _ _ _ _ _ _

theorem step_move :
    (s.slotTxnG (j.fromTag.blank (W.voice_ok V x c j.fromTag.light))
      ((j.step s p l f).fromTag.blank (U.voice_ok V (s.e x) c l)) ⟨rfl,p⟩).NatRel
    (s.slotTxnG (j.toTag.blank (W.voice_ok V y d j.toTag.light))
      ((j.step s p l f).toTag.blank (U.voice_ok V (s.e y) d l)) ⟨rfl,p⟩)
    (j.move .solo) ((j.step s p l f).move .solo) := by
  exact j.step_move_rear .solo s p l f

end Invoice
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.WX
