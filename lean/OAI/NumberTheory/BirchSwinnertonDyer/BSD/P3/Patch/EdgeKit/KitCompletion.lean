module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Patch.Kit

/-!
# Edge completion action

Given an `EdgeKit`, any slot on which `cy` is topologically nilpotent
with respect to the `cx` topology has induced `EdgeOps` on its `cx`
completion. In particular this applies to the slot by just a compact seam.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Patch
open Space _root_.MeasureTheory MeasureTheory BSD.Common.Hodge BSD.SharedCat Filter
open scoped BSD.SharedCat.Cut

universe u v
variable {p : Nat.Primes} {n : ℕ} {C : Type} [Preorder C]
  {T : Type} [AddCommGroup T] [Preorder T] [IsOrderedAddMonoid T]

namespace EdgeKit

variable {X Y Z : Space.{u} C T} {cx cy : Cut T}
  {ax : WAct X cx (PhInt p n)} {ay : WAct X cy (PhInt p n)}
  {wx wy : NNReal → Cut T} {edge : Cut P2.Seam → Cut T}
  (K : EdgeKit edge wx wy ax ay)
  {f : Map X Y} {ps : List (Cut T)}
  (hf : IsSlot ps f) (hc : Y.Cofinal cx cy)
  {s t : Set (PhasePair p)} {h k : EdgeProfile p}

namespace Aux

abbrev lev (m : ℕ) :=
  K.atSlot ((Y.isSlot_π _).comp hf) (Y.isNil_slot cx m) (hc m)

lemma mono {i j : ℕ} (le : i ≤ j) :
    (lev K hf hc j).Respects (lev K hf hc i) (Y.res (.nsmul cx le)) :=
  K.respects _ _ _ _ _ _ _ (fun v ↦ Y.res_π _ (f v))

def proj (s : Set (PhasePair p)) : Y.WOp cx :=
  opMk (fun i ↦ (lev K hf hc i).proj s)
    (fun _ _ le ↦ (mono K hf hc le).proj s)

@[simp] lemma ev_proj (i) (s) :
    Y.opEv cx i (proj K hf hc s) = (lev K hf hc i).proj s :=
  opEv_opMk ..

lemma el (hs : Eligible edge (Y.compAt cx) h s) (i : ℕ) :
    Eligible edge (Y.slot [i • cx]) h s :=
  hs.surj _ (Y.surjective_ev cx i)

def act (hs : Eligible edge (Y.compAt cx) h s) (a : h.R) : Y.WOp cx :=
  opMk (fun i ↦ (lev K hf hc i).act (el hs i) a)
    (fun _ _ le ↦ (mono K hf hc le).act _ _ a)

@[simp] lemma ev_act (i) (hs : Eligible edge (Y.compAt cx) h s) (a : h.R) :
    Y.opEv cx i (act K hf hc hs a) = (lev K hf hc i).act (el hs i) a :=
  opEv_opMk ..

lemma evx (i) (b) :
    Y.opEv cx i ((ax.restrict hf).act b) =
      ax.atSlot ((Y.isSlot_π _).comp hf) (Y.complete_slot cx i) b := by
  rw [← WAct.atSlot_restrict _ hf (Y.isSlot_π _), WAct.atSlot_π]
  rfl

lemma evy (i) (b) :
    Y.opEv cx i (((ay.restrict hf).change hc).act b) =
      ay.atSlot ((Y.isSlot_π _).comp hf) (hc i).complete b := by
  rw [WAct.change_act,Cofinal.opEv_op,← WAct.atSlot_restrict _ hf (Y.isSlot_π _)]
  rfl

def events : Events (PhasePair p) (Y.WOp cx) where
  toFun := proj K hf hc
  not_measurable' h := opEv_ext (by simp [h])
  univ' := opEv_ext (by simp)
  compl' h := opEv_ext (by simp [Events.compl _ h])
  inter' h l := opEv_ext (by simp [Events.inter _ h l])

def action (hs : Eligible edge (Y.compAt cx) h s) : h.R →ₙ+* Y.WOp cx where
  toFun := act K hf hc hs
  map_zero' := opEv_ext (by simp)
  map_add' _ _ := opEv_ext (by simp)
  map_mul' _ _ := opEv_ext (by simp)

lemma ev_events (i) (s) :
    Y.opEv cx i (events K hf hc s) = (lev K hf hc i).proj s :=
  ev_proj ..

lemma ev_action (i) (hs : Eligible edge (Y.compAt cx) h s) (a : h.R) :
    Y.opEv cx i (action K hf hc hs a) = (lev K hf hc i).act (el hs i) a :=
  ev_act K hf hc i hs a

end Aux

open Aux in
/-- Operations on a slot completion when `cy` is topologically
nilpotent with respect to `cx`. -/
def completion :
    EdgeOps edge (ax.restrict hf).act ((ay.restrict hf).change hc).act where
  proj := events K hf hc
  proj_ae ms mt ae := opEv_ext fun i ↦ by
    rw [ev_events,ev_events]
    exact EdgeOps.proj_ae _ ms mt ae
  proj_degree s := degree_op_iff.mpr fun i ↦ by
    rw [ev_events]; exact EdgeOps.proj_degree ..
  proj_x ms := opEv_ext fun i ↦ by
    rw [ev_events,evx]; exact EdgeOps.proj_x _ ms
  proj_y ms := opEv_ext fun i ↦ by
    rw [ev_events,evy]; exact EdgeOps.proj_y _ ms
  commute_proj_x _ _ := opEv_ext fun i ↦ by
    rw [map_mul,map_mul,ev_events,evx]; exact EdgeOps.commute_proj_x ..
  commute_proj_y _ _ := opEv_ext fun i ↦ by
    rw [map_mul,map_mul,ev_events,evy]; exact EdgeOps.commute_proj_y ..
  act := action K hf hc
  act_degree _ _ := degree_op_iff.mpr fun i ↦ by
    rw [ev_action]
    exact EdgeOps.act_degree ..
  act_one hs := opEv_ext fun i ↦ by
    rw [ev_action,ev_events]; exact EdgeOps.act_one _ (el hs i)
  act_x hs _ := opEv_ext fun i ↦ by
    rw [map_mul,ev_action,ev_events,evx]; exact EdgeOps.act_x _ (el hs i) _
  act_y hs _ := opEv_ext fun i ↦ by
    rw [map_mul,ev_action,ev_events,evy]; exact EdgeOps.act_y _ (el hs i) _
  commute_proj_act hs _ _ := opEv_ext fun i ↦ by
    rw [map_mul,map_mul,ev_action,ev_events]; exact EdgeOps.commute_proj_act _ (el hs i) _ _
  commute_act_x hs _ _ := opEv_ext fun i ↦ by
    rw [map_mul,map_mul,ev_action,evx]; exact EdgeOps.commute_act_x _ (el hs i) _ _
  commute_act_y hs _ _ := opEv_ext fun i ↦ by
    rw [map_mul,map_mul,ev_action,evy]; exact EdgeOps.commute_act_y _ (el hs i) _ _
  act_res hs ht le sub _ := opEv_ext fun i ↦ by
    rw [ev_action,map_mul,ev_events,ev_action]
    exact EdgeOps.act_res _ (el hs i) (el ht i) le sub _

open Aux in
lemma respects_ev (i) :
    (K.completion hf hc).Respects (K.atSlot ((Y.isSlot_π _).comp hf) (Y.isNil_slot cx i) (hc i))
      (Y.ev cx i) where
  proj s z := by
    rw [← opEv_ev]
    exact congrArg (fun g : Map _ _ ↦ g (Y.ev cx i z)) (ev_events K hf hc i s)
  act hs hs' a z := by
    rw [← opEv_ev]
    exact congrArg (fun g : Map _ _ ↦ g (Y.ev cx i z)) (ev_action K hf hc i hs a)

variable {g : Map X Z} {qs : List (Cut T)} (hg : IsSlot qs g)

open Aux in
lemma respects_out (hx : Z.IsNil cx) (hy : Z.IsNil cy) (r : Map (Y.compAt cx) Z)
    (hr : ∀ v, r (Y.toComp cx (f v)) = g v) :
    (K.completion hf hc).Respects (K.atSlot hg hx hy) r := by
  obtain ⟨i,hi⟩ := show Z.IsNil cx from hx
  have kill : ∀ d ∈ [i • cx], ∀ v, r ((Y.compAt cx).shift d v) = 0 := by
    simpa using (fun v ↦ by rw [r.map_shift _ v,hi]; rfl :
      ∀ v, r ((Y.compAt cx).shift (i • cx) v) = 0)
  let t := (Y.isSlot_ev cx i).desc r kill
  have e (v) : r v = t (Y.ev cx i v) := ((Y.isSlot_ev cx i).desc_apply r kill v).symm
  have H : (lev K hf hc i).Respects (K.atSlot hg hx hy) t :=
    K.respects _ _ _ _ _ _ _ fun v ↦ by simpa [e] using hr v
  constructor
  · intro s z
    rw [e,e,(K.respects_ev hf hc i).proj]
    exact H.proj ..
  · intro h s hs ht a z
    rw [e,e,(K.respects_ev hf hc i).act hs (el hs i)]
    exact H.act (el hs i) ht a _

open Aux in
lemma respects_completion (hd : Z.Cofinal cx cy) (r : Map Y Z) (hr : ∀ v, r (f v) = g v) :
    (K.completion hf hc).Respects (K.completion hg hd) (r.compAt cx) := by
  have t (i : ℕ) : (K.completion hf hc).Respects (lev K hg hd i)
      ((Z.ev cx i).comp (r.compAt cx)) :=
    K.respects_out _ _ _ _ _ _ (by simp [hr])
  constructor
  · intro s v
    refine comp_ext fun i ↦ ?_
    rw [(K.respects_ev hg hd i).proj]
    exact (t i).proj ..
  · intro h s hs ht a v
    refine comp_ext fun i ↦ ?_
    rw [(K.respects_ev hg hd i).act ht (el ht i)]
    exact (t i).act hs (el ht i) a _

end EdgeKit
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Patch
