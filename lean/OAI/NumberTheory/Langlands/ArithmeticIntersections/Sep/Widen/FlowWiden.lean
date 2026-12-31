module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Sep.Widen.FlowLimit
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Sep.Widen.Diag
public import OAI.NumberTheory.Langlands.LMSPull
public import OAI.NumberTheory.Langlands.LMS.Embedding
import OAI.NumberTheory.Langlands.LMS.LimitBasic
import OAI.NumberTheory.Langlands.LMS.PullMore

/-!
# Widening a flow

Strong system limit along evaluation functors. The constant families give
embeddings of the input systems at every step, preserving all price caps.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Sep.Widen
open LMS Filter Topology
set_option autoImplicit false

variable {C : Ac.{0}} [Tensor C] [Rows C]
  {S : Step → LMS C} {T : Step → LMS (W C)} {w : ℝ}
  {u : Ultrafilter ℕ}

@[implicit_reducible] def stage (n : ℕ) (S : Step → LMS C) (i : Step) : LMS (W C) :=
  (S i).pull (ev C n)

private lemma sm (n) (S : Step → LMS C) (i)
    {A B} (h : Row.Same A B) (x : stage n S i A) (y : stage n S i B) :
    (stage n S i).sum h x y = (S i).sum ((ev C n).same h) x y := by
  unfold stage at *
  rw [pull_sum, ev_sum]
  exact (S i).act_refl _

private lemma ml (n) (S : Step → LMS C) (i)
    {A B} (x : stage n S i A) (y : stage n S i B) :
    (stage n S i).mul x y =
      (S i).mul (A := (ev C n).row A) (B := (ev C n).row B) x y :=
  (S i).act_refl _

private lemma test (n) (S : Step → LMS C) {A : Row (W C)} (m : Test A) :
    ∃ k : Test ((ev C n).row A),
      (fun i => m.path (stage n S i)) = (fun i => k.path (S i)) := by
  induction m with
  | zero => exact ⟨.zero _, rfl⟩
  | act e _ ih =>
    obtain ⟨k,h⟩ := ih
    exact ⟨.act ((ev C n).rowIso e) k,
      congrArg (fun x i t => (stage n S i).act e (x i t)) h⟩
  | shift _ r ih =>
    obtain ⟨k,h⟩ := ih
    exact ⟨k.shift r, congrArg (fun x i t => shift (x i t) (t*r)) h⟩
  | sum s _ _ ih jh =>
    obtain ⟨k,h⟩ := ih
    obtain ⟨l,g⟩ := jh
    refine ⟨.sum ((ev C n).same s) k l, ?_⟩
    funext i t
    rw [Test.path_sum, sm, congrFun (congrFun h i) t, congrFun (congrFun g i) t]
    rfl

def evalFlow (F : Flow S w) (n : ℕ) : Flow (stage n S) w where
  pos := F.pos
  pure i := by
    let := F.pure i
    unfold stage
    infer_instance
  cap {A} x := F.cap (A := (ev C n).row A) x
  candidate hx := by
    have k := F.candidate hx
    exact ⟨k.zero, k.ray, k.bounded, fun i t ht =>
      ((S i).pull_centered _ _).mpr (k.centered i t ht)⟩
  nonneg hx := F.nonneg hx
  cap_dilate hx := F.cap_dilate hx
  mul hx hy := by simp only [ml]; exact F.mul hx hy
  test m := by
    obtain ⟨k,h⟩ := test n S m
    rw [h]
    exact F.test k
  budget hx m i := by
    obtain ⟨k,h⟩ := test n S m
    have e (j) : m.eval (stage n S j) = k.eval (S j) := by
      simpa using congrFun (congrFun h j) 1
    simp only [e]
    exact F.budget hx k i

variable (L : ∀ i, Limit u (fun n => stage n S i) (T i))

def flow (F : Flow S w) : Flow T w :=
  limitFlow L (evalFlow F)

variable [Fits C] [Rows.Mixable C] (i : Step)

def Rep {A : Row C} (x : S i A) (p : (T i).pull (diag C) A) : Prop :=
  ((L i).row ((diag C).row A)).Strong (fun _ => x) p

lemma exists_rep {A : Row C} (x : S i A) :
    ∃ p, Rep L i x p := by
  obtain ⟨p,h⟩ := (((L i).row ((diag C).row A)).rep_iff (fun _ => x)).mpr
    ⟨dist x 0, .of_forall fun _ => le_rfl⟩
  refine ⟨p,h, ⟨dist x 0, .of_forall fun _ => le_rfl⟩, fun ε he => ?_⟩
  obtain ⟨t,ht,k⟩ := ((eventually_ge_atTop 0).and
    ((tendsto_tail₂ x 0).eventually (gt_mem_nhds he))).exists
  exact ⟨t, ht, .of_forall fun _ => k⟩

def up {A : Row C} (x : S i A) : (T i).pull (diag C) A :=
  (exists_rep L i x).choose

lemma up_spec {A : Row C} (x : S i A) :
    ((L i).row ((diag C).row A)).Strong (fun _ => x) (up L i x) :=
  (exists_rep L i x).choose_spec

private lemma unique {A : Row C} (x : S i A) (p : (T i).pull (diag C) A)
    (h : ((L i).row ((diag C).row A)).Strong (fun _ => x) p) : up L i x = p :=
  (up_spec L i x).rep.unique h.rep

set_option backward.isDefEq.respectTransparency.types false in
def emb : (S i).Embedding ((T i).pull (diag C)) where
  toFun := up L i
  dist_map x y := by
    have h := (up_spec L i x).tendsto_dist (up_spec L i y)
    exact tendsto_nhds_unique h tendsto_const_nhds
  map_zero _ := by exact unique L i _ _ (.zero _)
  map_shift x t := by exact unique L i _ _ ((up_spec L i x).shift t)
  map_act e x := by
    exact unique L i _ _ ((L i).strong_act (up_spec L i x) ((diag C).rowIso e))
  map_sum h x y := by
    apply unique
    have k := (L i).strong_act
      ((L i).strong_sum (up_spec L i x) (up_spec L i y) ((diag C).same h)) ((diag C).sumIso h)
    simp only [sm] at k
    unfold stage at k
    simp only [pull_act, ev_diag_sum] at k
    rw [← (S i).act_refl ((S i).sum h x y)]
    exact k
  map_mul x y := by
    apply unique
    have k := (L i).strong_act ((L i).strong_mul (up_spec L i x) (up_spec L i y))
      ((diag C).mulIso _ _)
    simp only [ml] at k
    unfold stage at k
    simp only [pull_act, ev_diag_mul] at k
    rw [← (S i).act_refl ((S i).mul x y)]
    exact k

lemma flow_cap (F : Flow S w) {A : Row C} {x} {c} (hx : F.cap (A := A) x c) :
    (flow L F).cap (A := (diag C).row A) (fun j t => emb L j (x j t)) c := by
  obtain ⟨H,k⟩ := (F.candidate hx).bounded
  refine ⟨⟨fun _ => x, fun _ => hx, fun j t => up_spec L j _⟩, H, fun j t ht => ?_⟩
  obtain ⟨a,b⟩ := k j t ht
  simpa only [Embedding.map_shift, Embedding.map_zero] using
    And.intro ((emb L j).monotone A a) ((emb L j).monotone A b)

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Sep.Widen
