module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Grid.Entropy.Features
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.EntropyLaw
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Grid.Entropy.Skin
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Grid.Entropy.Packing

/-!
# Return to boxes

Transfer the entropy inequality from cones with size between
`a` and `a' = (1+d) a` to the boxes of size `a` as `d` tends to zero.
-/

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory Subobject
open scoped ENNReal
namespace BSD.P2.Grid.Entropy
open Probe RAb SharedCat

open Radiant
open scoped Rate
open Filter Topology

variable {Q : Probe.{0}} {s : Radiant Q} {S : Type*}

namespace Trays

variable {b : Trays s} [Length.Complete (LengthInf.Fin Q.RAb)]
  {a d : Rate} {g : Slope} {I : Span}

private lemma into_ice (lo : a.r ≤ g.val*I.lo) (hi : g.val*I.hi < (1+d.r)*a.r)
    (e : b.Beam) :
    e.box a 0 I ≤ (e.shift d).ice g 0 := by
  refine le_inf (level_le.trans ((b.cone_inner lo).trans (b.cone_le ..))) ?_
  refine le_iInf fun z ↦ overlap ((e.flows ..).support I) (fun p q ↦ ?_)
  apply ((e.flows ..).play _ _).trans
  rw [Beam.frame,Beam.shift_box]
  have r : a.r ≤ z.a.r :=
    lo.trans ((mul_le_mul_of_nonneg_left p g.prop.le).trans z.over.le)
  refine e.nest r ?_ _
  unfold Tag.loss
  linarith [mul_le_mul_of_nonneg_left q g.prop.le, mul_le_mul_of_nonneg_left r d.pos.le]

private lemma from_ice {a' : Rate} (hi : g.val*I.hi < a'.r)
    (narrow : a'.r - g.val*I.lo ≤ d.r * a'.r) (e : b.Beam) :
    s.piece I ((e.shift d).ice g 0) ≤ e.box a' (-2*d.r*a'.r) I := by
  let z : Tag g := ⟨I,a',hi⟩
  apply ((e.shift d).ice_frame z 0).trans
  rw [Beam.frame,Beam.shift_box]
  refine e.weaken ?_ _
  change _ ≤ 0 - (a'.r - g.val*I.lo) - d.r * a'.r
  linarith

variable (b)

def together (a : Rate) (t : ℝ) (D : Finset b.Beam) (I : Span) :=
  joint (b.roof a I).cut (fun e ↦ e.box a t I) D

lemma together_flows (a t D) : s.Flows (b.together a t D) :=
  (b.flows a).joint (fun e ↦ e.flows ..)

def charge (a t I D) := rsize (b.together a t D I)

def Bridge (a d : Rate) (I : Span) : Prop :=
  let a' := (1+d)*a
  ∃ w, EntropyIneq w ∧ b.charge a 0 I ≤ w ∧ w ≤ b.charge a' (-2*d.r*a'.r) I

lemma cell (lo : a.r ≤ g.val*I.lo) (hi : g.val*I.hi < (1+d.r)*a.r) : b.Bridge a d I := by
  classical
  let a' := (1+d)*a
  have size : a'.r = (1+d.r)*a.r := by simp [a']
  rw [← size] at hi
  have le : a.r ≤ a'.r := (by rw [size]; nlinarith [d.pos,a.pos])
  let shift (e : b.Beam) := e.shift d
  refine ⟨_, ((b.glacier g).entropy I).sectors shift, fun D ↦ ?_, fun D ↦ ?_⟩
  · refine rsize_mono ?_ ((b.glacier g).finite_slot _ _ _)
    refine le_inf ((b.together_flows ..).support _) (le_joint ?_ ?_)
    · exact joint_base.trans ((b.cone_inner lo).trans (b.cone_le ..))
    · intro e' mem
      obtain ⟨e,he,rfl⟩ := Finset.mem_image.mp mem
      exact (joint_ret he).trans (into_ice lo (hi.trans_eq size) e)
  · refine rsize_mono ?_ ((b.together_flows ..).finite _)
    refine le_joint ?_ (fun e he ↦ ?_)
    · rw [Conic.slot]
      refine (s.piece_mono I joint_base).trans ?_
      change s.piece I (b.V g) ≤ _
      rw [piece_V]
      exact b.cone_outer hi.le
    · refine (s.piece_mono I (joint_ret (Finset.mem_image_of_mem shift he))).trans ?_
      exact from_ice hi (by linarith [mul_le_mul_of_nonneg_left le d.pos.le]) e

lemma bridge_box (a d I) : b.Bridge a d I := by
  refine Tag.micro ⟨1,zero_lt_one⟩ I (b.Bridge a d) ?_ (mul_pos d.pos I.pos) ?_
  · intro K L R split l r
    obtain ⟨v,p,vl,vu⟩ := l
    obtain ⟨w,q,wl,wu⟩ := r
    let f (i : Bool) := if i then v else w
    have ok : ∀ i, EntropyIneq (f i) := by rintro (_|_) <;> assumption
    have add (a t) : b.charge a t K = b.charge a t L + b.charge a t R :=
      funext fun D ↦ (b.together_flows ..).size_split split
    refine ⟨v+w,?_,?_,?_⟩
    · simpa [f,Pi.add_def] using EntropyIneq.sum ok
    · rw [add]; exact add_le_add vl wl
    · rw [add]; exact add_le_add vu wu
  · intro z cheap inc
    let g : Slope := ⟨a.r/z.I.lo, div_pos a.pos z.I.pos⟩
    have size : g.val*z.I.lo = a.r := div_mul_cancel₀ _ z.I.pos.ne'
    apply b.cell size.ge
    have over := z.over
    dsimp [Tag.loss] at cheap over
    rw [← size, mul_left_comm (1+d.r)]
    apply mul_lt_mul_of_pos_left _ g.prop
    linarith [mul_le_mul_of_nonneg_left inc.1 d.pos.le]

lemma drop (a I) (q : Rate) (hq : 1 ≤ q.r) (t D)
    {f : ℝ → ℝ} (vol : ∀ g K, rsize (b.cone g K) = f g.val * Real.log (K.hi/K.lo)) :
    b.charge (q*a) (q.r*t) I D ≤ b.charge a t I D + f (q.r*a.r/I.lo) * Real.log q.r := by
  -- Same comparison as moving to band I/q: instead move I to qI.
  have sc : b.charge (q*a) (q.r*t) (q • I) D = b.charge a t I D :=
    by
      unfold charge together Beam.box
      exact b.jointly Beam.expr q a I t D
  have move {x : ℝ} (h : 0 < x) : x ≤ q.r*x := by nlinarith
  let J : Span := ⟨I.lo,q.r*I.lo,I.pos,move I.pos⟩
  let K : Span := ⟨I.lo,q.r*I.hi,I.pos,I.valid.trans (move I.hip)⟩
  have split : K.Split J (q • I) := ⟨rfl,rfl,rfl⟩
  have inc : I ≤ K := ⟨le_rfl,move I.hip⟩
  have h := b.together_flows (q*a) (q.r*t) D
  rw [← sc,add_comm]
  change rsize _ ≤ _ + rsize _
  refine (rsize_mono (h.mono inc) (h.finite K)).trans ?_
  rw [h.size_split split]
  refine add_le_add ?_ le_rfl
  let g : Slope := ⟨q.r*a.r/I.lo,div_pos (mul_pos q.pos a.pos) I.pos⟩
  have l : (q*a).r ≤ g.val*J.lo := by simp [g,J,I.pos.ne']
  have v : rsize (b.cone g J) = _ := vol g J
  rw [show J.hi/J.lo = q.r from mul_div_cancel_right₀ _ I.pos.ne'] at v
  exact (rsize_mono (joint_base.trans (b.cone_inner l)) ((b.cone_flows g).finite J)).trans v.le

lemma charge_tends (a I D) :
    Tendsto (fun n ↦ b.charge a (-2*(slim n).r*a.r) I D)
      atTop (𝓝 (b.charge a 0 I D)) := by
  apply rsize_left (f := fun t ↦ b.together a t D I)
    (fun _ _ h ↦ joint_mono le_rfl (fun e _ ↦ e.weaken h I))
    (fun _ ↦ joint_base) ((b.flows a).finite I)
  · unfold together
    rw [← joint_limit,iInf_const]
    congr 1
    funext e
    exact b.level_left ..
  · simpa using (slim_lim.const_mul (-2)).mul_const a.r
  · filter_upwards with n
    exact mul_nonpos_of_nonpos_of_nonneg
      (mul_nonpos_of_nonpos_of_nonneg (by norm_num) (slim n).pos.le) a.pos.le

lemma box_inequality (a I) : EntropyIneq (b.charge a 0 I) := by
  obtain ⟨f,ct,v⟩ := b.cone_volume
  let q n := 1 + slim n
  have lim : Tendsto (fun n ↦ (q n).r) atTop (𝓝 1) := by
    simpa [q] using slim_lim.const_add 1
  have err : Tendsto (fun n ↦ f ((q n).r*a.r/I.lo) * Real.log (q n).r) atTop (𝓝 0) := by
    simpa using (ct.continuousAt.tendsto.comp ((lim.mul_const a.r).div_const I.lo)).mul
      (lim.log one_ne_zero)
  have h := fun n ↦ b.bridge_box a (slim n) I
  unfold Bridge at h
  choose w ok l r using h
  refine EntropyIneq.of_tendsto (W := w) (F := atTop) (fun D ↦ ?_) (.of_forall ok)
  have both := (b.charge_tends a I D).add err
  rw [add_zero] at both
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds both
    (fun n ↦ l n D) (fun n ↦ (r n D).trans ?_)
  change b.charge _ (-2*(slim n).r*(q n*a).r) _ _ ≤ _
  rw [show -2*(slim n).r*(q n*a).r = (q n).r*(-2*(slim n).r*a.r) by rw [Rate.mul]; ring]
  have one : 1 ≤ (q n).r := by simp [q, (slim n).pos.le]
  exact b.drop a I _ one _ D v

public theorem entropy (a I) : EntropyLaw (b.read a I) := by
  classical
  apply EntropyLaw.of_terms
  choose p e _ he using (as_beam (b := b))
  have identify (D : Finset (Term b.Leaf)) :
      (D.inf fun x ↦ (x.eval (b.read a I)).level 0).cut =
      b.together a 0 (D.image e) I := by
    unfold together
    induction D using Finset.induction with
    | empty => rw [Finset.image_empty,joint_empty]; rfl
    | insert x D _ ih =>
      have m := he x a 0 I
      rw [mul_zero,level,zero_div] at m
      rw [Finset.inf_insert,UnderRoof.cut_inf,ih,Finset.image_insert,joint_insert,
        m,inf_comm]
      rfl
  simp_rw [UnderRoof.size_eq, identify]
  exact (b.box_inequality a I).sectors e

end Trays
end BSD.P2.Grid.Entropy

end OAI.NumberTheory.BirchSwinnertonDyer
