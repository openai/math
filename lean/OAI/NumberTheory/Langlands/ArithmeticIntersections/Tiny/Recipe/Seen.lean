module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Tiny.Portion

/-! # The family of receptions from cooked arrays -/

@[expose] public section

set_option autoImplicit false
noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Tiny
open MeasureTheory Filter LMS Node Raw
open scoped Topology

variable {I : Type} {C : Ac.{0}} [Tensor C] [Rows C]
variable {P : Raw I C} {L : LabelCat C P.stack} [L.Law] {i : I}
variable {R : Printer P L}

namespace Recipe
variable (p : Recipe P i) (H : Receiver R i)

variable {a b : P.Table} {A B : Row L.cat}

def Seen (u : H.Points A) : Prop :=
  ∃ (a : P.Table) (ha : R.Rep a A) (x : P.Data i a), p.Cooked x ∧ H.Rx ha x u

variable {p H}

theorem Seen.act {u : H.Points A} (hu : p.Seen H u)
    (hb : R.Rep b B) (g : A.Iso B) :
    ∃ z, p.Cooked z ∧ H.Rx hb z (fun e => (H.site e).act g (u e)) := by
  classical
  obtain ⟨a,ha,x,hc,hx⟩ := hu
  let act (n) (ω : P.Ω i n) : P.S i n ω (a n) → P.S i n ω (b n) :=
    if h : ∃ f : (a n).Iso (b n), R.Mark g n f then
      (P.S i n ω).act h.choose
    else fun _ => 0
  refine ⟨fun j => act _ _ (x j), ?_, hx.act hb g ?_⟩
  · filter_upwards [hc] with r h
    unfold act
    split
    · exact (p.dish r).cooks.act h _
    · exact (p.dish r).cooks.zero _
  · filter_upwards [(P.big_stage i).eventually (R.ae_mark ha hb g)] with j hj
    refine ⟨_, hj.exists.choose_spec, ?_⟩
    unfold act
    rw [dite_eq_left hj.exists]

theorem Seen.reseat {u : H.Points A} (hu : p.Seen H u) (ha : R.Rep a A) :
    ∃ x, p.Cooked x ∧ H.Rx ha x u := by
  simpa only [LMS.act_refl] using hu.act ha (.refl _)

variable (p H)

def family : Family H.site where
  has := p.Seen H
  zero A := by
    obtain ⟨a,ha⟩ := R.surj A
    exact ⟨_,ha,_, .of_forall fun r => p.ref r _, H.ref ha⟩
  act := by
    intro A B _ h g
    obtain ⟨_,hb⟩ := R.surj B
    exact ⟨_,hb,h.act hb g⟩
  shift := by
    rintro _ _ ⟨a,ha,x,hc,hx⟩ t
    refine ⟨_,ha,_, ?_,hx.move t⟩
    filter_upwards [hc] with r h
    exact (p.dish r).cooks.shift h t
  sum := by
    rintro _ _ _ _ ⟨a,ha,x,hxc,hx⟩ hu h
    obtain ⟨b,hb,g⟩ := R.exists_same ha h
    obtain ⟨_,hyc,hy⟩ := hu.reseat hb
    refine ⟨_,_,_,?_,hx.sum hy h g⟩
    filter_upwards [hxc,hyc] with r hx hy
    exact (p.dish r).cooks.sum hx hy (g r.2)
  mul := by
    rintro _ _ _ _ ⟨_,_,_,hxc,hx⟩ ⟨_,_,_,hyc,hy⟩
    refine ⟨_,_,_,?_,hx.mul hy⟩
    filter_upwards [hxc,hyc] with r hx hy
    exact (p.dish r).cooks.mul hx hy

lemma meas_of_reads {f : P.Ix i → ℝ} {g : P.Sample i → ℝ}
    (h : Reads f g)
    (hm : ∀ᶠ r in P.V.f, Measurable[(p.dish r).σ] (fun ω => f (ticket r ω))) :
    Measurable[p.σ] g := by
  refine mist_obs P.V _ ?_ hm
  -- Unpack the germ observation as in ../../Node/Batch (private Reads.obs).
  intro x
  refine (h _).congr' ?_
  filter_upwards [P.V.cls_eq.mp (P.V.cls x).cls_rep] with r hr
  exact congrArg (fun ω => f (ticket r ω)) hr

variable {p H}

theorem Seen.meas {u v : H.Points A} (hu : p.Seen H u) (hv : p.Seen H v) :
    Measurable[p.σ] (fun e => dist (u e) (v e)) := by
  obtain ⟨_,ha,x,hxc,hx⟩ := hu
  obtain ⟨y,hyc,hy⟩ := hv.reseat ha
  refine p.meas_of_reads (hx.reads_dist hy) ?_
  filter_upwards [hxc,hyc] with r hx hy
  exact (p.dish r).meas hx hy

end Recipe
end OAI.NumberTheory.Langlands.ArithmeticIntersections.Tiny
