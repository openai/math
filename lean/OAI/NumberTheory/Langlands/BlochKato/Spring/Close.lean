module

public import OAI.NumberTheory.Langlands.BlochKato.Section.Fam.ReserveAPI
public import OAI.NumberTheory.Langlands.BlochKato.Section.Fam.AxisAPI
import OAI.NumberTheory.Langlands.BlochKato.Spring.Twist
import OAI.NumberTheory.Langlands.BlochKato.Spring.Bridge
import OAI.NumberTheory.Langlands.BlochKato.Spring.Paired.Center
import OAI.NumberTheory.Langlands.BlochKato.Joint.Visibility
import OAI.NumberTheory.Langlands.BlochKato.Joint.Page.Post

/-!
# Close the recovery and surplus APIs
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.Spring

open Filter Topology
open scoped NNReal ENNReal

open Joint Section Section.Fam
variable {D : DivSys} {F : Fam D}

private lemma stage [F.Sound] : StageOK F := fun P => P.dispatch.stages

variable [AxisAPI] [Degree.GridAPI.{0}] [Degree.EnergyAPI.{0}]

theorem rrAPI : RRAPI := by
  constructor
  intro D F _
  have h := fixed stage F.free
  exact {
    regular_bot := h.bot
    regular_top := h.top
    dense_regular := dense_regular stage
    regular_good := h.good
    axis_regular M := (fixed stage M).axis
    mix_regular M a b ha hb x := (fixed stage M).reg ⟨a,b,ha,hb⟩ x
    axis_charge M i x hx := ((fixed stage M).stamp i hx).eq.trans
      (F.ax.good_charge M i (h.good hx))
    hilb_finite M _ _ k := ((fixed stage M).estimate k.left k.right k.le).finite
    chiOn_ne_top M _ _ k := (fixed stage M).upper k.left k.right k.le
    resid_limit M _ _ k := Twist.limit stage M k
    resid_uniform M _ _ k K := Twist.uniform stage M k K
    chiOn_finite {M} fin _ _ k := (fixed stage M).finite fin k.left k.right k.le
    chiOn_subadd M _ _ _ k l := (fixed stage M).split k.left k.right l.right k.le l.le
    chargesOn_twist M _ _ k := Twist.charges stage M k
    chiOn_twist_pr M _ _ k := Twist.chi stage M k
    center {M} fin _ _ k a b ha hb := (fixed stage M).center fin k.left k.right k.le ⟨a,b,ha,hb⟩
  }

private lemma witness [F.Sound] {M : F.Model} {c} (hc : M.Reserve c) :
    (book M F.Regular (mix M) c).Witness F.Good (Raw.axis M false).bill (Raw.axis M true).bill :=
  (fixed stage M).witness c
    (fun hx hy hz xy yz => hc.split ⟨xy,hx,hy⟩ ⟨yz,hy,hz⟩)
    (fun hx hy xy p s => hc.center ⟨xy,hx,hy⟩ p.pa p.pb s)

theorem reserveAPI : ReserveAPI where
  whole hc := (witness hc).reserve
  cell hc _ _ k := ((witness hc).slice k.le k.left k.right).reserve

end OAI.NumberTheory.Langlands.BlochKato.Spring
