module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Baton
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Spoke.Ctrl.Ticket
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.WOp.Prism
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Model.FullValid
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.WOp.Fuse
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Station.Derived
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.WX.Services
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.WX.Transfer

/-! Single-gate payloads, implementation. -/

public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4
open P2 SharedCat Log BSD.Bound

variable {C : Context} {W : WX C}

namespace Spoke.Ctrl
open Ribbon
open scoped Kronecker

variable {a b : W.I} {w : W.α → Spoke}
variable (h : Ctrl W.b.u w)
variable (z : a = b → ∀ i, w i = 0)
variable {x y x' y' : W.α → Wrd Unit}

private abbrev Plays (a b : W.I) (h : Ctrl W.b.u w) (hx : WrdCtrl W.b.u x) (y : W.α → Wrd Unit) :=
  W.station.Works (h.gate a b) (W.pole b (h.ticket hx))
      (fun i => ((w i).go a b (x i) (y i)).op)

include h

private lemma go_wfAt (a b : W.I) (i) (x y) (p) : ((w i).go a b x y).WFAt p := by
  have k : (((w i).go a b x y).key).WFAt p := by
    rw [h.go_key]
    exact ((h.wf_gate a b).key_wfAt _ _).rev
  by_cases t : a = b
  · subst b
    rw [go_same]
    exact (WAtom.wf_coeff ..).wfAt rfl _
  rw [go_move _ _ _ t] at k ⊢
  refine ⟨⟨k.wf,?_⟩,k,fun _ => continuous_const.matrix_mul ?_,by simp⟩
  · simp only [transport_fee, List.mem_singleton, forall_eq]
    exact ⟨by rw [← Pole.uniform_zero,Pole.uniform_le]; exact (h.valid _).charge_nonneg _, Pole.isPin_uniform _⟩
  · exact x.coeff.continuous_act p

include z

private lemma plays_of (hx : WrdCtrl W.b.u x)
    {f : ∀ i, WOp (W.unary a x i) (W.unary b y i)}
    (hf : W.station.Works (h.gate a b) (W.pole b (h.ticket hx)) f)
    (eq : ∀ i p g, (f i).mat p g = ((w i).go a b (x i) (y i)).op.mat p g) :
    Plays a b h hx y :=
  let cost i := h.cost_go a b hx (y i) i (fun e => z e i)
  hf.replace (fun _ => h.go_single _ _ _ _ _)
    (fun i => (hf.avail i).collapse (by rw [h.go_key]; exact (hf.single i).rev) (h.go_wfAt a b i _ _)
      ((hf.cost i).trans (cost i).ge) (eq i))
    (fun i => (cost i).le) (fun i p g _ => eq i p g)

private lemma plays_base (s) :
    Plays a b h (WrdCtrl.const _ (.base s)) (fun _ => .base s) := by
  refine h.plays_of z _ (f := fun _ => .id _) ?_ ?_
  · rw [show h.ticket (WrdCtrl.const _ (.base s)) = 0 from P2.Ctrl.ext rfl, map_zero]
    exact W.station.id (h.wf_gate ..) (W.unary_valid a (.const ..) (.inr fun _ => rfl))
  · intro i p g
    rw [mat_go,WOp.mat_id,align_self,Matrix.castInt_one,Matrix.one_mul]
    rfl

private lemma plays_mul {hx : WrdCtrl W.b.u x} {hx' : WrdCtrl W.b.u x'}
    {r : W.α → Letter → ℝ → ℝ → Prop}
    (m : ∀ i, Wrd.Match (r i) (x i) (y i))
    (m' : ∀ i, Wrd.Match (r i) (x' i) (y' i))
    (p : Plays a b h hx y) (p' : Plays a b h hx' y') :
    Plays a b h (hx.mul hx') (fun i => y i * y' i) := by
  have H := p.tensor p'
  rw [← map_add] at H
  refine h.plays_of z _ H ?_
  intro i l g
  rw [WOp.mat_tensor]
  obtain ⟨s,_,ex,ey⟩ := (m i).exists_word
  obtain ⟨t,_,ex',ey'⟩ := (m' i).exists_word
  dsimp only [WX.unary]
  rw [ex,ey,ex',ey', go_stage,go_stage]
  exact ((w i).go_stage a b l g (s*t) Prod.fst Prod.snd).symm

omit z in
private lemma forward_letter {i l c d} (hc : (w i).CanShift l c d) :
    l.Forward (w i).seam.transpose d c := by
  unfold Letter.Forward
  unfold CanShift at hc
  split <;> rename_i e
  · rw [ite_eq_left e] at hc
    rw [Seam.transpose_transpose]
    exact (h.valid i).forward_reverse hc
  rw [ite_eq_right e] at hc
  exact (h.valid i).forward hc

private def Sync {I : Type} (a b : I) (w : Spoke) (l : Letter) (c d : ℝ) : Prop :=
  (a = b → l.Before c d) ∧ (a ≠ b → w.CanShift l c d)

private lemma plays_ins (light : W.b.Light) (l : Letter) {c d}
    (hc : Lin W.b.u c) (hd : Lin W.b.u d)
    (ok : ∀ i, Sync a b (w i) l (c i) (d i)) :
    Plays a b h (.ins l (fun _ => ()) hc) (fun i => .ins l () (d i)) := by
  have vc := C.model.valid light W.allows (.ins l (fun _ => a) hc)
  have vd := C.model.valid light W.allows (.ins l (fun _ => b) hd)
  let t := h.ticket (.ins l (fun _ => ()) hc)
  by_cases e : a = b
  · subst b
    have e : t = 0 := P2.Ctrl.ext (funext fun i => by simp [t,z rfl])
    unfold Plays
    unfold t at e
    rw [e,map_zero,gate_same]
    simp only [go_same]
    have a' : ∀ i, align (Wrd.ins l () (c i)).ι (Wrd.ins l () (d i)).ι = 1 :=
      fun _ => align_self _
    simp only [a']
    exact Station.Ports.cutoff _ _ _ _ (fun i => (ok i).1 rfl) vc vd
  have wf := h.wf_gate a b
  rw [h.gate_move e] at wf
  have j := Station.Transport.tranSign (S := W.station) l b a d c
    (revCut h.seamCut) true (P2.Ctrl.uniform t) wf.rev
    (fun i => h.forward_letter ((ok i).2 e))
    (fun i => (h.valid _).pays_transpose _) vd vc
  rw [← Gate.rev_edge, Station.Works.rev_iff, ← h.gate_move e] at j
  refine h.plays_of z _ j ?_
  intro i p g
  exact (WOp.mat_tranSign ..).trans
    ((w i).go_stage a b p g (.atom l ()) (fun _ => c i) (fun _ => d i)).symm

private lemma plays_duet
    (m : WrdCtrl.Duet W.b.u (fun i => Sync a b (w i)) x y)
    (light : W.b.Light ∨ ∀ i, (x i).length = 0) :
    Plays a b h m.src y := by
  induction m with
  | base => exact h.plays_base z _
  | ins l hc hd ok =>
    rcases light with h'|dead
    · exact h.plays_ins z h' l hc hd ok
    have : IsEmpty W.α := ⟨fun i => Nat.one_ne_zero (dead i)⟩
    exact W.works_empty (h.wf_gate ..)
  | mul m n hm hn =>
    simp only [WW.length_mul,Nat.add_eq_zero_iff] at light
    exact h.plays_mul z m.matches_ n.matches_
      (hm (light.imp_right fun t i => (t i).1))
      (hn (light.imp_right fun t i => (t i).2))

omit z

private lemma rcGate (s : Set W.α) :
    W.rcGate s (h.gate a b) =
      (show Spoke.Ctrl (W.rc s).b.u _ from h.comp Subtype.val).gate a b := by
  unfold gate
  split <;> rfl

theorem worksGo (hx : WrdCtrl W.b.u x) (hy : WrdCtrl W.b.u y)
    (weight : W.b.Light ∨ ∀ i, (x i).length = 0)
    (same : a = b → ∀ i, w i = 0 ∧ Wrd.Rise (x i) (y i))
    (move : a ≠ b → ∀ i, (w i).Switch (x i) (y i)) :
    W.station.Works (h.gate a b) (W.pole b (h.ticket hx))
      (fun i => ((w i).go a b (x i) (y i)).op) := by
  have m i : Wrd.Match (Sync a b (w i)) (x i) (y i) := by
    by_cases e : a = b
    · exact (same e i).2.imp fun _ _ _ r => ⟨fun _ => r,fun n => (n e).elim⟩
    exact (move e i).imp fun _ _ _ r => ⟨fun t => (e t).elim,fun _ => r⟩

  obtain ⟨_,_,s,c,v⟩ := hx.cover_script
  refine W.works_cover s c (h.wf_gate ..) (W.unary_valid a hx weight)
    (W.unary_valid b hy (weight.imp_right fun q i => by
      rw [← (y i).length_bare,← (m i).bare_eq,WW.length_bare,q])) ?_
  intro j
  have e : W.rcT (s j) (W.pole b (h.ticket hx)) =
      (W.rc (s j)).pole b ((h.comp _).ticket (v j).ctrl) := by
    apply LegTwist.ext_eval
    intro i
    change (W.pole b (h.ticket hx)).eval i.val = _
    rw [eval_ticket]
    exact (eval_ticket (W := W.rc (s j)) (h.comp _) b (v j).ctrl i).symm
  rw [h.rcGate, e]
  exact plays_duet (W := W.rc (s j)) (h.comp _) (fun e _ => (same e _).1)
    ((v j).duet (hy.comp _) (fun _ => m _))
    (weight.imp (·.comp _) (fun q _ => q _))

end Spoke.Ctrl

namespace WX
variable (W)
variable (light : W.b.Light) (A : Primary) (a : W.I) {c : W.α → ℝ}
variable (hc : Lin W.b.u c) (s : Cut W.Depth)
include light

private lemma works_kTriv (x y : WW Unit) (hx : x.coeff.KTrivial) (hy : y.coeff.KTrivial)
    (f : Matrix y.ι x.ι ℤ) :
    W.station.Works (.arch a s) 0
      (fun _ => (WAtom.coeff (x.focus a 0) (y.focus a 0) f).op) :=
  (Station.Basic.geo (S := W.station) x y a (.const _ 0)
    (hx.isKEquivariant hy f).geo
    (C.model.valid light W.allows (.const ..))
    (C.model.valid light W.allows (.const ..))).of_glob (Gate.wf_arch ..)

include hc

private lemma works_post (y : WW Unit) (hy : y.coeff.KTrivial)
    (f : Matrix y.ι A.obj.ι ℤ) :
    W.station.Works (.arch a s) 0
      (fun i => .bettiPost A a (c i) (s.atIndex i) (y.focus a 0) f) :=
  (Station.Ports.bettiOut (S := W.station) (.plus A) a c s
    (C.model.valid light W.allows (.ins _ _ hc)) (by simp)).comp0
    (W.works_kTriv light a s (.base A.obj.ι) y (fun _ _ _ => rfl) hy f)

private lemma works_pre (short : Poly W.b.u (fun i => s.val i / Real.exp (c i)))
    (y : WW Unit) (hy : y.coeff.KTrivial) (f : Matrix A.obj.ι y.ι ℤ) :
    W.station.Works (.arch a s) 0
      (fun i => .bettiPre A a (c i) (s.atIndex i) (y.focus a 0) f) :=
  (W.works_kTriv light a s y (.base A.obj.ι) hy (fun _ _ _ => rfl) f).comp0
    (Station.Ports.bettiIn (S := W.station) (.plus A) a c s
      (C.model.valid light W.allows (.ins _ _ hc)) (fun _ => short))

theorem relay_prismOut :
    W.station.Works (.arch a s) 0 (fun i => .prismOut A a (c i) (s.atIndex i)) :=
  W.works_post light A a hc s (.atom (.plus (.template A.obj)) ()) A.obj.kTrivial_template 1

theorem relay_prismIn (short : Poly W.b.u (fun i => s.val i / Real.exp (c i))) :
    W.station.Works (.arch a s) 0 (fun i => .prismIn A a (c i) (s.atIndex i)) :=
  W.works_pre light A a hc s short (.atom (.plus (.template A.obj)) ()) A.obj.kTrivial_template 1

theorem relay_prismRow (j) :
    W.station.Works (.arch a s) 0 (fun i => .prismRow A a (c i) (s.atIndex i) j) :=
  W.works_post light A a hc s 1 (fun _ _ _ => rfl) _

theorem relay_prismCol (short : Poly W.b.u (fun i => s.val i / Real.exp (c i))) (j) :
    W.station.Works (.arch a s) 0 (fun i => .prismCol A a (c i) (s.atIndex i) j) :=
  W.works_pre light A a hc s short 1 (fun _ _ _ => rfl) _

end WX
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4
