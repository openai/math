module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.WX.Pose.Display
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.WOp.Prism
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Wrd.Unary
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.WX.Station
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Relay
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Wrd.BatonUnary

/-!
# Integral availability of local payloads

At any window. Single-gate Station.Works, so valid also in context.

* `Spoke.Ctrl.works`: edge gate transport at the charge ticket.
* `Lays.go_works`: switch payload.
* `Wrd.UnaryCtrl.works`: unary coefficient operation.
* `works_prismOut` etc.: Betti comparison.

In unary and Betti statements, budget must be light.
For transport, in heavy budgets the words must have no letters.
-/

public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4

open BSD.Bound Log P2 SharedCat

lemma WrdCtrl.stage {I L : Type} {u : I → ℝ} (d : WW L) {a : I → L → ℝ}
    (ha : d.All fun _ l => Lin u (fun i => a i l)) :
    WrdCtrl u (fun i => d.stage (a i)) := by
  induction d with
  | base s => exact .const u (.base s)
  | atom =>
    rw [WW.all_atom] at ha
    exact .ins _ _ ha
  | mul _ _ ih ih' =>
    rw [WW.all_mul] at ha
    exact .mul (ih ha.1) (ih' ha.2)

lemma Wrd.Match.length_eq {r : Letter → ℝ → ℝ → Prop} {x y : Wrd Unit}
    (h : Match r x y) : x.length = y.length := by
  rw [← x.length_bare, ← y.length_bare, h.bare_eq]

variable {C : Context} {W : WX C}
variable {x y : W.α → Wrd Unit}
variable {a b : W.I}

namespace Spoke.Ctrl

variable {w : W.α → Spoke}

theorem works_go (hw : Ctrl W.b.u w) (hx : WrdCtrl W.b.u x) (hy : WrdCtrl W.b.u y)
    (weight : W.b.Light ∨ ∀ i, (x i).length = 0)
    (same : a = b → ∀ i, w i = 0 ∧ Wrd.Rise (x i) (y i))
    (move : a ≠ b → ∀ i, (w i).Switch (x i) (y i)) :
    W.station.Works (hw.gate a b) (W.pole b (hw.ticket hx))
      (fun i => ((w i).go a b (x i) (y i)).op) := by
  exact hw.worksGo hx hy weight same move

theorem works (hw : Ctrl W.b.u w) (hx : WrdCtrl W.b.u x) (hy : WrdCtrl W.b.u y)
    (weight : W.b.Light ∨ ∀ i, (x i).length = 0) (ne : a ≠ b)
    (move : ∀ i, (w i).Switch (x i) (y i)) :
    W.station.Works (.edge a b hw.seamCut) (W.pole b (hw.ticket hx))
      (fun i => ((w i).transport a b (x i) (y i)).op) := by
  rw [← hw.gate_move ne]
  simpa only [go_move _ _ _ ne] using
    hw.works_go (a := a) (b := b) hx hy weight (fun e => (ne e).elim) (fun _ => move)

end Spoke.Ctrl

namespace Wrd

theorem unaryCtrl_iff {I : Type} {u : I → ℝ} {x y : I → Wrd Unit}
    {f : ∀ i, Matrix (y i).ι (x i).ι ℤ} :
    UnaryCtrl u x y f ↔
      WrdCtrl u x ∧ WrdCtrl u y ∧
      ∀ {C : Context} (W : WX C), W.b.Light →
        ∀ r : W.α → I, Lin W.b.u (u ∘ r) → ∀ a : W.I,
          W.station.Works .glob 0 (fun i =>
            (WAtom.coeff ((x (r i)).reaxis (fun _ => a)) ((y (r i)).reaxis (fun _ => a)) (f (r i))).op) := by
  exact unaryCtrl_baton

theorem UnaryCtrl.works {f} (h : UnaryCtrl W.b.u x y f) (light : W.b.Light) (a : W.I) :
    W.station.Works .glob 0 (fun i =>
      (WAtom.coeff ((x i).reaxis (fun _ => a)) ((y i).reaxis (fun _ => a)) (f i)).op) :=
  (unaryCtrl_iff.mp h).2.2 W light id (.refl _) a

theorem rise_works (hx : WrdCtrl W.b.u x) (hy : WrdCtrl W.b.u y)
    (weight : W.b.Light ∨ ∀ i, (x i).length = 0) (r : ∀ i, Rise (x i) (y i)) (a : W.I) :
    W.station.Works .glob 0 (fun i =>
      (WAtom.coeff ((x i).reaxis (fun _ => a)) ((y i).reaxis (fun _ => a)) (Ribbon.align (x i).ι (y i).ι)).op) := by
  let h := Spoke.Ctrl.zero W.b.u
  have H := h.works_go (a := a) (b := a) hx hy weight (fun _ i => ⟨rfl,r i⟩) (fun n => (n rfl).elim)
  have e : h.ticket hx = 0 := Ctrl.ext (funext fun i => by simp)
  simpa only [e,map_zero,Spoke.Ctrl.gate_same,Spoke.go_same] using H

theorem UnaryCtrl.rise {I : Type} {u : I → ℝ} {x y : I → Wrd Unit}
    (hx : WrdCtrl u x) (hy : WrdCtrl u y) (r : ∀ i, Rise (x i) (y i)) :
    UnaryCtrl u x y (fun _ => Ribbon.align _ _) :=
  unaryCtrl_iff.mpr ⟨hx,hy,fun _ light s hs a =>
    rise_works ((hx.comp s).mono hs) ((hy.comp s).mono hs) (.inl light) (fun _ => r _) a⟩

end Wrd

namespace WX.Pose.Lays

variable {p q : W.Pose} {X Y : W.α → Ribbon}

theorem go_works (hx : p.Lays X) (hy : q.Lays Y) (hs : ∀ i, (X i).Switch (Y i)) :
    W.station.Works (hy.gate p) (W.pole q.root (hx.ticket hy)) (p.go q X Y) :=
  (hy.edge p).works_go hx.geo.coeff hy.geo.coeff hx.weight
    (fun e i => ⟨hy.edge_zero i e,hx.switch_same i hy.toFits e (hs i)⟩)
    (fun ne i => hx.switch_move i hy.toFits ne (hs i))

end WX.Pose.Lays

namespace WX

variable (W)
variable (light : W.b.Light) (A : Primary) (a : W.I) {c : W.α → ℝ}
variable (hc : Lin W.b.u c) (s : Cut W.Depth)
include light hc

theorem works_prismOut :
    W.station.Works (.arch a s) 0 (fun i => .prismOut A a (c i) (s.atIndex i)) := by
  exact W.relay_prismOut light A a hc s

theorem works_prismIn (short : Poly W.b.u (fun i => s.val i / Real.exp (c i))) :
    W.station.Works (.arch a s) 0 (fun i => .prismIn A a (c i) (s.atIndex i)) := by
  exact W.relay_prismIn light A a hc s short

theorem works_prismRow (j) :
    W.station.Works (.arch a s) 0 (fun i => .prismRow A a (c i) (s.atIndex i) j) := by
  exact W.relay_prismRow light A a hc s j

theorem works_prismCol (short : Poly W.b.u (fun i => s.val i / Real.exp (c i))) (j) :
    W.station.Works (.arch a s) 0 (fun i => .prismCol A a (c i) (s.atIndex i) j) := by
  exact W.relay_prismCol light A a hc s short j

end WX

namespace WX
variable {X : W.α → Ribbon} {p : W.Pose}
variable {c : W.α → ℝ}

namespace Sample

lemma tag (h : W.Sample X) (hx : WrdCtrl W.b.u x) (w : W.b.Light ∨ ∀ i, (x i).length = 0) :
    W.Sample (fun i => (X i).tag (x i)) :=
  ⟨h.ctrl.tag hx,w,h.axes⟩

lemma scalar (h : W.Sample X) : W.Sample (fun i => (X i).tag 1) :=
  h.tag (.const ..) (.inr fun _ => rfl)

lemma prim (h : W.Sample X) (light : W.b.Light) (A) (hc : Lin W.b.u c) :
    W.Sample (fun i => (X i).prim A (c i)) :=
  h.tag (.ins _ _ hc) (.inl light)

end Sample

namespace Pose

lemma Fits.tag (h : p.Fits X) (x : W.α → Wrd Unit) :
    p.Fits (fun i => (X i).tag (x i)) :=
  ⟨h.root,h.leaves⟩

namespace Lays

lemma tag (h : p.Lays X) (hx : WrdCtrl W.b.u x) (w : W.b.Light ∨ ∀ i, (x i).length = 0) :
    p.Lays (fun i => (X i).tag (x i)) :=
  ⟨h.toSample.tag hx w,h.toFits.tag x⟩

lemma scalar (h : p.Lays X) : p.Lays (fun i => (X i).tag 1) :=
  ⟨h.toSample.scalar,h.toFits.tag _⟩

lemma prim (h : p.Lays X) (light : W.b.Light) (A) (hc : Lin W.b.u c) :
    p.Lays (fun i => (X i).prim A (c i)) :=
  ⟨h.toSample.prim light A hc,h.toFits.tag _⟩

variable (h : p.Lays X)
variable (hx : p.Lays (fun i => (X i).tag (x i)))

lemma ps_tag : hx.box.ps = h.box.ps := rfl

lemma twist_tag : hx.twist = h.twist := rfl

lemma primary_light [Nonempty W.α] {A : Primary}
    (hx : p.Lays (fun i => (X i).prim A (c i))) : W.b.Light := by
  refine hx.weight.resolve_right (fun w => ?_)
  exact Nat.one_ne_zero (w Classical.ofNonempty)

end Lays
end Pose
end WX

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4
