module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.WX.Limb.WeftCore
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.PtPMat
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Log.VectorTensor
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Log.VP.TensorCoherence

/-!
# Transferring point equations

For expressions on points between WX sheaves in any stepped windows and
coefficient rings. `Runs` combines Flow with Linear for an Obj-change
functor. The API here addresses composition of such expressions, identifying
the resulting functor concretely (with vector conventions). Includes
`Limb.Apart.runs_left`, `runs_right` for Stack expressions.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.WX
open P2 Log SharedCat _root_.CategoryTheory CategoryTheory
variable {C : Context} {U V W : WX C} {a b c : Glaze}

abbrev FloorG (U : WX C) (a : Glaze) := Sh U.I U.T (Obj (a.vp U))

structure Runs (F : a.vp U ⥤ b.vp V) [F.Additive] [Vec.Push F]
    {X : U.FloorG a} {Y : V.FloorG b} (f : Pt X → Pt Y) : Prop where
  flow : Pt.Flow U.rays V.rays f
  linear : Pt.Linear (Obj.change F) f

attribute [local instance] Vec.pushComp

namespace Runs

section
variable {X : U.FloorG a} {Y : V.FloorG b} {Z : W.FloorG c}
variable {F : a.vp U ⥤ b.vp V} [F.Additive] [Vec.Push F]

lemma txn {τ : TMap U.T V.T} (hr : τ.Rays U.rays V.rays)
    (t : Txn (Obj.change F) τ X Y) : Runs F t.pt :=
  ⟨t.flow hr,t.linear⟩

lemma eq_rebase [Vec.SpanPush F] {a' : Glaze} {X' : U.FloorG a'}
    {H : a'.vp U ⥤ a.vp U} [H.Additive] [Vec.Push H] [Vec.SpanPush H]
    (t : Txn (Obj.change H) (TMap.id _) X' X)
    (hx : IsPMat U.rays X') (hy : IsPMat V.rays Y) {f g : Pt X → Pt Y}
    (hf : Runs F f) (hg : Runs F g)
    (e : ∀ p, f (t.pt p) = g (t.pt p)) : ∀ p, f p = g p :=
  Pt.eq_rebase t hx.spannedHigh hy.toIsWeak hy.spannedHigh
    hf.flow hf.linear hg.flow hg.linear e

variable {f : Pt X → Pt Y}

lemma ap (hf : Runs F f) {Y' : V.FloorG b} (j : Y ⟶ Y') :
    Runs F (fun p => (f p).ap j) :=
  ⟨hf.flow.trans (Pt.flow_ap _ j),hf.linear.ap j⟩

lemma sat (hf : Runs F f) {Y' : V.FloorG b} {d} (j : Sat Y Y' d) :
    Runs F (fun p => j.pt (f p)) :=
  ⟨hf.flow.trans (j.flow _),hf.linear.sat j⟩

variable {G : b.vp V ⥤ c.vp W} [G.Additive] [Vec.Push G] {g : Pt Y → Pt Z}

lemma trans' (hf : Runs F f) (hg : Runs G g)
    {H : a.vp U ⥤ c.vp W} [H.Additive] [Vec.Push H]
    (k : H ⟶ F ⋙ G)
    (unit : (Vec.push H Vec.one).ap (k.app _) = Vec.push G (Vec.push F Vec.one)) :
    Runs H (fun p => g (f p)) :=
  ⟨hf.flow.trans hg.flow,hf.linear.trans_change hg.linear k unit⟩

lemma trans (hf : Runs F f) (hg : Runs G g) :
    Runs (F ⋙ G) (fun p => g (f p)) :=
  hf.trans' hg (𝟙 _) ((Vec.ap_id _).trans (Vec.push_comp ..))

end

variable {X : U.FloorG a} {s : U.Step V}

section
variable {Y : V.FloorG a} {Z : W.FloorG a}
variable {f : Pt X → Pt Y} {g : Pt Y → Pt Z}

lemma transStep {t : V.Step W}
    (hf : Runs (s.pullIn a) f) (hg : Runs (t.pullIn a) g) :
    Runs ((s.trans t).pullIn a) (fun p => g (f p)) :=
  hf.trans' hg (𝟙 ((s.trans t).pullIn a)) (Vec.ap_id _)

lemma transAs {t : V.Step W}
    (hf : Runs (s.pullIn a) f) (hg : Runs (t.pullIn a) g)
    {r : U.Step W} (e : s.trans t = r) :
    Runs (r.pullIn a) (fun p => g (f p)) :=
  e ▸ hf.transStep hg

end

variable {k : a.Chg} {Y : U.FloorG k.toGlaze} {f : Pt X → Pt Y}
variable {l : k.Over}

lemma transChg {Z : U.FloorG l.toGlaze} {g : Pt Y → Pt Z}
    (hf : Runs (k.pushVP U) f) (hg : Runs (l.pushVP U) g) :
    Runs ((k.trans l).pushVP U) (fun p => g (f p)) :=
  hf.trans' hg (𝟙 ((k.trans l).pushVP U)) (Vec.ap_id _)

lemma transSwitch {Z : V.FloorG k.toGlaze} {g : Pt Y → Pt Z}
    (hf : Runs (k.pushVP U) f) (hg : Runs (s.pullIn k.toGlaze) g) :
    Runs (s.pullIn a ⋙ k.pushVP V) (fun p => g (f p)) :=
  hf.trans' hg (𝟙 (s.pullIn a ⋙ k.pushVP V)) (Vec.ap_id _)

end Runs

namespace Limb.Apart

variable {L M : W.Limb} (h : L.Apart M) {g : Glass C.R}
variable {X : L.wx.FloorG g.toGlaze} {Y : M.wx.FloorG g.toGlaze} {Z : W.FloorG g.toGlaze}
variable (S : Stack (h.tensorG g).day (L.joinMap M) X Y Z)

private lemma viaIso {D : Type*} [Category* D] [HasVectors D]
    {x y : D} {v : Vec x} {w : Vec y}
    (i : x ≅ y) (e : v.ap i.hom = w) : w.ap i.inv = v := by
  rw [← e, ← Vec.ap_comp, i.hom_inv_id, Vec.ap_id]

lemma runs_right (q : Pt Y) :
    Runs (L.step.pullG g) (fun p => S.pt p q) := by
  refine ⟨S.flow_right _ (LegTwist.joinMap_right_rays _ _ _ _ _),
    S.linear_day_right (VP.runit (h.cross g)).inv ?_ q⟩
  exact viaIso ((VP.runit (h.cross g)).app _) (VP.vec_runit _ _)

lemma runs_left (p : Pt X) :
    Runs (M.step.pullG g) (fun q => S.pt p q) := by
  refine ⟨S.flow_left _ (LegTwist.joinMap_left_rays _ _ _ _ _),
    S.linear_day_left (VP.lunit (h.cross g)).inv ?_ p⟩
  exact viaIso ((VP.lunit (h.cross g)).app _) (VP.vec_lunit _ _)

end Limb.Apart
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.WX
