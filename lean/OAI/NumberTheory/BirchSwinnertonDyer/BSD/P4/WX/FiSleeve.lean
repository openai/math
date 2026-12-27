module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.WX.FiTransfer
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.WX.FiRows
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.FiSensor
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.WX.Limb.OpRight
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.WX.TxnPt
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.SquarePt

/-!
# Applying the unary transfer to a sleeve (left side of a woven product)
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.WX

open _root_.CategoryTheory CategoryTheory P2 SharedCat Log

variable {C : Context} {W : WX C} {L M : W.Limb} {p : Nat.Primes}

namespace Limb.QWeft

variable {x x' : L.wx.Tray} {z : M.wx.Tray} {y y' : W.Tray}
variable (w : L.QWeft M (.clear _) x z y) (w' : L.QWeft M (.clear _) x' z y')
variable (hx : x.Solid) (hz : z.Solid) (hy : y.Solid)
variable (hx' : x'.Solid) (hy' : y'.Solid)

def sleeve (w : L.QWeft M (.clear _) x z y) (hx : x.Solid) (hz : z.Solid)
    (hy : y.Solid) (b : Pt z.slot) : L.step.Shuttle hx hy where
  act g a := (w.more g).stack.pt a ((z.pushSlot g).pt b)
  test t a := w.sensor hx hz hy t a ((hz.test _).pt b)
  act_push g a := by
    have e : (z.pushSlot (.clear _)).pt b = b := Tray.moreSlot_id_pt ..
    rw [e]
    exact w.pt_more g a b
  test_push t a := by
    have e : (z.pushSlot (.clear _)).pt b = b := Tray.moreSlot_id_pt ..
    rw [e]
    exact (w.test_pt hx hz hy t a b).symm
  flow g := (w.more g).flow_right _
  flow_test t := w.flow_sensor hx hz hy t _
  linear g := (w.apart.runs_right (w.more g).stack _).linear
  linear_test t := w.linear hx hz hy t _


variable {hx hy hx' hy'}

theorem stack_trace
    {f : x.slotF p ⟶ x'.slotF p} {f' : y.slotF p ⟶ y'.slotF p}
    {g : Tray.Tip x x' p} {g' : Tray.Tip y y' p}
    {k : ℕ} (hk : k ≠ 0)
    (h : hx.TraceF hx' (k • f) g)
    (h' : hy.TraceF hy' (k • f') g')
    (c : ∀ i n a b, (w.sensor hx hz hy (probe% W p i n) a b).ap (g' i n) =
      w'.sensor hx' hz hy' (probe% W p i n) (a.ap (g i n)) b) :
    (w.more (Glass.towerPlus _ p)).stack.NatRel
      (w'.more (Glass.towerPlus _ p)).stack f (𝟙 _) f' := by
  refine Stack.natRel_pt (L.raysLeft M) (L.raysRight M)
    (hy'.blank.push _).pm.toIsWeak
    (hx.blank.push _).pm.spannedHigh (hz.blank.push _).pm.spannedHigh
    (hx'.blank.push _).pm.spannedHigh (hz.blank.push _).pm.spannedHigh ?_
  intro a b
  rw [Pt.ap_id]
  have m := (hy'.blank.push (.towerPlus _ p)).pm
  have r₁ := (w.apart.runs_left (w.more (Glass.towerPlus _ p)).stack a)
  have r₂ := (w'.apart.runs_left (w'.more (Glass.towerPlus _ p)).stack (a.ap f))
  refine Pt.eq_rebase (z.pushSlot (.towerPlus _ p)) hz.scan.pm.spannedHigh
    m.toIsWeak m.spannedHigh (r₁.flow.trans (Pt.flow_ap _ _)) (r₁.linear.ap _)
    r₂.flow r₂.linear ?_ b
  intro b
  exact (w.sleeve hx hz hy b).of_traceF (w'.sleeve hx' hz hy' b)
    hk h h'
    (fun _ _ e => congrArg (fun d => L.joinMap M d _) e)
    (fun i n a => c i n a _)
    a

def base {g} (v : L.QWeft M g x z y) (hx : x.Solid) (hz : z.Solid) (hy : y.Solid) :
    L.QWeft M (.clear _) x z y :=
  ⟨v.toWeft, hx.blank, hz.blank, hy.blank, v.cuts⟩

end Limb.QWeft

namespace Ward
open scoped ObjLinear Kronecker
open Module

variable {V : Primary} {c : ℝ} {ps : List (Cut W.T)}

section Left
variable {x : L.I} {qs : List (Cut L.wx.T)}

section
variable (h : L.wx.Ward qs x c) (k : W.Ward ps (L.e x) c)
variable (r : L.wx.Rear) (s : W.Rear) {Y : M.wx.Tray} (o : Y.Solid)
variable (w : L.QWeft M (.clear _) (r.back qs) Y (s.back ps))
    (v : L.QWeft M (.clear _) (r.front qs V x c) Y (s.front ps V (L.e x) c))
variable (t : ∀ i a b z, v.pair i (r.pair V x c i (a,b),z) = s.pair V (L.e x) c i (a,w.pair i (b,z)))
variable (u : V.obj.ι → Brume p)

include t

private lemma pattern (i : W.α) :
    (s.stencil (L.e x) c u i).submatrix (w.pair i) (v.pair i) =
      r.stencil x c u i ⊗ₖ 1 := by
  ext ⟨b,z⟩ ⟨d,z'⟩
  obtain ⟨⟨a,b'⟩,rfl⟩ := (r.pair V x c i).surjective d
  rw [Matrix.submatrix_apply, t, Rear.stencil_pair, Matrix.kroneckerMap_apply,
    Rear.stencil_pair, Matrix.one_apply]
  by_cases z = z' <;> simp [*]


private lemma pattern_probe (i : W.α) (n : ℕ) (a b) :
    (v.sensor (h.front r V) o (k.front s V) (probe% W p i n) a b).ap (k.sound s u i n) =
      w.sensor (h.back r) o (k.back s) (probe% W p i n) (a.ap (h.sound r u i n)) b :=
  (L.probe (probe% W p i n)).sense.woven_tints _ _ _ _ _
    (v.desc (h.front r V) o (k.front s V) _) (w.desc (h.back r) o (k.back s) _)
    (v.w i) (w.w i) ((h.front r V).regSense _) ((h.back r).regSense _) (o.regSense _)
    ((v.core_solid (k.front s V)).regSense _) ((w.core_solid (k.back s)).regSense _)
    (h.sound_at _) (k.sound_at _)
    (h.tints_sound r u i n) (k.tints_sound s u i n) (pattern r s w v t u i) a b

include o in
private lemma stack_row (l : Dual ℚ_[p] (V.dR p)) :
    (v.more (Glass.towerPlus _ p)).stack.NatRel (w.more (Glass.towerPlus _ p)).stack
      ((h.jetRear r V p).row l) (𝟙 _) ((k.jetRear s V p).row l) := by
  obtain ⟨d,hd,u,f,g⟩ := h.common_sound r k s l
  exact v.stack_trace w o (hx := h.front r V) (hx' := h.back r) (hy := k.front s V)
    (hy' := k.back s) hd f g (pattern_probe h k r s o w v t u)

end

theorem stack_row_left_impl (h : L.wx.Ward qs x c) (k : W.Ward ps (L.e x) c)
    (r : L.wx.Rear) (s : W.Rear)
    {Y : M.wx.Tray} (o : M.wx.Orderly Y.ps)
    (p : Nat.Primes)
    (w : L.QWeft M (.towerPlus _ p)
      (L.wx.shelf qs r.word) Y (W.shelf ps s.word))
    (v : L.QWeft M (.towerPlus _ p)
      (L.wx.shelf qs (r.voice V x c)) Y (W.shelf ps (s.voice V (L.e x) c)))
    (t : ∀ i a b z, v.pair i (r.pair V x c i (a,b),z) = s.pair V (L.e x) c i (a,w.pair i (b,z)))
    (l : Module.Dual ℚ_[p] (V.dR p)) :
    v.stack.NatRel w.stack ((h.jetRear r V p).row l) (𝟙 _) ((k.jetRear s V p).row l) := by
  have z : Y.Solid := o w.right
  exact stack_row h k r s z (w.base (h.back r) z (k.back s))
    (v.base (h.front r V) z (k.front s V)) t l

end Left


section Right
variable {x : M.I} {qs : List (Cut M.wx.T)}

theorem stack_row_right_impl (h : M.wx.Ward qs x c) (k : W.Ward ps (M.e x) c)
    (r : M.wx.Rear) (s : W.Rear)
    {Y : L.wx.Tray} (o : L.wx.Orderly Y.ps)
    (p : Nat.Primes)
    (w : L.QWeft M (.towerPlus _ p)
      Y (M.wx.shelf qs r.word) (W.shelf ps s.word))
    (v : L.QWeft M (.towerPlus _ p)
      Y (M.wx.shelf qs (r.voice V x c)) (W.shelf ps (s.voice V (M.e x) c)))
    (t : ∀ i a b z, v.pair i (z,r.pair V x c i (a,b)) = s.pair V (M.e x) c i (a,w.pair i (z,b)))
    (l : Module.Dual ℚ_[p] (V.dR p)) :
    v.stack.NatRel w.stack (𝟙 _) ((h.jetRear r V p).row l) ((k.jetRear s V p).row l) := by
  exact (v.natRel_swap w).mp
    (stack_row_left_impl h k r s o p w.swap v.swap t l)
end Right

end Ward
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.WX
