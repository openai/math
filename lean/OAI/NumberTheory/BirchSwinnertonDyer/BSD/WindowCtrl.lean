module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Spoke.SpokeCtrl
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Spoke.SpokeOps
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Stars.Window.Control

/-!
# Spoke control in terms of window control
-/

public section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD
open P2 P3.Stars P4 _root_.OAI.NumberTheory.BirchSwinnertonDyer.BSD.Bound
open scoped NNReal

variable {I : Type} {u : I → ℝ} {w w' : I → Spoke}

namespace P4.Spoke.Ctrl

theorem ctrl_window (h : Ctrl u w) :
    Window.Control (fun j : I × GQ => u j.1) (fun j => w j.1 j.2) where
  radius := by
    obtain ⟨_,hl,b⟩ := h.radius
    exact ⟨_, hl.comp Prod.fst, fun _ => b _ _⟩
  deriv k := by
    obtain ⟨_,hl,b⟩ := h.deriv k
    exact ⟨_, hl.comp Prod.fst, fun _ => b _ _⟩

theorem window_at (h : Ctrl u w) (g : I → GQ) :
    Window.Control u (fun i => w i (g i)) :=
  h.ctrl_window.comp (fun i => (i,g i))

theorem of_window (e : ∃ F, ∀ i, (w i).AtLevel F)
    (h : Window.Control (fun j : I × GQ => u j.1) (fun j => w j.1 j.2)) :
    Ctrl u w where
  level := e
  radius := by
    obtain ⟨_,⟨c,_,hl⟩,b⟩ := h.radius
    exact ⟨_, ((Lin.const _ 1).add (Lin.refl u).abs).const_mul c,
      fun i g t ht => (b (i,g) t ht).trans ((le_abs_self _).trans (hl (i,g)))⟩
  deriv k := by
    obtain ⟨_,hl,b⟩ := h.deriv k
    obtain ⟨c,_,hl⟩ := hl.bound
    exact ⟨_, (((Lin.const _ 1).add (Lin.refl u).abs).const_mul c).exp,
      fun i g t => (b (i,g) t).trans ((le_abs_self _).trans (hl (i,g)))⟩

theorem zip (h : Ctrl u w) (h' : Ctrl u w') (f : I → Window → Window → Window)
    (hf : Window.Control (fun j : I × GQ => u j.1)
      (fun j => f j.1 (w j.1 j.2) (w' j.1 j.2))) :
    Ctrl u (fun i g => f i (w i g) (w' i g)) := by
  obtain ⟨F,e⟩ := h.level
  obtain ⟨G,e'⟩ := h'.level
  exact of_window ⟨F ⊔ G, fun i =>
    ((e i).mono le_sup_left).zip ((e' i).mono le_sup_right) _⟩ hf

theorem add (h : Ctrl u w) (h' : Ctrl u w') : Ctrl u (fun i => w i + w' i) :=
  h.zip h' (fun _ => (· + ·)) (h.ctrl_window.add h'.ctrl_window)

theorem mul (h : Ctrl u w) (h' : Ctrl u w') : Ctrl u (fun i => w i * w' i) :=
  h.zip h' (fun _ => (· * ·)) (h.ctrl_window.mul h'.ctrl_window)

theorem smul (h : Ctrl u w) {c : I → ℝ≥0} (hc : ExpLin u (fun i => (c i : ℝ))) :
    Ctrl u (fun i => c i • w i) :=
  h.zip h (fun i a _ => c i • a) (h.ctrl_window.smul (hc.comp Prod.fst))

theorem shift (h : Ctrl u w) {x} (hx : Lin u x) : Ctrl u (fun i => (w i).shift (x i)) :=
  h.zip h (fun i a _ => a.shift (x i)) (h.ctrl_window.shift (hx.comp Prod.fst))

theorem transpose (h : Ctrl u w) : Ctrl u (fun i => (w i).transpose) :=
  of_window (h.level.imp fun _ e i => (e i).transpose)
    (h.ctrl_window.comp (fun j : I × GQ => (j.1,j.2⁻¹))).transpose

end P4.Spoke.Ctrl

namespace P3.Stars.Window.Control

theorem ctrl_spoke {w : I → Window} (h : Control u w) : Spoke.Ctrl u (fun i _ => w i) :=
  .of_window ⟨Classical.ofNonempty, fun _ => .const ..⟩ (h.comp Prod.fst)

theorem single {w : I → Window} (h : Control u w) (F : Level) (γ : I → F.G) :
    Spoke.Ctrl u (fun i => Spoke.single F (γ i) (w i)) := by
  classical
  exact .of_window ⟨F, fun _ => Spoke.atLevel_single⟩
    ((h.comp Prod.fst).ite (.zero _) (fun j => F.res j.2 = γ j.1))

end P3.Stars.Window.Control

end OAI.NumberTheory.BirchSwinnertonDyer.BSD
