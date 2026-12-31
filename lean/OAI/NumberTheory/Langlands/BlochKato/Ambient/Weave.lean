module

public import OAI.NumberTheory.Langlands.BlochKato.Ambient.Stabilize
public import OAI.NumberTheory.Langlands.PosReal
import OAI.NumberTheory.Langlands.EntropyGeoMetric
import OAI.NumberTheory.Langlands.EN.GeoBasic
import OAI.NumberTheory.Langlands.Mark.Register
import OAI.NumberTheory.Langlands.Mark.Carries

/-!
# Weave a line on markers via placed states
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.Ambient

open ArithmeticIntersections.Packet Mark EN Lab

variable {X : Type} [MetricSpace X] [Zero X] [MulAction Sym X] [MulAction Circuit X]
variable {A B : Lab finiteKit}

/-- Placing states with scale, as preparation for stabilization. -/
structure Weave (tensor : X → X → X) (G : Geo finiteKit) (d : PosReal) where
  app {A : Lab finiteKit} : Place A → State G A → X
  dist_app {A : Lab finiteKit} (p) (x y : State G A) : dist (app p x) (app p y) = d * dist x y
  zero {A : Lab finiteKit} (p : Place A) : app p 0 = 0
  on {A : Lab finiteKit} (p : Place A) (x : State G A) : On p.wires (app p x)
  sends {A : Lab finiteKit} {p q : Place A} {c} : p.Sends q c → ∀ x, c • app p x = app q x
  relabel {A B : Lab finiteKit} (p : Place A) (e : Gate A B) (x) :
    app (p.trans e.toEquiv) (push e x) = app p x
  tens {A B : Lab finiteKit} (p : Place A) (q : Place B) (h) (x y) :
    app (p.prod q h) (x ⊗ₑ y) = tensor (app p x) (app q y)

namespace Weave

variable {tensor : X → X → X} {G : Geo finiteKit} {d : PosReal} (w : Weave tensor G d)

theorem app_gate (p : Place A) (f : Gate A A) (x) :
    p.gate f.toEquiv • w.app p x = w.app p (push f x) := by
  nth_rw 1 [← w.relabel p f x]
  exact w.sends (p.sends_gate _) _

theorem app_anchor (p : Place A) (q : Place B) (h : p.wires = q.wires) (t) :
    w.app p (anchor G A t) = w.app q (anchor G B t) := by
  obtain ⟨e,rfl⟩ := p.exists_trans q h
  let f : Gate A B := ⟨e,trivial⟩
  rw [← w.relabel p f, push_anchor]

def line (s : Set Wire) (t : ℝ) : X :=
  Classical.epsilon fun z => ∃ (A : Lab finiteKit) (p : Place A), p.wires = s ∧
    w.app p (anchor G A (t/d)) = z

theorem line_wires (p : Place A) (t) :
    w.line p.wires t = w.app p (anchor G A (t/d)) := by
  have h : ∃ (B : Lab finiteKit) (q : Place B), q.wires = p.wires ∧
      w.app q (anchor G B (t/d)) = w.line p.wires t :=
    Classical.epsilon_spec (p := fun z => ∃ (B : Lab finiteKit) (q : Place B),
      q.wires = p.wires ∧ w.app q (anchor G B (t/d)) = z) ⟨_,A,p,rfl,rfl⟩
  obtain ⟨_,q,h,e⟩ := h
  exact e.symm.trans (w.app_anchor q p h _)

variable {s t : Set Wire}

theorem line_on (a) (hs : IsReg s) : On s (w.line s a) := by
  obtain ⟨_,p,rfl⟩ := hs.exists_place
  rw [line_wires]
  exact w.on ..

theorem line_zero (hs : IsReg s) : w.line s 0 = 0 := by
  obtain ⟨_,p,rfl⟩ := hs.exists_place
  rw [line_wires, zero_div, anchor_zero, w.zero]

theorem dist_line (a b) (hs : IsReg s) :
    dist (w.line s a) (w.line s b) = |a-b| * dist (w.line s 1) 0 := by
  obtain ⟨_,p,rfl⟩ := hs.exists_place
  rw [line_wires, line_wires, line_wires, ← w.zero p,
    dist_app, dist_app, dist_anchor, dist_anchor_zero, ← sub_div, abs_div, abs_div, abs_one]
  ring

theorem line_tensor (a) (hs : IsReg s) (ht : IsReg t) (h : Disjoint s t) :
    w.line (s ∪ t) a = tensor (w.line s a) (w.line t a) := by
  obtain ⟨A,p,rfl⟩ := hs.exists_place
  obtain ⟨B,q,rfl⟩ := ht.exists_place
  exact (w.line_wires (A := A.prod B) (p.prod q h) a).trans (by
    rw [anchor_prod, w.tens, line_wires, line_wires])

theorem control (c : Circuit) {a b : ℝ} (hs : IsReg s) (ht : IsReg t) (h : Disjoint s t)
    (hc : Moves (s ∪ t) c) (e : ∀ x, Agree s (c x) x) (hle : b ≤ a) :
    c • tensor (w.line s a) (w.line t b) = tensor (w.line s a) (w.line t b) := by
  obtain ⟨A,p,rfl⟩ := hs.exists_place
  obtain ⟨B,q,rfl⟩ := ht.exists_place
  let u : Place (A.prod B) := p.prod q h
  obtain ⟨f,rfl⟩ := u.exists_gate hc
  let g : Gate (A.prod B) (A.prod B) := ⟨f,trivial⟩
  have hg : ∀ x, (g x).1 = x.1 := by
    intro x
    obtain ⟨y,rfl⟩ := u.surj x
    change (f (u y)).1 = _
    rw [← u.read_gate]
    exact p.eq_iff.mpr (e y)
  rw [line_wires, line_wires, ← w.tens p q h, w.app_gate u g,
    push_anchor_control G g hg (div_le_div_of_nonneg_right hle d.2.le)]

end Weave

namespace Weave

variable {G : Geo finiteKit} {d : PosReal} (M : Ambient X) (w : Weave M.tensor G d)

/-- The ambient lines agree at finite registers. -/
def Aligned : Prop :=
  ∀ {A : Lab finiteKit} (p : Place A) (t), M.line p.wires t = w.app p (anchor G A (t/d))

variable {M w}

theorem pairing (p : Place A) (x y : State G A) :
    pairing (w.app p x) (w.app p y) = (d:ℝ)^2 * pairing x y := by
  unfold Langlands.pairing
  rw [← w.zero p]
  simp only [dist_app]
  ring

theorem parallel (h : w.Aligned M) (p : Place A) (x : State G A) :
    M.Parallel p.wires (w.app p x) := by
  intro a
  rw [h p _, h p _, pairing (M := M), pairing (M := M), pairing_anchor, pairing_anchor]
  ring

variable (M w)

def install (x : State G A) : State M.stab A :=
  Classical.epsilon fun y => ∀ p, M.eval p y = w.app p x

variable {M w}

theorem eval_install (h : w.Aligned M) (hm : M.StabSpec) (p : Place A) (x : State G A) :
    M.eval p (w.install M x) = w.app p x := by
  suffices ∃ y : State M.stab A, ∀ q, M.eval q y = w.app q x from Classical.epsilon_spec this p
  obtain ⟨y,ey⟩ := hm.surj A p _ (w.on p x).2 (parallel h p x)
  refine ⟨y,fun q => ?_⟩
  obtain ⟨_,hc⟩ := p.exists_sends q
  rw [← hm.sends hc y, ey, w.sends hc]

private theorem inj (hm : M.StabSpec) (p : Place A) :
    Function.Injective (M.eval p) :=
  (Isometry.of_dist_eq (hm.dist_eval p)).injective

variable (h : w.Aligned M) (hm : M.StabSpec)
include h hm

theorem dist_install (x y : State G A) :
    dist (w.install M x) (w.install M y) = d * dist x y := by
  obtain ⟨p⟩ := (inferInstance : Nonempty (Place A))
  rw [← hm.dist_eval p, eval_install h hm, eval_install h hm, w.dist_app]

theorem install_zero : w.install M (0 : State G A) = 0 := by
  obtain ⟨p⟩ := (inferInstance : Nonempty (Place A))
  apply inj hm p
  rw [eval_install h hm, zero, hm.zero]

theorem install_anchor (t) :
    w.install M (anchor G A t) = anchor M.stab A (d * t) := by
  obtain ⟨p⟩ := (inferInstance : Nonempty (Place A))
  apply inj hm p
  rw [eval_install h hm, hm.anchor, h p _, mul_div_cancel_left₀ _ d.2.ne']

theorem install_tens (x : State G A) (y : State G B) :
    w.install M (x ⊗ₑ y) = w.install M x ⊗ₑ w.install M y := by
  obtain ⟨q⟩ := (inferInstance : Nonempty (Place B))
  obtain ⟨p,d⟩ := Place.exists_disjoint A (.of_finite q.finite)
  apply inj hm (A := A.prod B) (p.prod q d)
  rw [eval_install h hm, w.tens, hm.tens, eval_install h hm, eval_install h hm]

theorem install_push (e : Gate A B) (x : State G A) :
    w.install M (push e x) = push e (w.install M x) := by
  obtain ⟨p⟩ := (inferInstance : Nonempty (Place B))
  apply inj hm p
  rw [eval_install h hm, hm.push, eval_install h hm,
      ← w.relabel (p.trans e.toEquiv.symm) e]
  congr 1
  ext <;> simp

end Weave

end OAI.NumberTheory.Langlands.BlochKato.Ambient
