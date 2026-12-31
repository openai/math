module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPU.CkSignals
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPU.PacketDefs
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Cc.Mix
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.EAlg.Reduced.Reduced

/-!
# What we use of the actual physical quartic source

For arms already signed, this internal operator is multilinear. We
give chamber and more local window rules. In particular, despite
using the retarded inverse in making the operator, only data at the
same point (through narrow packet resolution) enter its frequency
rule.

For computing at gates, we don't prescribe a parametrix; we let the
caller do its own WKB expansion, exhibiting approximately solved
equations just on a small patch around a query point. See Ck3,
Cn4 and Cs3.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPU

set_option autoImplicit false

@[expose] public section
noncomputable section

open scoped VacuumCollapse.Extensions.Matrix
open Ultra Param EAlg WJ
open scoped ContDiff Matrix.Norms.Elementwise FastInstances FastInstances.Elementwise

sb_fix_matrix

@[upar_def] def rootFee : Hy ℝ := giant 1183

/-- Inputs allowed on a window. -/
def RootWindow [Clock] [Scale] (c : Hy ℝ) (w : Hy Terms) : Prop :=
  ∃ d : Hy ℝ, Std YY d ∧
    ∀ (x : Hy (V 4)), InCh x → NearTime c (x 0) →
      ∀ j : Fin 4, Typed 1 d (w j) x ∧ Ev (ContDiffAt ℝ ∞ (w j) x)

variable [Clock] [Drum]

/-- Actual mixed source on slot `s`, given a candidate for each proper slot. -/
def rootMixed : Hy (Fld → (Finset (Fin 4) → CFld) → Finset (Fin 4) → CFld) :=
  fun n v s x =>
    Cc.mix (fun k i j => (Cc.taylor Reduced.form (state (Z n) x) k i j : ℂ))
      (fun t => Cc.coords (j2 (v t) x)) s 1

/-- A local WKB ansatz through order three on the proper slots. -/
structure RootModel [Scale] (n : Hy Fld) (w : Hy Terms)
    (v : Hy (Finset (Fin 4) → CFld)) (x : Hy (V 4)) : Prop where
  reg (s : Finset (Fin 4)) : s.Nonempty → s.card < 4 →
    ∀ y : Hy (V 4), Mic 0.1 x y → Ev (ContDiffAt ℝ ∞ (v s) y)
  leaf (j : Fin 4) :
    ∀ y : Hy (V 4), Mic 0.1 x y →
      Typed 1 (-1000) (v {j}) y ∧
      ‖w j y - v {j} y‖ ≲[sub] hh ^ (1.993 * (A : ℝ))
  equation (s : Finset (Fin 4)) : 2 ≤ s.card → s.card < 4 →
    ∀ y : Hy (V 4), Mic 0.1 x y →
      ‖(lc n y).toComplex.resid (j2 (v s) y) - rootMixed n v s y‖
        ≲[sub] hh ^ (1.993 * (A : ℝ))
  oscillation (s : Finset (Fin 4)) : 2 ≤ s.card → s.card < 4 →
    ∃ (h p q : Hy ℝ) (φ : Hy (V 4 → ℝ)) (a : Hy CFld),
      (Ev (0 < h)) ∧ h ≐[sub] hh ∧ Std YY p ∧ Std YY q ∧
      (Ev (0.7 ≤ p ∧ 0 ≤ q ∧ q ≤ 0.02 ∧ p + q < 1)) ∧
      ∀ y : Hy (V 4), Mic 0.1 x y →
        Typed 0 0 φ y ∧ Typed p (-1000) a y ∧
        (Ev (v s y = Micro.cis (φ y / h) • a y)) ∧
        hh ^ q ≲[sub] bil (lc n y).1 (grad φ y) (grad φ y)

class RootOK [Quartic] : Prop where
  multilinear :
    Ev (∀ n, ∃ m : MultilinearMap ℂ (fun _ : Fin 4 => CFld) CFld, qRoot n = m)

  cost {n : Hy Fld} {w : Hy Terms} {d : Hy (Fin 4 → ℝ)} :
    ValidN n → (∀ j : Fin 4, Std YY (d j)) → (∀ j : Fin 4, Ch 1 (d j) (w j)) →
    Ch 1 ((∑ j, d j) - rootFee) (qRoot n w)

  path [Scale] {c d : Hy ℝ} (hc : Alive c) (hd : Std YY d)
      {n : Hy (ℝ → Fld)} {w : Hy (ℝ → Terms)} :
    (∀ t : Hy ℝ, Lim t → ValidN (n t) ∧ SignalBall d (w t)) →
    ChPath c n → SignalPath c w →
    ChPath c (fun t => qRoot (n t) (w t))

  point [Scale] {x : Hy (V 4)} {n : Hy Fld} {w : Hy Terms} {d : Hy (Fin 4 → ℝ)} :
    InCh x → ValidN n → RootWindow (x 0) w →
    (∀ j : Fin 4, Std YY (d j)) →
    (∀ y : Hy (V 4), Mic (1/3) x y → ∀ j : Fin 4, ‖w j y‖ ≲[sub] hh ^ d j) →
    Typed 1 ((∑ j, d j) - rootFee) (qRoot n w) x ∧
      Ev (ContDiffAt ℝ ∞ (qRoot n w) x)

  narrow [Scale] {b : Hy Beam} {d : Hy ℝ} {n : Hy Fld} {w : Hy Terms} :
    InCh b.x → ValidN n → RootWindow b.time w →
    Std YY d → Narrow (qRoot n w) b d →
    ∃ (k : Hy (Fin 4 → V 4)) (p : Hy (Fin 4 → ℝ)),
      (∀ j : Fin 4, Std YY (p j)) ∧ Ev (∑ j, k j = b.k) ∧
      Ev (∑ j, p j ≤ d + rootFee) ∧
      ∀ j : Fin 4, Narrow (w j) ⟨b.x, k j⟩ (p j)

  approx [Scale] {x : Hy (V 4)} {n : Hy Fld} {w : Hy Terms} {d : Hy ℝ}
      (v : Hy (Finset (Fin 4) → CFld)) :
    InCh x → ValidN n → Std YY d → SignalBall d w → RootModel n w v x →
    ‖qRoot n w x - rootMixed n v Finset.univ x‖ ≲[sub] hh ^ (1.991 * (A : ℝ))

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPU
