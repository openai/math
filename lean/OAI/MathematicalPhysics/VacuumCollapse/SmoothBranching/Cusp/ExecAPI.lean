module

import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Param.CalTurfArith
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.StabCuspPlayer
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ExecSession
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.VJet

/-!
# Executing cusp formulas: API

Two regimes:

* At either precision, finite-jet algebra for headers, and access to
  every coefficient of center words, even when the depth bound isn't
  standard at that precision.
* At high precision, full lens readout and playback. The differentiation
  orders needed here are standard at this precision.

As elsewhere `Comp` includes both execution and coherence uses. See V.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Cusp

set_option autoImplicit false
@[expose] public section
noncomputable section

open scoped VacuumCollapse.Extensions.Matrix Ultra.UPar

open SmoothBranching.Frame Weyl EAlg Ultra Feas Param CPU
open scoped Matrix Matrix.Norms.Elementwise
open scoped FastInstances FastInstances.Elementwise
open scoped FastInstances.Normed Cusp.Fast Weyl.Fast
sb_fix_matrix

/-- Parameter assumptions for the execution lemmas. -/
structure GoodTurf (θ : Hy Turf) : Prop where
  valid : Ev θ.Valid
  std : Std YY θ
  head : Std ReaderLvl θ.a

structure ViewComp [Session] (p : Precision) (W : Work)
    {θ : Hy Turf} (w : Vars (View θ)) : Prop where
  g : Comp (plan p) W w.g
  ζ : Comp (plan p) W w.ζ
  screen : Comp (plan p) W w.screen
  lor : Comp (plan p) W w.lor
  gauge : Comp (plan p) W w.gauge
  back : Comp (plan p) W w.back
  jac : Comp (plan p) W w.jac
  mixed : Comp (plan p) W w.mixed
  thick : Comp (plan p) W w.thick
  ρ : Comp (plan p) W w.ρ
  π : Comp (plan p) W w.π
  bare : Comp (plan p) W w.bare
  Z : Comp (plan p) W w.Z
  J : Comp (plan p) W w.J

class ViewExec : Prop where
  view [Session] {p : Precision} {W : Work} {θ : Hy Turf} (hθ : GoodTurf θ)
      {w : Vars (View θ)} (hw : Comp (plan p) W w)
      (h : ∀ [Point], Active W → VWarm YY View.Fine w) :
    ViewComp p W w

class CenterExec : Prop where
  row [Session] {p : Precision} {W : Work} {θ : Hy Turf} (hθ : GoodTurf θ)
      {w : Vars (View θ)} (hw : Comp (plan p) W w)
      (h : ∀ [Point], Active W → VWarm YY View.Fine w)
      (k : Hy ℕ) (m : Hy Mono) :
    Comp (plan p) W ((w.row k).coeff m)
  center [Session] {p : Precision} {W : Work} {θ : Hy Turf} (hθ : GoodTurf θ)
      {w : Vars (View θ)} (hw : Comp (plan p) W w)
      (h : ∀ [Point], Active W → VWarm YY View.Fine w)
      (m : Hy Mono) :
    Comp (plan p) W (w.center.coeff m)
  dcenter [Session] {p : Precision} {W : Work} {θ : Hy Turf} (hθ : GoodTurf θ)
      {w : Vars (View θ)} (hw : Comp (plan p) W w)
      (h : ∀ [Point], Active W → VWarm YY View.Fine w)
      {v : Vars (View θ)} (hv : Comp (plan p) W v) (m : Hy Mono) :
    Comp (plan p) W ((w.dcenter v).coeff m)

class CookExec [Engine] : Prop where
  field [Session] {W : Work} {θ : Hy Turf} (hθ : GoodTurf θ)
      {a : Vars (Readout θ)} (ha : Comp (plan .high) W a)
      (h : ∀ [Point], Active W → VWarm YY Lens.Fine a) :
    Comp (plan .high) W (cook a)

class ActExec : Prop where
  act [Session] {W : Work} {m n : Type} [Fintype m] [Fintype n]
      {d : Hy ℕ} (hd : Std YY d)
      {A : Var (WOp m n)} (ha : Here W (A.depth ≤ d))
      (hac : ∀ j : Hy Mono, Comp (plan .high) W (A.coeff j))
      {f : Var (Profile n)}
      (hf : ∀ ⦃U⦄, U ⊒[model] W →
        ∀ x : Var (V 3), Comp (plan .high) U x → Comp (plan .high) U (f x))
      (hb : ∀ [Point], Active W → size (4 * d + 10) f ≲[(plan .high).poly] 1)
      {x : Var (V 3)} (hx : Comp (plan .high) W x) :
    Comp (plan .high) W (A.act (Dv d f) x)

/-- High-precision access to a uniformly bounded-growth tape. Require
only access at an intermediate primitive order. -/
structure TapeAccess [Session] (θ : Hy Turf) (P R : Hy ℝ)
    (W : Work) (p : Var (ℤ → Page)) : Prop where
  access : ∀ ⦃U⦄, U ⊒[model] W →
    ∀ (j : Var ℤ) (x : Var (V 3)),
      Comp (plan .high) U (E := ℝ) j → Comp (plan .high) U x →
      Comp (plan .high) U (Dv (θ.L/2) (p j) x)
  size : ∀ [Point], Active W →
    ∃ c : Hy ℝ, Ev (tape θ P 0 R p c) ∧ c ≲[(plan .high).poly] 1

class EmitExec [Engine] : Prop where
  play [Session] {W : Work} {θ : Hy Turf} (hθ : GoodTurf θ)
      {cut P R : Hy ℝ} (hs : Std YY (cut, P, R)) (hP : Ev (0 < P)) (hR : Ev (0 < R))
      (hc : Comp (plan .high) W cut)
      (hPc : Comp (plan .high) W P)
      {w : Vars (View θ)} (hw : Comp (plan .high) W w)
      (h : ∀ [Point], Active W → VWarm YY (fun v => v.Well cut) w)
      {p : Var (ℤ → Page)} (hp : TapeAccess θ P R W p)
      {z : Var (V 4)} (hz : Comp (plan .high) W z) :
    Comp (plan .high) W (emit θ cut P p (z, w))

lemma goodTurf : GoodTurf turf :=
  ⟨Param.turf_valid, Param.std_turf.mono (by decide), by upar⟩

lemma TapeAccess.mono [Session] {θ : Hy Turf} {P R : Hy ℝ} {W U} {p}
    (hp : TapeAccess θ P R W p) (h : U ⊒[model] W) :
    TapeAccess θ P R U p :=
  ⟨fun _ h' => hp.access (h'.trans h), fun a => hp.size (a.up h)⟩

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Cusp
