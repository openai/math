module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Numeric.ZX.Transfer

/-!
# Spread of cycles

Any witness to realizability can be deformed — more precisely:
expressed using parameters, then specialized — through the predicate
`Patch.drawn`. We don't start with a scheme of cycles, or show
continuity/flatness with respect to the parameters. We use two tricks:

* Continuity and the other requirements are first-order in the data,
  so we have algebraic specialization by real quantifier elimination.
* Because we keep the stencil fixed, nothing has to be proved to see
  that the readout (in applications, the class) stays constant.
-/

set_option autoImplicit false

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Numeric.ZX

open BSDSpec.Trace.Cycles
open Coords

variable {n m N k r : ℕ}

/-! ### Semialgebraicity of admissible parameters -/

private lemma saSimplex : SA (simplex (k := k)) := by
  unfold simplex
  apply SA.and
  · apply SA.allFin; intro i
    exact Reg.zero.le (Reg.self.app i)
  · exact (Reg.sum _ (fun i ↦ Reg.self.app i)).eq Reg.one

private lemma faceReg (i : Fin (m + 1)) : Reg (face i) := by
  apply Reg.pi
  intro j
  induction j using Fin.succAboveCases i <;> simp [face]
  · exact Reg.zero
  · exact Reg.self.app _

variable {X : Type} [Coords X]

private lemma cornerReg (i : Fin (m + 1)) : Reg (fun _ : X ↦ corner i) := by
  apply Reg.pi
  intro j
  unfold corner
  split
  · exact Reg.one
  · exact Reg.zero

private lemma saNear {a b c : X → ℝ} (ha : Reg a) (hb : Reg b) (hc : Reg c) :
    SA (fun x ↦ near (a x) (b x) (c x)) :=
  (hb.lt (hc.add ha)).and (hc.lt (hb.add ha))

private lemma coordsReg (j : Fin N × Bool) : Reg (realCoords j) :=
  (Reg.self (X := Vec N)).coord j

open Reg (fst snd)

private lemma saValid {g : X → Graph m N}
    (hg : SA (fun x : X × (Bary m × Vec N) ↦ g x.1 x.2)) :
    SA (fun x ↦ valid (g x)) := by
  unfold valid
  apply SA.and
  · refine SA.all ((saSimplex.comp snd).imp (SA.ex ?_))
    exact hg.comp (fst.prev.pair (snd.prev.pair snd))
  · refine SA.all ((Reg.zero.lt snd).imp (SA.ex ((Reg.zero.lt snd).and ?_)))
    apply SA.all; apply SA.all; apply SA.all; apply SA.all
    apply SA.imp (saSimplex.comp snd.prev.prev.prev)
    apply SA.imp (saSimplex.comp snd.prev.prev)
    apply SA.imp
    · apply SA.allFin; intro i
      exact saNear snd.prev.prev.prev.prev
        (snd.prev.prev.prev.app i) (snd.prev.prev.app i)
    apply SA.imp
    · exact hg.comp (fst.prev.prev.prev.prev.prev.pair (snd.prev.prev.prev.pair snd.prev))
    apply SA.imp
    · exact hg.comp (fst.prev.prev.prev.prev.prev.pair (snd.prev.prev.pair snd))
    apply SA.allFin; intro j
    exact saNear snd.prev.prev.prev.prev.prev ((coordsReg j).comp snd.prev) ((coordsReg j).comp snd)

private lemma saGlued {C : Stencil n m} {g : X → Fin C.count → Graph m N}
    (hg : ∀ s, SA (fun x : X × (Bary m × Vec N) ↦ g x.1 s x.2)) :
    SA (fun x ↦ glued C (g x)) := by
  unfold glued
  apply SA.allFin; intro e
  apply SA.all; apply SA.all; apply SA.all
  apply SA.imp (saSimplex.comp snd.prev.prev)
  apply SA.imp
  · exact (hg _).comp (fst.prev.prev.pair (((faceReg _).comp snd.prev.prev).pair snd.prev))
  apply SA.imp
  · exact (hg _).comp (fst.prev.prev.pair (((faceReg _).comp snd.prev.prev).pair snd))
  apply SA.allFin; intro i; apply SA.allFin; intro j
  exact ((snd.prev.app i).mulC (snd.app j)).eqC ((snd.prev.app j).mulC (snd.app i))

private lemma polyReg {f : Vec N → ℂ} (hf : Poly zCoord algC f) : Reg f := by
  induction hf with
  | var i => exact Reg.self.app i
  | const hc => exact Reg.constC hc
  | add _ _ h k => exact h.addC k
  | mul _ _ h k => exact h.mulC k

private lemma semiSA {p : Vec N → Prop} (hp : Semi realCoords algR p) : SA p := by
  induction hp with
  | atom hf => exact Reg.lt (fun _ ↦ hf) Reg.zero
  | neg _ h => exact h.neg
  | meet _ _ h k => exact h.and k

private lemma saPoint (P : Patch n) : SA P.point := by
  unfold Patch.point
  apply SA.and
  · apply SA.neg
    simp only [funext_iff, Pi.zero_apply]
    apply SA.allFin; intro i
    exact (Reg.self.app i).eqC Reg.zeroC
  · apply SA.allFin; intro i; apply SA.all
    apply Reg.eqC _ Reg.zeroC
    apply (polyReg (P.equations_poly i)).comp
    exact Reg.pi fun j ↦ snd.mulC (fst.app j)

private lemma saSupport {P : Patch n} {Y : X → Fin k → Vec P.N → ℂ}
    (hy : ∀ i, Reg (fun x : X × Vec P.N ↦ Y x.1 i x.2)) :
    SA (fun x : X × Vec P.N ↦ P.support (Y x.1) x.2) := by
  unfold Patch.support
  apply SA.and ((saPoint P).comp snd)
  apply SA.allFin; intro i; apply SA.all
  have hv : Reg (fun x : (X × Vec P.N) × ℂ ↦ (x.1.1, fun j ↦ x.2 * x.1.2 j)) :=
    fst.prev.pair (Reg.pi fun j ↦ snd.mulC (snd.prev.app j))
  exact ((hy i).comp hv).eqC Reg.zeroC

private lemma saDim {P : Patch n} {Y : X → Fin k → Vec P.N → ℂ}
    (hy : ∀ i, Reg (fun x : X × Vec P.N ↦ Y x.1 i x.2)) :
    SA (fun x ↦ P.dimLE (Y x) r) := by
  unfold Patch.dimLE
  apply SA.ex; apply SA.all
  apply SA.imp ((saSupport (P := P) hy).comp (fst.prev.pair snd))
  apply SA.exFin; intro i
  apply SA.neg
  exact (Reg.sumC _ (fun j ↦ ((snd.prev.app i).app j).mulC (snd.app j))).eqC Reg.zeroC

private lemma saDrawn {P : Patch n} {C : Stencil n (2 * r)}
    {Y : X → Fin k → Vec P.N → ℂ} {g : X → Fin C.count → Graph (2 * r) P.N}
    (hy : ∀ i, Reg (fun x : X × Vec P.N ↦ Y x.1 i x.2))
    (hg : ∀ s, SA (fun x : X × (Bary (2 * r) × Vec P.N) ↦ g x.1 s x.2)) :
    SA (fun x ↦ P.drawn C (Y x) (g x)) := by
  unfold Patch.drawn
  apply SA.and (saDim (P := P) hy)
  apply SA.and
  · apply SA.allFin; intro s
    exact saValid (hg s)
  apply SA.and (saGlued (C := C) (g := g) hg)
  apply SA.and
  · apply SA.allFin; intro s
    apply SA.all; apply SA.all
    apply SA.imp (saSimplex.comp snd.prev)
    apply SA.imp ((hg s).comp (fst.prev.pair (snd.prev.pair snd)))
    exact ((saSupport (P := P) hy).comp (fst.prev.pair snd)).and
      ((semiSA (P.box_semi _)).comp snd)
  · apply SA.allFin; intro s; apply SA.allFin; intro i
    apply SA.all
    exact ((hg s).comp (fst.pair ((cornerReg i).pair snd))).imp
      ((semiSA (P.tag_semi _)).comp snd)

/-! ### Simultaneous parameterization

Use a tuple indexed by ℝ so coefficients can themselves name parameters.
The identity function is the initial (given) parameter assignment.
-/

private abbrev Params := ℝ → ℝ

private lemma liftEqn (b : Bool) {F : ℂ → Prop} {f : Vec N → ℂ} (hf : Poly zCoord F f) :
    ∃ g : Params → Vec N → ℂ, g id = f ∧
      Reg (fun x : Params × Vec N ↦ g x.1 x.2) ∧
      ∀ a, (∀ i, algR (a i)) → Poly zCoord (fun c => b = true → algC c) (g a) := by
  induction hf with
  | var i =>
    exact ⟨fun _ ↦ zCoord i, rfl, snd.app i, fun _ _ ↦ .var i⟩
  | @const c _ =>
    refine ⟨fun a _ ↦ ⟨a c.re, a c.im⟩, rfl, ?_, ?_⟩
    · exact Reg.complex (fst.app _) (fst.app _)
    · exact fun a ha ↦ .const (fun _ ↦ ⟨ha _, ha _⟩)
  | add _ _ h k =>
    obtain ⟨g, rfl, r, p⟩ := h
    obtain ⟨g', rfl, r', p'⟩ := k
    exact ⟨fun a x ↦ g a x + g' a x, rfl, r.addC r', fun a ha ↦ .add (p a ha) (p' a ha)⟩
  | mul _ _ h k =>
    obtain ⟨g, rfl, r, p⟩ := h
    obtain ⟨g', rfl, r', p'⟩ := k
    exact ⟨fun a x ↦ g a x * g' a x, rfl, r.mulC r', fun a ha ↦ .mul (p a ha) (p' a ha)⟩

private lemma liftAtom {f : Bary m × Vec N → ℝ}
    (hf : Poly graphCoords (fun _ => True) f) :
    ∃ g : Params → Bary m × Vec N → ℝ, g id = f ∧
      Reg (fun x : Params × (Bary m × Vec N) ↦ g x.1 x.2) ∧
      ∀ a, Poly graphCoords (fun _ => True) (g a) := by
  induction hf with
  | var i =>
    refine ⟨fun _ ↦ graphCoords i, rfl, ?_, fun _ ↦ .var i⟩
    rcases i with i | i
    · exact (fst.comp snd).app i
    · exact (coordsReg i).comp (snd.comp snd)
  | @const c _ =>
    exact ⟨fun a _ ↦ a c, rfl, fst.app _, fun _ ↦ .const trivial⟩
  | add _ _ h k =>
    obtain ⟨g, rfl, r, p⟩ := h
    obtain ⟨g', rfl, r', p'⟩ := k
    exact ⟨fun a x ↦ g a x + g' a x, rfl, r.add r', fun a ↦ .add (p a) (p' a)⟩
  | mul _ _ h k =>
    obtain ⟨g, rfl, r, p⟩ := h
    obtain ⟨g', rfl, r', p'⟩ := k
    exact ⟨fun a x ↦ g a x * g' a x, rfl, r.mul r', fun a ↦ .mul (p a) (p' a)⟩

private lemma liftGraph {f : Graph m N}
    (hf : Semi graphCoords (fun _ => True) f) :
    ∃ g : Params → Graph m N, g id = f ∧
      SA (fun x : Params × (Bary m × Vec N) ↦ g x.1 x.2) ∧
      ∀ a, Semi graphCoords (fun _ => True) (g a) := by
  induction hf with
  | atom h =>
    obtain ⟨g, rfl, r, p⟩ := liftAtom h
    exact ⟨fun a x ↦ g a x < 0, rfl, r.lt Reg.zero, fun a ↦ .atom (p a)⟩
  | neg _ h =>
    obtain ⟨g, rfl, r, p⟩ := h
    exact ⟨fun a x ↦ ¬ g a x, rfl, r.neg, fun a ↦ .neg (p a)⟩
  | meet _ _ h k =>
    obtain ⟨g, rfl, r, p⟩ := h
    obtain ⟨g', rfl, r', p'⟩ := k
    exact ⟨fun a x ↦ g a x ∧ g' a x, rfl, r.and r', fun a ↦ .meet (p a) (p' a)⟩

/-! ### Specialize -/

lemma spread (P : Patch n) (r : ℕ) (C : Stencil n (2 * r)) (b b' : Bool) :
    P.realizes b r C → P.realizes b' r C := by
  rintro ⟨k, Y, g, hy, hg, ok⟩
  choose Z Z0 Zreg Zspec using fun i ↦ liftEqn b' (hy i)
  choose h h0 hsa hspec using fun s ↦ liftGraph (hg s)
  let good : Params → Prop := fun a ↦ P.drawn C (fun i ↦ Z i a) (fun s ↦ h s a)
  have sa : SA good := saDrawn Zreg hsa
  have start : good id := by simpa [good, Z0, h0]
  obtain ⟨a, ok', ha⟩ := sa.point ⟨_, start⟩
  exact ⟨k, _, _, fun i ↦ Zspec i a ha, fun s ↦ hspec s a, ok'⟩

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Numeric.ZX
