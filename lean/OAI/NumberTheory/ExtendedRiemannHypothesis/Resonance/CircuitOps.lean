module

public import OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Circuit

/-!
# Holdings of pulse vectors
-/

@[expose] public section
noncomputable section

open OAI.NumberTheory.Transcendence.Tensor (Plane)

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance

variable {q n : ℕ} {p : Params q} {E : Type} {V : View Plane E} {R : Type}
variable {U : Cell} {x y : Sig n E R}

theorem Held.mono (hx : Held V U x) {W : Cell} (h : W ≤ U) :
    Held V W x :=
  fun i z hz ↦ hx i z (h hz)

theorem Held.mono_view (hx : Held V U x) {V' : View Plane E} (h : V.center ≤ V'.center) :
    Held V' U x :=
  fun i ↦ (hx i).mono h

theorem Held.postcomp (hx : Held V U x) {S : Type} (f : R → S) :
    Held V U (fun i e ↦ f (x i e)) :=
  fun i ↦ (hx i).map f

theorem Held.scramble (hx : Held V U x) {π : E → Equiv.Perm (Fin n)}
    (hπ : V.center.HoldsOn U π) :
    Held V U (scramble π x) :=
  fun i ↦ hπ.map₂ (.pi hx) (fun σ y ↦ y (σ.symm i))

variable [CommRing R]

theorem Held.zero : Held V U (0 : Sig n E R) :=
  fun _ _ _ ↦ V.center.holds_const _ _

theorem Held.add (hx : Held V U x) (hy : Held V U y) : Held V U (x + y) :=
  fun i ↦ (hx i).map₂ (hy i) (· + ·)

theorem Held.sub (hx : Held V U x) (hy : Held V U y) : Held V U (x - y) :=
  fun i ↦ (hx i).map₂ (hy i) (· - ·)

theorem Held.mul (hx : Held V U x) (hy : Held V U y) : Held V U (x * y) :=
  fun i ↦ (hx i).map₂ (hy i) (· * ·)

theorem Held.sigMap (hx : Held V U x) {S : Type} [CommRing S] (φ : R →+* S) :
    Held V U (sigMap φ x) :=
  hx.postcomp φ

theorem Held.lead {x : Sig n E (R × R)} (hx : Held V U x) :
    Held V U (lead x) :=
  hx.postcomp Prod.fst

theorem Held.full {x : Sig n E (R × R)} (hx : Held V U x) :
    Held V U (full x) :=
  hx.postcomp Prod.snd

theorem Held.sum {I : Type} {t : Finset I} {z : I → Sig n E R}
    (hz : ∀ i ∈ t, Held V U (z i)) :
    Held V U (∑ i ∈ t, z i) :=
  Finset.sum_induction _ _ (fun _ _ ↦ Held.add) .zero hz

omit [CommRing R] in
theorem Setup.hctrl_inv (s : Setup p V n R) : V.center.HoldsOn p.S (s.ctrl⁻¹) :=
  s.hctrl.map (·⁻¹)

omit [CommRing R] in
theorem Setup.hctrl_com (s : Setup p V n R) : V.center.HoldsOn p.Kcom s.ctrl :=
  fun z hz ↦ s.hctrl z (p.Kcom_le_S hz)

omit [CommRing R] in
theorem Setup.held_b (s : Setup p V n R) : Held V p.Kcom s.b :=
  (s.hY.mono p.Kcom_le_Kin).scramble s.hctrl_com

theorem Branch.Valid.held_out {g : Branch p n E R} {W X Y}
    (hg : g.Valid V W U X Y) (d : ℕ) :
    Held V p.Kcom (g.out d) := by
  unfold Branch.out
  exact .sum fun i _ ↦ .sum fun j _ ↦ .sum fun l _ ↦ (hg.held_w i j l).mono le_sup_left

variable {s : Setup p V n R} {u a v : Sig n E R} {d : ℕ}

theorem Fork.Valid.held_raw {f : Fork p n E R} (hf : f.Valid s a v) (d : ℕ) :
    Held V p.Kcom (f.raw s.ctrl d) :=
  ((hf.fst.held_out d).scramble s.hctrl_com).sub (hf.snd.held_out d)

theorem Run.initial (hr : Run s u a d v) : Gap p V s.b u a := by
  induction hr with
  | start sp => exact sp
  | step _ _ _ ih => exact ih

theorem Run.held (hr : Run s u a d v) : Held V p.Kup v := by
  cases hr with
  | start sp => exact sp.held_up
  | step _ _ sp => exact sp.held_up

end OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance
