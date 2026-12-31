module

public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.Meridian.ZonalPotentialAndStream
public import OAI.Analysis.AsymptoticField.StandardScale.Definition
public import OAI.Analysis.AsymptoticField.StandardScale.Calculus
public import OAI.Analysis.AsymptoticField.SmoothRepresentative.Descent
public import OAI.Analysis.AsymptoticField.Point
public import OAI.Analysis.AsymptoticField.NI
public import OAI.Analysis.AsymptoticField.StandardScale.Basic
public import OAI.Analysis.AsymptoticField.ChangeOfScale.Order

/-!
# Transfer of meridian polynomials

Compatibility of the zonal coefficients with the representative relation.
More generally all meridian polynomials (and their derivatives) admit
the corresponding real polynomial representatives via `SMRepOn`.

We also give the resulting tools for projection between scales (`Copied`),
and record ordinary-scale regularity (`AvReg`) of polynomial operations.
-/

open OAI.Analysis.AsymptoticField.ChangeOfScale
open OAI.Analysis.AsymptoticField.SmoothRepresentative
open OAI.Analysis.AsymptoticField.StandardScale OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section

open Set

namespace HarmonicTransfer.Meridian

open Analysis.AsymptoticField
open scoped FastNormed FastCol FastAv

section
variable [Scale]

theorem repTwo : Represents (fun _ => (2 : ℝ)) (2 : 𝓡) := Represents.natCast 2

theorem represents_zonCoeff (k i : ℕ) :
    Represents (fun _ => zonCoeff ℝ k i) (zonCoeff 𝓡 k i) := by
  induction i with
  | zero => exact Represents.one
  | succ i ih =>
    simp only [zonCoeff]
    exact (((ih.neg.mul (Represents.natCast _)).div (Represents.natCast _) (by positivity)).mul
      (Represents.natCast _)).div (Represents.natCast _) (by positivity)

theorem represents_zpotCoeff (k i : ℕ) :
    Represents (fun _ => zpotCoeff ℝ k i) (zpotCoeff 𝓡 k i) := by
  cases i with
  | zero =>
    simp only [zpotCoeff]
    exact Represents.one.div ((Represents.natCast k).add Represents.one) (by positivity)
  | succ i =>
    simp only [zpotCoeff]
    exact ((represents_zonCoeff k i).neg.mul (Represents.natCast _)).div
      (Represents.natCast _) (by positivity)

theorem represents_zon (k : ℕ) : Represents (fun _ => zon ℝ k)
    (zon 𝓡 k) := fun _ => represents_zonCoeff _ _

theorem represents_zpot (k : ℕ) : Represents (fun _ => zpot ℝ k)
    (zpot 𝓡 k) := fun _ => represents_zpotCoeff _ _

theorem limited_zon (k : ℕ) : Limited (zon 𝓡 k) := by
  rw [(represents_zon k).eq (represents_sfixed (Bin k 𝓡) (zon ℝ k))]
  apply limited_sfixed

theorem limited_zpot (k : ℕ) : Limited (zpot 𝓡 k) := by
  rw [(represents_zpot k).eq (represents_sfixed (Bin (k + 1) 𝓡) (zpot ℝ k))]
  apply limited_sfixed

variable {k : ℕ} {p : ℕ → Bin k ℝ} {P : Bin k 𝓡}
variable {x v : ℕ → ℝ × ℝ} {X V : 𝓡 × 𝓡}

theorem Bin.sm_eval (hp : Represents p P) :
    SMRepOn (fun n => (p n).eval) P.eval univ := by
  unfold eval
  exact SMRepOn.sum fun i _ =>
    ((SMRepOn.const (hp i)).mul (SMRepOn.id.fst.pow _)).mul (SMRepOn.id.snd.pow _)

theorem Bin.represents_eval (hp : Represents p P) (hx : Represents x X) :
    Represents (fun n => (p n).eval (x n)) (P.eval X) :=
  (Bin.sm_eval hp).repOn trivial hx

theorem Bin.represents_fderiv_eval (hp : Represents p P) (hx : Represents x X) (hv : Represents v V) :
    Represents (fun n => fderiv ℝ (p n).eval (x n) (v n)) (fderiv 𝓡 P.eval X V) := by
  simpa only [fderivWithin_univ] using
    (Bin.sm_eval hp).fderiv_apply trivial hx (uniqueDiffOn_univ _ trivial) hv

theorem PolyB.sm_eval {b} {p : ℕ → PolyB b ℝ} {P : PolyB b 𝓡} (hp : Represents p P) :
    SMRepOn (fun n => (p n).eval) P.eval univ :=
  SMRepOn.sum fun k _ => Bin.sm_eval (hp k)

end

/-! ## Ordinary-scale regularity -/

section
variable [Scale]
variable {X X₀ : Type} [NormedAddCommGroup X] [NormedSpace 𝓡 X]
  [Model X (fun _ => X₀)] [NormedAddCommGroup X₀] [NormedSpace ℝ X₀]
  [ModelNorm X (fun _ => X₀)] [FiniteDimensional ℝ X₀] {k b : ℕ}

@[fun_prop] theorem Bin.avReg_eval :
    AvReg (fun p : Bin k 𝓡 × 𝓡 × 𝓡 => p.1.eval p.2) := by
  unfold eval
  fun_prop

@[fun_prop] theorem PolyB.avReg_eval :
    AvReg (fun p : PolyB b 𝓡 × 𝓡 × 𝓡 => p.1.eval p.2) := by
  unfold eval
  fun_prop

theorem avReg_extractPoly (b : ℕ) {f : X → 𝓡 × 𝓡 → 𝓡}
    (h : AvReg (Function.uncurry f)) : AvReg (fun t => extractPoly b (f t)) := by
  have hr (q : ℚ) : Limited (q : 𝓡) :=
    (map_ratCast (fixedHom (𝕜 := ℝ)) q) ▸ limited_fixed _
  unfold extractPoly extractUni
  intro x hx
  refine AvRegAt.pi fun k => AvRegAt.pi fun i =>
    AvRegAt.sum fun j _ => AvRegAt.mul (.const (hr _)) <|
      AvRegAt.sum fun l _ => AvRegAt.mul (.const (hr _)) <|
        AvRegAt.after h (.prod (.id hx) (.const ?_))
  have hn (n : ℕ) : Limited (n : 𝓡) := by simp
  exact (((hn _).pow _).mul (hn _)).prod (hn _)

end

/-! ## Projection between scales -/

open Zoom
variable [Zoom]

/-- Pairs of profiles obtained from a common smooth representative.
Used here for polynomials with projecting coefficients. We can project
their evaluations, and even their derivatives of all orders, at arbitrary
projecting arguments (not necessarily limited). -/
def Copied (f : ↑z[𝓡 × 𝓡 → 𝓡]) (f' : ↓z[𝓡 × 𝓡 → 𝓡]) : Prop :=
  ∃ F, ↑z[SMRepOn F f univ] ∧ ↓z[SMRepOn F f' univ]

namespace Copied

variable {f g : ↑z[𝓡 × 𝓡 → 𝓡]} {f' g' : ↓z[𝓡 × 𝓡 → 𝓡]}

lemma value (h : Copied f f') {x x'} (hx : x ↡ x') : f x ↡ f' x' := by
  obtain ⟨_, r, r'⟩ := h
  obtain ⟨_, p, p'⟩ := hx
  exact ⟨_, ↑z[r.repOn trivial p], ↓z[r'.repOn trivial p']⟩

lemma cd (h : Copied f f') {v v'} (hv : v ↡ v') :
    Copied ↑z[dirDerivWithin univ v f] ↓z[dirDerivWithin univ v' f'] := by
  obtain ⟨_, r, r'⟩ := h
  obtain ⟨_, p, p'⟩ := hv
  exact ⟨_, ↑z[r.cd uniqueDiffOn_univ p], ↓z[r'.cd uniqueDiffOn_univ p']⟩

lemma const {c c'} (h : c ↡ c') : Copied (fun _ => c) (fun _ => c') := by
  obtain ⟨_, r, r'⟩ := h
  exact ⟨_, ↑z[SMRepOn.const r], ↓z[SMRepOn.const r']⟩

lemma fst : Copied Prod.fst Prod.fst :=
  ⟨_, ↑z[SMRepOn.id.fst], ↓z[SMRepOn.id.fst]⟩

lemma snd : Copied Prod.snd Prod.snd :=
  ⟨_, ↑z[SMRepOn.id.snd], ↓z[SMRepOn.id.snd]⟩

lemma add (h : Copied f f') (k : Copied g g') :
    Copied (fun x => f x + g x) (fun x => f' x + g' x) := by
  obtain ⟨_, r, r'⟩ := h
  obtain ⟨_, p, p'⟩ := k
  exact ⟨_, ↑z[r.add p], ↓z[r'.add p']⟩

lemma mul (h : Copied f f') (k : Copied g g') :
    Copied (fun x => f x * g x) (fun x => f' x * g' x) := by
  obtain ⟨_, r, r'⟩ := h
  obtain ⟨_, p, p'⟩ := k
  exact ⟨_, ↑z[r.mul p], ↓z[r'.mul p']⟩

lemma pow (h : Copied f f') (n : ℕ) :
    Copied (fun x => f x ^ n) (fun x => f' x ^ n) := by
  obtain ⟨_, r, r'⟩ := h
  exact ⟨_, ↑z[r.pow n], ↓z[r'.pow n]⟩

lemma bin {k : ℕ} {P : ↑z[Bin k 𝓡]} {P' : ↓z[Bin k 𝓡]}
    (h : P ↡ P') : Copied ↑z[P.eval] ↓z[P'.eval] := by
  obtain ⟨_, r, r'⟩ := h
  exact ⟨_, ↑z[Bin.sm_eval r], ↓z[Bin.sm_eval r']⟩

lemma row {b : ℕ} {M : ↑z[PolyB b 𝓡]} {M' : ↓z[PolyB b 𝓡]}
    (p : M ↡ M') (k) : M k ↡ M' k := by
  obtain ⟨_, h, h'⟩ := p
  exact ⟨_, h k, h' k⟩

lemma poly {b : ℕ} {M : ↑z[PolyB b 𝓡]} {M' : ↓z[PolyB b 𝓡]}
    (p : M ↡ M') : Copied ↑z[M.eval] ↓z[M'.eval] := by
  obtain ⟨_, r, r'⟩ := p
  exact ⟨_, ↑z[PolyB.sm_eval r], ↓z[PolyB.sm_eval r']⟩

lemma sub_const
    (h : Copied f f') {c c'} (p : c ↡ c') :
    Copied (fun x => f x - c) (fun x => f' x - c') := by
  simp only [sub_eq_add_neg]
  exact h.add (.const p.neg)

end Copied

end HarmonicTransfer.Meridian

end

end OAI.MathematicalPhysics.NavierStokes
