module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stat.D.Wave.Focus
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stat.ChartBasic
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Bichar.Ray
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManCoordsMatrix

/-!
# Half-wave symbol algorithm

The normalized synthesis jets and evolution generator are found by a
finite iteration on the symbols, solving the first-order system. The
coefficients of the system already include the spatial momentum part.
In particular `C + h Q₀` is (to leading order) the system symbol on
the characteristic. The remaining terms important in the recipe:

* The derivative coefficients `Q` contribute transport of the
  synthesis coefficients.
* `Q₀` is also responsible for composing synthesis and evolution;
  thus we use the left symbolic product through high order.
* The mass, included with its normalization in `src`, forces the
  value rows.

Correction solves the frozen linearized system (`Chief.Span`). We
run the algorithm using flat principal data (first metric variation),
but compare with the actual frozen solve. Induction in the depth
filtration gives the order of the residual. The first correction
determines the skew property.

Also here: stamping and reading off the intertwining symbol
in actual coordinates. Finally we carry out the exact subprincipal
skew calculation on the chart. It uses the characteristic divergence
cancellation and the normalization derivatives (`Chief.skew`).

This file abstracts the data from their construction. Later we
verify that the leading data have the required estimates and
algebraic properties, and that the recipe produces symbols with
global bounds and good dependence on the insertion.

Main results:
* `Tuned.output`: parity for both generated symbols.
* `Tuned.pass`: accurate intertwining symbol identity.
* `Station.skew`: verification of the exact first-order skew hypothesis
  from the geometry.
* `Station.Aligned.discrepancy`: comparison reduces to panel comparison.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stat.D.Wave

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false
set_option maxHeartbeats 20000

noncomputable section

open scoped VacuumCollapse.Extensions.Matrix

open Matrix EAlg Render Micro Ultra Filter
open scoped Topology ContDiff Matrix.Norms.Elementwise
open scoped FastInstances FastInstances.Elementwise

sb_fix_matrix

local notation "T" => V 4
local notation "X" => V 3
local notation "M" => Mat 10 10

local infixl:70 " ⨟ " => mx

@[expose] public section

/-- Principal data for the recipe: phase `h`, leading synthesis
`J`, and correction matrices `P, L, S`. -/
structure Rig where
  h : Sym ℝ
  J : Synth
  P : Gen
  L : S SymIx JetIx
  S : S JetIx JetIx

def fixup (p x : Gen) : Gen := x - (sMap tr x - p ⨟ sMap tr x)

theorem fixup_apply (p x : Gen) (t : ℝ) (z : PS 3) :
    fixup p x t z = Skew.correct (p t z) (x t z) := by
  rw [Skew.correct, Matrix.sub_mul, Matrix.one_mul]; rfl

def Rig.raiseF (r : Rig) (v : Synth) : Gen :=
  fixup r.P (r.L ⨟ v)

/-- Symbols needed by the algorithm. `Q` uses natural time,
`src` includes the normalization. -/
structure Palette where
  rig : Rig
  C : S JetIx JetIx
  Q : Ix → S JetIx JetIx
  src : Synth

def carry (c : Chart) (p : ℝ) (Q : Ix → S JetIx JetIx) (j : Synth) : Synth :=
  ∑ i, Q i ⨟ transportD c p i j

namespace Palette

variable (a : Palette) (c : Chart) (p : ℝ) (l : ℕ)

/-- Residual symbol, composition expansion through degree `l+1`. -/
def residual (j : Synth) (f : Gen) : Synth :=
  a.C ⨟ j + carry c p a.Q j + a.Q 0 ⨟ (j ⨟ f + stirred c p l j f) + a.src

def seed : Gen := balance c p (scalar a.rig.h)

def iterate : ℕ → Synth × Gen
  | 0 => (a.rig.J, a.seed c p)
  | n+1 =>
    let (j,f) := iterate n
    let v := a.residual c p l j f
    (j - a.rig.S ⨟ v, f + a.rig.raiseF v)

/-- Synthesis symbol (stripped). -/
def outputJ (cut : Sym ℝ) : Synth :=
  smu cut (a.iterate c p l (l+1)).1

/-- Generator (normalized). -/
def outputF (cut : Sym ℝ) : Gen :=
  a.seed c p + smu cut ((a.iterate c p l (l+1)).2 - a.seed c p)

end Palette

/-- Reference data, including the principal system at the characteristic
and the first-order correction (`lower` includes the imaginary factor
and damping term). -/
structure Pivot where
  rig : Rig
  K : S JetIx JetIx
  lower : S JetIx JetIx

/-- Subprincipal defect at balanced principal seed. -/
def first (c : Chart) (p : ℝ) (a : Palette) (d : Pivot) : Synth :=
  let j := d.rig.J
  let f := scalar d.rig.h
  d.lower ⨟ j + carry c p a.Q j + a.Q 0 ⨟ (j ⨟ bias c p f + stir c p 1 j f)

/-- Flat data are good approximations to true data. -/
structure Flat (s : Spot) (a d : Hy Rig) : Prop where
  phase : Same s 2 (scalar a.h) (scalar d.h)
  J : Same s 2 a.J d.J
  P : Same s 1 a.P d.P
  L : Same s 1 a.L d.L
  S : Same s 1 a.S d.S

/-- Assumptions at an active phase-space point. -/
structure Tuned (s : Spot) (a : Hy Palette) (d : Hy Pivot) : Prop where
  phase : Size s 1 d.rig.h
  J : Depth s 0 d.rig.J
  P : Depth s 0 d.rig.P
  L : Depth s 0 d.rig.L
  S : Depth s 0 d.rig.S
  flat : Flat s a.rig d.rig
  K : Depth s 0 d.K
  lower : Depth s 1 d.lower
  Q (i : Ix) : Depth s 0 (a.Q i)
  src : Depth s 2 a.src
  compare : Same s 2 (a.C + smu d.rig.h (a.Q 0)) (d.K + d.lower)
  span : Here s fun t z => Chief.Span (d.K t z) (a.Q 0 t z)
    (d.rig.J t z) (d.rig.P t z) (d.rig.L t z) (d.rig.S t z)
  skew : Here s fun t z =>
    let v := d.rig.raiseF (first s.c s.p a d) t z
    v + vᵀ = 0

end

section
variable {s : Spot} {a : Hy Palette} {d : Hy Pivot} {m n : ℕ}

/-! ## Residual changes -/

theorem carry_add (c : Chart) (p : ℝ) (Q : Ix → S JetIx JetIx) (j k : Synth) :
    carry c p Q (j+k) = carry c p Q j + carry c p Q k := by
  simp only [carry, map_add, mx_add, Finset.sum_add_distrib]

namespace Tuned

variable (h : Tuned s a d)
include h

theorem carry_d {j : Hy Synth} (hj : Depth s n j) : Depth s (n+1) (carry s.c s.p a.Q j) :=
  Depth.sum fun _ _ => (h.Q _).mulL (hj.td _)

omit h in
theorem move (q : Wave.S JetIx JetIx) (h : Sym ℝ) (v : Synth) :
    smu h q ⨟ v = q ⨟ (v ⨟ scalar h) := by
  rw [mx_scalar]
  funext t z
  simp only [mx, smu, Matrix.smul_mul, Matrix.mul_smul]

local notation "J₀" => d.rig.J
local notation "F₀" => scalar (Rig.h d.rig)
local notation "Q₀" => Palette.Q a 0

theorem delta : Depth s 1 (a.C + smu d.rig.h Q₀ - d.K) :=
  (((h.compare.mono (by decide)).depth).add h.lower).eq (by intro; abel)

variable (l : ℕ) {j u v : Hy Synth} {f w : Hy Gen}
local notation "R" => Palette.residual a s.c s.p l

theorem change_j (j : Hy Synth) (hf : Same s 1 f F₀) (hu : Depth s n u) :
    Same s (n+1) (R (j+u) f) (R j f + d.K ⨟ u) := by
  have h₁ := (h.delta.mul hu).mono (show n+1 ≤ 1+n from le_of_eq (Nat.add_comm ..))
  have h₂ := h.carry_d hu
  have h₃ := (h.Q 0).mulL ((hu.mul hf.depth).add (hu.stirred (hf.also0 h.phase.phase) l))
  refine Same.of (((h₁.add h₂).add h₃).eq ?_)
  intro
  simp only [Palette.residual, add_stirred, carry_add, add_mx, mx_add, mx_sub, sub_mx, move]
  abel

theorem change_f (hj : Same s 1 j J₀) (f : Hy Gen) (hw : Depth s n w) :
    Same s (n+1) (R j (f+w)) (R j f + Q₀ ⨟ (J₀ ⨟ w)) := by
  have h₁ := (hj.depth.mul hw).mono (show n+1 ≤ 1+n by omega)
  have h₂ := ((hj.also0 h.J).stirred hw l).mono (show n+1 ≤ _ by omega)
  refine Same.of (((h.Q 0).mulL (h₁.add h₂)).eq ?_)
  intro
  simp only [Palette.residual, stirred_add, mx_add, sub_mx, mx_sub]
  abel

theorem linearize (hn : 1 ≤ n) (hj : Same s 1 j J₀) (hf : Same s 1 f F₀)
    (hu : Depth s n u) (hw : Depth s n w) :
    Same s (n+1) (R (j+u) (f+w)) (R j f + d.K ⨟ u + Q₀ ⨟ (J₀ ⨟ w)) :=
  have hu' : Same s 1 (j+u) J₀ := Same.of ((hj.depth.add (hu.mono hn)).eq (by intro; abel))
  (h.change_f l hu' f hw).trans ((h.change_j l j hf hu).add .rfl)

/-! ## One iteration -/

omit h in
theorem raise_d {r : Hy Rig} (hP : Depth s 0 r.P) (hL : Depth s 0 r.L) (hv : Depth s n v) :
    Depth s n (r.raiseF v) :=
  have e := hL.mulL hv
  e.sub (e.tr.sub (hP.mulL e.tr))

theorem raise (hv : Depth s n v) : Depth s n (a.rig.raiseF v) :=
  raise_d (h.flat.P.also0 h.P) (h.flat.L.also0 h.L) hv

theorem raise_same (hv : Depth s n v) (he : Same s (n+1) v u) :
    Same s (n+1) (a.rig.raiseF v) (d.rig.raiseF u) := by
  have hx := (h.flat.L.also0 h.L).mulL hv
  have hx' := ((h.flat.L.right hv).mono (show n+1 ≤ 1+n by omega)).trans
    ((he.left h.L).mono (by omega))
  have hz := ((h.flat.P.right hx.tr).mono (show n+1 ≤ 1+n by omega)).trans
    ((hx'.tr.left h.P).mono (by omega))
  exact hx'.sub (hx'.tr.sub hz)

theorem synth (hv : Depth s n v) : Depth s n (a.rig.S ⨟ v) :=
  (h.flat.S.also0 h.S).mulL hv

theorem frozen (hv : Depth s n v) :
    Depth s (n+1) (v - d.K ⨟ (a.rig.S ⨟ v) + Q₀ ⨟ (J₀ ⨟ a.rig.raiseF v)) := by
  have h₁ := ((h.flat.S.right hv).left h.K).mono (show n+1 ≤ _ by omega)
  have h₂ := (((h.raise_same hv .rfl).left h.J).left (h.Q 0)).mono (show n+1 ≤ _ by omega)
  refine ((Same.sub .rfl h₁).add h₂).also (Depth.zero.congr ?_)
  refine h.span.imp ?_
  intro _ t z hs
  simp only [Pi.zero_apply, Pi.add_apply, Pi.sub_apply, mx, Rig.raiseF, fixup_apply]
  rw [← Matrix.mul_assoc (a.Q 0 t z)]
  exact hs.step _

omit h in
theorem mx_neg (p : Wave.S JetIx JetIx) (j : Synth) : p ⨟ -j = -(p ⨟ j) :=
  funext fun _ => funext fun _ => Matrix.mul_neg ..

theorem step (hn : 1 ≤ n) (hj : Same s 1 j J₀) (hf : Same s 1 f F₀)
    (hr : Depth s n (R j f)) :
    Depth s (n+1) (R (j - a.rig.S ⨟ R j f) (f + a.rig.raiseF (R j f))) := by
  have z := h.linearize l hn hj hf (h.synth hr).neg (h.raise hr)
  simp only [mx_neg, ← sub_eq_add_neg] at z
  exact z.also (h.frozen hr)

/-! ## The first residual -/

local notation "G₀" => balance s.c s.p F₀
local notation "r₁" => Wave.first s.c s.p a d

theorem first_d : Depth s 1 r₁ :=
  ((h.lower.mulR h.J).add (h.carry_d h.J)).add
    ((h.Q 0).mulL ((h.J.mul h.phase.phase.bias).add (h.J.stir h.phase.phase 1)))

theorem stir_agree : Same s 2
    (stirred s.c s.p l J₀ G₀) (stir s.c s.p 1 J₀ F₀) := by
  refine Same.of (((h.J.stirred h.phase.phase.bias l).add (h.J.first h.phase.phase l).depth).eq ?_)
  intro
  rw [balance_apply, stirred_add]
  abel

theorem true_first : Same s 2 (R J₀ G₀) r₁ := by
  have hz : Depth s 2 (d.K ⨟ J₀) :=
    Depth.zero.congr (h.span.imp fun _ _ hs => hs.phase)
  have h₁ := ((h.compare.right h.J).depth.add hz)
  have h₂ := ((h.stir_agree l).left (h.Q 0)).depth
  refine Same.of (((h₁.add h₂).add h.src).eq ?_)
  intro
  simp only [Palette.residual, Wave.first, add_mx, move, balance_apply, mx_add]
  abel

local notation "jA" => (Rig.J (Palette.rig a))
local notation "fA" => Palette.seed a s.c s.p

theorem f_change : Same s 2 fA G₀ := h.flat.phase.balance

theorem leading : Same s 1 G₀ F₀ :=
  Same.of (h.phase.phase.bias.eq (by intro; rw [balance_apply, add_sub_cancel_left]))

theorem flat_first : Same s 2 (R jA fA) r₁ := by
  have e := (h.linearize l (n := 2) (by decide) .rfl h.leading h.flat.J.depth h.f_change.depth).mono
    (show 2 ≤ 2+1 by decide)
  simp only [add_sub_cancel] at e
  refine e.trans (Same.of ?_)
  exact (((h.true_first l).depth.add (h.K.mulL h.flat.J.depth)).add
    ((h.Q 0).mulL (h.J.mulL h.f_change.depth))).eq (by intro; abel)

theorem seed_depth : Depth s 1 (R jA fA) :=
  ((h.flat_first l).mono (by decide)).also h.first_d

theorem first_oblique : Oblique s (a.rig.raiseF (R jA fA)) := by
  have ho : Oblique s (d.rig.raiseF r₁) :=
    ⟨raise_d h.P h.L h.first_d, Depth.zero.congr h.skew⟩
  exact ho.same (h.raise_same (h.seed_depth l) (h.flat_first l))

/-! ## Induction and stamping -/

local notation "u₀" => Palette.iterate a s.c s.p l

theorem f_follow {f : Hy Gen} (ho : Oblique s (f-fA)) : Same s 1 f F₀ :=
  (Same.of ho.depth).trans ((h.f_change.mono (by decide)).trans h.leading)

theorem iterate (i : ℕ) :
    Same s 1 (u₀ i).1 J₀ ∧ Oblique s ((u₀ i).2 - fA) ∧ Depth s (i+1) (R (u₀ i).1 (u₀ i).2) := by
  induction i with
  | zero =>
    refine ⟨h.flat.J.mono (by decide), ?_, h.seed_depth l⟩
    simp only [Palette.iterate, sub_self]
    exact .zero
  | succ i ih =>
    obtain ⟨hj,ho,hr⟩ := ih
    have hp : 1 ≤ i+1 := Nat.succ_pos _
    have hs := h.synth (hr.mono hp)
    have hk : Oblique s (a.rig.raiseF (R (u₀ i).1 (u₀ i).2)) := by
      cases i with
      | zero => exact h.first_oblique l
      | succ _ => exact .of (h.raise (hr.mono (by omega)))
    simp only [Palette.iterate]
    refine ⟨?_, ?_, h.step l hp hj (h.f_follow ho) hr⟩
    · exact Same.of ((hj.depth.sub hs).eq (by intro; abel))
    · refine (ho.add hk).congr (.of_ev (.of_forall ?_))
      intro
      abel

omit h

variable {cut : Hy (Sym ℝ)}
local notation "j✶" => Palette.outputJ a s.c s.p l cut
local notation "f✶" => Palette.outputF a s.c s.p l cut

/-- At an arbitrary point: either tuned or off the synthesis cutoff. -/
public theorem output
    (hp : Size s 1 d.rig.h) (hs : Same s 2 (scalar a.rig.h) F₀)
    (hc : Size s 1 cut) (ht : Tuned s a d ∨ Coin s cut 0) :
    Same s 1 j✶ (smu cut J₀) ∧ Harmonized s d.rig.h f✶ := by
  have hstep : Same s 1 j✶ (smu cut J₀) ∧
      Oblique s (smu cut ((u₀ (l+1)).2 - fA)) := by
    rcases ht with h | hz
    · have hi := h.iterate l (l+1)
      exact ⟨Same.of ((hi.1.depth.smu hc).eq (fun [_] =>
        funext fun _ => funext fun _ => (smul_sub ..).symm)), hi.2.1.smu hc⟩
    · refine ⟨.coin (hz.here.imp ?_), Oblique.zero.congr (hz.here.imp ?_)⟩ <;>
        intro _ _ _ he <;> simp only [Palette.outputJ, smu, he, Pi.zero_apply, zero_smul]
  refine ⟨hstep.1, hp, ?_⟩
  have hse : Oblique s (fA - G₀) := .of hs.balance.depth
  refine (hse.add hstep.2).congr (.of_ev (.of_forall ?_))
  intro
  rw [Palette.outputF]
  abel

/-! ## Reading off the intertwining symbol -/

@[expose] public section

def takeMask (G : Guide) : Sym ℝ := fun t z => G.mask (tx t z.1)

def source (p : ℝ) (L : Gen) : Synth :=
  fun t z => p⁻¹ ^ 2 • (feed * L t z)

structure Fit (c : Chart) (p : ℝ) (a : Palette) (G : Guide) (L : Gen)
    (t : ℝ) (z : PS 3) : Prop where
  C : G.P p (tx t z.1) (tx 0 z.2) = takeMask G t z • a.C t z
  Q (i : Ix) : G.Q i (tx t z.1) = takeMask G t z • c.rate i • a.Q i t z
  src : a.src t z = source p L t z

end

local notation "σ" => Mix.comp 0 0 0

theorem pass_eq
    {c : Chart} {p : ℝ} {a : Palette} {G : Guide} {L : Gen}
    {t : ℝ} {z : PS 3} (hp : p ≠ 0) (hc : c.D ≠ 0)
    (hfit : Fit c p a G L t z) {j j' : Synth} {f F : Gen}
    (hj : j' t z = j t z)
    (hy : ∀ i, yd i j' t z = sd (ey i) j t z)
    (hm : ∑ k ∈ Finset.range (l+2), mixTerm σ k (j' t) (F t) z =
      (((c.D*p:ℝ):ℂ)*Complex.I) • (j ⨟ f + stirred c p l j f) t z) :
    G.pass p j' F L (l+2) t z = takeMask G t z • a.residual c p l j f t z := by
  rw [Guide.pass, hfit.C, hj, hm, Palette.residual]
  simp only [carry, Pi.add_apply, smul_add, Finset.sum_apply, Finset.smul_sum]
  refine congrArg₂ (· + ·) (congrArg₂ (· + ·) (congrArg₂ (· + ·) ?_ ?_) ?_) ?_
  · rw [Matrix.smul_mul]
    rfl
  · refine Finset.sum_congr rfl fun i _ => ?_
    rw [hfit.Q, hy, Matrix.smul_mul, Matrix.smul_mul, mx, transportD_apply, δ_apply]
    simp only [Pi.smul_apply, Matrix.mul_smul]
    rw [smul_comm (ih p)]
  · rw [hfit.Q, Matrix.smul_mul, smul_comm (ih p)]
    refine congrArg _ ?_
    rw [← smul_add, Matrix.smul_mul, Matrix.mul_smul, Chart.rate, ite_eq_left rfl]
    rw [Complex.ofReal_mul, mul_assoc, mul_smul, Complex.coe_smul, inv_smul_smul₀ hc,
      smul_smul, mul_comm (ih p), ih_factor hp, one_smul]
    rfl
  · rw [hfit.src, source, mul_comm, mul_smul]
    rfl

variable {G : Hy Guide} {L : Hy Gen}

theorem pass_on {j' : Hy Synth} {F : Hy Gen}
    (hfit : Here s (Fit s.c s.p a G L))
    (hm : Size s 1 (takeMask G))
    (hj : Size s 1 j) (hf : Size s 1 f)
    (he : Coin s j' j) (he' : Coin s F (actual s.c s.p f))
    (hr : Depth s (l+2) (R j f)) :
    Size s (s.μ^(l+2)) (G.pass s.p j' F L (l+2)) := by
  refine ((hm.smu hr.size).mono (by fgrow [])).congr ?_
  simp only [actual_factor] at he'
  have hy : Here s (fun t z => ∀ i, yd i j' t z = sd (ey i) j t z) :=
    Here.all fun i => (((hj.congr he).diff).both (he.sd (ey i)).here).imp fun _ _ ⟨hd,h⟩ =>
      (sd_yd hd i).symm.trans h
  exact ((Here.lift (s.np.and s.nD)).both (hfit.both
    (he.here.both (hy.both (stirred_actual hj hf he he' l))))).imp
      fun _ _ ⟨⟨hp,hc⟩,hfit,hj,hy,hm⟩ => pass_eq l hp hc hfit hj hy hm

include h in
public theorem pass (hfit : Here s (Fit s.c s.p a G L))
    (hm : Size s 1 (takeMask G)) (hc : Coin s cut 1) :
    Size s (s.μ^(l+2)) (G.pass s.p j✶ (actual s.c s.p f✶) L (l+2)) := by
  have i := h.iterate l (l+1)
  refine pass_on l hfit hm (i.1.also0 h.J).top
    ((h.f_follow i.2.1).also0 h.phase.phase).top ?_ ?_ i.2.2
  · refine hc.here.imp ?_
    intro _ t z e
    simp only [Palette.outputJ, smu, e, Pi.one_apply, one_smul]
  · refine hc.here.imp ?_
    intro _ t z e
    simp only [actual, Palette.outputF, Pi.smul_apply, Pi.add_apply, smu, Pi.sub_apply, e,
      Pi.one_apply, one_smul, add_sub_cancel]

public theorem source_depth {v : Hy (Sym M)} (hv : Size s 1 v) :
    Depth s 2 (source s.p (sMap cx v)) := by
  have hi := hv.smul (v := s.p⁻¹ ^ 2) (B := s.μ ^ 2) (by unfold Spot.μ; fgrow [s.qlo])
  have hd := Depth.cx2 ((hi.map (dot feed)).mono (by fgrow []))
  refine hd.eq (fun [_] => funext fun t => funext fun z => ?_)
  simp only [sMap_apply, source, Pi.smul_apply, dot_apply, cx_mul, cx_feed, map_smul]

end Tuned

end

/-! ## Exact geometry at the characteristic

Here we verify the hypotheses `span`, `skew` of the iteration in
terms of the characteristic data. `z` denotes time, space and
frequency. All local on a germ in `z`. The location in the cylinder
is obtained after wrapping the chart coordinates.
-/

open Render.Gravity Bichar

@[expose] public section

def yAt (z : Phase) : T := Cyl.wrap (tx z.1 z.2.1)

def kAt (c : Chart) (p : ℝ) (z : Phase) : X := c.B⁻¹ • p⁻¹ • z.2.2

def shift (c : Chart) (y : T) (ξ : X) : ℝ :=
  c.tau (y 0) * (sp y ⬝ᵥ ξ)

def chartQ (c : Chart) (y : T) (j : Ix) : Square ℝ :=
  ∑ i, (c.rho y * c.J y i j) • post i

theorem j_first (c : Chart) (y : T) (i : Ix) : c.J y i 0 = Skew.e i := by
  induction i using Fin.cases <;> simp [Skew.e, Chart.J_zero, Chart.J_succ]

theorem chartQ_time (c : Chart) (y : T) : chartQ c y 0 = Chief.Q (c.rho y) := by
  simp [chartQ, j_first, Skew.e, Pi.single_apply, Chief.Q]

/-- A phase space chart with metric and gauge. -/
structure Station where
  c : Chart
  p : ℝ
  j : ℤ
  g : Tensor
  b : BlockField

end

namespace Station

variable (s : Station)

@[expose] public section

def x (z : Phase) : T := s.c.phys s.j (yAt z)
def ρ (z : Phase) : ℝ := s.c.rho (yAt z)
def τ (z : Phase) : ℝ := s.c.tau (yAt z 0)
abbrev k := kAt s.c s.p
def met (z : Phase) : Ten ℝ := s.g (s.x z)
def block (z : Phase) : Block := s.b (s.x z)
def ζ (z : Phase) : T := wav (EAlg.mat (s.met z)) (s.k z)
def J (z : Phase) : Lift ℝ := Chief.J (s.met z) (s.block z) (s.ρ z) (s.k z)
def B (z : Phase) : Ix → M := linB (rj1 s.g (s.x z)) (rj1 s.b (s.x z))

structure Aligned (a : Palette) (d : Pivot) (z : Phase) : Prop where
  works : s.c.Works
  zone : yAt z ∈ s.c.zone 1
  pair : GoodPair (s.met z) (s.block z)
  cg : ContDiffAt ℝ 1 s.g (s.x z)
  cb : ContDiffAt ℝ 1 s.b (s.x z)
  ne : s.k z ≠ 0
  diff : DifferentiableAt ℝ (Function.uncurry d.rig.h) z
  phase : d.rig.h z.1 z.2 = s.ζ z 0 + shift s.c (yAt z) (s.p⁻¹ • z.2.2)
  J : d.rig.J z.1 z.2 = cx (s.J z)
  P : d.rig.P z.1 z.2 = cx (Chief.P (s.met z) (s.block z) (s.k z))
  L : d.rig.L z.1 z.2 = cx (Chief.L (s.met z) (s.block z) (s.ρ z) (s.k z))
  S : d.rig.S z.1 z.2 = cx (Chief.S (s.met z) (s.block z) (s.ρ z) (s.k z))
  K : d.K z.1 z.2 = cx (Chief.K (linA (s.met z) (s.block z)) (s.ρ z) (s.ζ z))
  Q (i : Ix) : a.Q i z.1 z.2 = cx (chartQ s.c (yAt z) i)
  lower : d.lower z.1 z.2 = ih s.p • cx
    (Chief.lower (s.B z) (dir (s.x z)) - s.τ z • Chief.Q (s.ρ z))

end

variable {s} {a : Palette} {d : Pivot} {z : Phase}

public theorem Aligned.span [PolarBase] (h : s.Aligned a d z) :
    Chief.Span (d.K z.1 z.2) (a.Q 0 z.1 z.2) (d.rig.J z.1 z.2) (d.rig.P z.1 z.2)
      (d.rig.L z.1 z.2) (d.rig.S z.1 z.2) := by
  rw [h.K, h.Q, chartQ_time, h.J, h.P, h.L, h.S]
  exact (Chief.span h.pair (h.works.rho_pos h.zone).ne' h.ne).cx

end Station

public section

open ContinuousLinearMap in
@[expose] def yLin : Phase →L[ℝ] T :=
  (txCLE 3).toContinuousLinearMap.comp
    ((fst ..).prod ((fst ..).comp (snd ..)))

theorem yLin_ey (i : Ix) : yLin (ey i) = Pi.single i 1 := by
  rw [ey_split]; exact tx_sp (Pi.single i 1 : T)

theorem yLin_eξ (i : Fin 3) : yLin (eξ i) = 0 :=
  map_zero (txCLE 3)

theorem yAt_germ {z : Phase} (hz : ‖yAt z‖ < 1/2) :
    yAt =ᶠ[𝓝 z] fun w => yAt z + yLin (w-z) := by
  have h : ∀ᶠ w in 𝓝 z, ‖yLin w - yLin z‖ + ‖yAt z‖ < 1/2 :=
    ((yLin.continuous.sub continuous_const).norm.add continuous_const).continuousAt.eventually
      (gt_mem_nhds (by simpa using hz))
  exact h.mono fun w hw => by
    dsimp only
    rw [add_comm, map_sub]
    exact Chart.wrap_local (x := yLin z) (y := yLin w) hw

theorem yAt_der {z : Phase} (hz : ‖yAt z‖ < 1/2) : HasFDerivAt yAt yLin z := by
  refine ((yLin.hasFDerivAt.sub_const (yLin z)).const_add (yAt z)).congr_of_eventuallyEq ?_
  simpa only [map_sub] using yAt_germ hz

theorem yAt_cd {n : ℕ∞ω} {z : Phase} (hz : ‖yAt z‖ < 1/2) : ContDiffAt ℝ n yAt z := by
  refine ContDiffAt.congr_of_eventuallyEq ?_ (yAt_germ hz)
  fun_prop

end

namespace Station

open Skew

variable {s : Station} {a : Palette} {d : Pivot} {z : Phase}

def Y (s : Station) (d : Pivot) (z : Phase) (i : Ix) : Phase :=
  (∑ j, s.c.J (yAt z) i j • s.c.rate j • ey j) +
    e i • ∑ k, δ s.c k.succ d.rig.h z.1 z.2 • s.p • eξ k

theorem yLin_Y (i : Ix) : yLin (s.Y d z i) = s.c.step (s.c.J (yAt z) i) := by
  simp only [Y, map_add, map_sum, map_smul, yLin_ey, yLin_eξ, smul_zero, Finset.sum_const_zero,
    add_zero]
  funext k
  simp [Chart.step_apply, Finset.sum_apply, Pi.single_apply, mul_comm]

theorem Y_space (i : Fin 3) : s.Y d z i.succ = s.c.B⁻¹ • ey i.succ := by
  rw [Y, Chart.J_succ, Fin.sum_univ_succ]
  simp [Pi.single_apply, Chart.rate, e]

def velocity (s : Station) (z : Phase) := tang (EAlg.mat (s.met z)) (s.k z)

local notation "Yz" => Station.Y s d z
local notation "Rz" => Chart.R (c s) (j s) (yAt z 0)

namespace Aligned

variable (h : s.Aligned a d z)
include h

theorem small : ‖yAt z‖ < 1/2 := h.works.cell h.zone

theorem xcd : ContDiffAt ℝ 1 s.x z :=
  (s.c.contDiff_phys s.j).contDiffAt.comp z (yAt_cd h.small)

theorem met_cd : ContDiffAt ℝ 1 s.met z :=
  h.cg.comp z h.xcd

theorem block_cd : ContDiffAt ℝ 1 s.block z :=
  h.cb.comp z h.xcd

theorem rpos : 0 < s.ρ z := h.works.rho_pos h.zone

theorem rho_cd : ContDiffAt ℝ 1 s.ρ z :=
  (s.c.contDiffAt_rho h.rpos).comp z (yAt_cd h.small)

theorem x_der (i : Ix) : fderiv ℝ s.x z (Yz i) = Rz • Pi.single i 1 := by
  have h0 := (((s.c.contDiff_phys s.j (n := 1)).differentiable one_ne_zero (yAt z)).hasFDerivAt.comp
    z (yAt_der h.small)).fderiv
  change fderiv ℝ (s.c.phys s.j ∘ yAt) z _ = _
  rw [h0, ContinuousLinearMap.comp_apply, yLin_Y, h.works.fderiv_phys_J]

theorem der_x {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {f : T → E}
    (hf : DifferentiableAt ℝ f (s.x z)) (i : Ix) :
    der z Yz (fun w => f (s.x w)) i = Rz • SmoothBranching.pd i f (s.x z) := by
  change fderiv ℝ (f ∘ s.x) z _ = _
  rw [fderiv_comp z hf (h.xcd.differentiableAt one_ne_zero), ContinuousLinearMap.comp_apply,
    h.x_der, map_smul]
  rfl

theorem balanced [Gravity.API] :
    Balanced z Yz (fun w => linA (s.met w) (s.block w)) (fun i => (s.ρ z)⁻¹ • s.B z i) := by
  have hA := linA_cd h.cg h.cb h.pair.regular
  have hd (i j : Ix) : DifferentiableAt ℝ (fun y => linA (s.g y) (s.b y) i j) (s.x z) :=
    differentiableAt_pi.mp (differentiableAt_pi.mp (hA.differentiableAt one_ne_zero) i) j
  refine ⟨fun _ _ => (hd ..).comp z (h.xcd.differentiableAt one_ne_zero),
    transpose_linA h.pair.regular _, fun j => ?_⟩
  rw [transpose_smul, ← smul_add, B, Gravity.API.linB_sym h.pair.regular
    (h.cg.differentiableAt one_ne_zero) (h.cb.differentiableAt one_ne_zero), Finset.smul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  refine Eq.trans ?_ (h.der_x ((hd i j).add (hd j i)) i).symm
  have hx : rad (s.x z) = Rz * s.ρ z := s.c.rad_phys ..
  rw [Cyl.rpd, hx, smul_smul, mul_comm Rz, inv_mul_cancel_left₀ h.rpos.ne']
  rfl

theorem yproj (i : Ix) : HasFDerivAt (fun w => yAt w i)
    ((ContinuousLinearMap.proj i).comp yLin) z :=
  (ContinuousLinearMap.proj i : T →L[ℝ] ℝ).hasFDerivAt.comp z (yAt_der h.small)

theorem timeDeriv {f : ℝ → ℝ} {r : ℝ} (hf : HasDerivAt f r (yAt z 0)) (u : Phase) :
    fderiv ℝ (fun w => f (yAt w 0)) z u = yLin u 0 * r :=
  DFunLike.congr_fun (hf.hasFDerivAt.comp (f := fun w => yAt w 0) z (h.yproj 0)).fderiv u

theorem R_der (i : Ix) :
    fderiv ℝ (fun w => s.c.R s.j (yAt w 0)) z (Yz i) = Rz * (e i * s.τ z) := by
  rw [h.timeDeriv (s.c.hasDerivAt_R ..), yLin_Y, Chart.step, tx_zero, j_first, τ]
  field_simp [h.works.dPos.ne']

theorem rho_der (i : Ix) :
    der z Yz s.ρ i = dir (s.x z) i - e i * s.τ z * s.ρ z := by
  have ne : s.x z ≠ 0 := h.works.phys_ne h.zone s.j
  have hR : DifferentiableAt ℝ (fun w => s.c.R s.j (yAt w 0)) z :=
    (s.c.hasDerivAt_R s.j _).hasFDerivAt.differentiableAt.comp z (h.yproj 0).differentiableAt
  have he := h.der_x ((contDiffAt_rad (k := 1) ne).differentiableAt one_ne_zero) i
  rw [pd_rad i ne, show (fun w => rad (s.x w)) = fun w => s.c.R s.j (yAt w 0) * s.ρ w
      from funext fun w => s.c.rad_phys ..,
    der, fderiv_fun_mul hR (h.rho_cd.differentiableAt one_ne_zero),
    _root_.add_apply, _root_.smul_apply, _root_.smul_apply,
    h.R_der, smul_eq_mul, smul_eq_mul, smul_eq_mul] at he
  rw [der]
  apply mul_left_cancel₀ (s.c.R_pos ..).ne'
  linear_combination he

theorem p_ne : s.p ≠ 0 := by
  intro h0
  apply h.ne
  simp [k, kAt, h0]

end Aligned

theorem k_cd : ContDiffAt ℝ 1 s.k z := by
  unfold k kAt
  fun_prop

def shiftMap (c : Chart) (y : T) : X →L[ℝ] ℝ :=
  LinearMap.toContinuousLinearMap
    { toFun := shift c y
      map_add' := fun _ _ => by rw [shift, dotProduct_add, mul_add]; rfl
      map_smul' := fun _ _ => by rw [shift, dotProduct_smul, mul_smul_comm]; rfl }

theorem Aligned.vel (h : s.Aligned a d z) :
    DifferentiableAt ℝ s.velocity z :=
  ((cd_tang h.pair.sliced h.ne).comp (f := fun w => (EAlg.mat (s.met w), s.k w)) z
    ((EAlg.mat.contDiff.comp_contDiffAt z h.met_cd).prodMk k_cd)).differentiableAt one_ne_zero

theorem phase_momentum (hg : ∀ᶠ w in 𝓝 z, s.Aligned a d w) (i : Fin 3) :
    Dξ s.p i d.rig.h z.1 z.2 =
      s.τ z * yAt z i.succ - s.c.B⁻¹ * s.velocity z i.succ := by
  have h := hg.self_of_nhds
  let G := EAlg.mat (s.met z)
  let u : ℝ → X := fun t => z.2.2 + t • s.p • Pi.single i 1
  let w : ℝ → Phase := fun t => (z.1, z.2.1, u t)
  have uw : w 0 = z := by simp [w,u]
  have du : HasDerivAt u (s.p • Pi.single i 1) 0 := by
    simpa only [one_smul] using
      ((hasDerivAt_id' (0:ℝ)).smul_const (s.p • (Pi.single i 1 : X))).const_add z.2.2
  have dw : HasDerivAt w (s.p • eξ i) 0 := by
    simp only [eξ, Prod.smul_mk, smul_zero]
    exact (hasDerivAt_const ..).prodMk ((hasDerivAt_const ..).prodMk du)
  have dk : HasDerivAt (fun t => s.p⁻¹ • u t) (Pi.single i 1) 0 := by
    simpa only [inv_smul_smul₀ h.p_ne] using! du.const_smul s.p⁻¹
  have dkk : HasDerivAt (fun t => s.k (w t)) (s.c.B⁻¹ • Pi.single i 1) 0 :=
    dk.const_smul s.c.B⁻¹
  have dH : HasFDerivAt (ham G) (fderiv ℝ (ham G) (s.k z)) (s.k (w 0)) := by
    rw [uw]
    exact ((cd_ham (n := 1) h.pair.sliced h.ne).differentiableAt one_ne_zero |>.comp
      (f := fun k => (G,k)) (s.k z)
        ((differentiableAt_const _).prodMk differentiableAt_id)).hasFDerivAt
  have dl : HasFDerivAt (Function.uncurry d.rig.h)
      (fderiv ℝ (Function.uncurry d.rig.h) z) (w 0) :=
    uw.symm ▸ h.diff.hasFDerivAt
  have he : Function.uncurry d.rig.h ∘ w =ᶠ[𝓝 0] fun t =>
      -ham G (s.k (w t)) + shiftMap s.c (yAt z) (s.p⁻¹ • u t) :=
    ((show Tendsto w (𝓝 0) (𝓝 z) from uw ▸ dw.continuousAt).eventually hg).mono
      fun _ h => h.phase
  have hx := (dl.comp_hasDerivAt 0 dw).unique
    (((dH.comp_hasDerivAt (f := fun t => s.k (w t)) 0 dkk).neg.add
      ((shiftMap s.c (yAt z)).hasFDerivAt.comp_hasDerivAt 0 dk)).congr_of_eventuallyEq he)
  have hs : shiftMap s.c (yAt z) (Pi.single i 1) = s.τ z * yAt z i.succ := by
    change shift _ _ _ = _
    rw [shift, dotProduct_single, mul_one]
    rfl
  have ht : s.velocity z i.succ = Bichar.vel G (s.k z) i := by rw [velocity, tang, tx_succ]
  rw [Dξ_apply, Pi.smul_apply, Pi.smul_apply, sd_eq h.diff, ← map_smul, hx, hs, ht,
    map_smul, fderiv_ham (G := G) h.pair.sliced h.ne, single_dotProduct, one_mul, smul_eq_mul]
  abel

theorem Aligned.der_vel (h : s.Aligned a d z) (i : Ix) (u : Phase) :
    fderiv ℝ (fun w => s.velocity w i) z u = fderiv ℝ s.velocity z u i :=
  DFunLike.congr_fun
    (((ContinuousLinearMap.proj i : T →L[ℝ] ℝ).hasFDerivAt.comp z h.vel.hasFDerivAt).fderiv) u

theorem Aligned.vel_zero (h : s.Aligned a d z) :
    der z Yz s.velocity 0 0 = 0 := by
  have hz : (fun w => s.velocity w 0) = fun _ => 1 := by
    funext w
    rw [velocity, tang, tx_zero]
  rw [der, ← h.der_vel, hz]
  simp

theorem mixed (hg : ∀ᶠ w in 𝓝 z, s.Aligned a d w) (i : Fin 3) :
    δ s.c i.succ (Dξ s.p i d.rig.h) z.1 z.2 =
      s.τ z - der z Yz s.velocity i.succ i.succ := by
  have h := hg.self_of_nhds
  have dt := (s.c.contDiff_tau (n := 1)).differentiable one_ne_zero (yAt z 0)
  have ht : DifferentiableAt ℝ s.τ z :=
    dt.comp z (h.yproj 0).differentiableAt
  have he : fderiv ℝ s.τ z (ey i.succ) = 0 := by
    unfold τ
    rw [h.timeDeriv dt.hasDerivAt, yLin_ey, Pi.single_eq_of_ne (Ne.symm i.succ_ne_zero), zero_mul]
  have hv := differentiableAt_pi.mp h.vel i.succ
  rw [δ_apply, Chart.rate, ite_eq_right i.succ_ne_zero, one_smul]
  have hy := h.yproj i.succ
  have hloc : Function.uncurry (Dξ s.p i d.rig.h) =ᶠ[𝓝 z] fun w =>
      s.τ w * yAt w i.succ - s.c.B⁻¹ * s.velocity w i.succ :=
    (eventually_eventually_nhds.mpr hg).mono fun _ h => phase_momentum h i
  change hdiff _ _ z = _
  rw [hdiff_congr _ hloc,
    hdiff_eq _ ((ht.fun_mul hy.differentiableAt).fun_sub (hv.const_mul _)),
    fderiv_fun_sub (ht.fun_mul hy.differentiableAt) (hv.const_mul _),
    fderiv_fun_mul ht hy.differentiableAt, fderiv_const_mul hv]
  rw [_root_.sub_apply, _root_.add_apply, _root_.smul_apply, _root_.smul_apply,
    _root_.smul_apply, he, h.der_vel, hy.fderiv, ContinuousLinearMap.comp_apply, yLin_ey]
  rw [der, Y_space, map_smul]
  simp

local notation "β" => beta s.c s.p d.rig.h (Prod.fst z) (Prod.snd z)

theorem velocity_div (hg : ∀ᶠ w in 𝓝 z, s.Aligned a d w) :
    ∑ i, der z Yz s.velocity i i = 3 * s.τ z - 2 * β := by
  rw [Fin.sum_univ_succ, hg.self_of_nhds.vel_zero, zero_add]
  simp only [beta, Pi.smul_apply, smul_eq_mul, Finset.sum_apply, mixed hg,
    Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  ring

local notation "Z" => Chief.first (B s z) (dir (Station.x s z)) (Station.ρ s z) (Station.τ s z)
    β (Station.J s z) (der z Yz (Station.J s))

theorem Aligned.J_diff [PolarBase] (h : s.Aligned a d z) : DifferentiableAt ℝ s.J z :=
  (Chief.J_cd h.met_cd h.block_cd h.rho_cd k_cd h.pair h.ne).differentiableAt one_ne_zero

theorem sharp_skew [PolarBase] [Gravity.API] (hg : ∀ᶠ w in 𝓝 z, s.Aligned a d w) :
    let u := correct (Chief.P (s.met z) (s.block z) (s.k z))
      (Chief.L (s.met z) (s.block z) (s.ρ z) (s.k z) * Z)
    u + uᵀ = 0 := by
  have h := hg.self_of_nhds
  refine Chief.skew (t := s.velocity) ?_
    (h.rho_cd.differentiableAt one_ne_zero) h.rpos.ne' h.rho_der h.J_diff
  unfold velocity Chief.P
  exact transport_wave h.met_cd h.block_cd k_cd h.pair h.ne h.balanced h.vel (velocity_div hg)

def timeRow (s : Station) (z : Phase) := Chief.Q (s.ρ z)
def stressRow (s : Station) (z : Phase) := Chief.lower (s.B z) (dir (s.x z))
def dY (s : Station) (z : Phase) (i : Ix) : Lift ℝ :=
  s.c.rate i • fderiv ℝ s.J z (ey i)
def dMix (s : Station) (d : Pivot) (z : Phase) : Lift ℝ :=
  ∑ i : Fin 3, δ s.c i.succ d.rig.h z.1 z.2 • s.p • fderiv ℝ s.J z (eξ i)

theorem der_J (i : Ix) :
    der z Yz s.J i = (∑ j, s.c.J (yAt z) i j • s.dY z j) + e i • s.dMix d z := by
  simp only [der, Y, map_add, map_sum, map_smul, dY, dMix]

theorem carry_real :
    ∑ j, chartQ s.c (yAt z) j * s.dY z j =
      s.ρ z • ∑ i, post i * ∑ j, s.c.J (yAt z) i j • s.dY z j := by
  simp only [chartQ, Matrix.sum_mul, Matrix.mul_sum, Matrix.smul_mul, Matrix.mul_smul,
    mul_smul, Finset.smul_sum]
  rw [Finset.sum_comm]
  rfl

theorem split_sum (v : Lift ℝ) :
    s.ρ z • (∑ i, post i * (e i • v)) = s.timeRow z * v := by
  simp only [Matrix.mul_smul]
  simp [e, Pi.single_apply, timeRow, Chief.Q, Matrix.smul_mul]

theorem Z_eq :
    Z = (s.stressRow z - s.τ z • s.timeRow z) * s.J z +
      (∑ j, chartQ s.c (yAt z) j * s.dY z j) + s.timeRow z * (β • s.J z + s.dMix d z) := by
  simp only [Chief.first, der_J, Matrix.mul_add, Finset.sum_add_distrib, smul_add]
  rw [carry_real, split_sum, split_sum, sub_smul, Matrix.mul_sub, Matrix.sub_mul,
    Matrix.smul_mul, ← Matrix.mul_smul]
  unfold stressRow
  abel

variable [PolarBase] (hg : ∀ᶠ w in 𝓝 z, s.Aligned a d w)
include hg

theorem sd_J (v : Phase) :
    sd v d.rig.J z.1 z.2 = cx (fderiv ℝ s.J z v) := by
  have hloc : Function.uncurry d.rig.J =ᶠ[𝓝 z] fun w => cx (s.J w) :=
    hg.mono fun _ h => h.J
  change hdiff _ _ z = _
  rw [hdiff_congr _ hloc]
  exact (hdiff_map _ _ _ cx.toLinearMap).trans
    (congrArg _ (hdiff_eq v hg.self_of_nhds.J_diff))

theorem carry_eq :
    carry s.c s.p a.Q d.rig.J z.1 z.2 =
      ih s.p • cx (∑ j, chartQ s.c (yAt z) j * s.dY z j) := by
  rw [carry, Finset.sum_apply, Finset.sum_apply, map_sum, Finset.smul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [mx, hg.self_of_nhds.Q, transportD_apply, δ_apply]
  simp only [Pi.smul_apply, sd_J hg, dY, cx_mul, map_smul, Matrix.mul_smul]

omit [PolarBase] in
theorem bias_eq :
    (d.rig.J ⨟ bias s.c s.p (scalar d.rig.h)) z.1 z.2 =
      ih s.p • cx (β • s.J z) := by
  rw [scalar_bias, mx, hg.self_of_nhds.J, Pi.smul_apply, Pi.smul_apply,
    scalar_apply, Matrix.mul_smul, Matrix.mul_smul, Matrix.mul_one, map_smul]

theorem stir_eq :
    stir s.c s.p 1 d.rig.J (scalar d.rig.h) z.1 z.2 = ih s.p • cx (s.dMix d z) := by
  rw [stir, Finset.sum_apply, Finset.sum_apply, dMix, map_sum, Finset.smul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  have hm : δ s.c i.succ (scalar d.rig.h) = scalar (δ s.c i.succ d.rig.h) :=
    δ_map ..
  rw [stir, mx, transportD_apply, hm, Pi.smul_apply, Pi.smul_apply, scalar_apply,
    Matrix.mul_smul, Matrix.mul_smul, Matrix.mul_one, Dξ_apply,
    Pi.smul_apply, Pi.smul_apply, sd_J hg, map_smul, map_smul]

theorem first_eq :
    first s.c s.p a d z.1 z.2 = ih s.p • cx Z := by
  have h := hg.self_of_nhds
  rw [first, Pi.add_apply, Pi.add_apply, Pi.add_apply, Pi.add_apply,
    carry_eq hg, mx, h.lower, h.J, mx, h.Q, chartQ_time,
    Pi.add_apply, Pi.add_apply, bias_eq hg, stir_eq hg,
    Matrix.smul_mul, ← smul_add, ← smul_add, Matrix.mul_smul, Z_eq]
  simp only [map_add, cx_mul, smul_add]
  rfl

public theorem skew [Gravity.API] :
    let v := d.rig.raiseF (first s.c s.p a d) z.1 z.2
    v + vᵀ = 0 := by
  dsimp only
  have h := hg.self_of_nhds
  have hs (p x : CM SymIx SymIx) :
      correct p (ih s.p • x) = ih s.p • correct p x := by
    rw [correct, correct, transpose_smul, Matrix.mul_smul, smul_sub]
  rw [Rig.raiseF, fixup_apply, mx, first_eq hg, h.P, h.L, Matrix.mul_smul, hs,
    transpose_smul, ← cx_mul, ← cx_correct, ← cx_transpose, ← smul_add, ← map_add,
    sharp_skew hg, map_zero, smul_zero]

end Station

/-! ## Chart coefficient bookkeeping

Algebraic decompositions for the system matrix (used both here
and in supplying an elliptic supplement).
-/

variable (c : Chart) (p : ℝ) (d : Core) (j : ℤ) (w : Tensor)

@[expose] public section

/-- Matrix contribution from momentum. `ξ` in natural time and
frequency scaling. -/
def drift (y ξ : T) : Square ℝ :=
  ∑ i, ξ i • chartQ c y i

/-- The chart system coefficient (including damping), as a function
of natural normalized frequency. -/
def chartC (y ξ : T) : Square ℂ :=
  panel p d w (c.phys j y) - ih p • cx (c.tau (y 0) • chartQ c y 0) + cx (drift c y ξ)

end

public section

variable (y : T)

theorem drift_sum (ξ : T) :
    drift c y ξ = ∑ i, (c.rho y * (c.J y *ᵥ ξ) i) • post i := by
  simp only [drift, chartQ, Finset.smul_sum, smul_smul, mulVec, dotProduct,
    Finset.mul_sum, Finset.sum_smul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun k _ => ?_
  rw [mul_comm (ξ k), mul_assoc]

theorem momentum_K (A : Ix → Ix → M) (ξ : T) :
    Chief.K A (c.rho y) (c.J y *ᵥ ξ) = Chief.top A + drift c y ξ := by
  rw [Chief.K, drift_sum]

theorem drift_shift (h : ℝ) (ξ : X) :
    drift c y (tx 0 ξ) + h • chartQ c y 0 = drift c y (tx h ξ) := by
  simp only [drift, Fin.sum_univ_succ, tx_zero, tx_succ, zero_smul, zero_add]
  rw [add_comm]

theorem guide_Q (i : Ix) :
    (guide c p d j w).Q i y = pad c y • c.rate i • cx (chartQ c (Cyl.wrap y) i) := by
  simp only [guide, chartQ, map_sum, map_smul, cx_post, Finset.smul_sum, smul_smul]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [mul_comm _ (c.rate i)]

theorem guide_C :
    (guide c p d j w).C y = pad c y •
      (panel p d w (c.phys j (Cyl.wrap y)) -
        ih p • cx (c.tau (Cyl.wrap y 0) • chartQ c (Cyl.wrap y) 0)) := by
  rw [guide, chartQ_time, Chief.Q, map_smul, map_smul, cx_post, smul_smul (c.tau _),
    smul_comm (ih p), mul_comm (c.tau _)]

theorem guide_P (ξ : T) :
    (guide c p d j w).P p y ξ =
      pad c y • chartC c p d j w (Cyl.wrap y) (c.step (p⁻¹ • ξ)) := by
  rw [Guide.P, guide_C, chartC, smul_add]
  congr 1
  rw [drift, map_sum, Finset.smul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [guide_Q, map_smul, Chart.step_apply, Pi.smul_apply, smul_eq_mul,
    smul_comm (_ * _) (pad c y), mul_comm (c.rate i), mul_smul (_ * _)]

variable {c p d j w y} {a : Palette} {t : ℝ} {z : PS 3}

/-- A convenient way to satisfy the identities of the actual link. -/
theorem fit_guide {L : Gen}
    (hQ : ∀ i, a.Q i t z = cx (chartQ c (yAt (t,z)) i))
    (hC : a.C t z = chartC c p d j w (yAt (t,z)) (tx 0 (p⁻¹ • z.2)))
    (hs : a.src = Tuned.source p L) :
    Tuned.Fit c p a (guide c p d j w) L t z where
  Q i := by rw [guide_Q, hQ]; rfl
  src := by rw [hs]
  C := by
    rw [guide_P, hC, ← tx_smul, mul_zero, Chart.step, tx_zero, mul_zero, sp_tx]
    rfl

namespace Station

variable {s : Station} {v : Pivot} {z : Phase}

theorem Aligned.kappa (h : s.Aligned a v z) :
    s.c.J (yAt z) *ᵥ tx (v.rig.h z.1 z.2) (s.p⁻¹ • z.2.2) = s.ζ z := by
  rw [h.phase, Chart.J_mulVec, shift, add_sub_cancel_right]
  unfold ζ
  rw [wav, tx_zero]
  rfl

/-- The discrepancy in the system characteristic comparison is
just the discrepancy in the physical panel. -/
theorem Aligned.discrepancy (h : s.Aligned a v z)
    (hc : a.C z.1 z.2 = chartC s.c s.p d s.j w (yAt z) (tx 0 (s.p⁻¹ • z.2.2))) :
    (a.C + smu v.rig.h (a.Q 0) - (v.K + v.lower)) z.1 z.2 =
      panel s.p d w (s.x z) -
        (cx (Chief.top (linA (s.met z) (s.block z))) +
          ih s.p • cx (Chief.lower (s.B z) (dir (s.x z)))) := by
  simp only [Pi.sub_apply, Pi.add_apply, smu]
  rw [hc, h.Q, h.K, h.lower, chartC, ← h.kappa, ρ, momentum_K,
    ← drift_shift _ _ (v.rig.h z.1 z.2)]
  simp only [map_add, map_sub, map_smul, chartQ_time, smul_sub, τ, x]
  abel

end Station

/-- Away from the mask, no regularity needed. -/
theorem pass_zero (hp : pad c (tx t z.1) = 0)
    (j' : Synth) (F L : Gen) (n : ℕ) :
    (guide c p d j w).pass p j' F L n t z = 0 := by
  simp only [Guide.pass, guide_P, guide_Q]
  simp [guide, hp]

end

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stat.D.Wave
