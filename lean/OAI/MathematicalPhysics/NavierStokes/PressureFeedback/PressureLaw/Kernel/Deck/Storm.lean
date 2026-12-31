module

public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.PressureLaw.Kernel.Deck.AtmosphereForKernelEstimates
public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.PressureLaw.PressureInducedByStress
public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.PressureLaw.GateAlgebra

/-!
# Through the kernel

Paper III Part N. Send a Cloud through bare kernels
(gaining one grade), through transmission (preserving grade),
and through watch/divergence (losing one). Deduce gate estimates
including the commutator gains and the net loss of two.
-/

open OAI.Analysis.PotentialTheory.BiotSavart
open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section
namespace PressureFeedback.PressureLaw
open Analysis.AsymptoticField Set
open scoped FastCol Matrix Matrix.Norms.Elementwise Quick

variable [Scale]

namespace Kernel.Deck
open Drift

variable {X : Deck} {s : Bool → Shot} {δ p : ℝ} {k : ℕ}

/-!
## Bare kernels on compact inputs
-/

section
variable [NearlyInternal.ColKernelTheory]

section
variable {q : Shot} (h : q.OK X.Ω)
include h

private theorem newt_act (i) : Act X.Ω (Source X.Ω) (q.newt X.Ω i) :=
  (newt_joint (Scene.const .univ X.op h) i).static (mem_univ (0 : 𝓡))

private theorem bare_act (i) : Act X.Ω (Source X.Ω) (bare X.Ω q i) :=
  have d := h.regReciprocal X.op
  (newt_act h i).comp (Act.multiply d).source fun g => g.smul_left d

private theorem newt_bare (i f) :
    EqOn (q.newt X.Ω i f) (bare X.Ω q i (fun x => q.density x * f x)) X.Ω :=
  (newt_act h i).congr
    (fun _ hx => (inv_mul_cancel_left₀ (h.density_pos hx).ne' _).symm)

theorem twist_sub (b : Edge) {f g} (hf : Source X.Ω f) (hg : Source X.Ω g) :
    EqOn (twist X.Ω q b (fun x => f x - g x)) (twist X.Ω q b f - twist X.Ω q b g) X.Ω := by
  intro x hx
  have r := ((RegularOn.const b.n).dot ((RegularOn.const (q.Y x)).sub h.regY)).pow b.j
  have a := bare_act h b.i
  exact (a.congr (fun _ _ => mul_sub ..) hx).trans
    (a.sub (hf.smul_left r) (hg.smul_left r) hx)

end

/-! ### Twisted estimate -/

namespace Air
variable (a : X.Air s δ) (b : Edge) {f : Twins 𝓡}
include a

theorem still_twist (h : X.Pay δ ∅ k f p) (hc : ∀ i, Tucked X.Ω (f i)) :
    X.Pay δ X.A (k + (b.j + 1)) (fun i => twist X.Ω (s i) b (f i)) (X.D ^ 8 * p) := by
  have hs i : Source X.Ω (f i) := ⟨h.reg i, hc i⟩
  have t i := (a.seed i).rise_twist b (hc i) (h.plus i).tab a.rise
  by_cases e : δ = 1
  · subst δ
    exact Pay.basic t
  refine ⟨t, (t _).tab, (t _).tab, ?_, a.pos.le⟩
  obtain ⟨d, r⟩ := a.follow e
  have v := (a.seed true).budget_twist b ((hs true).sub (hs false)).tucked h.pair.diff
  have u := (a.seed false).compare_twist b (hc false) h.pair.left d (a.seed true) r
  refine ((v.add u).mono (by rw [mul_left_comm, max_self])).congr X.op.isOpen ?_
  intro x hx
  simp only [twist_sub (a.seed true).ok b (hs true) (hs false) hx, Pi.sub_apply]
  abel

end Air

namespace Wind

/-- Recover vertical step (and a smoothing gain). Keep comparison. -/
def still : X.Wind δ :=
  ⟨∅, X.A, univ, 1, 1, empty_subset _, .rfl, isClosed_univ,
    .const 1, fun _ _ _ _ => dirDerivWithin_const _ _, zero_le_one,
    fun a b => fun h hc _ => by simpa using a.still_twist b h hc⟩

/-- Feed Wisp mask; extract factor H⋅r. No comparison. -/
def blow {w r} (m : Wisp X.Ω w r) (z : IsClosed X.A) (d : X.Dense) : X.Wind 1 :=
  ⟨X.A, ∅, X.A, w, X.H * r, .rfl, empty_subset _, z, m.reg,
    fun i h _ hx => m.dirDerivWithin_horizontal X.op hx
      (by simp [Horizontal, asymptoticUnitVec, h.symm]),
    by trop [m.nonneg],
    fun a b => fun h hc hi => Pay.basic fun i =>
      plain ((a.seed i).kill_twist b d z (hc i) (hi i) (h.plus i) m)⟩

end Wind

/-!
## Cloud through a bare kernel
-/

namespace Drift.Cloud

/-- Through a component of the bare kernel, gain a grade. -/
theorem entry {a : X.Air s δ} {u : X.Wind δ} {n : Axis} {c : X.Pocket}
    {f} (h : (a.pre u n c).Cloud k p f)
    (hk : n.j ≤ k) (r : Fin 3) :
    (a.post u n).Cloud (k + 1) (u.G * (X.D ^ 8 * p))
      (fun i y => bare X.Ω (s i) r (f i y)) := by
  have hj := n.order
  have t i := bare_act (a.seed i).ok r
  induction h with
  | congr _ e m => exact m.congr fun i y => (t i).congr (e i y)
  | add hf hg m q =>
    exact (m.add q).congr fun i y =>
      (t i).add ⟨hf.reg i y, c.tucked_inter (hf.inside i y)⟩
        ⟨hg.reg i y, c.tucked_inter (hg.inside i y)⟩
  | @atom d f hd hf hi =>
    change d ≤ n.j at hd
    -- Re-center the power of the anchor offset. Out of d factors,
    -- put m of them into the kernel, getting their grade back.
    let z := n.z s
    let b (m : Fin (d + 1)) : Edge := ⟨⟨n.n, m, n.unit, by omega⟩, r⟩
    let g (m : Fin (d + 1)) (i) := twist X.Ω (s i) (b m) (u.w * f i)
    let coeff (m : Fin (d + 1)) (i) y x :=
      (d.choose m : 𝓡) * (y - z i x) ^ (d - m)
    refine (sum (d := d) (f := fun m i y x => coeff m i y x * g m i x)
      (fun m => ?_)).congr ?_
    · have e := u.pay a (b m) hf (fun i => c.tucked_inter (hi i))
        (fun i => (hi i).mono inter_subset_left)
      refine ((atom (l := a.post u n) (d := d - m) ((Nat.sub_le ..).trans hd)
        (e.level (by dsimp [b]; omega)) (fun _ _ _ _ => trivial)).number
        (IsUltrametricDist.norm_natCast_le_one _ (d.choose m))).congr ?_
      intro i y x _
      simp [puff, coeff, g, z, mul_assoc, Air.post]
    · intro i y x hx
      have s₀ : Source X.Ω (u.w * f i) := Source.smul_left ⟨hf.reg i, c.tucked_inter (hi i)⟩ u.reg
      have gap := (RegularOn.const n.n).dot ((RegularOn.const ((s i).Y x)).sub (a.seed i).ok.regY)
      refine (t i).binomial (y - z i x) _ (fun m => s₀.smul_left (gap.pow m))
        (Nat.lt_succ_self d) ?_ hx
      intro v _
      simp only [puff, Air.pre, dotProduct_sub, Pi.mul_apply]
      rw [show y - n.z s i v = (y - z i x) + (z i x - z i v) by change y - z i v = _; abel]
      rfl

end Drift.Cloud
end

/-!
## Through divergence and watch
-/

open Matrix
variable {l : X.Drift δ}

namespace Drift

/-- Vector cloud. -/
def VC (l : X.Drift δ) (k : ℕ) (p : ℝ) (f : Horizon AsymptoticVector3) : Prop :=
  ∀ r, l.Cloud k p (fun i y x => f i y x r)

/-- Matrix cloud. -/
def MC (l : X.Drift δ) (k : ℕ) (p : ℝ) (f : Horizon AsymptoticMatrix3) : Prop :=
  ∀ r t, l.Cloud k p (fun i y x => f i y x r t)

namespace VC
variable {f : Horizon AsymptoticVector3}

theorem neg (h : l.VC k p f) : l.VC k p (-f) :=
  fun r => (h r).neg

theorem reg (h : l.VC k p f) (i y) : RegularOn (f i y) X.Ω :=
  .pi fun r => (h r).reg i y

theorem inside (h : l.VC k p f) (i y) : Inside X.Ω l.K (f i y) :=
  .of_zero fun _ hx hn => funext fun r => ((h r).inside i y).zero_at hx hn

theorem deriv (h : l.VC (k + 1) p f)
    (hk : l.j ≤ k) {r : Fin 3} (hr : r ≠ 2) :
    l.VC k (X.D * X.P * p)
      (fun i y => dirDerivWithin univ (asymptoticUnitVec r) (f i y)) :=
  fun t => ((h t).deriv hk hr).congr fun i y _ hx =>
    (((h.reg i y).regAt (X.op.isOpen.mem_nhds hx)).cdr.dirDerivWithin_apply t _).symm

end VC
end Drift

private theorem expand (l : Lamp) (u v : AsymptoticVector3) (r t) :
    l.lead (vecMulVec u v) r t = ∑ b, v b * l.lead (vecMulVec u (asymptoticUnitVec b)) r t := by
  nth_rw 1 [← sum_smul_asymptoticUnitVec v]
  simp only [vecMulVec_add, vecMulVec_smul, Lamp.lead_add, Lamp.lead_smul,
    Fin.sum_univ_three]
  rfl

namespace Air
variable (a : X.Air s δ)
include a

theorem frame (k) : X.Pay δ X.A k (fun i x => (s i x).L.G) (X.P ^ 2) :=
  (a.lamp k).plays.G

private theorem ray (k) (b c : Fin 3) :
    X.Pay δ X.A k (fun i x => (s i x).L.lead
      (vecMulVec (asymptoticUnitVec b) (asymptoticUnitVec c))) (X.P ^ 2) := by
  have e (d) : (X.concert a.pos.le X.A k).Has .coef 0
    (fun _ _ => (asymptoticUnitVec d : AsymptoticVector3)) :=
    (Pay.const a.pos.le (asymptoticUnitVec d)).mono (by simp [norm_asymptoticUnitVec])
  exact (a.lamp k).plays.lead ((e b).outer (e c) .r)

private theorem row {f} (h : l.VC k p f) (r) :
    l.MC k (X.P ^ 2 * p)
      (fun i y => (s i).reduce (Shot.oneRow r (f i y))) := by
  intro m n
  simp only [Shot.reduce, Shot.oneRow, fun i y x => expand (s i x).L (asymptoticUnitVec r) (f i y x)]
  exact .sum3 fun b => (h b).mul (((a.ray k r b).window l.sub).entry m n)

theorem div (hk : l.j ≤ k)
    {f} (h : l.MC (k + 1) p f) :
    l.VC k (X.P ^ 6 * p) (fun i y => (s i).divT (f i y)) := by
  have g := (a.frame (k + 1)).window l.sub
  have d := (a.density (k + 1)).window l.sub
  have flux (b) : l.VC (k + 1) (X.P * (X.P ^ 2 * p))
      (fun i y x => (s i).density x • ((f i y x) * (s i x).L.G).col b) := by
    intro r
    simp only [Pi.smul_apply, smul_eq_mul, col_apply, mul_apply]
    exact .scale (.sum3 fun t => (h r t).mul (g.entry t b)) d
  have e := (a.inverse k).window l.sub
  intro r
  exact ((((flux 0).deriv hk (by decide : (0 : Fin 3) ≠ 2) r).add
    ((flux 1).deriv hk (by decide : (1 : Fin 3) ≠ 2) r)).scale e).mono
      (by trop [(h 0 0).nonneg])

/-- Watch against a fixed reader priced as a probe. -/
theorem watch (hk : l.j ≤ k)
    {W : Twins AsymptoticMatrix3} (hW : X.Pay δ X.A k W (X.P ^ 11))
    {f} (h : l.VC (k + 1) p f) :
    l.Cloud k (X.P ^ 15 * p) (fun i y => (s i).watch (W i) (f i y)) := by
  have h₀ : (X.concert a.pos.le X.A k).Has .coef 11 W := hW
  have h₁ : X.Pay δ X.A k (fun i x => W i x * (s i x).L.G) (X.P ^ 13) :=
    h₀.matMul (a.lamp k).plays.G .r
  have term (r : Fin 3) (hr : r ≠ 2) : l.Cloud k (X.P ^ 15 * p)
      (fun i y x => (W i x * (s i x).L.G).col r ⬝ᵥ dirDerivWithin univ
        (asymptoticUnitVec r) (f i y) x) :=
    .sum3 fun t => ((h.deriv hk hr t).scale ((h₁.window l.sub).entry t r)).mono
      (by trop [(h t).nonneg])
  exact (term 0 (by decide)).add (term 1 (by decide))

variable [NearlyInternal.ColKernelTheory]

/-- Horizontal form of transmission on each row:
reduce, take horizontal divergence (losing a grade),
apply bare kernel (gaining a grade). -/
theorem tr {u : X.Wind δ} {n : Axis} {c : X.Pocket}
    (hk : n.j ≤ k)
    {f} (h : (a.pre u n c).VC (k + 1) p f) :
    (a.post u n).VC (k + 1) (u.G * (X.P ^ 10 * p))
      (fun i y => (s i).tr X.Ω (f i y)) := by
  intro r
  have src i y : Source X.Ω (f i y) :=
    ⟨h.reg i y, c.tucked_inter (h.inside i y)⟩
  have d := a.div hk (a.row h r)
  refine Cloud.congr (Cloud.sum3
    (f := fun i y x m => (s i).newt X.Ω m (fun b =>
      (s i).divT ((s i).reduce (Shot.oneRow r (f i y))) b m) x)
    (fun m => ?_))
      (fun i y _ hx => (a.seed i).ok.tr_horizontal X.op (src i y) r hx)
  have e := (d m).scale ((a.density k).window u.left)
  exact ((e.entry hk m).mono (by trop [u.nonneg, (h 0).nonneg])).congr
    fun i _ => newt_bare (a.seed i).ok _ _

end Air

/-!
## Output estimates
-/

variable {E : Type} {E₀ : ℕ → Type} [Model E E₀]
    [NormedAddCommGroup E] [NormedSpace 𝓡 E]

/-- Estimate covering all uses: output on a common masked input
in both models, with a factor of G on the price. -/
def Sends (X : Deck) (δ : ℝ) (lo hi : ℕ)
    (D : (AsymptoticVector3 → E) → Prop)
      (T : Bool → (AsymptoticVector3 → E) → AsymptoticVector3 → E) : Prop :=
  ∀ (u : X.Wind δ) {f p}, D f → Inside X.Ω u.zone f → PlusTab (X.box lo) u.J X.jump f p →
    X.Pay δ u.L hi (fun i => T i (u.w • f)) (u.G * (X.P ^ 42 * p))

/-- Channel data paid through grade 10, enough for the gates. -/
structure Input (X : Deck) (δ : ℝ) (Q : Set AsymptoticVector3)
    (v : Twins AsymptoticVector3) (c : Twins Duo) : Prop where
  dir : X.Pay δ X.A 10 v X.P
  coef : X.Pay δ X.A 10 c X.P
  inside (i) : Inside X.Ω Q (c i)

variable [NearlyInternal.ColKernelTheory]

namespace Sends
variable [ModelVectorSpace E E₀] {lo hi : ℕ} {D : (AsymptoticVector3 → E) → Prop}
    {T : Bool → (AsymptoticVector3 → E) → AsymptoticVector3 → E} {f : AsymptoticVector3 → E}

theorem recover (h : X.Sends δ lo hi D T)
    (hf : D f) (hp : Tab (X.box lo) f p) :
    X.Pay δ X.A hi (fun i => T i f) (X.P ^ 42 * p) := by
  simpa [Wind.still] using h .still hf (fun _ _ _ => trivial) (plain hp)

end Sends

namespace Air
variable (a : X.Air s δ)
include a

/-- Transmission preserves levels ≥ 1. -/
theorem sends_tr {l : ℕ} (hl : 1 ≤ l) :
    X.Sends δ l l (Tucked X.Ω) (fun i => (s i).tr X.Ω) := by
  obtain _ | k := l
  · omega
  intro u f p hd hi hp
  obtain ⟨K, hk, hko, hf⟩ := hd
  let c : X.Pocket := ⟨K, hk, hko⟩
  let n : Axis := ⟨0, 0, by simp, by decide⟩
  have h := Pay.same a.pos.le hp
  have b : (a.pre u n c).VC (k + 1) p (fun _ _ => u.w • f) := by
    intro r
    refine Cloud.congr (Cloud.atom (Nat.le_refl 0) (h.apply r)
      (fun _ x hx hn => ?_)) ?_
    · have n : f x ≠ 0 := fun e => hn (congrFun e r)
      exact ⟨hi x hx n, hf x hx n⟩
    · intro i y x _
      simp [puff, pre]
  have t := a.tr (Nat.zero_le k) b
  exact Pay.triple fun r => ((t r).land rfl).mono (by trop [u.nonneg, hp.nonneg])

variable [Projection]
variable {v z : Twins AsymptoticVector3} {c d : Twins Duo}

/-- Through a gate: start at lo; take j copies of the anchor
offset, reaching grade lo+j; apply divergence, tr, watch
(losing two); land at the diagonal anchor for commutation. -/
theorem sends_gate (hq : X.Pocket)
    (hc : X.Input δ hq.K v c) (hd : X.Input δ hq.K z d)
    {n : AsymptoticVector3} (hn : ‖n‖ ≤ 1)
    {j lo hi : ℕ} (step : Step lo hi j) :
    X.Sends δ lo hi (fun _ => True)
      (fun i => (s i).gate X.Ω (v i) (z i) (c i) (d i) n j) := by
  intro u f p _ hi' hp
  obtain ⟨hj, hlo, hl, hhi⟩ := step
  obtain ⟨k, hk⟩ : ∃ k, k + 2 = lo + j := ⟨lo + j - 2, by omega⟩
  have hjk : j ≤ k := by omega
  let R i := (s i).lead (v i) (c i)
  let W i := (s i).lead (z i) (d i)
  have r : X.Pay δ X.A 10 R (X.P ^ 11) :=
    (a.lamp 10).plays.attack hc.dir.plays hc.coef.plays
  have e : X.Pay δ X.A 10 W (X.P ^ 11) :=
    (a.lamp 10).plays.attack hd.dir.plays hd.coef.plays
  have ir i : Inside X.Ω hq.K (R i) :=
    ((a.seed i).ok.hose_lead X.op (hc.dir.reg i)).inside hq.small.isClosed (hc.inside i)
  let m : Axis := ⟨n, j, hn, hj⟩
  let F i y x := (y - m.z s i x) ^ j * (u.w x * f x)
  have b : (a.pre u m hq).MC (k + 2) (p * X.P ^ 11)
      (fun i y x => F i y x • R i x) := by
    intro l t
    refine Cloud.congr (Cloud.atom (Nat.le_refl j)
      (((Pay.same a.pos.le hp).level (by omega)).mul
       (((r.window u.left).level (by omega)).entry l t))
      (fun i x hx h => ⟨hi' x hx (left_ne_zero_of_mul h), ir i x hx ?_⟩)) ?_
    · exact fun hz => right_ne_zero_of_mul h (by rw [hz]; rfl)
    · intro i y x _
      simp [puff, F, mul_assoc, pre]
  have t := a.tr hjk (a.div (Nat.le_succ_of_le hjk) b).neg
  have g := a.watch hjk (e.level (by omega)) t
  refine (((g.land rfl).level (by omega)).mono (by trop [u.nonneg, hp.nonneg])).congr ?_
  intro i x hx
  exact ((a.seed i).ok.runs X.op (hc.dir.reg i) (hd.dir.reg i)
    ⟨hc.coef.reg i, hq.tucked (hc.inside i)⟩ ⟨hd.coef.reg i, hq.tucked (hd.inside i)⟩ n j).anchored
    (u.reg.smul hp.tab.reg) hx

end Air
end Kernel.Deck
end PressureFeedback.PressureLaw

end

end OAI.MathematicalPhysics.NavierStokes
