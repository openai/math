module

public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.BroadInversion.Jac.SetupAndDifferentialAlgebra
public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.BroadInversion.Bridge.Definition
public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.Tactic
import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.BroadInversion.Ray.RetardedMomentsForBroadWake
import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.Hold
import OAI.Analysis.AsymptoticField.DirectionalJets
import OAI.Analysis.AsymptoticField.Ultrametric

/-!
# Prices and slow coefficients

`Coef` and `Var` feed into `Bridge`'s modesty and force-span assertions
with simple one-variable costs, the variable standing for the spin scale.
-/

open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section

namespace HarmonicTransfer.BroadInversion.Jac

open Analysis.AsymptoticField Set Bridge TrigonometricField Milieu
open scoped FastPack

variable [Scale]

/-! ### Slow coefficients as modest ones

We extend before the start of the tile, since the representative
is needed even on parts of the phase-and-delay domain not physically
sampled. This gives `Smooth`. It feeds both the differentiation
and inversion arguments.
-/

open Filter Topology

def longWake : Set BandPt :=
  {x | (x.1.1 ∈ timeTile.dom ∨ x.1.1 < Time.start) ∧ x.2 ∈ yBand.dom ∧ Bs / 4 < x.1.2}

lemma long_open : IsOpen longWake :=
  ((timeTile.isOpen.preimage continuous_fst.fst).union
    (isOpen_lt continuous_fst.fst continuous_const)).inter
    ((yBand.tile.isOpen.preimage continuous_snd).inter
      (isOpen_lt continuous_const continuous_fst.snd))

lemma macro_sub : macroWake ⊆ longWake :=
  fun _ hx => ⟨.inl hx.1.1.1, hx.1.2, hx.2⟩

lemma drop_macro {x} (xd : x ∈ physQ.dom) (xz : Bs / 4 < Frame.z x) :
    drop x ∈ macroWake := ⟨deckY.dom xd.1, xz⟩

def Smooth (f : PhysQ) (r : ℝ) : Prop :=
  ∃ g : BandPt → 𝓒, RegularOn g longWake ∧
    (∀ x ∈ longWake, JetBound macroCap g x r) ∧
    ∀ x ∈ physQ.dom, Bs / 4 < Frame.z x → f x = g (drop x)

section
open Time

private def hold (x : BandPt) : BandPt := ((waitTime x.1.1, x.1.2), x.2)

private lemma hold_mem : MapsTo hold longWake macroWake :=
  fun _ hx => ⟨⟨⟨wait_mem hx.1, trivial⟩, hx.2.1⟩, hx.2.2⟩

private lemma hold_jet {x : BandPt} (hx : x.1.1 < start) :
    PositiveOrderJetBound macroCap hold x macroCap := by
  let S := {t : 𝓡 | ‖t‖ ≤ ‖sig‖⁻¹}
  let Y := {y : 𝓡 | ‖y‖ ≤ 1}
  have : macroCap = (S ×ˢ S) ×ˢ Y := by ext; simp [macroCap, Prod.norm_def, S, Y]
  rw [this]
  have z : (0 : 𝓡) ∈ S := norm_zero.trans_le (by cost_le)
  let P := (S ×ˢ S) ×ˢ Y
  have h : PositiveOrderJetBound P id x P := .id ⟨⟨z, z⟩, by simp [Y]⟩ .rfl
  refine (((PositiveOrderJetBound.const start z).prod h.fst.snd).prod h.snd).congr ?_
  filter_upwards [continuous_fst.fst.continuousAt.eventually_lt continuousAt_const hx] with y hy
  rw [hold, wait_left hy.le]
  rfl

lemma Slow.extend {f r} (hf : Slow f r) : Smooth (pull f) r := by
  obtain ⟨g, hf, h⟩ := hf
  have he (x) (hx : x ∈ macroWake) : g (hold x) = g x := by
    rcases wait_early x.1.1 with e | ⟨e₁, e₂⟩
    · rw [hold, e]
    · rw [h _ (hold_mem (macro_sub hx)) e₁, h x hx e₂]; rfl
  refine ⟨fun x => g (hold x), hf.reg.comp ?_ (fun _ hx => (hold_mem hx).1), ?_, ?_⟩
  · exact ((regular_waitTime.after RegularOn.id.fst.fst).prod
      RegularOn.id.fst.snd).prod RegularOn.id.snd
  · intro x hx
    rcases hx.1 with t | t
    · have hm : x ∈ macroWake := ⟨⟨⟨t, trivial⟩, hx.2.1⟩, hx.2.2⟩
      exact (hf.jet _ hm).congr ((isOpen_macroWake.eventually_mem hm).mono he)
    · exact (hf.jet _ (hold_mem hx)).comp (hold_jet t)
  · intro x xd xz
    dsimp only
    rw [he _ (drop_macro xd xz)]
    exact (fst_apply _ xd).trans (hf.eq _ xd.1 xz)

end

namespace Smooth

variable {f g : PhysQ} {r s : ℝ}

lemma add (hf : Smooth f r) (hg : Smooth g s) : Smooth (f + g) (max r s) := by
  obtain ⟨F, hF, jF, eF⟩ := hf
  obtain ⟨G, hG, jG, eG⟩ := hg
  exact ⟨_, hF.add hG, fun _ hx => (jF _ hx).add (jG _ hx), fun _ xd xz =>
    congrArg₂ (· + ·) (eF _ xd xz) (eG _ xd xz)⟩

lemma sq (hf : Smooth f r) : Smooth (f ^ 2) (r ^ 2) := by
  obtain ⟨F, hF, jF, eF⟩ := hf
  rw [pow_two, pow_two]
  exact ⟨_, hF.mul hF, fun _ hx => (jF _ hx).mul (jF _ hx), fun _ xd xz =>
    congrArg₂ (· * ·) (eF _ xd xz) (eF _ xd xz)⟩

lemma inverse (hf : Smooth (f - 1) r) (hr : r < 1) (h : g * f = 1) :
    Smooth g 1 := by
  obtain ⟨F, hF, jF, eF⟩ := hf
  have unit (x) (hx : x ∈ longWake) : ‖F x + 1‖ = 1 :=
    (um_add_eq_right ((jF x hx).norm.trans_lt (by rwa [norm_one]))).trans norm_one
  have ne (x) (hx : x ∈ longWake) := norm_pos_iff.mp (zero_lt_one.trans_eq (unit x hx).symm)
  refine ⟨_, (hF.add (.const 1)).inv ne, ?_, ?_⟩
  · intro x hx
    have jet := (jF x hx).add (.const 1)
    rw [norm_one, max_eq_right hr.le] at jet
    exact jet.inv_unit (unit x hx)
  · intro x xd xz
    symm
    apply inv_eq_of_mul_eq_one_left
    rw [← eF _ xd xz, TrigonometricField.sub_apply, one_apply, sub_add_cancel]
    exact congrArg (fun v => v x) h

lemma pd (hf : Smooth f r) {v} (hv : drop v ∈ bandCap) :
    Smooth (pd v f) (‖sig‖ * r) := by
  obtain ⟨F, hF, jF, eF⟩ := hf
  refine ⟨dirDerivWithin univ (drop v) F, hF.cds_univ long_open [_], ?_, fun _ xd xz =>
    pd_macro (hF.mono macro_sub) eF v xd xz⟩
  exact fun _ hx => dirDerivWithin_macro (jF _ hx) hv

lemma dt (hf : Smooth f r) : Smooth (dt f) (‖sig‖ * r) :=
  hf.pd t_mem_bandCap

lemma dz (hf : Smooth f r) : Smooth (dz f) (‖sig‖ * r) :=
  hf.pd z_mem_bandCap

end Smooth

abbrev Costs := ℝ → ℝ

/-- Prove comparison of costs (using `cost_le`). -/
scoped macro &"toll" : tactic => `(tactic|
  (intro _ lo hi; cost_le [lo, hi]))

namespace Milieu

inductive Coef (p : Milieu) : PhysQ → Costs → Prop
  | mono {f r s} (hf : Coef p f r) (h : ∀ L, ‖sig‖ ≤ L → L ≤ 1 → r L ≤ s L) : Coef p f s
  | one : Coef p 1 (fun _ => 1)
  | neg {f r} : Coef p f r → Coef p (-f) r
  | add {f g r s} : Coef p f r → Coef p g s → Coef p (f + g) (fun L => max (r L) (s L))
  | mul {f g r s} : Coef p f r → Coef p g s → Coef p (f * g) (fun L => r L * s L)
  | off {f} : Peripheral f → Coef p f (fun _ => 0)
  | slow {f r} : Smooth f r → Coef p f (fun _ => r)
  | axial : Coef p p.u (fun _ => 1)
  | angular : Coef p p.v (fun L => L)

namespace Coef
variable {p : Milieu} {f g : PhysQ} {r s : Costs}

lemma zero : p.Coef 0 (fun _ => 0) := .off (fun _ _ _ => rfl)

lemma two : p.Coef 2 (fun _ => 1) := by
  have : p.Coef ((1 : PhysQ) + 1) (fun _ => 1) := by simpa using (one (p := p)).add one
  exact one_add_one_eq_two (R := PhysQ) ▸ this

lemma sub (hf : p.Coef f r) (hg : p.Coef g s) : p.Coef (f - g) (fun L => max (r L) (s L)) := by
  rw [sub_eq_add_neg]
  exact hf.add hg.neg

lemma sq (hf : p.Coef f r) : p.Coef (f ^ 2) (fun L => r L ^ 2) := by
  simp only [pow_two]
  exact hf.mul hf

end Coef

end Milieu

lemma Smooth.coef {f r} (hf : Smooth f r) (p : Milieu) : p.Coef f (fun _ => r) := .slow hf

/-! ### Reference estimates -/

namespace Milieu
variable (p : Milieu)

lemma smoothC : Smooth (p.C - 1) ‖hM‖ :=
  p.slow.area.extend

lemma smooth_dzC : Smooth (dz p.C) (‖sig‖ * ‖hM‖) := by
  have := p.smoothC.dz
  rwa [map_sub, dz, pd_one_Q, sub_zero] at this

lemma smoothZ : Smooth p.z ‖hM‖ := p.slow.Z.extend

lemma smoothB : Smooth p.B (‖sig‖ * ‖hM‖) := p.smoothZ.dz

lemma smoothAx : Smooth (pull p.b.pz) (‖sig‖ * ‖hM‖) := p.slow.pz.extend

lemma smooth_ic : Smooth p.ic 1 :=
  p.smoothC.inverse (by cost_le) p.ic_mul

lemma smooth_ig : Smooth p.ig 1 := by
  have h := p.smoothC.add p.smoothB.sq
  rw [← add_sub_right_comm, ← G] at h
  exact h.inverse (by cost_le) p.ig_mul

lemma cC_sub : p.Coef (p.C - 1) (fun _ => ‖hM‖) := p.smoothC.coef p

lemma cC : p.Coef p.C (fun _ => 1) := by
  rw [← sub_add_cancel p.C 1]
  exact (p.cC_sub.add .one).mono (by toll)

lemma cB : p.Coef p.B (fun _ => ‖sig‖ * ‖hM‖) := p.smoothB.coef p

lemma c_ic : p.Coef p.ic (fun _ => 1) := p.smooth_ic.coef p

lemma c_ig : p.Coef p.ig (fun _ => 1) := p.smooth_ig.coef p

lemma cu : p.Coef p.u (fun _ => 1) := .axial

lemma cv : p.Coef p.v (fun L => L) := .angular

lemma D_of_slow {f r} (hf : Smooth f r) (hr : 0 ≤ r)
    (ha : Peripheral (da f)) (hq : dq f = 0) :
    p.Coef (p.D f) (fun _ => ‖sig‖ * r) := by
  rw [p.D_one hq]
  refine (((hf.dt.coef p).add (p.cu.mul (hf.dz.coef p))).add
    (p.cv.mul (.off ha))).mono ?_
  intro _ lo hi
  cost_le [lo, hi, hr]

lemma cDC : p.Coef (p.D p.C) (fun _ => ‖sig‖ * ‖hM‖) := by
  have td := p.smoothC.dt
  have : dt (1 : PhysQ) = 0 := pd_one_Q _
  rw [map_sub, this, sub_zero] at td
  rw [p.D_one p.dq_C]
  exact (((td.coef p).add (p.cu.mul (p.smooth_dzC.coef p))).add
    (p.cv.mul (.off p.axis_C))).mono (by toll)

lemma cDB : p.Coef (p.D p.B) (fun _ => ‖sig‖ * (‖sig‖ * ‖hM‖)) :=
  p.D_of_slow p.smoothB (by cost_le) p.axis_B p.dq_B

lemma ch : p.Coef p.h (fun _ => ‖sig‖ * ‖hM‖) := by
  have h : p.C * p.h = p.D p.z := p.refOk.radial
  rw [p.solve_c h]
  exact (p.c_ic.mul (p.D_of_slow p.smoothZ (by cost_le) p.axis_z p.dq_z)).mono (by toll)

lemma c_hess {f r} (hf : Smooth f r) (hr : 0 ≤ r) :
    p.Coef (p.hess f) (fun _ => ‖sig‖ ^ 2 * r) := by
  refine (((hf.dt.dt.coef p).add ((Coef.two.mul p.cu).mul (hf.dz.dt.coef p))).add
    (p.cu.sq.mul (hf.dz.dz.coef p))).mono ?_
  intro _ _ _
  cost_le [hr]

lemma cr_sum : p.Coef (p.r + p.v ^ 2) (fun _ => ‖sig‖ ^ 2 * ‖hM‖) := by
  have h := p.c_hess p.smoothZ (by cost_le)
  have hp := (p.smoothAx.coef p).neg.add (p.cv.sq.mul p.cB)
  rw [r_sum_eq]
  exact (p.c_ig.mul (((h.add (hp.mul p.cB)).sub (p.cC.mul p.ch.sq)).add
    (.off (p.per_ang p.axis_z)))).mono (by toll)

lemma cr : p.Coef p.r (fun L => L ^ 2) := by
  rw [← add_sub_cancel_right p.r (p.v ^ 2)]
  exact (p.cr_sum.sub p.cv.sq).mono (by toll)

lemma cDu : p.Coef (p.D p.u) (fun _ => ‖sig‖ * ‖hM‖) := by
  rw [Du_eq]
  exact ((p.smoothAx.coef p).neg.sub (p.cr.mul p.cB)).mono (by toll)

lemma cDv : p.Coef (p.D p.v) (fun L => ‖sig‖ * ‖hM‖ * L) := by
  rw [Dv_eq]
  exact (p.c_ic.mul ((p.cDC.neg.mul p.cv).sub
    ((Coef.off p.off_pa).add (p.cr.mul (.off p.axis_z))))).mono (by toll)

lemma cDDB : p.Coef (p.D (p.D p.B)) (fun _ => ‖sig‖ ^ 3 * ‖hM‖) := by
  rw [p.D_two p.dq_B]
  exact (((p.c_hess p.smoothB (by cost_le)).add (p.cDu.mul (p.smoothB.dz.coef p))).add
    (.off (p.per_ang p.axis_B))).mono (by toll)

end Milieu

namespace Scene

variable (p : Scene)

/-! ### Jacobi coefficient estimates -/

lemma ctref : p.Coef p.tref (fun _ => ‖sig‖ ^ 2 * ‖hM‖) :=
  (p.ch.sq.sub p.cr_sum).mono (by toll)

lemma c_spring : p.Coef p.spring (fun _ => ‖sig‖ ^ 2 * ‖hM‖) :=
  ((p.smoothAx.dz.coef _).add (p.cr.mul (p.smoothB.dz.coef _))).mono (by toll)

lemma c_couple : p.Coef p.turnCoupling (fun _ => ‖sig‖ * ‖hM‖) :=
  (p.cv.mul (p.smooth_dzC.coef _)).mono (by toll)

lemma c_D_couple : p.Coef (p.D p.turnCoupling) (fun _ => ‖sig‖ ^ 2 * ‖hM‖) := by
  have ha : Peripheral (da (dz p.C)) := by
    rw [da, dz, pd_comm]
    exact p.axis_C.pd _
  have hq : dq (dz p.C) = 0 := by rw [dq, dz, pd_comm, ← dq, dq_C, map_zero]
  have h := p.D_of_slow p.smooth_dzC (by cost_le) ha hq
  rw [turnCoupling, D_mul]
  exact ((p.cDv.mul (p.smooth_dzC.coef _)).add (p.cv.mul h)).mono (by toll)

lemma c_forceZ : p.Coef p.forceZ (fun _ => ‖sig‖ ^ 3 * ‖hM‖) := by
  have h := p.cDDB.sub ((Coef.two.mul p.ch).mul p.cDB)
  exact (p.c_ig.mul ((h.add (p.ctref.mul (p.smooth_dzC.coef _))).sub
    (p.cB.mul p.c_spring))).mono (by toll)

lemma c_speedZ : p.Coef p.speedZ (fun _ => ‖sig‖ ^ 2 * ‖hM‖) :=
  ((p.c_ig.mul .two).mul (p.cDB.sub (p.ch.mul p.cB))).mono (by toll)

lemma c_speedTurn : p.Coef p.speedTurn (fun L => L) :=
  ((((p.c_ig.mul .two).mul p.cC).mul p.cv).neg).mono (by toll)

lemma c_posCoef (i j) : p.Coef (p.posCoef i j) (fun _ => Chart.mRate) := by
  cases i <;> cases j
  · exact (p.c_spring.neg.sub (p.cB.mul p.c_forceZ)).mono (by toll)
  · exact Coef.zero.mono (by toll)
  · exact (p.c_ic.mul p.c_D_couple).neg.mono (by toll)
  · exact Coef.zero.mono (by toll)

lemma c_velCoef (i j) : p.Coef (p.velCoef i j) (fun _ => Chart.nRate) := by
  cases i <;> cases j
  · exact (p.cB.mul p.c_speedZ).neg.mono (by toll)
  · exact (p.cB.mul p.c_speedTurn).neg.mono (by toll)
  · exact (p.c_ic.mul p.c_couple).neg.mono (by toll)
  · exact (p.c_ic.mul p.cDC).neg.mono (by toll)

/-! ### Reading prices in the ray chart -/

def Cheaper (r s : Costs) : Prop :=
  ∀ L, ‖sig‖ ≤ L → L ≤ Real.exp (-0.42) → r L ≤ s L

def Var (f : PhysQ) (r : Costs) :=
  p.k.Span p.a p.d (fun x => r (p.k.spin x.1) * p.M) f

lemma good : p.k.Good := p.chartOk.good

lemma M_pos : 0 < p.M := p.drive.pos

variable {p} {f g : PhysQ} {r s : Costs}

lemma cheaper_active (h : Cheaper r s) {x} (hx : x ∈ p.k.active) :
    r (p.k.spin x.1) ≤ s (p.k.spin x.1) :=
  (p.good.spin_bounds hx).elim (h _)

lemma quarter_half : Bs / 4 < Bs / 2 := by
  have : 0 < Bs := cpowN_pos _
  linarith

namespace Var

lemma basic (hf : p.Var f r) :
    p.k.Span p.a p.d (fun x => r (p.k.spin x.1) * p.M) f := hf

lemma mono (hf : p.Var f r) (h : Cheaper r s) : p.Var f s :=
  hf.basic.mono (fun _ hx => mul_le_mul_of_nonneg_right (cheaper_active h hx) p.M_pos.le)

lemma neg (hf : p.Var f r) : p.Var (-f) r := hf.basic.neg

lemma zero : p.Var 0 (fun _ => 0) :=
  (Chart.Span.zero).mono fun _ _ => by simp

lemma add (hf : p.Var f r) (hg : p.Var g s) : p.Var (f + g) (fun L => max (r L) (s L)) :=
  (hf.mono (s := fun L => max (r L) (s L)) (fun _ _ _ => le_max_left ..)).basic.add
    (hg.mono (fun _ _ _ => le_max_right ..)).basic

lemma sub (hf : p.Var f r) (hg : p.Var g s) : p.Var (f - g) (fun L => max (r L) (s L)) := by
  rw [sub_eq_add_neg]
  exact hf.add hg.neg

end Var

/-- Lower benchmark for the weight at nonzero mode. -/
abbrev floorW (L : ℝ) := max ‖sig‖ (Real.exp (-0.2101) * L)

end Scene

namespace Scene
variable (p : Scene)

lemma seen_z {x} (hx : x ∈ p.k.seen) : Bs / 4 < Frame.z x :=
  quarter_half.trans (Chart.seen_z hx)

lemma prime_mem : MapsTo (prime p.k) Ray.domain longWake := by
  intro x hx
  refine ⟨?_, hx.2.1, quarter_half.trans hx.2.2.2.2.1⟩
  rcases le_or_gt Time.start (p.k.time x) with h | h
  · exact .inl (Ray.retarded_ok hx.1 hx.2.2.2.2.2
      ((p.good.regular 0 1 (.inl rfl)).vel hx) h)
  · exact .inr h

lemma prime_reg : RegularOn (prime p.k) Ray.domain := by
  have ht : RegularOn p.k.tau Ray.domain := (p.good.regular 0 1 (.inl rfl)).regTau
  unfold prime Chart.time Ray.Pt.t Ray.Pt.z Ray.Pt.d Ray.Pt.y
  fun_prop

lemma prime_rotate : Periodic (prime p.k) := by
  intro x hx
  rw [prime, Chart.time, p.good.perTau x hx]
  rfl

lemma from_macro {f : Raw} {g : BandPt → 𝓒} {r : Ray.Pt → ℝ}
    (reg : RegularOn g longWake)
    (jet : ∀ x ∈ p.k.active, JetBound macroCap g (prime p.k x) (r x))
    (eq : ∀ x ∈ p.k.seen, f x = g (drop x)) : p.k.Modest f r := by
  refine ⟨_, reg.comp p.prime_reg p.prime_mem,
    fun _ hx => congrArg g (p.prime_rotate _ hx),
    fun _ hx => (jet _ hx).comp (p.chartOk.primeMap _ hx),
    fun _ _ _ hs ht => eq _ (hs.seen ht)⟩

/-- Coefficients have modest representatives, with actual local costs
paid at the spin scale. -/
lemma modest {f r} (hf : p.Coef f r) : p.k.Modest f (fun x => r (p.k.spin x.1)) := by
  induction hf with
  | mono _ h ih =>
    exact ih.mono fun _ hx => cheaper_active
      (fun L lo hi => h L lo (hi.trans (by cost_le))) hx
  | one => exact .one
  | neg _ ih => exact ih.neg
  | add _ _ a b => exact a.add_max b
  | mul _ _ a b => exact a.mul b
  | off hf =>
    exact Chart.Modest.zero.congr fun _ hx => (hf _ (p.good.seen_sub hx) (p.seen_z hx)).symm
  | slow hf =>
    obtain ⟨_, reg, j, e⟩ := hf
    exact p.from_macro reg (fun _ hx => j _ (p.prime_mem hx.1))
      (fun _ hx => e _ (p.good.seen_sub hx) (p.seen_z hx))
  | axial => exact p.chartOk.u_mod
  | angular => exact p.chartOk.v_mod

end Scene

lemma Milieu.Coef.act {p : Scene} {f g r s} (hf : p.Coef f r) (hg : p.Var g s) :
    p.Var (f * g) (fun L => r L * s L) :=
  (hg.basic.mulLeft (p.modest hf)).mono fun _ _ => (mul_assoc ..).ge

end HarmonicTransfer.BroadInversion.Jac

end

end OAI.MathematicalPhysics.NavierStokes
