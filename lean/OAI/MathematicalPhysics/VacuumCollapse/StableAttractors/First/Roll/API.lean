module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.Roll.Solve
-- begin internal
import all OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.Roll.Solve
import Mathlib.Analysis.Calculus.LineDeriv.Basic
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.Red.Packing
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.DSS.Core
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.Red.Scales
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcTaylorStep
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcSymFamily

-- end internal

/-!
# Radiation amplitudes

Completes the propagation API, with the amplitude launched from
the gas data, and its linearization.

- Launch data: support and symbol bounds, homogeneous propagation.
- Linearization: verify `Fields`'s algebraic extension of the raw variation
  is legitimate. Linearity (on directions with metric perturbation C¹
  off zero) uses that the background amplitude is supported on a
  well-controlled flow tube.
- Symbol bounds and propagation: Duhamel for the linearization,
  losing one derivative of the metric.
- Stability of hypotheses like Climate under patch shifts.
- Taylor: for power-small variation at unit symbol cost, transport at
  the perturbed metric holds up to quadratic error. Use symbol Taylor
  on the Hamiltonian.
-/

noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.Roll

open scoped Dominance Est

open Set Filter
open scoped Topology Accelerate FastAdditive

set_option autoImplicit false

attribute [local instance] Run.curr

-- begin internal

open Gauge

/-! ## Launch -/

section
open scoped Price
variable [Trial] {p : P} {g : Met}

/-- Normalized frequency argument sent to the gas profile. -/
def beam (p : P) : X 3 := u p.1 • p.2

lemma launch_eq (β : GasDir) (p : P) :
    launch β p = u p.1 * DSS.χ (pos p) * β (pos p) (beam p) * Red.window (len (beam p)) := rfl

lemma len_tick0 (hp : time p = 0) : radius p = len (pos p) :=
  le_antisymm ((radius_le p).trans (by rw [tick, hp, q_zero, abs_zero, zero_add])) (len_pos_le _)

lemma S_zero : S 0 = bank^2 := by rw [S, mul_zero, Real.cosh_zero, mul_one]

lemma launch_box {β : GasDir} (hb : 1024 ≤ bank) (hp : time p = 0)
    (hl : launch β p ≠ 0) : p ∈ Plan.core.box := by
  simp only [launch_eq, ne_eq, mul_eq_zero, not_or] at hl
  have x : pos p ∈ tsupport DSS.χ := subset_closure hl.1.1.2
  obtain ⟨x₁, x₂⟩ := DSS.tsupport_χ x
  have er := radius_eq p
  rw [len_tick0 hp, hp, S_zero] at er
  have hu : 0 < u p.1 := pos_of_mul_pos_left (by rw [← er]; linarith only [x₁]) (sq_nonneg _)
  have b := Red.window_spec.2.1 _ hl.2
  rw [beam, len_smul, abs_of_pos hu] at b
  obtain ⟨b₁, b₂⟩ := b
  refine ⟨hp, ?_, ?_⟩
  · rw [len_tick0 hp]
    constructor <;> price! only [hb, x₁, x₂, d_le]
  · change _ ∈ Icc (bank^100 * 1)⁻¹ (bank^100 * 1)
    have hp' := pos_of_mul_pos_right (lt_trans zero_lt_one b₁) hu.le
    have gap : 2^3 ≤ bank := by linarith only [hb]
    constructor <;> price! +logs only [gap, er, x₁, x₂, b₁, b₂, hu, hp']

lemma core_pos (hp : p ∈ Plan.core.box) : d/16 ≤ len (pos p) := by
  rw [← len_tick0 hp.1]; exact hp.2.1.1

lemma core_xne (hp : p ∈ Plan.core.box) : pos p ≠ 0 :=
  len_pos.mp ((show 0 < d/16 by price only [d_pos]).trans_le (core_pos hp))

variable {k : ℕ∞}

lemma u_reg {z : X 4} (hz : pun z ≠ 0) : CAt k u z := by
  unfold u
  est [show CAt k S (z 0) from S_smooth.contDiffAt,
    show CAt k pun z from pun_smooth.contDiffAt]
  exact (S_pos _).ne'

lemma joint_launch {A : Type} [TopologicalSpace A] {a : A} {β : A → GasDir}
    (h : ∀ x, x.1 ≠ 0 ∧ x.2 ≠ 0 → Joint k (fun b => Function.uncurry (β b)) a x)
    (hp : p ∈ Plan.core.box) :
    Joint k (fun b => launch (β b)) a p := by
  have cp := Plan.clear hp
  have bn : beam p ≠ 0 := smul_ne_zero cp.pos.ne' cp.2
  have le : (↑k : WithTop ℕ∞) ≤ (↑(⊤ : ℕ∞)) := by exact_mod_cast le_top
  have us : CAt k (fun p : P => u p.1) p := (u_reg cp.1).comp p contDiffAt_fst
  have xs : CAt k pos p := y_smooth.contDiffAt.comp p contDiffAt_fst
  have bs : CAt k beam p := us.smul contDiffAt_snd
  have χ := (DSS.window_χ.smooth.of_le le).contDiffAt.comp p xs
  have win := (Red.window_spec.1.of_le le).contDiffAt.comp p ((contDiffAt_len bn).comp p bs)
  have gas := (h (pos p, beam p) ⟨core_xne hp, bn⟩).comp (x := p)
    (joint_const_param (xs.prodMk bs))
  exact ((joint_const_param (us.mul χ)).mul gas).mul (joint_const_param win)

lemma launch_support (β : GasDir) (hb : 1024 ≤ bank) (p : P)
    (hp : time p = Plan.core.start) (off : p ∉ Plan.core.box) : launch β p = 0 :=
  not_ne_iff.mp fun ne => off (launch_box hb hp ne)

lemma Ready.pay_amp (hg : Ready g) (β : GasDir) : Payload .core g (launch β) 0 :=
  ⟨launch_support β hg.hb, fun _ _ => rfl⟩

end

-- end internal

section
variable [Run] {g G : ℋ Met} {β : ℋ GasDir} {p : ℋ P} {k r : ℋ ℝ}

-- begin internal

lemma Climate.launch_sym (hg : Climate g) (hi : Inputs k r G β) (hk : N.Lo 0 k)
    (hp : Ev (p ∈ Plan.core.box)) : N.g.Sym ⊤ (launch β) p (fun _ => k) r := by
  have tr := hg.core.box hp
  -- At launch, physical position as well as normalized frequency have
  -- size and inverse size subpower. Use unit costs for both maps.
  have p1 := hg.core.large tr
  have ip := unit_id (hg.core.dom tr)
  have us := viaOne ip.fst (u_sym p1)
  have xs : N.g.Sym ⊤ pos p (fun _ => 1) 1 := by
    have : N.g.Sym ⊤ (fun p => X.tail (event p)) p (fun _ => 1) 1 := by est [hg.core.event_sym hp]
    simpa only [event, pun, X.tail_cons] using! this
  have bs : N.g.Sym ⊤ beam p (fun _ => 1) 1 := by simpa only [one_mul] using! us.smul ip.snd
  have bm : N.Mag 0 (beam p) := by
    unfold beam; dominance [u_mag p1, hg.core.hard p tr]
  have bl := bm.len
  have lenb := bs.length (by dominance) (bm.lo.ne_zero.mono fun h => len_pos.mpr h)
  have xlo : N.Lo 0 (len (pos p)) := by
    dominance only [hp.mono core_pos, d_mag, Ev.all d_pos]
  -- Compact masks. Then pay for the gas factor at cost k.
  have wc := HasCompactSupport.of_support_subset_isCompact isCompact_Icc
    (show Function.support Red.window ⊆ Icc 1 2 from fun x hx =>
      Ioo_subset_Icc_self (Red.window_spec.2.1 _ hx))
  have win := viaOne lenb (N.g.sym_of_compactSupport wc Red.window_spec.1 _)
  have χ := viaOne xs (N.g.sym_of_compactSupport DSS.window_χ.compact DSS.window_χ.smooth _)
  have gas := (hi.launch _ _ (hp.mono core_xne) bm.lo.ne_zero).comp (x := p)
    (f := fun q => (pos q, beam q)) (c := fun _ => k)
    ((raise_drift (xs.prodMk bs) hk).fits (by
      rintro (_|_) <;> simp only [Sum.elim_inl, Sum.elim_inr] <;> dominance only [hk, xlo, bl]))
  exact (((raise_cost (us.mul χ) hk).mul gas).mul (raise_cost win hk)).mono (by dominance only [bl])

-- end internal

variable {b : ℋ Cell}

/-- Base amplitude: unit-cost damping, carried by the radiation tube,
transported up to negligible. Launch identity below (`initial`). -/
public theorem Background.amp_spec (hb : Background b) :
    Damped (amp b.g b.β) 1 1 ∧
    Ev (tsupport (amp b.g b.β) ⊆ seed b.g) ∧
    ∀ p : ℋ P, TinyAt (transport b.g (amp b.g b.β)) p := /-impl-/ by
  have H : Data .core b.g 0 (launch b.β) 0 1 1 :=
    ⟨hb.climate.core, lo_one, Generator.zero _ _,
      hb.climate.ready.mono fun hg => hg.pay_amp _,
      fun _ => hb.climate.launch_sym hb.inputs lo_one, fun _ _ => Sym.zero⟩
  simp only [amp, seed]
  exact ⟨H.damped, H.support, fun p => by
    simpa only [res_zero] using H.tiny modt_one modt_one (core_work p)⟩

variable {A : ℋ Type} [∀ [Cur], TopologicalSpace A]
  {B : ℋ (A → Cell)} [∀ [Cur], Nonempty A]

-- begin internal

omit [∀ [Cur], Nonempty A] in
lemma JCell.launch_family (h : JCell B) :
    Family (fun _ => Plan.core.box) (fun a => Roll.launch (B a).β) :=
  fun n => (h.launch n).mono fun hl a _ => joint_launch (hl a)

-- end internal

/-- Base amplitude in a family. -/
public theorem JCell.amp_family (h : JCell B) (hb : ∀ a : ℋ A, Background (B a)) :
    Family (fun _ => univ) (fun a => amp (B a).g (B a).β) := /-impl-/ by
  simp only [amp]
  exact h.metric.cut_family (fun a => (hb a).climate) (.zero _) h.launch_family (.zero _)
    (Ev.forall_dep.mpr fun a => (hb a).climate.ready.mono fun c => c.pay_amp _)

end

-- begin internal

/-! ## Linearization -/

section
variable [Trial]

-- The Hamiltonian is H ∘ input. Vary the metric slot of input.

def dir (d : Met) (p : P) := (d (pun p.1), (0 : P))
def δh (g d : Met) (p : P) := fderiv ℝ H (input g p) (dir d p)

variable {g : Met} {p : P}

lemma input_step (g d : Met) (p : P) (s : ℝ) :
    input g p + s • dir d p = input (g + s • d) p := Prod.ext rfl (by simp [input, dir])

lemma Ready.dh_eq (hg : Ready g) (hp : Clear p) (d : Met) : dh g d p = δh g d p := by
  have hf : DifferentiableAt ℝ H (input g p) :=
    (H_reg (hg.temporal _ hp.1).1 hp.2).diff le_top
  rw [dh, pd_real]
  change deriv (fun s => H (input (g+s•d) p)) 0 = _
  simp only [← input_step]
  exact hf.lineDeriv_eq_fderiv (v := dir d p)

lemma joint_dh {A : Type} [TopologicalSpace A] {a : A} {G D : A → Met} {k : ℕ∞}
    (hr : ∀ b, Ready (G b)) (hp : Clear p)
    (hg : Joint k G a (pun p.1)) (hd : Joint k D a (pun p.1)) :
    Joint k (fun b => dh (G b) (D b)) a p := by
  have jp : Joint k (fun _ q => pun q.1) a p :=
    joint_const_param (pun_smooth.contDiffAt.comp p contDiffAt_fst)
  have ji : Joint k (fun b => input (G b)) a p :=
    (hg.comp (x := p) (f := fun _ q => pun q.1) jp).prodMk joint_id
  have jd : Joint k (fun b => dir (D b)) a p :=
    (hd.comp (x := p) (f := fun _ q => pun q.1) jp).prodMk joint_const
  have hr' := H_reg ((hr a).temporal _ hp.1).1 hp.2
  refine ((ji.post (hr'.fderiv_right (WithTop.coe_le_coe.mpr le_top))).clm_apply jd).congr ?_
  filter_upwards [(continuous_snd.continuousAt (x := (a, p))).eventually hp.eventually] with x hx
  exact (hr x.1).dh_eq hx _

end

-- vh respects linear combinations locally among differentiable Hamiltonians.

lemma vh_linear {p : P} {f g h : P → ℝ} (hf : DifferentiableAt ℝ f p)
    (hg : DifferentiableAt ℝ g p) {a b : ℝ} (e : h =ᶠ[𝓝 p] fun q => a • f q + b • g q) :
    vh 0 h p = a • vh 0 f p + b • vh 0 g p := by
  rw [vh_L, vh_L, vh_L, ← map_smul, ← map_smul, ← map_add]
  refine congrArg vhL (Prod.ext (by simp) ?_)
  exact e.fderiv_eq.trans ((hf.hasFDerivAt.const_smul a).add (hg.hasFDerivAt.const_smul b)).fderiv

section
variable [Trial] {g : Met} {p : P}

lemma Ready.reg (hg : Ready g) : reg1 g :=
  fun _ hx => (hg.wild.good _ hx).smooth.of_le (by norm_num)

lemma Ready.dh_reg (hg : Ready g) (hp : Clear p) {d : Met} (hd : reg1 d) :
    CAt 1 (dh g d) p :=
  (joint_dh (G := fun _ => g) (D := fun _ => d) (a := ()) (fun _ => hg) hp
    (joint_const_param (hg.reg _ hp.1)) (joint_const_param (hd _ hp.1))).contDiffAt

lemma Ready.linearity (hg : Ready g) (hp : Clear p) {d e : Met} (hd : reg1 d) (he : reg1 e)
    (a b : ℝ) :
    vh 0 (dh g (a•d+b•e)) p = a • vh 0 (dh g d) p + b • vh 0 (dh g e) p := by
  refine vh_linear (hg.dh_reg hp hd).diff1 (hg.dh_reg hp he).diff1 ?_
  filter_upwards [hp.eventually] with q hq
  simp only [hg.dh_eq hq, δh, ← map_smul, ← map_add]
  exact congrArg _ (Prod.ext rfl (by simp [dir]))

lemma Ready.kick_off (hg : Ready g) (β : GasDir) (d : Met) (hp : p ∉ Plan.core.track g) :
    kick g β d p = 0 := by
  have off : amp g β =ᶠ[𝓝 p] 0 := by
    rw [amp]
    exact (hg.pay_amp β).away hg hp
  rw [kick, Pi.neg_apply, dtransport, off.fderiv_eq, fderiv_zero, Pi.zero_apply, zero_apply, neg_zero]

lemma Ready.pay_kick (hg : Ready g) (β γ : GasDir) (d : Met) :
    Payload .core g (launch γ) (kick g β d) :=
  ⟨launch_support γ hg.hb, fun _ => hg.kick_off β d⟩

/-- Ingredients for linearity at a fixed trial level. -/
structure Stage (g : Met) (β : GasDir) : Prop where
  ready : Ready g
  reg : ∀ p, CAt 1 (amp g β) p

namespace Stage

variable {β : GasDir} (h : Stage g β)
include h

lemma kick_cont {d : Met} (hd : reg1 d) : Continuous (kick g β d) := by
  apply (h.ready.pay_kick β β d).continuous h.ready
  exact fun p hp => ((h.reg p).continuousAt_fderiv (by simp) |>.clm_apply
    (vh_reg (k := 0) (h.ready.dh_reg (h.ready.clear hp) hd) 0).continuousAt).neg

lemma linear {j k : Met × GasDir} (hj : reg1 j.1) (hk : reg1 k.1) (a b : ℝ) :
    raw g β (a•j+b•k) = a • raw g β j + b • raw g β k := by
  unfold raw
  refine cut_linear (h.kick_cont hj) (h.kick_cont hk) _ _ ?_ ?_
  · intro p
    simp only [Prod.snd_add, Prod.smul_snd, launch_eq, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    ring
  intro p
  by_cases hp : p ∉ Plan.core.track g
  · simp [h.ready.kick_off _ _ hp]
  push Not at hp
  simp only [kick, Pi.neg_apply, dtransport, Prod.fst_add, Prod.smul_fst,
    h.ready.linearity (h.ready.clear hp) hj hk, map_add, map_smul, neg_add, smul_neg]

lemma damp_eq (j : Met × GasDir) (hj : reg1 j.1) :
    damp g β j = cut .core g 0 (launch j.2) (kick g β j.1) := by
  refine Hamel.extend_eq (raw g β) (fun j => reg1 j.1)
    (fun _ _ => contDiffAt_const)
    (fun hu hv x hx => (hu x hx).add (hv x hx))
    (fun a {_} hu x hx => (hu x hx).const_smul a) ?_ ?_ hj
  · intro u v hu hv
    simpa only [one_smul] using h.linear (j := u) (k := v) hu hv 1 1
  · intro a u hu
    simpa only [zero_smul, add_zero] using h.linear (j := u) (k := u) hu hu a 0

end Stage
end

/-! ## Symbol bounds and propagation -/

-- end internal

section
variable [Run] {g : ℋ Met} {b j : ℋ Cell} {k r : ℋ ℝ}

-- begin internal

lemma Background.stage (hb : Background b) : Ev (Stage b.g b.β) := by
  evt [hb.climate.ready, hb.amp_spec.1.reg_aux 1] with h r
  exact ⟨h, r⟩

lemma Variation.reg (hj : Variation j k r) : Ev (reg1 j.g) := by
  refine Ev.forall_iff.mpr fun x => Ev.imp_iff.mpr fun hx => ?_
  exact (Inputs.metric hj x hx).uc 1 le_top

-- end internal

/-- Exact launch values, base and variation. -/
public theorem Background.initial (hb : Background b) (hj : Variation j k r) :
    Ev (∀ p : P, p.1 0 = 0 →
      let l := fun β : GasDir =>
        let ξ := u p.1 • p.2
        u p.1 * DSS.χ (y p.1) * β (y p.1) ξ * Red.window (len ξ)
      amp b.g b.β p = l b.β ∧ damp b.g b.β (j.g, j.β) p = l j.β) := /-impl-/ by
  evt [hb.stage, hj.reg] with h hj
  intro p hp
  rw [amp, h.damp_eq _ hj, initial_core h.ready _ (h.ready.pay_amp _) hp,
    initial_core h.ready _ (h.ready.pay_kick _ _ _) hp]
  exact ⟨rfl, rfl⟩

-- begin internal

attribute [local instance] axesMat

lemma Variation.metric_sym (hj : Variation j k r) (hk : N.Lo 0 k)
    {z : ℋ (X 4)} (hz : Ev (Large z)) :
    N.g.Sym ⊤ (j.g ∘ pun) z (fun _ => k) r :=
  (Inputs.metric hj _ (hz.mono fun h => h.ne)).comp (x := z) (f := pun)
    (((pun_sym hz).drift.reprice (fun _ => by dominance)
      (fun _ => by dominance [S_dom_len hz])).fits_inv)

variable {p : ℋ P}

lemma Variation.dir_sym (hj : Variation j k r) (hk : N.Lo 0 k)
    (hp : Ev (Large p.1)) (hξ : N.Mag 0 p.2) :
    N.g.Sym ⊤ (dir j.g) p (fun _ => k) r :=
  ((hj.metric_sym hk hp).comp (x := p) (f := Prod.fst)
    (fits_raise_one (unit_id (phase_dom hp hξ)).fst hk)).prodMk Sym.zero

lemma Climate.dh_sym (hg : Climate g) (hj : Variation j k r) (hk : N.Lo 0 k)
    (hp : Ev (Large p.1)) (hξ : N.Mag 0 p.2) :
    N.g.Sym ⊤ (dh g j.g) p (fun _ => k) r := by
  have fs := viaOne (hg.input_sym hp hξ) (fderiv_sym (hg.H_at_input hp hξ))
  have ds : N.g.Sym ⊤ (δh g j.g) p (fun _ => k) r := by
    simpa only [one_mul] using! (raise_cost fs hk).eval (hj.dir_sym hk hp hξ)
  refine ds.congr ?_
  evt [hp, hξ.lo.ne_zero, hg.ready] with hp ne hg
  exact (Clear.eventually (p := p) ⟨hp.ne, ne⟩).mono fun _ hc => hg.dh_eq hc _

lemma Background.kick_sym (hb : Background b) (hj : Variation j k r) (hk : N.Lo 0 k)
    (hp : Ev (Large p.1)) (hξ : N.Mag 0 p.2) :
    N.g.Sym ⊤ (kick b.g b.β j.g) p (fun _ => k) (weight p * (k*r)) :=
  ((raise_cost (fderiv_sym (hb.amp_spec.1 p)) hk).eval
    (vh_sym (hb.climate.dh_sym hj hk hp hξ) (t := 0) (by dominance only))).neg.mono
    (by unfold weight; dominance only)

-- end internal

/-- Linearized propagation. The cost k of the perturbation is inherited
by the variation; also lose one k in size, from differentiating the
variation Hamiltonian to build the vector field. -/
public theorem Background.damp_spec (hb : Background b) (hj : Variation j k r)
    (hk : N.Lo 0 k) (hkm : N.Modt k) (hr : N.Modt r) :
    Damped (damp b.g b.β (j.g, j.β)) k (k * r) ∧
    Ev (tsupport (damp b.g b.β (j.g, j.β)) ⊆ seed b.g) ∧
    ∀ p : ℋ P, TinyAt
      (transport b.g (damp b.g b.β (j.g, j.β)) + dtransport b.g j.g (amp b.g b.β)) p := /-impl-/ by
  have pl := hb.climate.core
  have H : Data .core b.g 0 (launch j.β) (kick b.g b.β j.g) k (k*r) :=
    ⟨pl, hk, Generator.zero _ _, hb.climate.ready.mono fun h => h.pay_kick _ _ _,
      fun _ hp => (hb.climate.launch_sym hj hk hp).mono (by dominance),
      fun p hp => hb.kick_sym hj hk (pl.large hp) (pl.hard p hp)⟩
  -- Replace the actual variation (defined via linear extension)
  -- with the cut solution. Then Data gives the bounds directly.
  have eq : Ev (damp b.g b.β (j.g, j.β) = cut .core b.g 0 (launch j.β) (kick b.g b.β j.g)) := by
    evt [hb.stage, hj.reg] with h hj
    exact h.damp_eq _ hj
  refine ⟨fun p => (H.damped p).congr (eq.mono fun e => Filter.EventuallyEq.of_eq e), ?_, ?_⟩
  · evt [eq, H.support] with e sup
    rwa [e, seed]
  intro p a
  refine (H.tiny hkm (hkm.mul hr) (core_work p) a).congr ?_
  evt [eq]
  rw [eq, kick, res_neg]

end

section
variable [Run] {A : ℋ Type} [∀ [Cur], TopologicalSpace A]
  {B J : ℋ (A → Cell)} [∀ [Cur], Nonempty A]

-- begin internal

omit [Run] [∀ [Cur], Nonempty A] in
lemma JCell.reg (h : JCell J) : Ev (∀ a, reg1 (J a).g) :=
  (h.metric 1).mono fun h a _ hx => (h a _ hx).contDiffAt

lemma kick_family (h : JCell B) (hb : ∀ a : ℋ A, Background (B a)) (hj : JCell J) :
    Family (fun a => Plan.core.track (B a).g) (fun a => kick (B a).g (B a).β (J a).g) := by
  intro k
  have hr : Ev (∀ a, Ready (B a).g) := Ev.forall_dep.mpr fun a => (hb a).climate.ready
  evt [hr, h.metric (k+1), hj.metric (k+1), h.amp_family hb (k+1)] with hr hg hd ha
  simp only [Nat.cast_add, Nat.cast_one] at hg hd ha
  intro a p hp
  have hc := (hr a).clear hp
  exact (((ha a p trivial).fderiv (j := k) le_rfl).clm_apply
    (joint_vh (joint_dh hr hc (hg a _ hc.1) (hd a _ hc.1)) 0)).neg

-- end internal

/-- Family of variations: only need the regularity of perturbations. -/
public theorem JCell.damp_family (h : JCell B) (hb : ∀ a : ℋ A, Background (B a)) (hj : JCell J) :
    Family (fun _ => univ) (fun a => damp (B a).g (B a).β ((J a).g, (J a).β)) := /-impl-/ by
  intro k
  have hs : Ev (∀ a, Stage (B a).g (B a).β) := Ev.forall_dep.mpr fun a => (hb a).stage
  have fam := h.metric.cut_family (fun a => (hb a).climate) (.zero _) hj.launch_family
    (kick_family h hb hj) (hs.mono fun hs a => (hs a).ready.pay_kick _ _ _) k
  evt [hs, hj.reg, fam] with hs hj fam
  have eq (a : A) : damp (B a).g (B a).β ((J a).g, (J a).β) =
      cut .core (B a).g 0 (Roll.launch (J a).β) (kick (B a).g (B a).β (J a).g) :=
    (hs a).damp_eq _ (hj a)
  simpa only [eq] using fam

end

/-! ## Patching of hypotheses -/

-- begin internal

lemma patch_ne {n : ℕ} {x : X n} (i : ℤ) (hx : x ≠ 0) : (2 : ℝ)^i • x ≠ 0 :=
  smul_ne_zero (by positivity) hx

lemma gas_patch {β : GasDir} (hb : Red.Gas 2 β) (i : ℤ) : Red.Gas 2 (DSS.patch i β) where
  zeroX p := by rw [DSS.patch, smul_zero, hb.zeroX]
  zeroP _ := hb.zeroP _
  hom _ := hb.hom _
  reg x p hx hp :=
    (hb.reg _ _ (patch_ne i hx) hp).comp (x, p) (f := fun z => ((2 : ℝ)^i • z.1, z.2)) (by fun_prop)
  bound := hb.bound.imp fun _ h _ => h _

-- end internal

section
variable [Run] {g : ℋ Met} {b j : ℋ Cell} {k r : ℋ ℝ} {β : ℋ GasDir}

-- begin internal

lemma patch_fits {n : ℕ} (x : ℋ (X n)) (k : ℋ ℝ) (i : ℋ ℤ) :
    N.g.Fits ⊤ (fun y => (2 : ℝ)^i • y) x (fun _ => k / len x)
      (fun _ => k / len ((2 : ℝ)^i • x)) := by
  refine Fits.of_linear ((2 : ℝ)^i • ContinuousLinearMap.id ℝ (X n)) fun a b => ?_
  simp only [smul_apply, ContinuousLinearMap.id_apply, map_smul, len_smul]
  dominance

-- end internal

public theorem Climate.patch (hg : Climate g) (i : ℋ ℤ) :
    Climate (DSS.patch i g) := /-impl-/
  { metric x hx :=
      (hg.metric _ (hx.mono fun h => patch_ne i h)).comp (patch_fits x 1 i)
    temporal := hg.temporal.mono fun h _ hx => h _ (patch_ne i hx)
    gentle := (hg.gentle.and hg.wild).mono fun h => h.1.scale h.2 (t := 2^i) (by positivity) }

-- begin internal

lemma Inputs.patch (h : Inputs k r g β) (i : ℋ ℤ) : Inputs k r (DSS.patch i g) (DSS.patch i β) where
  metric x hx := (h.metric _ (hx.mono fun h => patch_ne i h)).comp (patch_fits x k i)
  symm := h.symm.mono fun e _ hx => e _ (patch_ne i hx)
  gas := h.gas.mono fun e => gas_patch e i
  launch x ξ hx hξ := (h.launch _ _ (hx.mono fun h => patch_ne i h) hξ).comp
    (x := (x, ξ)) (f := fun a => ((2 : ℝ)^i • a.1, a.2))
    (((patch_fits x k i).comp (f := Prod.fst) (x := (x, ξ)) Fits.fst_proj).prodMk Fits.snd_proj)
  per_g := h.per_g.mono fun e => e.patch i
  zero := h.zero.mono fun e => by rw [DSS.patch, smul_zero, e]
  per_β := h.per_β.mono fun e => e.patch i

-- end internal

public theorem Background.patch (hb : Background b) (i : ℋ ℤ) :
    Background (patch i b) := /-impl-/
  ⟨hb.inputs.patch i, hb.climate.patch i⟩

public theorem Variation.patch (hj : Variation j k r) (i : ℋ ℤ) :
    Variation (patch i j) k r := /-impl-/
  Inputs.patch hj i

public theorem variation_zero (k r : ℋ ℝ) : Variation 0 k r := /-impl-/
  { metric := fun _ _ => Sym.zero
    symm := Ev.all (fun _ _ _ _ => rfl)
    gas := Ev.all ⟨fun _ => rfl, fun _ => rfl, fun _ _ _ _ => (mul_zero _).symm,
      fun _ _ _ _ => contDiffAt_const, 0, fun _ _ _ => abs_zero.le⟩
    launch := fun _ _ _ _ => Sym.zero
    per_g := Ev.all (fun _ => rfl)
    zero := Ev.all rfl
    per_β := Ev.all (fun _ => rfl) }

end

section
variable {A : ℋ Type} [∀ [Cur], TopologicalSpace A] {B : ℋ (A → Cell)}

public theorem JCell.patch (h : JCell B) (i : ℋ ℤ) : JCell (fun a => patch i (B a)) := /-impl-/ by
  constructor
  · intro k
    evt [h.metric k] with m
    intro a x hx
    exact (m a _ (patch_ne i hx)).comp (x := x) (f := fun _ x => (2 : ℝ)^i • x)
      (joint_const.smul joint_id)
  · intro k
    evt [h.launch k] with l
    intro a x hx
    exact (l a ((2 : ℝ)^i • x.1, x.2) ⟨patch_ne i hx.1, hx.2⟩).comp
      (x := x) (f := fun _ x => ((2 : ℝ)^i • x.1, x.2))
      ((joint_const.smul joint_id.fst).prodMk joint_id.snd)

public theorem jcell_zero : JCell (A := A) 0 := /-impl-/
  ⟨fun _ => Ev.all (fun _ _ _ => joint_const),
    fun _ => Ev.all (fun _ _ _ => joint_const)⟩

end

/-! ## Low variation and Taylor error -/

section

variable [Run] {b j : ℋ Cell} {r : ℋ ℝ} {e : ℝ}

/-- Control along a low symbol perturbation of power-small amplitude. -/
public theorem Background.perturb_temporal (hb : Background b) (hj : Variation j 1 r)
    (hr : N.Mag e r) (hn : e < 0)
    {t : ℋ ℝ} (ht : N.g.Dom t 1) {x : ℋ (X 4)} (hx : Ev (x ≠ 0)) :
    Ev (Temporal ((b.g + t • j.g) x) ∧
      temporalSize ((b.g + t • j.g) x) ≤ bank ^ (0.01 : ℝ) + 1) := /-impl-/ by
  refine temporal_stable_bank (· ^ (0.01 : ℝ))
    ((hb.climate.temporal.and hx).mono fun h => h.1 x h.2) ?_ hn ?_
  · evt [hx, hb.inputs.symm, Inputs.symm hj] with hx bs js
    intro i k
    simp only [Pi.add_apply, Pi.smul_apply, bs _ hx i k, js _ hx i k]
  · simp only [Pi.add_apply, Pi.smul_apply, add_sub_cancel_left]
    dominance [(Inputs.metric hj _ hx).val]

end

-- begin internal

section
variable [Trial]

def wave (b : Cell) := amp b.g b.β
def echo (b j : Cell) := damp b.g b.β (j.g, j.β)
def total (b j : Cell) := wave b + echo b j

lemma total_zero (b : Cell) : total b 0 = wave b := by
  change wave b + damp _ _ 0 = _
  rw [map_zero, add_zero]

lemma patchAmp_eq (b j : Cell) (i : ℤ) :
    patchAmp b j i = total (patch i b) (patch i j) := rfl

lemma Stage.total_support {b j : Cell} (hb : Stage b.g b.β) (hj : reg1 j.g) :
    tsupport (total b j) ⊆ Plan.core.track b.g := by
  rw [total, wave, amp, echo, hb.damp_eq _ hj]
  refine (tsupport_add ..).trans (union_subset ?_ ?_)
  · exact (hb.ready.pay_amp b.β).support hb.ready
  · exact (hb.ready.pay_kick _ _ _).support hb.ready

def rem (b j : Cell) (q : P) :=
  h (b.g + j.g) q - (h b.g q + dh b.g j.g q)

end

section
variable [Run]

/-- Unit symbol cost variation bounded by r, where r too is subpower. -/
structure Low (b j : ℋ Cell) (r : ℋ ℝ) : Prop where
  bg : Background b
  var : Variation j 1 r
  bd : N.Bd 0 r

/-- Power-small case. -/
structure Pert (b j : ℋ Cell) (r : ℋ ℝ) (e : ℝ) : Prop extends Low b j r where
  mag : N.Mag e r
  neg : e < 0

variable {b j : ℋ Cell} {r : ℋ ℝ} {e : ℝ}

lemma Low.shift (h : Low b j r) (i : ℋ ℤ) : Low (patch i b) (patch i j) r :=
  ⟨h.bg.patch i, h.var.patch i, h.bd⟩

lemma Pert.shift (h : Pert b j r e) (i : ℋ ℤ) : Pert (patch i b) (patch i j) r e :=
  ⟨h.toLow.shift i, h.mag, h.neg⟩

-- Crude symbol bounds without tracking the damping weight

def Mild (a : ℋ (P → ℝ)) (s : ℋ ℝ) : Prop :=
  ∀ p : ℋ P, N.g.Sym ⊤ a p (fun _ => 1) s

lemma Damped.mild {a : ℋ (P → ℝ)} (ha : Damped a 1 r) : Mild a r := by
  intro p
  have wpos : Ev (0 < w p.1) := Ev.all (w_pos _)
  have wle : Ev (w p.1 ≤ 1) := Ev.all (w_le _)
  exact (ha p).mono (by dominance)

lemma Mild.reg {a : ℋ (P → ℝ)} (ha : Mild a r) :
    Ev (∀ p, DifferentiableAt ℝ a p) :=
  Ev.forall_iff.mpr fun p => ((ha p).uc 1 le_top).mono fun h => h.differentiableAt (by simp)

lemma Background.wav (hb : Background b) : Mild (wave b) 1 := hb.amp_spec.1.mild

lemma Low.ech (h : Low b j r) : Mild (echo b j) r := by
  simpa only [one_mul] using!
    (h.bg.damp_spec h.var lo_one modt_one h.bd.modt).1.mild

lemma Low.tot (h : Low b j r) : Mild (total b j) 1 :=
  fun p => (h.bg.wav p).add ((h.ech p).mono (by dominance [h.bd]))

lemma Low.support (h : Low b j r) : Ev (tsupport (total b j) ⊆ Plan.core.track b.g) := by
  evt [h.bg.stage, h.var.reg] with hb hj
  exact hb.total_support hj

namespace Pert

variable (pt : Pert b j r e)
include pt

lemma adm {x : ℋ (X 4)} (hx : Ev (x ≠ 0)) {t : ℋ ℝ} (ht : N.g.Dom t 1) :
    N.g.Adm ((b.g + t•j.g) x) :=
  adm_of (· ^ (0.01 : ℝ) + 1) (pt.bg.perturb_temporal pt.var pt.mag pt.neg ht hx)

lemma temporal : Ev (∀ x, x ≠ 0 → Temporal ((b.g+j.g) x)) :=
  Ev.forall_iff.mpr fun x => Ev.imp_iff.mpr fun hx => by
    simpa only [one_smul] using (pt.adm hx (t := 1) (by dominance)).temporal

lemma regular : Ev (reg1 (b.g+j.g)) := by
  evt [pt.bg.climate.ready, pt.var.reg] with hb hj
  exact fun _ hx => (hb.reg _ hx).add (hj _ hx)

variable {p : ℋ P} (hp : Ev (Large p.1)) (hξ : N.Mag 0 p.2)
include hp hξ

attribute [local instance] axesMat

/-- Quadratic symbol error by Taylor in the metric. -/
lemma quadratic : N.g.Sym ⊤ (rem b j) p (fun _ => 1) (r ^ 2) := by
  unfold rem
  have base : N.g.Sym ⊤ (input b.g) p (fun _ => 1) 1 := pt.bg.climate.input_sym hp hξ
  have variation := pt.var.dir_sym lo_one hp hξ
  have step (t : ℋ ℝ) (ht : Ev (t ∈ Icc 0 1)) :
      N.g.Sym ⊤ H (input b.g p + t • dir j.g p) (fun _ => 1) 1 := by
    obtain ⟨_, _⟩ := Ev.and_iff.mp ht
    simp only [input_step]
    exact H_sym (pt.adm (hp.mono fun hz => hz.ne) (by dominance)) hp hξ
  have hd := variation.drift.mono (t := 1) (by dominance only [pt.bd])
  refine (taylor_step 1 base.drift variation hd step).congr ?_
  evt [hp, hξ.lo.ne_zero, pt.bg.climate.ready] with hp ne hg
  filter_upwards [(show Clear p from ⟨hp.ne, ne⟩).eventually] with q hq
  have e := input_step b.g j.g q 1
  simp only [one_smul] at e
  rw [hg.dh_eq hq, tape_evalAt_one, e]
  rfl

end Pert
end

section
variable [Trial]

lemma split_transport {b j : Cell} {p : P}
    (wa : DifferentiableAt ℝ (wave b) p) (ec : DifferentiableAt ℝ (echo b j) p)
    (f : DifferentiableAt ℝ (h b.g) p) (g : DifferentiableAt ℝ (dh b.g j.g) p)
    (d : DifferentiableAt ℝ (rem b j) p) :
    transport (b.g + j.g) (total b j) p =
      transport b.g (wave b) p +
      (transport b.g (echo b j) + dtransport b.g j.g (wave b)) p +
      fderiv ℝ (echo b j) p (vh 0 (dh b.g j.g) p) +
      fderiv ℝ (total b j) p (vh 0 (rem b j) p) := by
  have split : ham (b.g + j.g) p =
      vh 0 (rem b j) p + (ham b.g p + vh 0 (dh b.g j.g) p) := by
    unfold ham
    rw [show h (b.g + j.g) = rem b j + (h b.g + dh b.g j.g) by
      ext; simp only [Pi.add_apply, rem, sub_add_cancel]]
    simp only [vh_L, ← map_add, fderiv_add d (f.add g), fderiv_add f g, Prod.mk_add_mk,
      add_zero, zero_add]
  simp only [total, transport, dtransport, split, Pi.add_apply, fderiv_add wa ec, add_apply,
    map_add, smul_add]
  abel

end

-- end internal

/-- Low symbol perturbation of power-small amplitude. At the perturbed
metric, transport holds to quadratic accuracy. -/
public theorem Background.perturb_transport [Run] {b j : ℋ Cell} {r : ℋ ℝ} {e : ℝ}
    (hb : Background b) (hj : Variation j 1 r)
    (hr : N.Mag e r) (hn : e < 0)
    {p : ℋ P} (hp : Ev (Large p.1)) (hξ : N.Mag 0 p.2) :
    N.g.Sym ⊤ (transport (b.g + j.g) (amp b.g b.β + damp b.g b.β (j.g, j.β)))
      p (fun _ => 1) (r ^ 2) := /-impl-/ by
  have pt : Pert b j r e := ⟨⟨hb, hj, by dominance⟩, hr, hn⟩
  have F := hb.climate.h_sym hp hξ
  have G := hb.climate.dh_sym hj lo_one hp hξ
  have D := pt.quadratic hp hξ
  -- Bound the four terms in the transport splitting above.
  have pay : N.g.Dom (freq ^ (2*e)) (r ^ 2) := by
    dominance only [hr, show N.Mag (2*e) (freq ^ (2*e)) from N.pow_mag _]
  have base := (hb.amp_spec.2.2 p (2*e)).mono pay
  have linear := ((hb.damp_spec hj lo_one modt_one pt.bd.modt).2.2 p (2*e)).mono pay
  have cross := (fderiv_sym (pt.toLow.ech p)).eval (vh_sym G (t := 0) (by dominance only))
  have quad := (fderiv_sym (pt.toLow.tot p)).eval (vh_sym D (t := 0) (by dominance only))
  refine (((base.add linear).add (cross.mono (by dominance only))).add
    (quad.mono (by dominance only))).congr ?_
  evt [hb.wav.reg, pt.toLow.ech.reg, F.uc 1 le_top, G.uc 1 le_top, D.uc 1 le_top] with wa ec f g d
  filter_upwards [f.ev_nat, g.ev_nat, d.ev_nat] with q f g d
  exact split_transport (wa q) (ec q) f.diff1 g.diff1 d.diff1

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.Roll
