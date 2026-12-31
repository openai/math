module

public import OAI.MathematicalPhysics.NavierStokes.VorticityPreparation.LocalizedVorticity.Tools
import OAI.MathematicalPhysics.NavierStokes.VorticityPreparation.LocalizedVorticity.PaletteAlgebra
import OAI.MathematicalPhysics.NavierStokes.VorticityPreparation.LocalizedVorticity.ShieldStatement
import OAI.Analysis.Calculus.JetBounds.HolderComposition
import OAI.Analysis.IncompressibleFlow.Vorticity.Algebra


open OAI.Analysis.Calculus.JetBounds OAI.Analysis.Fourier.RectangularTorus
open OAI.Analysis.IncompressibleFlow.Vorticity OAI.Analysis.PotentialTheory.BiotSavart
open OAI.Analysis.VectorCalculus
open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

noncomputable section

namespace VorticityPreparation.LocalizedVorticity

open Set Shield
open scoped FastVector Finance

/-! ## Comparing storage at differing proxies -/

section

open SDK

variable {c : Caps} [c.Funds]

theorem Env.Charged.breeze_nudge {e e' : Env} {I t}
    (he : c.Spring Set.univ c.E0 I e)
    (h : e.Nudge c.toRoom I t e') (ht : t ≤ c.V ^ (-3 : ℝ)) :
    Breeze c I e' :=
  (he.nudge h).weaken (by finance) (by finance [ht]) (by finance [ht])

namespace Shield.SaveLaw

/-- Lipschitz bound for re-evaluation after small changes.
A polynomial cost allows absolute pricing even of the
weather and proxy changes. -/
theorem stability {S A d R} (h : SaveLaw c S A d R)
    {e e' q q' u v t M}
    (ht : 0 < t) (ht' : t ≤ c.V ^ (-8 : ℝ))
    (he : c.Spring Set.univ c.E0 S.I e) (hne : e.Nudge c.toRoom S.I t e')
    (hq : c.Proxy S.I q) (hnq : c.IsProxy S.I (q' - q) t)
    (hu : IsPacket R u) (hb : SupLe u M)
    (hv : IsPacket R v) (near : SupLe (v - u) t) :
    SupLe (saved c S A e' q' d R v - saved c S A e q d R u)
      (c.V ^ (10 : ℝ) * (M + 1) * t) := by
  obtain ⟨r, s, rd, rn, ts, s0, sr, cost⟩ :=
    SDK.dilate_test (η := c.V ^ (5 : ℝ) * t) (by finance [ht]) (by finance [ht'])
  have small (z) (hz : z ∈ disk) : ‖s z‖ * t ≤ c.V ^ (-3 : ℝ) := by
    finance [ht, cost z hz]
  have br (z) (hz : z ∈ disk) :=
    he.breeze_nudge (hne.line (by finance) (s z)) (small z hz)
  have wi (z) (hz : z ∈ disk) : Wide c S.I (q + s z • (q' - q)) :=
    (hq.add (hnq.smul _)).weaken (by finance [small z hz])
  have pkt (z) : IsPacket R (u + s z • (v - u)) := hu.add ((hv.sub hu).smul _)
  have bound (z) (hz : z ∈ disk) : SupLe (u + s z • (v - u)) (M + 1) :=
    hb.add ((near.smul _).mono ((small z hz).trans (by finance)))
  have saved_test := h.test br wi (fun z _ => pkt z) bound
    (TestEnv.hol_const.line TestEnv.hol_const ts)
    (fun _ _ => TestVF.hol_const.add (TestVF.hol_const.smul ts))
    (TestVF.hol_const.add (TestVF.hol_const.smul ts))
  have disk_bound := saved_test.disk_bound
    (fun z hz => (h.saves (br z hz) (wi z hz) (pkt z) (bound z hz)).sup) rd
  simp only [sr, s0, Env.line_one hne.ν, Env.line_zero, one_smul, zero_smul, add_zero,
    add_sub_cancel, rn] at disk_bound
  exact disk_bound.mono (by unfold inflation; finance [hb.nonneg, ht])

end Shield.SaveLaw

end

/-! ## The flask run

The replay for wrapping in storage. Just use the uncut evolution
of the combined input. The fields corresponding to active output
are read from **only** the passenger of the original active inlet.
And each store is read back separately (thus without dividing by fee).
-/

namespace Bottle

variable {ι κ σ : Type}

structure Run (c : Caps) (S : MotionSchedule) (B : Board κ) (W : Board σ) where
  e : Env
  F : VF
  z : σ → VF

variable {c : Caps} {S : MotionSchedule} {B : Board κ} {W : Board σ}

namespace Run

variable (r : Run c S B W)

abbrev input := r.F + W.weight c r.z

abbrev emission := run c.toRoom S r.e r.input
abbrev test := probe c.toRoom S r.e r.input
abbrev box (i) := (W.port i).packet c.toRoom (r.z i)

def active := B.extract 2 (r.test r.F S.b)
def cargo (i) := (W.port i).extract (4 * W.rad i) (r.test (r.box i) S.b)

abbrev out := Sum.elim r.active r.cargo
abbrev final := B.weight c r.active + W.weight c r.cargo

theorem active_eq : r.active = B.extract 2 (r.test r.F S.b) := rfl

theorem cargo_eq (i) :
    r.cargo i = (W.port i).extract (4 * W.rad i) (r.test (r.box i) S.b) := rfl

end Run

abbrev exitBoard (B : Board κ) (W : Board σ) := (B.grow 2).sum (W.grow 4)

/-- Conditions from a successful attachment which don't reference the
choice of bias (so we can ask on an entire disk). In particular:
successful evolution, moderate passenger size, cheap reassembly errors. -/
structure Sound (r : Run c S B W) : Prop where
  plays : Show c S r.e r.input (c.u 80000)
  ok : B.OK c
  fee : ∀ i, (c.u 100)⁻¹ ≤ B.fee i
  warehouse : W.OK c
  well : WellField c.L r.F
  laden : W.Has r.z
  active : ∀ t ∈ S.I, SupLe (r.test r.F t) (c.u 700)
  boxes : ∀ i t, t ∈ S.I → SupLe (r.test (r.box i) t) (c.u 700)
  delivery : SupLe (r.test r.F S.b - B.weight c r.active) (c.j 7900)⁻¹
  reassemble (i) : SupLe (r.test (r.box i) S.b - (W.port i).packet c.toRoom (r.cargo i))
    (c.j 7900)⁻¹

namespace Sound

variable {r : Run c S B W} (h : Sound r)
include h

theorem active_board : (B.grow 2).Loose c :=
  h.ok.widen (by norm_num) (by norm_num)

theorem cargo_board : (W.grow 4).Loose c :=
  h.warehouse.widen (by norm_num) (by norm_num)

theorem ware_radius (i) : 0 < 4 * W.rad i := by finance [h.warehouse.rad i]

variable [c.Funds]

theorem exit : S.b ∈ S.I := h.plays.prefix.time

theorem box (i) : WellField c.L (r.box i) :=
  h.warehouse.loose.well_isPacket i (h.laden i)

variable [KernelTheory] [Chamber.ViscousTheory]

theorem has_active : (B.grow 2).Has r.active := by
  rw [r.active_eq]
  exact h.ok.loose.has_extract (by norm_num) (h.plays.prefix.probe_well h.well h.exit).toSol

theorem has_cargo : (W.grow 4).Has r.cargo := by
  intro i
  rw [r.cargo_eq]
  exact (W.port i).extract_isPacket (h.ware_radius i)
    (h.plays.prefix.probe_well (h.box i) h.exit).toSol

theorem has : (exitBoard B W).Has r.out :=
  h.has_active.sum h.has_cargo

theorem final_well [Finite κ] [Finite σ] : WellField c.L r.final :=
  (h.active_board.well h.has_active 1).add (h.cargo_board.well h.has_cargo 1)

end Sound

/-! ## Testing the flask run

The stamp only uses direct evaluations (evolution, passengers,
extraction, reassembly). Thus this is routine, given soundness!
-/

section

open SDK

variable [c.Funds]
variable [Finite σ]
variable [KernelTheory] [Chamber.ViscousTheory]

theorem hol {r : ℂ → Run c S B W} (h : ∀ z ∈ disk, Sound (r z))
    (he : TestEnv .hol S.I (fun z => (r z).e))
    (hf : TestVF .hol (fun z => (r z).F))
    (hw : ∀ i, TestVF .hol (fun z => (r z).z i)) :
    Track.Hol S.I (fun z => (r z).emission) disk ∧
      ∀ i, TestVF .hol (fun z => (r z).out i) := by
  have h₀ := h 0 (Metric.mem_ball_self zero_lt_one)
  have w := h₀.warehouse.loose
  have tin : TestVF .hol (fun z => (r z).input) :=
    hf.add (w.test_load (fun z hz => (h z hz).laden) (fun _ => Test.one) hw)
  obtain ⟨f, p⟩ := Scene.test (fun z hz => (h z hz).plays.toScene)
    (fun z hz => (h z hz).plays.size) he tin
  have test {G : ℂ → VF} (well : ∀ z ∈ disk, WellField c.L (G z))
      (size : ∀ z ∈ disk, ∀ t ∈ S.I, SupLe ((r z).test (G z) t) (c.u 700))
      (hg : TestVF .hol G) :
      TestVF .hol (fun z => (r z).test (G z) S.b) := by
    refine p (C := c.u 700) well ?_ hg _ h₀.exit
    intro z hz
    have hs := size z hz S.a ⟨le_rfl, h₀.exit.1⟩
    rwa [Run.test, probe_start] at hs
  have act (i) : TestVF .hol (fun z => (r z).active i) := by
    have tg := test (fun z hz => (h z hz).well) (fun z hz => (h z hz).active) hf
    simp only [Run.active_eq]
    exact h₀.ok.loose.test_extract (by norm_num)
      (fun z hz => ((h z hz).plays.prefix.probe_well (h z hz).well h₀.exit).cont)
      (fun z hz => (h z hz).active _ h₀.exit) tg i
  have cargo (i) : TestVF .hol (fun z => (r z).cargo i) := by
    have g : TestVF .hol (fun z => (r z).box i) :=
      w.test_isPacket i (fun z hz => (h z hz).laden i) (hw i)
    have tg := test (fun z hz => (h z hz).box i) (fun z hz => (h z hz).boxes i) g
    simp only [Run.cargo_eq]
    exact (W.port i).test_extract (h₀.ware_radius i)
      (fun z hz => ((h z hz).plays.prefix.probe_well ((h z hz).box i) h₀.exit).cont)
      (fun z hz => (h z hz).boxes i _ h₀.exit) tg
  exact ⟨fun t ht => TestVF.hol_iff.mp (f t ht), Sum.rec act cargo⟩

end

/-! ## Stamping the flask run

We need packet high prices twice: crudely at first order for
assembling at exit; higher orders if the weather price permits,
to retain a Dress tag.

When attaching at this level there's no need for an argument
like heating the total and using fee visibility (as in tile
pricing). Even in a chamber with terrible generic gain we can
heat the passengers relevant to readout, because the two known
moderate sizes (active, storage) pass across attachment.
-/

namespace Sound

variable [fund : c.Funds]
variable {r : Run c S B W} (h : Sound r)
include h

variable [KernelTheory] [Chamber.ViscousTheory]

theorem active_heat :
    Caps.Heater.Kept c r.e.ν (wind c.toRoom S r.e r.input) (r.test r.F) S.I (c.u 700) :=
  h.plays.kept h.well h.active

theorem cargo_heat (i) :
    Caps.Heater.Kept c r.e.ν (wind c.toRoom S r.e r.input) (r.test (r.box i)) S.I (c.u 700) :=
  h.plays.kept (h.box i) (h.boxes i)

variable (heat : c.Heater) (sc : c.Scissors)

include heat sc

theorem active_jets (i) : Jets 1 (c.u 1000) (r.active i) := by
  rw [r.active_eq]
  exact (h.ok.jets_extract sc (le_trans (by decide) fund.min_depth) (K := 2)
    (by norm_num) (h.plays.passenger heat h.active_heat) i).weaken (by finance [h.fee i])

theorem cargo_jets (i) : Jets 1 (c.u 1000) (r.cargo i) := by
  rw [r.cargo_eq]
  exact (sc.extract (d := W.port i) (R := 4 * W.rad i) (le_trans (by decide) fund.min_depth)
    (by constructor <;> finance [h.warehouse.h i]) (by finance [h.warehouse.rad i])
    (h.plays.passenger heat (h.cargo_heat i))).weaken (by finance)

theorem dress : Dress c S r.e r.emission r.out := by
  intro k hk pace
  have warm := h.plays.warms heat hk (by finance) pace
  rintro (i | i)
  · rw [Run.out, Sum.elim_inl, r.active_eq]
    have silk := h.ok.silk_extract sc hk (K := 2) (by norm_num)
      (by constructor <;> norm_num) (warm.passenger h.active_heat) i
    exact (silk.softer (β := 0.65) (by norm_num) (by norm_num)).weaken (by finance [h.fee i])
  · rw [Run.out, Sum.elim_inr, r.cargo_eq]
    have silk := sc.silk (d := W.port i) (R := 4 * W.rad i) hk (by constructor <;> norm_num)
      (by constructor <;> finance [h.warehouse.h i]) (by finance [h.warehouse.rad i])
      (warm.passenger (h.cargo_heat i))
    exact (silk.softer (β := 0.65) (by norm_num) (by norm_num)).weaken (by finance)

omit heat sc

variable [Finite σ]

theorem warehouse_near :
    SupLe (r.test (W.weight c r.z) S.b - W.weight c r.cargo)
      ((Nat.card σ : ℝ) * (c.V * (c.j 7900)⁻¹)) := by
  let := Fintype.ofFinite σ
  have p := h.plays.prefix
  have eq : W.weight c r.z = ∑ i, (W.fee i : ℂ) • r.box i := by
    simp only [Board.weight, Board.load_eq, Run.box, Pi.one_apply, one_mul]
  rw [eq, Run.test, p.probe_weighted _ (fun i _ => h.box i) h.exit, Board.weight,
    Board.load_eq, ← Finset.sum_sub_distrib]
  apply (SupLe.sum (C := fun _ => c.V * (c.j 7900)⁻¹) ?_).mono
  · rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← Nat.card_eq_fintype_card]
  intro i _
  rw [Pi.one_apply, one_mul, ← smul_sub]
  apply ((h.reassemble i).smul (W.fee i : ℂ)).mono
  rw [Complex.norm_of_nonneg (h.warehouse.loose.fee_pos i).le]
  exact mul_le_mul_of_nonneg_right (h.warehouse.fee i).2 (by finance)

theorem loss :
    SupLe (r.emission S.b - r.final) (c.reserve (c.u 90000))⁻¹ := by
  have q := h.delivery.add h.warehouse_near
  have eq : r.emission S.b = r.test r.F S.b + r.test (W.weight c r.z) S.b :=
    (h.plays.prefix.agree h.exit).trans
      (h.plays.prefix.probe_add h.well (h.warehouse.loose.well h.laden 1) h.exit)
  rw [eq, Run.final, add_sub_add_comm, Caps.reserve, ite_eq_right (not_le.mpr (by finance))]
  exact q.mono (by finance [h.warehouse.card])

include heat sc

variable [Finite κ]

theorem stamp :
    Stamp c S (c.u 90000) r.e r.input r.final r.emission := by
  refine h.plays.stamp heat (by finance) (by finance) h.final_well ?_ h.loss
  have hk : 1 ≤ c.depth := le_trans (by decide) fund.min_depth
  have a := h.active_board.weight_jets hk h.has_active (by finance) (h.active_jets heat sc)
  have b := h.cargo_board.weight_jets hk h.has_cargo (by finance) (h.cargo_jets heat sc)
  exact (a.add b).weaken (by finance)

end Sound

/-! ## Attaching with recovery

On each replay request (combined environment and payloads),
attach to the *exact* active chamber in a biased environment.
To do this it suffices to run that active chamber successfully
on a ball of such biases; we do this by recovery, so we also
know its exit accuracy. In particular we will use its strong
residual budget (spending the reserve).
-/

abbrev stress (c : Caps) (t : ℝ) := c.u 800 * t
abbrev stressCost (c : Caps) (t : ℝ) := stress c t * c.V ^ (-70 : ℝ)

/-- Data from a request to replay the attached program. No need to
record the inlet board for this part; we go directly to r.F, the
requested active vorticity, and r.z, the requested cargo packets.

We would like this run to be sound, and also close to predictions using:
* the underlying shadow's anchor emission and exit payload;
* shield storage computed on anchor cargo z, using weather e and proxy q.
-/
structure Request (seat : Set R3) (e : Env) (J : ℝ → VF) (z : σ → VF) (q : ℝ → VF)
    (r : Run c S B W) (t : ℝ) : Prop where
  stage : Stage c S seat
  length : c.Length (S.b - S.a)
  spring : c.Spring univ c.E0 S.I e
  radiant : Radiant c c.E0 S e J
  ok : B.OK c
  apart : B.Apart
  fee : ∀ i, (c.u 100)⁻¹ ≤ B.fee i
  shelf : c.Shelf seat W
  has : W.Has z
  size : ∀ i, SupLe (z i) (c.u 500)
  proxy : c.Proxy S.I q
  agrees : EqOn q (c.proxyOf J) S.J
  bias : e.Nudge c.toRoom S.I t r.e
  laden : W.Has r.z
  changed : ∀ i, SupLe (r.z i - z i) t
  well : WellField c.L r.F
  supp : ∀ a ∈ perBox c.L, a ∉ seat → r.F a = 0
  floor : c.Q⁻¹ ≤ t
  cap : c.u 3000 * t ≤ (c.u 5000)⁻¹

structure Joint (seat : Set R3) (e : Env) (J : ℝ → VF) (z : σ → VF) (q : ℝ → VF)
    (r : Run c S B W) (t : ℝ) (y : κ → VF) (u g : ℝ) (e' : Env) : Prop
    extends Request seat e J z q r t where
  nudge : r.e.Nudge c.toRoom S.I (stress c t) e'
  pair : Attachment c S r.e e' r.F (W.weight c r.z)
    (stressCost c t) (stressCost c t) (stressCost c t)
  found : Finds c S B e' r.F y J g (2 * u * (c.u 900 * t)) plain
  price : u ≤ c.u 2000
  gain : g ≤ c.u 80000
  busy : Busy c S seat e' r.F

namespace Request

variable [c.Funds]
variable {seat e J z q} {r : Run c S B W} {t : ℝ}
  (h : Request seat e J z q r t)
include h

theorem grade : Grade c S := h.stage.performs.grade h.length

omit [c.Funds] in
theorem pos : 0 < t := by finance [h.floor]

theorem breeze : Breeze c S.I r.e :=
  h.spring.breeze_nudge h.bias (by finance [h.cap])

theorem rebias {e'} (n : r.e.Nudge c.toRoom S.I (stress c t) e') :
    e.Nudge c.toRoom S.I (c.u 900 * t / 2) e' :=
  (h.bias.trans n).relax (by finance [h.pos])

theorem cargo_le (i) : SupLe (r.z i) (c.u 550) := by
  have m := (h.changed i).add (h.size i)
  rw [sub_add_cancel] at m
  exact m.mono (by finance [h.cap])

theorem warehouse :
    Warehouse c seat W 1 r.z (stress c t * c.V ^ (-100 : ℝ)) := by
  refine ⟨h.shelf.ok, h.shelf.clear, h.laden, fun i => ?_⟩
  rw [Pi.one_apply, one_mul]
  apply ((h.cargo_le i).smul (W.fee i : ℂ)).mono
  rw [Complex.norm_of_nonneg (h.shelf.ok.loose.fee_pos i).le]
  finance [h.shelf.fee i, h.floor]

theorem attach [Finite σ] [Finite κ] [KernelTheory] (rc : c.Recovery)
    (kit : Kit c)
    {A : Board ι} {x x₁ y u g}
    (sh : Shadow c S A B e x y J u g)
    (pr : u ≤ c.u 2000) (gn : g ≤ c.u 80000)
    (has : A.Has x₁) (near : ∀ i, SupLe (x₁ i - x i) t) (inp : A.weight c x₁ = r.F) :
    ∃ e', Joint seat e J z q r t y u g e' := by
  have claim (e') (n : r.e.Nudge c.toRoom S.I (stress c t) e') :
      Finds c S B e' r.F y J g (2 * u * (c.u 900 * t)) plain ∧
      Busy c S seat e' r.F := by
    have br := h.spring.breeze_nudge (h.rebias n) (by finance [h.cap])
    have f := rc.recover sh h.grade h.ok h.apart (by finance [gn]) h.radiant.left
      br.shine has (fun i => (near i).mono (by finance [h.pos]))
      (h.rebias n) (by finance [h.floor])
      ((show _ ≤ c.u 3000 * t by finance [pr, h.pos]).trans h.cap)
    rw [inp] at f
    exact ⟨f, f.solo (by finance [gn]) (by finance [pr, h.cap, h.pos])
      br h.radiant le_rfl, h.supp⟩
  obtain ⟨e', n, pair⟩ := kit.attach_dark h.stage h.bias.regular
    (by finance [h.pos]) h.warehouse (fun e' n => (claim e' n).2)
  exact ⟨e', h, n, pair, (claim e' n).1, pr, gn, (claim e' n).2⟩

end Request

/-! ## Reading the joint run

By equality of winds, active probe equals the exact active
evolution with bias, so use recovery to account for it.
Also each stored passenger can use the shield estimate,
evaluated at the proxy for that same biased active evolution.
-/

namespace Joint

variable [c.Funds]
variable {seat e J z q} {r : Run c S B W} {t y u g e'}
    (h : Joint seat e J z q r t y u g e')
include h

theorem active_low (s) (hs : s ∈ S.I) :
    SupLe (run c.toRoom S e' r.F s) 1 :=
  (h.busy.through s hs).size.mono (by finance)

theorem combined : Show c S r.e r.input (c.u 80000) where
  grade := h.grade
  calm := h.breeze.shine
  plays := h.pair.plays
  gentle := h.breeze.toGentle.uniform (by finance) (by finance)
  size s hs := by
    rw [Run.input, h.pair.add s hs]
    exact ((h.active_low s hs).add (h.pair.through s hs).size).mono (by finance [h.cap])
  gain := (h.found.gain.congr_Ico (fun s _ => congrFun h.nudge.ν.symm s)
    (h.pair.eq.mono Ico_subset_Icc_self)).mono h.gain

theorem emits (s) (hs : s ∈ S.I) :
    SupLe (r.emission s - J s) (c.u 3000 * t) := by
  rw [Run.emission, Run.input, h.pair.add s hs, add_sub_right_comm]
  exact ((h.found.emits s hs).add (h.pair.through s hs).size).mono (by finance [h.price, h.pos])

omit [c.Funds] in
theorem test (f) (s) (hs : s ∈ S.I) :
    r.test f s = probe c.toRoom S e' r.F f s :=
  vorts_congr (fun s _ => congrFun h.nudge.ν.symm s) h.pair.eq (fun _ _ => rfl) hs

theorem exit : S.b ∈ S.I := ⟨h.grade.lt.le, le_rfl⟩

variable (kit : Kit c)

include kit in
theorem stored (i) :
    Stored c S seat e' r.F (W.port i) (W.rad i) (r.z i) (c.u 550)
      (Y := r.cargo i) := by
  rw [r.cargo_eq, h.test _ _ h.exit]
  exact kit.stored h.stage h.busy
    ⟨h.shelf.ok.shape i, h.shelf.clear i⟩ (h.laden i) (h.cargo_le i)

section

variable [KernelTheory] [Chamber.ViscousTheory]

theorem passenger (s) (hs : s ∈ S.I) :
    r.test r.F s = run c.toRoom S e' r.F s := by
  have solo : Scene c S e' r.F := ⟨h.grade, h.busy.breeze.shine, h.busy.plays⟩
  exact (h.test _ s hs).trans (solo.prefix.agree hs).symm

theorem identification : r.active = c.delivery S B e' r.F := by
  rw [r.active_eq, h.passenger _ h.exit]

theorem active_near (i) : SupLe (r.active i - y i) (c.u 3000 * t) := by
  rw [h.identification]
  exact (h.found.near i).mono (by finance [h.price, h.pos])

include kit in
theorem sound : Sound r where
  plays := h.combined
  ok := h.ok
  fee := h.fee
  warehouse := h.shelf.ok
  well := h.well
  laden := h.laden
  active s hs := by rw [h.passenger s hs]; exact (h.active_low s hs).mono (by finance)
  boxes i s hs := by
    rw [h.test _ s hs]
    exact ((h.stored kit i).through s hs).mono (by finance)
  delivery := by rw [h.passenger _ h.exit, h.identification]; exact h.found.extra h.gain
  reassemble i := by
    rw [h.test _ _ h.exit]
    exact (h.stored kit i).reassemble.mono (by finance [tiny_le c])

end

/-! Compare the proxy in the paired chamber to the proxy computed
from the anchor emission. -/

include kit

theorem proxy_difference :
    c.IsProxy S.I (c.proxyOf (run c.toRoom S e' r.F) - c.proxyOf J)
      (c.u 2400 * t) := by
  have hL : 0 < c.L := by finance
  have u := h.found.plays.reg.cxRPer hL isCompact_Icc
  have p := kit.proxy.weak (u.sub h.radiant.reg hL)
    (fun s hs => WeakSize.of_sup hL (h.found.emits s hs))
  apply Caps.IsProxy.weaken (p.congr ?_) (by finance [h.pos, h.price])
  intro s hs
  exact (kit.proxy.sub ((u.slice s hs).of_le (nat_le_infty 0))
    ((h.radiant.reg.slice s hs).of_le (nat_le_infty 0))).symm

theorem cargo_near (i) :
    SupLe (r.cargo i - W.saved c S seat e q z i) (c.u 3000 * t) := by
  have al : c.Allows c.E0 := ⟨le_rfl, by finance⟩
  have proxy := kit.proxy.valid le_rfl h.radiant
  have save := kit.save h.stage (h.shelf.ok.shape i)
  have br := h.spring.breeze al
  rw [Board.saved, save.congr br h.proxy.wide br proxy.wide (h.has i)
    (eqOn_refl ..) (eqOn_refl ..) h.agrees]
  have stable := save.stability (by finance [h.pos]) (by finance [h.cap])
    h.spring ((h.rebias h.nudge).relax (by finance [h.pos]))
    proxy (h.proxy_difference kit)
    (h.has i) (h.size i) (h.laden i) ((h.changed i).mono (by finance [h.pos]))
  exact ((h.stored kit i).near.trans stable).mono (by finance [tiny_le c, h.floor])

end Joint

/-! ## Flask kit -/

def mix (c : Caps) (S : MotionSchedule) (A : Board ι) (B : Board κ) (W : Board σ)
    (e : Env) (f : ι ⊕ σ → VF) : Run c S B W where
  e := e
  F := A.weight c (f ∘ Sum.inl)
  z := f ∘ Sum.inr

variable {A : Board ι} [c.Funds]
variable [Finite κ] [Finite σ]

omit [c.Funds] in
theorem Run.weight (r : Run c S B W) :
    (exitBoard B W).weight c r.out = r.final := by
  rw [exitBoard, Board.weight_sum]
  rfl

variable [KernelTheory] [Chamber.ViscousTheory]

theorem Joint.hit {seat e J z q} {r : Run c S B W} {t y u g e'}
    (h : Joint seat e J z q r t y u g e')
    (kit : Kit c) (heat : c.Heater) (sc : c.Scissors)
    {f} (inp : (A.sum W).weight c f = r.input) :
    Replay.Hit c S (A.sum W) (exitBoard B W)
      (Sum.elim y (W.saved c S seat e q z)) J (c.u 90000) (c.u 3000 * t)
      (Dress c S) r.e f r.out r.emission := by
  have a := h.sound kit
  refine ⟨a.has, Sum.rec h.active_near (h.cargo_near kit), ?_, ?_, a.dress heat sc⟩
  · intro s hs
    exact h.emits s (Set.Ico_subset_Icc_self hs)
  · rw [inp, r.weight]
    exact a.stamp heat sc

end Bottle

open Bottle

public theorem Caps.flask [KernelTheory] [Chamber.ViscousTheory]
    {c : Caps} [c.Funds]
    (rc : c.Recovery) (kit : Kit c) (heat : c.Heater)
    (sc : c.Scissors) :
    c.Flask where
  store := by
    intro _ _ _ _ _ _ S A B W seat e x y J u g z q
      stage length spring radiant sh pr gn ok within b apart fees shelf has size proxy agrees
    have joint {t e₁ f} (a : Replay.Admits c S (A.sum W) e (Sum.elim x z) (c.u 3000) t e₁ f) :
        ∃ e', Joint seat e J z q (mix c S A B W e₁ f) t y u g e' := by
      obtain ⟨ha, hw⟩ := Board.has_sum.mp a.has
      have req : Request seat e J z q (mix c S A B W e₁ f) t := by
        refine ⟨stage, length, spring, radiant, b, apart, fees, shelf, has, size, proxy, agrees,
          a.bias, hw, fun i => a.near (.inr i), ok.loose.well ha 1, ?_, a.floor, a.cap⟩
        exact fun _ hp hs => ok.loose.load_outside ha 1 hp
          (fun i => lt_of_not_ge (fun near => hs (within i near)))
      exact req.attach rc kit sh pr gn ha (fun i => a.near (.inl i)) rfl
    refine ⟨sh.le, by finance, by finance,
      ⟨fun e₁ f => (mix c S A B W e₁ f).emission,
        fun e₁ f => (mix c S A B W e₁ f).out⟩, ?_, ?_⟩
    · intro t e₁ f a
      obtain ⟨_, h'⟩ := joint a
      exact h'.hit kit heat sc (A.weight_sum c W f)
    · intro t e₁ f a he₁ hf
      have sound := fun z hz => ((joint (a z hz)).choose_spec).sound kit
      exact hol sound he₁
        (ok.loose.test_load (fun z hz => (Board.has_sum.mp (a z hz).has).1)
          (fun _ => SDK.Test.one) (fun i => hf (.inl i)))
        (fun i => hf (.inr i))

end VorticityPreparation.LocalizedVorticity

end

end OAI.MathematicalPhysics.NavierStokes
