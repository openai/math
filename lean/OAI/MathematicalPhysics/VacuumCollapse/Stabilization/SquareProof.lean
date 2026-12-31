module

public import OAI.MathematicalPhysics.VacuumCollapse.IVSquareCalculus
import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Return.Tools
import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Return.Build.Glue
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Green.IVStableTilt
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.IVRoundtrip
import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Ha.Reactor.Voltage
meta import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Names

namespace OAI.MathematicalPhysics.VacuumCollapse.Stabilization

open scoped Names

open_stabilization_methods

open Stabilization

/-!
# The square and neutral obstruction

One part of IV Ha: second variation for the supported reduced
expanding return and its smooth dependence in the packet region,
plus the periodic obstruction needed for Theorem B. Proves
`Square.API`. We use an abstract torus reactor; no assumption that
the base is a vacuum is needed here. The domain is the whole spatial
torus with variations vanishing on a fixed open subset (hence also
perturbative Cauchy traces vanish there). We use clipped residuals,
with no clipping at our base (`Firm`). See `Hub` for definitions.
`ThermalAPI` gives adequate machine regularity (including
parameter dependence). `Calculus` interfaces the Taylor and machine
theories: locality on listening slabs, support, regularity of the
forcing, boot to isotropic regularity.

The packet uses a gap cut and coordinates R on the spectral space
above that cut. Linear modes are the canonical fields in `Spectral.API`.
One writes the projected return of perturbative data in those
coordinates (crucial: project along the complementary spectral space,
*then* apply R). Our square is the quadratic term for that return,
in the chosen seam coordinates. No formal normal form change.
Consequently we don't claim invariance of the exact quadratic in the
nonneutral case under other choices of nonlinear coordinates.

Work at a fixed packet (`WeakPacket` suffices here; no cold
hypothesis beyond abstract splitting properties). We can compute
recoil (second-order terminal data) using global modes instead of the
bare solver, since they agree on the slab. We can project by the
seam identity: for a linear variation, projected terminal data
equal the induced matrix times projected initial data, plus projected
kick (terminal data driven from zero initial data by that forcing).

If the induced matrix is identity and the cut rate nonpositive,
we identify the periodic kernel. By inverting on the stable
complement, we also get a second-order solution with secular
increment precisely the mode given by the square. In detail:
seek an upper-triangular twisted system comprising this solution
plus the modes. We solve on seam data and then use return gluing.
Conversely this secular slope determines the square by the seam
identity, so when we compare matching spectral packets at a period
multiple, iteration of the shift gives multiplication of the square
(`Neutral.reprise` in `API`). This is only for the reduced system.

For the actual expansion, take any nonlinear perturbation from
packet data x and bounded in sufficiently high norm by order x
(separate task: existence for small x). We have Taylor estimates to
spare for the residual. By first-order Taylor and the linear energy
and boot estimates, the error vs. the mode is quadratic (in an
intermediate norm). Then use second-order Taylor; we can replace
the perturbation in the Hessian term by the mode for cubic cost.
The linear estimate now gives cubic control on the terminal
remainder past recoil.

Finally for packets admitting continuation we control dependence
of the square by mixed difference estimates instead of
differentiating in parameters. All steps of the recoil recipe are
controlled this way; we can even vary the field and local settings
freely in a periodic dial at robust hubs. Always with ample scope
to lose regularity.
-/

set_option autoImplicit false

noncomputable section
open SmoothBranching
open scoped VacuumCollapse.Extensions.Matrix

/-!
## Spectral drift
A periodic force always admits whole-line solutions whose drift
over one period is purely in the picked spectral space.
-/

section
namespace Return
open Stabilization.Branching

open Set SmoothBranching.Ground Stabilization.Branching.Ground SmoothBranching.Ultra Stabilization.Branching.Ultra SmoothBranching.Ha Stabilization.Branching.Ha SmoothBranching.Micro Stabilization.Branching.Micro Build

open scoped Matrix.Norms.Elementwise SmoothBranching.FastInstances SmoothBranching.FastInstances.Elementwise

sb_fix_matrix

variable {I : Type} [Fintype I] {x : Return I} {r s : ℝ}

variable [LabelAPI] [RunAPI]

theorem Base.high_drift (h : x.Base r) (g : x.Split r) (ha : x.β ≤ 0)
    {n} {R : StateV I →ₗ[ℝ] V n} (hR : x.Reads R) (ls : 32 ≤ s) (hs : s ≤ r+1)
    {f} (hf : x.Force s f) (hp : Function.Periodic f x.P) :
    ∃ w, x.Global s f w
      ∧ advance x.P w = w + x.mode R (x.get R (x.kick f)) := by
  obtain ⟨_, q⟩ := g.split_high ls hs
  have m := Build.frame h g hR
  have lo : 20 ≤ s := le_trans (by norm_num) ls
  have hk := h.kick_mem lo hs (hf.slab h.pos)
  obtain ⟨b, _, eq, hb⟩ := q.solve_neg Shop.state_valid
    (mul_nonpos_of_nonpos_of_nonneg ha h.pos.le) hk.choose_spec
  rw [g.proj_high ls hs hk, sub_eq_sub_iff_add_eq_add] at eq
  have he : x.A b + x.kick f = b + x.proj (x.kick f) := by rwa [add_comm, eq_comm]
  let a := x.get R (x.kick f)
  have ea : x.emb R a = x.proj (x.kick f) :=
    hR.emb_read (g.split.choose_spec.projects.mem _)
  let S := (LinearEquiv.refl ℝ ℝ).skewProd (x.auto R) (LinearMap.toSpanSingleton ℝ _ a)
  let F := (LinearMap.toSpanSingleton ℝ _ f).comp (LinearMap.fst ℝ ℝ (V n))
  let V' := (LinearMap.toSpanSingleton ℝ _ b).coprod (x.emb R)
  have act c : x.emb R (x.auto R c) = x.A (x.emb R c) := m.frames.action c
  have tw : x.twists S F := fun z t => congrArg (z.1 • ·) (hp t)
  have reg z : (x.X s).mem (V' z) :=
    Shop.state_valid.add_mem (Shop.state_valid.smul_mem z.1 ⟨_, hb⟩) (q.higher
      ((g.past_high ls hs).symm ▸ hR.emb_mem z.2))
  have match' z : x.A (V' z) + x.kick (F z) = V' (S z) := by
    change x.A (z.1 • b + x.emb R z.2) + x.kick (z.1 • f) =
      z.1 • b + x.emb R (x.auto R z.2 + z.1 • a)
    rw [map_add, map_smul, map_smul, add_right_comm, ← smul_add, he, map_add,
      map_smul, act, ea, smul_add, add_right_comm, add_assoc]
  obtain ⟨u, ht, hu⟩ := (glue h).twisted lo hs
    (fun z => hf.smul z.1) tw reg match'

  let j := u.comp (LinearMap.inr ℝ ℝ (V n))
  have jt : x.twists (x.auto R) j := by
    intro c t
    change u (0, c) _ = u (0, x.auto R c) t
    rw [ht]
    change u (0, x.auto R c + (0 : ℝ) • a) t = _
    rw [zero_smul, add_zero]
  have jg c : x.Global 32 0 (j c) := by
    rw [← show F (0, c) = 0 from zero_smul ℝ f]
    exact (hu _).1.of_le ls
  have jb : (j a).pair 0 = x.emb R a := (hu (0, a)).2.trans (by
    change (0 : ℝ) • b + x.emb R a = _
    rw [zero_smul, zero_add])
  have drift : u (0, a) = x.mode R a := by
    simpa only [jb, hR.read_emb] using! m.identify m.grows jt jg a
  have sol : x.Global s f (u (1, 0)) := by
    rw [← show F (1, 0) = f from one_smul ℝ f]
    exact (hu _).1
  refine ⟨_, sol, ?_⟩
  rw [ht.shift, ← drift, ← map_add]
  change u (1, x.auto R 0 + (1 : ℝ) • a) = u (1+0, 0+a)
  rw [map_zero, one_smul, add_zero]

end Return
end

section
namespace Square
open Stabilization.Branching
section

open Set SmoothBranching.Ha Stabilization.Branching.Ha Stabilization.Branching.Ha.Reactor SmoothBranching.Ha.Reactor SmoothBranching.Ground Stabilization.Branching.Ground SmoothBranching.Ultra Stabilization.Branching.Ultra SmoothBranching.EAlg Stabilization.Branching.EAlg Stabilization
open scoped Matrix.Norms.Elementwise SmoothBranching.FastInstances SmoothBranching.FastInstances.Elementwise

sb_fix_matrix

private abbrev Reading (d : ℕ) := Phase (Ten ℝ) →ₗ[ℝ] V d

variable {γ : ℕ} {P β : ℝ} {h : Cell} {k d : ℕ} {R : Reading d}

local notation "r" => h.ret γ P β
local notation "M" => Return.mode r R
local notation "F" => h.force2 γ

namespace WeakPacket

variable (p : WeakPacket γ P β h k R)
include p

/-! ## Levels and seam -/

theorem high : (500100:ℝ) ≤ k := by exact_mod_cast p.firm.level

theorem room : (200:ℝ) ≤ k - 200 :=
  le_sub_iff_add_le.mpr (le_trans (by norm_num) p.high)

theorem emb_get (x) : (r).emb R ((r).get R x) = (r).proj x :=
  p.reads.emb_read (p.split.split.choose_spec.projects.mem _)

theorem get_action {x} (hx : ((r).X 32).mem x) :
    (r).get R ((r).A x) = (r).action R ((r).get R x) :=
  congrArg R ((p.split.split.choose_spec.comm hx).trans (congrArg _ (p.emb_get x).symm))

variable [LabelAPI] [RunAPI]

theorem frame : (r).FrameFacts (k-20) R := Return.Build.frame p.base p.split p.reads

theorem slab (x) : (r).m.Sol h.shop (k-20+1) (r).slab 0 (M x) :=
  (p.frame.mode_global x).slab p.base.pos

section

theorem seam {f w} (hw : (r).m.Sol h.shop 32 (r).slab f w) :
    (r).get R (w.pair P) =
      (r).action R ((r).get R (w.pair 0)) + (r).get R ((r).kick f) := by
  rw [← p.get_action (hw.pair_mem p.base.left), ← map_add]
  exact congrArg _ (p.base.step (by norm_num) hw)

/-! ## Recoil -/

local notation:max "S" x:arg => Return.solve r (Return.emb r R x, 0)

theorem solves (x) :
    (r).m.Sol h.shop 20 (r).slab 0 (S x) ∧ Taylor.Same (r).slab (S x) (M x) :=
  have lo := le_trans (show (20:ℝ) ≤ 32 by norm_num) p.base.high
  have hu := (p.slab x).of_le lo
  have hx := p.frame.mode_pair x
  let ⟨hs, he⟩ := p.base.solve le_rfl lo (hx ▸ hu.pair_mem p.base.left) Shop.force_valid.zero_mem
  ⟨hs, hs.smooth, hu.smooth, p.base.runs.unique hs hu (he.trans hx.symm)⟩

variable [Taylor.API]

theorem recoil (x y) :
    h.recoil γ P ((r).emb R x) ((r).emb R y) = (r).kick (F (M x) (M y)) := by
  let f := F (S x) (S y)
  let g := F (M x) (M y)
  have e : EqOn f g (r).slab := p.firm.force_congr p.firm.time (p.solves x).2 (p.solves y).2
  have hz : (r).m.Sol h.shop 20 (r).slab 0 0 := .zero
  have hs : (r).m.Sol h.shop 20 (r).slab (f-g) 0 :=
    { hz with eqn := fun _ ht => by rw [Pi.sub_apply, e ht, sub_self]; exact hz.eqn _ ht }
  have eq := add_left_cancel ((p.base.step le_rfl hs).symm.trans (p.base.step le_rfl hz))
  rw [map_sub, map_zero] at eq
  exact sub_eq_zero.mp eq

local notation:max "W" x:arg y:arg => h.recoil γ P (Return.emb r R x) (Return.emb r R y)

theorem recoil_symm (x y) : W x y = W y x := by
  rw [p.recoil, p.recoil, (eqOn_univ _ _).mp (p.firm.force_symm .univ
    (p.frame.mode_global _).smooth (p.frame.mode_global _).smooth)]

theorem recoil_sub (x y z) : W x (y-z) = W x y - W x z := by
  rw [p.recoil, p.recoil, p.recoil, map_sub, (eqOn_univ _ _).mp (p.firm.force_sub .univ
    (p.frame.mode_global _).smooth (p.frame.mode_global _).smooth (p.frame.mode_global _).smooth),
    map_sub]

theorem recoil_smul (x y) (a : ℝ) : W x (a • y) = a • W x y := by
  rw [p.recoil, p.recoil, map_smul, (eqOn_univ _ _).mp (p.firm.force_smul .univ
    (p.frame.mode_global _).smooth (p.frame.mode_global _).smooth _), map_smul]

theorem formula : ∀ x y, h.square γ P β R x y = (r).get R (W x y) :=
  Classical.epsilon_spec (p := fun q : V d →L[ℝ] V d →L[ℝ] V d =>
    ∀ x y, q x y = (r).get R (W x y)) <|
  bilinear _ (fun _ _ => by rw [p.recoil_symm])
    (fun _ _ _ => by rw [p.recoil_sub, map_sub])
    (fun _ _ _ => by rw [p.recoil_smul, map_smul])

theorem square (x y) :
    h.square γ P β R x y = (r).get R ((r).kick (F (M x) (M y))) := by
  rw [p.formula, p.recoil]

variable [Machine.ThermalAPI] [RegAPI]

theorem force_mem (x y) :
    ((r).Y (k-200)).mem (F (M x) (M y)) := by
  have ln := p.firm.level
  have cast200 : ((k-200:ℕ):ℝ) = k-200 := by rw [Nat.cast_sub (by omega), Nat.cast_ofNat]
  have iso z : (Iso (k-200+2) (r).slab).mem (M z) :=
    p.firm.iso_sol p.firm.time.len (Delay.window_Icc Machine.aligned_zero)
      (p.slab z) (by omega) (by rw [Nat.cast_add, Nat.cast_ofNat, cast200]; linarith only)
      (fun _ _ _ _ => rfl) Iso_valid.zero_mem
  exact (p.firm.force_live p.firm.time (p.slab _).live (p.slab _).live).force_mem
    (p.firm.force_iso p.firm.time (by omega) (p.slab _).smooth (iso _) (p.slab _).smooth (iso _))
    (by omega) cast200.ge

theorem buildFormulas [ClipAPI] [Micro.ParaPhysAPI] : Formulas γ P β h k R where
  square := p.formula
  symm x y := by rw [p.formula, p.formula, p.recoil_symm]
  recoil_symm := p.recoil_symm
  recoil_add_left x y z := by
    rw [p.recoil_symm, p.recoil_symm x, p.recoil_symm y,
      ← sub_eq_iff_eq_add, ← p.recoil_sub, add_sub_cancel_right]
  recoil_smul_left x y a := by rw [p.recoil_symm, p.recoil_smul, p.recoil_symm]
  recoil := p.recoil
  recoil_mem x y := by
    rw [p.recoil]
    exact p.base.kick_mem (le_trans (by norm_num) p.room) (by linarith only) (p.force_mem x y)
  seam := p.seam
  periodic hw he := by
    have eq := p.seam ((p.firm.sol_tube hw (by norm_num) (by norm_num) he).mono (subset_univ _))
    simpa only [show _ = _ from (zero_add P) ▸ pair_periodic hw.periodic 0] using eq

end

section

/-! ## The neutral kernel -/

variable (hn : (h.ret γ P β).action R = 1)
include hn

theorem mode_period (x) : Function.Periodic (M x) P := by
  have ht := p.frame.mode_twists
  rw [hn] at ht
  exact ht x

theorem mode_sol (x) :
    (r).m.Sol h.shop (k-20+1) univ 0 (M x) :=
  have g := p.frame.mode_global x
  have sol t := g _ _ (lt_add_one t)
  have l (t : ℝ) := left_mem_Icc.mpr (lt_add_one t).le
  ⟨(p.slab x).wave.imp (fun _ => wave_period p.base.pos (p.mode_period hn x)),
    fun t _ => (sol t).fits _ (l t), g.smooth,
    fun t _ => (sol t).eqn _ (l t)⟩

theorem mode_tube [Machine.ThermalAPI] (x) :
    h.shop.Tube P (k-100) (M x) := by
  have ln := p.firm.level
  apply p.firm.tube (p.mode_sol hn x) (p.mode_period hn x) (by omega) _ .zero
  rw [Nat.cast_sub (by omega), Nat.cast_ofNat]
  linarith only

theorem kernel_eq (hb : β ≤ 0) {w} (hw : (r).m.Sol h.shop 32 univ 0 w)
    (hp : Function.Periodic w P) :
    w = M ((r).get R (w.pair 0)) := by
  have sw := hw.mono (subset_univ (r).slab)
  have lo : (20:ℝ) ≤ 32 := by norm_num
  have wp : w.pair 0 ∈ (r).past := by
    refine Green.fixed_mem_past Shop.state_valid
      (mul_nonpos_of_nonpos_of_nonneg hb p.base.pos.le) (sw.pair_mem p.base.left) ?_
    have e := p.base.step lo sw
    rw [map_zero, add_zero] at e
    exact e.symm.trans (by simpa only [zero_add] using! pair_periodic hp 0)
  let x := (r).get R (w.pair 0)
  have u := p.base.runs.unique (sw.of_le lo)
    (((p.mode_sol hn x).mono (subset_univ _)).of_le (lo.trans p.base.high))
    (by rw [p.frame.mode_pair]; exact (p.frame.frames.emb_get wp).symm)
  exact funext fun t => by
    simpa only [cycleTime, hp.int_mul _ _, (p.mode_period hn x).int_mul _ _]
      using u (cycleTime_mem (show 0 < P from p.base.pos) t)

/-! ## Secular shift -/

theorem measure {f w y} (hw : (r).Global 32 f w)
    (he : advance P w = w + M y) : (r).get R ((r).kick f) = y := by
  have hp := pair_advance P w 0
  rw [he, (hw.smooth.of_le (by decide)).pair_add
    ((p.frame.mode_global y).smooth.of_le (by decide)) (mem_univ 0), zero_add, p.frame.mode_pair] at hp
  have q := p.seam (hw.slab p.base.pos)
  have id : (r).get R ((r).emb R y) = y := p.frame.frames.left y
  rw [← hp, map_add, id, hn] at q
  exact add_left_cancel q.symm

variable [Machine.ThermalAPI] [Taylor.API]

theorem force_tube (x y) :
    h.shop.Tube P (k-200) (F (M x) (M y)) := by
  have ln := p.firm.level
  exact p.firm.force_tube (by omega) (by omega)
    ((p.mode_tube hn _).of_le (by omega)) ((p.mode_tube hn _).of_le (by omega))

variable [RegAPI]

theorem force (x y) :
    (r).Force (k-400) (F (M x) (M y)) := by
  have ln := p.firm.level
  have tube := p.force_tube hn x y
  intro a b _
  refine (tube.force (by omega) ?_).imp fun _ h => Shop.force_mono h (subset_univ _)
  rw [Nat.cast_sub (by omega), Nat.cast_ofNat]
  linarith only

theorem buildNeutral [ClipAPI] [Micro.ParaPhysAPI] (hb : β ≤ 0) : Neutral γ P β h k R where
  mode := p.mode_tube hn
  kernel _ := p.firm.deval_of_sol (p.mode_sol hn _)
  kernel_eq := p.kernel_eq hn hb
  identify hw he := p.kernel_eq hn hb
    (p.firm.sol_tube hw (by norm_num) (by norm_num) he) hw.periodic
  high := by linarith only [p.high]
  measure := p.measure hn
  recover x y _ _ hw he := (p.square x y).trans (p.measure hn hw he)
  force x y := (p.force hn x y).of_le (by linarith only [p.high])
  shift x y := by
    rw [p.square]
    exact p.base.high_drift p.split hb p.reads
      (by linarith only [p.high]) (by linarith only)
      (p.force hn x y) (p.force_tube hn x y).periodic

end

/-! ## Actual expansion -/

variable [Machine.ThermalAPI] [RegAPI]

theorem delta {A : Hy ℝ} {u f : Hy (Ground (Ten ℝ))}
    (hu : Ev ((r).m.Sol h.shop 20 (r).slab f u ∧ u.pair 0 = 0))
    (hf : Ev (h.shop.Live (r).slab 0 f))
    {j : ℕ} (hj : j+40 ≤ k)
    (hi : f ≲g[Iso (j+20) (r).slab] A) :
    u ≲g[Iso j (r).slab] A := by
  have boot := (p.firm.hub.shiny p.firm.level).near_self.near_boot p.firm.hot (.of_forall p.base.fit)
    (.of_forall p.firm.time.len) (.of_forall (Delay.window_Icc Machine.aligned_zero))
  refine boot.iso (by have := p.firm.level; omega) (hu.mono fun h => h.1) ?_
    (hf.mono fun h => h.per) hi
  let t : ℝ := j + 20
  have lo : 20 ≤ t := le_add_of_nonneg_left (Nat.cast_nonneg _)
  have hs : t ≤ (k:ℝ)-20+1 := by
    unfold t
    linarith only [show (j:ℝ)+40 ≤ k by exact_mod_cast hj]
  obtain ⟨C, est⟩ := (p.base.can hs).estimate p.base.pos Machine.aligned_zero
    (le_trans (by norm_num) lo)
  apply (Shop.Live.force_bound hf hi (by omega)
    (by rw [Nat.cast_add, Nat.cast_ofNat] : t ≤ (j+20:ℕ))).map_constant (C*P)
  filter_upwards [hu] with _ hu _ hf
  have e := est.force hu.1 lo (A := 0) (by rw [hu.2]; exact Phase.gauge_valid.zero) hf
  rw [sub_zero, zero_add, ← mul_assoc] at e
  exact e

variable [Taylor.API] [ClipAPI] [Micro.ParaPhysAPI]

theorem peano {x : Hy (V d)} {w : Hy (Ground (Ten ℝ))} (hx : ‖x‖ ≲ 1)
    (hw : Ev (Path γ P β h R x w)) (hs : w ≲g[Iso (k-400) (r).slab] ‖x‖) :
    w.pair P - (r).emb R ((r).action R x) -
      h.recoil γ P ((r).emb R x) ((r).emb R x) ≲g[(r).X (k-1000)] ‖x‖^3 := by
  have ln := p.firm.level
  let j := k-1000
  have hj : j+2 ≤ k := by omega
  let f : Hy (Ground (Ten ℝ)) := (clip γ).deval h.scene h.u w
  have live : Ev (h.shop.Live (r).slab 2 w) := hw.mono fun hp => ⟨hp.cd, hp.per, hp.safe⟩
  have hf : Ev (h.shop.Live (r).slab 0 f) :=
    live.mono fun l => p.firm.deval_live p.firm.time l
  have sol : Ev ((r).m.Sol h.shop 32 (r).slab f w) := by
    filter_upwards [live, hs.mem] with _ l m using
      p.firm.sol p.firm.time.len (Delay.window_Icc Machine.aligned_zero) l m
        (by norm_num) (by exact_mod_cast (by omega : 32+1 ≤ k-400)) (fun _ _ => rfl)
  have hi : j+2+20+2 ≤ k := by omega
  have est := (Taylor.API.wave_est γ).point (p.firm.stage p.firm.time (Nat.le_of_succ_le hi))
  have iw : Taylor.Input (j+2+20) (r).slab w ‖x‖ :=
    ⟨hw.mono fun hp => hp.cd, hs.iso_of_le (by omega)⟩

  -- Taylor at the nonlinear solution.
  have f2 : f ≲g[Iso (j+2+20) (r).slab] ‖x‖^2 := by
    apply (Iso_evValid.neg (est.linear (p.firm.input hi) iw hx)).iso_congr
    filter_upwards [hw] with _ hp _ ht
    rw [Pi.neg_apply, Pi.sub_apply, Pi.sub_apply, hp.same ht, sub_self, zero_sub, neg_neg]
  have f3 : f - F w w ≲g[Iso (j+2+20) (r).slab] ‖x‖^3 := by
    have e := est.secant (p.firm.input hi) iw .zero
      (δ := ‖x‖) (by simp only [sub_zero]; exact iw.iso) hx
    simp only [add_zero, sub_zero, ← pow_succ] at e
    apply (Iso_evValid.neg e).iso_congr
    filter_upwards [hw] with _ hp _ ht
    rw [Pi.neg_apply, Pi.sub_apply, Pi.sub_apply, Pi.sub_apply, hp.same ht, sub_self, zero_sub,
      neg_sub, sub_neg_eq_add, add_comm, Pi.sub_apply, Cell.force2, neg_div, neg_smul, Pi.neg_apply,
      sub_neg_eq_add]

  -- Linear comparison, including time derivatives.
  have d : (w - M x) ≲g[Iso (j+2) (r).slab] ‖x‖^2 := by
    refine p.delta ?_ hf (by omega) f2
    filter_upwards [hw, sol] with _ hp s
    have m := p.slab x
    have u := s.sub (m.of_le p.base.high)
    rw [sub_zero] at u
    refine ⟨u.of_le (by norm_num), ?_⟩
    rw [← (u.smooth.of_le (by decide)).trace_eq p.base.left, map_sub,
      (s.smooth.of_le (by decide)).trace_eq p.base.left,
      (m.smooth.of_le (by decide)).trace_eq p.base.left, hp.pair, p.frame.mode_pair, sub_self]
  have di : Taylor.Input j (r).slab (w - M x) (‖x‖^2) :=
    ⟨hw.mono fun hp => hp.cd.sub (p.slab _).smooth, d⟩
  have m : Taylor.Input j (r).slab (M x) ‖x‖ := by
    have lo : ‖x‖^2 ≲ ‖x‖ := by
      simpa only [sq, one_mul] using hx.mul (show ‖x‖ ≲ ‖x‖ from .refl _)
    simpa only [sub_sub_cancel] using (iw.of_le (by omega)).sub (di.trans lo)
  have diff := Iso_evValid.add
    (p.firm.force_bound p.firm.time hj (iw.of_le (by omega)) di)
    (p.firm.force_bound p.firm.time hj m di)
  simp only [← pow_succ'] at diff
  have err : (f - F (M x) (M x)) ≲g[(r).Y (k-1000)] ‖x‖^3 := by
    have l : Ev (h.shop.Live (r).slab 0 (f - F (M x) (M x))) :=
      hf.mono fun a => a.sub (p.firm.force_live p.firm.time (p.slab _).live (p.slab _).live)
    refine Shop.Live.force_bound (k := j) l ?_ (by omega)
      (by unfold j; rw [Nat.cast_sub (by omega), Nat.cast_ofNat])
    apply (Iso_evValid.add (f3.iso_of_le (by omega)) diff).iso_congr
    filter_upwards [iw.cd, m.cd] with _ a b _ ht
    rw [Pi.add_apply, Pi.add_apply, p.firm.force_sub p.firm.time a a b ht,
      p.firm.force_sub p.firm.time b a b ht]
    simp only [Pi.sub_apply]
    rw [p.firm.force_symm p.firm.time a b ht, sub_add_sub_cancel, sub_add_sub_cancel]

  -- Read off terminal data.
  have lo : (20:ℝ) ≤ k-1000 := by linarith only [p.high]
  obtain ⟨C, c⟩ := p.base.cost lo (by linarith only)
  apply err.map_constant C
  filter_upwards [hw, sol] with _ hp sol _ he
  have act : (r).emb R ((r).action R x) = (r).A ((r).emb R x) := by
    rw [← p.frame.auto]
    exact p.frame.frames.action x
  rw [p.recoil, act, p.base.step (by norm_num) sol, hp.pair, add_sub_cancel_left, ← map_sub]
  exact c.kick.2 he

end WeakPacket

namespace Packet

variable (p : Packet γ P β h k R)
include p

/-! ## Dependence on parameters -/

theorem top : (400:ℝ) ≤ k - 20 - 100 := by
  linarith only [show (500100:ℝ) ≤ k by exact_mod_cast p.firm.level]

theorem reach : (k:ℝ)-20+1 ≤ ((k-14 : ℕ) : ℝ) := by
  rw [Nat.cast_sub (by have := p.firm.level; omega), Nat.cast_ofNat]
  linarith only

theorem base : (r).Base (k-20) := p.frozen.toBase

variable [Return.API]

theorem lower {j} (lo : HubLevel j) (hi : j ≤ k) :
    Packet γ P β h j R :=
  ⟨p.firm.of_le lo hi, p.frozen.of_le
    (le_sub_iff_add_le.mpr (le_trans (by norm_num [Machine.threshold])
      (show (500100:ℝ) ≤ j by exact_mod_cast lo)))
    (sub_le_sub_right (by exact_mod_cast hi) _), p.gap, p.reads⟩

theorem atGap : (r).AtGap (k-20) := p.frozen.spectral.atGap p.gap

theorem weak : WeakPacket γ P β h k R :=
  ⟨p.firm, p.base, p.atGap.toSplit, p.reads⟩

variable [Machine.ThermalAPI] [LabelAPI]

omit [Return.API] in
theorem limit {v : Hy Cell} (hv : HubNear γ P h k v) :
    (r).Limit (k-20) (v.ret γ P β) where
  shop := hv.shop
  period := .of_forall rfl
  rate := .of_forall rfl
  periodic := hv.shiny_near.moving.mono (·.period)
  fit := by
    filter_upwards [hv.persist, hv.shop] with _ w e using
      e ▸ w.fit p.firm.level
  similar := hv.shiny_near.similar p.firm.hot p.reach

theorem persist [ClipAPI] {v : Hy Cell} (hv : HubNear γ P h k v) :
    Ev (Packet γ P β v k R) := by
  have l := p.limit hv
  filter_upwards [p.firm.persists_firm hv, (p.frozen.spectral.nearby l).frozen,
    (p.atGap.nearby l).gap, (p.atGap.frame_nearby p.reads l).reads] with _ a b c d using
    ⟨a, b, c, d⟩

section Boxes

variable {B : Hy Box} {v : HC Cell} (hv : HubBox γ P h k B v)
include hv

local notation "s" => v.ret γ P β

omit [Return.API] in
theorem lim : (r).BoxLimit (k-20) B s :=
  ⟨fun a ha => p.limit (hv.vertex a ha), hv.shiny_box.sync p.firm.hot p.reach _ _⟩

theorem packets [ClipAPI] : Ev (B.At (Packet γ P β v k R)) :=
  ev_at.mpr fun i hi => p.persist (hv.vertex i hi)

omit p [LabelAPI] [Return.API] [Machine.ThermalAPI] in
theorem shops : Ev (B.At (v.shop = h.shop)) :=
  ev_at.mpr fun i hi => (hv.vertex i hi).shop

variable (hd : Ev (B.dim ≤ 10))
include hd

theorem frameBox : (r).FrameBoxNearby (k-20) R B s :=
  p.atGap.frame_box_nearby p.reads (p.lim hv) hd

variable [ClipAPI] [RunAPI]

omit hd in
theorem boxes_solve (x) :
    Ev (B.At ((machine γ v).Sol h.shop 20 (Icc 0 P) 0 ((s).solve ((s).emb R x, 0)))) := by
  filter_upwards [p.packets hv, shops hv] with _ hp eq _ ha using (eq ha) ▸ ((hp ha).weak.solves x).1

theorem boxes_input (x) :
    Taylor.BoxInput 200 (Icc 0 P) B ((s).solve ((s).emb R x, 0)) 1 := by
  have fit : Ev (B.At ((machine γ v).Fit h.shop)) := by
    filter_upwards [p.packets hv, shops hv] with _ hp eq _ ha using (eq ha) ▸ (hp ha).base.fit
  have hs := p.boxes_solve hv x
  refine ⟨hs.mono (fun h _ ha => (h ha).smooth),
    (hv.shiny_box.box_boot p.firm.hot fit (.of_forall p.firm.time.len)
      (.of_forall fun _ => Delay.window_Icc Machine.aligned_zero) hd).iso
      (by have := p.firm.level; omega) hs ?_ (.of_forall fun _ _ _ _ _ => rfl)
      (Iso_evValid.box _).zero⟩
  refine (p.base.dynamics.box_nearby (p.lim hv)).solve (by norm_num)
    (by push_cast; linarith only [p.top]) hd ?_ ((Shop.force_valid.evValid.box _).zero)
  have hx := (Gauge.ofNorm_valid.bound_const (x := x) ⟨_, le_rfl⟩).const_box
    Gauge.ofNorm_valid.evValid B
  exact ((p.frameBox hv hd).emb hx).map (.of_forall fun _ h _ he =>
    Shop.state_of_le (h _ he) (le_trans (by norm_num) p.top))

theorem mode (x) :
    (s).mode R x ≲g[(Iso 200 (r).slab).box B] 1 := by
  apply ((p.boxes_input hv hd x).iso.box_iso_of_le (by decide)).box_iso_congr
  filter_upwards [p.packets hv] with _ hp _ ha using ((hp ha).weak.solves x).2.eqOn

variable [Taylor.API] [RegAPI]

theorem boxes_recoil (x y) :
    v.recoil γ P ((s).emb R x) ((s).emb R y) ≲g[((r).X 132).box B] 1 := by
  have firm : Ev (B.At (Firm γ P v k)) :=
    (p.packets hv).mono fun hp _ ha => (hp ha).firm
  have hi := hv.force p.firm.time firm (le_trans (by decide) p.firm.level)
    (p.boxes_input hv hd x) (p.boxes_input hv hd y)
  refine (p.base.dynamics.box_nearby (p.lim hv)).kick (by norm_num)
    (by push_cast; linarith only [p.top]) hd
    (Shop.Live.force_box (j := 0) ?_ hi (by decide) (by norm_num))
  filter_upwards [p.packets hv, shops hv] with _ hp eq _ ha
  have a := (hp ha).weak
  exact (eq ha) ▸ (a.firm.force_live a.firm.time (a.solves _).1.live (a.solves _).1.live)

theorem box :
    v.square γ P β R ≲g[Gauge.ofNorm.box B] 1 :=
  Return.Build.clm_box fun x => Return.Build.clm_box fun y =>
    ((p.frameBox hv hd).get (p.boxes_recoil hv hd x y)).box_congr
      ((p.packets hv).mono fun hp _ ha => ((hp ha).weak.formula x y).symm)

end Boxes

variable [ClipAPI] [RunAPI] [Taylor.API] [RegAPI]

theorem turn (lo : HubLevel (k-1)) (hs : Strong γ P h k) :
    Turn γ P β h k R :=
  have q := p.lower lo (Nat.sub_le ..)
  ⟨smooth_edit lo hs (q := Gauge.ofNorm (E := V d →L[ℝ] V d))
     (Gauge.ofNorm_valid (E := V d →L[ℝ] V d)) (fun v => (v.ret γ P β).action R)
     (fun hv hd => (q.frameBox hv hd).action),
   smooth_edit lo hs (q := Gauge.ofNorm (E := V d →L[ℝ] V d →L[ℝ] V d))
     (Gauge.ofNorm_valid (E := V d →L[ℝ] V d →L[ℝ] V d)) (fun v => v.square γ P β R) (fun hv hd => q.box hv hd)⟩

end Packet
end

open SmoothBranching.Ha Stabilization.Branching.Ha Stabilization.Branching.Ha.Reactor SmoothBranching.Ha.Reactor SmoothBranching.Ground Stabilization.Branching.Ground

/-- Assemble the square API. -/
public theorem make [Return.API] [Machine.ThermalAPI] [Taylor.API]
    [LabelAPI] [RunAPI] [RegAPI] [ClipAPI] [Micro.ParaPhysAPI] :
    API where
  facts p := {
    toFormulas := p.weak.buildFormulas
    of_le := p.lower
    neutral := fun hb hn => p.weak.buildNeutral hn hb
    peano := p.weak.peano
    mode := fun hv hd => p.mode hv hd
    action_box := fun hv hd => (p.frameBox hv hd).action
    turn := p.turn
  }
  formulas p := p.buildFormulas
  neutral p hb hn := p.buildNeutral hn hb

end Square
end

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] Stabilization.Square.make

end

end OAI.MathematicalPhysics.VacuumCollapse.Stabilization
