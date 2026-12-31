module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPU.DrumLease
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPU.DrumProof.DrumWire
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPU.DrumBothAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.EAlg.Reduced.Damping
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.LorSliced
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.UPar

/-!
# Compact leases

Fit **one** vault on the reference station for all clean and actual
uses. For a periodic reference state field and energy field we first
make a compact set of safe nodes: the spatial coordinate, state,
first energy jet, and a scalar bound on the state jets. The damping
condition on nodes is open, and so is requiring radial outflow where
radius is at least a given positive value. We thicken all reference
values within this open set, then take images. In particular symbols
always come from good states.

Then robustness under small changes through eleven derivatives allows
use on nearby configurations.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPU.DrumProof

set_option autoImplicit false

-- Products in the state coefficient package.

set_option synthInstance.maxSize 512

@[expose] public section
noncomputable section
section
open SmoothBranching.Extensions
open scoped VacuumCollapse.Extensions.Matrix Ultra.Grow Ultra.UPar

open Stab Ultra Param Ha EAlg WJ Feas _root_.Filter _root_.Set
open scoped Topology _root_.ContDiff Matrix.Norms.Elementwise
open scoped FastInstances FastInstances.Elementwise

sb_fix_matrix

local notation "G" => Ten ℝ
local notation "lim" => Budget.level YY

def radial (x : V 4) := grad (fun y => rad (sp y)) x

lemma radial_const (x : V 4) : radial (tx 0 (sp x)) = radial x := by
  let f (x : V 4) := rad (sp x)
  let t := -(x 0)
  have e : (fun y => f (y + tx t 0)) = f := by
    funext y
    exact congrArg rad (add_zero (sp y))
  have d : tx 0 (sp x) = x + tx t 0 := by
    simpa only [t, add_neg_cancel, tx_sp] using tx_shift (x 0) t (sp x)
  rw [d]
  change grad f _ = grad f _
  funext i
  rw [grad, grad, pd, pd, ← fderiv_comp_add_right, e]

lemma radial_cont {x : V 4} (h : sp x ≠ 0) : ContinuousAt radial x :=
  (j1_cd ((contDiffAt_rad (k := 1) h).comp x (f := sp)
    ((txCLE 3).symm.contDiff.snd.contDiffAt)) (m := 0) (by decide)).continuousAt.snd

abbrev Node := V 3 × (State × Jet1 Reduced.Energies) × ℝ

namespace Node
open Cone.Extensions
variable {z : Node}

abbrev s (z : Node) := z.2.1.1
abbrev u (z : Node) := z.s.2.1.1

def Exit (z : Node) :=
  0.112 ≤ rad z.1 →
    (Cone.ofSlice (Reduced.decode z.u)).temporal (radial (tx 0 z.1))

def Safe (z : Node) :=
  Reduced.Good z.u ∧
  Reduced.Damped z.s.1.1.1 (Reduced.body z.u)
    (Reduced.C (z.s.1, z.s.2.1)) z.2.1.2 ∧ z.Exit

lemma cont_s : Continuous s := continuous_snd.fst.fst

lemma cont_u : Continuous u := cont_s.snd.fst.fst

lemma exit_near (h : z.Safe) : ∀ᶠ z in 𝓝 z, Exit z := by
  rcases lt_or_ge (rad z.1) 0.112 with g|g
  · exact ((continuous_rad.comp continuous_fst).continuousAt.eventually
      (gt_mem_nhds g)).mono fun _ b e => (b.not_ge e).elim
  have m : ContinuousAt (fun z : Node => Reduced.decode z.u) z :=
    ((Reduced.decode_cd (n := 0) contDiffAt_id).continuousAt).comp cont_u.continuousAt
  have p := m.tendsto.cone_ofSlice ((Reduced.sliced_decode _).mpr h.1)
    (.of_forall fun _ => Reduced.decode_sym _)
  have r : ContinuousAt (fun z : Node => radial (tx 0 z.1)) z := by
    refine (radial_cont ?_).comp (f := fun z : Node => tx 0 z.1)
      (((txCLE 3).continuous.comp (continuous_const.prodMk continuous_fst)).continuousAt)
    rw [sp_tx]
    intro e; rw [e, rad_zero] at g; norm_num at g
  exact (p.eventually_temporal r (h.2.2 g)).mono fun _ a _ => a

lemma open_safe : IsOpen {z | Safe z} := by
  refine isOpen_iff_mem_nhds.mpr fun z (h : z.Safe) => ?_
  have m : ContinuousAt (fun z : Node => Reduced.body z.u) z :=
    (Reduced.body_cd (n := 0) contDiffAt_id).continuousAt.comp cont_u.continuousAt
  have c : ContinuousAt (fun z : Node => Reduced.C (z.s.1, z.s.2.1)) z :=
    ((Reduced.C_cd (x := (z.s.1, z.s.2.1)) (n := 0) contDiffAt_id h.1).continuousAt).comp
      (f := fun z : Node => (z.s.1, z.s.2.1)) (cont_s.fst.prodMk cont_s.snd.fst).continuousAt
  have e := (cont_s.fst.fst.fst.continuousAt.prodMk
    (m.prodMk (c.prodMk continuous_snd.fst.snd.continuousAt))).tendsto
  exact ((cont_u.continuousAt.tendsto.eventually
    (Reduced.isOpen_good.eventually_mem h.1)).and
    ((e.eventually (Reduced.isOpen_damped.eventually_mem h.2.1)).and (exit_near h)))

def symbol (z : Node) := Reduced.psym z.u

lemma cont_symbol (h : z.Safe) : ContinuousAt symbol z :=
  (Reduced.psym_diff h.1).continuousAt.comp cont_u.continuousAt

lemma outflow (h : z.Safe) (g : 0.112 ≤ rad z.1) :
    (Cone.ofSlice z.symbol⁻¹).temporal (radial (tx 0 z.1)) := by
  have d := (Reduced.sliced_decode _).mpr h.1
  have p := neg_pos.mpr d.inv_neg
  rw [symbol, Reduced.psym_decode, mat_inv_real_smul, inv_inv,
    Matrix.nonsing_inv_nonsing_inv _ (isUnit_iff_ne_zero.mpr d.det_ne),
    Cone.ofSlice_smul p, Cone.scale_temporal _ p]
  exact h.2.2 g

end Node

abbrev Table := V 4 → State

def mark (e : V 4 → Reduced.Energies) (f : Table) (x : V 4) (b : ℝ) : Node :=
  (sp x, (f x, j1 e x), b)

lemma from_nodes (K : Set Node) (cp : IsCompact K) (h : K ⊆ {z | z.Safe})
    (e : V 4 → Reduced.Energies) (ce : ContDiff ℝ 1 e) :
    ∃ v : Vault, v.Secure ∧
      ∀ f x b, ContDiffAt ℝ 11 f x → jnorm 11 f x ≤ b → mark e f x b ∈ K →
      ∀ l, l =ᶠ[𝓝 x] Reduced.form.lin ∘ f → v.Stored (f x) l x := by
  have c (z : Node) (hz : z ∈ K) :
      ContDiffAt ℝ (11 : ℕ) Reduced.form.lin z.s :=
    (Reduced.lin_cd (h hz).1).of_le (by decide)
  let cost (z : Node) :=
    (Nat.factorial 11 : ℝ) * jnorm 11 Reduced.form.lin z.s * max 1 z.2.2 ^ 11
  have cont : ContinuousOn cost K := fun z hz =>
    ((continuousAt_const.mul ((c z hz).continuousAt_jnorm.comp Node.cont_s.continuousAt)).mul
      ((continuousAt_const.max continuous_snd.snd.continuousAt).pow _)).continuousWithinAt
  obtain ⟨B, b⟩ := cp.bddAbove_image cont
  have sym : ContinuousOn Node.symbol K :=
    fun _ hz => (Node.cont_symbol (h hz)).continuousWithinAt
  let R := K ∩ {z | 0.112 ≤ rad z.1}
  have cpr : IsCompact R :=
    cp.inter_right (isClosed_le continuous_const (continuous_rad.comp continuous_fst))
  refine ⟨⟨e, (·.2.1) '' K, Node.symbol '' K, (fun z => (z.1,z.symbol)) '' R, B⟩, ?_⟩
  constructor
  · refine ⟨cp.image continuous_snd.fst, ?_, cp.image_of_continuousOn sym, ?_,
      cpr.image_of_continuousOn (continuous_fst.continuousOn.prodMk
        (sym.mono inter_subset_left)), ?_⟩
    · rintro s w ⟨z,hz,g⟩
      have gs : z.s = s := congrArg Prod.fst g
      have ge : z.2.1.2 = w := congrArg Prod.snd g
      rw [← gs, ← ge]
      exact ⟨(h hz).1, (h hz).2.1⟩
    · rintro _ ⟨_,hz,rfl⟩
      exact (h hz).1.goodA
    · rintro x a ⟨z,⟨hz,hr⟩,g⟩
      obtain ⟨gx,rfl⟩ := Prod.mk.inj g
      refine ⟨(h hz).1.goodA, ?_⟩
      have p := Node.outflow (h hz) hr
      rwa [gx, radial_const] at p
  intro f x r cf low m l g
  refine ⟨ce.contDiffAt, ⟨_, m, rfl⟩, ?_, ?_, ?_, g.eq_of_nhds⟩
  · rw [g.eq_of_nhds]
    exact ⟨_,m,rfl⟩
  · rw [g.eq_of_nhds]
    exact fun hx => ⟨_,⟨m,hx⟩,rfl⟩
  · rw [jnorm_congr g]
    refine (jnorm_comp (f := f) (c _ m) cf).trans (le_trans ?_ (b ⟨_,m,rfl⟩))
    exact mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (by positivity) (max_le_max le_rfl low) _)
      (mul_nonneg (by positivity) (jnorm_nonneg ..))

structure Reserve (f : Table) (v : Vault) (r : ℝ) : Prop where
  secure : v.Secure
  pos : 0 < r
  store : ∀ (x : V 4), sp x ∈ ki → ∀ g : Table,
    ContDiffAt ℝ (11 : ℕ) (g-f) x → jnorm 11 (g-f) x ≤ r →
    ∀ l, l =ᶠ[𝓝 x] Reduced.form.lin ∘ g → v.Stored (g x) l x

lemma exists_reserve (f : Table) {P : ℝ} (hp : 0 < P)
    (cf : ∀ x, sp x ∈ ki → ContDiffAt ℝ (11 : ℕ) f x)
    (pf : Function.Periodic f (tx P 0))
    (e : V 4 → Reduced.Energies) (ce : ContDiff ℝ 1 e)
    (pe : Function.Periodic e (tx P 0))
    (s : ∀ x, sp x ∈ ki → ∀ b, (mark e f x b).Safe) :
    ∃ v r, Reserve f v r := by
  let note (x : V 4) := mark e f x (jnorm 11 f x)
  have cp : IsCompact (note '' {x | sp x ∈ ki}) := by
    apply compact_image _ hp (isCompact_rad_le _)
    · exact fun x hx => (txCLE 3).symm.continuous.snd.continuousAt.prodMk
        (((cf x hx).continuousAt.prodMk
          (j1_cd ce.contDiffAt (m := 0) (by decide)).continuousAt).prodMk
          (cf x hx).continuousAt_jnorm)
    intro x
    have j : j1 e (x + tx P 0) = j1 e x := by
      refine Prod.ext (pe x) ?_
      funext i
      simp only [j1, grad, pd]
      rw [← fderiv_comp_add_right, funext pe]
    unfold note mark
    rw [periodic_jnorm pf, j, pf, show sp _ = sp x from add_zero _]
  obtain ⟨r, hr, h⟩ := cp.exists_cthickening_subset_open Node.open_safe
    (image_subset_iff.mpr fun x hx => s x hx _)
  obtain ⟨v, sec, save⟩ := from_nodes _ cp.cthickening h e ce
  refine ⟨v, r, sec, hr, fun x hx g c d =>
    save g x (r + jnorm 11 f x) ?_ ?_ ?_⟩
  · have t := c.add (cf x hx)
    simpa only [Pi.sub_apply, sub_add_cancel] using! t
  · simpa only [sub_add_cancel] using (jnorm_add c (cf x hx)).trans (add_le_add d le_rfl)
  · refine Metric.mem_cthickening_of_dist_le _ (note x) _ _ ⟨x,hx,rfl⟩ ?_
    unfold note mark
    rw [Prod.dist_eq, Prod.dist_eq, Prod.dist_eq]
    simp only [dist_self, max_le_iff]
    refine ⟨hr.le, ⟨?_, hr.le⟩, ?_⟩
    · rw [dist_eq_norm_sub]
      exact (norm_le_jnorm 11 (g-f) x).trans d
    · rw [Real.dist_eq, add_sub_cancel_right, abs_of_pos hr]

lemma c_eq (s : Scene) (u : Ground G) (x : V 4) :
    (s.C u).uncurry x = Reduced.C ((s.env u).uncurry x, j1 u.uncurry x) := by
  rw [← Ground.uncurry_j1]
  rfl

variable [Cal.Device] [Cal.Program] [Bench] [Stock] [Scope]
variable [BoothOK]
open BoothOK

lemma reserve_reference : Ev (∃ v r, Reserve (stateT generic) v r) := by
  have cd : Ev (ContDiff ℝ (13 : ℕ) (uT generic)) :=
    reference.cd.mono fun c => c.of_le (by exact_mod_cast show 13 ≤ health + 200 from by omega)
  filter_upwards [reference.env_cd, cd, reference.state_periodic, reference.room_eq, good, out,
      damped] with i ce cu per env g o d
  obtain ⟨e,pe,de,debt⟩ := d
  refine exists_reserve _ cal.P_pos
    (fun x _ => (ce.of_le (by decide)).contDiffAt.prodMk
      (j2_cd cu.contDiffAt (by decide))) per e de pe (fun x hx b => ?_)
  have m : envT generic = (bare.env (Scope.u generic)).uncurry := by
    rw [env, room, uT, Ground.curry_uncurry]
  refine ⟨g x hx, ?_, fun r => ?_⟩
  · have t := debt x hx
    rw [c_eq, ← m] at t
    exact t
  · change (Cone.ofSlice (met (Scope.u generic) x)).temporal (radial (tx 0 (sp x)))
    rw [radial_const]
    exact o x ⟨r,hx⟩

local instance : Nonempty Vault := ⟨⟨0, ∅, ∅, ∅, 0⟩⟩

def leaseChoice (f : Table) : Vault × ℝ :=
  Classical.epsilon (fun p => Reserve f p.1 p.2)

@[instance_reducible] def loft : Attic := ⟨(leaseChoice (stateT generic)).1⟩

class VaultReserve [Attic] : Prop where
  std : Std YY vault
  saved : ∃ r : Hy ℝ, Std YY r ∧ Ev (Reserve (stateT generic) vault r)

theorem reserve : letI := loft; VaultReserve := by
  let := loft
  have s := BoothOK.std.map (fun t => leaseChoice (stateT t))
  refine ⟨s.map Prod.fst, _, s.map Prod.snd, ?_⟩
  filter_upwards [reserve_reference] with i h
  obtain ⟨v,r,a⟩ := h
  exact Classical.epsilon_spec (p := fun p : Vault × ℝ =>
    Reserve (stateT generic) p.1 p.2) ⟨(v,r),a⟩

omit [Cal.Device] [Cal.Program] [BoothOK] in
theorem vault_ok [Attic] [VaultReserve] : VaultOK where
  std := VaultReserve.std
  secure :=
    let ⟨_, _, h⟩ := VaultReserve.saved
    h.mono (·.secure)

/-- Close through eleven derivatives. -/
def Echo11 (f g : Hy Table) (x : Hy (V 4)) :=
  Ev (ContDiffAt ℝ (11 : ℕ) (f-g) x) ∧ jnorm 11 (f-g) x ≺[lim] 1

variable {f g : Hy Table} {x : Hy (V 4)}

omit [Cal.Device] [Cal.Program] [Bench] [Stock] [Scope] [BoothOK] in
lemma Echo11.trans {u : Hy Table} (h : Echo11 f g x) (k : Echo11 g u x) :
    Echo11 f u x := by
  constructor
  · filter_upwards [h.1,k.1] with _ a b
    simpa only [Pi.sub_apply, sub_add_sub_cancel] using! a.add b
  · have e : Ev (jnorm 11 (f-u) x ≤ jnorm 11 (f-g) x + jnorm 11 (g-u) x) := by
      filter_upwards [h.1,k.1] with _ a b
      simpa only [sub_add_sub_cancel] using jnorm_add a b
    have p : Ev (0 ≤ jnorm 11 (f-u) x) := .of_forall (jnorm_nonneg ..)
    ugrow [e, p, h.2, k.2]

omit [Cal.Device] [Cal.Program] [BoothOK] in
lemma Echo11.stored [Attic] [VaultReserve] (h : Echo11 f (stateT generic) x)
    (hx : Ev (sp x ∈ ki)) {l : Hy (V 4 → LC SymIx ℝ)}
    (e : Ev (l =ᶠ[𝓝 x] Reduced.form.lin ∘ f)) :
    Ev (vault.Stored (f x) l x) := by
  obtain ⟨r,s,b⟩ := VaultReserve.saved
  filter_upwards [b,hx,h.1,Budget.infinitesimal_level_iff.mp h.2 _ s (b.mono (·.pos)),e]
    with _ a g c m eqn using a.store _ g _ c ((le_abs_self _).trans m.le) _ eqn

lemma ticket_echo [Wiring.API] {tk : Hy Station} (h : NearTicket tk) (hx : Ev (sp x ∈ ki)) :
    Echo11 (stateT tk) (stateT generic) x := by
  obtain ⟨r,b,j⟩ := h.cue
  obtain ⟨d,m,p⟩ := Budget.exists_eps lim
  let a : Hy ℝ := |r| + d
  have pos : Ev (0 < a) := p.mono fun g => add_pos_of_nonneg_of_pos (abs_nonneg _) g
  have tiny : a ≺[lim] 1 := by unfold a; ugrow [b,m]
  have le : r ≲[lim] a := by unfold a; ugrow [p]
  suffices q : JetAt lim 11 a (stateT tk - stateT generic) x from
    ⟨q.cd, fun g => tiny (g.trans q.bound)⟩
  have v := (((j _ hx).of_le (.of_forall (by omega))).j2 (k := 11)).mono le
  have hear (y : Hy (V 4)) (hy : InEar x y) :
      ‖j1 (uT tk) y - j1 (uT generic) y‖ ≲[lim] a := by
    have u := j _ (hy.radius.mono fun g => kiwi (g.trans (by norm_num)))
    have w := ((u.of_le (.of_forall (by omega))).j1 (k := 0)).mono le
    exact (Budget.Bound.of_ev_eq (((h.ready _ hy).cd.and (reference.ready _ hy).cd).mono
      fun g => congrArg norm (j1_sub_germ g.1 g.2).eq_of_nhds.symm)).trans w.val
  have w := bare_fixed.lip (Budget.level_powers YY) (.const 11) h.ready reference.ready pos hear
  refine (w.congr ?_).prodMk (v.congr
    (((h.firm hx).cd.and (reference.firm hx).cd).mono fun g => (j2_sub_germ g.1 g.2).symm))
  exact (h.room_eq.and reference.room_eq).mono fun g => (congrArg₂ (· - ·) g.1 g.2).eventuallyEq

omit [Cal.Device] [Cal.Program] [Bench] [Stock] [Scope] [BoothOK] in
lemma bare_sigma (s : Setup) (u : Ground G) (t y) :
    (s.shrink.env u t y).2.1.1 = Pi.single 0 (-2) := by
  simp only [Scene.env, Doctrine.env, Scene.act, Roll.scaleWire_shrink, Pi.zero_apply,
    Pi.add_apply, push, Prod.snd_add, Prod.snd_sum, Prod.smul_snd, Prod.fst_add, Prod.fst_sum,
    Prod.smul_fst, Scene.XWire, Scene.CWire, Scene.AWire, Prod.fst_zero, smul_zero,
    Finset.sum_const_zero, add_zero]
  change (Pi.single 0 (2 * -1) : V 4) = _
  norm_num

lemma ticket_sigma {tk : Hy Station} (h : NearTicket tk) :
    Ev (∀ x, (envT tk x).2.1.1 = Pi.single 0 (-2)) :=
  h.room_eq.mono fun e => by rw [e]; intro x; exact bare_sigma booth _ _ _

variable [Attic] [VaultReserve] [Wiring.API]

theorem clean_lease : CleanLease where
  stored h hx :=
    have g := hx.mono fun e => kiwi (e.trans (by norm_num))
    (ticket_echo (BoothOK.ticket (cleanTicket h)) g).stored g (.of_forall (.refl _ _))
  sigma h := ticket_sigma (BoothOK.ticket (cleanTicket h))

variable [Annual] [Drum] [DrumClean] [DrumForecast] [DrumOK] [Cal.DeviceOK] [CbLow]

omit [BoothOK] [Attic] [VaultReserve] [Wiring.API] in
lemma env_price [Scale] {tk : Hy Station} (h : Forecast tk (x 0))
    {n : Hy Fld} (hn : ValidN n) :
    Typed 0 nCost (env (Z n) - envT tk) x := by
  let := h.alive.ok.fact
  have e : Heard nCost (Z n - uT tk) x :=
    fun _ g => (((hn.atZ (g.inCh h.alive)).prediction (h.ear g)).field.jet).of_le
      (.of_forall (by omega))
  simpa only [add_sub_cancel, Pi.sub_apply, sub_add_cancel] using!
    ((h.env_exact std_nCost nCost_pos e).mono_cost
      (nCost_pos.mono fun r => by linarith only [r])).add (h.clean.denv_typed e)

omit [BoothOK] [Attic] [VaultReserve] [Wiring.API] in
lemma actual_echo [Scale] {tk : Hy Station} {n : Hy Fld} (z : AtZ n x)
    (h : Forecast tk (x 0)) :
    Echo11 (state (Z n)) (stateT tk) x := by
  let := h.alive.ok.fact
  have j := (Jet.zero_iff.mp (z.prediction h).state_diff).of_le
    (show Ev (11 ≤ horizonK) from by upar)
  exact ⟨j.cd, fun e => h.alive.ok.strict_rpow std_nCost nCost_pos
    ((e.mono level_le_sub).trans j.bound)⟩

theorem actual_lease : ActualLease where
  stored {_ n x} hn hx r k := by
    have z : AtZ n x := ⟨hn, .of_le hx r, k⟩
    have g := r.mono fun e => kiwi (e.trans (by norm_num))
    have h := Forecast.current hx
    have b := ticket_echo (BoothOK.ticket h.clean) g
    exact ((actual_echo z h).trans b).stored g
      ((z.lc_germ.and (lin_germ _ _)).mono fun a => a.1.trans a.2)
  sigma hn hx := by
    let := hx.ok.fact
    have h := Forecast.current hx
    refine (Budget.Bound.of_ev_eq ?_).trans (env_price h hn).snd.fst.fst.val
    filter_upwards [ticket_sigma (BoothOK.ticket h.clean)] with _ e
    rw [← e]; rfl

end

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.CPU.DrumProof.loft SmoothBranching.CPU.DrumProof.reserve
  SmoothBranching.CPU.DrumProof.vault_ok SmoothBranching.CPU.DrumProof.clean_lease SmoothBranching.CPU.DrumProof.actual_lease

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPU.DrumProof
