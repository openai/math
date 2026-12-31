module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.Close.Session
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.CloseRealizes
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.Close.Logic
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.Red.Scales
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.Close.Macro
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.Close.Body
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.Close.Entry
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.Close.Stress
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.Close.Canonical
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.Close.Prescription
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.Close.Inverse
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.Close.Residual
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.Red.Fill
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.Red.AnchorAPI
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.Red.Transport
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.Red.Cap
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.Red.Local
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.Solve.LinearLift

/-!
# Closing the iteration

Final step ([V] D12 analogue). In reverse order:

* `Ready.finish`: desired conclusions for a disk.
* `Ready.spins`: solution step exists and contracts, on state ball.
  Uses the error and linear solve results.
* `rough`: package rough-disk bounds from the fixed point, one trial.
* fixed point mechanics: iteration in compactum; reaches the target
  residual; disk continuity; linearized solvability from secants.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.Close

set_option autoImplicit false

open scoped Accelerate FastAdditive FastGear

noncomputable section

open scoped StableAttractors.Price

attribute [local instance] Run.curr

open Red Set Filter

/-- Compact state space, with a system of closed relations measuring closeness.
No topology from the secant norm is needed. -/
theorem fixed_of_closed_rel {Y : Type} [TopologicalSpace Y] {S : Set Y}
    (hc : IsCompact S) (hne : S.Nonempty)
    (rel : ℕ → Y → Y → Prop)
    (hl : ∀ n b, IsClosed {a | rel n a b})
    (hr : ∀ n a, IsClosed {b | rel n a b})
    (h₀ : ∀ a ∈ S, ∀ b ∈ S, rel 0 a b)
    (hsep : ∀ a b, (∀ n, rel n a b) → a = b)
    (step : Y → Y → Prop)
    (hex : ∀ a ∈ S, ∃ b ∈ S, step a b)
    (hcon : ∀ n a b a' b', a ∈ S → b ∈ S → rel n a b →
      step a a' → step b b' → rel (n+1) a' b') :
    ∃ a ∈ S, step a a := by
  choose f hf using show ∀ a : S, ∃ b : S, step a b from fun a => by
    obtain ⟨b, hb, h⟩ := hex a a.prop
    exact ⟨⟨b, hb⟩, h⟩
  let u : ℕ → S := Nat.rec ⟨_, hne.choose_spec⟩ (fun _ x => f x)
  -- Any two late iterates satisfy the relation; thus also any cluster point
  -- and a late iterate.
  have r (n i j : ℕ) (hi : n ≤ i) (hj : n ≤ j) : rel n (u i).val (u j).val := by
    induction n generalizing i j with
    | zero => exact h₀ _ (u i).prop _ (u j).prop
    | succ n ih =>
      rcases i with _ | i
      · omega
      rcases j with _ | j
      · omega
      exact hcon n _ _ _ _ (u i).prop (u j).prop
        (ih _ _ (by omega) (by omega)) (hf _) (hf _)
  obtain ⟨a, ha, hcl⟩ := hc.exists_clusterPt (f := map (fun i => (u i).val) atTop)
    (le_principal_iff.mpr <| mem_map.mpr (Eventually.of_forall fun i => (u i).prop))
  have r' (n j : ℕ) (hj : n ≤ j) : rel n a (u j).val := by
    apply (hl ..).closure_subset
    exact hcl.mem_closure_of_mem _ <|
      mem_map.mpr ((eventually_ge_atTop n).mono fun i hi => r n i j hi hj)
  -- Thus also any step from the cluster point and the cluster point itself.
  obtain ⟨b, hb, hs⟩ := hex a ha
  have : b = a := by
    apply hsep
    rintro (_ | n)
    · exact h₀ b hb a ha
    · apply (hr ..).closure_subset
      refine hcl.mem_closure_of_mem _ <|
        mem_map.mpr ((eventually_ge_atTop (n+1)).mono ?_)
      rintro (_ | j) hj
      · omega
      · exact hcon n a _ _ _ ha (u j).prop (r' n j (by omega)) hs (hf _)
  exact ⟨a, ha, this ▸ hs⟩

/-! ## Fixed point at one trial -/

section

def tick (n : ℕ) : ℝ := (1/2)^n

theorem tick_pos (n) : 0 < tick n := by unfold tick; positivity

theorem tick_le (n) : tick n ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)

theorem tick_succ (n) : tick (n+1) = tick n / 2 := by
  unfold tick
  rw [pow_succ, ← mul_div_assoc, mul_one]

theorem tick_lim : Tendsto tick atTop (nhds 0) :=
  tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)

theorem fd_half {Y : Type} [AddCommGroup Y] [Module ℝ Y] (x y : Y) (d : ℝ) :
    fd (d/2) x y = (2 : ℝ) • fd d x y := by
  unfold fd
  rw [smul_smul, inv_div, div_eq_mul_inv]

theorem fd_mul {Y : Type} [AddCommGroup Y] [Module ℝ Y] (x y : Y) {d : ℝ} (hd : 0 < d) :
    d • fd d x y = x-y :=
  smul_inv_smul₀ hd.ne' _

variable [Cut] [Trial] {η : ℝ} {u : X 4} {s : Book} {f g : Met}

namespace Target

theorem zero : Target η 0 :=
  ⟨.zero, cone_FBall.mono cone_FBall.zero (powN_pos _).le⟩

theorem self (d : ℝ) : Target η (fd d f f) := by
  simpa [fd] using (zero (η := η))

theorem smul (hf : Target η f) {a : ℝ} (ha : |a| ≤ 1) : Target η (a • f) :=
  ⟨hf.1.smul _, cone_FBall.mono (cone_FBall.smul _ hf.2)
    (mul_le_of_le_one_left (powN_pos _).le ha)⟩

theorem double {d : ℝ} (h : Target η (fd (d/2) f g)) : Target η (fd d f g) := by
  rw [fd_half] at h
  simpa only [inv_smul_smul₀ (show (2:ℝ) ≠ 0 by norm_num)] using
    h.smul (a := (2:ℝ)⁻¹) (by norm_num)

theorem absorb (η : ℝ) (hf : Solve.Has per m f) :
    ∃ c : ℝ, 0 < c ∧ Target η (c • f) := by
  let r := Gear.norm per m f
  have hr : 0 ≤ r := Gear.norm_nonneg ..
  have hb : FBall m 0 f r :=
    ⟨hf.2.bd.lower roomy, by
      rw [add_zero]
      exact hf.2.bd.mono (le_mul_of_one_le_right hr (Real.one_le_rpow one_lt_freq.le roomy))⟩
  have ht : 0 < strict η := powN_pos _
  exact ⟨strict η / (1+r), by price, hf.1.smul _, cone_FBall.mono (cone_FBall.smul _ hb) (by price)⟩

end Target

variable {x y : State}

theorem Near.start (hη : Tiny η) (hx : x ∈ domain η u) (hy : y ∈ domain η u) :
    Near u (tick 0) x y := by
  have h := Ball.lower ((cone_ball .top).sub hx hy) .low Level.low.le
  simp only [tick, pow_zero, Near, fd, inv_one, one_smul]
  exact (cone_ball .low).mono h (by price only [hη.le])

theorem Near.sep (h : ∀ n, Near u (tick n) x y) : x = y := by
  have b (n) : Gear.Bd per 0 (x-y) (tick n * (2*R)) := by
    have hn := (cone_ball .low).smul (tick n) (h n)
    rw [fd_mul _ _ (tick_pos n), abs_of_pos (tick_pos n)] at hn
    exact (hn.f.lo.lower priced).prod (hn.h.metric.lo.lower priced)
  have hz : Gear.Bd per 0 (x-y) 0 := by
    refine ⟨(b 0).has, ?_⟩
    have H := tick_lim.mul_const (2*R)
    rw [zero_mul] at H
    exact ge_of_tendsto H (.of_forall fun n => (b n).le)
  exact sub_eq_zero.mp (hz.eq_zero per_pos)

namespace Spins

/-- Picard fixed point for forced correction. -/
theorem fixed_step (h : Spins η s u) (hη : Tiny η) (hf : Target η f) :
    Step η s u f (fixed η s u f) (fixed η s u f) := by
  have hne : (domain η u).Nonempty := ⟨0, Ball.zero .top (powN_pos _).le⟩
  apply Classical.epsilon_spec (p := fun x => Step η s u f x x)
  obtain ⟨x, -, hx⟩ := fixed_of_closed_rel h.compact hne (fun n => Near u (tick n))
    (fun n y => h.closed.preimage (show Continuous (fun x => fd (tick n) x y) by
      unfold fd; fun_prop))
    (fun n x => h.closed.preimage (show Continuous (fun y => fd (tick n) x y) by
      unfold fd; fun_prop))
    (fun _ hx _ hy => Near.start hη hx hy) (fun _ _ => Near.sep)
    (Step η s u f)
    (fun x hx => (h.step _ hf x hx).imp fun _ hw => ⟨hw.mem, hw⟩)
    (fun n _ _ _ _ hx hy hn hxx hyy => by
      rw [tick_succ]
      exact h.contract (tick_pos n) (tick_le n) (.self _) hx hy hn hxx hyy)
  exact ⟨x, hx⟩

/-- Comparing forced fixed points. -/
theorem near (h : Spins η s u) (hη : Tiny η)
    (hx : Step η s u f x x) (hy : Step η s u g y y) (n : ℕ)
    (hd : Target η (fd (tick n) f g)) :
    Near u (tick n) x y := by
  induction n with
  | zero => exact Near.start hη hx.mem hy.mem
  | succ n ih =>
    rw [tick_succ] at hd ⊢
    exact h.contract (tick_pos n) (tick_le n) hd.double hx.mem hy.mem (ih hd.double) hx hy

theorem root_iff (h : Spins η s u) (hη : Tiny η) :
    Step η s u 0 x x ↔ x = root η s u :=
  have hr := h.fixed_step hη .zero
  ⟨fun hx => Near.sep fun n => h.near hη hx hr n (.self _), fun e => e.symm ▸ hr⟩

end Spins

/-- Characterize fixed point without kick or the inversion procedure. -/
theorem step_iff : Step η s u f x x ↔
    x ∈ domain η u ∧
    x.2 + lift s u x = (prescribe η u x.1).g ∧
    residual s u x = f := by
  have aux (e : x.2 + lift s u x = (prescribe η u x.1).g) :
      motion η s u x x.1 = f - err s u x ↔ residual s u x = f := by
    unfold err
    rw [e]
    let a := motion η s u x x.1
    let r := residual s u x
    change a = f - (r-a) ↔ r = f
    rw [eq_sub_iff_add_eq, add_sub_cancel]
  exact ⟨fun h => ⟨h.mem, h.lift_eq, (aux h.lift_eq).mp h.solve⟩,
    fun ⟨hm, e, hf⟩ => ⟨hm, (aux e).mpr hf, e⟩⟩

theorem Spins.residual (h : Spins η s u) (hη : Tiny η) (hf : Target η f) :
    residual s u (fixed η s u f) = f :=
  (step_iff.mp (h.fixed_step hη hf)).2.2

/-- Additional controls on actual metrics. -/
def Responsive (η : ℝ) (s : Book) (u : X 4) : Prop :=
  (∀ x ∈ domain η u,
    Entry baseReg per true (anchor u) (actual s u x) ∧
    (actual s u x).Allowed true lip) ∧
  ∀ d, 0 < d ∧ d ≤ 1 →
    ∀ x ∈ domain η u, ∀ y ∈ domain η u, Near u d x y →
      Gear.Bd per 100 (fd d (actual s u x) (actual s u y)) (powN 101)

/-- Solve the linearization of the **new** vacuum reduction, via secants
from forced fixed points and reduction compactness. -/
theorem Spins.linear (h : Spins η s u) (hη : Tiny η) (hw : well < lip)
    (hr : Responsive η s u) {f : Met} (hf : Solve.Has per m f) :
    ∃ v : Cell, v.Allowed true lip ∧ Gear.Has per 30 v ∧
      dT (refAt u) (disk η s u) v = f := by
  have hy := h.fixed_step hη .zero
  have he : Entry 35 per true (anchor u) (disk η s u) :=
    (hr.1 _ hy.mem).1.lower (by decide) roomy
  apply Solve.vac_linear_lift he (h.residual hη .zero) hw.le
  obtain ⟨c, hc, hcf⟩ := Target.absorb η hf
  refine ⟨|c⁻¹| * powN 101, fun ε hε => ?_⟩
  obtain ⟨n, hn⟩ := (tick_lim.eventually (gt_mem_nhds (div_pos hε hc))).exists
  let d := tick n
  have hd : 0 < d := tick_pos n
  let g := d • c • f
  have hg : Target η g := hcf.smul ((abs_of_pos hd).trans_le (tick_le n))
  let x := fixed η s u g
  let y := root η s u
  have hx : Step η s u g x x := h.fixed_step hη hg
  have hxy : Near u d x y := h.near hη hx hy n (by
    change Target η (d⁻¹ • ((d • c • f)-0))
    rwa [sub_zero, inv_smul_smul₀ hd.ne'])
  refine ⟨d*c, ⟨mul_pos hd hc, ((lt_div_iff₀ hc).mp hn).le⟩,
    c⁻¹ • fd d (actual s u x) (actual s u y),
    (((hr.1 _ hx.mem).2.sub (hr.1 _ hy.mem).2).smul _).smul _,
    (hr.2 d ⟨hd, tick_le n⟩ _ hx.mem _ hy.mem hxy).smul _, ?_⟩
  rw [mul_smul, smul_inv_smul₀ hc.ne', fd_mul _ _ hd, mul_smul]
  change T _ (actual s u y + _) = g
  rw [add_sub_cancel]
  exact h.residual hη hg

end

/-! ## Continuity -/

/-- Reduction in vacuum. -/
theorem vacuum_eq {n k : ℕ} {a : Anchor} {c : Cell} (hc : Entry n k true a c) :
    T a.ref c = 0 ↔ E c.g = cap a.ref c ∧ C c.g = c.a := by
  rw [hc.T_zero, Prod.ext_iff, Prod.ext_iff]
  have hg : G c = 0 := (bright_vac (hc.allowed.2.noGas rfl)).2
  change (E c.g - G c - cap a.ref c = 0 ∧ C c.g - c.a = 0 ∧ _ = 0) ↔ _
  rw [hg, sub_zero, sub_eq_zero, sub_eq_zero, and_iff_left hc.filled_aux]

theorem test_vacuum {n k : ℕ} {a : Anchor} {c : Cell} (hc : Entry n k true a c)
    (hp : Gear.Has k 10 (project a.ref c.S)) (he : Gear.Has k 10 (E c.g)) :
    T a.ref c = 0 ↔
      E c.g = project a.ref c.S - a.B (subD c.g a.g (E c.g)) ∧ C c.g = c.a := by
  refine (vacuum_eq hc).trans (and_congr ?_ Iff.rfl)
  constructor
  · intro h
    rw [h]
    exact (hc.shift_spec le_rfl (by price only [hc.order]) hp).2
  · exact fun h => (hc.shift_unique hp he h).symm

section
variable [Cut] [Trial] {η : ℝ} {s : Book}

/-- Compact graph argument for continuity on the disk. The vacuum part
of the fixed point condition becomes the gauge equation together with:
the Einstein tensor itself solves the defining equation of the cap. -/
theorem root_cont (d : Desk) (hη : Tiny η)
    (hl : ContinuousOn (fun v => lift s v.1 v.2) Broad)
    (hp : ContinuousOn (fun v => (prescribe η v.1 v.2.1).g) (floorSet η))
    (b : Band m (fun v => actual s v.1 v.2) (floorSet η))
    (stable : Stable (fun v => (actual s v.1 v.2).g) (floorSet η))
    (hs : ∀ u ∈ cube, Spins η s u) (hr : ∀ u ∈ cube, Responsive η s u) :
    ContinuousOn (root η s) cube := by
  -- Regularity of quantities in the cap equation:
  -- e=Einstein, v=command, p=divergence of command, y=divergence shift on e.
  have mu : MapsTo Prod.fst (floorSet η) cube := fun _ h => h.1
  have s₀ := d.metric.comp mu
  have bw := (d.data.fst.comp continuousOn_fst mu).lower (t := 10+1) roomy
  have e := stable.ein (s := 10+1) priced (b.fst.lower roomy)
  have g := b.fst.lower (t := 10+1) roomy
  have v := b.snd.snd.snd.lower (t := 10+1) roomy
  have p := s₀.divergence priced bw v
  have y := ((stable.divergence priced g e).sub
    (s₀.divergence priced bw e)).congr (fun _ _ => Red.D_sub)

  have hc := d.floor_small η
  have := hc.firstCountable
  have proj := (v.cont priced).sub (d.B_cont continuousOn_fst mu (p.chart priced))
  have rhs := proj.sub (d.B_cont continuousOn_fst mu (y.chart priced))
  -- Cut out the root graph by three continuous equations:
  -- prescription, e = rhs of cap equation, gauge.
  have closed := hc.compact.isClosed.isClosed_eq
    ((continuous_snd.snd.continuousOn.add (hl.mono hη.floor_subset)).prodMk
      ((e.cont priced).prodMk ((g.C priced).cont priced)))
    (hp.prodMk (rhs.prodMk (b.snd.snd.fst.cont roomy)))
  have shell := hc.compact.of_isClosed_subset closed (fun _ h => h.1)
  -- They characterize: step_iff + test_vacuum.
  refine cont_via_graph _ (fun S hS =>
    ((shell.inter_right (hS.preimage continuous_snd)).image continuous_fst).isClosed) ?_
  intro u hu x
  rw [← (hs u hu).root_iff hη, step_iff]
  simp only [mem_ofPred_eq, Prod.mk.injEq]
  refine (and_congr_right ?_).trans (and_congr (and_iff_right hu).symm Iff.rfl)
  intro hx
  have he := ((hr u hu).1 _ hx).1
  have m : (u, x) ∈ floorSet η := ⟨hu, hx⟩
  have hp := ((d.dock _ hu).B_spec priced priced (p.has _ m)).1
  exact and_congr Iff.rfl (test_vacuum he
    (((v.has _ m).lower priced).sub (hp.lower priced))
    ((e.has _ m).lower priced))

theorem rough {p : ℕ} (hp : fuel p + 50 ≤ baseReg)
    (hη : Tiny η) (hw : well < lip)
    (hs : ∀ u ∈ cube, Spins η s u) (hr : ∀ u ∈ cube, Responsive η s u)
    (hc : ContinuousOn (root η s) cube)
    (ha : Gear.ContinuousOn per (fuel p) (fun v => actual s v.1 v.2) (floorSet η))
    (hb : Gear.ContinuousOn per (fuel p) bg cube) :
    Solve.Rough p per well ((well+lip)/2) (disk η s) bg := by
  have maps : MapsTo (fun u => (u, root η s u)) cube (floorSet η) :=
    fun u hu => ⟨hu, ((hs u hu).fixed_step hη .zero).mem⟩
  refine ⟨hw, ?_, hb, ?_⟩
  · intro u hu
    have h := (ha _ (maps hu)).comp
      (((continuousOn_id.prodMk hc) u hu).tendsto_nhdsWithin maps)
    exact h
  intro u hu
  obtain ⟨he, ha⟩ := (hr u hu).1 _ (maps hu).2
  have htemp := he.base.choose_spec.temp
  have hle : p ≤ baseReg := by unfold fuel at hp; omega
  refine ⟨he.has.lower (by price only [hp]), htemp,
    ha, (hs u hu).residual hη .zero,
    he.dock.imp (fun _ h => h.lower hle), he.safe, fun f hf hc hp => ?_⟩
  exact (hs u hu).linear hη hw (hr u hu) ⟨hf, hc.has_top hp⟩

end

/-! ## Transfer of existence and contraction -/

variable [Cut] [Run] {η : ℝ} {s : ℋ Book} {u : ℋ (X 4)}
  {x : ℋ State} {d : ℋ ℝ}

theorem target_norm {f : ℋ Met} (hf : Ev (Target η f)) :
    F m 0 f (strict η) :=
  .of_bd (hf.mono fun h => h.2) .refl

namespace Ready

/-- Invariant top ball: reach it with strict slack by the linear solve. -/
theorem progress (hs : Ready η s) (hu : Here u) :
    Ev (∀ f, Target η f → ∀ x ∈ domain η u, ∃ w, Step η s u f x w) := by
  refine Ev.forall_imp.mpr fun f hf =>
    Ev.forall_imp.mpr fun x hx => ?_
  have h := hs.tune hu hx
  have ht : F m 0 (f - err s u x) (strict η) :=
    (target_norm hf).sub (h.duet.err_bound .atLeft)
  have sym : Ev ((f - err s u x).Symm) :=
    (hf.and h.err_symm).mono fun h => h.1.1.sub h.2
  obtain ⟨b, he, hb, hF, hX⟩ := h.solve sym ht
  have hy := hX.sub ((h.duet.lift_bound .atLeft).lower Level.top.lower priced) Level.top.hi
  have ha := hu.prescribe_allowed η (f := b)
    ((hb.and hF.hi.has).mono fun h => ⟨h.1, h.2.lower roomy⟩)
  evt [he, hb, ha, h.lift_symm, hF.budget.reach (.all cone_FBall) hs.tiny.gap,
    OnBudget.reach hy (.all (cone_XBall Level.top.hi)) hs.tiny.gap] with he hb ha hl h₁ h₂
  exact ⟨(b, (prescribe η u b).g - lift s u x), ⟨hb, ha.1.sub hl, h₁, h₂⟩,
    he, sub_add_cancel ..⟩

/-- Shrinking the distance of two states (Lipschitz norm). -/
theorem shrink (hs : Ready η s) (hu : Here u) (hd : Ev (0 < d ∧ d ≤ 1))
    {y w v : ℋ State} {f g : ℋ Met}
    (ht : Ev (Target η (fd d f g)))
    (hx : Ev (x ∈ domain η u)) (hy : Ev (y ∈ domain η u)) (hxy : Ev (Near u d x y))
    (hw : Ev (Step η s u f x w)) (hv : Ev (Step η s u g y v)) :
    Ev (Near u (d/2) w v) := by
  have h := hs.duet hu hd hx hy hxy

  -- The secant of the motion RHS still has strict gain.
  have rhs : F (m-1) 0
      (fd d (motion η s u x w.1) (motion η s u y v.1)) (cheap η) := by
    have hr := ((target_norm ht).lower Level.low.half Level.low.le).sub (h.err_bound .slope)
    refine (hr.mono hs.tiny.dom).congr ?_
    evt [hw, hv]
    rw [hw.solve, hv.solve]
    unfold fd
    rw [sub_sub_sub_comm f (err s u x), smul_sub _ (f-g)]
    rfl

  have bw : Ev (Ball u m w (cheap η)) := hw.mono fun h => h.mem
  have bv : Ev (Ball u m v (cheap η)) := hv.mono fun h => h.mem
  have top : F m 0 v.1 (cheap η) := .of_bd (bv.mono fun h => h.f) .refl
  have hr (k : Bool) : Ev (Solve.Has per m (ends v.1 w.1 k)) := by
    cases k
    · exact bv.mono fun h => h.has_f
    · exact bw.mono fun h => h.has_f
  -- Thus have control on the secant of solves at radius cheap (still strictly
  -- less than R).
  obtain ⟨hF, hX⟩ := h.prior hr top rhs
  have hx2 : HX (bg u) (m-1) (fd d w.2 v.2) (cheap η) := by
    have hl := ((h.lift_bound .slope).mono hs.tiny.dom).lower Level.low.lower priced
    refine (hX.sub hl Level.low.hi).congr ?_
    evt [hw, hv]
    change fd d (prescribe η u w.1).g (prescribe η u v.1).g -
      fd d (lift s u x) (lift s u y) = _
    rw [← hw.lift_eq, ← hv.lift_eq]
    unfold fd
    rw [add_sub_add_comm, smul_add, add_sub_cancel_right]
  evt [bw, bv, hF.budget.reach (.all cone_FBall) hs.tiny.slack,
    OnBudget.reach hx2 (.all (cone_XBall Level.low.hi)) hs.tiny.slack] with bw bv h₁ h₂
  have b : Ball u (m-1) (fd d w v) R :=
    ⟨(bw.f_sym.sub bv.f_sym).smul _, (bw.h_sym.sub bv.h_sym).smul _, h₁, h₂⟩
  unfold Near
  rw [fd_half]
  simpa only [abs_of_pos (show (0:ℝ) < 2 from two_pos)] using (cone_ball .low).smul 2 b

theorem spins (hs : Ready η s) (hu : Here u) :
    Ev (Spins η s u) := by
  have contr : Ev (∀ d, 0 < d → d ≤ 1 → ∀ f g, Target η (fd d f g) →
      ∀ x ∈ domain η u, ∀ y ∈ domain η u, Near u d x y →
      ∀ w v, Step η s u f x w → Step η s u g y v → Near u (d/2) w v) := by
    simp only [Ev.forall_iff, Ev.imp_iff]
    exact fun _ hd hd' _ _ ht _ hx _ hy hxy _ _ hw hv =>
      hs.shrink hu (hd.and hd') ht hx hy hxy hw hv
  evt [hu.floor_compact η, hu.ball_closed, hs.progress hu, contr] with hc hb hp contr
  exact ⟨hc, hb, hp, @contr⟩

theorem responsive (hs : Ready η s) (hu : Here u) :
    Ev (Responsive η s u) := by
  apply Ev.and
  · refine Ev.forall_imp.mpr fun x hx => ?_
    have h := hs.tune hu hx
    simpa only [floor_m] using h.entry.and h.allowed
  · simp only [Ev.forall_iff, Ev.imp_iff]
    intro d hd x hx y hy hxy
    have h := hs.duet hu hd hx hy hxy
    exact h.actual_bound.budget.reach (.all cone_gear) (by norm_num)

theorem realizes (hs : Ready η s) (hu : Here u) :
    Realizes u (disk η s u) (s u).shadow := by
  have h := hs.tune hu (x := root η s u)
    ((hs.spins hu).mono fun hg => (hg.fixed_step hs.tiny .zero).mem)
  refine ⟨?_, ⟨-η, neg_lt_zero.mpr hs.tiny.1, h.stress⟩, h.data.shadow.jet,
    ?_, ⟨-1000*η, by price only [hs.tiny.1], h.match_jet⟩⟩
  · evt [h.entry, hs.spins hu] with he hg
    exact ((vacuum_eq he).mp (hg.residual hs.tiny .zero)).1
  · intro k p x y b hx hy hb
    exact h.data.line p x y b hx (hy _ (by norm_num)) (hb _ (by norm_num))

end Ready

public theorem Ready.finish (hs : Ready η s) {p : ℕ} (hp : fuel p + 50 ≤ baseReg) :
    Ev (Solve.Rough p per well ((well+lip)/2) (disk η s) bg) ∧
      ∀ u : ℋ (X 4), Here u → Realizes u (disk η s u) (s u).shadow := by
  refine ⟨?_, fun _ hu => hs.realizes hu⟩
  have he : Ev (∀ u ∈ cube, Spins η s u) :=
    Ev.forall_imp.mpr fun _ => hs.spins
  have hd : Ev (∀ u ∈ cube, Responsive η s u) :=
    Ev.forall_imp.mpr fun _ => hs.responsive
  evt [desk, well_lt, he, hd, hs.lift_cont, prescribe_cont hs.tiny,
    hs.actual_band, hs.actual_stable] with d hw he hd hl hm b stable
  have hc := root_cont d hs.tiny hl hm b stable he hd
  exact rough hp hs.tiny hw he hd hc
    (b.lower (by price only [hp])).gear
    (d.data.fst.lower (by price only [hp])).gear

end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.Close
