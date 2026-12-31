module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.J.Soft.LampWorks.Flash
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ExteriorJSysRollCall
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseFixedPrice
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.EE.Algebra

/-!
# Beacon installation and current

Prepares the installation by small contraction (remainder estimate
`Dimming` to be supplied separately). Computes the nonvanishing
current of a key field against the installed metric.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.J.Soft.LampWorks

set_option autoImplicit false

@[expose] public section
noncomputable section
open scoped XPay

/-!
## Preparing to install a beacon
-/

section
open ZoomCalc
open scoped Matrix ComplexConjugate ZoomCalc.Tablet FastAdd
open Soft.Cauchy

variable [Zoom] [Request] [Design] [Forecast]
variable {s : Stage} {G M B : Rest} {xe : K} {η p : ℝ} {i : Beat} {f g : MF}

local notation "A" => pen s G

structure Bare (s : Stage) (G : Rest) : Prop where
  stage : s.Valid
  calm : Calm s G
  width : UniformZ (start s) G.g

section
variable (s)

/-- Vacuum region of the reference pilot. -/
abbrev apron := ball (s.fy (0.01*s.w) - shrink s)
abbrev radius := s.fy (0.31*s.w) - shrink s

/-- Final vacuum region. -/
abbrev zone := innerBall (radius s)

theorem apron_sub : apron s ⊆ innerBall (depth s) :=
  fun _ h => Price.high h (by xpay s.weight_pos [])

theorem zone_sub : zone s ⊆ apron s :=
  fun _ h => (High.price h).mono (by xpay s.weight_pos [])

abbrev budget := s.fy (s.v 236)
abbrev grade := budget s - s.fy 100

theorem tol_grade : 3 * tolerance s < grade s := by xpay s.weight_pos []

abbrev finalWidth := s.fy (0.5*s.b')

theorem filament_le_band : filament s ≤ s.bandN := by xpay s.weight_pos []

theorem push_pop (B : Rest) : pen s (B.pen s.α⁻¹) = B := by
  rw [pen, ← Rest.pen_mul, inv_mul_cancel₀ (alpha_pos s).ne', Rest.pen_one]

theorem pop_push (G : Rest) : (pen s G).pen s.α⁻¹ = G := by
  rw [pen, ← Rest.pen_mul, mul_inv_cancel₀ (alpha_pos s).ne', Rest.pen_one]

end

def clear (s : Stage) (M : Rest) :=
  ∀ X, X 2 ∈ zone s → M.Vacuum X

structure Setup (s : Stage) (G M : Rest) (xe : K) (η : ℝ) : Prop extends Bare s G where
  mediumM : Medium s M
  stillM : Still M.g
  lamM : M.lam = (pen s G).lam
  closeM : ClosePilot M (pen s G) (grade s)
  clearM : clear s M
  priceXe : Price (s.fy (0.32*s.w)) (s.α * xe)
  budget_le : budget s ≤ η

namespace Setup
variable (c : Setup s G M xe η)
include c

theorem inZone : xe ∈ zone s :=
  ((price_alpha_mul s).mp c.priceXe).high (by xpay s.weight_pos [])

theorem atEdge (v : clear s B) (X) (hx : X 2 ∈ disc (radius s) xe) : B.Vacuum X :=
  v X (sub_add_cancel (X 2) xe ▸ High.add hx c.inZone)

theorem inApron : xe ∈ apron s := zone_sub s c.inZone

end Setup

section
variable {m : Metric}

omit [Request] [Design] [Forecast] in
theorem pen_gauss (h : G.Gaussian) {a} (ha : a ≠ 0) : (G.pen a).Gaussian := by
  intro X j
  rw [Rest.pen_g, penF_apply, h]
  split
  · subst j
    change (a*a/a^2) * 1 = 1
    rw [←pow_two, div_self (pow_ne_zero _ ha), mul_one]
  · rw [smul_zero]

theorem young_pen (h : UniformZ (start s) m) :
    Young s (penF s.α m) where
  lifts := ((show Reg m from ⟨_, h⟩).penF _).lifts
  tube t :=
    (tube_one_of_disc (fun X _ => h.hol X) le_rfl (by xpay s.weight_pos []) le_rfl).penF
      (exactPrice_alpha s).price (by xpay s.weight_pos []) (by xpay s.weight_pos [])
      (.inl (by xpay s.weight_pos []))

theorem quick_still (s : Stage) (h : Still m) : Quick s m :=
  fun X y u k hk _ => h X y u k hk

namespace Bare
variable (c : Bare s G)
include c

theorem thin : Thin s G (filament s) :=
  ⟨c.width.mono' (by xpay s.weight_pos []),
    plane_valid_mono c.stage.frame.plane (by xpay s.weight_pos [])⟩

theorem range (h : Peek s i) : Range s G (filament s) (roundness s) i :=
  ⟨c.stage, c.calm, c.thin, h.tick, filament_le_band s, by xpay s.weight_pos [],
    (h.lab c.stage).1, (h.lab c.stage).2⟩

variable [ProfileTheory]

theorem good : Good A := good_pen c.calm

theorem medium : Medium s A where
  young := young_pen c.width
  quick := quick_still s c.good.valid.still
  reversible := c.calm.reversible.pen _
  gaussian := c.good.gaussian
  live := c.good.valid.live
  price := (price_pen c.calm).mono (by xpay s.weight_pos [])
  lam := (lam_pen c.calm).mono (neg_nonpos.mpr (tol_nonneg s))

theorem vacuum (X) (hx : X 2 ∈ apron s) : (A).Vacuum X :=
  (c.calm.timber.valid.fieldLive.pen_vacuum (alpha_pos s).ne' _).mpr
    (c.calm.vacuum_gap (mem_gap.mpr hx))

end Bare

variable [ProfileTheory]

theorem prepare (c : Bare s G)
    (hm : Still m) (t : Through s G (start s) m)
    (delta : Price (budget s) (m - G.g))
    (e : Price (s.fy (0.32*s.w)) (s.α * xe)) (eta : budget s ≤ η) :
    Setup s G (pen s (replace G m)) xe η := by
  let M := pen s (replace G m)
  have d : ClosePilot M A (grade s) := by
    refine ⟨fun X => ?_, (sub_self (A).lam).symm ▸ Price.zero⟩
    change Price _ ((penF s.α m - penF s.α G.g) X)
    rw [← penF_sub]
    exact (shrink_F (shrink_pos s).le (exactPrice_alpha s) (delta _)).mono
      (by xpay s.weight_pos [])
  have still : Still M.g := hm.penF _
  have v : Medium s M :=
    c.medium.nearby d (tol_grade s) (young_pen t.uniform) (quick_still _ still)
      (t.reversible.pen _) (pen_gauss t.gaussian (alpha_pos s).ne') (t.sym.penF _)
  refine ⟨c, v, still, rfl, d, ?_, e, eta⟩
  have vl := v.live.fieldLive.pen (inv_ne_zero (alpha_pos s).ne')
  dsimp [M] at vl
  rw [pop_push] at vl
  intro X hx
  exact (vl.fieldLive.pen_vacuum (alpha_pos s).ne' _).mpr
    (t.vacuum _ (Reset.high_dil hx))

end

abbrev pop (s : Stage) (B : Rest) := (B.pen s.α⁻¹).g

theorem replace_pop (e : B.lam = (A).lam) :
    replace G (pop s B) = B.pen s.α⁻¹ := by
  refine Rest.ext ?_ rfl
  change G.lam = s.α⁻¹^2 * B.lam
  rw [e]
  exact congrArg Rest.lam (pop_push s G).symm

theorem pen_pop (e : B.lam = (A).lam) : pen s (replace G (pop s B)) = B := by
  rw [replace_pop e, push_pop]

namespace Medium
variable (v : Medium s B)
include v

theorem uniform_pop : UniformZ (finalWidth s) (pop s B) where
  lifts := (v.young.reg.penF _).lifts
  hol X :=
    have q : Tube 1 (finalWidth s) (filament s) (X 2) (finalWidth s) (pop s B) :=
      (v.young.tube _).penF (exactPrice_alpha s).inv.price
        (by xpay s.weight_pos []) (by xpay s.weight_pos []) (.inr v.quick.axial)
    q.hol_disc_one le_rfl (by xpay s.weight_pos []) le_rfl (mem_disc_self ..)

theorem lattice_pop (X y u k) (h : IntK k)
    (q : IntK (s.fast * (s.ct * y / (2 * K.pi) + s.τ * k))) :
    pop s B (X + shift4 y u k) = pop s B X := by
  have e : dial s * (s.α⁻¹ * y) / (2*K.pi) + wheel s * k =
      s.fast * (s.ct * y / (2 * K.pi) + s.τ * k) := by
    unfold dial wheel
    rw [mul_left_comm, mul_assoc s.α, ← mul_assoc s.α⁻¹, inv_mul_cancel₀ (alpha_pos s).ne']
    ring
  refine Matrix.ext fun i j => ?_
  unfold pop
  rw [Rest.pen_g, penF_apply, penF_apply, dil_add, dil_shift4, v.quick _ _ _ _ h (e.symm ▸ q)]

theorem through_pop [ProfileTheory] (vac : clear s B) (e : B.lam = (A).lam) :
    Through s G (finalWidth s) (pop s B) where
  uniform := v.uniform_pop
  sym := v.live.sym.penF _
  reversible := by rw [replace_pop e]; exact v.reversible.pen _
  gaussian := by rw [replace_pop e]; exact pen_gauss v.gaussian (inv_ne_zero (alpha_pos s).ne')
  vacuum X hx := by
    rw [replace_pop e, v.live.fieldLive.pen_vacuum (inv_ne_zero (alpha_pos s).ne')]
    exact vac _ (Reset.high_inv hx)

end Medium

theorem price_pop [ProfileTheory] (v : Medium s B) (m : Medium s M)
    (pM : Price p (B.g - M.g)) :
    Price (p - 2*shrink s) (pop s B - pop s M) := by
  apply price_gc_iff.mp
  rw [v.live.fieldLive.pen_gc, m.live.fieldLive.pen_gc, ←penF_sub]
  exact fun _ => Reset.pulled_price (price_gc_iff.mpr pM _)

/-! ### Seed fields

We use one canonical pair of radiative slots in a single fast frequency.
-/

def index (pol : Bool) : Mark := (0, 1, pol)
def slot (pol : Bool) : Ribbon := Pi.single (index pol) 1

theorem unpinned (pol : Bool) : ¬ Pin s i (index pol) := by
  cases pol <;> simp [Pin, index, Mark.pair, Mark.pol]

theorem sight_eval {a} (h : ¬ Pin s i a.flip) (u : Ribbon) :
    sight s i u a = u a := by
  classical
  rw [sight_mask,mask,ite_eq_left h]

theorem sighted (pol) : sight s i (slot pol) = slot pol := by
  classical
  rw [sight_mask]
  funext a
  unfold mask
  by_cases h : a = index pol
  · subst a
    exact ite_eq_left (unpinned (s := s) (i := i) (!pol))
  · rw [slot, Pi.single_eq_of_ne h, ite_self]

omit [Request] [Design] [Forecast] in
theorem flag (pol) :
    Price 0 (slot pol) ∧ (∀ w, Pad w (slot pol)) ∧
    conjR (slot pol) = slot pol ∧ revR (slot pol) = slot pol := by
  have hv : (index pol).key.val = 0 := rfl
  refine ⟨fun a => ?_, fun _ => pad_single (hv.symm ▸ Price.zero) _, ?_, ?_⟩
  · rw [slot, Pi.single_apply]
    split
    · exact .one
    exact .zero
  · funext a
    rw [conjR,slot,Pi.single_apply]
    split <;> simp
  funext a
  rw [revR, slot]
  by_cases e : a = index pol
  · rw [e, hv, ite_eq_right (lt_irrefl _)]
  rw [Pi.single_eq_of_ne e, neg_zero, ite_self]

theorem omega_one [RoundKit] [GenericTheory] {u v : Ribbon}
    (hu : Padded u) (hv : Padded v)
    (su : sight s (-i) u = slot false) (sv : sight s i v = slot true) :
    omega u v = 1 := by
  have eu : u (index false) = 1 := by
    rw [← sight_eval (s := s) (i := -i) (a := index false) (unpinned true) u,
      su, slot, Pi.single_eq_same]
  have ev : v (index true) = 1 := by
    rw [← sight_eval (s := s) (i := i) (a := index true) (unpinned false) v,
      sv, slot, Pi.single_eq_same]
  have van (a : Mark) (ha : a ≠ index false) : u a * spin v a = 0 := by
    by_cases p : Pin s (-i) a.flip
    · rw [pin_neg] at p
      have ne : a.flip ≠ index true :=
        fun e => ha (a.flip_flip.symm.trans (congrArg Mark.flip e))
      rw [spin, ← sight_eval p.not_flip v, sv, slot, Pi.single_eq_of_ne ne, neg_zero, ite_self, mul_zero]
    rw [← sight_eval p u, su, slot, Pi.single_eq_of_ne ha, zero_mul]
  obtain ⟨z,hz⟩ := exists_cover 0
  have h : index false ∈ Mark.box z := hz 0 Price.zero
  rw [omega, hu.dot_eq hv.spin (z := z) (fun a ha => van _ (by rintro rfl; contradiction))]
  rw [tabInt_single ⟨_, h⟩]
  · change u (index false) * v (index true) = 1
    rw [eu,ev,mul_one]
  · exact fun a ha => van a (fun e => ha (Subtype.ext e))

abbrev drill (s : Stage) (G : Rest) :=
  seat s G (filament s) (roundness s)

abbrev fare (s : Stage) := s.fy 10

def seed (s : Stage) (G : Rest) (i : Beat) (pol : Bool) :=
  drill s G i 0 (slot pol)

/-- The outgoing, returning and combined waves; also a test wave `key` in
quadrature slot for flux. -/
abbrev ray (s : Stage) (G : Rest) := seed s G spark true
abbrev echo (s : Stage) (G : Rest) := seed s G (-spark) true
abbrev key (s : Stage) (G : Rest) := seed s G (-spark) false

def beacon (s : Stage) (G : Rest) := ray s G + echo s G

structure Beam (s : Stage) (G : Rest) (f : MF) : Prop extends Young s f where
  quick : Quick s f
  normal : NormalF f
  price : Price (-fare s) f
  jacobi (X) : X 2 ∈ apron s → (pen s G).L f X = 0

structure Seed (s : Stage) (G : Rest) (i : Beat) (pol : Bool) : Prop
    extends Beam s G (seed s G i pol) where
  flo : Flo (lab s i) (seed s G i pol)
  trace : sight s i (mid s G i (seed s G i pol)) = slot pol
  rev : revF (seed s G i pol) = seed s G (-i) pol
  conjugate : bar (seed s G i pol) = seed s G (-i) pol

namespace Bare

variable [ProfileTheory] [ArcTheory] [TransferTheory] [FilterTheory]
  [IntegrationTheory] [GenericTheory] [ElemTheory] [Surface] [Kick]
variable (c : Bare s G)
include c

theorem seed_spec (h : Snug s i) (pol) : Seed s G i pol := by
  have r : Ticket s G (filament s) (roundness s) i 0 (slot pol) :=
    ⟨c.range (h.peek c.stage),.zero,fun _ => revF_zero, (flag pol).2.1 _, sighted pol, h.1⟩
  have q := r.roundIn.profile
  refine
    { toYoung := young_shell c.stage h q.reg.lifts q.flo r.roundIn.shell
      quick := quick_flo h.1 q.flo
      normal := r.roundIn.normal
      price := (r.price .zero (flag pol).1).mono (by simp [fare])
      jacobi := r.jacobi (slab_ball _) c.vacuum (apron_sub s)
      flo := q.flo
      trace := r.trace
      rev := ?_
      conjugate := ?_ }
  · have e := r.rev
    rw [revF_zero, (flag pol).2.2.2] at e
    exact e.symm
  have e := r.conjugate
  rw [bar_zero,(flag pol).2.2.1] at e
  exact e.symm

theorem outgoing : Seed s G spark true :=
  c.seed_spec (Snug.spark c.stage) _

theorem returning : Seed s G (-spark) true :=
  c.seed_spec (Snug.spark c.stage).neg _

theorem testing : Seed s G (-spark) false :=
  c.seed_spec (Snug.spark c.stage).neg _

theorem beam : Beam s G (beacon s G) where
  toYoung := c.outgoing.toYoung.add c.returning.toYoung
  quick := c.outgoing.quick.add c.returning.quick
  normal := c.outgoing.normal.add c.returning.normal
  price := c.outgoing.price.add c.returning.price
  jacobi X hx := by
    rw [beacon, c.good.valid.fieldLive.L_add c.outgoing.reg c.returning.reg,
      Pi.add_apply, c.outgoing.jacobi _ hx, c.returning.jacobi _ hx, zero_add]

theorem glow : Glow s (beacon s G) where
  toYoung := c.beam.toYoung
  quick := c.beam.quick
  sym := c.beam.normal.sym
  reality := by
    rw [beacon, ray, echo, bar_add, c.outgoing.conjugate, c.returning.conjugate, neg_neg, add_comm]
  reversible := by
    rw [beacon, ray, echo, revF_add, c.outgoing.rev, c.returning.rev, neg_neg, add_comm]

variable [Edge]

theorem padded (h : Snug s i) (pol) : Padded (mid s G i (seed s G i pol)) :=
  ⟨_, (track_pilot c.calm).pad (filament_nonneg s) c.medium.young.uniform
    (c.seed_spec h pol).uniform (c.seed_spec h pol).flo
    ((h.peek c.stage).lab c.stage).1.2⟩

theorem one [RoundKit] {x} (hx : x ∈ apron s) :
    mean (fun u => flux A (key s G) (ray s G) (section4 x u)) = 1 := by
  have a := c.testing
  have b := c.outgoing
  have e : -lab s (-spark) = lab s spark := by rw [lab_neg, neg_neg]
  have q := Surface.flux c.good.valid c.good.gaussian a.reg b.reg a.normal.sym b.normal.sym
    a.flo (e.symm ▸ b.flo)
  rw [q.mean_flux, q.constant_on (slab_ball _) a.jacobi b.jacobi _ hx, trackFlux, e]
  have t := Snug.spark c.stage
  exact omega_one (c.padded t.neg _) (c.padded t _) a.trace b.trace

end Bare

/-! ### The flux detected by the test wave -/

abbrev torque (s : Stage) (x) (G : Rest) (f g) :=
  meanFast (dial s) x (flux G f g)

section

variable {x a : K} {u v : K4 → KC}

omit [Request] [Design] [Forecast] in
theorem meanFast_sub : meanFast a x (u-v) = meanFast a x u - meanFast a x v := by
  simp only [meanFast, Pi.sub_apply, mean_sub]

omit [Request] [Design] [Forecast] in
theorem meanFast_add : meanFast a x (u+v) = meanFast a x u + meanFast a x v := by
  simp only [meanFast, Pi.add_apply, mean_add]

omit [Request] [Design] [Forecast] in
theorem meanFast_mul (c : KC) :
    meanFast a x (c • u) = c * meanFast a x u := by
  simp only [meanFast, Pi.smul_apply, smul_eq_mul, mean_cmul]

variable [FourierTheory]

theorem meanFast_flo (hs : s.Valid) (hu : Flo (lab s i) u) (hi : i.2 = 0) :
    meanFast (dial s) x u =
      if 0 = i then mean (fun y => u (section4 x y)) else 0 := by
  rw [mean_dc s x u (j := 0) rfl, flash_flo hs hi hu]
  split
  · rfl
  exact mean_const _

variable [GenericTheory] [IntegrationTheory]

theorem price_meanFast (hs : s.Valid) (hu : Lifts u) (pu : Price p u) :
    Price p (meanFast (dial s) x u) := by
  rw [mean_dc s x u (j := 0) rfl]
  exact price_mean ((liftsOn_section (.const x) .id).post (flash_lifts s 0 0 hu))
    (fun _ => price_flash hs 0 0 hu pu _)

end

omit [Request] [Design] [Forecast] in
theorem lifts_pair (hf : Lifts f) (hg : Lifts g) :
    Lifts (fun X => EE.pair (f X) (g X)) :=
  LiftsOn.sum fun _ _ => LiftsOn.sum fun _ _ =>
    (hf.entry _ _).mul (hg.entry _ _)

namespace Medium
variable [Surface]
variable (m : Medium s G)
include m

theorem momentum : Momentum G := Surface.momentum m.face

theorem lifts_flux (hf : Reg f) (hg : Reg g) : Lifts (flux G f g) :=
  (lifts_pair (m.momentum.reg hg).lifts hf.lifts).sub
    (lifts_pair (m.momentum.reg hf).lifts hg.lifts)

theorem flo_flux {j} (st : Still G.g) (hf : Reg f) (hg : Reg g)
    (ff : Flo (lab s i) f) (fg : Flo (lab s j) g) :
    Flo (lab s (i+j)) (flux G f g) := by
  intro X y u k hk
  rw [flux, m.momentum.flo st hf ff _ _ _ _ hk, m.momentum.flo st hg fg _ _ _ _ hk,
    ff _ _ _ _ hk, fg _ _ _ _ hk, lab_add, ph_add, smul_eq_mul]
  simp only [EE.smul_pair, EE.pair_smul, flux]
  ring

theorem torque_add {h} (x f) (hg : Reg g) (hh : Reg h) :
    torque s x G f (g+h) = torque s x G f g + torque s x G f h := by
  unfold torque
  rw [← meanFast_add]
  congr 1
  funext X
  simp only [flux, Pi.add_apply, m.momentum.add hg hh, EE.add_pair, EE.pair_add]
  ring

theorem torque_smul (x f) (hg : Reg g) (c : KC) :
    torque s x G f (c • g) = c * torque s x G f g := by
  unfold torque
  rw [← meanFast_mul]
  congr 1
  funext X
  rw [flux, m.momentum.smul c hg, Pi.smul_apply, Pi.smul_apply, EE.smul_pair, EE.pair_smul,
    ← mul_sub]
  rfl

variable {q : ℝ}

theorem price_mom (hf : Young s f) (pf : Price p f) :
    Price (p - 100*tolerance s) (dmom G f) :=
  fun X => (m.momentum.price hf.reg (tol_nonneg s) (m.marked (X 2))
    (fun Y _ => (hf.uniform.mono' (filament_le s)).hol Y)
    (fun Y _ => pf Y)).1 X (mem_disc_self ..)

theorem lip_mom (n : Medium s B) {d} (cl : ClosePilot G B d)
    (hf : Young s f) (pf : Price p f) :
    Price (p + d - 100*tolerance s) (dmom G f - dmom B f) :=
  fun X => (m.momentum.lip hf.reg (tol_nonneg s) (m.marked (X 2))
    (fun Y _ => (hf.uniform.mono' (filament_le s)).hol Y)
    (fun Y _ => pf Y) n.face (n.marked _) (fun Y _ => cl.1 Y)).1 X (mem_disc_self ..)

variable [GenericTheory] [IntegrationTheory] [FourierTheory]

theorem price_torque (hs : s.Valid) (hf : Young s f) (hg : Young s g)
    (pf : Price p f) (pg : Price q g) (x) :
    Price (p + q - 100*tolerance s) (torque s x G f g) :=
  price_meanFast hs (m.lifts_flux hf.reg hg.reg) fun X =>
    ((price_pair (m.price_mom hg pg X) (pf X)).mono (by linarith)).sub
      ((price_pair (m.price_mom hf pf X) (pg X)).mono (by linarith))

theorem lip_torque (hs : s.Valid) (n : Medium s B) {d} (cl : ClosePilot G B d)
    (hf : Young s f) (hg : Young s g) (pf : Price p f) (pg : Price q g) (x) :
    Price (p + q + d - 100*tolerance s) (torque s x G f g - torque s x B f g) := by
  unfold torque
  rw [← meanFast_sub]
  refine price_meanFast hs ((m.lifts_flux hf.reg hg.reg).sub (n.lifts_flux hf.reg hg.reg))
    fun X => ?_
  rw [Pi.sub_apply,flux,flux,sub_sub_sub_comm,← EE.sub_pair, ← EE.sub_pair]
  exact ((price_pair (m.lip_mom n cl hg pg X) (pf X)).mono (by linarith)).sub
    ((price_pair (m.lip_mom n cl hf pf X) (pg X)).mono (by linarith))

end Medium

section
variable [ProfileTheory] [ArcTheory] [TransferTheory] [FilterTheory]
  [IntegrationTheory] [GenericTheory] [ElemTheory] [Surface] [Kick]
variable [FourierTheory] [RoundKit] [Edge]

theorem Bare.response (c : Bare s G) {x} (hx : x ∈ apron s) :
    torque s x A (key s G) (Cal.D 0 (beacon s G)) = KC.I * dial s := by
  have f := c.outgoing
  have g := c.returning
  have k := c.testing
  have q {j u} (r : Reg u) (h : Flo (lab s j) u) (hj : (-spark+j).2 = 0) :
      torque s x A (key s G) (Cal.D 0 u) =
        KC.I * (lab s j).b *
          (if 0 = -spark + j then
            mean (fun y => flux A (key s G) u (section4 x y)) else 0) := by
    have e : Cal.D 0 u = (KC.I * (lab s j).b) • u := funext h.D_Y
    rw [e, c.medium.torque_smul _ _ r]
    exact congrArg _ (meanFast_flo c.stage
      (c.medium.flo_flux c.good.valid.still k.reg r k.flo h) hj)
  have t : (-spark).2 = 0 := neg_zero
  have ne : 0 ≠ -spark + -spark := by
    intro e
    have d := congrArg (fun i : Beat => i.1.val) e
    change (0 : K) = -1 + -1 at d
    norm_num at d
  rw [beacon,D_add f.reg g.reg,c.medium.torque_add _ _ (f.reg.D _) (g.reg.D _),
    q f.reg f.flo (by rw [neg_add_cancel]; rfl),
    q g.reg g.flo (by rw [Prod.snd_add,t,add_zero]), ite_eq_right ne,mul_zero,add_zero,
    neg_add_cancel, ite_eq_left rfl,c.one hx,mul_one,spark_lab]

end

/-- Metric at the beacon. The fields `clearB` and `leading` are exact
vacuum on the prescribed zone and closeness after the first Picard step. -/
structure Lit (s : Stage) (G M B : Rest) (xe : K) (η : ℝ) : Prop extends Setup s G M xe η where
  mediumB : Medium s B
  lamB : B.lam = (pen s G).lam
  pert : Price (η - fare s) (B.gc - M.gc)
  clearB : clear s B
  leading : Price (η + toll s) (B.gc - M.gc - mon η • beacon s G)

theorem Setup.bridge (c : Setup s G M xe η) (d : ClosePilot B M (η - fare s)) :
    ClosePilot B A (grade s) := by
  have ge : grade s ≤ η - fare s :=
    le_trans (by xpay s.weight_pos []) (sub_le_sub_right c.budget_le (fare s))
  constructor
  · simpa only [sub_add_sub_cancel] using (d.1.mono ge).add c.closeM.1
  · simpa only [sub_add_sub_cancel] using (d.2.mono ge).add c.closeM.2

def current (s : Stage) (G B : Rest) (xe) :=
  meanFast (dial s) xe fun X => row B (key s G) X 0

section
variable [ArcTheory] [TransferTheory] [FilterTheory]

theorem Young.D (hf : Young s f) (i) : Young s (Cal.D i f) where
  lifts := (hf.reg.D _).lifts
  tube t := (hf.tube t).D (Grid.one (filament_nonneg s)) i

omit [TransferTheory] [FilterTheory] in
theorem Young.priceD (hf : Young s f) (pf : Price p f) (i) :
    Price (p-filament s) (Cal.D i f) :=
  fun X => price_D_disc (hf.uniform.hol X) (fun Y _ => pf Y) i (mem_disc_self ..)

end

namespace Lit

variable (c : Lit s G M B xe η)
include c

theorem closeBM : ClosePilot B M (η - fare s) :=
  ⟨price_gc_iff.mp c.pert, by rw [c.lamB,c.lamM,sub_self]; exact .zero⟩

theorem closeB : ClosePilot B A (grade s) := c.bridge c.closeBM

theorem pop_price [ProfileTheory] :
    Price (η - toll s) (pop s B - pop s M) :=
  (price_pop c.mediumB c.mediumM c.closeBM.1).mono (by
    rw [sub_sub]
    exact sub_le_sub_left (by xpay s.weight_pos []) _)

variable [ProfileTheory] [ArcTheory] [TransferTheory] [FilterTheory]
  [IntegrationTheory] [GenericTheory] [ElemTheory] [Surface] [Kick]
variable [FourierTheory] [RoundKit] [Edge]

theorem exact_first :
    ExactPrice (value s) (torque s xe B (key s G) (Cal.D 0 (beacon s G))) := by
  have exact := ExactPrice.I.mul (exact_value c.stage).ofK
  rw [zero_add,← c.response c.inApron] at exact
  have q := c.mediumB.lip_torque c.stage c.medium c.closeB
    c.testing.toYoung (c.beam.D 0) c.testing.price (c.beam.priceD c.beam.price _) xe
  simpa only [add_sub_cancel] using
    exact.add (q.high (lt_of_le_of_lt (value_le c.stage) (by xpay s.weight_pos [])))

theorem exact_current :
    ExactPrice (η + value s) (current s G B xe) := by
  let a := (mon η : KC)
  let D := Cal.D 0 (beacon s G)
  let r := B.gc - M.gc - mon η • beacon s G
  have h := c.beam.toYoung
  have y : Young s r := (c.mediumB.gc.sub c.mediumM.gc).sub (h.smul _)
  have st : Still M.gc := by
    intro X y₀ u k hk
    rw [Rest.gc,Rest.gc,c.stillM _ _ _ _ hk]
  have dM : Cal.D 0 M.gc = 0 := by
    funext X
    rw [st.flo.D_Y X]
    change (KC.I * (0 : K)) • _ = 0
    simp
  have dB : Cal.D 0 B.gc = Cal.D 0 r + a • D := by
    have e : a • beacon s G = mon η • beacon s G :=
      IsScalarTower.algebraMap_smul KC _ _
    unfold r
    rw [← e,D_sub (c.mediumB.gc.sub c.mediumM.gc).reg (h.csmul _).reg,
      D_sub c.mediumB.gc.reg c.mediumM.gc.reg,dM,sub_zero,D_smul h.reg,sub_add_cancel]
  have e : current s G B xe = torque s xe B (key s G) (Cal.D 0 B.gc) :=
    (Surface.fast c.mediumB.face).torque (dial_ne c.stage) c.mediumB.quick.gc
      c.testing.reg c.testing.normal.sym c.testing.quick (c.atEdge c.clearB)
  have q := c.mediumB.price_torque c.stage c.testing.toYoung (y.D 0)
    c.testing.price (y.priceD c.leading _) xe
  have rp := (h.D 0).reg
  rw [e,dB,c.mediumB.torque_add _ _ (y.D 0).reg (rp.const_smul _),
    c.mediumB.torque_smul _ _ rp]
  rw [add_comm (torque ..)]
  apply ((ExactPrice.mon η).ofK.mul c.exact_first).add
  apply q.high
  apply lt_of_le_of_lt (add_le_add_right (value_le c.stage) η)
  have : shrink s + coast s < -fare s + (toll s - filament s) - 100 * tolerance s := by
    xpay s.weight_pos []
  linarith

end Lit

/-! ### The clipped key for a covering gap -/

def clip (s : Stage) (G : Rest) (d' : ℝ) : MF :=
  fun X => bow (s.fy d' - shrink s) (X 2) • key s G X

structure Margin (s : Stage) (xe : K) (d d' : ℝ) : Prop extends Ease s d d' where
  edge : Price (s.fy d) (s.α * xe)

namespace Margin

variable {d d' : ℝ}
local notation "z" => (s.fy d' - shrink s)

variable (e : Margin s xe d d')
include e

theorem floor : 0 ≤ d' :=
  le_trans (by xpay []) e.outer

theorem contains {X} (hx : X 2 = xe) : X ∈ gap s d := by subst xe; exact e.edge

theorem fits {X} (hx : X ∈ gap s d) : X 2 ∈ apron s :=
  mem_gap.mp (gap_anti ((le_trans (by xpay []) e.outer).trans e.widen.le) hx)

theorem clip_L (B : Rest) {X} (hx : X ∈ gap s d) :
    B.L (clip s G d') X = B.L (key s G) X := by
  have p : High z (X 2) :=
    (mem_gap.mp hx).high (sub_lt_sub_right ((fy_strict s) e.widen) _)
  apply L_congr
  filter_upwards [disc_mem_nhdsZ z] with Y hy
  have h : High z (Y 2) := sub_add_cancel (Y 2) (X 2) ▸ High.add ((mem_disc.mp hy).apply 2) p
  rw [clip,bow_one h, one_smul]

theorem clip_row (B : Rest) {X} (hx : X 2 = xe) :
    row B (clip s G d') X = row B (key s G) X := by
  funext j
  rw [row,row,e.clip_L B (e.contains hx)]

variable [ProfileTheory] [ArcTheory] [TransferTheory] [FilterTheory]
  [IntegrationTheory] [GenericTheory] [ElemTheory] [Surface] [Kick]

omit e in
theorem clip_price (b : Bare s G) : Price (-fare s) (clip s G d') :=
  fun X => ((price_bow _ _).smul (b.testing.price X)).mono (by simp)

theorem rung (b : Bare s G) : Climb s G xe d d' (-spark) 0 (clip s G d') := by
  have k := b.testing
  have support (X) (hx : clip s G d' X ≠ 0) : Price z (X 2) :=
    bow_support (fun h => hx (by rw [clip,h,zero_smul]))
  have vac {X} (hx : X ∈ gap s d) : (A).L (clip s G d') X = 0 := by
    rw [e.clip_L _ hx]
    exact k.jacobi _ (e.fits hx)
  refine
    { profile := ⟨?_, ⟨_, support⟩, ?_⟩
      shell := ?_
      support := fun X hx => mem_gap.mpr (support X hx)
      normal := k.normal.smul _
      surface := ?_
      tune := ?_ }
  · have w := uniform_bow z
    have u : UniformZ z (fun X : K4 => bow z (X 2)) :=
      ⟨((LiftsOn.id.apply _).post w.lifts), fun _ =>
        (w.hol _).comp (Hol.id.apply _) (fun _ hy => (mem_disc.mp hy).apply _)⟩
    exact Reg.smul ⟨_, u⟩ k.reg
  · intro X y u j hj
    rw [clip,clip,key,k.flo _ _ _ _ hj]
    have : (X + shift4 y u j) 2 = X 2 := add_zero _
    rw [this,smul_comm]
  · have dN : s.fy d' ≤ s.bandN :=
      ((fy_strict s).monotone (e.widen.le.trans e.inner)).trans (by xpay s.weight_pos [])
    have h := (uniform_bow z).mono' (sub_le_sub_right dN (shrink s))
    have r : EvenShell s (key s G) :=
      k.shell.mono (filament_le_band s) (by xpay s.weight_pos [])
    intro x u
    exact ((h.hol x).comp Hol.id.fst (fun _ hy => hy.1)).smul (r x u)
  · intro X hx
    refine Matrix.ext fun i j => ?_
    simp only [surface,keepOff,Matrix.of_apply,vac hx, Matrix.zero_apply, ite_self]
  · funext u j
    rw [tuneRow,row,vac (e.contains (X := section4 xe u) rfl),zero_mul, Matrix.zero_apply,mul_zero]
    rfl

end Margin
end

/-!
## Bright linear right inverse
-/

open ZoomCalc
open scoped Matrix ComplexConjugate ZoomCalc.Tablet FastAdd
open Soft.Cauchy

variable [Zoom] [Request] [Design] [Forecast]
variable {s : Stage} {G M B : Rest} {xe : K} {η p : ℝ} {i : Beat} {f g : MF}

local notation "A" => pen s G

open Classical in
/-- Using an internal cutoff on `i` that contains the projected
support, we always have a valid ticket, even to lift the family. -/
def clamp (s : Stage) (i : Beat) := if Peek s i then i else 0

abbrev prism (s : Stage) (i) (f : MF) := flash s 0 i f

def droplet (s : Stage) (G : Rest) (f) (i) :=
  drill s G (clamp s i) (prism s i f) 0

def bright (s : Stage) (G : Rest) (f : MF) : MF :=
  strikeChord s (droplet s G f)

theorem clamp_eq (e : Peek s i) : clamp s i = i := ite_eq_left e

theorem peek_clamp (s : Stage) (i) : Peek s (clamp s i) := by
  rw [clamp]
  split
  · assumption
  · exact .zero

theorem clamp_neg (s : Stage) (i) : clamp s (-i) = -clamp s i := by
  classical
  rw [clamp,clamp,Peek.neg_iff]
  split <;> simp

theorem clamp_lifts (s : Stage) : Lifts (clamp s) := by
  classical
  exact (peek_lifts s).if_then_else .id (.const _)

section
variable [GenericTheory] [IntegrationTheory] [FourierTheory]

namespace Bare
variable (c : Bare s G) (h : Glow s f)
include c h

omit c [GenericTheory] [IntegrationTheory] [FourierTheory] in
theorem prism_bar (i) : bar (prism s i f) = prism s (-i) f := by
  rw [prism,bar_flash,h.reality,neg_zero]

omit [GenericTheory] [IntegrationTheory] in
theorem prism_rev (i) : revF (prism s i f) = prism s (-i) f := by
  rw [prism,rev_flash _ c.stage (quick_iff.mp h.quick) h.lifts,h.reversible,neg_zero]

theorem ticket (i) :
    Ticket s G (filament s) (roundness s) (clamp s i) (prism s i f) 0 := by
  refine ⟨c.range (peek_clamp ..), ?_, ?_, .zero,sight_zero ..,(peek_clamp ..).1⟩
  · by_cases e : prism s i f = 0
    · rw [e]; exact .zero
    rw [clamp_eq ((h.snug c.stage e).peek c.stage)]
    have y := h.project 0 i
    exact ⟨y.reg, (quick_iff.mp h.quick).flo c.stage h.lifts _, sym_flash _ _ _ h.sym, y.shell⟩
  · intro q
    by_cases e : prism s i f = 0
    · rw [e,revF_zero]
    rw [clamp_eq ((h.snug c.stage e).peek c.stage)] at q
    rw [c.prism_rev h, q, neg_zero]

variable [ProfileTheory] [ArcTheory] [TransferTheory] [FilterTheory]
  [ElemTheory] [Surface] [Kick]

theorem young_drop (i) : Young s (droplet s G f i) := by
  have t := c.ticket h i
  unfold droplet
  by_cases e : prism s i f = 0
  · rw [e,drill,t.zero]
    exact .zero
  have q := h.snug c.stage e
  have g : Snug s (clamp s i) := by
    rw [clamp_eq (q.peek c.stage)]
    exact q
  have p := t.roundIn.profile
  exact young_shell c.stage g p.reg.lifts p.flo t.roundIn.shell

theorem quick_drop (i) : Quick s (droplet s G f i) :=
  quick_flo (peek_clamp ..).1 (c.ticket h i).roundIn.profile.flo

theorem normal_drop (i) : NormalF (droplet s G f i) :=
  (c.ticket h i).roundIn.normal

theorem bar_drop (i) : bar (droplet s G f i) = droplet s G f (-i) := by
  unfold droplet drill
  rw [← (c.ticket h i).conjugate,clamp_neg,prism_bar h,conjR_zero]

theorem rev_drop (i) : revF (droplet s G f i) = droplet s G f (-i) := by
  unfold droplet drill
  rw [← (c.ticket h i).rev,clamp_neg,c.prism_rev h,revR_zero]

theorem add_drop (k : Glow s g) (i) :
    droplet s G (f+g) i = droplet s G f i + droplet s G g i := by
  unfold droplet drill
  rw [← (c.ticket h i).add (c.ticket k i), zero_add]
  rw [prism, flash_add]

theorem price_drop (pf : Price p f) : Price (p - fare s) (droplet s G f) :=
  fun i => (c.ticket h i).price (price_flash c.stage _ _ h.lifts pf) .zero

theorem rows_drop (pf : Price p f) (U) : Rows (droplet s G f) U :=
  rows_seat ((clamp_lifts s).mono (Set.subset_univ _))
    (lifts_flash s (.const _) (.fst .id) ((LiftsOn.id.snd).post h.lifts) (.snd .id))
    (LiftsOn.const _)
    (fun i _ => c.ticket h i) (fun _ _ => price_flash c.stage _ _ h.lifts pf)
    (fun _ _ => .zero)

theorem bright_add (k : Glow s g) :
    bright s G (f+g) = bright s G f + bright s G g := by
  funext X
  unfold bright strikeChord
  simp only [c.add_drop h k,Pi.add_apply,integralZ_add]

theorem bright_sub (k : Glow s g) :
    bright s G (f-g) = bright s G f - bright s G g :=
  eq_sub_iff_add_eq.mpr (by rw [← c.bright_add (h.sub k) k, sub_add_cancel])

end Bare

section
variable {V W : Type} [AddCommGroup V] [Module K V] [Prices V] [Arcs V] [Cart V]
variable [Reps V W] [AddCommGroup W] [Module ℝ W] [RepsCart V W]

omit [IntegrationTheory] [FourierTheory] [Reps V W] [AddCommGroup W] [Module ℝ W]
    [RepsCart V W] in
theorem spot (s : Stage) (u : Beat → V) (i : Beat) (h : ∀ j, j ≠ i → u j = 0)
    (hi : u i ≠ 0 → i ∈ s.beats.set) :
    (∫ᶻ j, u j ∂s.beats) = u i := by
  by_cases e : u i = 0
  · rw [e]
    exact (integralZ_congr (show ∀ j ∈ s.beats.set, u j = (fun _ => 0) j from
      fun j _ => (eq_or_ne j i).elim (fun g => g ▸ e) (h j))).trans (integralZ_zero _)
  exact s.counts_beats.single (hi e) fun j _ => h j

variable [Module KC V] [IsScalarTower K KC V]

theorem Alert.combine {u : K4 → V} (a : Alert s i u) (hs : s.Valid) (h : Lifts u)
    (t : TickSupport s (fun j => flash s i j u)) (X) :
    (∫ᶻ j, flash s i j u X ∂s.beats) = u X :=
  congrFun (a.recover hs h s.beats (spot _) (fun j e => tick_mem (t j e))) X

end

section
omit [IntegrationTheory] [FourierTheory]
variable {u : Chord}

theorem bar_chord (h : Rows u s.beats.set) :
    bar (strikeChord s u) = strikeChord s (conjChord u) := by
  funext X; refine Matrix.ext fun i j => ?_
  unfold bar strikeChord
  rw [Matrix.map_apply, ← Stage.beats_neg (h.evalOn .id (.const X) (fun _ hx => hx))]
  rw [int_entry,int_entry,conj_integralZ]
  rfl

theorem rev_chord (h : Rows u s.beats.set) :
    revF (strikeChord s u) = strikeChord s (revChord u) := by
  funext X; refine Matrix.ext fun i j => ?_
  unfold revF strikeChord
  rw [Matrix.of_apply, ← Stage.beats_neg (h.evalOn .id (.const (rev X)) (fun _ hx => hx))]
  rw [int_entry,int_entry,← integralZ_smul]
  rfl

end

structure Brilliant (s : Stage) (G : Rest) (f : MF) : Prop where
  glow : Glow s (bright s G f)
  normal : NormalF (bright s G f)
  solves (X) : X 2 ∈ apron s →
    surface s G (bright s G f) X = keepOff 2 f X
  mid (X) : X 2 = 0 → (pen s G).L (bright s G f) X = f X

abbrev loss (s : Stage) := s.fy 12

namespace Bare

variable [ProfileTheory] [ArcTheory] [TransferTheory] [FilterTheory]
  [ElemTheory] [Surface] [Kick]
variable (c : Bare s G) (h : Glow s f) (pf : Price p f)
include c h pf

theorem brilliant : Brilliant s G f := by
  have row := c.rows_drop h pf s.beats.set
  have l := L_cast row (fun i _ => (c.young_drop h i).uniform) c.medium.live
  have n : NormalF (bright s G f) := normal_cast fun i _ => c.normal_drop h i
  have back : castLight s.beats (fun i => prism s i f) = f := funext <|
    (quick_iff.mp h.quick).combine c.stage h.lifts
      (fun _ ne => ((h.snug c.stage ne).peek c.stage).tick)
  have g : Glow s (bright s G f) := by
    refine
      { lifts := lifts_cast row
        tube := fun _ _ => hol_cast row fun i _ => (c.young_drop h i).tube _ _
        sym := n.sym
        quick := fun X y z k hk a =>
          integralZ_congr fun i _ => c.quick_drop h i X y z k hk a
        reality := ?_
        reversible := ?_ }
    · rw [bright,bar_chord row]
      exact congrArg _ (funext fun i => (c.bar_drop h (-i)).trans (by rw [neg_neg]))
    rw [bright,rev_chord row]
    exact congrArg _ (funext fun i => (c.rev_drop h (-i)).trans (by rw [neg_neg]))
  refine ⟨g,n,fun X hx => ?_,fun X hx => ?_⟩
  · change keepOff 2 ((A).L (castLight _ (droplet s G f))) X = _
    rw [l,keep_cast]
    refine Eq.trans ?_ (congrArg (fun v => keepOff 2 v X) back)
    rw [keep_cast]
    exact integralZ_congr fun i _ => (c.ticket h i).roundIn.solves (apron_sub s hx)
  exact (congrFun l X).trans ((integralZ_congr fun i _ => (c.ticket h i).mid_eq X hx).trans
    (congrFun back X))

theorem bright_price : Price (p-loss s) (bright s G f) := fun X =>
  (Stage.price_beats
    ((c.rows_drop h pf _).evalOn .id (.const X) (fun _ hx => hx))
    (fun i _ => c.price_drop h pf i X)).mono
    (by rw [sub_sub]; exact sub_le_sub_left (by xpay s.weight_pos []) _)

end Bare

end

/-! ### Nonlinear step for the installation

Here we package the contraction argument, given the Taylor estimate
`Dimming` (proved separately). We iterate on the density residual
using `bright`, while keeping the beacon's MID trace to leading order.
-/

structure Fleck (s : Stage) (η : ℝ) (f : MF) : Prop where
  glow : Glow s f
  normal : NormalF f
  price : Price (η-fare s) f

def residual (s : Stage) (G M : Rest) (f : MF) : MF :=
  dense M - dense (plus M f) + (pen s G).L f

structure Dimming (s : Stage) (G M : Rest) (η : ℝ) : Prop where
  glow {f : MF} : Fleck s η f → Glow s (residual s G M f)
  lip {f g : MF} {p : ℝ} : Fleck s η f → Fleck s η g → Price p (f-g) →
    Price (p + 2*toll s) (residual s G M f - residual s G M g)

def kindle (s : Stage) (G M : Rest) (η : ℝ) (f : MF) : MF :=
  mon η • beacon s G + bright s G (residual s G M f)

omit [Zoom] [Request] [Design] [Forecast] in
theorem complete {T : Type} [AddCommGroup T] [Prices T] [PriceGroup T]
    [PriceComplete T] {P : T → Prop}
    (h : ∀ x, Approach x P → P x) : CompleteZ {x | P x} := by
  apply CompleteZ.of_closed
  intro u x m c
  exact h x fun p => let ⟨n,hp⟩ := (c p).exists; ⟨u n,m n,hp⟩

theorem Fleck.zero : Fleck s η 0 := ⟨.zero,.zero,.zero⟩

theorem Glow.limit (h : Approach f (Glow s)) : Glow s f where
  lifts := h.lifts fun _ hg => hg.lifts
  tube t X := h.hol fun _ hg => hg.tube t X
  quick X y u k hk a :=
    h.eq (f := fun g => g (X + shift4 y u k)) (g := fun g => g X)
      (fun _ hg => hg.quick X y u k hk a)
      (fun _ _ hp => hp.apply _) (fun _ _ hp => hp.apply _)
  sym := h.sym fun _ hg => hg.sym
  reality := h.fixed _ (fun _ hg => hg.reality)
    (fun _ _ hp => by rw [← bar_sub]; exact price_bar_iff.mpr hp)
  reversible := h.fixed _ (fun _ hg => hg.reversible)
    (fun _ _ hp => by rw [← revF_sub]; exact price_revF _ hp)

omit [Request] [Design] [Forecast] in
theorem limit_normal (h : Approach f NormalF) : NormalF f where
  sym := h.sym fun _ hg => hg.sym
  row X j :=
    h.eq (f := fun g => g X 2 j) (g := fun _ => 0) (fun _ hg => hg.row _ _)
      (fun _ _ hp => (hp.apply X).entry _ _) (fun _ _ _ => by rw [sub_zero]; exact .zero)

theorem Fleck.limit (h : Approach f (Fleck s η)) : Fleck s η f :=
  ⟨Glow.limit (h.mono fun _ hg => hg.glow),
    limit_normal (h.mono fun _ hg => hg.normal), h.price fun _ hg => hg.price⟩

namespace Setup
variable (c : Setup s G M xe η)
include c

local notation "D" => residual s G M

theorem room : 3*tolerance s < η - fare s :=
  lt_of_lt_of_le (by xpay s.weight_pos []) (sub_le_sub_right c.budget_le _)

theorem fleck (h : Fleck s η f) : Medium s (plus M f) :=
  c.mediumM.add_glow h.glow h.normal h.price c.room

variable [ProfileTheory]

theorem residual_zero : D 0 = 0 := by
  rw [residual, plus_zero, sub_self, zero_add, c.medium.live.fieldLive.L_zero]

variable (d : Dimming s G M η)
include d

theorem residual_price (h : Fleck s η f) :
    Price (η - fare s + 2*toll s) (D f) := by
  have q := d.lip h Fleck.zero (by rw [sub_zero]; exact h.price)
  rwa [c.residual_zero, sub_zero] at q

variable [ArcTheory] [TransferTheory] [FilterTheory] [IntegrationTheory]
  [GenericTheory] [ElemTheory] [Surface] [Kick] [FourierTheory]

theorem correction (h : Fleck s η f) :
    Price (η + toll s) (bright s G (D f)) := by
  refine (c.bright_price (d.glow h) (c.residual_price d h)).mono ?_
  have : fare s + loss s ≤ toll s := by xpay s.weight_pos []
  linarith only [this]

theorem brilliant (h : Fleck s η f) : Brilliant s G (D f) :=
  c.toBare.brilliant (d.glow h) (c.residual_price d h)

theorem basin : BasinZ (kindle s G M η) {f | Fleck s η f} where
  nonempty := ⟨_, Fleck.zero⟩
  complete := complete fun _ => Fleck.limit
  finite _ (h : Fleck ..) _ (k : Fleck ..) := ⟨_, h.price.sub k.price⟩
  mapsTo _ h :=
    let t := c.brilliant d h
    ⟨(c.glow.smul _).add t.glow,
      (c.beam.normal.const_smul _).add t.normal,
      ((ExactPrice.mon η).price.smul c.beam.price).add
        ((c.correction d h).mono (add_le_add_right (by xpay s.weight_pos []) η))⟩
  contraction := by
    refine ⟨_, toll_pos s, fun f h g k p q => ?_⟩
    rw [kindle,kindle,add_sub_add_left_eq_sub,
      ← c.bright_sub (d.glow h) (d.glow k)]
    exact (c.bright_price ((d.glow h).sub (d.glow k)) (d.lip h k q)).mono
      (by linarith only [show loss s ≤ toll s by xpay s.weight_pos []])

theorem vacuum (h : Fleck s η f) (e : f = kindle s G M η f) : clear s (plus M f) := by
  have v := c.fleck h
  have t := c.brilliant d h
  let u := (A).L (bright s G (D f))
  have id (X) (hx : X 2 ∈ zone s) :
      dense (plus M f) X = u X - D f X := by
    have k := congrArg (fun w => (A).L w X) e
    have a : (mon η : KC) • beacon s G = mon η • beacon s G :=
      IsScalarTower.algebraMap_smul KC _ _
    have l := c.medium.live.fieldLive
    rw [kindle, ← a, l.L_add (c.beam.reg.const_smul _) t.glow.reg, l.L_smul c.beam.reg,
      Pi.add_apply, Pi.smul_apply,c.beam.jacobi _ (zone_sub s hx),smul_zero,zero_add] at k
    have z : dense M X = 0 := c.mediumM.live.fieldLive.density_zero (c.clearM _ hx)
    rw [residual,Pi.add_apply,Pi.sub_apply,z]
    rw [← show (A).L f X = u X from k]
    abel
  intro X hx
  apply (v.live.fieldLive.density_vacuum X).mp
  refine (Surface.row v.face).propagate (slab_innerBall _) ?_ ?_ _ hx
  · intro Y hy
    have k : keepOff 2 u Y = keepOff 2 (D f) Y := t.solves _ (zone_sub s hy)
    refine Matrix.ext fun i j => ?_
    have q := Matrix.ext_iff.mpr k i j
    simp only [keepOff, Matrix.of_apply, id Y hy, Matrix.zero_apply, Matrix.sub_apply]
    simp only [keepOff, Matrix.of_apply] at q
    split
    · rfl
    · next n => rw [ite_eq_right n,ite_eq_right n] at q; exact sub_eq_zero.mpr q
  · intro Y hy
    rw [id Y (hy.symm ▸ (slab_innerBall _).zero)]
    exact sub_eq_zero.mpr (t.mid _ hy)

theorem light : ∃ B, Lit s G M B xe η := by
  obtain ⟨f, ⟨(h : Fleck ..),e⟩, _⟩ := (c.basin d).existsUnique
  have k : (plus M f).gc - M.gc = f := by
    rw [gc_plus h.glow.reality,add_sub_cancel_left]
  refine ⟨plus M f, c, c.fleck h, c.lamM, k.symm ▸ h.price, c.vacuum d h e.symm, ?_⟩
  rw [k, ← e, kindle, add_sub_cancel_left]
  exact c.correction d h

end Setup

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.J.Soft.LampWorks
