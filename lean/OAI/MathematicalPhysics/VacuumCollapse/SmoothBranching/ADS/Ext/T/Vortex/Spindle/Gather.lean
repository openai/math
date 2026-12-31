module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.T.Vortex.Spindle.Chart
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.KArith
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseZPrice

/-!
# Model, potential, and operator

Conclude `Book`, the plane Hartree model and profile inverses.

For landmarks and the comparison to ADS `ttorus`'s profile inverse.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.T.Vortex.Spindle

set_option autoImplicit false

@[expose] public section
noncomputable section

section
open ZoomCalc

attribute [local instance] Radii.seedSpec

variable [Request] [Design] [Block] [Ridge] [Radii.Seed]
variable [TransferTheory] [RenderIntegrationTheory]
  [ArcTheory] [GenericTheory] [IntegrationTheory] [FilterTheory] [ElemTheory]

-- We use these theories as a package throughout the solver.

set_option linter.unusedSectionVars false

variable {σ : Strip} {p : ℝ}

section

variable [FourierTheory] [Soft.LogTheory]
variable {x m : K}
open scoped ComplexConjugate
open Soft (pot)

def pen (g : KV 2 → K) : Wave := fun Y => circle • KC.ofK (g Y)
def rumor (g : KV 2 → K) : Wave := fun Y => KC.ofK (Soft.field g Y)

theorem pot_pen (g) : pot (pen g) = rumor g := by
  funext Y
  have e : pot (fun Y => KC.ofK (g Y)) Y = KC.ofK (pot g Y) :=
    Soft.pot_map g (Algebra.linearMap K KC) Y
  unfold pen; rw [Soft.pot_smul, e, rumor, Soft.field, KC.smul_def, KC.ofK_mul]
  rfl

theorem stamp_pen (g) : stamp (pen g) = KC.ofK (∫ᶻ Y, g Y) := by
  unfold stamp pen
  rw [integralZ_smul, inv_smul_smul₀ cn]
  exact (map_integralZ _ g (Algebra.linearMap K KC)).symm

theorem rumor_lifts {g} (h : Ink (pen g)) : Lifts (rumor g) :=
  pot_pen g ▸ h.field.lifts

/-! ## Base wave -/

def roll (i : Hand) : Cylinder := fun x _ => KC.ofK (F true i x)
def base : Pair := fun i => dress i 1 (roll i)
def floorLevel (i) := β true * α i/2 + t*(level true i + center)

theorem roll_fine (i) : Fine (roll i) where
  period _ _ _ _ := rfl
  lifts := ((F_fleet true i).lifts.comp LiftsOn.id.fst (fun _ _ => trivial)).ofK
  hol z := by
    rw [disc_prod]
    exact fun _ a g => ((F_fleet true i).hol z.1 a.fst (fun _ h => (g h).1)).ofK
  far e _ := by rw [roll, (F_fleet true i).far e, KC.ofK_zero]

theorem baseRapid (i) : Rapid i 1 (base i) := dress_rapid i 1 (roll_fine i)

theorem basePrice : Price (-τVal) base := fun i =>
  (dress_price i 1 (show Price 0 (roll i) from fun x _ => (F_price true i x).ofK)).mono (by simp)

theorem baseView (i) (hx : Zone x) (θ) :
    view (pitch i 1) (base i) x θ = KC.ofK (F true i x) :=
  congrFun (dress_view i 1 (roll_fine i) hx) θ

def withBase (i : Hand) (g : Wave) : Wave := fun Y => g Y * base i Y

theorem tone_base_mul (i g) (hx : Zone x) (b m) :
    tone (pitch i 1) (withBase i g) b m x = note b g m x * F true i x := by
  have e : view (pitch i 1) (withBase i g) x =
      fun θ => F true i x • g (Z x θ) := by
    funext θ
    rw [KC.smul_def, ← baseView i hx θ, view, view, withBase, KC.smul_def, KC.smul_def]
    ring
  rw [tone, threadAt_eq, e, fourierCoeffZ_smul_k, part_scale, note_eq, mul_comm]

theorem thread_roll (i b) (hm : IntK m) (x) :
    threadAt b (roll i) m x = silentAt b m (KC.ofK (F true i x)) := by
  rw [threadAt_eq]; unfold roll; rw [fourierCoeffZ_const _ (cartInt_k.mpr hm), silentAt]
  split
  · rfl
  exact part_zero _

/-! ## Sources -/

def tint (i : Hand) (u : Wave) : Wave := fun Y => circle • (conj (base i Y) * u Y)
def sand (i : Hand) := fun Y => KC.normSq (base i Y)
def mix (i : Hand) (u : Wave) := cross (base i) u

theorem pen_sand (i) : pen (sand i) = tint i (base i) := by
  funext Y
  rw [pen, sand, tint]
  congr 1
  apply KC.ext <;> simp [KC.normSq_apply, sq]; ring

theorem pen_mix (i u) : pen (mix i u) = tint i u + fun Y => conj (tint i u Y) := by
  funext Y
  simp only [pen, mix, cross, tint, Pi.add_apply, conj_scale, ← smul_add]
  congr 1
  generalize conj (base i Y) * u Y = z
  apply KC.ext <;> simp; ring

theorem sheet_conj {u} (h : Sheet u) : Sheet (fun Y => conj (u Y)) where
  lifts := h.lifts.conj
  hol Y := by
    intro a g k
    have e := h.hol Y g k
    exact (e.re.mk e.im.neg).congr (fun _ _ => KC.ext (by simp) (by simp))

theorem tint_ink (i) {u} (h : Sheet u) : Ink (tint i u) where
  smooth :=
    let g := sheet_conj (rapidSheet (baseRapid i))
    ⟨(LiftsOn.const _).smul (g.lifts.mul h.lifts),
     fun Y => (Hol.const _).smul ((g.hol Y).mul (h.hol Y))⟩
  ring Y := by
    contrapose!
    intro e
    simp [tint, far (baseRapid _) e]

theorem sand_ink (i) : Ink (pen (sand i)) := by
  rw [pen_sand]
  exact tint_ink i (rapidSheet (baseRapid i))

theorem mix_ink (i) {u} (h : Sheet u) : Ink (pen (mix i u)) := by
  have q := tint_ink i h
  rw [pen_mix]
  refine ⟨q.smooth.add (sheet_conj q.smooth), fun Y => ?_⟩
  contrapose!
  intro e
  have z : tint i u Y = 0 := by_contra fun k => e (q.ring _ k)
  simp [z]

theorem view_polarize (n) (f g : Wave) (x θ) :
    conj (view n f x θ) * view n g x θ =
      (weight x)^2 • (conj (f (Z x θ)) * g (Z x θ)) := by
  rw [view, view, conj_scale, map_mul, conj_waveZ, waveZ_neg_left, smul_mul_assoc, mul_smul_comm,
    smul_smul, ← sq]
  congr 1
  rw [mul_mul_mul_comm, inv_mul_cancel₀ (waveZ_ne_zero _ _), one_mul]

theorem tint_Z (i u) (hx : Zone x) (θ) :
    (t * (R x)^2) • tint i u (Z x θ) = F true i x • view (pitch i 1) u x θ := by
  have h := view_polarize (pitch i 1) (base i) u x θ
  rw [baseView i hx, KC.conj_ofK, ← KC.smul_def] at h
  rw [h, tint, smul_smul, weight, mul_pow, yard_sq]
  congr 1
  ring

theorem note_tint (i u) (hx : Zone x) (b m) :
    t * ((R x)^2 * note b (tint i u) m x) =
      F true i x * tone (pitch i 1) u b m x := by
  rw [note_eq, ← mul_assoc, ← part_scale, ← fourierCoeffZ_smul_k, funext (tint_Z i u hx),
    fourierCoeffZ_smul_k, part_scale, tone, threadAt_eq]

theorem note_mix (i u) (hx : Zone x) (b m) :
    t * ((R x)^2 * note b (pen (mix i u)) m x) = F true i x *
    (tone (pitch i 1) u b m x + twist b * tone (pitch i 1) u b (-m) x) := by
  have q : note b (fun Y => conj (tint i u Y)) m x =
      twist b * note b (tint i u) (-m) x := by
    rw [note_eq, note_eq, ← part_conj, conj_fourierCoeffZ, neg_neg]
  rw [pen_mix, note_add, Pi.add_apply, q, mul_add, mul_add, note_tint i u hx,
    mul_left_comm _ (twist b), mul_left_comm t (twist b), note_tint i u hx]; ring

theorem note_sand (i) (hx : Zone x) (b) (hm : IntK m) :
    t * ((R x)^2 * note b (pen (sand i)) m x) =
      if m = 0 ∧ b = false then density true i x else 0 := by
  rw [pen_sand, note_tint _ _ hx, base, tone_dress _ _ (roll_fine _) hx, thread_roll i b hm]
  by_cases h : m = 0 <;> cases b <;> simp [silentAt, part, h, density]

/-! ### Radial potential -/

theorem pen_ode {g} (h : Ink (pen g)) (b) {n} (hn : IntK n) (hm : n^2 = m^2)
    {ρ} (r : Fleet ρ) (jac : ∀ x, Zone x → t * ((R x)^2 * note b (pen g) n x) = ρ x) :
    Ode m (note b (rumor g) n) (note b (expand (rumor g)) n) ρ
      (silentAt b n (KC.ofK (∫ᶻ Y, g Y))) := by
  rw [← pot_pen, ← stamp_pen]
  exact h.ode b hn hm r jac

theorem baseMass (i) : (∫ᶻ Y, sand i Y) = 1 := by
  have q := (pen_ode (sand_ink i) false .zero rfl (density_fleet true i)
    (fun x hx => by rw [note_sand i hx false .zero]; simp)).charge_zero
  rw [mass] at q
  simpa [silentAt, part] using q.symm

theorem note_sand_zero (i) (hx : Zone x) (b) :
    note b (rumor (sand i)) 0 x =
      part b (KC.ofK (t * (wall (density true i) x + center))) := by
  let ρ := if b = false then density true i else (0 : Profile)
  have r : Fleet ρ := by
    unfold ρ; split
    · exact density_fleet ..
    · exact .zero
  have q := (pen_ode (sand_ink i) b .zero rfl r
    (fun y hy => by rw [note_sand i hy b .zero]; cases b <;> simp [ρ])).solution_zero hx
  have w : wall 0 = 0 := by simpa using wall_sub 0 0
  rw [q, baseMass]
  cases b
  · simp only [part, Bool.cond_false, KC.ofK_re]; simp [silentAt, part, ρ]
  · simp [silentAt, part, ρ, w]

theorem note_sand_ne (i) (hx : Zone x) (b) (hm : IntK m) (ne : m ≠ 0) :
    note b (rumor (sand i)) m x = 0 := by
  have q := pen_ode (sand_ink i) b hm (sq_abs m).symm .zero
    (fun y hy => by rw [note_sand i hy b hm]; simp [ne])
  rw [silentAt, ite_eq_right ne] at q
  exact q.homogeneous hx (abs_pos.mpr ne)

theorem potential_Z (i) (hx : Zone x) (θ) :
    V base i (Z x θ) = t * (well true i x + center) := by
  apply KC.ofK_injective
  refine note_ext (rumor_lifts (sand_ink i.rev)) (.const _) hx (fun b m hm => ?_) θ
  symm; rw [note_constant b hm (fun _ => rfl), silentAt]; symm
  split
  · next e => subst m; exact note_sand_zero _ hx b
  next e => exact note_sand_ne _ hx b hm e

theorem potential_lifts (i) : Lifts (V base i) :=
  (rumor_lifts (sand_ink i.rev)).re.congr (fun _ _ => KC.ofK_re _)

/-! ## Operator in coordinates -/

def kappa (i : Hand) (k : ℕ) := (2 * ((k:K) * Round.kap i)^2)⁻¹

theorem rate (i) {k} (hk : 1 ≤ k) : t^3 * coef true i k = kappa i k := by
  simp only [coef, Q, Bool.cond_true, ℓZ_eq, t, kappa]
  field_simp [(Round.kap_pos i).ne', (k_price hk).low.ne_zero,
    show τZ ≠ 0 from (mon_pos _).ne']

theorem offsetRate (i) {k} (hk : 1 ≤ k) (m) :
    kappa i k * (m + pitch i k)^2 = α i/2 + shift i k m := by
  simp only [kappa, pitch, shift, oddPart, evenPart, step, α]
  rw [← Round.radius_square]
  field_simp [(Round.kap_pos i).ne', (Round.wind_pos i).ne', (k_price hk).low.ne_zero]
  ring

theorem Zone.okP (h : Zone x) : ExpOK (t*(-2)*x) := by
  have g : High 0 (t*center) := Luma.log_arg center_price
  rw [show t*(-2)*x = (-lam x + t*center)+(-lam x + t*center) from by unfold lam; ring]
  exact (h.neg.add g.expOK).add (h.neg.add g.expOK)

theorem radius_rate (h : Zone x) : β true * P true x * (R x)^2 = 1 := by
  rw [P, fan_true, R, sq, ← K.exp_add h.ok h.ok, ← K.exp_log β_pos,
    ← K.exp_add (.log _) h.okP, ← K.exp_add ((ExpOK.log _).add h.okP) (h.ok.add h.ok),
    ← K.exp_zero]
  congr 1
  unfold lam center
  field_simp [tn]; ring

abbrev waveOp := op base floorLevel

theorem op_eq (i k u) :
    waveOp i k u =
      (fun Y => (-kappa i k) • Soft.lap2 u Y) +
      (fun Y => (V base i Y - floorLevel i) • u Y) := rfl

theorem op_audible {i k u} (h : Rapid i k u) : Audible (waveOp i k u) :=
  (((rapidAudible h).lap (rapidSheet h)).smul (.const _)).add
    ((rapidAudible h).smul ((potential_lifts i).sub (.const _)))

theorem tone_op (i) {k} (hk : 1 ≤ k) {f} (h : Fine f) (hx : Zone x) (b) (hm : IntK m) :
    tone (pitch i k) (waveOp i k (dress i k f)) b m x = spin i k m (threadAt b f m) x := by
  have a := (rapidSheet (dress_rapid i k h)).tone_second hx hm (pitch_int i k) b
    (fun _ g => tone_dress i k h g b m)
  have e : ∀ θ, (V base i (Z x θ) - floorLevel i) • dress i k f (Z x θ) =
      (t * (well true i x + center) - floorLevel i) • dress i k f (Z x θ) :=
    fun _ => by rw [potential_Z i hx]
  rw [op_eq, tone_add, Pi.add_apply, tone_scale _ _ _ (f := Soft.lap2 _) (fun _ => rfl),
    tone_scale _ _ _ (u := fun Y => (_ - floorLevel i) • _) (f := dress i k f) e, tone_dress _ _ h hx]
  clear e
  rw [spin, L_eq, B]
  simp only [Pi.add_apply, Pi.neg_apply, Pi.mul_apply, Pi.sub_apply, M, C_apply, floorLevel]
  have g := rate i hk
  have q := offsetRate i hk m
  have r := radius_rate hx
  have d : t * cent true i x = α i/2*(P true x-1) := by rw [cent_id]; field_simp [tn]
  rw [a]
  grobner

theorem tone_zero (n b m) : tone n 0 b m = 0 := by simpa using tone_add n 0 0 b m

theorem thread_roll_eq (i b) (hm : IntK m) :
    threadAt b (roll i) m = if m = 0 ∧ b = false then F true i else 0 := by
  funext x
  rw [thread_roll i b hm]
  by_cases e : m = 0 <;> cases b <;> simp [silentAt, e, part]

theorem model : Model base floorLevel where
  rapid := baseRapid
  rev i := dress_rev i 1 (roll_fine i) (fun _ _ => (KC.conj_ofK _).symm)
  price := basePrice
  mass := baseMass
  level i := by
    have h : Price 0 (level true i) := ((level_duet (σ := tip) i).play true).price tip_zero
    exact Price.add (by simpa using
        (β_price.price.mul (α_price i).price).div two_price.low)
      (by simpa using (tprice.price.mono wpos.le).mul (h.add center_price))
  eigen i := by
    apply (op_audible (baseRapid i)).ext .zero (pitch_int i 1)
    intro b m hm x hx
    rw [base, tone_op i le_rfl (roll_fine i) (zone hx) b hm, thread_roll_eq i b hm, tone_zero]
    split
    · next e =>
      rw [e.1, spin, state_eq, shift_zero, Cmul 0]
      simp
    rw [spin_zero _ le_rfl]

end

/-!
# Both plane inverses, and Vortex book
-/

section
open scoped KArith

variable [FourierTheory] [Soft.LogTheory]
variable {x m : K}

open scoped ComplexConjugate

theorem loss_limit : -(s 260 : ℝ) ≤ loss - τVal := by
  unfold loss v τVal
  zprice []

/-! ## Scalar inverse -/

def feed (i : Hand) (k : ℕ) (u : Wave) : Cache := (fun _ => strip i k u, 0)

def scalarSolve (i : Hand) (k : ℕ) (hk : 1 ≤ k) (u : Wave) :=
  dress i k (((mono k hk).weave (feed i k u)).1 i)

variable {i : Hand} {k : ℕ} {u : Wave}

theorem feed_ready (h : Rapid i k u) : Ready (feed i k u) := fun _ => strip_fine h

def coinbase (i : Hand) (k : ℕ) (c : KC) : Wave := if k = 1 then c • base i else 0

theorem audible_coinbase (i k c) : Audible (coinbase i k c) := by
  rw [coinbase]; split
  · exact (rapidAudible (baseRapid i)).mul (.const c)
  exact .zero

theorem tone_coinbase (i k c b) (hm : IntK m) (hx : Zone x) :
    tone (pitch i k) (coinbase i k c) b m x =
      if k = 1 then silentAt b m c * F true i x else 0 := by
  rw [coinbase]; split
  · next e =>
    subst k
    change tone _ (withBase i (fun _ => c)) b m x = _
    rw [tone_base_mul _ _ hx, note_constant b hm (fun _ => rfl)]
  rw [tone_zero]; rfl

def notes (p : Bool → K) := KC.mk (p false) (p true)

theorem part_notes (p b) : part b (notes p) = p b := by cases b <;> simp [notes, part]

theorem mono_plane (hk : 1 ≤ k) (h : Rapid i k u) :
    ∃ c, waveOp i k (scalarSolve i k hk u) = u + coinbase i k c := by
  let y := feed i k u
  let z := (mono k hk).weave y
  have hy : Ready y := feed_ready h
  have hz : Ready z := (mono_good k hk).ready hy
  choose p ep using fun b => mono_zero k hk hy b i
  refine ⟨notes p, (op_audible (dress_rapid i k (hz i))).ext
    ((rapidAudible h).add (audible_coinbase ..)) (pitch_int i k) ?_⟩
  intro b m hm x hx
  rw [tone_op i hk (hz i) (zone hx) b hm, tone_add, Pi.add_apply,
    tone_coinbase i k _ b hm (zone hx), tone_strip i k u hx, silentAt, part_notes]
  change spin i k m (atMode ((mono k hk).weave y) b m i) x = atMode y b m i x + _
  by_cases e : m = 0
  · subst m
    rw [ep b]
    by_cases r : k = 1 <;> simp [r]
  · rw [mono_ne k hk hy b hm e]
    simp [e]

theorem scalarRapid (hk : 1 ≤ k) (h : Rapid i k u) :
    Rapid i k (scalarSolve i k hk u) :=
  dress_rapid i k ((mono_good k hk).ready (feed_ready h) i)

theorem scalarInv (i k) (hk : 1 ≤ k) :
    IsScalarInv base floorLevel i k (scalarSolve i k hk) where
  rapid h := scalarRapid hk h
  rev h r :=
    let g := mono_good k hk
    let hy := feed_ready h
    dress_rev i k (g.ready hy i) (g.clear hy (fun _ => strip_clear i k r) i)
  price {p u} h hp := by
    have r : Price p (feed i k u) :=
      ((show Price (τVal+p) (feed i k u) from
        ⟨fun _ => strip_price i k hp, .zero⟩).mono (by karith [tau_pos]))
    exact (dress_price i k (((mono_good k hk).price (feed_ready h) r).1 i)).mono
      (by karith [loss_limit])
  linear {b c} h g a := by
    have e : feed i k (a • b + c) = a • feed i k b + feed i k c := by
      rw [feed, strip_add, strip_scale]
      exact Prod.ext rfl (by simp [feed])
    unfold scalarSolve
    rw [e, (mono_good k hk).linear (feed_ready h) (feed_ready g)]
    simp [dress_add, dress_scale]
  solves h := mono_plane hk h

/-! ## Joint inverse: layout -/

def pairIn (z : Tandem) : Cache := (fun i => strip i 1 (z.1 i), z.2)

def jointCache (z : Tandem) := joint.weave (pairIn z)

def gauge (z : Tandem) (i : Hand) := t * ((jointCache z).2 i + center * z.2 i.rev)

def pairSolve (z : Tandem) : Tandem :=
  (fun i => dress i 1 ((jointCache z).1 i), gauge z)

variable {z : Tandem}

theorem readyIn (h : Admissible z) : Ready (pairIn z) := fun i => strip_fine (h i)
theorem readyOut (h : Admissible z) : Ready (jointCache z) := joint_good.ready (readyIn h)

theorem pair_admissible (h : Admissible z) : Admissible (pairSolve z) :=
  fun i => dress_rapid i 1 (readyOut h i)

def file (z : Tandem) (i : Hand) := mix i ((pairSolve z).1 i)

def gravity (z : Tandem) (i : Hand) : Wave :=
  rumor (file z i.rev) - fun _ => KC.ofK (gauge z i)

def battle (z : Tandem) (i : Hand) : Wave :=
  waveOp i 1 ((pairSolve z).1 i) + withBase i (gravity z i)

theorem lin_eq (z) :
    lin base floorLevel (pairSolve z) = (battle z, fun i => ∫ᶻ Y, file z i Y) := by
  refine Prod.ext (funext fun i => funext fun Y => ?_) rfl
  change _ + (_ - gauge z i) • _ = _ + (KC.ofK _ - KC.ofK (gauge z i)) * _
  rw [KC.smul_def, KC.ofK_sub]
  rfl

theorem fileInk (h : Admissible z) (i) : Ink (pen (file z i)) :=
  mix_ink i (rapidSheet (pair_admissible h i))

theorem battle_audible (h : Admissible z) (i) : Audible (battle z i) :=
  (op_audible (pair_admissible h i)).add ((rapidAudible (baseRapid i)).mul
    ((rumor_lifts (fileInk h i.rev)).sub (.const _)))

theorem fileOde (h : Admissible z) (i b) {n} (hn : IntK n) (sq : n^2 = m^2) :
    Ode m (note b (rumor (file z i)) n) (note b (expand (rumor (file z i))) n)
      (mixed (jointCache z) b n i) (silentAt b n (KC.ofK (∫ᶻ Y, file z i Y))) := by
  apply pen_ode (fileInk h i) b hn sq ((readyOut h).mixed_fleet b hn i)
  intro x hx
  rw [file, note_mix _ _ hx, pairSolve]
  simp only [tone_dress i 1 (readyOut h i) hx]
  rfl

theorem fileMass (h : Admissible z) (i) : (∫ᶻ Y, file z i Y) = z.2 i := by
  have k := (fileOde h i false .zero rfl).charge_zero
  simp only [silentAt, ite_true, part, Bool.cond_false, KC.ofK_re] at k
  exact k.symm.trans (joint_center (readyIn h) i).2

theorem note_sub (b f g m) : note b (f-g) m = note b f m - note b g m := by
  rw [eq_sub_iff_add_eq, ← note_add, sub_add_cancel]

theorem gravity_note (z i b) (hm : IntK m) (x) :
    note b (gravity z i) m x =
      note b (rumor (file z i.rev)) m x - silentAt b m (KC.ofK (gauge z i)) := by
  rw [gravity, note_sub, Pi.sub_apply]
  exact congrArg (_ - ·) (note_constant b hm (fun _ => rfl))

theorem gravity_center (h : Admissible z) (i) (hx : Zone x) :
    note false (gravity z i) 0 x =
      t * (wall (mixed (jointCache z) false 0 i.rev) x - (jointCache z).2 i) := by
  rw [gravity_note _ _ _ .zero, (fileOde h _ _ .zero rfl).solution_zero hx, fileMass h]
  simp [silentAt, part, gauge]
  ring

theorem gravity_phase (h : Admissible z) (i) (hx : Zone x) :
    note true (gravity z i) 0 x = 0 := by
  rw [gravity_note _ _ _ .zero, (fileOde h _ _ .zero rfl).solution_zero hx, mixed_imag]
  simp [silentAt, part, show wall 0 = 0 by simpa using wall_sub 0 0]

theorem gravity_side (h : Admissible z) (i b) {n} (hn : IntK n)
    (sq : n^2 = m^2) (pos : 0 < m) (hx : Price 0 x) :
    note b (gravity z i) n x = Orbit.J m (mixed (jointCache z) b n i.rev) x := by
  have ne : n ≠ 0 := by simpa using (sq.symm ▸ pow_ne_zero 2 pos.ne' : n^2 ≠ 0)
  rw [gravity_note _ _ _ hn, silentAt, ite_eq_right ne, sub_zero]
  have e := fileOde h i.rev b hn sq
  rw [silentAt, ite_eq_right ne] at e
  apply e.green hx pos
  by_cases pm : Price 0 m
  · exact .inl pm
  · have nn : ¬ Price 0 n := by zprice [pm, sq]
    have nn' : ¬ Price 0 (-n) := by zprice [nn]
    right; simp [mixed, (readyOut h).far b hn nn, (readyOut h).far b hn.neg nn']

theorem battle_tone (h : Admissible z) (i b) (hm : IntK m) (hx : Zone x) :
    tone (pitch i 1) (battle z i) b m x =
      spin i 1 m (atMode (jointCache z) b m i) x +
        note b (gravity z i) m x * F true i x := by
  rw [battle, tone_add, Pi.add_apply, tone_base_mul i _ hx, pairSolve]
  simp only [tone_op i le_rfl (readyOut h i) hx b hm]
  rfl

/-! ### Defects -/

def horn (g : KC) := (2 / R 0) • vec2 g.re (-g.im)

def marker (a : Hand → K) (g : KC) (i : Hand) : Wave :=
  fun Y => a i • KC.I + KC.ofK (if i = 0 then horn g ⬝ᵥ Y else 0)

theorem marker_lifts (a g i) : Lifts (marker a g i) := by
  unfold marker
  apply LiftsOn.add (.const _)
  apply LiftsOn.ofK
  by_cases e : i = 0
  · simp only [e, ite_true, Luma.dot_two]
    exact ((LiftsOn.const _).mul (LiftsOn.id.apply 0)).add
      ((LiftsOn.const _).mul (LiftsOn.id.apply 1))
  simp only [ite_eq_right e]
  exact .const _

theorem R_split (hx : Price 0 x) : R x = R 0 * fan true 1 x := by
  have h : ExpOK (t*x) := (Luma.log_arg hx).expOK
  rw [fan_true, mul_one, R, R, ← K.exp_add (zone .zero).ok h]
  unfold lam
  congr 1; ring

theorem horn_Z (hx : Price 0 x) (g θ) :
    KC.ofK (horn g ⬝ᵥ Z x θ) =
      fan true 1 x • (waveZ 1 θ • g + waveZ (-1) θ • conj g) := by
  rw [← conj_waveZ, horn, Luma.dot_two, Z, Luma.polar, R_split hx]
  apply KC.ext <;>
    simp only [KC.ofK_re, KC.ofK_im] <;>
    simp [circle, waveZ, pairZ_k, KC.wave]
  · field_simp [(zone (x := 0) .zero).pos.ne']; ring
  · ring

theorem note_marker (a g i b) (hm : IntK m) (hx : Price 0 x) :
    note b (marker a g i) m x =
      silentAt b m (a i • KC.I) +
        if i = 0 then fan true 1 x *
          part b ((if m = 1 then g else 0) + if m = -1 then conj g else 0)
        else 0 := by
  by_cases hi : i = 0
  · rw [ite_eq_left hi, note_eq]
    unfold marker
    simp only [ite_eq_left hi, horn_Z hx]
    have d := cartInt_k.mpr hm
    have j := cartInt_k.mpr IntK.one
    rw [fourierCoeffZ_add, fourierCoeffZ_const _ d, fourierCoeffZ_smul_k, fourierCoeffZ_add,
      fourierCoeffZ_waveZ_smul _ j d, fourierCoeffZ_waveZ_smul _ j.neg d,
      part_add, part_scale, silentAt]
    split_ifs <;> first | rfl | rw [part_zero]
  rw [ite_eq_right hi, add_zero]
  exact note_constant b hm (fun _ => by rw [marker, ite_eq_right hi, KC.ofK_zero, add_zero])

theorem marker_zero (a g i b) (hx : Price 0 x) :
    note b (marker a g i) 0 x = cond b (a i) 0 := by
  rw [note_marker _ _ _ _ .zero hx]
  cases b <;> simp [silentAt, part]

theorem marker_side (a g i b) (hm : IntK m) (pos : 0 < m) (hx : Price 0 x) :
    note b (marker a g i) m x * F true i x = signal (first m) (part b g) i x ∧
    note b (marker a g i) (-m) x * F true i x = twist b * signal (first m) (part b g) i x := by
  have e : m ≠ -1 := by karith [pos]
  rw [note_marker _ _ _ _ hm hx, note_marker _ _ _ _ hm.neg hx]
  by_cases hi : i = 0 <;> by_cases j : m = 1 <;>
    simp only [silentAt, signal, Orbit.flag, first, decide_eq_true_eq,
      Pi.mul_apply, C_apply, neg_zero, neg_eq_iff_eq_neg, neg_neg,
      ite_eq_right pos.ne', ite_eq_right e] <;>
    simp [hi, j, part_zero, part_conj]
  constructor
  · left; ring
  · ring

theorem beacon_exists (h : Admissible z) :
    ∃ g : KC, ∀ b m, IntK m → 0 < m →
      send (pairIn z) (jointCache z) b m (part b g) := by
  have k := readyIn h
  choose p hp using fun b => joint_side k b .one zero_lt_one
  refine ⟨notes p, fun b m hm pos => ?_⟩
  rw [part_notes]
  by_cases e : m = 1
  · subst m; exact hp b
  obtain ⟨q, j⟩ := joint_side k b hm pos
  have d i : signal (first m) (p b) i = signal (first m) q i := by
    simp [signal, first, e, Orbit.flag]
  intro i
  rw [d]; exact j i

theorem pair_plane (h : Admissible z) : ∃ a v,
    lin base floorLevel (pairSolve z) = z + defects base a v := by
  obtain ⟨g, hg⟩ := beacon_exists h
  choose a ha using joint_phase (readyIn h)
  rw [lin_eq]
  refine ⟨a, horn g, Prod.ext (funext fun i => ?_) (by simp [defects, fileMass h])⟩
  change battle z i = z.1 i + withBase i (marker a g i)
  refine (battle_audible h i).ext ((rapidAudible (h i)).add
    ((rapidAudible (baseRapid i)).mul (marker_lifts a g i))) (pitch_int i 1) ?_
  intro b m hm x hx
  rw [battle_tone h i b hm (zone hx), tone_add, Pi.add_apply, tone_strip _ _ _ hx,
    tone_base_mul _ _ (zone hx)]
  rcases lt_trichotomy 0 m with p|rfl|p
  · rw [gravity_side h i b hm rfl p hx, (marker_side a g i b hm p hx).1]
    exact congrFun (hg b _ hm p i).1 x
  · rw [marker_zero _ _ _ _ hx]
    cases b
    · rw [gravity_center h i (zone hx), Bool.cond_false, zero_mul, add_zero]
      exact congrFun (joint_center (readyIn h) i).1 x
    · rw [gravity_phase h i (zone hx), zero_mul, add_zero]
      exact congrFun (ha i) x
  · have e := neg_pos.mpr p
    rw [← neg_neg m, gravity_side h i b hm.neg.neg (neg_sq _) e hx,
      (marker_side a g i b hm.neg e hx).2]
    exact congrFun (hg b _ hm.neg e i).2 x

theorem pairInv : IsPairInv base floorLevel pairSolve where
  rapid := pair_admissible
  rev h r i := dress_rev _ _ (readyOut h i)
    (joint_good.clear (readyIn h) (fun j => strip_clear _ _ (r j)) i)
  price {p z} h hp := by
    have pin : Price p (pairIn z) :=
      ⟨fun i => (strip_price i 1 (hp.1 i)).mono (by karith [tau_pos]), hp.2⟩
    have pout : Price (p+loss) (jointCache z) := joint_good.price (readyIn h) pin
    refine ⟨fun i => (dress_price i 1 (pout.1 i)).mono (by karith [loss_limit]), fun i => ?_⟩
    have l : loss ≤ 0 := by unfold loss; karith [vpos]
    exact (tprice.price.mul ((pout.2 i).add
      ((center_price.mul (hp.2 i.rev)).mono (by karith [l])))).mono
        (by karith [loss_limit, tau_pos, wpos])
  linear {z y} h g a := by
    have e : pairIn (a • z + y) = a • pairIn z + pairIn y := by
      refine Prod.ext (funext fun i => ?_) rfl
      simp [pairIn, strip_add, strip_scale]
    have f : jointCache (a • z + y) = a • jointCache z + jointCache y := by
      rw [jointCache, e]
      exact joint_good.linear (readyIn h) (readyIn g) a
    refine Prod.ext (funext fun i => ?_) (funext fun i => ?_)
    · simp [pairSolve, f, dress_add, dress_scale]
    simp [pairSolve, gauge, f]
    ring
  solves := pair_plane

@[instance_reducible] def book : Book where
  f := base
  E := floorLevel
  model := model
  scalar i k hk := ⟨_, scalarInv i k hk⟩
  pair := ⟨_, pairInv⟩

end
end

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.ADS.Ext.T.Vortex.Spindle.book

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.T.Vortex.Spindle
