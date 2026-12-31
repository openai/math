module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.Mem.Qd.HartTrapQuadrature
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.Mem.HartTrapForce
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.KGrow
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ZMove
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseZPrice

/-!
# Traps, basic theory

Single-angle potential identities, quadrature matrix elements, analyticity
and bandwidth of mixed derivatives. By combining arc and band control we
legitimize iterated differentiation; this will make it easy to transfer all
the symmetries.

Symmetries extend to the trap derivatives by arc calculus, and a
commutator formula both for the angle and for width derivatives yields
a recursion on word length. This gives liftability; it will also serve for
estimates in various regimes. We also attend to the centered traps, taking a
difference between two target widths, one zero.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.Mem.Qd

set_option autoImplicit false

public section
noncomputable section

open scoped ZoomCalc.ZMove ZoomCalc.ZMove.Side
open ZoomCalc Pack
open scoped ComplexConjugate

section
open Ultra Set Filter
open scoped FastAdd
set_option linter.unusedSectionVars false

variable [Zoom] [ModeTheory] [RotateTheory] [IntegrationTheory] [GenericTheory] [KIPTheory]
  [ArcTheory] [RenderIntegrationTheory] [ElemTheory] [FourierTheory] [PhaseTheory]
  [LinChangeTheory] [PolarTheory]

variable {w v u z V : Y → KC} {s t : K} {p q : ℝ}

theorem up (h : Band p u) (e : p ≤ q) : Band q u := h.mono e e

theorem band_rot (h : Band p u) (θ) : Band (max p 0) (qRot θ u) :=
  rb (up h (le_max_left ..)) (le_max_right ..) θ

/-! ### Cross terms and multipliers -/

theorem cross_b (h : Band p w) (k : Band p v) (hp : 0 ≤ p) (θ) : Band p (qCross θ w v) :=
  (rb k hp _).conj.mul (rb h hp _)

theorem cross_s (h : SoftZ w) (k : SoftZ v) (θ) : SoftZ (qCross θ w v) :=
  (rsoft k _).conj.mul (rsoft h _)

theorem cross_mass (h : SoftZ w) (k : SoftZ v) (θ) :
    (∫ᶻ y, qCross θ w v y) = kip2 v w := by rw [← iprot k h (-θ), kip2_kc]; rfl

theorem act_b (h : QField p V) (k : Band p u) (hp : 0 ≤ p) (θ) :
    Band p (qAct θ V u) := rb (h.band_mul (rb k hp _)) hp _

theorem act_s (h : QField p V) (k : SoftZ u) (θ) :
    SoftZ (qAct θ V u) := rsoft (h.soft_mul (rsoft k _)) _

theorem act_ip (h : QField p V) (k : SoftZ u) (l : SoftZ z) (θ) :
    kip2 z (qAct θ V u) = ∫ᶻ y, qCross θ u z y * V y := by
  rw [qAct, iprot_right l (h.soft_mul (rsoft k _)), kip2_kc]
  exact integralZ_congr' fun y _ => by rw [Pi.mul_apply, mul_comm (V y), ← mul_assoc, qCross]

theorem act_const (h : SoftZ u) (θ c) : qAct θ (fun _ => c) u = c • u :=
  (qRot_smul θ c _).trans (by rw [rneg' h])

variable {α R : Type} [Reps α R] {S : Set α}

abbrev Joint (S : Set α) (u : α → Y → KC) :=
  LiftsOn (Function.uncurry u) (S ×ˢ Set.univ)

structure Bundle (S : Set α) (u : α → Y → KC) : Prop where
  lifts : Joint S u
  band : ∃ p, ∀ x ∈ S, Band p (u x)

namespace Bundle

variable {w v : α → Y → KC} {θ : α → K}

theorem bands (h : Bundle S w) : ∀ᶠ p in atTop, ∀ x ∈ S, Band p (w x) :=
  let ⟨p, b⟩ := h.band
  (eventually_ge_atTop p).mono fun _ l x hx => up (b x hx) l

theorem rot (h : Bundle S w) (l : LiftsOn θ S) : Bundle S (fun x => qRot (θ x) (w x)) :=
  let ⟨_, b⟩ := h.band
  ⟨rlift l h.lifts b, _, fun x hx => band_rot (b x hx) _⟩

theorem cross (h : Bundle S w) (k : Bundle S v) (l : LiftsOn θ S) :
    Bundle S (fun x => qCross (θ x) (w x) (v x)) :=
  let ⟨_, p, a, b⟩ := ((eventually_ge_atTop 0).and (h.bands.and k.bands)).exists
  ⟨(k.rot l.neg).lifts.conj.mul (h.rot l.neg).lifts,
   _, fun x hx => cross_b (a x hx) (b x hx) p _⟩

theorem act (h : Bundle S w) (j : Joint S v) (b : ∀ x ∈ S, QField p (v x)) (l : LiftsOn θ S) :
    Bundle S (fun x => qAct (θ x) (v x) (w x)) := by
  have k := h.rot l.neg
  obtain ⟨_, e, a⟩ := ((eventually_ge_atTop p).and k.bands).exists
  exact rot ⟨j.mul k.lifts, _, fun x hx => ((b x hx).mono e).band_mul (a x hx)⟩ l

theorem test (h : Bundle S w) (k : Bundle S v) (l : LiftsOn θ S) :
    LiftsOn (fun x => qTest (θ x) (w x) (v x)) S :=
  have c := cross h k l
  let ⟨_, b⟩ := c.band
  liftsOn_logPair c.lifts fun x hx => (b x hx).support

end Bundle

theorem minus : KOrth (fun y : Y => -y) := fun x y => by simp

theorem rot_parity (h : SoftZ u) {c : K} (p : ∀ y, u (-y) = c • u y) (θ y) :
    qRot θ u (-y) = c • qRot θ u y := by
  have a := rorth h minus θ
  rw [show (fun y => u (-y)) = c • u from funext p, qRot_smulK] at a
  exact congrFun a.symm y

theorem cross_twin (h : SoftZ w) (k : SoftZ v) (e : QTwin w v) (θ y) :
    qCross θ w v (-y) = qCross θ w v y := by
  obtain ⟨_, e, f, g⟩ := e
  rw [qCross, qCross, rot_parity h f, rot_parity k g, kc_conj_smul, smul_mul_assoc,
    mul_smul_comm, smul_smul, ←sq, e, one_smul]

/-! ### Cloud laws -/

/-- Quadrature cloud in physical coordinates. -/
@[expose] def cloud (t θ : K) (w v : Y → KC) (y : Y) : KC :=
  conj (qDil t (qRot (-θ) v) y) * qDil t (qRot (-θ) w) y

theorem cloud_eq (t θ w v y) :
    cloud t θ w v y = (t ^ 2)⁻¹ • qCross θ w v (t⁻¹ • y) := by
  rw [cloud, dpair, inv_pow, qCross]

theorem cloud_s (h : SoftZ w) (k : SoftZ v) (t θ) : SoftZ (cloud t θ w v) :=
  (dsoft (rsoft k _) _).conj.mul (dsoft (rsoft h _) _)

theorem cloud_dens (h : SoftZ w) (k : SoftZ v) (n : t ≠ 0) (θ) :
    cloud t θ w v = qDens (t * K.cos θ) (-t * K.sin θ) w v := by
  unfold cloud; simpa only [ K.cos_neg, K.sin_neg, mul_neg, neg_mul] using (funext (rz_dens h k n (-θ))).symm

theorem pot_cloud (s t θ w v y) :
    qPot s t θ w v y = logPotential (cloud t θ w v) (s • y) := by
  unfold qPot logScaled logPotential
  simp only [cloud_eq]
  rw [←logPair_smul]; rfl

theorem pot_eq (h : SoftZ w) (k : SoftZ v) (n : t ≠ 0) (s θ y) :
    qPot s t θ w v y = logPotential (qCross θ w v) ((s/t) • y) + K.log t • kip2 v w := by
  rw [qPot, logScaled_eq (cross_s h k _).integrableZ n, cross_mass h k,
    smul_smul, mul_comm, div_eq_mul_inv]

theorem pot_zero (h : SoftZ w) (k : SoftZ v) (n : t ≠ 0) (s θ) :
    qPot s t θ w v 0 = qAt [] t θ w v := by
  simp only [pot_eq h k n, smul_zero, logPotential, zero_sub,
    logPair_orth (cross_s h k _).integrableZ minus]
  rfl

/-- Source dilation in the θ frame. -/
@[expose] def stretch (θ c : K) (w : Y → KC) := qRot θ (qDil c (qRot (-θ) w))

theorem stretch_s (h : SoftZ w) (θ c) : SoftZ (stretch θ c w) :=
  rsoft (dsoft (rsoft h _) _) _

theorem pot_stretch (h : SoftZ w) (k : SoftZ v) (s t θ c) :
    qPot s (c * t) θ w v = qPot s t θ (stretch θ c w) (stretch θ c v) := by
  funext y
  rw [mul_comm, pot_cloud, pot_cloud]
  suffices cloud (t * c) θ w v = cloud t θ (stretch θ c w) (stretch θ c v) by rw [this]
  funext
  simp only [cloud, stretch, qDil_mul, rneg (dsoft (rsoft h _) _), rneg (dsoft (rsoft k _) _)]

theorem pot_mul (h : SoftZ w) (k : SoftZ v) (n : t ≠ 0) {c} (cn : c ≠ 0) (s θ y) :
    qPot (c * s) (c * t) θ w v y = qPot s t θ w v y + K.log c • kip2 v w := by
  rw [pot_eq h k (mul_ne_zero cn n), pot_eq h k n, mul_div_mul_left _ _ cn, K.log_mul cn n,
    add_smul, add_comm (_ • _) _, ←add_assoc]

theorem cut_b (h : Band p u) (y) (hy : u y ≠ 0) : knorm y ≤ mon (-p-1) :=
  (le_abs_self _).trans (price_mon_all_iff.mp (h.support y hy).knorm _ (by linarith)).le

attribute [local zmove] LiftsOn.knorm

theorem scaled_lift {s t : α → K} {ρ : α → Y → KC}
    (a : LiftsOn s S) (b : LiftsOn t S) (n : ∀ x ∈ S, t x ≠ 0) (h : Bundle S ρ) :
    Joint S (fun x y => logScaled (t x) (ρ x) (s x • y)) := by
  obtain ⟨p, d⟩ := h.band
  have i := b.inv n
  simp only [Joint, logScaled, logPotential, ←inv_pow]
  apply LiftsOn.smul
  · zmove [i]; zside
  refine liftsOn_logPair_radius (R := fun z => knorm (s z.1 • z.2) + |t z.1| * mon (-p-1))
    ?_ ?_ (fun ⟨x, y⟩ hx z hz => ?_)
  · unfold Function.uncurry
    zmove [display h.lifts, i, a]
    all_goals zside
  · zmove [a, b]
    all_goals zside
  · have l := mul_le_mul_of_nonneg_left (cut_b (d x hx.1) _ hz) (abs_nonneg (t x))
    rw [←knorm_smulK, smul_inv_smul₀ (n _ hx.1)] at l
    have r := knorm_add_le (s x • y) (-(s x • y-z))
    rw [knorm_neg, neg_sub, add_sub_cancel] at r
    exact r.trans (add_le_add le_rfl l)

theorem pot_field (h : Band p w) (k : Band p v) (hp : 0 ≤ p) (n : t ≠ 0)
    (r : Price (p-q) (s/t)) (θ) : QField q (qPot s t θ w v) := by
  have b := cross_b h k hp θ
  rw [funext (pot_eq h.softZ k.softZ n s θ)]
  refine ⟨?_, fun y => Hol.add
    ((hol_logPotential b ((s/t) • y)).comp (by zmove) ?_) (.const _)⟩
  · zmove [lifts_logPotential b.integrableZ]
    zside
  · intro x hx
    rw [mem_disc, ←smul_sub]
    exact (r.smul_high (mem_disc.mp hx)).mono (by linarith)

theorem pot_some (h : SoftZ w) (k : SoftZ v) (n : t ≠ 0) (s θ) :
    ∃ q, QField q (qPot s t θ w v) :=
  let ⟨a, h⟩ := h
  let ⟨b, k⟩ := k
  let ⟨r, e⟩ := exists_price (s/t)
  let p := max (max a b) 0
  ⟨p-r, pot_field (p := p)
    (up h ((le_max_left a b).trans (le_max_left ..)))
    (up k ((le_max_right a b).trans (le_max_left ..)))
    (le_max_right ..) n (by simpa) _⟩

theorem potential_orth (h : IntegrableZ w volumeZ) {e} (he : KOrth e) (y) :
    logPotential (fun x => w (e x)) y = logPotential w (e y) := by
  simp only [logPotential, he.linear.map_sub]
  exact logPair_orth (Polar.i_reverse h _) he

theorem pot_orth (h : SoftZ w) (k : SoftZ v) {e} (he : KOrth e) (s t θ) :
    qPot s t θ (fun x => w (e x)) (fun x => v (e x)) = fun x => qPot s t θ w v (e x) := by
  funext y
  rw [pot_cloud, pot_cloud, ←he.linear.map_smul, ←potential_orth (cloud_s h k _ _).integrableZ he]
  apply congrArg (fun g => logPotential g _)
  funext x
  simp only [cloud_eq, qCross, rorth h he, rorth k he, he.linear.map_smul]

theorem pot_twin (h : SoftZ w) (k : SoftZ v) (e : QTwin w v) (s t θ y) :
    qPot s t θ w v (-y) = qPot s t θ w v y := by
  rw [pot_cloud, pot_cloud, smul_neg, ←potential_orth (cloud_s h k _ _).integrableZ minus]
  apply congrArg (fun g => logPotential g _)
  funext x
  rw [cloud_eq, cloud_eq, smul_neg, cross_twin h k e]

theorem conj_pot (s t θ w v y) :
    conj (qPot s t θ w v y) = qPot s t θ v w y := by
  rw [pot_cloud, pot_cloud]
  refine (map_logPair flipC _).trans (congrArg logPair (funext fun x => ?_))
  change conj (cloud ..) = cloud ..
  rw [cloud, cloud, map_mul, starRingEnd_self_apply, mul_comm]

theorem pot_c (h : SoftZ w) (k : SoftZ v) (s t θ y) :
    qPot s t θ (fun y => conj (w y)) (fun y => conj (v y)) y =
      conj (qPot s t (-θ) w v y) := by
  rw [conj_pot, qPot, qPot]
  apply congrArg (fun g => logScaled _ g _)
  funext x
  rw [qCross, qCross, rconj h, rconj k, starRingEnd_self_apply, mul_comm]

/-! ### Single traps -/

theorem single_ip (h : SoftZ w) (k : SoftZ v) (l : SoftZ u) (m : SoftZ z)
    (n : t ≠ 0) (s θ) :
    kip2 z (logTrap s t θ w v u) = ∫ᶻ y, qCross θ u z y * qPot s t θ w v y :=
  act_ip (pot_some h k n s θ).choose_spec l m θ

theorem ip_cloud (h : SoftZ w) (k : SoftZ v) (l : SoftZ u) (m : SoftZ z)
    (a : s ≠ 0) (b : t ≠ 0) (θ) :
    kip2 z (logTrap s t θ w v u) =
      ∫ᶻ y, cloud s θ u z y * logPotential (cloud t θ w v) y := by
  have i := (cloud_s l m s θ).integrableZ.mul_right
    (lifts_logPotential (cloud_s h k t θ).integrableZ)
  rw [single_ip h k l m b, ←scale i a]
  exact integralZ_congr' fun y _ => by
    rw [pot_cloud, cloud_eq, inv_smul_smul₀ a, smul_mul_assoc, smul_inv_smul₀ (pow_ne_zero _ a)]

theorem single_swap (h : SoftZ w) (k : SoftZ v) (l : SoftZ u) (m : SoftZ z)
    (a : s ≠ 0) (b : t ≠ 0) (θ) :
    kip2 z (logTrap s t θ w v u) = kip2 v (logTrap t s θ u z w) := by
  rw [ip_cloud h k l m a b, ip_cloud l m h k b a]
  exact integralZ_mul_logPotential_swap (cloud_s l m _ _).integrableZ (cloud_s h k _ _).integrableZ

theorem multi (h : SoftZ w) (k : SoftZ v) (l : SoftZ u) (n : t ≠ 0) (s θ) :
    SoftZ (qPot s t θ w v * qRot (-θ) u) :=
  (pot_some h k n s θ).choose_spec.soft_mul (rsoft l _)

theorem single_adj (h : SoftZ w) (k : SoftZ v) (l : SoftZ u) (m : SoftZ z)
    (n : t ≠ 0) (s θ) :
    kip2 z (logTrap s t θ w v u) = kip2 (logTrap s t θ v w z) u := by
  rw [single_ip h k l m n, logTrap_qPot,
    ← iprot (rsoft (multi k h m n _ _) _) l (-θ), rneg (multi k h m n _ _), kip2_kc]
  exact integralZ_congr' fun y _ => by
    rw [qCross, Pi.mul_apply, map_mul, conj_pot, mul_comm, mul_assoc]

theorem single_orth (h : SoftZ w) (k : SoftZ v) (l : SoftZ u) (n : t ≠ 0)
    {e} (he : KOrth e) (s θ) :
    logTrap s t θ (fun x => w (e x)) (fun x => v (e x)) (fun x => u (e x)) =
      fun x => logTrap s t θ w v u (e x) := by
  simp only [logTrap_qPot, pot_orth h k he, rorth l he]
  exact rorth (multi h k l n s θ) he _

theorem single_conj (h : SoftZ w) (k : SoftZ v) (l : SoftZ u) (n : t ≠ 0) (s θ) :
    logTrap s t θ (fun x => conj (w x)) (fun x => conj (v x)) (fun x => conj (u x)) =
      fun x => conj (logTrap s t (-θ) w v u x) := by
  simp only [logTrap_qPot, rconj l, ←rconj (multi h k l n s (-θ))]
  exact congrArg (qRot θ) (funext fun y => by simp only [Pi.mul_apply, map_mul, pot_c h k])

theorem single_rot (h : SoftZ w) (k : SoftZ v) (l : SoftZ u) (n : t ≠ 0) (s θ a) :
    qRot a (logTrap s t θ w v u) = logTrap s t (θ + a) (qRot a w) (qRot a v) (qRot a u) := by
  rw [logTrap_qPot, ←radd (multi h k l n s θ), logTrap_qPot, add_comm a θ, ←radd l]
  unfold qPot qCross
  rw [←radd h, ←radd k, show -(θ + a) + a = -θ by ring]

theorem act_add (θ V W u) :
    qAct θ (V + W) u = qAct θ V u + qAct θ W u :=
  map_add ((qActLinear θ).flip u) _ _

theorem single_mul (h : SoftZ w) (k : SoftZ v) (l : SoftZ u) (n : t ≠ 0)
    {c} (cn : c ≠ 0) (s θ) :
    logTrap (c * s) (c * t) θ w v u = logTrap s t θ w v u + K.log c • kip2 v w • u := by
  have e : _ = qPot s t θ w v + fun _ => K.log c • kip2 v w := funext (pot_mul h k n cn s θ)
  rw [logTrap_qAct, logTrap_qAct, e, act_add, act_const l, smul_assoc]

theorem single_stretch (h : SoftZ w) (k : SoftZ v) (u s t θ c) :
    logTrap s (c * t) θ w v u = logTrap s t θ (stretch θ c w) (stretch θ c v) u := by
  rw [logTrap_qAct, logTrap_qAct, pot_stretch h k]

theorem ip_density (h : SoftZ w) (k : SoftZ v) (l : SoftZ u) (m : SoftZ z)
    (a : s ≠ 0) (b : t ≠ 0) (θ) :
    kip2 z (logTrap s t θ w v u) =
      ∫ᶻ y, qDens (s * K.cos θ) (-s * K.sin θ) u z y *
        logPotential (qDens (t * K.cos θ) (-t * K.sin θ) w v) y := by
  rw [ip_cloud h k l m a b, cloud_dens h k b, cloud_dens l m a]

/-! ### Standard frames -/

theorem off_rad (n : s ≠ 0) (θ) : (s * K.cos θ, -s * K.sin θ) ≠ 0 := by
  have r := rz_sq s (-θ)
  rw [rz, K.cos_neg, K.sin_neg, mul_neg, ←neg_mul] at r
  intro e
  rw [e, knorm_zero, zero_pow (by decide)] at r
  exact pow_ne_zero 2 n r.symm

section
variable {a : Bowl} {x β : K} {u z : Pattern KC} (f : 0 < a.f x) (n : β ≠ 0)
  (e : |a.β| = |β|)

theorem std_soft (h : SoftZ (u x)) (a : Bowl) : SoftZ (a.std u x) :=
  soft_scale (dsoft h _) _

include f n e

theorem dne : a.D x ≠ 0 := by
  rw [Bowl.D, e]
  exact (K.sqrt_pos.mpr (mul_pos (abs_pos.mpr n) f)).ne'

theorem width_ne : a.width x ≠ 0 := by
  rw [Bowl.width, e]; exact div_ne_zero (abs_ne_zero.mpr n) (dne f n e)

theorem cloud_std (h : SoftZ (u x)) (k : SoftZ (z x)) (θ) :
    cloud ((β/|β|) * a.width x) (β/|β| * θ) (a.std u x) (a.std z x) =
      a.f x • qDens (β * K.cos θ) (-K.sin θ / a.f x) (u x) (z x) := by
  have dn := dne f n e
  have wn := mul_ne_zero (div_ne_zero n (abs_ne_zero.mpr n)) (width_ne f n e)
  rw [cloud_dens (std_soft h a) (std_soft k a) wn, Bowl.std, Bowl.std, qDens_smulK_left,
    qDens_smulK_right, smul_smul, ←sq, K.sq_sqrt f.le, dens_dil h k (off_rad wn _) dn]

  have c : K.cos (β/|β| * θ) = K.cos θ ∧ (β/|β|) * K.sin (β/|β| * θ) = K.sin θ := by
    rcases lt_or_gt_of_ne n with p|p
    · simp [abs_of_neg p, n]
    · simp [abs_of_pos p, n]
  rw [c.1, Bowl.width, e]
  have ab := abs_pos.mpr n
  have d : a.D x ^2 = |β| * a.f x := by rw [Bowl.D, e, K.sq_sqrt (mul_pos ab f).le]
  apply congrArg (a.f x • ·)
  apply congrArg₂ (fun i j => qDens i j _ _)
  · field_simp
  · rw [mul_comm (β/_), neg_mul, mul_assoc, c.2]
    field_simp
    rw [d]; ring

end

theorem lp_smul (a : K) (w : Y → KC) (y) :
    logPotential (a • w) y = a • logPotential w y := logPair_smul a _

theorem ip_std {a b : Bowl} {u z w v : Pattern KC} {ψ φ : K}
    (h : SoftZ (u ψ)) (k : SoftZ (z ψ)) (l : SoftZ (w φ)) (m : SoftZ (v φ))
    (o : a.Opp b) (n : a.β ≠ 0) (f : 0 < a.f ψ) (g : 0 < b.f φ) (θ) :
    kip2 (a.std z ψ) (logTrap (a.width ψ) (b.width φ) (a.sign * θ)
      (b.std w φ) (b.std v φ) (a.std u ψ)) =
    (a.f ψ * b.f φ) •
      ∫ᶻ y, qDens (a.β * K.cos θ) (-K.sin θ / a.f ψ) (u ψ) (z ψ) y *
        logPotential (qDens (a.β * K.cos θ) (-K.sin θ / b.f φ) (w φ) (v φ)) y := by
  have e : |b.β| = |a.β| := by rw [o.2, abs_neg]
  have an := abs_ne_zero.mpr n
  have c := div_ne_zero n an
  have r := single_mul (std_soft l b) (std_soft m b) (std_soft h a) (width_ne g n e)
    c (a.width ψ) (a.sign * θ)
  rw [K.log_div n an, K.log_abs, sub_self, zero_smul, add_zero] at r
  rw [←r, ip_cloud (std_soft l b) (std_soft m b) (std_soft h a) (std_soft k a)
    (mul_ne_zero c (width_ne f n rfl)) (mul_ne_zero c (width_ne g n e)),
    Bowl.sign, cloud_std f n rfl h k, cloud_std g n e l m, ←integralZ_smul]
  exact integralZ_congr' fun y _ => by
    rw [lp_smul, Pi.smul_apply, smul_mul_assoc, mul_smul_comm, smul_smul]

/-! ### Pricing -/

theorem vol_l1 {f : Y → KC} (i : IntegrableZ f volumeZ) (h : IntegrableZ w volumeZ)
    (b : Price p (L1 w)) {g : Y → K} (c : ∀ y, Price q (g y))
    (d : ∀ y, (f y).abs ≤ g y * (w y).abs) : Price (q + p) (∫ᶻ y, f y) := by
  apply Price.close
  intro r hr
  rw [← sub_add_cancel r p, ←price_knorm_iff]
  apply ((Price.mon (r-p)).mul b).of_le (knorm_nonneg _)
  rw [L1, ←smul_eq_mul, ←integralZ_smul]
  apply Polar.knorm_integral_le i ((Wt.int_abs h).mul_left (.const _))
  intro y _
  rw [knorm_kc]
  exact (d y).trans (mul_le_mul_of_nonneg_right ((le_abs_self _).trans
    (price_mon_all_iff.mp (c y) _ (by linarith)).le) (KC.abs_nonneg _))

theorem potential_l1 (h : IntegrableZ w volumeZ) (b : Price p (L1 w)) (x) :
    Price p (logPotential w x) := by
  refine (convs_logPair (Polar.i_reverse h x)).price (.of_forall fun n => ?_)
  have e := (mon_pos (n:ℝ)).ne'
  rw [Polar.reg_reverse h x e, ←zero_add p]
  apply vol_l1 (h.smul_left (by zmove [Polar.lifts_regLog e]; zside)) h b
    (g := fun y => |regLog (mon n) (x - y)|)
  · intro y; unfold regLog; zprice [Price.log ((mon n : K) ^ 2 + pairZ (x - y) (x - y))]
  · intro; rw [←knorm_kc, knorm_smulK, knorm_kc]

theorem pot_price (h : SoftZ w) (k : SoftZ v) (n : t ≠ 0)
    (a : Price p (knorm2 w)) (b : Price q (knorm2 v)) (s θ x) :
    Price (p + q) (qPot s t θ w v x) := by
  rw [pot_cloud]
  have c := cloud_s h k t θ
  apply potential_l1 c.integrableZ
  apply (a.mul b).of_le (l1_pos c)
  simpa only [knd (rsoft h _) n, knd (rsoft k _) n, knrot h, knrot k] using!
    l1_cross (dsoft (rsoft h (-θ)) t) (dsoft (rsoft k (-θ)) t)

/-- Weak-way pricing. -/
def Tests (a : ℝ) (w : Y → KC) : Prop :=
  ∀ ⦃z : Y → KC⦄ ⦃p : ℝ⦄, SoftZ z → Price p (knorm2 z) → Price (a + p) (kip2 z w)

theorem Tests.norm (h : Tests p w) (k : SoftZ w) : Price p (knorm2 w) := by
  rcases eq_or_ne (knorm2 w) 0 with e|n
  · rw [e]; exact .zero
  obtain ⟨a, A⟩ := exists_exact n
  have d := (h k A.price).knorm
  rw [knorm_kc, k.integrableZ.kip2_self, KC.abs_ofK, abs_of_nonneg (sq_nonneg _), sq] at d
  simpa only [mul_assoc, mul_inv_cancel₀ n, mul_one, add_neg_cancel_right] using d.mul A.low.inv

variable {a b c : ℝ}

theorem single_price (h : SoftZ w) (k : SoftZ v) (l : SoftZ u) (n : t ≠ 0)
    (A : Price a (knorm2 w)) (B : Price b (knorm2 v)) (C : Price c (knorm2 u)) (s θ) :
    Tests (a + b + c) (logTrap s t θ w v u) := by
  intro z p m D
  rw [single_ip h k l m n, add_assoc (a + b)]
  have i := cross_s l m θ
  apply vol_l1 (i.integrableZ.mul_right (pot_some h k n s θ).choose_spec.lifts)
    i.integrableZ (g := fun y => (qPot s t θ w v y).abs)
  · apply (C.mul D).of_le (l1_pos i)
    simpa only [knrot l, knrot m] using! l1_cross (rsoft l (-θ)) (rsoft m (-θ))
  · intro y; rw [←knorm_kc]
    exact (pot_price h k n A B s θ y).knorm
  · intro; rw [KC.abs_mul, mul_comm]

theorem Tests.der {w : K → Y → KC} (h : Arc w) (s : ∀ x ∈ delta, SoftZ (w x))
    {d t} (e : HasDifZ w 0 t d) (f : ∀ x ∈ delta, Tests p (w x)) (r : Price q t) :
    Tests (p + q) d := by
  intro z a k b
  have l := (Spray.const k).kip (.arc h s zero_mem_delta) (.const z) e
  rw [kip2_zero_left, zero_add] at l
  rw [←l.difZ, add_right_comm]
  exact (arc_kip2 (.const z) h (fun _ _ => k.integrableZ) (fun x hx => (s x hx).integrableZ)).price_difZ
    (fun x hx => f x hx k b) zero_mem_delta r

/-! ### Parameter lanes -/

theorem Slack.mul {s t : K → K} (h : Slack a p s) (k : Slack b p t) :
    Slack (a + b) p (fun x => s x * t x) := by
  refine ⟨h.arc.mul k.arc, fun x hx => (h.exact x hx).mul (k.exact x hx), fun x hx => ?_⟩
  rw [show s x * t x - s 0 * t 0 = s x * (t x - t 0) + (s x - s 0) * t 0 by ring]
  exact (((h.exact x hx).price.mul_high (k.change x hx)).mono (by linarith : a + b + p ≤ _)).add
    (((h.change x hx).mul_price (k.exact _ zero_mem_delta).price).mono (by linarith))

theorem Slack.div {s t : K → K} (h : Slack a p s) (k : Slack b p t) :
    Slack (a - b) p (fun x => s x/t x) := by
  simp only [div_eq_mul_inv, sub_eq_add_neg]
  exact h.mul k.inv

theorem Slack.const (h : ExactPrice a s) : Slack a p (fun _ => s) :=
  ⟨.const _, fun _ _ => h, by simp⟩

theorem Slack.perturb {s f : K → K} (h : Slack a p s) (hp : 0 ≤ p) (u : Arc f)
    (b : ∀ x ∈ delta, High p (f x)) :
    Slack a p (fun x => s x + f x * s x) := by
  have k : Slack 0 p (fun x => 1 + f x) :=
    ⟨.add (.const _) u, fun x hx => ExactPrice.one.add ((b x hx).mono hp), fun x hx => by
      simpa using (b x hx).sub (b _ zero_mem_delta)⟩
  simpa only [zero_add, add_mul, one_mul] using k.mul h

theorem Slack.log {s : K → K} (h : Slack a p s) :
    Arc (fun x => K.log (s x)) :=
  h.arc.log (h.exact _ zero_mem_delta).low fun x hx =>
    (h.exact x hx).price.sub (h.exact _ zero_mem_delta).price

structure Spin (p : ℝ) (θ : K → K) : Prop where
  arc : Arc θ
  change : ∀ x ∈ delta, High (2 * p) (θ x - θ 0)

theorem Spin.mono {θ} (h : Spin p θ) (e : q ≤ p) : Spin q θ :=
  ⟨h.arc, fun x hx => (h.change x hx).mono (by linarith)⟩

theorem Spin.neg {θ} (h : Spin p θ) : Spin p (fun x => - θ x) :=
  ⟨h.arc.neg, fun x hx => by rw [neg_sub_neg]; exact (h.change x hx).sub_symm⟩

abbrev Z := K × K × K

structure Config (p q a b : ℝ) (r : K) : Prop where
  pos : 0 ≤ p
  nonneg : 0 ≤ q
  rate : Price (p-q-a + b) r

structure Window (a b : ℝ) (X : Z) : Prop where
  s : ExactPrice a X.1
  t : ExactPrice b X.2.1

structure Lane (p q a b : ℝ) (F : K → Z) : Prop where
  s : Slack a (2 * p) (fun x => (F x).1)
  t : Slack b (2 * p) (fun x => (F x).2.1)
  θ : Spin (max p q) (fun x => (F x).2.2)

@[expose] def dir (X : Z) (i : TrapD) := i.field X.1 X.2.1

variable {r : K} {X : Z} {F : K → Z}

theorem ratio (h : Window a b X) :
    Price (p-q-a + b) r ↔ Price (p-q) (r * X.1/X.2.1) := by
  constructor
  · intro g
    rw [div_eq_mul_inv]
    exact ((g.mul h.s.price).mul h.t.low.inv).mono (by linarith)
  · intro g
    have e := (g.mul h.t.price).mul h.s.low.inv
    rw [div_mul_cancel₀ _ h.t.low.ne_zero, mul_inv_cancel_right₀ h.s.low.ne_zero] at e
    exact e.mono (by linarith)

theorem Lane.Win (h : Lane p q a b F) {x} (hx : x ∈ delta) : Window a b (F x) :=
  ⟨h.s.exact x hx, h.t.exact x hx⟩

theorem Lane.const (h : Window a b X) : Lane p q a b (fun _ => X) :=
  ⟨.const h.s, .const h.t, .const _, by simp⟩

theorem Lane.shift (h : Lane p q a b F) (pos : 0 ≤ p) {f : K → K} (l : Arc f)
    (e : ∀ x ∈ delta, High (2 * max p q) (f x)) (i) :
    Lane p q a b (fun x => F x + f x • dir (F x) i) := by
  have c x hx : High (2 * p) (f x) := (e x hx).mono (by gcongr; exact le_max_left ..)
  have g : Spin (max p q) (fun x => (F x).2.2 + f x) :=
    ⟨h.θ.arc.add l, fun x hx => by
      rw [add_sub_add_comm]
      exact (h.θ.change x hx).add ((e x hx).sub (e _ zero_mem_delta))⟩
  have p0 : 0 ≤ 2 * p := by linarith
  cases i <;> constructor <;>
    simp [dir, TrapD.field, h.s, h.t, h.θ, h.s.perturb p0 l c, h.t.perturb p0 l c, g]

theorem Lane.line (h : Window a b X) (pos : 0 ≤ p) (q i) :
    Lane p q a b (fun x => X + x • mon (2 * max p q) • dir X i) := by
  simp only [← mul_smul]
  apply (Lane.const h).shift pos (Arc.id.mul (.const _))
  intro x hx
  simpa using (show High 0 x from hx).mul_price (Price.mon (2 * max p q))

/-- A packet-valued arc with a specified bandwidth. -/
structure Strand (p : ℝ) (w : K → Y → KC) : Prop where
  arc : Arc w
  band : ∀ x ∈ delta, Band p (w x)

theorem Strand.const (h : Band p w) : Strand p (fun _ => w) :=
  ⟨.const _, fun _ _ => h⟩

namespace Strand
variable {w v : K → Y → KC} {θ : K → K}

theorem soft (h : Strand p w) (x) (hx : x ∈ delta) : SoftZ (w x) := (h.band x hx).softZ

theorem rot (h : Strand p w) (pos : 0 ≤ p) (g : Spin p θ) :
    Strand p (fun x => qRot (θ x) (w x)) :=
  ⟨rarc g.arc h.arc h.band pos g.change, fun x hx => rb (h.band x hx) pos _⟩

theorem ip (h : Strand p w) (k : Strand p v) : Arc (fun x => kip2 (v x) (w x)) :=
  arc_kip2 k.arc h.arc (fun x hx => (k.soft x hx).integrableZ)
    (fun x hx => (h.soft x hx).integrableZ)

theorem test (h : Strand p w) (k : Strand p v) (pos : 0 ≤ p) (g : Spin p θ) :
    Arc (fun x => qTest (θ x) (w x) (v x)) :=
  arc_logPair (φ := fun x => qCross (θ x) (w x) (v x))
    (fun y => (conj_arc ((k.rot pos g.neg).arc.apply y)).mul ((h.rot pos g.neg).arc.apply y))
    (fun x hx => (cross_s (h.soft x hx) (k.soft x hx) _).integrableZ)

theorem phys_arc (h : Strand p w) (k : Strand p v) (pos : 0 ≤ p)
    (g : Spin p θ) {t} (c : Slack a (2 * p) t) (r y) :
    Arc (fun x => qPot r (t x) (θ x) (w x) (v x) y) := by
  simp only [pot_cloud, logPotential]
  apply arc_logPair _ (fun x hx => Polar.i_reverse
    (cloud_s (h.soft x hx) (k.soft x hx) _ _).integrableZ _)
  rw [two_mul] at c
  have l := h.rot pos g.neg
  have m := k.rot pos g.neg
  exact fun _ => (conj_arc ((c.darc m.arc m.band).apply _)).mul ((c.darc l.arc l.band).apply _)

theorem pot_arc (h : Strand p w) (k : Strand p v) (pos : 0 ≤ p)
    (g : Lane p q a b F) (r y) :
    Arc (fun x => qPot (r * (F x).1) (F x).2.1 (F x).2.2 (w x) (v x) y) := by
  have i := phys_arc h k pos (g.θ.mono (le_max_left ..)) (g.t.div g.s) r y
  apply (i.add (g.s.log.smul (h.ip k))).congr
  intro x hx
  have n := (g.Win hx).s.low.ne_zero
  beta_reduce
  rw [←pot_mul (h.soft x hx) (k.soft x hx) (div_ne_zero (g.Win hx).t.low.ne_zero n) n,
    mul_div_cancel₀ _ n, mul_comm r]

theorem band_der (h : Strand p w) {t d} (e : HasDifZ w 0 t d) : Band p d :=
  have i := phaseBand_difZ_arc h.arc h.band zero_mem_delta t
  (funext fun y => (e.apply y).difZ) ▸ i

end Strand

/-! ### Trap words

Track all three of arc regularity, bandwidth, and price of weak tests.
We gain a line of guaranteed radius by the lane calculus, and so can
iterate differentiation with exact control of costs.
-/

/-- Parameterized words. Keeping r lets us handle zero-width target by the
very same calculus (the case of centered traps uses both r=0 and r=1). -/
@[expose] def T (r : K) (d : List TrapD) (X : Z) :=
  logTrapβ d (r * X.1) X.2.1 X.2.2

theorem T_one (d X) : T 1 d X = logTrapβ d X.1 X.2.1 X.2.2 := by rw [T, one_mul]

structure Sound (p q a b : ℝ) (r : K) (d : List TrapD) : Prop where
  config : Config p q a b r
  strand : ∀ {F w v u}, Lane p q a b F → Strand p w → Strand p v → Strand q u →
    Strand q (fun x => T r d (F x) (w x) (v x) (u x))
  price : ∀ {X w v u α β γ}, Window a b X → Band p w → Band p v → Band q u →
    Price α (knorm2 w) → Price β (knorm2 v) → Price γ (knorm2 u) →
    Tests (α + β + γ-2 * d.length * max p q) (T r d X w v u)

namespace Sound

theorem nil (c : Config p q a b r) : Sound p q a b r [] where
  config := c
  strand := by
    intro F w v u g h k l
    have spin := g.θ.mono (le_max_right ..)
    have j := l.rot c.nonneg spin.neg
    simp only [T, logTrapβ_nil, logTrap_qPot]
    refine Strand.rot ⟨fun y => (h.pot_arc k c.pos g r y).mul (j.arc.apply y), ?_⟩ c.nonneg spin
    intro x hx
    exact (pot_field (h.band x hx) (k.band x hx) c.pos (g.Win hx).t.low.ne_zero
      ((ratio (g.Win hx)).mp c.rate) _).band_mul (j.band x hx)
  price := by
    intro X w v u α β γ g h k l A B C
    simp only [List.length_nil, Nat.cast_zero, mul_zero, zero_mul, sub_zero]
    exact single_price h.softZ k.softZ l.softZ g.t.low.ne_zero A B C _ _
end Sound

/-- Flow to first order along a field. -/
@[expose] def step (X : Z) (i : TrapD) (c : K) := X + c • dir X i

@[expose] def stretchZ (f g : K) (X : Z) : Z := (f * X.1, g * X.2.1, X.2.2)

theorem stretch_step (X i c f g) :
    stretchZ f g (step X i c) = step (stretchZ f g X) i c := by
  cases i <;> simp [stretchZ, step, dir, TrapD.field, Prod.ext_iff] <;> ring

variable {d : List TrapD}

theorem step_der {i e} (h : HasDifZ (fun X => T r d X w v u) X (dir X i) e) :
    T r (i::d) X w v u = e := by
  have cx (c) :
      (r * (step X i c).1, (step X i c).2) = step (r * X.1, X.2) i c := by
    simpa only [stretchZ, one_mul] using stretch_step X i c r 1
  funext y
  rw [T, logTrapβ]
  apply difExtend_spec
  apply hasDifZ_line_iff.mp
  refine ((hasDifZ_line_iff.mpr h).apply y).congr (Eventually.of_forall fun c => ?_)
  exact congrArg (fun X => logTrapβ d X.1 X.2.1 X.2.2 w v u y) (cx c)

namespace Sound

variable (m : Sound p q a b r d) (g : Window a b X) (h : Band p w) (k : Band p v) (l : Band q u)
include m g h k l

theorem band : Band q (T r d X w v u) :=
  (m.strand (.const g) (.const h) (.const k) (.const l)).band _ zero_mem_delta

theorem line (i) :
    Strand q (fun t => T r d (X + t • mon (2 * max p q) • dir X i) w v u) :=
  m.strand (.line g m.config.pos _ i) (.const h) (.const k) (.const l)

theorem der (i) :
    HasDifZ (fun X => T r d X w v u) X (dir X i) (T r (i::d) X w v u) := by
  have s := m.line g h k l i
  have f := ((hasDifZ_line_iff (f := fun X => T r d X w v u)).mp
    (dot s.arc s.soft)).dir_smul (mon (2 * max p q))⁻¹
  rw [inv_smul_smul₀ (mon_pos _).ne'] at f
  rw [step_der f]
  exact f

theorem line_der (i) :
    HasDifZ (fun t => T r d (X + t • mon (2 * max p q) • dir X i) w v u)
      0 (mon (2 * max p q))⁻¹ (T r (i::d) X w v u) := by
  simpa only [smul_eq_mul, mul_one, inv_smul_smul₀ (mon_pos _).ne'] using
    (hasDifZ_line_iff.mpr ((m.der g h k l i).dir_smul (mon (2 * max p q)))).dir_smul
      (mon (2 * max p q))⁻¹

omit g h k l

theorem cons (i) : Sound p q a b r (i::d) where
  config := m.config
  strand := by
    intro F w v u g h k l
    refine ⟨?_, fun x hx => ?_⟩
    · intro y
      refine arc_of_hasDifZ
        (fun x hx => (m.der (g.Win hx) (h.band x hx) (k.band x hx) (l.band x hx) i).apply y) ?_
      filter_upwards [eventually_high_nhdsZ (2 * max p q)] with s hs
      rw [sub_zero] at hs
      exact (m.strand (g.shift m.config.pos (.const s) (fun _ _ => hs) i) h k l).arc.apply y
    · exact (m.line (g.Win hx) (h.band x hx) (k.band x hx) (l.band x hx) i).band_der
        (m.line_der (g.Win hx) (h.band x hx) (k.band x hx) (l.band x hx) i)
  price := by
    intro X w v u α β γ g h k l A B C
    have s := m.line g h k l i
    rw [List.length_cons, Nat.cast_add, Nat.cast_one,
      show α + β + γ-2 * (d.length + 1) * max p q = α + β + γ-2 * d.length * max p q+ -(2 * max p q) by ring]
    exact Tests.der s.arc s.soft (m.line_der g h k l i)
      (fun t ht => m.price ((Lane.line g m.config.pos q i).Win ht) h k l A B C) (by zprice [])

end Sound

theorem Config.sound (c : Config p q a b r) (d) : Sound p q a b r d := by
  induction d with
  | nil => exact Sound.nil c
  | cons i d ih => exact ih.cons i

/-! ### Consequences -/

@[expose] def Good (X : Z) : Prop := X.1 ≠ 0 ∧ X.2.1 ≠ 0

theorem Good.win (g : Good X) : ∃ a b, Window a b X :=
  let ⟨_, a⟩ := exists_exact g.1
  let ⟨_, b⟩ := exists_exact g.2
  ⟨_, _, a, b⟩

theorem Good.near (g : Good X) : ∀ᶠ Y in nhdsZ X, Good Y :=
  (HolAt.id.fst.contAtZ.tendsto.eventually (nz g.1)).and
    (HolAt.id.snd.fst.contAtZ.tendsto.eventually (nz g.2))

theorem cfg_hi (hp : 0 ≤ p) (a b) (r) : ∀ᶠ q in atTop, Config p q a b r := by
  obtain ⟨t, h⟩ := exists_price r
  filter_upwards [eventually_ge_atTop (p-a + b-t), eventually_ge_atTop 0] with q e hq
  exact ⟨hp, hq, h.mono (by linarith)⟩

section
variable {A : Type} [AddCommGroup A] [Module K A] [Prices A] [Arcs A] [Cart A]

variable {x : A} {f : A → Z}

theorem local_lane (hf : HolAt f x) (g : Window a b (f x)) (p q) :
    ∀ᶠ z in micros x, Lane p q a b (fun t => f (z t)) := by
  filter_upwards [local_slack hf.fst g.s (2 * p), local_slack hf.snd.fst g.t (2 * p),
    germ.mp hf.snd.snd, change_small hf.snd.snd (2 * max p q)] with z s t e h
  exact ⟨s, t, e, h⟩

theorem spray_T {w v u : A → Y → KC} (hf : HolAt f x) (g : Good (f x))
    (h : Spray w x) (k : Spray v x) (l : Spray u x) (r d) :
    Spray (fun x => T r d (f x) (w x) (v x) (u x)) x := by
  obtain ⟨a, b, e⟩ := g.win
  obtain ⟨p, hp, i, j⟩ := ((eventually_ge_atTop 0).and (h.bands.and k.bands)).exists
  obtain ⟨q, c, m⟩ := ((cfg_hi hp a b r).and l.bands).exists
  refine ⟨germ.mpr ?_, q, ?_⟩
  · filter_upwards [local_lane hf e p q, germ.mp h.hol, germ.mp k.hol, germ.mp l.hol,
      samples i, samples j, samples m] with z a h k l i j m
    exact ((c.sound d).strand a ⟨h, i⟩ ⟨k, j⟩ ⟨l, m⟩).arc
  · filter_upwards [local_exact hf.fst e.s, local_exact hf.snd.fst e.t, i, j, m] with y s t i j m
    exact (c.sound d).band ⟨s, t⟩ i j m

end

theorem spr (h : SoftZ w) (k : SoftZ v) (l : SoftZ u) (g : Good X) (r d) :
    Spray (fun z => T r d z w v u) X :=
  spray_T .id g (.const h) (.const k) (.const l) r d

theorem der (h : SoftZ w) (k : SoftZ v) (l : SoftZ u) (g : Good X) (r d i) :
    HasDifZ (fun X => T r d X w v u) X (dir X i) (T r (i::d) X w v u) :=
  have e := (spr h k l g r d).der (dir X i)
  step_der e ▸ e

theorem spr_std (h : SoftZ w) (k : SoftZ v) (l : SoftZ u) (g : Good X) (d) :
    Spray (fun X => logTrapβ d X.1 X.2.1 X.2.2 w v u) X := by
  simpa only [T_one] using spr h k l g 1 d

theorem log_soft (h : SoftZ w) (k : SoftZ v) (l : SoftZ u) (sn : s ≠ 0) (tn : t ≠ 0) (d θ) :
    SoftZ (logTrapβ d s t θ w v u) :=
  (spr_std h k l (X := (s, t, θ)) ⟨sn, tn⟩ d).soft

section
variable (h : Band p w) (k : Band p v) (l : Band q u)
  (hp : 0 ≤ p) (hq : 0 ≤ q) (sn : s ≠ 0) (tn : t ≠ 0) (rate : Price (p-q) (s/t))
include hp hq sn tn rate

theorem matched (θ) :
    ∃ a b, Window a b (s, t, θ) ∧ Config p q a b 1 :=
  let ⟨_, _, e⟩ := Good.win (X := (s, t, θ)) ⟨sn, tn⟩
  ⟨_, _, e, hp, hq, (ratio e).mpr (by simpa)⟩

include h k l

theorem log_band (d θ) : Band q (logTrapβ d s t θ w v u) := by
  obtain ⟨_, _, e, c⟩ := matched hp hq sn tn rate θ
  simpa only [T_one] using (c.sound d).band e h k l

theorem log_norm (A : Price a (knorm2 w)) (B : Price b (knorm2 v)) (C : Price c (knorm2 u))
    (d : List TrapD) (θ) :
    Price (a + b + c-2 * d.length * max p q) (knorm2 (logTrapβ d s t θ w v u)) := by
  obtain ⟨_, _, e, m⟩ := matched hp hq sn tn rate θ
  simpa only [T_one] using
    ((m.sound d).price e h k l A B C).norm ((m.sound d).band e h k l).softZ

theorem log_price (A : Price a w) (B : Price b v) (C : Price c u) (d : List TrapD) (θ) :
    Price (a + b + c-2 * d.length * max p q-2 * (p + q)) (logTrapβ d s t θ w v u) :=
  (oprice (log_band h k l hp hq sn tn rate d θ)
    (log_norm h k l hp hq sn tn rate (iprice h A) (iprice k B) (iprice l C) d θ)).mono (by linarith)

end

/-- Enter a lane from relative width control. -/
theorem setup {s t θ : K → K} (h : Arc s) (k : Arc t) (l : Arc θ) (hp : 0 ≤ p) (hq : 0 ≤ q)
    (rate : Price (p-q) (s 0/t 0)) (e : ∀ x ∈ delta, High (2 * p) (s x/s 0 - 1))
    (f : ∀ x ∈ delta, High (2 * p) (t x/t 0 - 1))
    (g : ∀ x ∈ delta, High (2 * max p q) (θ x - θ 0)) :
    ∃ a b, Lane p q a b (fun x => (s x, t x, θ x)) ∧ Config p q a b 1 := by
  obtain ⟨a, s'⟩ := slack h (by linarith) e
  obtain ⟨b, t'⟩ := slack k (by linarith) f
  have i : Lane p q a b (fun x => (s x, t x, θ x)) := ⟨s', t', l, g⟩
  exact ⟨_, _, i, hp, hq, (ratio (i.Win zero_mem_delta)).mpr (by simpa)⟩

/-! ### Word calculus -/

theorem step_zero (X i) : step X i 0 = X := by simp [step]

theorem Good.step_near (g : Good X) (i) : ∀ᶠ t in nhdsZ 0, Good (step X i t) := by
  have h : HolAt (step X i) 0 := .add (.const _) ((HolAt.id).smul (.const _))
  exact h.contAtZ.tendsto.eventually ((step_zero ..).symm ▸ g.near)

theorem dir_step {i j} (n : i ≠ j) (X t) : dir (step X i t) j = dir X j := by
  cases i <;> cases j <;> simp_all [step, dir, TrapD.field]

section
variable (h : SoftZ w) (k : SoftZ v) (l : SoftZ u) (g : Good X)
include h k l g

theorem mixed {i j} (n : i ≠ j) (r d y) :
    difZ (fun Y => difZ (fun Z => T r d Z w v u y) Y (dir X j)) X (dir X i)
      = T r (i::j::d) X w v u y := by
  apply HasDifZ.difZ
  apply ((der h k l g r (j::d) i).apply y).congr_line
  filter_upwards [g.step_near i] with t e
  rw [←dir_step n X t]
  exact ((der h k l e r d j).apply y).difZ.symm

theorem perm (r) {d d' : List TrapD} (e : d.Perm d') :
    T r d X w v u = T r d' X w v u := by
  induction e generalizing X with
  | nil => rfl
  | trans _ _ ih ik => exact (ih g).trans (ik g)
  | cons i _ ih =>
    apply (der h k l g r _ i).uniq
    exact (der h k l g r _ i).congr (g.near.mono fun _ e => (ih e).symm)
  | swap j i d =>
    rcases eq_or_ne i j with rfl|n
    · rfl
    funext y
    rw [←mixed h k l g n, ←mixed h k l g (Ne.symm n)]
    exact ((spr h k l g r d).hol.apply y).difZ_comm _ _

theorem combo (r d) (a b c : K) :
    HasDifZ (fun X => T r d X w v u) X (a • dir X .s + b • dir X .t + c • dir X .angle)
      (a • T r (.s::d) X w v u + b • T r (.t::d) X w v u + c • T r (.angle::d) X w v u) := by
  have s := spr h k l g r d
  apply s.check
  intro y
  have R := s.hol.apply y
  refine (R.hasDifZ _).congr_value ?_
  simp only [R.difZ_dir_add, ((der h k l g r d _).apply y|>.dir_smul _).difZ, Pi.add_apply,
    Pi.smul_apply]

end

@[expose] def Tlinear (r : K) (d : List TrapD) (X : Z) :=
  logTrapβLinear d (r * X.1) X.2.1 X.2.2

theorem Tl (r d X w v u) : Tlinear r d X w v u = T r d X w v u := rfl

section
variable {w v u : K → Y → KC} {x j : K} {w' v' u' : Y → KC}
  (h : Spray w x) (k : Spray v x) (l : Spray u x) (f : HolAt F x) (g : Good (F x))
  (dw : HasDifZ w x j w') (dv : HasDifZ v x j v') (du : HasDifZ u x j u')
include h k l f g dw dv du

theorem vary {r d m}
    (e : HasDifZ (fun y => T r d (F y) (w x) (v x) (u x)) x j m) :
    HasDifZ (fun y => T r d (F y) (w y) (v y) (u y)) x j
      (T r d (F x) w' (v x) (u x) + T r d (F x) (w x) v' (u x) + T r d (F x) (w x) (v x) u' + m) := by
  simp only [add_assoc]
  refine Spray.vary (fun y => ((Tlinear r d (F y)).flip (v y)).flip (u y))
    (fun i => spray_T f g i k l r d) h dw ?_
  refine Spray.vary (fun y => (Tlinear r d (F y) (w x)).flip (u y))
    (fun i => spray_T f g (.const h.soft) i l r d) k dv ?_
  exact Spray.vary (fun y => Tlinear r d (F y) (w x) (v x))
    (fun i => spray_T f g (.const h.soft) (.const k.soft) i r d) l du e

theorem chain {e} (df : HasDifZ F x j e) (r d) :
    HasDifZ (fun y => T r d (F y) (w y) (v y) (u y)) x j
      (T r d (F x) w' (v x) (u x) + T r d (F x) (w x) v' (u x) + T r d (F x) (w x) (v x) u' +
      (e.1/(F x).1) • T r (.s::d) (F x) (w x) (v x) (u x) +
      (e.2.1/(F x).2.1) • T r (.t::d) (F x) (w x) (v x) (u x) +
      e.2.2 • T r (.angle::d) (F x) (w x) (v x) (u x)) := by
  have c := combo h.soft k.soft l.soft g r d (e.1/(F x).1) (e.2.1/(F x).2.1) e.2.2
  rw [show _ • dir _ _ + _ + _ = e from ?_] at c
  · simpa only [add_assoc] using vary h k l f g dw dv du
      ((spr h.soft k.soft l.soft g r d).follow f df c)
  · ext <;> simp [dir, TrapD.field, g.1, g.2]

end

theorem arc_chain {s t θ : K → K} {w v u : K → Y → KC} {x : K}
    (h : Arc w) (k : Arc v) (l : Arc u) (f : Arc s) (g : Arc t) (i : Arc θ)
    (ws : ∀ z ∈ delta, SoftZ (w z)) (vs : ∀ z ∈ delta, SoftZ (v z))
    (us : ∀ z ∈ delta, SoftZ (u z)) (hx : x ∈ delta) (sn : s x ≠ 0) (tn : t x ≠ 0) (r d c) :
    let F := fun e => T r e (s x, t x, θ x)
    HasDifZ (fun z => T r d (s z, t z, θ z) (w z) (v z) (u z)) x c
      (F d (difZ w x c) (v x) (u x) +
       F d (w x) (difZ v x c) (u x) +
       F d (w x) (v x) (difZ u x c) +
       (difZ s x c / s x) • F (.s :: d) (w x) (v x) (u x) +
       (difZ t x c / t x) • F (.t :: d) (w x) (v x) (u x) +
       difZ θ x c • F (.angle :: d) (w x) (v x) (u x)) :=
  have a := Spray.arc h ws hx
  have b := Spray.arc k vs hx
  have m := Spray.arc l us hx
  chain a b m ((f.pair (g.pair i)).atZ hx) ⟨sn, tn⟩ (a.der _) (b.der _) (m.der _)
    ((f.hasDifZ hx c).pair ((g.hasDifZ hx c).pair (i.hasDifZ hx c))) r d

end

section
open scoped ZoomCalc.KGrow
open Ultra Set Filter
open scoped FastAdd
set_option linter.unusedSectionVars false

variable [Zoom] [ModeTheory] [RotateTheory] [IntegrationTheory] [GenericTheory] [KIPTheory]
  [ArcTheory] [RenderIntegrationTheory] [ElemTheory] [FourierTheory] [PhaseTheory]
  [LinChangeTheory] [PolarTheory]

variable {w v u z V : Y → KC} {s t : K} {p q : ℝ}
variable {X : Z} {d : List TrapD} {i : TrapD}

theorem transfer {A : Type} [AddCommGroup A] [Module K A] [Prices A]
    [PriceGroup A] [PriceSMul K A]
    {f g : Z → A} {Y} {j} {u v : A}
    (df : HasDifZ f X (dir X i) u) (dg : HasDifZ g Y (dir Y j) v)
    (e : ∀ᶠ t in nhdsZ 0, f (step X i t) = g (step Y j t)) : u = v :=
  (df.congr_line e).uniq dg

@[expose] def swap (X : Z) : Z := (X.2.1, X.1, X.2.2)

theorem swap_step (X i t) : swap (step X i t) = step (swap X) i.swap t := by cases i <;> rfl

@[expose] def turn (X : Z) (a : K) : Z := (X.1, X.2.1, X.2.2 + a)

theorem turn_step (X i t a) : turn (step X i t) a = step (turn X a) i t := by
  cases i <;> simp [step, dir, turn, TrapD.field, add_right_comm]

theorem drot {A : Type} [AddCommGroup A] [Module K A] [Prices A] [Arcs A] [Cart A]
    {f : A → Y → KC} {x c}
    (h : Spray f x) (df : HasDifZ f x c u) (a) :
    HasDifZ (fun t => qRot a (f t)) x c (qRot a u) := by
  apply hasDifZ_line_iff.mp
  have i : Spray (fun t : K => f (x + t • c)) 0 :=
    Spray.comp (by simpa) (.add (.const _) (.smul .id (.const _)))
  simpa using rchain i (.const a) (hasDifZ_line_iff.mpr df) (.const a)

theorem fixed_angle (n : i ≠ .angle) (X t) : (step X i t).2.2 = X.2.2 := by
  cases i <;> simp_all [step, dir, TrapD.field]

section
variable (h : SoftZ w) (k : SoftZ v) (l : SoftZ u) (g : Good X)
include h k l g

theorem der_ip (m : SoftZ z) (r d i) :
    HasDifZ (fun X => kip2 z (T r d X w v u)) X (dir X i) (kip2 z (T r (i::d) X w v u)) :=
  ((Spray.const m).kip (spr h k l g r d) (.const z) (der h k l g r d i)).congr_value (by simp)

theorem adj (m : SoftZ z) (r d) :
    kip2 z (T r d X w v u) = kip2 (T r d X v w z) u := by
  induction d generalizing X with
  | nil => exact single_adj h k l m g.2 _ _
  | cons i d ih =>
    apply transfer (der_ip h k l g m r d i)
      (((spr k h m g r d).kip (.const l) (der k h m g r d i) (.const u)).congr_value (by simp))
    exact (g.step_near i).mono fun _ e => ih e

theorem exchange (m : SoftZ z) (d) :
    kip2 z (T 1 d X w v u) = kip2 v (T 1 (d.map TrapD.swap) (swap X) u z w) := by
  induction d generalizing X with
  | nil => simpa only [T_one, List.map_nil] using! single_swap h k l m g.1 g.2 X.2.2
  | cons i d ih =>
    rw [List.map_cons]
    apply transfer (der_ip h k l g m 1 d i)
      (der_ip l m h (X := swap X) ⟨g.2, g.1⟩ k 1 _ _)
    exact (g.step_near i).mono fun _ e => by rw [ih e, swap_step]

theorem orth {F} (e : KOrth F) (r d) :
    T r d X (w ∘ F) (v ∘ F) (u ∘ F) = T r d X w v u ∘ F := by
  unfold Function.comp
  induction d generalizing X with
  | nil => exact single_orth h k l g.2 e _ _
  | cons i d ih =>
    funext y
    apply transfer
      ((der (soft_orth h e) (soft_orth k e) (soft_orth l e) g r d i).apply y)
      ((der h k l g r d i).apply (F y))
    exact (g.step_near i).mono fun _ a => congrFun (ih a) y

theorem rotation (r d a) :
    qRot a (T r d X w v u) = T r d (turn X a) (qRot a w) (qRot a v) (qRot a u) := by
  induction d generalizing X with
  | nil => exact single_rot h k l g.2 _ _ a
  | cons i d ih =>
    apply transfer (drot (spr h k l g r d) (der h k l g r d i) a)
      (der (rsoft h a) (rsoft k a) (rsoft l a) (X := turn X a) ⟨g.1, g.2⟩ r d i)
    exact (g.step_near i).mono fun _ e => by rw [ih e, turn_step]

theorem stretch_both {c} (n : c ≠ 0) (r d) :
    T r d (stretchZ c c X) w v u =
      T r d X w v u + (if d = [] then K.log c • kip2 v w • u else 0) := by
  induction d generalizing X with
  | nil =>
    simp only [ite_true, T, stretchZ, logTrapβ_nil, mul_left_comm r c]
    exact single_mul h k l g.2 n _ _
  | cons i d ih =>
    rw [ite_eq_right (by simp)]
    apply transfer (der h k l (X := stretchZ c c X) ⟨mul_ne_zero n g.1, mul_ne_zero n g.2⟩ r d i)
      ((der h k l g r d i).add (.const (if d = [] then K.log c • kip2 v w • u else 0)))
    exact (g.step_near i).mono fun _ e => by rw [←stretch_step, ih e]

theorem stretch_source {c} (n : c ≠ 0) (f : .angle ∉ d) (r) :
    T r d (stretchZ 1 c X) w v u =
      T r d X (stretch X.2.2 c w) (stretch X.2.2 c v) u := by
  induction d generalizing X with
  | nil =>
    simp only [T, stretchZ, logTrapβ_nil, one_mul]
    exact single_stretch h k _ _ _ _ _
  | cons i d ih =>
    rw [List.mem_cons, not_or] at f
    apply transfer (der h k l (X := stretchZ 1 c X)
        ⟨mul_ne_zero one_ne_zero g.1, mul_ne_zero n g.2⟩ r d i)
      (der (stretch_s h _ _) (stretch_s k _ _) l g r d i)
    exact (g.step_near i).mono fun _ e => by
      rw [←stretch_step, ih e f.2, fixed_angle (Ne.symm f.1)]

end

@[expose] def mirror (X : Z) : Z := (X.1, X.2.1, -X.2.2)
@[expose] def sgn (i : TrapD) : K := if i = .angle then -1 else 1

theorem mirror_step (X i t) :
    mirror (step X i t) = mirror X + t • sgn i • dir (mirror X) i := by
  cases i <;> simp [mirror, step, dir, TrapD.field, sgn, Prod.ext_iff]
  exact add_comm ..

@[expose] def parity (d : List TrapD) : K := (-1) ^ d.count .angle

theorem parity_step (i d) : parity (i::d) = parity d * sgn i := by
  cases i <;> simp [parity, sgn, pow_succ]

theorem phase_split {b} (i : IntK b) :
    qRot (K.pi * b) = qRot 0 ∨ qRot (K.pi * b) = qRot K.pi := by
  let a := K.pi * b
  have ca : K.cos (a + a) = 1 := by
    rw [show a + a = 0 + 2 * K.pi * b by unfold a; ring, PeriodicAngle.cos 0 i, K.cos_zero]
  rw [K.cos_add] at ca
  have s := K.sin_sq_add_cos_sq a
  have z : K.sin a = 0 := by nlinarith
  rw [z] at s
  change qRot a = _ ∨ qRot a = _
  rcases sq_eq_one_iff.mp (by simpa using s : K.cos a ^2 = 1) with c|c
  · left; unfold qRot phaseRot; simp [c, z]
  · right; unfold qRot phaseRot; simp [c, z]

section
variable (h : SoftZ w) (k : SoftZ v) (l : SoftZ u) (g : Good X)
include h k l g

theorem mirror_T (r d) :
    T r d X (fun y => conj (w y)) (fun y => conj (v y)) (fun y => conj (u y)) =
      parity d • (fun y => conj (T r d (mirror X) w v u y)) := by
  induction d generalizing X with
  | nil =>
    rw [show parity [] = 1 by simp [parity], one_smul]
    exact single_conj h k l g.2 _ _
  | cons i d ih =>
    funext y
    apply ((der h.conj k.conj l.conj g r d i).apply y).uniq
    rw [Pi.smul_apply, parity_step, mul_smul]
    apply (((((der h k l (X := mirror X) ⟨g.1, g.2⟩ r d i).apply y).linear flipC).dir_smul
      (sgn i)).const_smul (parity d)).congr_line
    filter_upwards [g.step_near i] with t e
    rw [←mirror_step]
    exact (congrFun (ih e) y).symm

theorem period (r d) {b} (i : IntK b) :
    T r d (turn X (K.pi * b)) w v u = T r d X w v u := by
  let a := K.pi * b
  have e := rotation h k l g r d a
  have m := (spr h k l g r d).soft
  rcases (show qRot a = qRot 0 ∨ qRot a = qRot K.pi from phase_split i) with p|p
  · rw [p, r0 m, r0 h, r0 k, r0 l] at e
    exact e.symm
  · rw [p, rpi m, rpi h, rpi k, rpi l] at e
    have o := orth h k l (X := turn X a) ⟨g.1, g.2⟩ minus r d
    unfold Function.comp at o
    funext y
    simpa only [neg_neg] using (congrFun (e.trans o) (-y)).symm

end

/-! ### Recursion formulas -/

/-- Width generator in the θ frame. -/
@[expose] def pump (θ : K) (w : Y → KC) : Y → KC :=
  qRot θ (qDilGen (qRot (-θ) w))

theorem pump_s (h : SoftZ w) (θ) : SoftZ (pump θ w) :=
  rsoft (dgen (rsoft h _)) _

theorem pump_b (h : Band p w) (pos : 0 ≤ p) (θ) : Band p (pump θ w) :=
  rb (dgen_band (rb h pos _)) pos _

theorem stretch_one (h : SoftZ w) (θ) : stretch θ 1 w = w := by
  rw [stretch, qDil_one, rneg' h]

theorem stretch_spr (h : SoftZ w) (θ) : Spray (fun c => stretch θ c w) 1 :=
  ((Spray.const (rsoft h (-θ))).dil .id one_ne_zero).rot (.const θ)

theorem stretch_der (h : SoftZ w) (θ) :
    HasDifZ (fun c => stretch θ c w) 1 1 (pump θ w) :=
  drot ((Spray.const (rsoft h (-θ))).dil .id one_ne_zero) (dder_one (rsoft h (-θ))) θ

theorem R_zero (h : SoftZ w) : HasDifZ (fun a => qRot a w) 0 1 (qRotGen w) := by
  simpa only [r0 (rgen h)] using rder h 0

theorem near_one : ∀ᶠ t : K in nhdsZ 0, 1 + t ≠ 0 := by
  have h : HolAt (fun t : K => 1 + t) 0 := .add (.const _) .id
  exact h.contAtZ.tendsto.eventually (nz (by simp))

theorem turn_eq (X a) : turn X a = X + a • dir X .angle := by
  simp [turn, dir, TrapD.field, Prod.ext_iff]

section
variable (h : SoftZ w) (k : SoftZ v) (l : SoftZ u) (g : Good X)
include h k l g

theorem t_rec (f : .angle ∉ d) (r) :
    T r (.t::d) X w v u =
      T r d X (pump X.2.2 w) v u + T r d X w (pump X.2.2 v) u := by
  have z a b : T r d X a b 0 = 0 := map_zero (Tlinear r d X a b)
  let θ := X.2.2
  have e := vary (stretch_spr h θ) (stretch_spr k θ) (.const l) (.const X) g
    (stretch_der h θ) (stretch_der k θ) (.const u) (r := r) (d := d) (.const _)
  rw [z, add_zero, add_zero, stretch_one h, stretch_one k] at e
  apply (der h k l g r d .t).uniq
  apply e.congr_line
  filter_upwards [near_one] with t n
  have c : X + t • dir X .t = stretchZ 1 (1 + t) X := by
    simp [dir, TrapD.field, stretchZ, Prod.ext_iff, add_mul]
  rw [smul_eq_mul, mul_one, c, stretch_source h k l g n f]

theorem angle_sum (r d) :
    qRotGen (T r d X w v u) =
      T r d X (qRotGen w) v u + T r d X w (qRotGen v) u + T r d X w v (qRotGen u) +
      T r (.angle::d) X w v u := by
  let f := fun c : K => X + c • dir X .angle
  have z : f 0 = X := step_zero ..
  have a : HolAt f 0 := .add (.const _) (.smul .id (.const _))
  have i : HasDifZ (fun y => T r d (f y) (qRot 0 w) (qRot 0 v) (qRot 0 u)) 0 1
      (T r (.angle::d) X w v u) := by
    rw [r0 h, r0 k, r0 l]
    exact hasDifZ_line_iff.mpr (der h k l g r d .angle)
  have e := vary ((Spray.const h).rot .id) ((Spray.const k).rot .id)
    ((Spray.const l).rot .id) a (by rwa [z]) (R_zero h) (R_zero k) (R_zero l) i
  rw [z, r0 h, r0 k, r0 l] at e
  apply (R_zero (spr h k l g r d).soft).uniq
  apply e.congr
  exact Eventually.of_forall fun y => by
    beta_reduce; rw [rotation h k l g, turn_eq]

theorem angle_rec (r d) :
    T r (.angle::d) X w v u =
      qRotGen (T r d X w v u) -
      T r d X (qRotGen w) v u - T r d X w (qRotGen v) u - T r d X w v (qRotGen u) := by
  rw [angle_sum h k l g]
  abel

theorem s_rec (r d) :
    T r (.s::d) X w v u = (if d=[] then kip2 v w • u else 0) - T r (.t::d) X w v u := by
  rw [eq_sub_iff_add_eq]
  have e := combo h k l g r d 1 1 0
  simp only [one_smul, zero_smul, add_zero] at e
  let m := if d=[] then kip2 v w • u else 0
  funext y
  apply (e.apply y).uniq
  have j : HasDifZ K.log 1 1 1 := by simpa using (HasDifZ.id (v := (1:K))).log one_ne_zero
  have R := (HasDifZ.const (T r d X w v u y)).add (j.smul (.const (m y)))
  rw [zero_add, one_smul, smul_zero, add_zero] at R
  apply R.congr_line
  filter_upwards [near_one] with t n
  have c : X + t • (dir X .s + dir X .t) = stretchZ (1 + t) (1 + t) X := by
    simp [dir, TrapD.field, stretchZ, Prod.ext_iff, add_mul]
  rw [smul_eq_mul, mul_one, c, stretch_both h k l g n]
  unfold m
  split <;> simp

end

/-! ### Centered traps -/

@[expose] def C (d : List TrapD) (X : Z) := qCenterβ d X.1 X.2.1 X.2.2

theorem C_angle (i : .angle ∈ d) (X w v u) : C d X w v u = T 1 d X w v u := by
  have a : d ≠ [] := by rintro rfl; simp at i
  have b : d ≠ [.t] := by rintro rfl; simp at i
  simp [C, qCenterβ, T_one, qAt, a, b]

theorem act_sub (θ V W u) :
    qAct θ (V-W) u = qAct θ V u - qAct θ W u :=
  map_sub ((qActLinear θ).flip u) _ _

theorem center_nil (h : SoftZ w) (k : SoftZ v) (l : SoftZ u) (n : t ≠ 0) (s θ) :
    qCenterβ [] s t θ w v u = qAct θ (qCPot s t θ w v) u := by
  rw [qCenterβ, logTrapβ_nil, logTrap_qAct, ←act_const l θ, ←pot_zero h k n s, ←act_sub]
  rfl

section
variable (h : SoftZ w) (k : SoftZ v) (l : SoftZ u) (g : Good X)
include h k l g

theorem s_zero (d) : T 0 (.s::d) X w v u = 0 := by
  apply (der h k l g 0 d .s).uniq
  apply hasDifZ_line_iff.mp
  exact (HasDifZ.const (T 0 d X w v u)).congr (.of_forall (by simp [T, dir, TrapD.field]))

theorem at_zero (f : .angle ∉ d) :
    T 0 d X w v u = qAt d X.2.1 X.2.2 w v • u := by
  match d with
  | [] =>
    rw [T, zero_mul, logTrapβ_nil, logTrap_qAct, ←pot_zero h k g.2 0, ←act_const l X.2.2]
    exact congrArg (fun V => qAct _ V u) (funext fun y => by simp [qPot])
  | .angle :: _ => simp at f
  | .s :: d => simp [s_zero h k l g, qAt]
  | .t :: d =>
    have e := s_rec h k l g 0 d
    rw [s_zero h k l g, eq_comm, sub_eq_zero] at e
    rw [←e]
    cases d <;> simp [qAt]

theorem center (f : .angle ∉ d) : C d X w v u = T 1 d X w v u - T 0 d X w v u := by
  rw [T_one, at_zero h k l g f]; rfl

theorem c_s (f : .angle ∉ d) :
    C (.s::d) X w v u = -C (.t::d) X w v u := by
  rw [center h k l g (by simpa), center h k l g (by simpa), s_rec h k l g, s_rec h k l g]
  abel

theorem c_t (f : .angle ∉ d) :
    C (.t::d) X w v u =
      C d X (pump X.2.2 w) v u + C d X w (pump X.2.2 v) u := by
  rw [center h k l g (by simpa), center (pump_s h _) k l g f, center h (pump_s k _) l g f,
    t_rec h k l g f, t_rec h k l g f, add_sub_add_comm]

theorem c_rot (d a) :
    qRot a (C d X w v u) = C d (turn X a) (qRot a w) (qRot a v) (qRot a u) := by
  by_cases f : .angle ∈ d
  · rw [C_angle f, C_angle f, rotation h k l g]
  · have m : Good (turn X a) := ⟨g.1, g.2⟩
    rw [center h k l g f, center (rsoft h _) (rsoft k _) (rsoft l _) m f,
      qRot_sub_state, rotation h k l g, rotation h k l g]

theorem c_soft (d) : SoftZ (C d X w v u) :=
  (log_soft h k l g.1 g.2 d X.2.2).sub (l.const_smul (qAt d X.2.1 X.2.2 w v))

end

theorem c_arc {w v u : K → Y → KC} {F} {a b}
    (h : Strand p w) (k : Strand p v) (l : Strand q u)
    (g : Lane p q a b F) (m : Config p q a b 1) (d) :
    Arc (fun x => C d (F x) (w x) (v x) (u x)) := by
  have j := ((m.sound d).strand g h k l).arc
  by_cases f : .angle ∈ d
  · exact j.congr fun _ _ => (C_angle f ..).symm
  have n : Config p q a b 0 := ⟨m.pos, m.nonneg, .zero⟩
  have i := ((n.sound d).strand g h k l).arc
  exact Arc.congr (fun y => (j.apply y).sub (i.apply y)) fun x e =>
    (center (h.soft x e) (k.soft x e) (l.soft x e)
      (X := F x) ⟨(g.Win e).s.low.ne_zero, (g.Win e).t.low.ne_zero⟩ f).symm

theorem rgen_sub (h : SoftZ w) (k : SoftZ v) :
    qRotGen (w-v) = qRotGen w - qRotGen v :=
  (R_zero (h.sub k)).uniq (((R_zero h).sub (R_zero k)).congr
    (.of_forall fun _ => (qRot_sub_state ..).symm))

/-- Chain-rule response in covariant form. -/
@[expose] def response (F : List TrapD → Z → (Y → KC) → (Y → KC) → (Y → KC) → Y → KC)
    (d : List TrapD) (X : Z) (w v u w' v' u' : Y → KC) (a b c : K) :=
  F d X (w'-c • qRotGen w) v u +
  F d X w (v'-c • qRotGen v) u +
  F d X w v (u'-c • qRotGen u) +
  a • F (.s::d) X w v u + b • F (.t::d) X w v u +
  c • qRotGen (F d X w v u)

theorem response_T (h : SoftZ w) (k : SoftZ v) (l : SoftZ u) (g : Good X) (r d w' v' u' a b c) :
    response (T r) d X w v u w' v' u' a b c =
      T r d X w' v u + T r d X w v' u + T r d X w v u' +
        a • T r (.s::d) X w v u + b • T r (.t::d) X w v u + c • T r (.angle::d) X w v u := by
  rw [angle_rec h k l g, response]
  simp only [smul_sub, ←Tl, map_sub, map_smul, LinearMap.sub_apply, LinearMap.smul_apply]
  abel

theorem soft_sub (h : SoftZ w) (k : SoftZ v) : SoftZ (w-v) := h.sub k

theorem response_C {w' v' u'} (h : SoftZ w) (k : SoftZ v) (l : SoftZ u) (g : Good X)
    (h' : SoftZ w') (k' : SoftZ v') (l' : SoftZ u') (f : .angle ∉ d) (a b c) :
    response C d X w v u w' v' u' a b c =
      response (T 1) d X w v u w' v' u' a b c - response (T 0) d X w v u w' v' u' a b c := by
  unfold response
  rw [center (soft_sub h' (soft_scale (rgen h) _)) k l g f,
    center h (soft_sub k' (soft_scale (rgen k) _)) l g f,
    center h k (soft_sub l' (soft_scale (rgen l) _)) g f, center h k l g f,
    center h k l g (by simpa), center h k l g (by simpa),
    rgen_sub (spr h k l g _ _).soft (spr h k l g _ _).soft]
  simp only [smul_sub, sub_add_sub_comm]

theorem c_chain {s t θ : K → K} {w v u : K → Y → KC} {x : K}
    (h : Arc w) (k : Arc v) (l : Arc u) (f : Arc s) (g : Arc t) (i : Arc θ)
    (ws : ∀ z ∈ delta, SoftZ (w z)) (vs : ∀ z ∈ delta, SoftZ (v z))
    (us : ∀ z ∈ delta, SoftZ (u z)) (hx : x ∈ delta) (sn : s x ≠ 0) (tn : t x ≠ 0)
    (j : .angle ∉ d) (c) :
    HasDifZ (fun z => C d (s z, t z, θ z) (w z) (v z) (u z)) x c
      (response C d (s x, t x, θ x) (w x) (v x) (u x) (difZ w x c) (difZ v x c) (difZ u x c)
        (difZ s x c / s x) (difZ t x c / t x) (difZ θ x c)) := by
  have b : Good (s x, t x, θ x) := ⟨sn, tn⟩
  rw [response_C (ws x hx) (vs x hx) (us x hx) b
    ((Spray.arc h ws hx).jet _).2 ((Spray.arc k vs hx).jet _).2 ((Spray.arc l us hx).jet _).2 j,
    response_T (ws x hx) (vs x hx) (us x hx) b, response_T (ws x hx) (vs x hx) (us x hx) b]
  have m := arc_chain h k l f g i ws vs us hx sn tn
  apply ((m 1 d c).sub (m 0 d c)).congr
  filter_upwards [mem_nhdsZ.mpr (WideZ.delta.near hx),
    ((f.pair (g.pair i)).atZ hx).contAtZ.tendsto.eventually b.near] with z e a
  exact (center (ws z e) (vs z e) (us z e) a j).symm

/-! ### Closure recursion

If a class of families of states is closed under +, −, basic traps, a
scalar mass correction and the generators, then it is closed under all
differentiated traps. We use this both for liftability and for frequency
bounds.
-/

variable {α : Type} {S : Set α} {F : α → Z}

structure Stable (P : (α → Y → KC) → Prop) (S : Set α) (F : α → Z) : Prop where
  good : ∀ x ∈ S, Good (F x)
  soft : ∀ {w}, P w → ∀ x ∈ S, SoftZ (w x)
  congr : ∀ {w v}, P w → EqOn w v S → P v
  add : ∀ {w v}, P w → P v → P (fun x => w x + v x)
  sub : ∀ {w v}, P w → P v → P (fun x => w x - v x)
  gen : ∀ {w}, P w → P (fun x => qRotGen (w x))
  width : ∀ {w}, P w → P (fun x => pump (F x).2.2 (w x))
  mass : ∀ {w v u}, P w → P v → P u → P (fun x => kip2 (v x) (w x) • u x)
  trap : ∀ {w v u}, P w → P v → P u →
    P (fun x => logTrap (F x).1 (F x).2.1 (F x).2.2 (w x) (v x) (u x))

theorem Stable.closure {P} (m : Stable P S F) {w v u} (h : P w) (k : P v) (l : P u) (d) :
    P (fun x => logTrapβ d (F x).1 (F x).2.1 (F x).2.2 (w x) (v x) (u x)) := by
  suffices ∀ (n : ℕ) (d : List TrapD), d.length = n → ∀ {w v u}, P w → P v → P u →
      P (fun x => T 1 d (F x) (w x) (v x) (u x)) by
    simpa only [T_one] using this _ d rfl h k l
  intro n
  induction n with
  | zero =>
    rintro d e w v u h k l
    obtain rfl := List.length_eq_zero_iff.mp e
    simp only [T_one]
    exact m.trap h k l
  | succ n ih =>
    intro d e w v u h k l
    have a := m.soft h
    have b := m.soft k
    have c := m.soft l
    by_cases f : .angle ∈ d
    · have i : (d.erase .angle).length = n := by rw [List.length_erase_of_mem f, e]; rfl
      apply m.congr (m.sub (m.sub (m.sub (m.gen (ih _ i h k l)) (ih _ i (m.gen h) k l))
        (ih _ i h (m.gen k) l)) (ih _ i h k (m.gen l)))
      intro x hx
      exact ((perm (a x hx) (b x hx) (c x hx) (m.good x hx) 1 (List.perm_cons_erase f)).trans
        (angle_rec (a x hx) (b x hx) (c x hx) (m.good x hx) _ _)).symm
    obtain _|⟨i, d⟩ := d
    · simp at e
    simp only [List.length_cons, Nat.add_right_cancel_iff] at e
    rw [List.mem_cons, not_or] at f
    have t : P (fun x => T 1 (.t::d) (F x) (w x) (v x) (u x)) :=
      m.congr (m.add (ih _ e (m.width h) k l) (ih _ e h (m.width k) l)) fun x hx =>
        (t_rec (a x hx) (b x hx) (c x hx) (m.good x hx) f.2 _).symm
    cases i with
    | angle => exact (f.1 rfl).elim
    | t => exact t
    | s =>
      have j : P (fun x => if d=[] then kip2 (v x) (w x) • u x else 0) := by
        by_cases g : d=[]
        · simpa [g] using m.mass h k l
        · simpa [g] using m.sub h h
      exact m.congr (m.sub j t) fun x hx =>
        (s_rec (a x hx) (b x hx) (c x hx) (m.good x hx) 1 d).symm

variable {R : Type} [Reps α R]

namespace Bundle
variable {w v : α → Y → KC}

theorem congr (h : Bundle S w) (e : EqOn w v S) : Bundle S v :=
  let ⟨_, b⟩ := h.band
  ⟨h.lifts.congr (fun x hx => congrFun (e hx.1) x.2), _, fun x hx => (e hx) ▸ b x hx⟩

theorem add (h : Bundle S w) (k : Bundle S v) : Bundle S (fun x => w x + v x) :=
  let ⟨_, a, b⟩ := (h.bands.and k.bands).exists
  ⟨h.lifts.add k.lifts, _, fun x hx => (a x hx).add (b x hx)⟩

theorem sub (h : Bundle S w) (k : Bundle S v) : Bundle S (fun x => w x - v x) :=
  let ⟨_, a, b⟩ := (h.bands.and k.bands).exists
  ⟨h.lifts.sub k.lifts, _, fun x hx => (a x hx).sub (b x hx)⟩

theorem kip (h : Bundle S w) (k : Bundle S v) : LiftsOn (fun x => kip2 (w x) (v x)) S :=
  let ⟨_, b⟩ := h.band
  liftsOn_kip2 h.lifts k.lifts fun x hx y a _ => (b x hx).support y a

theorem scale (h : Bundle S w) {c : α → KC} (i : LiftsOn c S) :
    Bundle S (fun x => c x • w x) :=
  let ⟨_, b⟩ := h.band
  have j : LiftsOn (fun x : α × Y => c x.1) (S ×ˢ univ) := by zmove [i]; zside
  ⟨j.mul h.lifts, _, fun x hx => (b x hx).const_smul (c x)⟩

theorem dgen (h : Bundle S w) : Bundle S (fun x => qDilGen (w x)) :=
  let ⟨_, b⟩ := h.band
  ⟨dgen_lift h.lifts b, _, fun x hx => dgen_band (b x hx)⟩

theorem number (h : Bundle S w) : Bundle S (fun x => kNumber (w x)) :=
  let ⟨_, b⟩ := h.band
  ⟨liftsOn_kNumber h.lifts b, _, fun x hx => (b x hx).kNumber⟩

theorem soft (h : Bundle S w) (x) (hx : x ∈ S) : SoftZ (w x) :=
  let ⟨_, b⟩ := h.band
  (b x hx).softZ

theorem stable (f : LiftsOn F S) (n : ∀ x ∈ S, Good (F x))
    (e : ∀ x ∈ S, Price p ((F x).1 / (F x).2.1)) : Stable (Bundle S) S F where
  good := n
  soft := soft
  congr := congr
  add := add
  sub := sub
  gen h := h.number.scale (.const _)
  width h := (h.rot f.snd.snd.neg).dgen.rot f.snd.snd
  mass h k l := l.scale (k.kip h)
  trap := by
    intro w v u h k l
    obtain ⟨q, pos, i, j⟩ := ((eventually_ge_atTop 0).and (h.bands.and k.bands)).exists
    exact l.act
      (scaled_lift f.fst f.snd.fst (fun x hx => (n x hx).2) (h.cross k f.snd.snd))
      (fun x hx => pot_field (q := q-p) (i x hx) (j x hx) pos (n x hx).2
        (by simpa using e x hx) _) f.snd.snd

end Bundle

theorem t_sub (h : LowTame w) (k : LowTame v) : LowTame (w-v) := by
  rw [Wt.tame] at *
  exact ⟨h.1.sub k.1, fun j => Wt.subB h.1 k.1 (h.2 j) (k.2 j)⟩

theorem t_mass (h : LowTame w) (k : LowTame v) (l : LowTame u) : LowTame (kip2 v w • u) := by
  rw [Wt.tame] at *
  have b := (KBound.of_le (KC.abs_nonneg _) (k.1.integrableZ.kip2_abs_le h.1.integrableZ)).trans
    (((Wt.lowB k.1 0).trans (k.2 0)).mul ((Wt.lowB h.1 0).trans (h.2 0)))
  refine ⟨l.1.const_smul (kip2 v w), fun j => ?_⟩
  rw [Wt.sob_scale]; simpa using b.mul (l.2 j)

theorem tame_word (g : Good X)
    (m : ∀ {w v u}, LowTame w → LowTame v → LowTame u → LowTame (logTrap X.1 X.2.1 X.2.2 w v u))
    (h : LowTame w) (k : LowTame v) (l : LowTame u) (d) :
    LowTame (logTrapβ d X.1 X.2.1 X.2.2 w v u) :=
  have i : Stable (fun w => LowTame (w ())) univ (fun _ => X) :=
    ⟨fun _ _ => g, fun p _ _ => t_soft p, fun p e => e (mem_univ ()) ▸ p, t_plus, t_sub, t_rotGen,
      fun p => rtame (t_dilGen (rtame p _)) _, t_mass, m⟩
  i.closure (w := fun _ => w) (v := fun _ => v) (u := fun _ => u) h k l d

theorem haze_ne (a : s ≐ₖ[haze] 1) : s ≠ 0 := by kgrow [a]

end

open Qd Ultra
open scoped FastAdd

theorem toQuad [ModeTheory] [RotateTheory] [IntegrationTheory] [GenericTheory] [KIPTheory]
  [ArcTheory] [RenderIntegrationTheory] [ElemTheory] [FourierTheory] [PhaseTheory]
  [LinChangeTheory] [PolarTheory]
    (low : ∀ [Zoom] {w v u : Y → KC} {s t : K},
      s ≐ₖ[haze] 1 → t ≐ₖ[haze] 1 → ∀ θ, LowTame w → LowTame v → LowTame u →
        LowTame (logTrap s t θ w v u)) : QuadTheory where
  qRot_zero := r0
  qRot_add := radd
  qRot_pi := rpi
  periodic_qRot := rper
  soft_qRot := rsoft
  band_qRot := rb
  lowTame_qRot := rtame
  knorm2_qRot := knrot
  kip2_qRot := iprot
  kip2_qRot_right := iprot_right
  qRot_conj := rconj
  qRot_orth h he := rorth h he
  kNumber_qRot := num_rot
  kAnnih_qRot := annrot
  kCreate_qRot := crrot
  hasDifZ_state_arc a s ht c :=
    have p := Spray.arc a s ht
    p.check fun y => (a.apply y).hasDifZ ht c
  liftsOn_qRot l h b := display (rlift l h b)
  arc_qRot := rarc
  hasDifZ_qRot := rder
  hasDifZ_qRot_arc a h s ht c :=
    have p := Spray.arc h s ht
    rchain p (a.atZ ht) (p.der _) (a.hasDifZ ht c)
  sob_qRot_sub := rsub
  qRot_integral := rint
  soft_qDil := dsoft
  knorm2_qDil := knd
  kip2_qDil := ipd
  phaseBand_qDil := dpb
  band_qDil := db
  lowTame_qDil := dtame
  price_qDil := dprice
  liftsOn_qDil l h n := display (dlift l h n)
  arc_qDil a r b hp c :=
    let ⟨_, s⟩ := slack a hp c
    s.darc r b
  hasDifZ_qDil := dder
  hasDifZ_qDil_arc a h s ht n c :=
    have p := Spray.arc h s ht
    dchain p (a.atZ ht) n (p.der _) (a.hasDifZ ht c)
  sob_qDil := dilB
  sob_qDil_sub := dsub
  phaseBand_qDilGen := dgen_band
  soft_qDilGen := dgen
  sob_qDilGen := dgenB
  kip2_qDilGen := dgen_ip
  liftsOn_qDilGen l b := display (dgen_lift l b)
  arc_qDilGen a h := dgen_packet.arc a h
  kwig_qDil := dwig
  integralZ_mul_qDens h k l n := density (z := (_, _)) h k l n
  qDens_eq := rz_dens
  qDens_qDil := dens_dil
  qDens_orth h k n he := dens_orth h k n he
  qDens_neg h k n := dens_neg (z := (_, _)) h k n
  conj_qDens h k n := dens_conj (z := (_, _)) h k n
  integralZ_qDens h k n := mass (z := (_, _)) h k n
  abs_qDens h k n := dens_L1 (z := (_, _)) h k n
  soft_qDens h k n := ds (z := (_, _)) h k n
  phaseBand_qDens h k p e := dens_phase (z := (_, _)) h k p e
  band_qDens h k p hi lo := dens_band (z := (_, _)) h k p hi lo
  price_qDens h k p lo r s := dens_price (z := (_, _)) h k p lo r s
  lowTame_qDens h k e := t_dens (z := (_, _)) h k e
  liftsOn_qDens f g := dens_lift (f.pair g)
  arc_qDens f g := dens_arc (f.pair g)
  hasDifZ_qDens h k n d := hasDifZ_of_exists ⟨_, dens_der h k n d⟩
  lowTame_difZ_qDens h k e b := t_dder h k e b
  abs_qDens_sub h k n m := dens_sub (z := (_, _)) (w := (_, _)) h k n m

  kip2_logTrap h k l _ n _ m := single_ip h k l m n _
  kip2_logTrap_qDens h k l a b _ m := ip_density h k l m a b
  kip2_logTrap_std := ip_std
  soft_logTrapβ := log_soft
  band_logTrapβ := log_band
  price_knorm2_logTrap h k l _ n _ _ _ A B C θ :=
    (single_price h k l n A B C _ θ).norm (rsoft (multi h k l n _ _) _)
  price_knorm2_logTrapβ := log_norm
  price_logTrapβ := log_price
  arc_logTrapβ h k l f g j b i m hp hq rate s t a d := by
    obtain ⟨_, _, e, c⟩ := setup f g j hp hq rate s t a
    simpa only [T_one] using ((c.sound d).strand e ⟨h, b⟩ ⟨k, i⟩ ⟨l, m⟩).arc
  logTrap_mul h k l _ n _ c := single_mul h k l n c _
  logTrapβ_perm h k l a b _ _ e θ := by
    simpa only [T_one] using perm h k l (X := (_, _, θ)) ⟨a, b⟩ 1 e
  holAt_logTrapβ h k l a b d θ := (spr_std h k l (X := (_, _, θ)) ⟨a, b⟩ d).hol
  hasDifZ_logTrapβ h k l a b d θ i := by
    simpa only [T_one, Qd.dir] using der h k l (X := (_, _, θ)) ⟨a, b⟩ 1 d i
  hasDifZ_logTrapβ_arc h k l f g i w v u hx sn tn d c := by
    simpa only [T_one] using arc_chain h k l f g i w v u hx sn tn 1 d c
  lowTame_logTrapβ h k l a b d θ :=
    tame_word (X := (_, _, θ)) ⟨haze_ne a, haze_ne b⟩ (low a b θ) h k l d
  liftsOn_logTrapβ h k l f g i w v u a b r d :=
    ((Bundle.stable (f.pair (g.pair i)) (fun x e => ⟨a x e, b x e⟩) r).closure
      ⟨h, _, w⟩ ⟨k, _, v⟩ ⟨l, _, u⟩ d).lifts
  logTrapβ_mul h k l p q _ c d θ := by
    simpa only [T_one, stretchZ] using! stretch_both h k l (X := (_, _, θ)) ⟨p, q⟩ c 1 d
  logTrapβ_mul_t h k l p q _ c _ i θ := by
    simpa only [T_one, stretchZ, one_mul] using! stretch_source h k l (X := (_, _, θ)) ⟨p, q⟩ c i 1
  kip2_logTrapβ_adj h k l p q _ m d θ := by
    simpa only [T_one] using! adj h k l (X := (_, _, θ)) ⟨p, q⟩ m 1 d
  kip2_logTrapβ_swap h k l p q _ m d θ := by
    simpa only [T_one, swap] using! exchange h k l (X := (_, _, θ)) ⟨p, q⟩ m d
  logTrapβ_orth h k l p q _ e d θ := by
    simpa only [T_one] using! orth h k l (X := (_, _, θ)) ⟨p, q⟩ e 1 d
  logTrapβ_conj h k l p q d θ := by
    simpa only [T_one, parity, mirror] using! mirror_T h k l (X := (_, _, θ)) ⟨p, q⟩ 1 d
  qRot_logTrapβ h k l p q d θ a := by
    simpa only [T_one, turn] using! rotation h k l (X := (_, _, θ)) ⟨p, q⟩ 1 d a
  periodic_logTrapβ h k l p q d θ _ i := by
    simpa only [T_one, turn] using! period h k l (X := (_, _, θ)) ⟨p, q⟩ 1 d i
  logTrapβ_angle h k l p q d θ := by
    simpa only [T_one] using! angle_rec h k l (X := (_, _, θ)) ⟨p, q⟩ 1 d
  logTrapβ_s h k l p q d θ := by
    simpa only [T_one] using! s_rec h k l (X := (_, _, θ)) ⟨p, q⟩ 1 d
  logTrapβ_t h k l p q _ f θ := by
    simpa only [T_one] using! t_rec h k l (X := (_, _, θ)) ⟨p, q⟩ f 1

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.Mem.Qd
