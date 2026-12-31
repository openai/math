module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.Mem.PrincipalLeadingWeb
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.Mem.AFRibbon
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.Mem.AFEdgeCLog
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.Mem.HartUtil

/-!
# Calculus of the leading kernels

Proofs of `LeadingTheory` and
`LeadingWeb`. Helpers also used in the analysis of the leading system.

* Classical scalar convolutions packaged by `Delay`.
* Mapping properties of the averaged trap via those of individual
  quadratures. This includes the mixed resolutions of the rate
  calculus; we also sometimes need results with *no* assumed width
  compatibility (we can choose coarser bounds as needed).
* Combine in `kernel`, establishing rate and web laws.
* Matrix element identities.
* Testing in the frequency direction.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.Mem

set_option autoImplicit false

@[expose] public section
noncomputable section

section
open ZoomCalc Ultra

open Pack
open scoped ComplexConjugate
namespace Principal
open scoped OClear

variable [Zoom]

/-! ## Classical delays -/

abbrev Delay := (K → KC) → (K → KC)

structure DelayLaw (D : Delay) : Prop where
  add (m n) : D (m+n) = D m + D n
  smul (c : KC) (m) : D (c • m) = c • D m
  reflect (m) : D (fun ψ => conj (m ψ)) = fun ψ => conj (D m ψ)
  shift (s : K) (m) : D (fun ψ => m (ψ+s)) = fun ψ => D m (ψ+s)
  lifts {m} : Lifts m → Lifts (D m)
  price {m p} : Lifts m → Price p m → Price p (D m)
  arc {m : K → K → KC} : (∀ t ∈ delta, Lifts (m t)) → Arc m → Arc (fun t => D (m t))

namespace DelayLaw

variable {D E : Delay}

theorem sub (d : DelayLaw D) (e : DelayLaw E) :
    DelayLaw (fun m ψ => D m ψ - E m ψ) where
  add m n := by
    funext ψ
    simp only [d.add,e.add,Pi.add_apply,add_sub_add_comm]
  smul c m := by
    funext ψ
    simp only [d.smul,e.smul,Pi.smul_apply,smul_sub]
  reflect m := by simp only [d.reflect,e.reflect,map_sub]
  shift s m := by simp only [d.shift,e.shift]
  lifts l := (d.lifts l).sub (e.lifts l)
  price l h ψ := ((d.price l h).apply ψ).sub ((e.price l h).apply ψ)
  arc l h ψ := ((d.arc l h).apply ψ).sub ((e.arc l h).apply ψ)

theorem scale (d : DelayLaw D) {a : K} (ha : Price 0 a) :
    DelayLaw (fun m ψ => a • D m ψ) where
  add m n := by
    funext ψ
    simp only [d.add, Pi.add_apply, smul_add]
  smul c m := by
    funext ψ
    simp only [d.smul, Pi.smul_apply, smul_comm a c]
  reflect m := by simp only [d.reflect, KC.smul_def, map_mul, KC.conj_ofK]
  shift s m := by simp only [d.shift]
  lifts l := .smul (.const a) (d.lifts l)
  price l h ψ := by simpa only [zero_add] using ha.smul ((d.price l h).apply ψ)
  arc l h ψ := .smul (.const a) ((d.arc l h).apply ψ)

theorem plus (d : DelayLaw D) (e : DelayLaw E) :
    DelayLaw (fun m ψ => D m ψ + E m ψ) := by
  simpa only [neg_one_smul, sub_neg_eq_add] using
    d.sub (e.scale (a := -1) (Price.one.neg))

end DelayLaw

theorem price_half : Price 0 (2:K)⁻¹ := by simpa [← one_add_one_eq_two] using Price.real (2:ℝ)⁻¹

namespace DelayLaw
variable [IntegrationTheory] [GenericTheory]

/-- Presenting a scalar delay by a real kernel,
with parameterization allowing for logarithms. -/
theorem of_mean {s w : K → K} (ls : Lifts s) (lw : Lifts w)
    (pw : Price 0 w) :
    DelayLaw (fun m ψ => ∫ᶻ t, w t • m (ψ - s t) ∂circleZ) where
  add m n := by
    funext ψ
    simp only [Pi.add_apply, smul_add, integralZ_add]
  smul c m := by
    funext ψ
    simp only [Pi.smul_apply, smul_comm _ c, integralZ_csmul]
  reflect m := by simp only [conj_integralZ, KC.smul_def, map_mul, KC.conj_ofK]
  shift x m := by simp only [add_sub_right_comm _ x]
  lifts l := by oclear
  price l h ψ := price_circleZ (by oclear) (fun t _ => by
    simpa only [zero_add] using (pw.apply t).smul (h.apply (ψ-s t)))
  arc l h ψ := arc_integralZ_finite
    (fun t _ => .smul (.const _) (h.apply _)) (fun x hx => by oclear [l x hx])

theorem hit : DelayLaw hit :=
  of_mean (s := id) .id (by oclear) (fun t => Price.one.sub (Price.cos _))

variable [CLogTheory]

theorem log (a : K) : DelayLaw (hitLog a) := by
  let s := fun t => a + (t - K.sin t)
  have ls : Lifts s := by unfold s; oclear
  have lw := lifts_clogWeight
  have pw (t : K) : Price 0 (clogWeight t) := by
    unfold clogWeight
    simpa only [zero_add] using (Price.one.sub (Price.cos t)).mul
      (Price.log |2 * K.sin ((t-K.sin t)/2)|)
  show DelayLaw (fun m ψ => ∫ᶻ t, clogWeight t • (1-K.cos (s t)) • m (ψ-s t) ∂circleZ)
  simp only [← mul_smul]
  exact of_mean ls (by oclear) (fun t => by
    simpa only [zero_add] using (pw t).mul (Price.one.sub (Price.cos (s t))))

theorem flat (ℓ : K) (a b : Bowl) : DelayLaw (flatDelay ℓ a b) := by
  unfold flatDelay
  split
  · exact ((log _).sub hit).sub (hit.scale (Price.log _))
  · exact ((log _).sub hit).sub ((log _).plus (hit.scale (Price.log _)))

theorem thru : DelayLaw thruDelay :=
  ((log _).sub (log _)).sub (hit.scale price_half)

end DelayLaw

/-! ## Width and lift helpers -/

variable {a b : Bowl} {p q r : ℝ} {w v : Pattern KC}

theorem some_price [IntegrationTheory] [GenericTheory] {f : K → K}
    (h : Lifts f) (e : PeriodicAngle f) : ∃ p, Price p f := by
  obtain ⟨p,hp⟩ := (MeasureZ.compact_set (boxZ (-K.pi) K.pi)).exists_price_image
    (h.restrict _)
  rw [boxZ_set_k] at hp
  exact ⟨p, fun x => e.wrapAngle_eq x ▸
    hp (wrapAngle x) (Set.Icc_subset_uIcc (abs_le.mp (abs_wrapAngle_le_pi x)))⟩

theorem D_pos (h : a.Serving) (ψ) : 0 < a.D ψ :=
  K.sqrt_pos.mpr (mul_pos (abs_pos.mpr h.beta) (h.pos ψ))

theorem width_ne (h : a.Serving) (ψ) : a.width ψ ≠ 0 :=
  div_ne_zero (abs_ne_zero.mpr h.beta) (D_pos h ψ).ne'

theorem per_D (h : a.Serving) : PeriodicAngle a.D :=
  fun x _ hk => by rw [Bowl.D,Bowl.D,h.periodic x hk]

theorem per_width (h : a.Serving) : PeriodicAngle a.width :=
  fun x _ hk => by rw [Bowl.width,Bowl.width,per_D h x hk]

theorem lift_D (h : a.Serving) : Lifts a.D :=
  (.sqrt (.mul (.const _) h.lifts))

theorem lift_width (h : a.Serving) : Lifts a.width :=
  .div (.const _) (lift_D h) (fun x _ => (D_pos h x).ne')

theorem clearL (h : Laced p w) : Clear p w :=
  ⟨h.lifts.restrict _, fun ψ _ => h.band ψ⟩

theorem lace (h : Web p q q w) : Laced q w :=
  ⟨h.periodic,h.lifts,h.band⟩

theorem of_clear (h : Clear p w) (e : PeriodicAngle w) : Laced p w :=
  ⟨e,h.lifts.mono (fun _ _ => ⟨trivial,trivial⟩),fun ψ => h.band ψ trivial⟩

theorem widen (h : Laced p w) (e : p ≤ q) : Laced q w :=
  of_clear ((clearL h).widen e) h.periodic

theorem web_intro [ArcTheory] (h : Laced q w)
    (e : ∀ x, Hol w (disc p x)) : Web p q q w where
  periodic := h.periodic
  lifts := h.lifts
  support ψ := (h.band ψ).support
  hol ψ y := hol_prod (fun x _ => (h.band x).hol y) (fun z _ _ d m => (e ψ d m).apply z)

theorem web_hol (h : Web p q q w) (x) : Hol w (disc p x) :=
  fun _ d m y => (h.ribbon y).hol x d m

section
variable [IntegrationTheory] [GenericTheory]

theorem some_price_inv {f : K → K} (h : Lifts f) (e : PeriodicAngle f)
    (n : ∀ x, f x ≠ 0) : ∃ p, Price p (fun x => (f x)⁻¹) :=
  some_price (h.inv (fun x _ => n x)) (fun x _ hk => congrArg Inv.inv (e x hk))

/-- We can always choose a sufficiently large target resolution. -/
theorem give (ha : a.Serving) (hb : b.Serving) (p q : ℝ) :
    ∃ r, 0 ≤ r ∧ q ≤ r ∧ ∀ ψ x, Price (p-r) (a.width ψ / b.width x) := by
  obtain ⟨c,hc⟩ := some_price (lift_width ha) (per_width ha)
  obtain ⟨d,hd⟩ := some_price_inv (lift_width hb) (per_width hb) (width_ne hb)
  refine ⟨max 0 (max q (p-(c+d))), le_max_left _ _,
    le_max_of_le_right (le_max_left _ _), fun ψ x => ?_⟩
  rw [div_eq_mul_inv]
  exact ((hc.apply ψ).mul (hd.apply x)).mono
    (sub_le_comm.mpr (le_max_of_le_right (le_max_right _ _)))

end

/-! ## Averaged trap -/

/-- We sometimes abstract the widths. -/
def grain (d : List TrapD) (σ s : K) (g : K → K) (w v : Pattern KC)
    (ψ : K) (u : Orbital) (t : K) : Orbital :=
  (1 - K.cos t) • logTrapβ d s (g (ψ-t)) (σ*t/2) (w (ψ-t)) (v (ψ-t)) u

def grainB (d : List TrapD) (a b : Bowl) (w v : Pattern KC)
    (ψ : K) (u : Orbital) : K → Orbital :=
  grain d a.sign (a.width ψ) b.width w v ψ u

theorem grain_eq (d : List TrapD) (a b : Bowl) (w v : Pattern KC) (ψ : K) (u : Orbital) :
    bowlTrap d a b w v ψ u = oint circleZ (grainB d a b w v ψ u) := rfl

section
variable [QuadTheory]

theorem clear_trap {X R : Type} [Reps X R] {S : Set X} {s t θ : X → K}
    {w v u : X → Orbital} (d)
    (hp : 0 ≤ p) (hq : 0 ≤ q)
    (hw : ClearOn p w S) (hv : ClearOn p v S) (hu : ClearOn q u S)
    (ls : LiftsOn s S) (lt : LiftsOn t S) (lθ : LiftsOn θ S)
    (ns : ∀ x ∈ S, s x ≠ 0) (nt : ∀ x ∈ S, t x ≠ 0)
    (fee : ∀ x ∈ S, Price (p-q) (s x / t x)) :
    ClearOn q (fun x => logTrapβ d (s x) (t x) (θ x) (w x) (v x) (u x)) S where
  band x h := band_logTrapβ (hw.band x h) (hv.band x h) (hu.band x h) hp hq
    (ns x h) (nt x h) (fee x h) _ _
  lifts := liftsOn_logTrapβ hw.lifts hv.lifts hu.lifts ls lt lθ
    (hw.widen (le_max_left p q)).band (hv.widen (le_max_left p q)).band
    (hu.widen (le_max_right p q)).band ns nt fee d

theorem clear_grain (d) (ha : a.Serving) (hb : b.Serving)
    (hp : 0 ≤ p) (hq : 0 ≤ q) (hw : Laced p w) (hv : Laced p v)
    (ψ) {u : Orbital} (hu : Band q u) (fee : ∀ x, Price (p-q) (a.width ψ / b.width x)) :
    Clear q (grainB d a b w v ψ u) := by
  apply ClearOn.smul (by oclear)
  refine clear_trap d hp hq ?_ ?_ (.const hu) (.const _) ?_ ?_
    (fun _ _ => width_ne ha _) (fun _ _ => width_ne hb _) (fun _ _ => fee _)
  all_goals oclear only [clearL hw, clearL hv, lift_width hb]
  exact two_ne_zero

variable [GenericTheory] [IntegrationTheory]

theorem laced_trap (d) (ha : a.Serving) (hb : b.Serving)
    (hp : 0 ≤ p) (hq : 0 ≤ q) (hw : Laced p w) (hv : Laced p v)
    {u} (hu : Laced q u) (fee : ∀ ψ x, Price (p-q) (a.width ψ / b.width x)) :
    Laced q (fun ψ => bowlTrap d a b w v ψ (u ψ)) := by
  apply of_clear
  · simp only [grain_eq]
    apply ClearOn.integral
    apply ClearOn.smul (by oclear)
    refine clear_trap d hp hq ?_ ?_ ?_ ?_ ?_ ?_
      (fun _ _ => width_ne ha _) (fun _ _ => width_ne hb _) (fun _ _ => fee _ _)
    all_goals oclear only [clearL hw, clearL hv, clearL hu, lift_width ha, lift_width hb]
    exact two_ne_zero
  · intro ψ k hk
    funext y
    simp only [bowlTrap, add_sub_right_comm ψ, per_width ha _ hk, per_width hb _ hk,
      hw.periodic _ hk, hv.periodic _ hk, hu.periodic _ hk]

theorem grain_some (d) (ha : a.Serving) (hb : b.Serving)
    (hw : Laced p w) (hv : Laced p v) (ψ) {u : Orbital} (hu : SoftZ u) :
    ∃ q, Clear q (grainB d a b w v ψ u) := by
  obtain ⟨q,hq⟩ := hu
  obtain ⟨r,hr,le,fee⟩ := give ha hb (max p 0) q
  exact ⟨_, clear_grain d ha hb (le_max_right _ _) hr (widen hw (le_max_left _ _))
    (widen hv (le_max_left _ _)) _ (hq.mono le le) (fee ψ)⟩

theorem adj_trap [KIPTheory] (d) (ha : a.Serving) (hb : b.Serving)
    (hw : Laced p w) (hv : Laced p v) {u z : Orbital} (hu : SoftZ u) (hz : SoftZ z) (ψ) :
    kip2 z (bowlTrap d a b w v ψ u) = kip2 (bowlTrap d a b v w ψ z) u := by
  obtain ⟨_,g⟩ := grain_some d ha hb hw hv ψ hu
  obtain ⟨_,f⟩ := grain_some d ha hb hv hw ψ hz
  rw [grain_eq, grain_eq, (g.mono (Set.subset_univ _)).kip2_oint (μ := circleZ) hz.lifts,
    ← kip2_conj_symm _ u, (f.mono (Set.subset_univ _)).kip2_oint (μ := circleZ) hu.lifts,
    conj_integralZ]
  refine integralZ_congr fun t _ => ?_
  rw [kip2_conj_symm]
  unfold grainB grain
  rw [kip2_real_right, kip2_real_left, kip2_logTrapβ_adj (hw.band _).softZ (hv.band _).softZ
    hu (width_ne ha _) (width_ne hb _) hz]

theorem price_trap (d : List TrapD) (ha : a.Serving) (hb : b.Serving)
    (hp : 0 ≤ p) (hq : 0 ≤ q) (hw : Laced p w) (hv : Laced p v)
    {u : Orbital} (hu : Band q u) {α β γ} (pw : Price α w) (pv : Price β v)
    (pu : Price γ u) (ψ) (fee : ∀ x, Price (p-q) (a.width ψ / b.width x)) :
    Price (α+β+γ - 2*d.length*max p q - 2*(p+q)) (bowlTrap d a b w v ψ u) := by
  have h := clear_grain d ha hb hp hq hw hv ψ hu fee
  rw [grain_eq]
  intro y
  refine price_circleZ ((h.eval (.const y)).restrict _) (fun t _ => ?_)
  have l := price_logTrapβ (hw.band _) (hv.band _) hu hp hq (width_ne ha _) (width_ne hb _)
    (fee (ψ-t)) (pw.apply (ψ-t)) (pv.apply (ψ-t)) pu d (a.sign * t / 2)
  have n := (Price.one.sub (Price.cos t)).smul (l.apply y)
  rw [zero_add] at n
  exact n

theorem weave_trap [ArcTheory] (d) : Weaves (bowlTrap d) := by
  intro a b p q r w v u ha hb hq hr fee ra rb ea eb hw hv hu
  apply web_intro (laced_trap d ha hb hq hr (lace hw) (lace hv) (lace hu) fee)
  simp only [grain_eq]
  intro ψ g lg mg y
  rw [← disc_eq (mg zero_mem_delta)] at mg
  refine arc_integralZ_finite (fun t _ => ?_) (fun x _ =>
    ((clear_grain d ha hb hq hr (lace hw) (lace hv) _ (hu.band _) (fee _)).eval
      (.const y)).restrict _)
  have mg' : Set.MapsTo (g · - t) delta (disc p (g 0 - t)) := fun x h => by
    rw [mem_disc, sub_sub_sub_cancel_right]
    exact mg h
  have lg' := lg.sub (.const t)
  exact .smul (.const _) ((arc_logTrapβ
    (web_hol hw _ lg' mg') (web_hol hv _ lg' mg') (web_hol hu _ lg mg)
    (ra.hol _ lg mg) (rb.hol _ lg' mg') (.const _)
    (fun _ _ => hw.band _) (fun _ _ => hv.band _) (fun _ _ => hu.band _) hq hr (fee _ _)
    (fun _ h => ea _ _ (mg h)) (fun _ h => eb _ _ (mg' h))
    (fun _ _ => by rw [sub_self]; exact High.zero) d).apply y)

end

/-! ## Delays and angular holomorphy -/

theorem DelayLaw.periodic {D} (d : DelayLaw D) {m} (h : PeriodicAngle m) :
    PeriodicAngle (D m) := by
  intro ψ k hk
  have e := d.shift (2*K.pi*k) m
  rw [show (fun x => m (x + 2*K.pi*k)) = m from funext fun x => h x hk] at e
  exact congrFun e.symm ψ

theorem DelayLaw.ribbon {D} (d : DelayLaw D) {m} (h : Ribbon p m) :
    Ribbon p (D m) where
  periodic := d.periodic h.periodic
  lifts := d.lifts h.lifts
  hol ψ := by
    intro g lg mg
    have e : Arc (fun t => D (fun x => m (x+g t))) :=
      d.arc (fun _ _ => by oclear only [h.lifts]) (fun x =>
        (h.translate x).hol ψ lg mg |>.congr (fun _ _ => congrArg m (add_comm _ _)))
    exact (e.apply 0).congr fun _ _ => by simp only [d.shift,zero_add]

theorem per_stdM (hw : Laced p w) (hv : Laced p v) :
    PeriodicAngle (stdM w v) := fun x _ hk => by
  simp only [stdM, hw.periodic x hk,hv.periodic x hk]

section
variable [KIPTheory]

theorem lift_stdM (hw : Laced p w) (hv : Laced p v) :
    Lifts (stdM w v) := (clearL hv).ip (clearL hw)

theorem norm_price {u : Orbital} (hu : Band p u) {α} (h : Price α u) :
    Price (α-p) (knorm2 u) := by
  have H := hu.price_knorm2 h
  rw [card_index_pi_k, Nat.card_fin, Nat.cast_ofNat, mul_div_cancel_left₀ _ two_ne_zero] at H
  exact H

variable [IntegrationTheory]

theorem price_stdM (hw : Laced p w) (hv : Laced p v) {α β}
    (pw : Price α w) (pv : Price β v) : Price (β-p + (α-p)) (stdM w v) :=
  fun ψ => (hv.band ψ).integrableZ.price_kip2 (hw.band ψ).integrableZ
    (norm_price (hv.band _) (pv.apply _)) (norm_price (hw.band _) (pw.apply _))

theorem ribbon_stdM (hw : Web p q q w) (hv : Web p q q v) :
    Ribbon p (stdM w v) where
  periodic := per_stdM (lace hw) (lace hv)
  lifts := lift_stdM (lace hw) (lace hv)
  hol ψ := fun _ l m => arc_kip2 (web_hol hv ψ l m) (web_hol hw ψ l m)
    (fun _ _ => (hv.band _).integrableZ) (fun _ _ => (hw.band _).integrableZ)
end

/-! ## Kernel: combine trap and scalar delay -/

section
variable (D : Bowl → Bowl → Delay) (C : Bowl → Bowl → K) (d : List TrapD)

/-- Both coefficient and delay only use static geometry. -/
def bare (a : Bowl) : Bowl := {a with f := 0}

def kernel : Rate :=
  fun a b w v ψ u =>
    D (bare a) (bare b) (stdM w v) ψ • u +
    C (bare a) (bare b) • bowlTrap d a b w v ψ u

theorem weave_kernel [ArcTheory] [GenericTheory] [IntegrationTheory] [QuadTheory]
    [KIPTheory] (h : ∀ a b, DelayLaw (D a b)) : Weaves (kernel D C d) := by
  intro a b p q r w v u ha hb hq hr fee ra rb ea eb hw hv hu
  exact (((h _ _).ribbon (ribbon_stdM hw hv)).smul_web hu).add
    ((weave_trap d ha hb hq hr fee ra rb ea eb hw hv hu).const_smul (C (bare a) (bare b)))

variable (a b : Bowl) (w w' v v' : Pattern KC) (ψ : K) (u u' : Orbital) (c : KC)

theorem stdM_add_w :
    stdM (w + w') v =
    stdM w v + stdM w' v := by
  funext ψ
  simp only [stdM, Pi.add_apply, kip2_add_right]

theorem bowlTrap_add_w :
    bowlTrap d a b (w + w') v ψ u =
    bowlTrap d a b w v ψ u + bowlTrap d a b w' v ψ u := by
  funext y
  simp only [bowlTrap, Pi.add_apply, logTrapβ_add_w, smul_add, integralZ_add]

theorem stdM_smul_w :
    stdM (c • w) v =
    c • stdM w v := by
  funext ψ
  simp only [stdM, Pi.smul_apply, kip2_smul_right, smul_eq_mul]

theorem bowlTrap_smul_w :
    bowlTrap d a b (c • w) v ψ u =
    c • bowlTrap d a b w v ψ u := by
  funext y
  simp only [bowlTrap, Pi.smul_apply, logTrapβ_smul_w, smul_comm _ c, integralZ_csmul]

theorem stdM_add_v :
    stdM w (v + v') =
    stdM w v + stdM w v' := by
  funext ψ
  simp only [stdM, Pi.add_apply, kip2_add_left]

theorem bowlTrap_add_v :
    bowlTrap d a b w (v + v') ψ u =
    bowlTrap d a b w v ψ u + bowlTrap d a b w v' ψ u := by
  funext y
  simp only [bowlTrap, Pi.add_apply, logTrapβ_add_v, smul_add, integralZ_add]

theorem stdM_smul_v :
    stdM w (c • v) =
    conj c • stdM w v := by
  funext ψ
  simp only [stdM, Pi.smul_apply, kip2_smul_left, smul_eq_mul]

theorem bowlTrap_smul_v :
    bowlTrap d a b w (c • v) ψ u =
    conj c • bowlTrap d a b w v ψ u := by
  funext y
  simp only [bowlTrap, Pi.smul_apply, logTrapβ_smul_v, smul_comm _ (conj c), integralZ_csmul]

theorem bowlTrap_add_u :
    bowlTrap d a b w v ψ (u + u') =
    bowlTrap d a b w v ψ u + bowlTrap d a b w v ψ u' := by
  funext y
  simp only [bowlTrap, Pi.add_apply, logTrapβ_add_u, smul_add, integralZ_add]

theorem bowlTrap_smul_u :
    bowlTrap d a b w v ψ (c • u) =
    c • bowlTrap d a b w v ψ u := by
  funext y
  simp only [bowlTrap, Pi.smul_apply, logTrapβ_smul_u, smul_comm _ c, integralZ_csmul]

theorem kernel_translate (h : ∀ a b, DelayLaw (D a b)) (s : K) :
    kernel D C d {a with f := fun x => a.f (x+s)} {b with f := fun x => b.f (x+s)}
      (fun x => w (x+s)) (fun x => v (x+s)) ψ u =
    kernel D C d a b w v (ψ+s) u := by
  unfold kernel
  refine congrArg₂ (· + ·)
    (congrArg (· • u) (congrFun ((h _ _).shift s (stdM w v)) ψ))
    (congrArg (C (bare a) (bare b) • ·) ?_)
  funext y
  unfold bowlTrap Bowl.width Bowl.D
  simp only [add_sub_right_comm ψ]
  rfl

theorem kernel_tint (m : K → KC) (hm : ∀ x, conj (m x) * m x = 1) :
    kernel D C d a b (fun x => m x • w x) (fun x => m x • v x) ψ u =
    kernel D C d a b w v ψ u := by
  have e : stdM (fun x => m x • w x) (fun x => m x • v x) = stdM w v := by
    funext x
    rw [stdM,stdM,kip2_smul_left,kip2_smul_right,← mul_assoc, hm, one_mul]
  unfold kernel
  rw [e]
  congr 2
  funext y
  unfold bowlTrap
  simp only [logTrapβ_smul_v]
  simp only [logTrapβ_smul_w, ← mul_smul, hm, one_smul]

end

section

variable [GenericTheory] [IntegrationTheory] [QuadTheory] [KIPTheory]
variable (D : Bowl → Bowl → Delay) (C : Bowl → Bowl → K) (d : List TrapD)

theorem kernel_price (h : ∀ a b, DelayLaw (D a b)) (c : ∀ a b, Price 0 (C a b))
    (n : d.length ≤ 1)
    (ha : a.Serving) (hb : b.Serving)
    (hp : 0 ≤ p) (hq : 0 ≤ q) (hw : Laced p w) (hv : Laced p v)
    {u : Orbital} (hu : Band q u) {α β γ} (pw : Price α w) (pv : Price β v)
    (pu : Price γ u) (ψ) (fee : ∀ x, Price (p-q) (a.width ψ / b.width x)) :
    Price (α+β+γ - 4*(p+q)) (kernel D C d a b w v ψ u) := by
  have l := (h (bare a) (bare b)).price (lift_stdM hw hv) (price_stdM hw hv pw pv)
  have m := price_trap d ha hb hp hq hw hv hu pw pv pu ψ fee
  apply Price.add
  · exact ((l.apply ψ).smul pu).mono (by linarith only [hp,hq])
  · have n' : 2*(d.length : ℝ) ≤ 2 := mul_le_of_le_one_right (by norm_num) (by exact_mod_cast n)
    have g := mul_le_mul n' (max_le (le_add_of_nonneg_right hq)
      (le_add_of_nonneg_left hp)) (le_max_of_le_left hp) (by norm_num)
    exact ((c _ _).smul m).mono (by linarith only [g])

theorem law (h : ∀ a b, DelayLaw (D a b)) (c : ∀ a b, Price 0 (C a b))
    (n : d.length ≤ 1) :
    RateLaw (kernel D C d) where
  add_w _ _ _ _ _ _ _ := by
    unfold kernel
    rw [stdM_add_w, bowlTrap_add_w, (h _ _).add, Pi.add_apply, add_smul, smul_add,
      add_add_add_comm]
  add_v _ _ _ _ _ _ _ := by
    unfold kernel
    rw [stdM_add_v, bowlTrap_add_v, (h _ _).add, Pi.add_apply, add_smul, smul_add,
      add_add_add_comm]
  add_u _ _ _ _ _ _ _ := by
    unfold kernel
    rw [bowlTrap_add_u, smul_add, smul_add, add_add_add_comm]
  smul_w _ _ z _ _ _ _ := by
    unfold kernel
    rw [stdM_smul_w, bowlTrap_smul_w, (h _ _).smul, Pi.smul_apply, smul_add, smul_assoc,
      smul_comm (C _ _) z]
  smul_v _ _ z _ _ _ _ := by
    unfold kernel
    rw [stdM_smul_v, bowlTrap_smul_v, (h _ _).smul, Pi.smul_apply, smul_add, smul_assoc,
      smul_comm (C _ _) (conj z)]
  smul_u _ _ z _ _ _ _ := by
    unfold kernel
    rw [bowlTrap_smul_u, smul_add, smul_comm _ z, smul_comm (C _ _) z]
  tint _ _ _ _ _ _ _ g := kernel_tint D C d _ _ _ _ _ _ _ g
  translate _ _ _ _ _ _ _ := kernel_translate D C d _ _ _ _ _ _ h _
  adjoint := by
    intro a b p w v u z ha hb hw hv hu hz ψ
    have e := congrFun ((h (bare a) (bare b)).reflect (stdM v w)) ψ
    rw [show (fun ψ => conj (stdM v w ψ)) = stdM w v from funext fun _ => kip2_conj_symm ..] at e
    unfold kernel
    rw [kip2_add_right, kip2_add_left, kip2_smul_right, kip2_smul_left, e, kip2_real_right,
      kip2_real_left, adj_trap d ha hb hw hv hu hz]
  laced := by
    intro a b p q w v u ha hb hp hq hw hv hu fee
    have l := laced_trap d ha hb hp hq hw hv hu fee
    apply of_clear
    · exact .add (.csmul ((h _ _).lifts (lift_stdM hw hv)) (clearL hu))
        (.smul (.const _) (clearL l))
    · intro x k hk
      unfold kernel
      have e := l.periodic x hk
      dsimp only
      rw [e,hu.periodic x hk, (h _ _).periodic (per_stdM hw hv) x hk]
  price ha hb hp hq hw hv hu := kernel_price D C d h c n ha hb hp hq hw hv hu
end

/-! ## The three rates -/

open Classical

def netDelay (ℓ : K) (a b : Bowl) : Delay :=
  fun m ψ => flatDelay ℓ a b m ψ - thruDelay m ψ

def onOpp (c : K) (a b : Bowl) : K :=
  if a.Opp b then c else 0

theorem flat_eq (ℓ : K) :
    flatRate ℓ = kernel (flatDelay ℓ) (onOpp (-1)) [] := by
  funext a b w v ψ u
  show flatDelay ℓ a b (stdM w v) ψ • u - (if a.Opp b then trap a b w v ψ u else 0) =
    flatDelay ℓ a b (stdM w v) ψ • u + (if a.Opp b then (-1:K) else 0) • trap a b w v ψ u
  split <;> simp only [neg_one_smul, zero_smul, sub_eq_add_neg, neg_zero]

theorem net_eq (ℓ : K) :
    netRate ℓ = kernel (netDelay ℓ) (onOpp (-1)) [] := by
  unfold netRate
  rw [flat_eq]
  funext a b w v ψ u
  unfold kernel netDelay
  rw [sub_smul, add_sub_right_comm]

theorem dNet_formula (a b w v ψ u) :
    dNetRate a b w v ψ u = onOpp 2⁻¹ a b • bowlTrap [.s] a b w v ψ u := by
  unfold dNetRate onOpp
  split
  · rfl
  · rw [zero_smul]

theorem dNet_eq : dNetRate = kernel (fun _ _ _ _ => 0) (onOpp 2⁻¹) [.s] := by
  funext a b w v ψ u
  rw [dNet_formula, kernel, zero_smul, zero_add]
  rfl

theorem net_formula (ℓ a b w v ψ u) :
    netRate ℓ a b w v ψ u = netDelay ℓ a b (stdM w v) ψ • u +
      onOpp (-1) a b • bowlTrap [] a b w v ψ u := by
  rw [net_eq]
  rfl

theorem cheap {c : K} (h : Price 0 c) (a b : Bowl) : Price 0 (onOpp c a b) := by
  unfold onOpp
  split
  · exact h
  · exact .zero

section
variable [GenericTheory] [IntegrationTheory]

theorem zero_delay : DelayLaw (fun _ _ => 0) := by
  simpa only [sub_self] using DelayLaw.hit.sub DelayLaw.hit

theorem net_delay [CLogTheory] (ℓ : K) (a b : Bowl) : DelayLaw (netDelay ℓ a b) :=
  (DelayLaw.flat ..).sub DelayLaw.thru

variable [QuadTheory] [KIPTheory]

theorem dNet_law : RateLaw dNetRate := by
  rw [dNet_eq]
  exact law _ _ _ (fun _ _ => zero_delay) (cheap price_half) le_rfl

variable [CLogTheory]

theorem flat_law (ℓ) : RateLaw (flatRate ℓ) := by
  rw [flat_eq]
  exact law _ _ _ (DelayLaw.flat ℓ) (cheap Price.one.neg) (Nat.zero_le _)

theorem net_law (ℓ) : RateLaw (netRate ℓ) := by
  rw [net_eq]
  exact law _ _ _ (net_delay ℓ) (cheap Price.one.neg) (Nat.zero_le _)
end

/-! ## Matrix elements -/

theorem entry_law {L : Rate} (h : RateLaw L) : EntryLaw (fun a b u w z v =>
    ∫ᶻ ψ, kip2 (z ψ) (L a b w v ψ (u ψ)) ∂circleZ) where
  add_u _ _ _ _ _ _ _ := by simp only [Pi.add_apply, h.add_u, kip2_add_right, integralZ_add]
  add_w _ _ _ _ _ _ _ := by simp only [h.add_w, kip2_add_right, integralZ_add]
  add_v _ _ _ _ _ _ _ := by simp only [h.add_v, kip2_add_right, integralZ_add]
  add_z _ _ _ _ _ _ _ := by simp only [Pi.add_apply, kip2_add_left, integralZ_add]
  smul_u _ _ _ _ _ _ _ := by
    simp only [Pi.smul_apply, h.smul_u, kip2_smul_right]
    exact integralZ_csmul ..
  smul_w _ _ _ _ _ _ _ := by
    simp only [h.smul_w, kip2_smul_right]
    exact integralZ_csmul ..
  smul_v _ _ _ _ _ _ _ := by
    simp only [h.smul_v, kip2_smul_right]
    exact integralZ_csmul ..
  smul_z _ _ _ _ _ _ _ := by
    simp only [Pi.smul_apply, kip2_smul_left]
    exact integralZ_csmul ..
  adjoint ha hb hu hw hz hv := by
    rw [conj_integralZ]
    refine integralZ_congr fun ψ _ => ?_
    rw [kip2_conj_symm]
    exact h.adjoint ha hb hw hv (hu.band ψ).softZ (hz.band ψ).softZ _

theorem net_entry (ℓ a b u w z v) :
    netEntry ℓ a b u w z v =
    flatEntry ℓ a b u w z v -
    ∫ᶻ ψ, stdM u z ψ * thruDelay (stdM w v) ψ ∂circleZ := by
  unfold netEntry netRate flatEntry
  rw [← integralZ_sub]
  refine integralZ_congr fun ψ _ => ?_
  rw [kip2_sub_right, kip2_smul_right, mul_comm]
  rfl

end Principal

open Principal

theorem makeLeadingWeb [ArcTheory] [GenericTheory] [IntegrationTheory]
    [QuadTheory] [KIPTheory] [CLogTheory] : LeadingWeb where
  weaves_netRate ℓ := by rw [net_eq]; exact weave_kernel _ _ _ (net_delay ℓ)
  weaves_flatRate ℓ := by rw [flat_eq]; exact weave_kernel _ _ _ (DelayLaw.flat ℓ)
  weaves_dNetRate := by intro _; rw [dNet_eq]; exact weave_kernel _ _ _ (fun _ _ => zero_delay)

end
scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.ADS.Wave.Mem.makeLeadingWeb

/-!
## Testing in the frequency direction

Completion of `LeadingTheory`. Differentiate the net entry when the
target frequency varies, keeping its physical amplitudes fixed
(see `test_netEntry`). We track separately:

* the induced change in target normal width, yielding `dNetRate`;
* the induced change in amplitude normal form, corresponding to
  `tunedTest`, up to phase velocity.

We work on an arc after shrinking the perturbation parameter
uniformly over the longitude circle. First a little calculus of
arc velocities.
-/

section
open ZoomCalc Ultra

open Pack
open scoped ComplexConjugate
namespace Principal

variable [Zoom]

/-! ## Arc velocities -/

structure Flux {A : Type} [Sub A] [SMul K A] [Prices A] [Arcs A]
    (c : K) (f : K → A) (a v : A) : Prop where
  arc : Arc f
  val : f 0 = a
  dif : HasDifZ f 0 c v

variable {c : K}

namespace Flux

variable {A : Type} [AddCommGroup A] [Module K A] [Prices A] [Arcs A] [Cart A]
variable {f g : K → A} {a b v w : A}

omit [Cart A] in
theorem vel (h : Flux c f a v) (e : v = w) : Flux c f a w := e ▸ h

theorem const (a : A) : Flux c (fun _ => a) a 0 :=
  ⟨.const _,rfl,.const _⟩

theorem add (h : Flux c f a v) (k : Flux c g b w) :
    Flux c (fun t => f t + g t) (a+b) (v+w) :=
  ⟨h.arc.add k.arc, congrArg₂ _ h.val k.val, h.dif.add k.dif⟩

theorem smul' {R : Type} [Ring R] [Module K R] [Prices R] [Arcs R] [Cart R]
    [Module R A] [IsScalarTower K R A] [SMulCommClass K R A] [PriceSMul R A]
    {g : K → R} {b d : R} (k : Flux c g b d) (h : Flux c f a v) :
    Flux c (fun t => g t • f t) (b • a) (d • a + b • v) := by
  rw [← k.val, ← h.val]
  exact ⟨k.arc.smul' h.arc,rfl,k.dif.smul' h.dif⟩

theorem mul {f g : K → K} {a b v w : K} (h : Flux c f a v) (k : Flux c g b w) :
    Flux c (fun t => f t * g t) (a*b) (v*b+a*w) := h.smul' k

theorem linear {B : Type} [AddCommGroup B] [Module K B] [Prices B] [Arcs B] [Cart B]
    (h : Flux c f a v) (L : A →ₗ[K] B) :
    Flux c (fun t => L (f t)) (L a) (L v) :=
  ⟨h.arc.linear L,congrArg L h.val,h.dif.linear L⟩

theorem re {f : K → KC} {a v} (h : Flux c f a v) :
    Flux c (fun t => (f t).re) a.re v.re := h.linear KC.reₗ

theorem mean [GenericTheory] [IntegrationTheory]
    {S : Type} [AddCommGroup S] [Module ℝ S] [Reps A S] [RepsCart A S]
    {f : K → K → A} {a v : K → A}
    (h : ∀ x, Flux c (fun t => f t x) (a x) (v x))
    (l : ∀ t ∈ delta, Lifts (f t)) :
    Flux c (fun t => integralZ circleZ (f t)) (integralZ circleZ a) (integralZ circleZ v) where
  arc := arc_integralZ_finite (fun x _ => (h x).arc) (fun _ m => (l _ m).restrict _)
  val := integralZ_congr fun x _ => (h x).val
  dif := (hasDifZ_integralZ_arc c (fun x _ => (h x).arc)
    (fun _ m => ((l _ m).restrict _).integrableZ) zero_mem_delta).congr_value
      (integralZ_congr fun x _ => (h x).dif.difZ)

end Flux

/-- Orbital velocity via scalar readings; on soft states this is enough. -/
structure Motion (c : K) (f : K → Orbital) (a v : Orbital) : Prop where
  soft : ∀ t ∈ delta, SoftZ (f t)
  atY (y) : Flux c (fun t => f t y) (a y) (v y)

namespace Motion
variable {f g : K → Orbital} {a b v w : Orbital}

theorem vel (h : Motion c f a v) (e : v = w) : Motion c f a w := e ▸ h

theorem const (h : SoftZ a) : Motion c (fun _ => a) a 0 :=
  ⟨fun _ _ => h,fun _ => .const _⟩

theorem add (h : Motion c f a v) (k : Motion c g b w) :
    Motion c (fun t => f t + g t) (a+b) (v+w) :=
  ⟨fun _ m => (h.soft _ m).add (k.soft _ m), fun y => (h.atY y).add (k.atY y)⟩

theorem smul {r : K → K} {b d : K} (k : Flux c r b d) (h : Motion c f a v) :
    Motion c (fun t => r t • f t) (b • a) (d • a + b • v) :=
  ⟨fun t m => (h.soft _ m).const_smul (r t), fun y => k.smul' (h.atY y)⟩

theorem scale (k : K) (h : Motion c f a v) :
    Motion c (fun t => k • f t) (k • a) (k • v) :=
  (smul (.const k) h).vel (by rw [zero_smul,zero_add])

theorem csmul {r : K → KC} {b d : KC} (k : Flux c r b d) (h : Motion c f a v) :
    Motion c (fun t => r t • f t) (b • a) (d • a + b • v) :=
  ⟨fun t m => (h.soft _ m).const_mul (r t), fun y => k.smul' (h.atY y)⟩

theorem cscale (k : KC) (h : Motion c f a v) :
    Motion c (fun t => k • f t) (k • a) (k • v) :=
  (csmul (.const k) h).vel (by rw [zero_smul,zero_add])

theorem arc (h : Motion c f a v) : Arc f := fun y => (h.atY y).arc
theorem val (h : Motion c f a v) : f 0 = a := funext fun y => (h.atY y).val

theorem soft₀ (h : Motion c f a v) : SoftZ a := h.val ▸ h.soft _ zero_mem_delta

theorem point_dif (h : Motion c f a v) :
    (fun y => difZ (fun t => f t y) 0 c) = v := funext fun y => (h.atY y).dif.difZ

theorem dif [QuadTheory] (h : Motion c f a v) :
    HasDifZ f 0 c v := (hasDifZ_state_arc h.arc h.soft zero_mem_delta c).congr_value h.point_dif

theorem intro (s : ∀ t ∈ delta, SoftZ (f t)) (h : Arc f) (e : f 0 = a)
    (d : HasDifZ f 0 c v) : Motion c f a v :=
  ⟨s, fun y => ⟨h.apply y,congrFun e y,d.apply y⟩⟩

theorem ip [IntegrationTheory] [KIPTheory] (h : Motion c f a v) (k : Motion c g b w) :
    Flux c (fun t => kip2 (f t) (g t)) (kip2 a b) (kip2 v b + kip2 a w) where
  arc := arc_kip2 h.arc k.arc (fun _ m => (h.soft _ m).integrableZ)
    (fun _ m => (k.soft _ m).integrableZ)
  val := congrArg₂ kip2 h.val k.val
  dif := (hasDifZ_kip2_arc h.arc k.arc (fun _ m => (h.soft _ m).integrableZ)
    (fun _ m => (k.soft _ m).integrableZ) zero_mem_delta c).congr_value (by
      rw [h.point_dif, k.point_dif, h.val, k.val])

theorem mean [IntegrationTheory] [GenericTheory]
    {f : K → K → Orbital} {a v : K → Orbital}
    (h : ∀ x, Motion c (fun t => f t x) (a x) (v x))
    (l : ∀ t ∈ delta, ∃ q, Clear q (f t)) :
    Motion c (fun t => oint circleZ (f t)) (oint circleZ a) (oint circleZ v) where
  soft _ m := by
    obtain ⟨_,L⟩ := l _ m
    exact (L.mono (Set.subset_univ _)).band_oint.softZ
  atY y := Flux.mean (fun x => (h x).atY y) (fun _ m => by
    obtain ⟨_,L⟩ := l _ m
    exact L.eval (.const y))

end Motion

/-! ## Slow relative variation -/

structure Steady (p : ℝ) (f : K → K) : Prop where
  nonneg : 0 ≤ p
  start : 0 < f 0
  high : ∀ t ∈ delta, High p (f t/f 0 - 1)

variable {p q : ℝ}

namespace Steady

variable {f : K → K} (h : Steady p f)
include h

theorem close {t} (m : t ∈ delta) : High 0 (f t/f 0 - 1) :=
  (h.high _ m).mono h.nonneg

theorem low {t} (m : t ∈ delta) : Low 0 (f t/f 0) := by
  simpa only [add_sub_cancel] using ExactPrice.one.low.add (h.close m)

theorem pos {t} (m : t ∈ delta) : 0 < f t := by
  have e := (h.close m).abs_lt ExactPrice.one.low
  rw [abs_one, abs_lt] at e
  have e' := lt_sub_iff_add_lt.mp e.1
  rwa [neg_add_cancel, lt_div_iff₀ h.start, zero_mul] at e'

theorem scale {b : K} (hb : 0 < b) : Steady p (fun t => b * f t) :=
  ⟨h.nonneg, mul_pos hb h.start, fun _ m => by
    rw [mul_div_mul_left _ _ hb.ne']; exact h.high _ m⟩

theorem sub {r} (hr : Price r (f 0)) {t} (m : t ∈ delta) :
    Price r (f t - f 0) := by
  have e := (h.close m).price.mul hr
  rwa [zero_add, sub_mul, div_mul_cancel₀ _ h.start.ne', one_mul] at e

theorem price {r} (hr : Price r (f 0)) {t} (m : t ∈ delta) : Price r (f t) := by
  simpa only [sub_add_cancel] using (h.sub hr m).add hr

theorem ratio {b : K} (hb : 0 < b) : Steady p (fun t => b / f t) := by
  refine ⟨h.nonneg, div_pos hb h.start, fun t m => ?_⟩
  have r := (h.high _ m).sub_symm.div (h.low m)
  have e : (1-f t/f 0)/(f t/f 0) = (b/f t)/(b/f 0)-1 := by
    field_simp [h.start.ne', (h.pos m).ne', hb.ne']
  rwa [sub_zero,e] at r

theorem root : Steady p (fun t => (f t).sqrt) := by
  refine ⟨h.nonneg,K.sqrt_pos.mpr h.start, fun t m => ?_⟩
  let r := (f t).sqrt / (f 0).sqrt
  have lo : Low 0 (r + 1) := ExactPrice.one.low.of_abs_le (by
    rw [abs_one]
    exact le_trans (le_add_of_nonneg_left (div_nonneg (K.sqrt_nonneg _) (K.sqrt_nonneg _)))
      (le_abs_self _))
  have e : f t/f 0 - 1 = (r - 1) * (r + 1) := by
    rw [mul_comm, ← sq_sub_sq, one_pow, show r^2 = f t/f 0 from by
      unfold r; rw [div_pow, K.sq_sqrt (h.pos m).le,K.sq_sqrt h.start.le]]
  have g := (h.high _ m).div lo
  rwa [sub_zero,e,mul_div_cancel_right₀ _ lo.ne_zero] at g

end Steady

namespace Flux

variable {f : K → K} {a r : K}

theorem root [ElemTheory] (h : Flux c f a (r*a)) (k : Steady p f) :
    Flux c (fun t => (f t).sqrt) a.sqrt (r/2*a.sqrt) where
  arc := by
    obtain ⟨_,e⟩ := exists_exact k.start.ne'
    exact h.arc.sqrt e.low (fun _ => k.sub e.price)
  val := congrArg K.sqrt h.val
  dif := (h.dif.sqrt k.start).congr_value (by
    rw [← h.val, div_eq_iff (mul_ne_zero two_ne_zero (K.sqrt_pos.mpr k.start).ne')]
    calc
      _ = r * (f 0).sqrt^2 := by rw [K.sq_sqrt k.start.le]
      _ = _ := by ring)

theorem leftDiv [ArcTheory] (h : Flux c f a (r*a)) (k : Steady p f) (b : K) :
    Flux c (fun t => b/f t) (b/a) (-r*(b/a)) where
  arc := by
    obtain ⟨_,e⟩ := exists_exact k.start.ne'
    exact (.div (.const _) h.arc (fun _ => k.price e.price) e.low)
  val := congrArg (b / ·) h.val
  dif := ((HasDifZ.const b).div h.dif k.start.ne').congr_value (by
    rw [← h.val,zero_mul,zero_sub]
    field_simp [k.start.ne'])

end Flux

theorem motion_dil [QuadTheory] (hp : 0 ≤ p) {s : K → K} (k : Steady (2*p) s) {a r}
    (h : Flux c s a (r*a)) {u : Orbital} (hu : Band p u) :
    Motion c (fun t => qDil (s t) u) (qDil a u) (r • qDil a (qDilGen u)) := by
  refine .intro (fun _ _ => soft_qDil hu.softZ _)
    (arc_qDil h.arc (.const u) (fun _ _ => hu) (add_nonneg hp hp)
      (by rw [← two_mul]; exact k.high))
    (congrArg (qDil · u) h.val)
    ((hasDifZ_qDil_arc h.arc (.const u) (fun _ _ => hu.softZ) zero_mem_delta
      k.start.ne' c).congr_value ?_)
  rw [h.dif.difZ, ← h.val, mul_div_cancel_right₀ _ k.start.ne', difZ_const, zero_add, qDil_smulK]

section

theorem Steady.const {a : K} (hp : 0 ≤ p) (ha : 0 < a) : Steady p (fun _ => a) :=
  ⟨hp,ha,fun _ _ => by rw [div_self ha.ne',sub_self]; exact High.zero⟩

variable [IntegrationTheory] [GenericTheory] [FourierTheory] [QuadTheory]

/-- Varying trap at fixed angle. Only source resolution enters
the small-change requirements. -/
theorem motion_trap (hp : 0 ≤ p) {s t : K → K} (ks : Steady (2*p) s) (kt : Steady (2*p) t)
    {a b ds dt} (hs : Flux c s a (ds*a)) (ht : Flux c t b (dt*b))
    {w v u w₀ v₀ u₀ dw dv du} (hw : Motion c w w₀ dw) (hv : Motion c v v₀ dv)
    (hu : Motion c u u₀ du) (bw : ∀ x ∈ delta, Band p (w x)) (bv : ∀ x ∈ delta, Band p (v x))
    (d θ) :
    let F := fun e => logTrapβ e a b θ
    Motion c (fun x => logTrapβ d (s x) (t x) θ (w x) (v x) (u x))
      (F d w₀ v₀ u₀)
      (F d dw v₀ u₀ + F d w₀ dv u₀ + F d w₀ v₀ du +
        ds • F (.s :: d) w₀ v₀ u₀ + dt • F (.t :: d) w₀ v₀ u₀) := by
  refine .intro (fun _ m => soft_logTrapβ (hw.soft _ m) (hv.soft _ m) (hu.soft _ m)
      (ks.pos m).ne' (kt.pos m).ne' _ _) ?_ ?_ ?_
  · obtain ⟨q,bq⟩ := arc_common_band hu.arc hu.soft
    obtain ⟨r,hr⟩ := exists_price (s 0 / t 0)
    have l : q ≤ max (max q 0) (p-r) := le_max_of_le_left (le_max_left _ _)
    exact arc_logTrapβ hw.arc hv.arc hu.arc hs.arc ht.arc (.const _) bw bv
      (fun _ m => (bq _ m).mono l l) hp (le_max_of_le_left (le_max_right _ _))
      (hr.mono (sub_le_comm.mpr (le_max_right _ _))) ks.high kt.high
      (fun _ _ => by rw [sub_self]; exact High.zero) _
  · rw [hw.val,hv.val,hu.val,hs.val,ht.val]
  · refine (hasDifZ_logTrapβ_arc hw.arc hv.arc hu.arc hs.arc ht.arc (.const _) hw.soft
      hv.soft hu.soft zero_mem_delta ks.start.ne' kt.start.ne' d c).congr_value ?_
    rw [hw.dif.difZ,hv.dif.difZ,hu.dif.difZ,hs.dif.difZ,ht.dif.difZ, difZ_const,
      zero_smul,add_zero,hw.val,hv.val,hu.val, ← hs.val, ← ht.val,
      mul_div_cancel_right₀ _ ks.start.ne',mul_div_cancel_right₀ _ kt.start.ne']

end

/-! ## Frequency variation -/

def tune (a : Bowl) (f : K → K) : Bowl := {a with f := f}

/-- Perturbing a bowl's frequency; the velocity is df. -/
structure Beat (c : K) (p : ℝ) (a : Bowl) (f : K → K → K) (df : K → K) : Prop where
  nonneg : 0 ≤ p
  serving : a.Serving
  tuned (t) : t ∈ delta → (tune a (f t)).Serving
  slow (ψ) : Steady (2*p) (fun t => f t ψ)
  beat (ψ) : Flux c (fun t => f t ψ) (a.f ψ) (df ψ)

variable {a b : Bowl} {f : K → K → K} {df : K → K}

def tremolo (a : Bowl) (df : K → K) (c t ψ : K) :=
  a.f ψ + t * (df ψ / c)

theorem exists_beat [IntegrationTheory] [GenericTheory]
    (hp : 0 ≤ p) (ha : a.Serving) (e : PeriodicAngle df) (l : Lifts df) :
    ∃ c, c ≠ 0 ∧ Beat c p a (tremolo a df c) df := by
  obtain ⟨r,hr⟩ := some_price (l.div ha.lifts (fun ψ _ => (ha.pos ψ).ne'))
    (fun ψ _ hk => congrArg₂ (· / ·) (e ψ hk) (ha.periodic ψ hk))
  let c := mon (r-2*p)
  have ec : ExactPrice (r-2*p) c := .mon _
  have z ψ : tremolo a df c 0 ψ = a.f ψ := by rw [tremolo,zero_mul,add_zero]
  have B ψ : Steady (2*p) (fun t => tremolo a df c t ψ) := by
    refine ⟨mul_nonneg (by norm_num) hp, by rw [z]; exact ha.pos _, fun t ht => ?_⟩
    rw [z,tremolo,add_div,div_self (ha.pos ψ).ne',add_sub_cancel_left,
      mul_div_assoc,div_right_comm]
    simpa only [zero_add, sub_sub_cancel] using
      (show High 0 t from ht).mul_price ((hr.apply ψ).div ec.low)
  refine ⟨c,ec.ne_zero,hp,ha,fun t ht => ⟨ha.beta,fun ψ => (B ψ).pos ht,
    ha.lifts.add (.mul (.const _) (l.div (.const _) (fun _ _ => ec.ne_zero))), ?_⟩, B, ?_⟩
  · intro ψ k hk
    simp only [tune,tremolo,e ψ hk,ha.periodic ψ hk]
  · intro ψ
    have id : Flux c (fun t => t) 0 c := ⟨.id,rfl,.id⟩
    have g := (Flux.const (a.f ψ)).add (id.mul (.const (df ψ/c)))
    rw [zero_mul, add_zero, zero_add, zero_mul, add_zero, mul_div_cancel₀ _ ec.ne_zero] at g
    exact g

def radial (f : K) (u : Orbital) : Orbital :=
  fun y => (2*f)⁻¹ • difZ u y y

def torsion (f : K) (u : Orbital) : K :=
  (kip2 u (radial f u)).im / (kip2 u u).re

/-- Variation before adjusting phase. -/
def recoil (a : Bowl) (df : K → K) (X : Pattern KC) :=
  a.std (fun ψ => df ψ • radial (a.f ψ) (X ψ))

namespace Beat

variable (h : Beat c p a f df)
include h

theorem D_slow (ψ) : Steady (2*p) (fun t => (tune a (f t)).D ψ) :=
  ((h.slow ψ).scale (abs_pos.mpr h.serving.beta)).root

theorem width_slow (ψ) : Steady (2*p) (fun t => (tune a (f t)).width ψ) :=
  (h.D_slow ψ).ratio (abs_pos.mpr h.serving.beta)

theorem beat' (ψ) :
    Flux c (fun t => f t ψ) (a.f ψ) (df ψ / a.f ψ * a.f ψ) := by
  rw [div_mul_cancel₀ _ (h.serving.pos _).ne']
  exact h.beat ψ

variable [ElemTheory]

theorem D_flux (ψ) :
    Flux c (fun t => (tune a (f t)).D ψ) (a.D ψ) (df ψ / a.f ψ / 2 * a.D ψ) :=
  .root (((Flux.const |a.β|).mul (h.beat' ψ)).vel (by rw [zero_mul,zero_add,mul_left_comm]))
    ((h.slow ψ).scale (abs_pos.mpr h.serving.beta))

theorem width_flux [ArcTheory] (ψ) :
    Flux c (fun t => (tune a (f t)).width ψ) (a.width ψ)
      (-(df ψ / a.f ψ / 2) * a.width ψ) :=
  (h.D_flux ψ).leftDiv (h.D_slow ψ) |a.β|

theorem std [QuadTheory] {X} (hx : Laced p X) (ψ) :
    Motion c (fun t => (tune a (f t)).std X ψ) (a.std X ψ) (-recoil a df X ψ) := by
  have e : df ψ • radial (a.f ψ) (X ψ) =
      -((df ψ / a.f ψ / 2) • (X ψ + qDilGen (X ψ))) := by
    funext y
    simp only [radial, qDilGen, Pi.smul_apply, Pi.neg_apply, Pi.add_apply]
    rw [neg_add, ← add_assoc, add_neg_cancel, zero_add, smul_neg, neg_neg, ← mul_smul,
      div_eq_mul_inv, div_eq_mul_inv, mul_inv_rev, mul_assoc]
  refine (Motion.smul ((h.beat' ψ).root (h.slow ψ))
    (motion_dil h.nonneg (h.D_slow ψ) (h.D_flux ψ) (hx.band ψ))).vel ?_
  simp only [recoil,Bowl.std]
  rw [e, show ∀ s u, qDil s (-u) = -qDil s u from
    fun s u => map_neg (qDilLinear s) u,
    smul_neg, neg_neg, qDil_smulK, qDil_add_state, mul_comm _ (K.sqrt _),
    mul_smul, ← smul_add, ← smul_add]

end Beat

/-- Spelling of `freqTest` without track parameters. -/
def tunedTest (f : K) (u : Orbital) : Orbital :=
  radial f u - (KC.I * (torsion f u : KC)) • u

theorem phase_free (a : Bowl) (df : K → K) (X : Pattern KC) (ψ) (F : Orbital)
    (e : conj (kip2 (a.std X ψ) F) = kip2 (a.std X ψ) F) :
    (kip2 (recoil a df X ψ) F).re =
    (kip2 (a.std (fun x => df x • tunedTest (a.f x) (X x)) ψ) F).re := by
  have k := congrArg KC.im e
  rw [KC.conj_im] at k
  have z : (kip2 (a.std X ψ) F).im = 0 := by linarith only [k]
  let r := KC.I * (torsion (a.f ψ) (X ψ) : KC)
  have rr : r.re = 0 := by simp [r,KC.mul_re]
  have diff : a.std (fun x => df x • tunedTest (a.f x) (X x)) ψ =
      recoil a df X ψ - df ψ • r • a.std X ψ := by
    simp only [recoil,Bowl.std]
    rw [show tunedTest (a.f ψ) (X ψ) = radial (a.f ψ) (X ψ) - r • X ψ from rfl,
      smul_sub, qDil_sub_state, smul_sub, qDil_smulK, qDil_smulK, qDil_smul,
      smul_comm (K.sqrt _) (df ψ), smul_comm (K.sqrt _) (df ψ), smul_comm (K.sqrt _) r]
  rw [diff, kip2_sub_left, kip2_real_left, kip2_smul_left, KC.sub_re, KC.smul_re,
    KC.mul_re,KC.conj_re,rr,z,mul_zero,zero_mul,sub_self,mul_zero,sub_zero]

/-! ## Target response -/

section

theorem logTrap_zero_w (d s t θ v u) : logTrapβ d s t θ 0 v u = 0 := by
  simpa only [zero_smul] using logTrapβ_smulK_w d s t θ 0 0 v u
theorem logTrap_zero_v (d s t θ w u) : logTrapβ d s t θ w 0 u = 0 := by
  simpa only [zero_smul] using logTrapβ_smulK_v d s t θ 0 w 0 u

theorem width_pos (ha : a.Serving) (ψ) : 0 < a.width ψ :=
  div_pos (abs_pos.mpr ha.beta) (D_pos ha ψ)

variable [IntegrationTheory] [GenericTheory] [ArcTheory] [FourierTheory]

theorem Motion.slope {f : K → Orbital} {a v} (h : Motion c f a v) : SoftZ v := by
  rw [← h.point_dif]
  exact softZ_difZ_arc h.arc h.soft zero_mem_delta _

variable [ElemTheory] [QuadTheory]

theorem Beat.trap (h : Beat c p a f df) (hb : b.Serving) {w v}
    (hw : Laced p w) (hv : Laced p v) (ψ : K)
    {u u₀ du} (hu : Motion c u u₀ du) (d) :
    Motion c (fun t => bowlTrap d (tune a (f t)) b w v ψ (u t))
      (bowlTrap d a b w v ψ u₀)
      (bowlTrap d a b w v ψ du +
        (-(df ψ / a.f ψ / 2)) • bowlTrap (.s :: d) a b w v ψ u₀) := by
  simp only [grain_eq]
  rw [← oint_smul, ← oint_add]
  refine Motion.mean (fun x => ?_) (fun t m =>
    grain_some d (h.tuned t m) hb hw hv ψ (hu.soft t m))
  have w' := hw.band (ψ-x)
  have v' := hv.band (ψ-x)
  have k := Steady.const (h.width_slow ψ).nonneg (width_pos hb (ψ-x))
  refine (Motion.scale (1 - K.cos x) (motion_trap h.nonneg (h.width_slow ψ) k
    (h.width_flux ψ) (dt := 0) (by rw [zero_mul]; exact .const _)
    (.const w'.softZ) (.const v'.softZ) hu (fun _ _ => w') (fun _ _ => v')
    d (a.sign*x/2))).vel ?_
  dsimp only
  rw [zero_smul,add_zero,logTrap_zero_w,logTrap_zero_v,zero_add,zero_add,smul_add,
    smul_comm _ (-(df ψ / a.f ψ / 2))]
  rfl

theorem Beat.net (h : Beat c p a f df) (hb : b.Serving) {w v}
    (hw : Laced p w) (hv : Laced p v) (ψ : K)
    {u u₀ du} (hu : Motion c u u₀ du) (ℓ : K) :
    Motion c (fun t => netRate ℓ (tune a (f t)) b w v ψ (u t))
      (netRate ℓ a b w v ψ u₀)
      (netRate ℓ a b w v ψ du + (df ψ / a.f ψ) • dNetRate a b w v ψ u₀) := by
  simp only [net_formula,dNet_formula]
  refine ((Motion.cscale (netDelay ℓ a b (stdM w v) ψ) hu).add
    (Motion.scale (onOpp (-1) a b) (h.trap hb hw hv ψ hu []))).vel ?_
  have e (k : K) : onOpp (-1) a b * -(k/2) = k * onOpp 2⁻¹ a b := by
    unfold onOpp; split
    · rw [neg_one_mul, neg_neg, div_eq_mul_inv]
    · rw [zero_mul, mul_zero]
  rw [smul_add, ← add_assoc, ← mul_smul, ← mul_smul, e]

variable [KIPTheory] [CLogTheory]

/-- Half of a quadratic response comes from the bra, half from the ket. -/
theorem Beat.net_pair (h : Beat c p a f df) (hb : b.Serving) {w}
    (hw : Laced p w) (ψ : K) {u u₀ du} (hu : Motion c u u₀ du) (ℓ : K) :
    Flux c (fun t => (kip2 (u t) (netRate ℓ (tune a (f t)) b w w ψ (u t))).re)
      (kip2 u₀ (netRate ℓ a b w w ψ u₀)).re
      (2 * (kip2 du (netRate ℓ a b w w ψ u₀)).re +
        df ψ / a.f ψ * (kip2 u₀ (dNetRate a b w w ψ u₀)).re) := by
  refine (hu.ip (h.net hb hw hw ψ hu ℓ)).re.vel ?_
  rw [kip2_add_right, kip2_real_right, (net_law _).adjoint h.serving hb hw hw hu.slope hu.soft₀,
    ← kip2_conj_symm _ du, KC.add_re, KC.add_re, KC.conj_re, KC.smul_re, two_mul, add_assoc]

end

section
variable [IntegrationTheory] [GenericTheory] [QuadTheory]

theorem std_laced {X} (ha : a.Serving) (hx : Laced p X) :
    ∃ r, Laced r (a.std X) := by
  have n (ψ) := (D_pos ha ψ).ne'
  obtain ⟨r,hr⟩ := some_price (lift_D ha) (per_D ha)
  obtain ⟨s,hs⟩ := some_price_inv (lift_D ha) (per_D ha) n
  refine ⟨p + -(min r s), of_clear (.smul ha.lifts.sqrt ⟨?_,?_⟩) ?_⟩
  · exact liftsOn_qDil (lift_D ha) (clearL hx).lifts (fun _ _ => n _)
  · intro ψ _
    refine band_qDil (hx.band ψ) ((hr.apply ψ).mono (by rw [neg_neg]; exact min_le_left _ _)) ?_
    simpa only [inv_inv] using
      ((hs.apply ψ).mono (min_le_right r _)).inv (inv_ne_zero (n ψ))
  · intro ψ k hk
    simp only [Bowl.std, hx.periodic ψ hk, per_D ha ψ hk, ha.periodic ψ hk]

variable [KIPTheory] [CLogTheory]

theorem lift_std_net (ha : a.Serving) (hb : b.Serving) (hp : 0 ≤ p)
    {X w} (hx : Laced p X) (hw : Laced p w) (ℓ) :
    Lifts (fun ψ => (kip2 (a.std X ψ) (netRate ℓ a b w w ψ (a.std X ψ))).re) := by
  obtain ⟨r,g⟩ := std_laced ha hx
  obtain ⟨s,hs,le,fee⟩ := give ha hb p r
  exact ((clearL (widen g le)).ip (clearL
    ((net_law _).laced ha hb hp hs hw hw (widen g le) fee))).re

variable [ArcTheory] [ElemTheory] [FourierTheory]

theorem Beat.entry (h : Beat c p a f df) (hb : b.Serving)
    {X w} (hx : Laced p X) (hw : Laced p w) (ℓ) :
    let u := a.std X
    Flux c (fun t =>
      let a' := tune a (f t)
      (netEntry ℓ a' b (a'.std X) w (a'.std X) w).re)
      (netEntry ℓ a b u w u w).re
      ((∫ᶻ ψ, df ψ / a.f ψ * (kip2 (u ψ) (dNetRate a b w w ψ (u ψ))).re ∂circleZ) -
        2 * (netEntry ℓ a b u w
          (a.std (fun ψ => df ψ • tunedTest (a.f ψ) (X ψ))) w).re) := by
  simp only [netEntry, re_integralZ]
  rw [← integralZ_const_mul, ← integralZ_sub]
  refine Flux.mean (fun ψ => ?_) (fun t m => lift_std_net (h.tuned t m) hb h.nonneg hx hw ℓ)
  have v := h.std hx ψ
  refine (h.net_pair hb hw ψ v ℓ).vel ?_
  rw [kip2_neg_left, KC.neg_re, phase_free, mul_neg, neg_add_eq_sub]
  rw [kip2_conj_symm]
  exact ((net_law _).adjoint h.serving hb hw hw v.soft₀ v.soft₀ _).symm

theorem test_entry {X w} (ha : a.Serving) (hb : b.Serving) (hx : Laced p X) (hw : Laced p w)
    (ℓ) (D : K → K) (l : Lifts D) (e : PeriodicAngle D) :
    let u := a.std X
    let df := fun ψ => D ψ / a.β
    HasDifZ (fun g : K → K =>
        let a' := tune a (fun ψ => g ψ / a.β)
        (netEntry ℓ a' b (a'.std X) w (a'.std X) w).re)
      (fun ψ => a.β * a.f ψ) D
      ((∫ᶻ ψ, df ψ / a.f ψ * (kip2 (u ψ) (dNetRate a b w w ψ (u ψ))).re ∂circleZ) -
        2 * (netEntry ℓ a b u w
          (a.std (fun ψ => df ψ • tunedTest (a.f ψ) (X ψ))) w).re) := by
  obtain ⟨c,ne,h⟩ := exists_beat (le_max_right p 0) ha
    (fun ψ _ k => congrArg (· / a.β) (e ψ k)) (l.div (.const _) (fun _ _ => ha.beta))
  refine (h.entry hb (widen hx (le_max_left _ _))
    (widen hw (le_max_left _ _)) ℓ).dif.congr_line (Filter.Eventually.of_forall (fun t => ?_))
  dsimp only
  refine congrArg (fun z => (netEntry ℓ (tune a z) b ((tune a z).std X) w
    ((tune a z).std X) w).re) (funext fun ψ => ?_)
  rw [tremolo,Pi.add_apply,Pi.smul_apply,zero_add,smul_eq_mul,smul_eq_mul, add_div,
    mul_div_cancel_left₀ _ ha.beta, mul_assoc, mul_div_cancel₀ _ ne,mul_div_assoc]

end
end Principal
open Principal

theorem makeLeadingTheory [ArcTheory] [ElemTheory] [IntegrationTheory] [GenericTheory]
    [FourierTheory] [QuadTheory] [KIPTheory] [CLogTheory] : LeadingTheory where
  flatRateLaw := flat_law
  netRateLaw := net_law
  dNetRateLaw := dNet_law
  flatEntryLaw ℓ := entry_law (flat_law ℓ)
  netEntryLaw ℓ := entry_law (net_law ℓ)
  netEntry_eq := net_entry
  test_netEntry ha hb hx hw ℓ D l e := test_entry ha hb hx hw ℓ D l e

end
scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.ADS.Wave.Mem.makeLeadingTheory

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.Mem
