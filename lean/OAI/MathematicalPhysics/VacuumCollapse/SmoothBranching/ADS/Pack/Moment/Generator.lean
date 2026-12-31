module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Pack.APIExpanded
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Pack.APISpin
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.CommonEmptyKPolar

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseArcRender

/-!
# Primitive generators for moments

Three Hermitian actions `energy`, `time`, `rang b` isolate the quadratic and
first-order pieces of the moments. This file treats them as operators on
packets, in particular proving the infinitesimal motion statements (on all
soft packets). Also form Weyl products with angular multipliers.

Cf. ADS qpack on the moments.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Pack.Moment

set_option autoImplicit false

@[expose] public section

noncomputable section

open ZoomCalc KSpin Set
open scoped ComplexConjugate

variable [Zoom]

def energy (x : Rad) : Rad := fun z => erg z • x z

def time (x : Rad) : Rad :=
  fun z => (-KC.I) • (difZ x z (tdir z) + x z)

/-- The class of operators needed for making angular moments. -/
structure Primitive (S : Rad → Rad) : Prop where
  lin : CLinOn SoftZ S
  rad {p : ℝ} {x : Rad} : RadBand p x → RadBand p (S x)
  tube {p : ℝ} {s : RayRow} (hs : RowGood p s) {x : Rad} :
    Tube p s x → Tube p s (S x)
  adj {x y : Rad} : SoftZ x → SoftZ y → kip2 y (S x) = kip2 (S y) x
  price {p : ℝ} {x : Rad} (h : Band p x) {a : ℝ} :
    Price a x → Price (a-2*p) (S x)
  lifts {X R : Type} [Reps X R] {s : Set X} {x : X → Rad} {p : ℝ}
      (h : ∀ i ∈ s, Band p (x i)) :
    LiftPacket x s → LiftPacket (fun i => S (x i)) s
  arc {x : K → Rad} {p : ℝ} (h : ∀ t ∈ delta, Band p (x t)) :
    Arc x → Arc (fun t => S (x t))

/-! ## Infinitesimal motions -/

/-- Motion M t differentiates at zero to i S. For each bandwidth p the motion
has good properties on a small disc (of exponent 2p-c). -/
structure Flow (c : ℝ) (S : Rad → Rad) (M : K → Rad → Rad) : Prop where
  zero (x) : M 0 x = x
  lin (t) : IsLinearMap KC (M t)
  deriv {x : Rad} (hx : SoftZ x) (z : Sp) :
    HasDifZ (fun t => M t x z) 0 1 (KC.I • S x z)
  tight {p : ℝ} (hp : 0 ≤ p) {t : K} : High (2*p-c) t → TightMotion (M t)
  tube {p : ℝ} {s : RayRow} (hs : RowGood p s) {x : Rad} (hx : Tube p s x)
      {t : K} (ht : High (2*p-c) t) :
    Tube p s (M t x)
  arc {p : ℝ} (hp : 0 ≤ p) {x : Rad} (hx : Band p x) :
    Arc (fun t => M (mon (2*p-c) * t) x)

theorem scale_high (p : ℝ) {t : K} (ht : t ∈ delta) : High p (mon p * t) := by
  simpa using (Price.mon p).mul_high ht

theorem scaled_diff {A : Type} [AddCommGroup A] [Module K A] [Prices A] [PriceGroup A]
    [PriceSMul K A]
    {f : K → A} {v : A}
    (h : HasDifZ f 0 1 v) (a : K) :
    HasDifZ (fun t => f (a*t)) 0 1 (a • v) :=
  (h.dir_smul a).congr_line (.of_forall fun t => by simp [mul_comm])

/-- Pointwise derivative to packet derivative. Use Cauchy bounds on arc slopes. -/
theorem packet_diff [ArcTheory] {f : K → Rad} {y : Rad} (hf : Arc f)
    {a : ℝ} (pf : ∀ t ∈ delta, Price a (f t))
    (dy : ∀ z, HasDifZ (fun t => f t z) 0 1 (y z)) :
    HasDifZ f 0 1 y := by
  intro p
  let q := max (p-a) 1
  refine ⟨q, fun t ht ne z => ?_⟩
  have tq : t ∈ delta := ht.high (lt_of_lt_of_le zero_lt_one (le_max_right _ _))
  have h := ArcTheory.shift (hf.apply z)
  have g := h.price_sub
    (ArcTheory.price_shift (hf.apply z) (fun t e => (pf t e).apply z))
    tq zero_mem_delta (show Price q (t-0) by rwa [sub_zero])
  rw [shiftZ, slopeZ_of_ne _ _ _ ne, slopeZ_zero, (dy z).difZ] at g
  exact g.mono (by linarith only [show p-a ≤ q from le_max_left _ _])

namespace Flow

variable {c p : ℝ} {S : Rad → Rad} {M : K → Rad → Rad} (h : Flow c S M) {x y : Rad}
include h

theorem scaled (hx : SoftZ x) (z : Sp) (a : K) :
    HasDifZ (fun t => M (a*t) x z) 0 1 (a • (KC.I • S x z)) :=
  scaled_diff (h.deriv hx z) _

variable [ArcTheory] [IntegrationTheory] [GenericTheory]

theorem diff (hx : SoftZ x) : HasDifZ (fun t => M t x) 0 1 (KC.I • S x) := by
  obtain ⟨p, b, hp⟩ := (hx.bands.and (Filter.eventually_ge_atTop 0)).exists
  obtain ⟨a, r⟩ := hx.exists_price
  let m := mon (2*p-c)
  have g : HasDifZ (fun t => M (m*t) x) 0 1 (m • (KC.I • S x)) :=
    packet_diff (a := a) (h.arc hp b)
      (fun _ e => (h.tight hp (scale_high _ e)).price r)
      (fun z => h.scaled hx z _)
  have nz : m ≠ 0 := (ExactPrice.mon _).ne_zero
  simpa only [mul_inv_cancel_left₀ nz, inv_smul_smul₀ nz] using scaled_diff g m⁻¹

omit [ArcTheory] [IntegrationTheory] [GenericTheory] in
theorem linear : CLinOn SoftZ S where
  zero := by
    funext z
    have g := h.deriv (show SoftZ (0 : Rad) from .zero) z
    simp only [(h.lin _).map_zero] at g
    exact (smul_eq_zero.mp (g.uniq (.const _))).resolve_left KC.I_ne_zero
  combo := by
    intro x y hx hy a b
    funext z
    have k : SoftZ (a • x + b • y) := (hx.const_smul a).add (hy.const_smul b)
    have g := h.deriv k z
    simp only [(h.lin _).map_add, (h.lin _).map_smul, Pi.add_apply, Pi.smul_apply] at g
    have e := g.uniq (((HasDifZ.const a).smul' (h.deriv hx z)).add
      ((HasDifZ.const b).smul' (h.deriv hy z)))
    rw [zero_smul, zero_smul, zero_add, zero_add, smul_comm a, smul_comm b,
      ← smul_add] at e
    exact smul_right_injective _ KC.I_ne_zero e

/-- Pass from motions preserving a closed subspace to their derivative. -/
theorem preserve {P : Rad → Prop} (closed : ClosedPack P) (sub : CLocus P)
    (hx : SoftZ x) (px : P x) {b : ℝ}
    (hp : ∀ t, High b t → P (M t x)) : P (S x) := by
  have g : P (KC.I • S x) := by
    apply closed
    intro a
    obtain ⟨r, e⟩ := h.diff hx a
    obtain ⟨q, hq⟩ := exists_gt (max b r)
    obtain ⟨hb, hr⟩ := max_lt_iff.mp hq
    have f := e (mon q) ((Price.mon q).mono hr.le) (ExactPrice.mon q).ne_zero
    simp only [zero_add, smul_eq_mul, mul_one, h.zero] at f
    exact ⟨_, sub.smulK (sub.sub (hp _ ((Price.mon q).high hb)) px) (mon q)⁻¹,
      by rw [← neg_sub]; exact f.neg⟩
  simpa only [inv_smul_smul₀ KC.I_ne_zero] using sub.smul g KC.I⁻¹

omit h [IntegrationTheory] [GenericTheory] in
theorem neg_band (hp : ¬ 0 ≤ p) (b : Band p x) : x = 0 := by
  funext z
  change x z = 0
  by_contra ne
  exact hp (by linarith only [b.uncertainty ne])

theorem band (b : Band p x) : Band p (S x) := by
  by_cases hp : 0 ≤ p
  · have l : CLocus (Band p : Rad → Prop) :=
      ⟨.zero, fun a b => a.add b, fun a t => a.const_smul t⟩
    exact h.preserve closed_phaseBand l b.softZ b (fun _ e => (h.tight hp e).band hp b)
  rw [neg_band hp b, h.linear.zero]
  exact .zero

theorem rad (b : RadBand p x) : RadBand p (S x) := by
  by_cases hp : 0 ≤ p
  · exact h.preserve closed_radBand RadBand.locus b.band.softZ b
      (fun _ e => (h.tight hp e).rad hp b)
  rw [neg_band hp b.band, h.linear.zero]
  exact .zero

theorem essence (b : ess x) : ess (S x) := by
  obtain ⟨q, bx⟩ := b.softZ.bands.exists
  have l : CLocus helic := ⟨helic.zero, helic.add, fun g t => g.smul t⟩
  exact ⟨(h.band bx).softZ, h.preserve closed_helic l b.softZ b.helic
    (fun _ g => (h.tight (p := 0) le_rfl g).helic b.helic)⟩

theorem on_tube [TubeTheory] {s : RayRow} (hs : RowGood p s)
    (b : Tube p s x) : Tube p s (S x) :=
  h.preserve hs.tubeRules.closed Tube.locus (b.rad hs).band.softZ b
    (fun _ => h.tube hs b)

omit [ArcTheory] [GenericTheory] in
theorem adj [KIPTheory] (hx : SoftZ x) (hy : SoftZ y) :
    kip2 y (S x) = kip2 (S y) x := by
  obtain ⟨p, bx, by', hp⟩ := (hx.bands.and (hy.bands.and (Filter.eventually_ge_atTop 0))).exists
  let m := mon (2*p-c)
  have t {z} (hz : z ∈ delta) : TightMotion (M (m*z)) :=
    h.tight hp (scale_high _ hz)
  have g := KIPTheory.hasDifZ_kip2_arc (h.arc hp by') (h.arc hp bx)
    (fun _ e => ((t e).soft hy).integrableZ) (fun _ e => ((t e).soft hx).integrableZ)
    zero_mem_delta 1
  have d {w} (hw : SoftZ w) :
      (fun z => difZ (fun s => M (mon (2*p-c)*s) w z) 0 1) = m • (KC.I • S w) :=
    funext fun z => (h.scaled hw z m).difZ
  have f : ∀ᶠ z in nhdsZ (0 : K), z ∈ delta := by
    simpa only [mem_delta, sub_zero] using eventually_high_nhdsZ (x := (0 : K)) 0
  have e := g.uniq ((HasDifZ.const (kip2 y x)).congr
    (f.mono fun _ ez => ((t ez).kip hy hx).symm))
  rw [d hx, d hy, mul_zero, h.zero, h.zero, kip2_real_left, kip2_real_right,
    kip2_I_left, kip2_smul_right, ← smul_add, neg_mul] at e
  have e' := (smul_eq_zero.mp e).resolve_left (ExactPrice.mon _).ne_zero
  exact mul_left_cancel₀ KC.I_ne_zero (neg_add_eq_zero.mp e').symm

omit [GenericTheory] [IntegrationTheory] in
theorem price (b : Band p x) {a : ℝ} (px : Price a x) :
    Price (c+a-2*p) (S x) := by
  by_cases hp : ¬ 0 ≤ p
  · rw [neg_band hp b, h.linear.zero]
    exact .zero
  push Not at hp
  intro z
  let m := mon (2*p-c)
  have e := ((h.arc hp b).apply z).price_difZ
    (fun t ht => ((h.tight hp (scale_high _ ht)).price px).apply z)
    zero_mem_delta (Price.one (A := K))
  rw [add_zero, (h.scaled b.softZ z m).difZ] at e
  have d : ExactPrice (2*p-c) m := ExactPrice.mon _
  have g := ExactPrice.I.inv.price.smul (d.inv.price.smul e)
  rw [inv_smul_smul₀ d.ne_zero, inv_smul_smul₀ KC.I_ne_zero,
      show -0 + (-(2*p-c) + a) = c+a-2*p by ring] at g
  exact g

end Flow

section Commute
variable [TubeTheory] {c : ℝ} {S : Rad → Rad} {M : K → Rad → Rad}
  (h : Flow c S M) {x : Rad}
include h

theorem Flow.flip (hx : SoftZ x) (e : ∀ t, M t (rflip x) = rflip (M t x)) :
    S (rflip x) = rflip (S x) := by
  funext z j
  have g := (h.deriv (rflip_laws.soft hx) z).apply j
  simp_rw [e] at g
  exact mul_left_cancel₀ KC.I_ne_zero (g.uniq ((h.deriv hx (antip z)).apply j.rev))

theorem Flow.spin (hx : SoftZ x) (r : KS3)
    {c' : ℝ} {S' : Rad → Rad} {M' : K → Rad → Rad} (k : Flow c' S' M')
    (e : ∀ t, M t (rspin r x) = rspin r (M' t x)) :
    S (rspin r x) = rspin r (S' x) := by
  funext z
  have g := h.deriv ((rspin_laws r).soft hx) z
  simp_rw [e] at g
  exact smul_right_injective _ KC.I_ne_zero (g.uniq (k.deriv hx (Pack.spin r⁻¹ z)))

theorem Flow.dil (hx : SoftZ x) {a : K} (ha : 0 < a)
    (e : ∀ᶠ t in nhdsZ 0, M t (rdil a x) = rdil a (M t x)) :
    S (rdil a x) = rdil a (S x) := by
  funext z
  apply smul_right_injective _ KC.I_ne_zero
  refine (h.deriv ((rdil_laws ha).soft hx) z).uniq ?_
  dsimp only
  rw [rdil, smul_comm KC.I a]
  exact ((h.deriv hx _).const_smul a).congr
    (e.mono fun t g => congrFun g.symm z)

end Commute

/-! ## The three motions -/

theorem energy_flow [TubeTheory] [ElemTheory] : Flow 0 energy rshift where
  zero := rshift_zero
  lin := rshift_linear
  deriv {x} _ z := by
    have d : HasDifZ (fun t => t * erg z) 0 1 (erg z) := by
      simpa using ((HasDifZ.id (x := (0:K)) (v := 1)).mul (.const (erg z)))
    refine (d.phase.smul' (.const (x z))).congr_value ?_
    rw [energy, zero_mul, KC.phase_zero, one_mul, smul_zero, add_zero, mul_smul]
    congr 1
    funext j; exact (KC.smul_def ..).symm
  tight hp _ ht := tight_rshift (ht.price.mono (by linarith only [hp]))
  tube hs _ hx _ ht := hx.rshift_same hs (ht.price.mono (by linarith only [hs.width_pos]))
  arc {p} _ _ hx := by
    simp only [sub_zero]
    exact arc_rshift (fun _ _ => hx)
      (fun t ht => by simpa using scale_high (2*p) ht)
      ((Arc.const _).mul Arc.id) (.const _)

theorem add_pos_tiny {t : K} (ht : High 0 t) : 0 < 1 + t := by
  have g : |t| < 1 := by simpa using ht.abs_lt (ExactPrice.one (A := K)).low
  linarith only [(abs_lt.mp g).1]

theorem time_flow [TubeTheory] [ArcTheory] [ElemTheory] :
    Flow 0 time (fun t => rdil (1+t)) where
  zero := by simp only [add_zero]; exact rdil_one
  lin t := rdil_linear _
  deriv {x} hx z := by
    have d : HasDifZ (fun t : K => 1+t) 0 1 1 :=
      (HasDifZ.add (.const _) .id).congr_value (zero_add _)
    have g : HasDifZ (fun t : K => K.sqrt (1+t) • z) 0 1 (tdir z) := by
      simpa [tdir] using (d.sqrt (by simp)).smul (.const z)
    refine (d.smul (g.comp (hx.holAt _))).congr_value ?_
    rw [time, smul_smul, mul_neg, KC.I_mul_I]
    simp [add_comm]
  tight {p} hp {t} ht := by
    have h : High 0 t := ht.mono (by linarith only [hp])
    exact tight_rdil (add_pos_tiny h) (ExactPrice.one.add h)
  tube hs _ hx _ ht := hx.rdil_same hs (by
    rw [add_sub_cancel_left]; exact ht.price.mono (by linarith only [hs.width_pos]))
  arc {p} hp _ hx := by
    simp only [sub_zero]
    exact arc_rdil hp (fun _ _ => hx) (by simp)
      (fun t ht => by simpa using scale_high (2*p) ht)
      ((Arc.const _).add ((Arc.const _).mul Arc.id)) (.const _)

def rot (b : Fin 3 → K) (t : K) : KS3 := KS3.exp (-((t/2) • b))

theorem rot_zero (b : Fin 3 → K) : rot b 0 = 1 := by
  simp [rot, KS3.exp_zero]

theorem small_rot [KPolarAPI] {p c : ℝ} (hp : 0 ≤ p) {b : Fin 3 → K}
    (pb : Price c b) {t : K} (ht : High (2*p-c) t) :
    -((t/2) • b) ∈ kBall (2*p) 0 ∧ rot b t ∈ kBall (2*p) 1 := by
  have d : ExactPrice 0 (2 : K) := by simpa only [map_ofNat] using ExactPrice.real (c := 2) two_ne_zero
  have e : -((t/2) • b) ∈ kBall (2*p) 0 := by
    change High (2*p) (_ - 0)
    simpa using ((ht.div d.low).smul_price pb).neg
  refine ⟨e, ?_⟩
  rw [← KS3.exp_zero]
  exact (KPolarAPI.tightZ_exp 0).mapsTo (by positivity) 0
    (show Price 0 (0 - (0 : Fin 3 → K)) by rw [sub_zero]; exact .zero) e

theorem ang_flow [TubeTheory] [KPolarAPI] [KGeom] [SpinTheory] [ArcTheory]
    {c : ℝ} {b : Fin 3 → K} (pb : Price c b) :
    Flow c (rang b) (fun t => rspin (rot b t)) where
  zero := by rw [rot_zero]; exact rspin_one
  lin _ := rspin_linear _
  deriv {x} hx z := by
    simp only [rspin, rot, KS3.exp_neg, inv_inv, rang, smul_smul,
      mul_neg, KC.I_mul_I, neg_neg, one_smul]
    simpa [KS3.exp_zero] using
      (hasDifZ_spin b z).comp (hx.holAt _)
  tight _ _ _ := rspin_laws _
  tube {p s} hs _ hx {t} ht := by
    apply hx.rspin_same hs
    have hp := hs.width_pos.le
    have g := KGeom.tightZ_ks3_mul.mapsTo (show 0 ≤ 2*p by positivity) (1, s.r)
      (mem_univ _) (show (rot b t, s.r) ∈ _ from mem_kBall_prod.mpr
        ⟨(small_rot hp pb ht).2, mem_kBall⟩)
    change rot b t * s.r ∈ kBall (2*p) (1*s.r) at g
    rw [one_mul] at g
    exact (show High (2*p) _ from kBall_symm g).price.mono (by linarith only [hp])
  arc {p} hp _ hx := by
    refine arc_rspin (fun _ _ => hx) ?_ ?_ (.const _)
    · intro t ht
      rw [mul_zero, rot_zero]
      exact (small_rot hp pb (scale_high _ ht)).2
    · apply (KPolarAPI.regularZ_exp.hol 0 (mem_univ _))
      · simp only [div_eq_mul_inv]
        exact .neg (.smul (.mul (.mul (.const _) Arc.id) (.const _)) (.const _))
      · exact fun t e => kBall_anti (by positivity) (small_rot hp pb (scale_high _ e)).1

/-! ## Families -/

theorem arc_deriv [ArcTheory] {x : K → Rad} {v : K → Sp} {p : ℝ}
    (hx : ∀ t ∈ delta, Band p (x t)) (ax : Arc x)
    (z : Sp) (av : Arc v) :
    Arc (fun t => difZ (x t) z (v t)) := by
  refine ArcTheory.arc_diag (fun t u => difZ (x t) z (v u)) ?_ ?_
  · exact fun t e => av.linear ((hx t e).softZ.holAt z).difZLinear
  · intro u _
    exact arc_of_hasDifZ (fun t e => (hx t e).hasDifZ z (v u)) (.of_forall fun _ => ax.apply _)

theorem arc_ang [ArcTheory] {x : K → Rad} {p : ℝ} {b : K → Fin 3 → K}
    (hx : ∀ t ∈ delta, Band p (x t)) (ab : Arc b) (ax : Arc x) :
    Arc (fun t => rang (b t) (x t)) :=
  arc_pi_iff.mpr fun z => (Arc.const (-KC.I)).smul'
    (arc_deriv hx ax z (free_spinGen.arc ab (.const z)))

section
variable [TransferTheory] [FilterTheory]
  {X R : Type} [Reps X R] {s : Set X} {x : X → Rad} {p : ℝ}

theorem lifts_deriv {v : X × Sp → Sp}
    (hx : ∀ i ∈ s, Band p (x i))
    (ax : LiftPacket x s) (av : LiftsOn v {q | q.1 ∈ s}) :
    LiftsOn (fun q => difZ (x q.1) q.2 (v q)) {q | q.1 ∈ s} :=
  LiftsOn.difZ_family
    (ax.comp (LiftsOn.id.fst.fst.pair LiftsOn.id.snd)
      (fun _ h => h.1))
    (fun _ e => (hx _ e).hol _) LiftsOn.id.snd av

theorem lifts_ang {b : X → Fin 3 → K} (hx : ∀ i ∈ s, Band p (x i))
    (ab : LiftsOn b s) (ax : LiftPacket x s) :
    LiftPacket (fun t => rang (b t) (x t)) s :=
  (LiftsOn.const (-KC.I)).smul
    (lifts_deriv hx ax (free_spinGen.lifts
      (ab.comp LiftsOn.id.fst (fun _ => id)) LiftsOn.id.snd))

end

section
variable {x y : Rad} {b : Fin 3 → K}

section
variable [ArcTheory] [TubeTheory] [GenericTheory] [IntegrationTheory] [KIPTheory]

theorem energy_prim [ElemTheory] : Primitive energy where
  lin := energy_flow.linear
  rad := energy_flow.rad
  tube hs := energy_flow.on_tube hs
  adj := energy_flow.adj
  price h _ px := by simpa only [zero_add] using energy_flow.price h px
  lifts _ ax :=
    (lifts_erg.comp LiftsOn.id.snd (fun _ _ => trivial)).smul ax
  arc _ ax := arc_pi_iff.mpr fun z => (Arc.const (erg z)).smul (ax.apply z)

variable [TransferTheory] [FilterTheory]

theorem time_prim [ElemTheory] : Primitive time where
  lin := time_flow.linear
  rad := time_flow.rad
  tube hs := time_flow.on_tube hs
  adj := time_flow.adj
  price h _ px := by simpa only [zero_add] using time_flow.price h px
  lifts h ax :=
    (LiftsOn.const (-KC.I)).smul
      ((lifts_deriv h ax ((LiftsOn.const (1/2:K)).smul LiftsOn.id.snd)).add ax)
  arc h ax := arc_pi_iff.mpr fun z =>
    (Arc.const (-KC.I)).smul' ((arc_deriv h ax z (.const (tdir z))).add (ax.apply z))

theorem ang_prim [KPolarAPI] [KGeom] [SpinTheory] (pb : Price 0 b) :
    Primitive (rang b) where
  lin := (ang_flow pb).linear
  rad := (ang_flow pb).rad
  tube hs := (ang_flow pb).on_tube hs
  adj := (ang_flow pb).adj
  price h _ px := by simpa only [zero_add] using (ang_flow pb).price h px
  lifts h := lifts_ang h (.const b)
  arc h := arc_ang h (.const b)

end

/-! ## Generator covariance -/

theorem energy_shift (x : Rad) (q : K) :
    energy (rshift q x) = rshift q (energy x) := by
  funext z
  exact smul_comm _ _ _

theorem energy_dil (x : Rad) {a : K} (ha : 0 < a) :
    energy (rdil a x) = a⁻¹ • rdil a (energy x) := by
  funext z
  rw [energy, rdil, Pi.smul_apply, rdil, energy, erg_smul,
    K.sq_sqrt ha.le, inv_smul_smul₀ ha.ne', mul_comm a, mul_smul]

variable [TubeTheory]

section
variable [ElemTheory]

theorem energy_flip (hx : SoftZ x) : energy (rflip x) = rflip (energy x) :=
  energy_flow.flip hx (fun _ => (rflip_rshift ..).symm)

theorem energy_spin (hx : SoftZ x) (r : KS3) :
    energy (rspin r x) = rspin r (energy x) :=
  energy_flow.spin hx r energy_flow (fun _ => (rspin_rshift ..).symm)

variable [ArcTheory]

theorem time_flip (hx : SoftZ x) : time (rflip x) = rflip (time x) :=
  time_flow.flip hx (fun _ => (rflip_rdil ..).symm)

theorem time_spin (hx : SoftZ x) (r : KS3) :
    time (rspin r x) = rspin r (time x) :=
  time_flow.spin hx r time_flow (fun _ => (rspin_rdil ..).symm)

omit [TubeTheory] [ArcTheory] [ElemTheory] in
theorem ev_pos : ∀ᶠ t : K in nhdsZ 0, 0 < 1 + t := by
  have g := eventually_high_nhdsZ (x := (0:K)) 0
  simp only [sub_zero] at g
  exact g.mono fun _ => add_pos_tiny

theorem time_dil (hx : SoftZ x) {a : K} (ha : 0 < a) :
    time (rdil a x) = rdil a (time x) :=
  time_flow.dil hx ha (ev_pos.mono fun t h => by
    rw [← rdil_mul h.le, ← rdil_mul ha.le, mul_comm])

theorem time_shift (hx : SoftZ x) (q : K) :
    time (rshift q x) = rshift q (time x + q • energy x) := by
  funext z
  apply smul_right_injective _ KC.I_ne_zero
  refine (time_flow.deriv ((rshift_laws q).soft hx) z).uniq ?_
  have g : HasDifZ (fun t => (1+t)*q*erg z) 0 1 (q*erg z) := by
    simpa using ((((HasDifZ.const (1:K)).add (HasDifZ.id (x := (0:K)) (v := 1))).mul
      (.const q)).mul (.const (erg z)))
  refine (((g.phase.smul' (time_flow.deriv hx z)).congr ?_).congr_value ?_)
  · exact ev_pos.mono fun t h => congrFun (rdil_rshift h.le q x).symm z
  · simp only [add_zero, one_mul, rdil_one, rshift, Pi.add_apply, Pi.smul_apply,
      energy, ← mul_smul]
    rw [smul_add, mul_comm KC.I, add_comm, mul_smul (_ * KC.I)]
    rw [show ((q*erg z : K) : KC) • x z = (q*erg z) • x z from
      funext fun _ => (KC.smul_def ..).symm]

end

omit [TubeTheory] in
theorem rang_param [ArcTheory] (hx : SoftZ x) (b c : Fin 3 → K) (s t : K) :
    rang (s • b + t • c) x = s • rang b x + t • rang c x := by
  funext z
  have h := hx.holAt z
  simp only [rang, Pi.add_apply, Pi.smul_apply, free_spinGen.add_left, free_spinGen.smul_left,
    ArcTheory.difZ_dir_add h, h.difZ_dir_smul, smul_add]
  rw [smul_comm s, smul_comm t]

variable [ArcTheory] [KPolarAPI] [KGeom] [SpinTheory]

theorem ang_some (b : Fin 3 → K) :
    ∃ c, Flow c (rang b) (fun t => rspin (rot b t)) :=
  (PriceFinite.exists_price b).imp (fun _ => ang_flow)

theorem ang_spin (hx : SoftZ x) (b : Fin 3 → K) (r : KS3) :
    rang (Matrix.mulVec r.rotate b) (rspin r x) = rspin r (rang b x) := by
  obtain ⟨_, h⟩ := ang_some b
  obtain ⟨_, k⟩ := ang_some (Matrix.mulVec r.rotate b)
  refine k.spin hx r h (fun t => ?_)
  rw [← rspin_mul, ← rspin_mul, rot, ← Matrix.mulVec_smul, ← Matrix.mulVec_neg,
    KS3.exp_rotate, inv_mul_cancel_right, rot]

theorem ang_shift (hx : SoftZ x) (b : Fin 3 → K) (q : K) :
    rang b (rshift q x) = rshift q (rang b x) := by
  obtain ⟨_, h⟩ := ang_some b
  funext z
  apply smul_right_injective _ KC.I_ne_zero
  have g := h.deriv ((rshift_laws q).soft hx) z
  simp_rw [rspin_rshift, rshift] at g
  refine g.uniq (((HasDifZ.const _).smul' (h.deriv hx z)).congr_value ?_)
  rw [zero_smul, zero_add, smul_comm]; rfl

theorem ang [IntegrationTheory] [GenericTheory] [TransferTheory] [FilterTheory] [KIPTheory] :
    AngLaws where
  lin b := (ang_some b).choose_spec.linear
  param := rang_param
  adj hx hy b := (ang_some b).choose_spec.adj hx hy
  rshift := ang_shift
  rspin := ang_spin
  rflip hx b := (ang_some b).choose_spec.flip hx (fun _ => (rflip_rspin ..).symm)
  rdil hx b _ ha := (ang_some b).choose_spec.dil hx ha (.of_forall fun _ => rspin_rdil ..)
  tube hs _ hx b := (ang_some b).choose_spec.on_tube hs hx
  band hx b := (ang_some b).choose_spec.band hx
  ess hx b := (ang_some b).choose_spec.essence hx
  rad hx b := (ang_some b).choose_spec.rad hx
  price hx _ _ _ pb px := (ang_flow pb).price hx px
  lifts := lifts_ang
  arc := arc_ang

variable [IntegrationTheory] [GenericTheory]

theorem diff_ang (hx : SoftZ x) (b : Fin 3 → K) :
    HasDifZ (fun t : K => rspin (KS3.exp ((t/2) • b)) x) 0 1 (-KC.I • rang b x) := by
  have h := scaled_diff ((ang_some b).choose_spec.diff hx) (-1)
  simpa only [rot, neg_one_mul, neg_div, neg_smul, neg_neg, one_smul] using h

omit [KPolarAPI] [KGeom] [SpinTheory] in
theorem diff_time [ElemTheory] (hx : SoftZ x) :
    HasDifZ (fun t => rdil t x) 1 1 (KC.I • time x) :=
  hasDifZ_line_iff.mp (by simpa only [smul_eq_mul, mul_one] using time_flow.diff hx)

end

/-! ## Insertions of angular weights -/

variable {p q : ℝ} {x : Rad} {w : KS2 → KC}

/-- Glue away the origin, using a hole of uniform width. -/
theorem glue_annular {X R A B : Type} [Reps X R] [Reps A B] [Zero A]
    {s : Set X} {f : X → A} {z : X → Sp} (az : LiftsOn z s)
    (h : ∀ i ∈ s, f i ≠ 0 → Low p (z i))
    (a : LiftsOn f {i | i ∈ s ∧ z i ≠ 0}) :
    LiftsOn f s := by
  refine LiftsOn.glue₂ (.ne az (.const 0)) (.high az p) ?_ a ?_
  · intro i _
    by_cases e : z i = 0
    · exact .inr (by rw [e]; exact .zero)
    · exact .inl e
  · exact (LiftsOn.const 0).congr fun i hi =>
      (not_ne_iff.mp (fun he => (not_low_iff.mpr hi.2) (h i hi.1 he))).symm

theorem dir_disc {z : Sp} (hz : Low p z) :
    MapsTo dir (disc (p+q) z) (kBall q (dir z)) := by
  intro a ha
  obtain ⟨r, e, h⟩ := (show High (p+q) (z-a) from (show High (p+q) (a-z) from ha).sub_symm)
  exact (price_sub_dir hz h).sub_symm.high (by linarith only [e])

theorem sky_nonzero {z : Sp} (h : skyMul w x z ≠ 0) : x z ≠ 0 :=
  fun e => h (by rw [skyMul, e, smul_zero])

theorem sky_lifts {X R : Type} [Reps X R] {s : Set X}
    {w : X → KS2 → KC} {x : X → Rad}
    (hx : ∀ i ∈ s, RadBand p (x i))
    (aw : LiftPacket w s) (ax : LiftPacket x s) :
    LiftPacket (fun i => skyMul (w i) (x i)) s :=
  glue_annular LiftsOn.id.snd (fun _ e g => (hx _ e).annular _ (sky_nonzero g))
    ((aw.comp (LiftsOn.id.fst.pair (liftsOn_dir.comp LiftsOn.id.snd
      (fun _ e => e.2))) (fun _ e => e.1)).smul (ax.mono fun _ => And.left))

section
variable [ArcTheory]

theorem sky_rad (hx : RadBand p x) (hq : 0 ≤ q) (hw : RegularZ q w univ) :
    RadBand (p+q) (skyMul w x) := by
  have le : p ≤ p+q := le_add_of_nonneg_right hq
  have ann := fun z (h : skyMul w x z ≠ 0) => hx.annular z (sky_nonzero h)
  refine ⟨⟨?_, fun z g => (hx.mono le).band.support z (sky_nonzero g), ?_⟩, ?_,
    fun z g => (ann z g).mono le⟩
  · exact glue_annular LiftsOn.id (fun z _ => ann z)
      ((hw.liftsOn.comp (liftsOn_dir.mono fun _ => And.right) (mapsTo_univ ..)).smul
        (hx.band.lifts.mono (subset_univ _)))
  · intro z
    by_cases e : Low p z
    · exact ((hw.hol _ trivial).comp ((hol_dir e).mono (disc_anti le))
        (dir_disc e)).smul' ((hx.band.hol z).mono (disc_anti le))
    · refine (Hol.const 0).congr ?_
      intro a g
      have high : High p a := by
        rw [← sub_add_cancel a z]
        exact (show High p (a-z) from disc_anti le g).add (not_low_iff.mp e)
      exact (not_ne_iff.mp (fun ne => not_low_iff.mpr high (ann _ ne))).symm
  · intro θ z j
    simp only [skyMul, Pi.smul_apply, dir_phase, hx.helic θ z j, smul_eq_mul]
    rw [mul_left_comm]

theorem sky_nice (hx : RadNice x) (hw : SmoothZ w univ) :
    RadNice (skyMul w x) := by
  obtain ⟨_, h⟩ := hx
  obtain ⟨_, q, e⟩ := hw.exists_regularZ_ge 0
  exact (sky_rad h q e).nice

theorem sky_tube [ExpandedTheory] [TubeTheory] {s : RayRow} (hs : RowGood p s)
    (hx : Tube p s x) (hw : RegularZ p w univ) :
    Tube p s (skyMul w x) :=
  Tube.of_expanded hs (sky_rad (hx.rad hs) hs.width_pos.le hw).helic
    (fun j => (hx.expanded hs j).smul_dir hs hw)

end

/-! ## Weyl ordering

The field bdir is direction-dependent, so keep the action
in symmetric form while decomposing the field into linear ones.
This avoids differentiating the direction map on all of momentum space.
-/

def anti (S : Rad → Rad) (w : KS2 → KC) (x : Rad) : Rad :=
  (1/2 : K) • (skyMul w (S x) + S (skyMul w x))

variable [ArcTheory]

theorem momAct_sum {J : Type} [Fintype J] {v : Sp → Sp}
    {V : J → Sp → Sp} {W : J → KS2 → KC}
    (eq : ∀ z i, v z i • w (dir z) = ∑ j, V j z i • W j (dir z))
    (h : ∀ j, SoftZ (skyMul (W j) x))
    (l : ∀ j, FreeLin (V j)) :
    momAct v w x = ∑ j, momAct (V j) (W j) x := by
  funext z
  rw [Finset.sum_apply]
  simp only [momAct, eq, Finset.sum_smul, ← Finset.smul_sum]
  congr 1
  conv_rhs => rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  rw [Finset.sum_add_distrib]
  congr 1
  simp_rw [smul_assoc]
  refine (HasDifZ.sum (fun j _ => ?_)).difZ
  have g := (((l j).dif (HasDifZ.id (x := z) (v := Pi.single i 1))).apply i).smul
    ((h j).hasDifZ z (Pi.single i 1))
  exact g.congr_value g.difZ.symm

def velocity (v : Sp → Sp) (c : K) (x : Rad) : Rad := fun z =>
  (-KC.I) • (difZ x z (v z) + c • x z)

theorem expandD (hx : SoftZ x) (z r : Sp) :
    difZ x z r = ∑ i, r i • difZ x z (Pi.single i 1) := by
  let h := (hx.holAt z).difZLinear
  change h r = ∑ i, r i • h (Pi.single i 1)
  rw [← Finset.sum_congr rfl (fun i _ => h.map_smul (r i) (Pi.single i 1)), ← map_sum]
  congr 1
  funext i
  simp [Finset.sum_apply, Pi.single_apply]

theorem momAct_linear {v : Sp → Sp} {c : K}
    (hv : FreeLin v) (hc : ∑ i, v (Pi.single i 1) i = c+c)
    (hx : SoftZ x) (hy : SoftZ (skyMul w x)) :
    momAct v w x = anti (velocity v c) w x := by
  funext z
  let y := skyMul w x
  have d (i : Fin 4) :
      difZ (fun a => v a i • w (dir a) • x a) z (Pi.single i 1) =
        v (Pi.single i 1) i • y z + v z i • difZ y z (Pi.single i 1) :=
    (((hv.dif HasDifZ.id).apply i).smul (hy.hasDifZ _ _)).difZ
  simp only [momAct, smul_assoc, d, smul_comm _ (w (dir z)), Finset.sum_add_distrib,
    ← Finset.sum_smul, hc, ← Finset.smul_sum]
  rw [← expandD hx, ← expandD hy]
  rw [anti, Pi.smul_apply, Pi.add_apply, skyMul, velocity, velocity]
  rw [show (2 * KC.I)⁻¹ = (1/2 : K) • (-KC.I) by
        rw [KC.smul_def]
        push_cast
        apply inv_eq_of_mul_eq_one_right
        linear_combination -KC.I_mul_I,
      smul_assoc, smul_comm (w _) (-KC.I), ← smul_add,
      smul_add (w _), smul_comm (w _) c, show w (dir z) • x z = skyMul w x z by rfl,
      add_smul]
  dsimp only [y]
  congr 2
  abel

omit [ArcTheory] in
theorem sky_one (x : Rad) : skyMul 1 x = x := funext fun _ => one_smul KC _

omit [ArcTheory] in
theorem anti_one (S : Rad → Rad) (x : Rad) : anti S 1 x = S x := by
  rw [anti, sky_one, sky_one, smul_add, ← add_smul, add_halves, one_smul]

omit [ArcTheory] in
theorem energy_act (w : KS2 → KC) (x : Rad) : mADens w x = anti energy w x := by
  funext z
  rw [mADens, anti, Pi.smul_apply, Pi.add_apply, skyMul, energy, energy,
    skyMul, smul_comm (w _) (erg _), smul_add, ← add_smul, add_halves, one_smul]

theorem time_act (hx : SoftZ x) (hy : SoftZ (skyMul w x)) :
    mATime w x = anti time w x := by
  rw [mATime, momAct_linear (c := 1) free_tdir _ hx hy]
  · rw [show velocity tdir 1 = time from funext (fun _ => funext (fun _ => by
      rw [velocity, one_smul, time]))]
  · norm_num [tdir]

theorem time_one (hx : SoftZ x) : mATime 1 x = time x := by
  rw [time_act hx (by rwa [sky_one]), anti_one]

theorem time_eq (hx : RadNice x) (hw : SmoothZ w univ) :
    mATime w x = skyMul w (mATime 1 x) := by
  have h := hx.ess.softZ
  rw [time_act h (sky_nice hx hw).ess.softZ, time_one h, anti]
  suffices e : time (skyMul w x) = skyMul w (time x) by
    rw [e, smul_add, ← add_smul, add_halves, one_smul]
  funext z
  have g : HasDifZ (skyMul w x) z (tdir z) (w (dir z) • difZ x z (tdir z)) := by
    have k := (HasDifZ.const (w (dir z))).smul' (h.hasDifZ z (tdir z))
    rw [zero_smul, zero_add] at k
    apply k.congr_line
    refine (eventually_high_nhdsZ 0).mono fun t ht => ?_
    have a := add_pos_tiny (show High 0 t by simpa using ht)
    have b : 1 + t * (1/2) ≠ 0 := ne_of_gt (by linarith only [a])
    rw [skyMul, tdir, smul_smul, show z + (t*(1/2)) • z = (1+t*(1/2)) • z by rw [add_smul, one_smul],
      dir_smul b]
  rw [time, g.difZ, skyMul, ← smul_add, smul_comm, skyMul, time]

omit [ArcTheory] in
theorem trace_spinGen (b : Fin 3 → K) : ∑ i, spinGen b (Pi.single i 1) i = 0 := by
  have e (z : Sp) : z ⬝ᵥ spinGen b z = 0 := by
    rw [← spIP_re, spinGen_eq, spIP_spC_right, spIP_spSigma]
    rw [show -KC.I / 2 = (-1/2 : K) • KC.I by rw [KC.smul_def]; push_cast; ring]
    simp
  exact Finset.sum_eq_zero fun i _ => by simpa using e (Pi.single i 1)

abbrev axis (i : Fin 3) : Fin 3 → K := Pi.single i 1

omit [ArcTheory] in
theorem price_axis (i : Fin 3) : Price 0 (axis i) := by
  intro j
  rw [axis, Pi.single_apply]
  split
  · exact .one
  · exact .zero

theorem ang_act (hx : SoftZ x) (hy : SoftZ (skyMul w x)) (j : Fin 3) :
    momAct (spinGen (axis j)) w x = anti (rang (axis j)) w x := by
  rw [momAct_linear (c := 0) (free_spinGen.left (price_axis _))
    (by rw [trace_spinGen, add_zero]) hx hy]
  congr 1
  funext y z
  rw [velocity, zero_smul, add_zero, rang]

def row (j : Fin 3) (n : KS2) (i : Fin 3) : K :=
  cross3 n.1 (axis i) j

def rowC (j : Fin 3) (n : KS2) (i : Fin 3) : KC := row j n i

omit [ArcTheory] in
theorem row_price (j : Fin 3) : Price 0 (rowC j) := by
  intro n i
  have p := ((KSph.price_iff.mp (KSph.price_zero n)).kcross3 (price_axis i)).apply j
  rw [add_zero] at p
  exact p.ofK

omit [ArcTheory] in
theorem row_reg (j : Fin 3) : RegularZ 0 (rowC j) univ := by
  apply RegularZ.pi
  intro i
  let L : (Fin 3 → K) →ₗ[K] Fin 3 → K :=
    { toFun := fun v => cross3 v (axis i)
      map_add' := fun _ _ => add_kcross3 ..
      map_smul' := fun _ _ => smul_kcross3 .. }
  exact (((RegularZ.id'.ksph_val.linear L).apply j)).ofK

omit [ArcTheory] in
theorem impactWt_eq (u : KS2 → Fin 3 → KC) (j : Fin 3) (n : KS2) :
    impactWt u j n = u n ⬝ᵥ rowC j n := by
  fin_cases j <;> simp [impactWt, rowC, row, axis, cross3, dotProduct, Fin.sum_univ_succ] <;> ring

omit [ArcTheory] in
theorem spinGen_sum (b : Fin 3 → K) (z : Sp) :
    spinGen b z = ∑ j, b j • spinGen (axis j) z := by
  let L := free_spinGen.toBilin.flip z
  change L b = ∑ j, b j • L (axis j)
  simp only [← L.map_smul, ← map_sum]
  congr 1
  funext i
  simp [axis, Finset.sum_apply, Pi.single_apply]

omit [ArcTheory] in
theorem bdir_sum (z : Sp) (i : Fin 3) :
    bdir i z = ∑ j, row j (dir z) i • spinGen (axis j) z := by
  simp only [row, ← spinGen_sum, spinGen_bdir]
  simp [axis, Pi.single_apply]

omit [ArcTheory] in
theorem smooth_impactWt {u : KS2 → Fin 3 → KC} (h : SmoothZ u univ) (j : Fin 3) :
    SmoothZ (impactWt u j) univ := by
  rw [show impactWt u j = _ from funext (impactWt_eq u j)]
  exact .sum fun i _ => (h.apply i).mul ((row_reg j).smoothZ.apply i)

theorem impact_act {u : KS2 → Fin 3 → KC} (hu : SmoothZ u univ) (hx : RadNice x) :
    mAImpact u x = ∑ j, anti (rang (axis j)) (impactWt u j) x := by
  let W := fun j i n => u n i * rowC j n i
  have h j i : SoftZ (skyMul (W j i) x) :=
    (sky_nice hx ((hu.apply i).mul ((row_reg j).smoothZ.apply i))).ess.softZ
  calc
    _ = ∑ i, ∑ j, momAct (spinGen (axis j)) (W j i) x := by
      apply Finset.sum_congr rfl
      intro i _
      refine momAct_sum (fun z k => ?_) (fun j => h j i)
        (fun j => free_spinGen.left (price_axis j))
      rw [bdir_sum, Finset.sum_apply, Finset.sum_smul]
      apply Finset.sum_congr rfl
      intro j _
      rw [Pi.smul_apply, smul_eq_mul, mul_comm, mul_smul, KC.smul_def (row ..), mul_comm _ (u _ _)]
      rfl
    _ = ∑ j, ∑ i, momAct (spinGen (axis j)) (W j i) x := Finset.sum_comm
    _ = _ := by
      apply Finset.sum_congr rfl
      intro j _
      rw [← ang_act hx.ess.softZ (sky_nice hx (smooth_impactWt hu j)).ess.softZ]
      symm
      refine momAct_sum (fun z k => ?_) (h j) (fun _ => free_spinGen.left (price_axis j))
      rw [impactWt_eq, dotProduct, Finset.smul_sum]

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Pack.Moment
