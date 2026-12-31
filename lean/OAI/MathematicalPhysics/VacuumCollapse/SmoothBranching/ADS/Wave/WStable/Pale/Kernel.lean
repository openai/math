module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.WStable.Pale.Stencils
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseArcTaylor

/-!
# Evaluation of the leading kernel

Angular log-trap harmonics, through shifts on both frequencies.
Reduction of the polarized kernel to a binding-pair trap piece plus
a classical term.

For context and comparison with ADS (stability of the primary).
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.WStable.Pale

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section
open scoped ZoomCalc.KGrow ZoomCalc.KRing

/-!
## The angular log-trap harmonic

Here we give bounds (through width derivatives) for the trap contribution
to the leading interaction. With tame profiles they are also haze bounds
with a Fourier gain.
-/

section
open ZoomCalc Pack WGeo Mem Fan
open WGeo.Pose (major minor logPlume beta f omega)
open WGeo.Prime (pose stem)
open scoped ComplexConjugate

/-! ### The integrand -/

variable [Zoom]

/-- Positive and of unit order in haze. -/
structure Wide (s : K) : Prop where
  pos : 0 < s
  size : s ≐ₖ[haze] 1

abbrev Ds := List TrapD

/-- At a single angle (before application of the angular weight), with
derivatives allowed on the trap symbol. Ket slots first, then bra slots;
width `s` on 1, 3 and width `t` on 2, 4. -/
def tangle (d : Ds) (s t : K) (a b c e : Orbital) (θ : K) : KC :=
  kip2 c (logTrapβ d s t θ b e a)

/-- Longitude harmonic of a binding-pair kernel, in the conventions of `LinkedPair`. -/
def tide (d : Ds) (s t k : K) (a b c e : Orbital) : KC :=
  ∫ᶻ x, (1 - K.cos x) • (KC.phase (k * x) * tangle d s t a b c e (x / 2)) ∂circleZ

variable {s t k : K} {a b c e : Orbital}

lemma Wide.nz (h : Wide s) : s ≠ 0 := h.pos.ne'
lemma Wide.wideArc (h : Wide s) : WideArc (fun _ => s) := .const h.pos h.size
lemma WideArc.wide {s : K → K} (h : WideArc s) (x : K) (hx : x ∈ delta) : Wide (s x) :=
  ⟨h.pos x hx, h.size x hx⟩

section
variable (d : Ds) (s t k r : K) (a b c e z : Orbital)

lemma tide_add_a :
    tide d s t k (a + z) b c e = tide d s t k a b c e + tide d s t k z b c e := by
  simp only [tide, tangle, logTrapβ_add_u, kip2_add_right, mul_add, smul_add, integralZ_add]

lemma tide_smul_a : tide d s t k (r • a) b c e = r • tide d s t k a b c e := by
  simp only [tide, tangle, logTrapβ_smulK_u, kip2_real_right,
    mul_smul_comm, smul_comm _ r, integralZ_smul]

@[simp] lemma tide_zero_a : tide d s t k 0 b c e = 0 :=
  by simpa using tide_smul_a d s t k 0 0 b c e

lemma tide_sub_a :
    tide d s t k (a - z) b c e = tide d s t k a b c e - tide d s t k z b c e :=
  eq_sub_iff_add_eq.mpr (by rw [← tide_add_a, sub_add_cancel])

lemma tide_add_b :
    tide d s t k a (b + z) c e = tide d s t k a b c e + tide d s t k a z c e := by
  simp only [tide, tangle, logTrapβ_add_w, kip2_add_right, mul_add, smul_add, integralZ_add]

lemma tide_smul_b : tide d s t k a (r • b) c e = r • tide d s t k a b c e := by
  simp only [tide, tangle, logTrapβ_smulK_w, kip2_real_right,
    mul_smul_comm, smul_comm _ r, integralZ_smul]

@[simp] lemma tide_zero_b : tide d s t k a 0 c e = 0 :=
  by simpa using tide_smul_b d s t k 0 a 0 c e

lemma tide_sub_b :
    tide d s t k a (b - z) c e = tide d s t k a b c e - tide d s t k a z c e :=
  eq_sub_iff_add_eq.mpr (by rw [← tide_add_b, sub_add_cancel])

lemma tide_add_c :
    tide d s t k a b (c + z) e = tide d s t k a b c e + tide d s t k a b z e := by
  simp only [tide, tangle, kip2_add_left, mul_add, smul_add, integralZ_add]

lemma tide_smul_c : tide d s t k a b (r • c) e = r • tide d s t k a b c e := by
  simp only [tide, tangle, kip2_real_left,
    mul_smul_comm, smul_comm _ r, integralZ_smul]

@[simp] lemma tide_zero_c : tide d s t k a b 0 e = 0 :=
  by simpa using tide_smul_c d s t k 0 a b 0 e

lemma tide_sub_c :
    tide d s t k a b (c - z) e = tide d s t k a b c e - tide d s t k a b z e :=
  eq_sub_iff_add_eq.mpr (by rw [← tide_add_c, sub_add_cancel])

lemma tide_add_e :
    tide d s t k a b c (e + z) = tide d s t k a b c e + tide d s t k a b c z := by
  simp only [tide, tangle, logTrapβ_add_v, kip2_add_right, mul_add, smul_add, integralZ_add]

lemma tide_smul_e : tide d s t k a b c (r • e) = r • tide d s t k a b c e := by
  simp only [tide, tangle, logTrapβ_smulK_v, kip2_real_right,
    mul_smul_comm, smul_comm _ r, integralZ_smul]

@[simp] lemma tide_zero_e : tide d s t k a b c 0 = 0 :=
  by simpa using tide_smul_e d s t k 0 a b c 0

lemma tide_sub_e :
    tide d s t k a b c (e - z) = tide d s t k a b c e - tide d s t k a b c z :=
  eq_sub_iff_add_eq.mpr (by rw [← tide_add_e, sub_add_cancel])

end

/-- A bandwidth hypothesis on the four profiles of a quartet. -/
structure Quartet (a b c e : Orbital) : Prop where
  a : Band 0 a
  b : Band 0 b
  c : Band 0 c
  e : Band 0 e

lemma Quartet.swap (h : Quartet a b c e) : Quartet b a e c := ⟨h.b, h.a, h.e, h.c⟩
lemma Quartet.flip (h : Quartet a b c e) : Quartet c e a b := ⟨h.c, h.e, h.a, h.b⟩

variable [QuadTheory]

lemma Quartet.swap_tide (h : Quartet a b c e) (hs : Wide s) (ht : Wide t) (d : Ds) (k : K) :
    tide d s t k a b c e = tide (d.map TrapD.swap) t s k b a e c := by
  simp only [tide, tangle, kip2_logTrapβ_swap h.b.softZ h.e.softZ h.a.softZ hs.nz ht.nz h.c.softZ]

lemma Quartet.flip_tide (h : Quartet a b c e) (hs : Wide s) (ht : Wide t) (d : Ds) (k : K) :
    conj (tide d s t k a b c e) = tide d s t (-k) c e a b := by
  simp only [tide, tangle, conj_integralZ, flip_ksmul, map_mul, neg_mul, KC.conj_phase,
    kip2_logTrapβ_adj h.b.softZ h.e.softZ h.a.softZ hs.nz ht.nz h.c.softZ, kip2_conj_symm]

lemma Quartet.diag (h : Quartet a b a b) (hs : Wide s) (ht : Wide t) (d : Ds) :
    tide d s t 0 a b a b = (tide d s t 0 a b a b).re := by
  have z := h.flip_tide hs ht d 0
  rw [neg_zero] at z
  exact (show ∀ x : KC, conj x = x → x = x.re from fun x hx => by kring [hx]) _ z

lemma Quartet.periodic (h : Quartet a b c e) (hs : Wide s) (ht : Wide t) (d : Ds) :
    PeriodicAngle fun x => tangle d s t a b c e (x / 2) := by
  intro x k hk
  dsimp only
  rw [show (x + 2 * K.pi * k) / 2 = x / 2 + K.pi * k by kring]
  unfold tangle
  rw [periodic_logTrapβ h.b.softZ h.e.softZ h.a.softZ hs.nz ht.nz _ _ hk]

variable [KIPTheory]

lemma Quartet.lifts (h : Quartet a b c e) (hs : Wide s) (ht : Wide t) (d : Ds) :
    Lifts (tangle d s t a b c e) := by
  apply liftsOn_kip2 (p := 0)
  · exact h.c.softZ.lifts.comp (.snd .id) (Set.mapsTo_univ _ _)
  · refine liftsOn_logTrapβ ?_ ?_ ?_ (.const s) (.const t) .id
      (fun _ _ => h.b) (fun _ _ => h.e) (fun _ _ => h.a)
      (fun _ _ => hs.nz) (fun _ _ => ht.nz)
      (fun _ _ => show Price 0 (s / t) by kgrow [hs.size, ht.size]) d
    · exact h.b.softZ.lifts.comp (.snd .id) (Set.mapsTo_univ _ _)
    · exact h.e.softZ.lifts.comp (.snd .id) (Set.mapsTo_univ _ _)
    · exact h.a.softZ.lifts.comp (.snd .id) (Set.mapsTo_univ _ _)
  · exact fun _ _ y hy _ => by simpa using h.c.support y hy

/-! ### Moving widths or angle -/

variable [IntegrationTheory]

section
variable [ArcTheory]

lemma Quartet.walk (h : Quartet a b c e)
    {S T A : K → K} (hs : WideArc S) (ht : WideArc T) (ha : Arc A)
    (wa : ∀ x ∈ delta, High 0 (A x - A 0)) (d : Ds) :
    let F := fun j x => tangle j (S x) (T x) a b c e (A x)
    Arc (F d) ∧ HasDifZ (F d) 0 1
      ((difZ S 0 1 / S 0) • F (.s :: d) 0 +
        (difZ T 0 1 / T 0) • F (.t :: d) 0 + difZ A 0 1 • F (.angle :: d) 0) := by
  have z := zero_mem_delta
  let G := fun x => logTrapβ d (S x) (T x) (A x) b e a
  have arc : Arc G := arc_logTrapβ (.const b) (.const e) (.const a)
    hs.arc ht.arc ha (fun _ _ => h.b) (fun _ _ => h.e) (fun _ _ => h.a) le_rfl le_rfl
    (by kgrow [hs.size 0 z, ht.size 0 z]) (by simpa using hs.walk) (by simpa using ht.walk)
    (by simpa using wa) d
  have soft : ∀ x ∈ delta, SoftZ (G x) := fun x hx =>
    soft_logTrapβ h.b.softZ h.e.softZ h.a.softZ (hs.wide x hx).nz (ht.wide x hx).nz ..
  refine ⟨arc_kip2 (.const c) arc (fun _ _ => h.c.softZ.integrableZ)
    (fun x hx => (soft x hx).integrableZ), ?_⟩
  have hG := hasDifZ_kip2_right_arc h.c.softZ arc soft z 1
  have hlog := hasDifZ_logTrapβ_arc (.const b) (.const e) (.const a) hs.arc ht.arc ha
    (fun _ _ => h.b.softZ) (fun _ _ => h.e.softZ) (fun _ _ => h.a.softZ)
    z (hs.wide 0 z).nz (ht.wide 0 z).nz d 1
  rw [← (hasDifZ_state_arc arc soft z 1).difZ, hlog.difZ] at hG
  have zb : logTrapβ d (S 0) (T 0) (A 0) 0 e a = 0 :=
    by simpa using logTrapβ_smulK_w d (S 0) (T 0) (A 0) 0 b e a
  have ze : logTrapβ d (S 0) (T 0) (A 0) b 0 a = 0 :=
    by simpa using logTrapβ_smulK_v d (S 0) (T 0) (A 0) 0 b e a
  have za : logTrapβ d (S 0) (T 0) (A 0) b e 0 = 0 :=
    by simpa using logTrapβ_smulK_u d (S 0) (T 0) (A 0) 0 b e a
  simpa [kip2_add_right, kip2_real_right, za, zb, ze] using! hG

variable [GenericTheory]

omit [QuadTheory] [KIPTheory] [ArcTheory] in
lemma mode_walk (k : K) (F : K → K → KC) (G : K → KC)
    (hl : ∀ y ∈ delta, Lifts (F y))
    (h : ∀ x, Arc (fun y => F y x) ∧ HasDifZ (fun y => F y x) 0 1 (G x)) :
    Arc (fun y => modeZ (F y) k) ∧ HasDifZ (fun y => modeZ (F y) k) 0 1 (modeZ G k) := by
  let φ := fun x => KC.phase (-(k * x))
  let W := fun y x => φ x * F y x
  have arc x (_ : x ∈ circleZ.set) : Arc fun y => W y x := .mul (.const _) (h x).1
  have iw y (hy : y ∈ delta) : IntegrableZ (W y) circleZ :=
    LiftsOn.integrableZ <| .mul (.phase (.neg (.mul (.const _) .id))) ((hl y hy).restrict _)
  refine ⟨arc_integralZ arc iw, ?_⟩
  have g x : difZ (fun y => W y x) 0 1 = φ x * G x := by
    simpa using! ((HasDifZ.const (φ x)).mul (h x).2).difZ
  simpa only [g] using! hasDifZ_integralZ_arc 1 arc iw zero_mem_delta

def wheel (d : Ds) (s t : K) (a b c e : Orbital) (x : K) :=
  (1 - K.cos x) • tangle d s t a b c e (x / 2)

omit [IntegrationTheory] [ArcTheory] [GenericTheory] in
lemma Quartet.lifts_wheel (h : Quartet a b c e) (hs : Wide s) (ht : Wide t) (d : Ds) :
    Lifts (wheel d s t a b c e) :=
  LiftsOn.smul (.sub (.const 1) (.cos .id))
    ((h.lifts hs ht d).comp (.div .id (.const (2 : K)) (fun _ _ => two_ne_zero))
      (Set.mapsTo_univ _ _))

omit [QuadTheory] [KIPTheory] [IntegrationTheory] [ArcTheory] [GenericTheory] in
lemma tide_wheel (d : Ds) (s t k : K) (a b c e : Orbital) :
    tide d s t k a b c e = modeZ (wheel d s t a b c e) (-k) := by
  simp only [tide, wheel, modeZ, neg_mul, neg_neg, smul_eq_mul, mul_smul_comm]

lemma Quartet.tide_walk (h : Quartet a b c e)
    {S T : K → K} (hs : WideArc S) (ht : WideArc T) (d : Ds) (k : K) :
    let F := fun j y => tide j (S y) (T y) k a b c e
    Arc (F d) ∧ HasDifZ (F d) 0 1
      ((difZ S 0 1 / S 0) • F (.s :: d) 0 + (difZ T 0 1 / T 0) • F (.t :: d) 0) := by
  simp only [tide_wheel]
  have s := fun (r : K) (X : K → KC) =>
    (show modeZ (r • X) (-k) = r • modeZ X (-k) from
      (modeZLinear (-k)).map_smul_of_tower r X)
  rw [← s, ← s, ← modeZ_add]
  apply mode_walk
  · exact fun y hy => h.lifts_wheel (hs.wide y hy) (ht.wide y hy) _
  intro x
  obtain ⟨ha, hz⟩ := h.walk hs ht (.const (x / 2)) (by simp) d
  refine ⟨.smul (.const _) ha, ?_⟩
  simp only [Pi.add_apply, Pi.smul_apply, wheel, smul_comm _ (1 - x.cos), ← smul_add]
  simpa using! hz.const_smul (1 - x.cos)

variable [ElemTheory]

omit [QuadTheory] [KIPTheory] [ArcTheory] in
lemma mode_byparts (hk : IntK k) (F G : K → KC)
    (hp : PeriodicAngle F) (hl : Lifts F)
    (h : ∀ x, Arc (fun y => F (x + y)) ∧ HasDifZ (fun y => F (x + y)) 0 1 (G x)) :
    KC.I * k * modeZ F k = modeZ G k := by
  rw [← (mode_walk k (fun y x => F (x + y)) G
    (fun y _ => hl.comp (.add .id (.const y)) (Set.mapsTo_univ _ _)) h).2.difZ]
  simp only [modeZ_translate hp hl _ hk]
  symm
  simpa using! ((((HasDifZ.const k).mul (HasDifZ.id (x := 0) (v := 1))).phase).mul
    (.const (modeZ F k))).difZ

def crank (d : Ds) (s t : K) (a b c e : Orbital) (x : K) :=
  K.sin x • tangle d s t a b c e (x / 2) +
    (2 : K)⁻¹ • wheel (.angle :: d) s t a b c e x

lemma Quartet.cranking (h : Quartet a b c e) (hs : Wide s) (ht : Wide t)
    (d : Ds) (hk : IntK k) :
    KC.I * ((-k : K) : KC) * tide d s t k a b c e =
      modeZ (crank d s t a b c e) (-k) := by
  rw [tide_wheel]
  apply mode_byparts hk.neg
    (hp := .smul (.sub (.const _) .cos) (h.periodic hs ht d))
    (hl := h.lifts_wheel hs ht d)
  intro x
  simp only [crank, wheel, div_eq_mul_inv]
  have ax : Arc fun y => x + y := .add (.const x) .id
  have px (y : K) (hy : y ∈ delta) : Price 0 (x + y - (x + 0)) := by
    simpa using (show High 0 y from hy).price
  have w (y : K) (hy : y ∈ delta) : High 0 ((x + y) * 2⁻¹ - (x + 0) * 2⁻¹) := by
    rw [← sub_mul, add_zero, add_sub_cancel_left]
    kgrow [show High 0 y from hy]
  obtain ⟨ha, hz⟩ := h.walk hs.wideArc ht.wideArc (ax.mul (.const 2⁻¹)) w d
  refine ⟨.smul (.sub (.const _) (ax.cos px)) ha, ?_⟩
  have dx := (HasDifZ.const x).add (HasDifZ.id (x := 0) (v := 1))
  rw [smul_comm (2 : K)⁻¹]
  simpa [(dx.mul (.const 2⁻¹)).difZ] using!
    ((HasDifZ.const 1).sub dx.cos).smul hz

end

/-! ### Estimates -/

variable [GenericTheory]

lemma Quartet.price_tide (h : Quartet a b c e)
    {p q r w : ℝ} (ha : Price p a) (hb : Price q b) (hc : Price r c) (he : Price w e)
    (hs : Wide s) (ht : Wide t) (d : Ds) (k : K) :
    Price (p + q + r + w) (tide d s t k a b c e) := by
  rw [tide_wheel]
  apply price_circleZ (.smul (.phase (.neg (.mul (.const _) .id)))
    ((h.lifts_wheel hs ht d).restrict _))
  intro x _
  have pr := price_knorm2_logTrapβ h.b h.e h.a le_rfl le_rfl hs.nz ht.nz
    (by kgrow [hs.size, ht.size]) (h.b.price_knorm2 hb) (h.e.price_knorm2 he)
    (h.a.price_knorm2 ha) d (x / 2)
  have pt := h.c.softZ.integrableZ.price_kip2
    (soft_logTrapβ h.b.softZ h.e.softZ h.a.softZ hs.nz ht.nz _ _).integrableZ
    (h.c.price_knorm2 hc) pr
  simp at pt
  unfold wheel tangle
  kgrow [pt]

omit [QuadTheory] [KIPTheory] in
lemma mode_bound {W : K} {F : K → KC} (hl : Lifts F) (h : ∀ x, (F x).abs ≲ₖ[haze] W) (k : K) :
    (modeZ F k).abs ≲ₖ[haze] W := by
  let g := fun x => KC.phase (-(k * x)) • F x
  have hg : Lifts g := LiftsOn.smul (.phase (.neg (.mul (.const _) .id))) hl
  change (integralZ circleZ g).abs ≲ₖ[haze] W
  by_contra hy
  have hi := (hg.restrict circleZ.set).integrableZ
  have bad : ∀ x, (g x).abs ≤ (integralZ circleZ g).abs / 2 := by
    intro x
    have hX : (g x).abs ≲ₖ[haze] W := by unfold g; kgrow [h x]
    by_contra! q
    exact hy (by kgrow [q, hX])
  have hh := (norm_integralZ_le_integralZ_norm hi).trans
    (integralZ_mono (hg.restrict circleZ.set).norm.integrableZ
      (LiftsOn.const ((integralZ circleZ g).abs / 2)).integrableZ (fun x _ => bad x))
  rw [circleZ_const] at hh
  apply hy
  rw [show (integralZ circleZ g).abs = 0 by linarith [KC.abs_nonneg (integralZ circleZ g)]]
  kgrow []

variable [SobTheory] [ArcTheory] [ElemTheory]

omit [QuadTheory] [KIPTheory] [IntegrationTheory] [GenericTheory] [ArcTheory] [ElemTheory] in
lemma tame_size (ha : LowTame a) : knorm2 a ≲ₖ[haze] 1 :=
  (sob_zero ha.band.softZ) ▸ (schwartzCap_iff_sob.mp ha).2 0

/-- Fourier bound through trap derivatives. We state two forms,
allowing either of the slots in the first dyad to leave the tame class. -/
lemma bound_tide (ha : LowTame a) (hb : LowTame b) (hc : Band 0 c) (he : LowTame e)
    (hs : Wide s) (ht : Wide t) (d : Ds) (hk : IntK k) :
    (1 + |k|) * (tide d s t k a b c e).abs ≲ₖ[haze] knorm2 c := by
  have h : Quartet a b c e := ⟨ha.band, hb.band, hc, he.band⟩
  have point j θ : (tangle j s t a b c e θ).abs ≲ₖ[haze] knorm2 c := by
    have hx := lowTame_logTrapβ hb he ha hs.size ht.size j θ
    unfold tangle
    kgrow [hc.softZ.integrableZ.kip2_abs_le hx.band.softZ.integrableZ, tame_size hx]
  have wb j x : (wheel j s t a b c e x).abs ≲ₖ[haze] knorm2 c := by
    unfold wheel
    kgrow [point j (x / 2)]
  have cb x : (crank d s t a b c e x).abs ≲ₖ[haze] knorm2 c := by
    unfold crank
    kgrow [point d (x / 2), wb (.angle :: d) x]
  have cl : Lifts (crank d s t a b c e) :=
    LiftsOn.add (.smul (.sin .id) ((h.lifts hs ht d).comp
      (.div .id (.const (2 : K)) (fun _ _ => two_ne_zero)) (Set.mapsTo_univ _ _)))
      (.smul (.const _) (h.lifts_wheel hs ht _))
  have z := mode_bound cl cb (-k)
  rw [← h.cranking hs ht d hk] at z
  have w := mode_bound (h.lifts_wheel hs ht d) (wb d) (-k)
  rw [← tide_wheel] at w
  kgrow [z, w]

lemma bound_tide' (ha : Band 0 a) (hb : LowTame b) (hc : LowTame c) (he : LowTame e)
    (hs : Wide s) (ht : Wide t) (d : Ds) (hk : IntK k) :
    (1 + |k|) * (tide d s t k a b c e).abs ≲ₖ[haze] knorm2 a := by
  have h : Quartet a b c e := ⟨ha, hb.band, hc.band, he.band⟩
  have hz := bound_tide hc he ha hb hs ht d hk.neg
  rw [abs_neg, ← h.flip_tide hs ht d k] at hz
  kgrow [hz]

end

/-!
## Relative frequency shifts on the binding pair kernel

Here we use the width pair normalized by a common scale (as in
`LinkedPair`). We vary frequency, or both frequencies independently.
`surge` is the relevant kernel under these shifts; the shifts are
expressed in units such that the sideband step is `step k`.

* On the mixed stencil: Price estimates (for arbitrary fitted profiles)
  and haze bounds with Fourier gain.
* On a single axis: curvature.
-/

section
open ZoomCalc Pack WGeo Mem Fan
open WGeo.Pose (major minor logPlume beta f omega)
open WGeo.Prime (pose stem)
open scoped ComplexConjugate
open Mem.Sideband (Mark)

/-! ### Relative frequency and width -/

section
variable [Request] [Design] [Book] [Block]

/-- Shifted frequency relative to the central frequency. -/
def ratio (i : Side) (x : K) := 1 + x * (g i 0)⁻¹

/-- Central width divided by the chamber unit width. -/
def nominal (i : Side) := if i.2 then 1 else widthRatio i.1

lemma nominal_major (i) : nominal (major i) = widthRatio i := rfl
lemma nominal_minor (i) : nominal (minor i) = 1 := rfl

/-- Shifted width in the same units. -/
def breadth (i : Side) (x : K) := nominal i / K.sqrt (ratio i x)

/-- Unit width of the chamber. -/
def datum (n : Chamber) := width (minor n) 0

@[simp] lemma ratio_zero (i) : ratio i 0 = 1 := by simp [ratio]
@[simp] lemma breadth_zero (i) : breadth i 0 = nominal i := by simp [breadth]

lemma ratio_dx (i) : HasDifZ (ratio i) 0 1 (g i 0)⁻¹ := by
  simpa using! ((HasDifZ.const 1).add
    ((HasDifZ.id (x := (0 : K)) (v := 1)).mul (.const (g i 0)⁻¹)))

section
variable [Loom] [Prime] [Blue]

lemma nominal_size (i : Side) : Wide (nominal i) := by
  rcases i with ⟨i, _|_⟩
  · change Wide (K.sqrt (f (minor i) / f (major i)))
    have hp := div_pos (Blue.f_pos (minor i)) (Blue.f_pos (major i))
    constructor
    · kgrow [hp]
    · kgrow [hp, Blue.f_size (minor i), Blue.f_size (major i)]
  · exact ⟨zero_lt_one, .refl _⟩

lemma freq_ratio (i x) : freq i x = f i * ratio i x := by
  rw [freq_linear, ratio, center_eq]
  kring [beta_ne i, (Blue.f_pos i).ne']

lemma ratio_wideArc [ArcTheory] (i) : WideArc (ratio i) := by
  have e : ratio i = fun x => freq i x / f i := by
    funext x; rw [freq_ratio]; kring [(Blue.f_pos i).ne']
  rw [e]
  exact (freq_wideArc i).div (.const (Blue.f_pos _) (Blue.f_size _))

lemma width_base (i : Side) : width i 0 = datum i.1 * nominal i := by
  rcases i with ⟨i, _|_⟩
  · change width (major i) 0 = width (minor i) 0 * widthRatio i
    have e : |beta (minor i)| = |beta (major i)| := abs_neg _
    have h : K.sqrt (|beta (major i)| * f (minor i)) =
        K.sqrt (|beta (major i)| * f (major i)) * widthRatio i := by
      rw [widthRatio, ← K.sqrt_mul (mul_nonneg (abs_nonneg _) (Blue.f_pos _).le)]
      congr 1
      kring [(Blue.f_pos (major i)).ne']
    simp only [width, diam, freq_zero, e, h]
    rw [← nominal_major, ← div_div, div_mul_cancel₀ _ (nominal_size _).nz]
  · change datum i = datum i * 1; rw [mul_one]

lemma width_datum (i x) : width i x = datum i.1 * breadth i x := by
  rw [breadth, ← mul_div_assoc, ← width_base, width, width, diam, diam, freq_zero, freq_ratio,
    ← mul_assoc, K.sqrt_mul (mul_nonneg (abs_nonneg _) (Blue.f_pos _).le)]
  exact (div_div _ _ _).symm

variable [ArcTheory] [ElemTheory]

lemma breadth_wideArc (i) : WideArc (breadth i) :=
  (nominal_size i).wideArc.div (ratio_wideArc _).sqrt

lemma datum_size (n) : Wide (datum n) :=
  (width_wideArc (minor n)).wide _ zero_mem_delta

omit [ArcTheory] in
lemma breadth_dx (i) : difZ (breadth i) 0 1 / breadth i 0 = -(g i 0)⁻¹ / 2 := by
  rw [breadth_zero]
  unfold breadth
  rw [((HasDifZ.const (nominal i)).div
    ((ratio_dx i).sqrt (by simp)) (by simp)).difZ, ratio_zero, K.sqrt_one]
  kring [(nominal_size i).nz]

end

end

/-! ### Mixed stencil on an analytic sheet -/

section
variable [Zoom]

/-- Separate arc bounds (on increments of the two frequencies). -/
structure Sheet (p : ℝ) (F : K → K → KC) : Prop where
  left : ∀ y ∈ delta, ArcBound p (fun x => F x y)
  right : ∀ x ∈ delta, ArcBound p (F x)

variable {p : ℝ} {F G : K → K → KC}

lemma Sheet.congr (h : Sheet p F)
    (e : ∀ x ∈ delta, ∀ y ∈ delta, F x y = G x y) : Sheet p G :=
  ⟨fun y hy => (h.left y hy).congr fun x hx => e x hx y hy,
    fun x hx => (h.right x hx).congr (e x hx)⟩

lemma Sheet.add (h : Sheet p F) (g : Sheet p G) : Sheet p (F + G) :=
  ⟨fun y hy => (h.left y hy).add (g.left y hy), fun x hx => (h.right x hx).add (g.right x hx)⟩

lemma Sheet.sub (h : Sheet p F) (g : Sheet p G) : Sheet p (F - G) :=
  ⟨fun y hy => (h.left y hy).sub (g.left y hy), fun x hx => (h.right x hx).sub (g.right x hx)⟩

lemma Sheet.sum {ι : Type} {f : ι → K → K → KC} {s : Finset ι}
    (h : ∀ i ∈ s, Sheet p (f i)) : Sheet p (∑ i ∈ s, f i) := by
  constructor
  · intro y hy
    simp only [Finset.sum_apply]
    exact .sum fun i hi => (h i hi).left y hy
  · intro x hx
    rw [Finset.sum_apply]
    simpa only [← Finset.sum_apply] using ArcBound.sum (fun i hi => (h i hi).right x hx)

lemma Sheet.smul {q : ℝ} {a : K} (ha : Price q a) (h : Sheet p F) :
    Sheet (q + p) (a • F) :=
  ⟨fun y hy => ArcBound.smul (.const ha) (h.left y hy),
    fun x hx => ArcBound.smul (.const ha) (h.right x hx)⟩

end

variable [Request] [Design] [Block]

section
variable {p q : ℝ} {k : K}

lemma spot_small (hk : GoodK k) (t) : spot k t ∈ delta := by
  cases t
  · exact (step_tiny hk).neg
  · exact zero_mem_delta

lemma spot_price (hp : Price q (step k)) (t) : Price q (spot k t) := by
  cases t
  · exact hp.neg
  · exact .zero

variable {F : K → KC}

lemma rose (hk : step k ≠ 0) : tap k .rise F = shiftZ F (-step k) := by
  simp [tap_rise, shiftZ, slopeZ, hk, ← smul_neg]

variable [ArcTheory]

lemma ArcBound.tap_small (h : ArcBound p F) (hk : GoodK k) (m) : Price p (tap k m F) := by
  have pl t : Price p (tap k (plain t) F) := tap_plain .. ▸ h.price _ (spot_small hk t)
  cases m
  · exact pl true
  · exact pl false
  · by_cases z : step k = 0
    · simp [tap_rise, z]
    rw [rose z]
    exact h.shift.price _ (spot_small hk false)

lemma ArcBound.tap_rise (h : ArcBound p F) (hk : GoodK k) (hp : Price q (step k)) (z : step k ≠ 0) :
    tap k .rise F =[∼p + q] difZ F 0 1 := by
  rw [rose z]
  simpa [Blur, shiftZ] using! h.shift.gap (spot_small hk false) hp.neg

lemma ArcBound.tap_plain (h : ArcBound p F) (hk : GoodK k) (hp : Price q (step k)) (t) :
    tap k (plain t) F =[∼p + q] F 0 := by
  rw [Pale.tap_plain]; exact h.gap (spot_small hk _) (spot_price hp _)

end

section
variable [ArcTheory] {p q : ℝ} {k : K} {F : K → K → KC}

lemma Sheet.tap_arcBound (h : Sheet p F) (hk : GoodK k) (n) :
    ArcBound p (fun x => tap k n (F x)) where
  arc := by
    simp_rw [tap_def]
    exact .sum (fun t _ => .smul (.const _) (h.left _ (spot_small hk t)).arc)
  price x hx := (h.right x hx).tap_small hk n

lemma Sheet.beat_price (h : Sheet p F) (hk : GoodK k) (m n) : Price p (beat k m n F) :=
  (h.tap_arcBound hk n).tap_small hk m

lemma Sheet.beat_plain (h : Sheet p F) (hk : GoodK k) (hp : Price q (step k)) (t s) :
    beat k (plain t) (plain s) F =[∼p + q] F 0 0 :=
  ((h.tap_arcBound hk (plain s)).tap_plain hk hp t).trans
    ((h.right 0 zero_mem_delta).tap_plain hk hp s)

end

section
variable {k W : K}

/-- Upgrade center bounds and derivative-at-zero bounds to haze control
on the actual stencil (higher coefficients need only price bounds). -/
lemma ArcBound.bound_tap [ArcTheory] {F : K → KC}
    (h : ArcBound 0 F) (hk : GoodK k) (hw : ExactPrice 0 W)
    (h₀ : (F 0).abs ≲ₖ[haze] W) (h₁ : (difZ F 0 1).abs ≲ₖ[haze] W) (m) :
    (tap k m F).abs ≲ₖ[haze] W := by
  obtain ⟨q, hq, hp⟩ : ∃ q > (0:ℝ), Price q (step k) := step_tiny hk
  have a {x y : KC} (e : x =[∼0 + q] y) (b : y.abs ≲ₖ[haze] W) : x.abs ≲ₖ[haze] W := by
    kgrow [hw, hq, e.price, b]
  cases m
  · exact a (h.tap_plain hk hp true) h₀
  · exact a (h.tap_plain hk hp false) h₀
  · by_cases z : step k = 0
    · rw [Pale.tap_rise, z, inv_zero, zero_smul]
      kgrow []
    exact a (h.tap_rise hk hp z) h₁

lemma tap_dif {F : K → K → KC} {G : K → KC} (hk : GoodK k)
    (d : ∀ y ∈ delta, HasDifZ (fun x => F x y) 0 1 (G y)) (n) :
    HasDifZ (fun x => tap k n (F x)) 0 1 (tap k n G) := by
  simp only [tap_def]
  exact .sum (fun t _ => (d _ (spot_small hk t)).const_smul _)

end

/-! ### The kernel -/

variable [Book]

/-- The weighted binding-pair kernel as both frequencies move.
Both frequencies move the widths, and they also change the energy
density at fixed action profiles, giving the `ratio` factors. -/
def surge (d : Ds) (i j : Side) (k : K) (a b c e : Orbital) (x y : K) :=
  ratio i x • ratio j y • tide d (breadth i x) (breadth j y) k a b c e

lemma surge_zero (d i j k a b c e) : surge d i j k a b c e 0 0 =
    tide d (nominal i) (nominal j) k a b c e := by simp [surge]

variable {a b c e : Orbital}
variable [Loom] [Prime] [Blue] [IntegrationTheory] [GenericTheory] [KIPTheory]
variable [ArcTheory] [ElemTheory] [QuadTheory]

section
variable (h : Quartet a b c e) (d : Ds) (i j : Side) (k : K)
include h

lemma Quartet.forward (y : K) (hy : y ∈ delta) :
    let F := fun l x => surge l i j k a b c e x y
    Arc (F d) ∧ HasDifZ (F d) 0 1
      ((g i 0)⁻¹ • (F d 0 - (2 : K)⁻¹ • F (.s :: d) 0)) := by
  obtain ⟨ha, hz⟩ := h.tide_walk (breadth_wideArc i)
    ((breadth_wideArc j).wide y hy).wideArc d k
  refine ⟨.smul (ratio_wideArc _).arc (.smul (.const _) ha), ?_⟩
  convert! (ratio_dx i).smul (hz.const_smul (ratio j y)) using 1
  simp only [surge, breadth_dx, difZ_const, ratio_zero]
  kring

lemma Quartet.rightward (x : K) (hx : x ∈ delta) :
    let F := fun l y => surge l i j k a b c e x y
    Arc (F d) ∧ HasDifZ (F d) 0 1
      ((g j 0)⁻¹ • (F d 0 - (2 : K)⁻¹ • F (.t :: d) 0)) := by
  obtain ⟨ha, hz⟩ := h.tide_walk ((breadth_wideArc i).wide x hx).wideArc
    (breadth_wideArc j) d k
  refine ⟨.smul (.const _) (.smul (ratio_wideArc _).arc ha), ?_⟩
  convert! ((ratio_dx j).smul hz).const_smul (ratio i x) using 1
  simp only [surge, breadth_dx, difZ_const, ratio_zero]
  kring

lemma Quartet.sheet {p q r w : ℝ}
    (ha : Price p a) (hb : Price q b) (hc : Price r c) (he : Price w e) :
    Sheet (p + q + r + w) (surge d i j k a b c e) := by
  have cost x (hx : x ∈ delta) y (hy : y ∈ delta) :
      Price (p + q + r + w) (surge d i j k a b c e x y) := by
    unfold surge
    kgrow [(ratio_wideArc i).cost x hx, (ratio_wideArc j).cost y hy,
      h.price_tide ha hb hc he ((breadth_wideArc i).wide x hx)
        ((breadth_wideArc j).wide y hy) d k]
  exact ⟨fun y hy => ⟨(h.forward d i j k y hy).1, fun x hx => cost x hx y hy⟩,
    fun x hx => ⟨(h.rightward d i j k x hx).1, cost x hx⟩⟩

end

/-- A quartet of fitted profiles. -/
structure FitQuartet (a b c e : Orbital) : Prop where
  a : Sideband.Fit a
  b : Sideband.Fit b
  c : Sideband.Fit c
  e : Sideband.Fit e

omit [Book] [Loom] [Prime] [Blue] [IntegrationTheory] [GenericTheory] [KIPTheory]
  [ArcTheory] [ElemTheory] [QuadTheory] in
lemma FitQuartet.quartet (h : FitQuartet a b c e) : Quartet a b c e :=
  ⟨h.a.band, h.b.band, h.c.band, h.e.band⟩

lemma FitQuartet.sheet (h : FitQuartet a b c e) (d i j k) : Sheet 0 (surge d i j k a b c e) :=
  by simpa using h.quartet.sheet d i j k h.a.price h.b.price h.c.price h.e.price

/-- Transfer center bounds (through symbol derivatives) to mixed stencils.
The two frequencies can differ: `l` indexes the kernel,
while `k` selects the step size. -/
lemma FitQuartet.beat_bound {W : K} (h : FitQuartet a b c e)
    (i j) (l : K) (hw : ExactPrice 0 W)
    (hc : ∀ d, (tide d (nominal i) (nominal j) l a b c e).abs ≲ₖ[haze] W)
    {k} (hk : GoodK k) (d m n) :
    (beat k m n (surge d i j l a b c e)).abs ≲ₖ[haze] W := by
  have bound u : (tap k n (surge u i j l a b c e 0)).abs ≲ₖ[haze] W := by
    apply ((h.sheet u i j l).right 0 zero_mem_delta).bound_tap hk hw
    · rw [surge_zero]; exact hc u
    · rw [(h.quartet.rightward u i j l 0 zero_mem_delta).2.difZ]
      simp only [surge_zero]
      kgrow [center_size j, hc u, hc (.t :: u)]
  rw [beat_tap]
  refine ((h.sheet d i j l).tap_arcBound hk n).bound_tap hk hw (bound d) ?_ _
  rw [(tap_dif hk
    (G := (g i 0)⁻¹ • (surge d i j l a b c e 0 - (2 : K)⁻¹ • surge (.s :: d) i j l a b c e 0))
    (fun y hy => (h.quartet.forward d i j l y hy).2) n).difZ, map_smul, map_sub, map_smul]
  kgrow [center_size i, bound d, bound (.s :: d)]

/-- Changing profiles with errors. -/
lemma FitQuartet.shift (h : FitQuartet a b c e) {a' b' c' e' : Orbital}
    (h' : FitQuartet a' b' c' e')
    {p : ℝ} (ha : Price p (a - a')) (hb : Price p (b - b')) (hc : Price p (c - c'))
    (he : Price p (e - e')) (d i j k) :
    Sheet p (surge d i j k a b c e - surge d i j k a' b' c' e') := by
  have h0 : Quartet (a - a') b c e :=
    ⟨h.a.band.sub h'.a.band, h.b.band, h.c.band, h.e.band⟩
  have h0 := h0.sheet d i j k ha h.b.price h.c.price h.e.price
  have h1 : Quartet a' (b - b') c e :=
    ⟨h'.a.band, h.b.band.sub h'.b.band, h.c.band, h.e.band⟩
  have h1 := h1.sheet d i j k h'.a.price hb h.c.price h.e.price
  have h2 : Quartet a' b' (c - c') e :=
    ⟨h'.a.band, h'.b.band, h.c.band.sub h'.c.band, h.e.band⟩
  have h2 := h2.sheet d i j k h'.a.price h'.b.price hc h.e.price
  have h3 : Quartet a' b' c' (e - e') :=
    ⟨h'.a.band, h'.b.band, h'.c.band, h.e.band.sub h'.e.band⟩
  have h3 := h3.sheet d i j k h'.a.price h'.b.price h'.c.price he
  simp only [zero_add, add_zero] at h0 h1 h2 h3
  refine (((h0.add h1).add h2).add h3).congr ?_
  intro x _ y _
  simp only [surge, tide_sub_a, tide_sub_b, tide_sub_c, tide_sub_e, smul_sub,
    Pi.add_apply, Pi.sub_apply]
  abel

/-! ### On-axis curvature -/

lemma Quartet.surge_curvature (h : Quartet a b a b) (i j) :
    LinkedPair.curvature (nominal i) (nominal j) a b =
      -(2 * g i 0 ^ 2) * (coeffZ (fun x => surge [] i j 0 a b a b x 0) 2).re := by
  let F := fun x => surge [] i j 0 a b a b x 0
  have arc : Arc F := (h.forward [] i j 0 _ zero_mem_delta).1
  let L := -KC.reₗ
  let P := fun x =>
    -x * LinkedPair.cost (nominal i / K.sqrt x) (nominal j) a b
  have e : (fun x => P (1 + x)) = fun x => L (F (g i 0 * x)) := by
    funext x
    change _ = -(surge ..).re
    rw [surge, ratio_zero, one_smul, breadth_zero, breadth,
      show ratio i (g i 0 * x) = 1 + x by
        unfold ratio
        kring [show g i 0 ≠ 0 by kgrow [center_size i]]]
    unfold P
    rw [neg_mul, KC.smul_re]
    rfl
  change difZ (fun x => difZ P x 1) 1 1 = _
  have z : HolAt (fun x => L (F x)) 0 := ⟨0, by simpa only [delta_eq_disc] using (arc.linear L).hol⟩
  rw [← coeff_two_at, e, z.coeffZ_scale, arc.coeffZ_linear]
  change 2 * (g i 0 ^ 2 * -(coeffZ F 2).re) = -(2 * g i 0 ^ 2) * (coeffZ F 2).re
  kring

end

/-!
## Spectrum of the leading quartet

We normalize the log widths in the leading rule. This just adjusts
the classical delay on an opposite pair by a scalar kernel.
The resulting form is an explicit combination of

* a classical piece: separable, pairing just the mass coefficients;
* the binding-pair term on a chamber, as above.

We also show the decay/vanishing of the classical delay multiplier.
-/

open ZoomCalc Pack WGeo Mem Fan
open WGeo.Pose (major minor logPlume beta f omega)
open WGeo.Prime (pose stem)
open scoped ComplexConjugate

/-! ### Hit and hit-log Fourier coefficients -/

section
variable [Zoom]
def hitTone (k : K) := Mem.hit (fun x => KC.phase (-(k * x))) 0

lemma hitTone_eval (k) : hitTone k =
    ∫ᶻ x, (1 - K.cos x) • KC.phase (k * x) ∂circleZ := by
  simp only [hitTone, Mem.hit, zero_sub, mul_neg, neg_neg]

variable [IntegrationTheory]

lemma hitTone_terms {k} (hk : IntK k) :
    hitTone k = (if k = 0 then 1 else 0) -
      (2 : K)⁻¹ • ((if k + 1 = 0 then 1 else 0) + (if k - 1 = 0 then 1 else 0)) := by
  have inx x : (1 - K.cos x) • KC.phase (k * x) =
      KC.phase (k * x) - (2 : K)⁻¹ • (KC.phase ((k + 1) * x) + KC.phase ((k - 1) * x)) := by
    rw [sub_eq_add_neg k, add_mul k, add_mul k, neg_mul, one_mul, KC.phase_add, KC.phase_add,
      ← KC.conj_phase, ← KC.phase_re]
    kring
  have c {l} (h : IntK l) : ∫ᶻ x, KC.phase (l * x) ∂circleZ = if l = 0 then 1 else 0 := by
    simpa only [modeZ_at_zero, eq_comm (a := (0 : K))] using modeZ_phase h IntK.zero
  simp only [hitTone_eval, inx, integralZ_sub, integralZ_smul, integralZ_add, c hk,
    c (hk.add IntK.one), c (hk.sub IntK.one)]

lemma hitTone_zero : hitTone 0 = 1 := by simp [hitTone_terms IntK.zero]

lemma hitTone_haze {k} (hk : IntK k) : (hitTone k).abs ≲ₖ[haze] 1 := by
  rw [hitTone_terms hk]
  split_ifs <;> kgrow []

lemma hitTone_large {k} (hk : IntK k) (hl : 1 < |k|) : hitTone k = 0 := by
  rw [hitTone_terms hk, ite_eq_right, ite_eq_right, ite_eq_right]
  · simp
  · rintro e; simp [sub_eq_zero.mp e] at hl
  · rintro e; simp [eq_neg_of_add_eq_zero_left e] at hl
  · rintro rfl; norm_num at hl

end

variable [Request] [Design] [Block]
lemma hitlog_bound {l} (hl : IntK l) (x) : (coefHitLog x l).abs ≲ₖ[haze] (1 + |l|)⁻¹ := by
  have b {z : K} (hz : IntK z) : (1 + |z|) * (coefClog x z).abs ≲ₖ[haze] 1 := by
    unfold coefClog
    by_cases e : z = 0
    · subst z; simp; kgrow []
    kgrow [freq_one hz e]
  unfold coefHitLog
  kgrow [b hl, b (hl.add .one), b (hl.sub .one),
    show l = (l + 1) - 1 from (add_sub_cancel_right ..).symm,
    show l = (l - 1) + 1 from (sub_add_cancel ..).symm]

/-! ### The classical coefficient -/

variable [Book] [Loom] [Prime]

def retouch (i : Side) (k : K) : KC := K.log (datum i.1) • hitTone k

/-- Fourier multiplier of the width-adjusted classical part. -/
def tone (i j : Side) (k : K) :=
  Sideband.delay plume k (key i 0) (key j 0) -
    if j = other i then retouch i k else 0

lemma tone_plain {i j : Side} (hn : j ≠ other i) (k : K) :
    tone i j k = Sideband.delay plume k (key i 0) (key j 0) := by
  simp [tone, hn]

section
variable [CLogTheory]

lemma tone_zero (i j : Side) : tone i j 0 = (delay i j : KC) -
    if j = other i then retouch i 0 else 0 := by
  rw [tone]
  congr 1
  change flatDelay plume (bowl i) (bowl j) _ _ = _
  simp [delay, flatDelay_const]
  kring

variable [Blue]

lemma delay_eval (i j : Side) {k} (hk : IntK k) :
    Sideband.delay plume k (key i 0) (key j 0) =
    coefHitLog 0 (-k) - hitTone k -
      if j = other i then K.log plume • hitTone k
      else coefHitLog ((bowl i).root (bowl j)) (-k) +
        K.log ((bowl i).span (bowl j) / 2) • hitTone k := by
  change flatDelay plume (bowl i) (bowl j) _ _ = _
  simp only [flatDelay, opp_iff, hitTone, ←neg_mul, hitLog_mode hk.neg, mul_zero,
    KC.phase_zero, mul_one]

variable [IntegrationTheory]

lemma tone_same (i) {k} (hk : IntK k) (hl : 1 < |k|) :
    tone i i k = 0 := by
  have hn := Ne.symm (other_ne i)
  have hs := (CLogTheory.span_eq_zero _ _).not.mpr ((opp_iff i i).not.mpr hn)
  have r := (CLogTheory.root_spec (bowl i) (bowl i)).2.2
  rw [sub_self] at r
  have s := (mul_eq_zero.mp r).resolve_right hs
  let x := (bowl i).root (bowl i)
  have φ : KC.phase x = KC.phase 0 := by
    rw [show x = x / 2 + x / 2 by kring]
    ext
    · rw [KC.phase_re, KC.phase_re, K.cos_add, K.cos_zero]
      change K.sin (x / 2) = 0 at s
      kring [s, K.sin_sq_add_cos_sq (x / 2)]
    · rw [KC.phase_im, KC.phase_im, K.sin_add, K.sin_zero, s]
      kring
  have b := congrFun (hitLog_congr φ (.phase_mul hk.neg)) 0
  simp only [hitLog_mode hk.neg, mul_zero, KC.phase_zero, mul_one] at b
  change coefHitLog ((bowl i).root (bowl i)) _ = _ at b
  rw [tone_plain hn, delay_eval i i hk, ite_eq_right hn, b, hitTone_large hk hl]
  kring

lemma tone_large (i j) {k} (hk : IntK k) (hl : 1 < |k|) :
    (tone i j k).abs ≲ₖ[haze] k⁻¹ := by
  simp only [tone, delay_eval _ _ hk, retouch, hitTone_large hk hl, smul_zero]
  split <;> kgrow [hl, hitlog_bound hk.neg 0, hitlog_bound hk.neg ((bowl i).root (bowl j))]

lemma tone_haze {i j} (hn : j ≠ other i) {k} (hk : IntK k) :
    (tone i j k).abs ≲ₖ[haze] 1 := by
  have one : Shadows (1 : K) (1:ℝ) := Shadows.one
  have two : Shadows (2 : K) (2:ℝ) := by simpa only [one_add_one_eq_two] using one.add one
  have z := (span_shadow i j).div two two_ne_zero
  have hz := gap_pos hn
  have b := soft (z.log (by positivity))
  rw [tone_plain hn, delay_eval _ _ hk, ite_eq_right hn]
  kgrow [hitTone_haze hk, hitlog_bound hk.neg 0,
    hitlog_bound hk.neg ((bowl i).root (bowl j)), b]

variable [ArcTheory] [ElemTheory]

omit [CLogTheory] in
lemma retouch_haze (i : Side) {k} (hk : IntK k) :
    (retouch i k).abs ≲ₖ[haze] 1 := by
  have hx := datum_size i.1
  have hp : 0 < K.logSize := by simpa using K.real_lt_logSize 0
  have up := K.log_le_log hx.pos (show _ ≤ K.logSize by kgrow [hx.size, hp, haze_logSize])
  have dn := K.log_le_log (inv_pos.mpr hx.pos)
    (show _ ≤ K.logSize by kgrow [hx.size, hp, haze_logSize])
  rw [K.log_inv] at dn
  unfold retouch
  kgrow [abs_le'.mpr ⟨up, dn⟩, haze_log, hitTone_haze hk]

lemma tone_price (i j) {k} (hk : IntK k) : Price 0 (tone i j k) := by
  by_cases e : j = other i
  · rw [tone, delay_eval _ _ hk, ite_eq_left e, ite_eq_left e]
    have p : Price 0 plume.log := by simpa [Pose.logPlume] using Blue.log_price.price
    kgrow [p, hitlog_bound hk.neg 0, hitTone_haze hk, retouch_haze i hk]
  kgrow [tone_haze e hk]

end

/-! ### Adjusting the log width -/

section
omit [Loom] [Prime]

/-- Sign convention changing with the ruling. -/
def whirl (i : Side) (k : K) := if i.2 then -k else k

lemma whirl_major (i k) : whirl (major i) k = k := rfl
lemma whirl_minor (i k) : whirl (minor i) k = -k := rfl
lemma whirl_zero (i) : whirl i 0 = 0 := by simp [whirl]
lemma whirl_int {k} (hk : IntK k) (i) : IntK (whirl i k) := by
  rw [whirl]; split; exact hk.neg; exact hk
lemma whirl_abs (i k) : |whirl i k| = |k| := by rw [whirl]; split <;> simp

end

lemma line_sign (i) : (Fan.line i).σ = if i.2 then -1 else 1 := by
  change beta i / |beta i| = _
  rcases i with ⟨i, _|_⟩
  · change beta (major i) / |beta (major i)| = 1
    rw [abs_of_pos (beta_positive i), div_self (beta_ne _)]
  · change -beta (major i) / |-beta (major i)| = -1
    rw [abs_neg, abs_of_pos (beta_positive _), neg_div, div_self (beta_ne _)]

variable [IntegrationTheory] [KIPTheory] [QuadTheory]

variable {i j : Side} {a b c e : Orbital} {k x y : K}

lemma Quartet.tide_whirl (h : Quartet a b c e) {s t} (hs : Wide s) (ht : Wide t)
    (i) (hk : IntK k) :
    tide [] s t (whirl i k) a b c e =
      ∫ᶻ z, (1 - K.cos z) • (KC.phase (k * z) *
        tangle [] s t a b c e ((Fan.line i).σ * z / 2)) ∂circleZ := by
  rw [whirl, line_sign]
  split
  · let F := fun z => (1 - K.cos z) •
      (KC.phase (-k * z) * tangle [] s t a b c e (z / 2))
    have hp : PeriodicAngle F :=
      .smul (.sub (.const _) .cos) (.mul (.phase_mul hk.neg) (h.periodic hs ht _))
    have hl : Lifts F := LiftsOn.smul (.sub (.const _) (.cos .id))
      (.mul (.phase (.mul (.const _) .id))
        ((h.lifts hs ht _).comp (.div .id (.const (2 : K)) (fun _ _ => two_ne_zero))
          (Set.mapsTo_univ _ _)))
    simpa only [F, K.cos_neg, neg_mul_neg, neg_one_mul] using! (circleZ_neg hp hl).symm
  · simp only [one_mul, tide]

variable [Blue] [ElemTheory] [ArcTheory]

lemma Quartet.tide_adjust (h : Quartet a b c e) (hk : IntK k)
    (he : j = other i) (r s) (hx : x ∈ delta) (hy : y ∈ delta) :
    Sideband.tide k ⟨key i r, a, c⟩ ⟨key j s, b, e⟩ (g i 0 + x) (g j 0 + y) =
      tide [] (breadth i x) (breadth j y) (whirl i k) a b c e +
        retouch i k * kip2 c a * kip2 e b := by
  have wi := (breadth_wideArc i).wide x hx
  have wj := (breadth_wideArc j).wide y hy
  change ∫ᶻ z, (1 - K.cos z) • (KC.phase (k * z) *
    kip2 c (logTrap (width i x) (width j y) ((Fan.line i).σ * z / 2) b e a)) ∂circleZ = _
  rw [h.tide_whirl wi wj i hk, width_datum, width_datum, show j.1 = i.1 by subst j; rfl,
    retouch, hitTone_eval, ← integralZ_smul, ← integralZ_mul_const_c,
    ← integralZ_mul_const_c, ← integralZ_add]
  apply congrArg
  funext z
  rw [logTrap_mul h.b.softZ h.e.softZ h.a.softZ wi.nz wj.nz (datum_size i.1).nz,
    kip2_add_right, kip2_real_right, kip2_smul_right]
  exact (show ∀ (m l : K) (p t x y : KC),
    m • (p * (t + l • (y * x))) = m • (p * t) + l • (m • p) * x * y
    from by intros; kring) _ _ _ _ _ _

variable [CLogTheory]

lemma Quartet.lead (h : Quartet a b c e) (hk : IntK k) (i j r s)
    (hx : x ∈ delta) (hy : y ∈ delta) :
    Sideband.lead plume k ⟨key i r, a, c⟩ ⟨key j s, b, e⟩ (g i 0 + x) (g j 0 + y) =
      (f i * f j) • ((ratio i x * ratio j y) •
          (tone i j k * kip2 c a * kip2 e b) -
        if j = other i then surge [] i j (whirl i k) a b c e x y else 0) := by
  have ef : ((key i r).bowl 0).Opp ((key j s).bowl 0) ↔ j = other i := opp_iff i j
  simp only [Sideband.lead, ef]
  rw [show (key i r).f (g i 0 + x) = freq i x from rfl,
      show (key j s).f (g j 0 + y) = freq j y from rfl,
      show Sideband.delay plume k (key i r) (key j s) =
        Sideband.delay plume k (key i 0) (key j 0) from rfl,
      freq_ratio, freq_ratio, tone]
  split_ifs with H
  · rw [h.tide_adjust hk H _ _ hx hy, surge]
    exact (show ∀ (u a v b : K) (d r x y t : KC),
      (u * a * (v * b)) • (d * x * y - (t + r * x * y)) =
      (u * v) • ((a * b) • ((d - r) * x * y) - a • b • t) from by intros; kring) _ _ _ _ _ _ _ _ _
  · exact (show ∀ (u a v b : K) (d x y : KC),
      (u * a * (v * b)) • (d * x * y - 0) = (u * v) • ((a * b) • ((d - 0) * x * y) - 0)
      from by intros; kring) _ _ _ _ _ _ _

/-! ### Helicity sums -/

/-- Polarized binding kernel with relative frequency factors, in the normalized widths. -/
def trapBeam (k : K) (z : Bool) (p : Dyad i) (q : Dyad j) :=
  ∑ r, ∑ s, (sign z r * sign z s) • surge [] i j (whirl i k)
    (pol true r p.u) (pol true s q.u) (pol true r p.v) (pol true s q.v)

/-- Scalar piece of a beam, without its relative frequency factors. -/
def classicalPart (k : K) (z : Bool) (p : Dyad i) (q : Dyad j) :=
  if z then tone i j k * kip2 p.v p.u * kip2 q.v q.u else 0

lemma beam_spectrum [LinChangeTheory] {p : Dyad i} {q : Dyad j}
    (hp : p.OK) (hq : q.OK) (hk : IntK k) (z) (hx : x ∈ delta) (hy : y ∈ delta) :
    beam k z p q x y = (f i * f j) •
      ((ratio i x * ratio j y) • classicalPart k z p q -
        if j = other i then trapBeam k z p q x y else 0) := by
  have v r s : Quartet (pol true r p.u) (pol true s q.u) (pol true r p.v) (pol true s q.v) :=
    ⟨(pol_fit hp.1 _ _).band, (pol_fit hq.1 _ _).band,
      (pol_fit hp.2 _ _).band, (pol_fit hq.2 _ _).band⟩
  simp only [beam, helSum, Dyad.pair, (v _ _).lead hk i j _ _ hx hy,
    pol_ip hp.2.band hp.1.band, pol_ip hq.2.band hq.1.band]
  simp only [smul_comm (sign _ _ * _) (f i * f j), ← Finset.smul_sum]

  congr 1
  simp only [smul_sub, Finset.sum_sub_distrib]
  congr 1
  · unfold classicalPart
    exact (show ∀ (r : K) (a b c : KC),
      ∑ i', ∑ j', (sign z i' * sign z j') •
        r • (a * (2 : K)⁻¹ • b * (2 : K)⁻¹ • c) =
      r • (if z then a * b * c else 0) from by
        intros; cases z <;> simp [Fin.sum_univ_two, sign, shade]
        kring) _ _ _ _
  · split <;> simp [trapBeam]

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.WStable.Pale
