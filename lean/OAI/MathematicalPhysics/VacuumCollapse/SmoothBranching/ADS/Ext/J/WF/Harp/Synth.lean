module
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseFourierTheory
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.J.WF.HarpLeg
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.DPrice
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ZRead.Builtin
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.TensorRing.Gen
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.KArith

/-!
# Belt spectral synthesis

Strip expansion in oscillator basis/glider keys. Sector-to-envelope
implications for ADS jbelt and janchor.

* `Harp.Bank` angular and full oscillator-grid expansions after
  strip extraction; `tilted` removes a carrier as well.
* `Program.cap`: joint radial/angular widths at a level cap.
* `Solo.play`: solo packet synthesis; arbitrary actual charge and
  level within cost zero of the family. Integrates the radial
  sheets using the note constructor, which permits replacing the
  radial functions, provided we have joint liftability of the
  integrand. We avoid a rule for formally cutting K-integrals to
  the (external) occupied set: instead we prove liftability by
  gluing, using exact vanishing off a halo of that set.
* Angular frequency tests. The arc criterion for Fourier series
  detects the width condition directly on the synthesis side,
  including when the angular carrier phase has a large frequency
  shift.
* Moving nearby-frame boxes.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.J.WF.Harp

set_option autoImplicit false

noncomputable section
@[expose] public section

open ZoomCalc Set
open scoped ComplexConjugate

variable [Zoom]

open scoped ZoomCalc.ZRead KArith TensorRing.Gen

def weight (p : Plane) (s : K) := K.sqrt (p.A s * p.ρ s)

/-- Angular tilt and frame strip. Carrier −b ψ. -/
def tilted (p : Plane) (l : Label) (b y : K) (f : K4 → KC) (v : K × K) :=
  KC.phase (b * p.ψ v.2) * p.strip l y f v

theorem tilted_zero (p : Plane) (l : Label) (y : K) (f) :
    tilted p l 0 y f = p.strip l y f := by
  funext v
  simp [tilted]

/-- Provenance of a spin transform. We use both the angular and
full transforms; in particular we need angular expansion when
no sharp radial oscillator cap is known. -/
structure Bank (p : Plane) (w : ℝ) (l : Label) (σ : K) (f : K4 → KC) : Prop where
  plane : p.Valid w
  charge : l.q ≠ 0
  spin : Price 0 σ
  profile : Profile l f

variable {p : Plane} {w : ℝ} {l : Label} {σ : K} {f : K4 → KC}

/-- Add a grid key to the label. -/
def jump (l : Label) (j : K) : Label := (l.1, l.ell + j)

theorem jump_profile (hf : Profile l f) {j} (hj : IntK j) : Profile (jump l j) f := by
  refine ⟨hf.reg, hf.short, fun X y u k hk => ?_⟩
  have h : ph (jump l j) y u k = ph l y u k * KC.wave (j * k) := by
    unfold ph KC.wave
    rw [← KC.phase_add]
    simp only [jump, Label.ell, Label.b, Label.q]
    congr 1
    karith
  rw [h, (hj.mul hk).wave_eq_one, mul_one]
  exact hf.flo X y u k hk

theorem jump_int {j} (hj : IntK j) : IntK ((jump l j).ell - l.ell) := by
  simpa only [jump, Label.ell, add_sub_cancel_left]

theorem mul_int {α : Type} (c : KC) (μ : MeasureZ α) (g : α → KC) :
    c * integralZ μ g = ∫ᶻ j, c * g j ∂μ :=
  map_integralZ μ g (LinearMap.mulLeft K c)

theorem grid_mem (h : K) : h ∈ gridZ.set ↔ IntK h := mem_gridZ_set.trans cartInt_k

theorem grid_pair (z : K × K) : z ∈ gridZ.set ↔ IntK z.1 ∧ IntK z.2 := by
  rw [mem_gridZ_set, cartInt_prod, cartInt_k, cartInt_k]

theorem weight_shift (hp : p.Valid w) (s i) (hi : IntK i) :
    weight p (s + i * (2 * K.pi)) = weight p s := by
  unfold weight
  rw [hp.A_reg.periodic s i hi, hp.ρ_reg.periodic s i hi]

namespace Bank

variable (B : Bank p w l σ f)

/-- Angular frequency after tilting. -/
def freq (_ : Bank p w l σ f) (b j : K) := p.tune (jump l j) σ + b * p.Φ

def pitch (b j s : K) := σ * p.S s + B.freq b j * p.θ s

def key (b j s : K) : KC := (weight p s)⁻¹ • KC.phase (B.pitch b j s)

def dual (b j s : K) : KC :=
  (p.clockRate s * weight p s) • KC.phase (-B.pitch b j s)

/-- Angular and full transforms, indexed by shifts. -/
def ray (_ : Bank p w l σ f) (j : K) := p.radial (jump l j) σ f
def c (_ : Bank p w l σ f) (h j : K) := p.coeff (l.1, σ, h, l.ell + j) f

section Gauge

variable [PlaneTheory]

theorem phase (b j X) :
    p.phase (jump l j) σ X =
      Chart.gauge p l l.pitch X - b * p.ψ (X 3) + B.pitch b j (X 3) := by
  simp only [Plane.phase, Plane.site, Plane.getFour, pitch, freq, Chart.gauge, Chart.kernel]
  rw [show (jump l j).pitch = l.pitch from rfl, show (jump l j).q = l.q from rfl]
  have e : l.pitch * l.q = l.b := div_mul_cancel₀ _ B.charge
  have e' : p.θ (X 3) * p.Φ = p.ψ (X 3) := div_mul_cancel₀ _ B.plane.bounds.Φ.ne
  rw [← e, ← e']
  rw [← div_div]
  tensor_ring!

def rotor (_ : Bank p w l σ f) (b : K) (v : K × K) :=
  KC.phase (b * p.ψ v.2 - l.q * p.chirp v)

omit [PlaneTheory] in
theorem rotor_apply (b : K) (v) :
    B.rotor b v * f (p.station l.pitch v) = tilted p l b l.pitch f v := by
  unfold rotor tilted Plane.strip
  rw [← mul_assoc, ← KC.phase_add, sub_eq_add_neg]

theorem rotor_phase (b j : K) (v) :
    B.rotor b v * KC.phase (p.phase (jump l j) σ (p.station l.pitch v)) =
      KC.phase (B.pitch b j v.2) := by
  rw [rotor, ← KC.phase_add, B.phase b, Chart.gauge_station B.plane, Chart.station₃]
  congr 1
  karith

omit [PlaneTheory] in
include B in
theorem xi (v) : p.xiCoord l.pitch (p.station l.pitch v) = v.1 :=
  congrArg Prod.fst (Chart.pos_station B.plane l.pitch v)

theorem ray_eq (b j x) :
    B.ray j x = ∫ᶻ t,
      B.dual b j (2 * K.pi * t) * tilted p l b l.pitch f (x, 2 * K.pi * t) ∂unitZ := by
  unfold ray Plane.radial
  refine integralZ_congr' ?_
  intro t _
  let s := 2 * K.pi * t
  let X := section4 (p.ρ s * x + l.pitch * p.ξ s) s
  change (p.clockRate s * weight p s) • (KC.phase (-p.phase (jump l j) σ X)* f X) = _
  rw [← congrFun (Chart.dress_strip B.plane B.profile.flo l.pitch) X, Chart.dress,
    show Chart.pos p l.pitch X = (x, s) from Chart.pos_station B.plane l.pitch (x, s)]
  unfold dual tilted
  rw [smul_mul_assoc, ← mul_assoc, ← KC.phase_add]
  rw [← mul_assoc (KC.phase (-B.pitch ..)), ← KC.phase_add, B.phase b]
  have e : -(Chart.gauge p l l.pitch X - b * p.ψ s + B.pitch b j s) + Chart.gauge p l l.pitch X =
      -B.pitch b j s + b * p.ψ s := by karith
  rw [show X 3 = s from rfl, e]

end Gauge

section

variable [ModeTheory]
include B

theorem analysis : p.Analysis l σ f :=
  (ModeTheory.spectral B.plane).analysis B.charge B.profile _

theorem analysis_jump {j : K} (hj : IntK j) : p.Analysis (jump l j) σ f :=
  (ModeTheory.spectral B.plane).analysis (l := jump l j) B.charge (jump_profile B.profile hj) _

theorem coeff_ray {h j} (hi : IntK h) (hj : IntK j) :
    B.c h j = ∫ᶻ x, Hermite.scaled l.q h x • B.ray j x :=
  (B.analysis_jump hj).coeff_radial hi

theorem c_level {h j} (hi : IntK h) (hj : IntK j) (hne : B.c h j ≠ 0) : 0 ≤ h := by
  by_contra! hh
  apply hne
  rw [B.coeff_ray hi hj]
  simp [Hermite.scaled, Hermite.H, hh]

theorem ray_grid {j} (hj : IntK j) (x) :
    B.ray j x = ∫ᶻ h, Hermite.scaled l.q h x • B.c h j ∂gridZ :=
  ((B.analysis_jump hj).expand_radial x).symm

variable [PlaneTheory]

def term (b : K) (v : K × K) (j : K) : KC := B.key b j v.2 * B.ray j v.1

theorem keys (b) (v) :
    tilted p l b l.pitch f v = ∫ᶻ j, B.term b v j ∂gridZ := by
  rw [← B.rotor_apply, ← B.analysis.expand_angle, mul_int]
  refine integralZ_congr' fun j _ => ?_
  change B.rotor b v * p.emit (jump l j) σ (B.ray j) _ = _
  rw [Plane.emit, term, key, mul_smul_comm, ← mul_assoc, B.rotor_phase, Chart.station₃,
    show (jump l j).pitch = l.pitch from rfl, B.xi, smul_mul_assoc]
  rfl

/-- Expansion summand using a customizable radial basis m(h,x). -/
def note (b : K) (m : K → K → KC) (v : K × K) (z : K × K) : KC :=
  B.c z.1 z.2 * m z.1 v.1 * B.key b z.2 v.2

def basis (l : Label) (h x : K) : KC := Hermite.scaled l.q h x

def music (b : K) (m : K → K → KC) (v : K × K) : KC := integralZ gridZ (B.note b m v)

theorem synth (b) (v) : tilted p l b l.pitch f v = B.music b (basis l) v := by
  rw [← B.rotor_apply, ← B.analysis.expand, mul_int, music]
  refine integralZ_congr' fun ⟨h, j⟩ _ => ?_
  let X := p.station l.pitch v
  change B.rotor b v * (B.c h j *
    ((Hermite.scaled l.q h (p.xiCoord l.pitch X) / weight p (X 3)) •
      KC.phase (p.phase (jump l j) σ X))) =
      B.c h j * (basis l h v.1) * B.key b j v.2
  rw [mul_left_comm, mul_smul_comm, B.rotor_phase, B.xi,
    show X 3 = v.2 from rfl, key, basis]
  simp only [KC.smul_def, div_eq_mul_inv]
  push_cast
  karith

end
end Bank

section Weight

variable [PlaneTheory] (hp : p.Valid w)
include hp

theorem product_unit (s : K) : ExactPrice 0 (p.A s * p.ρ s) :=
  ((hp.bounds.A_unit s).mul (hp.bounds.ρ_unit s)).exactPrice

theorem weight_price (s : K) : ExactPrice 0 (weight p s) := by
  unfold weight
  zprice [product_unit hp s, mul_pos (hp.A_pos s) (hp.ρ_pos s)]

omit [PlaneTheory] in
theorem weight_lifts : Lifts (weight p) :=
  (hp.A_reg.lifts.mul hp.ρ_reg.lifts).sqrt

theorem volume_lifts : Lifts (fun s => (weight p s)⁻¹) :=
  (weight_lifts hp).inv (fun _ _ => (weight_price hp _).ne_zero)

variable [ArcTheory] [ElemTheory]

theorem weight_uniform : UniformZ w (weight p) := by
  refine ⟨weight_lifts hp, glide_iff.mpr ?_⟩
  intro s hs
  have a := ((thread_A hp).skim hs le_rfl).mul₀ ((thread_ρ hp).skim hs le_rfl)
  have d := a.send (r := 0) (sub_nonneg.mpr hp.nonneg)
  exact (hol_sqrt (product_unit hp (s 0)).low) d.arc d.moves

theorem volume_width : ∀ s, Hol (fun u => (weight p u)⁻¹) (disc w s) :=
  fun s => ((weight_uniform hp).hol s).inv (fun _ _ => weight_price hp _)

omit [ElemTheory] in
theorem glide_S {r : ℝ} {s : K → K} (g : Glide r s) (e : w ≤ r) :
    Glide r (fun t => p.S (s t)) := by
  refine g.transport₀ hp.calculus.S_uniform e fun t => ?_
  rw [hp.calculus.S_dif]
  zprice [(hp.bounds.B.value t).price, (hp.bounds.A_unit t).exactPrice]

omit [ElemTheory] in
theorem glide_θ {r : ℝ} {s : K → K} (g : Glide r s) (e : w ≤ r) :
    Glide r (fun t => p.θ (s t)) := by
  refine g.transport₀ hp.calculus.θ_uniform e fun t => ?_
  rw [hp.calculus.θ_dif]
  zprice [(hp.bounds.ρ_unit t).exactPrice, hp.bounds.Φ.exactPrice]

end Weight

namespace Bank

variable (B : Bank p w l σ f) {b j : K} {r : ℝ} {m : K → K → KC}

section Angle

variable [PlaneTheory]

theorem key_lifts (b) : Lifts (fun z : K × K => B.key b z.1 z.2) := by
  simp only [key, pitch, freq, Plane.tune, jump, Label.ell, Label.q, Label.b]
  zread [B.plane.calculus.S_uniform.lifts, B.plane.calculus.θ_uniform.lifts, volume_lifts B.plane]

theorem key_arc [ArcTheory] [ElemTheory] {s : K → K} (g : Glide r s) (e : w ≤ r)
    (h : Price (-r) (B.freq b j)) : Arc (fun t => B.key b j (s t)) := by
  refine (glide_iff.mp (volume_width B.plane) (g.mono e)).smul ?_
  exact ((glide_S B.plane g e).times B.spin (by karith [e, B.plane.nonneg])).add
    ((glide_θ B.plane g e).times h (by karith)) |>.phase

end Angle

section Coeff

variable [ModeTheory]

theorem ray_support : ∃ a, ∀ j, IntK j → ∀ x, B.ray j x ≠ 0 → Price a j ∧ Price a x := by
  obtain ⟨a, ha⟩ := B.analysis.supports
  obtain ⟨d, hd⟩ := exists_price l.ell
  refine ⟨min a d, fun j hj x h => ?_⟩
  obtain ⟨k, v⟩ := (ha 0 (l.ell + j) IntK.zero (jump_int (l := l) hj)).2 x h
  exact ⟨by zprice [k, hd], v.mono (min_le_left ..)⟩

theorem term_integrable [IntegrationTheory] [PlaneTheory] (b v) :
    IntegrableZ (B.term b v) gridZ := by
  refine LiftsOn.integrable_gridZ ?_ ?_
  · unfold term ray jump
    zread [B.analysis.lifts_radial, B.key_lifts b]
  · obtain ⟨a, h⟩ := B.ray_support
    exact ⟨a, fun j hj ne => (h j (cartInt_k.mp hj) v.1 (right_ne_zero_of_mul ne)).1⟩

theorem c_lifts : LiftsOn (Function.uncurry B.c) gridZ.set := by
  refine B.analysis.lifts_coeff.comp (f := fun z : K × K => (z.1, l.ell + z.2)) ?_ ?_
  · zread []
  · exact fun z hz => ((grid_pair z).mp hz).1

theorem c_integrable [IntegrationTheory] :
    IntegrableZ (Function.uncurry B.c) gridZ := by
  obtain ⟨a, ha⟩ := B.analysis.supports
  obtain ⟨d, hd⟩ := exists_price l.ell
  refine B.c_lifts.integrable_gridZ ⟨min a d, fun ⟨h, j⟩ hz ne => ?_⟩
  obtain ⟨hi, hj⟩ := (grid_pair _).mp (mem_gridZ_set.mpr hz)
  obtain ⟨ph, k⟩ := (ha h (l.ell + j) hi (jump_int (l := l) hj)).1 ne
  exact (ph.mono (min_le_left ..)).pair (by zprice [k, hd])
end Coeff

theorem live {v z : K × K} (h : B.note b m v z ≠ 0) : B.c z.1 z.2 ≠ 0 :=
  left_ne_zero_of_mul (left_ne_zero_of_mul h)

theorem audible {v z : K × K} (h : B.note b m v z ≠ 0) : m z.1 v.1 ≠ 0 :=
  right_ne_zero_of_mul (left_ne_zero_of_mul h)

/-- Regularity for note summands, for customized radial bases. -/
def Joint (m : K → K → KC) : Prop :=
  ∀ b, LiftsOn (Function.uncurry (B.note b m)) (univ ×ˢ gridZ.set)

theorem joint_basis [PlaneTheory] [ModeTheory] : B.Joint (basis l) := by
  intro b
  refine LiftsOn.mul (LiftsOn.mul (B.c_lifts.comp (f := Prod.snd) LiftsOn.id.snd
    (fun _ h => h.2)) ?_) ?_
  · unfold basis
    zread [Split.lifts_scaled l.q]
    exact fun z hz => ((grid_pair _).mp hz.2).1
  · zread [B.key_lifts b]

section Joint

variable [IntegrationTheory] [ModeTheory]

theorem support_notes (b m) : SupportFamilyZ (B.note b m) univ gridZ.set := by
  obtain ⟨S, c, d, k⟩ := B.c_integrable.support
  exact ⟨S, c, d, fun _ _ z hz ne => k z hz (B.live ne)⟩

theorem note_integrable (hm : B.Joint m) (b v) : IntegrableZ (B.note b m v) gridZ := by
  refine ⟨(hm b).comp (f := fun z => (v, z)) (.pair (.const _) .id)
    (fun _ h => ⟨trivial, h⟩), ?_⟩
  obtain ⟨S, c, d, k⟩ := B.support_notes b m
  exact ⟨S, c, d, k v trivial⟩

theorem lifts_music [GenericTheory] (hm : B.Joint m) (b) : Lifts (B.music b m) :=
  (hm b).integralZ (B.support_notes b m)

/-- Arc synthesis even under a radial compensation factor. -/
theorem arc_music [PlaneTheory] [ArcTheory] [ElemTheory] [GenericTheory] (hm : B.Joint m)
    {x s : K → K} {a : K → KC} (gs : Glide r s) (e : w ≤ r)
    (h : ∀ h j : K, IntK h → IntK j → B.c h j ≠ 0 →
      Arc (fun t => a t * m h (x t)) ∧ Price (-r) (B.freq b j)) :
    Arc (fun t => a t * B.music b m (x t, s t)) := by
  unfold music
  simp_rw [mul_int]
  refine arc_integralZ ?_ ?_
  · rintro ⟨h₀, j⟩ hz
    obtain ⟨hi, hj⟩ := (grid_pair _).mp hz
    simp only [note]
    by_cases ne : B.c h₀ j = 0
    · simp only [ne, zero_mul, mul_zero]
      exact .const _
    obtain ⟨A, k⟩ := h h₀ j hi hj ne
    refine (((Arc.const (B.c h₀ j)).mul A).mul (B.key_arc gs e k)).congr fun _ _ => by karith
  · intro y _
    obtain ⟨lifts, S, c, d, k⟩ := B.note_integrable hm b (x y, s y)
    exact ⟨(LiftsOn.const _).mul lifts, S, c, d, fun z hz ne => k z hz (right_ne_zero_of_mul ne)⟩

end Joint

theorem nonzero_integrand {α : Type} {μ : MeasureZ α} {g : α → KC} (h : integralZ μ g ≠ 0) :
    ∃ x ∈ μ.set, g x ≠ 0 := by
  by_contra! e
  exact h ((integralZ_congr' e).trans (integralZ_zero μ))

theorem heard {v} (h : B.music b m v ≠ 0) :
    ∃ h j : K, IntK h ∧ IntK j ∧ B.c h j ≠ 0 ∧ m h v.1 ≠ 0 := by
  obtain ⟨⟨h, j⟩, hz, ne⟩ := nonzero_integrand (μ := gridZ) (g := B.note b m v) h
  obtain ⟨hi, hj⟩ := (grid_pair _).mp hz
  exact ⟨h, j, hi, hj, B.live (z := (h, j)) ne, B.audible (z := (h, j)) ne⟩

section Twist

variable [PlaneTheory]

def twist (_ : Bank p w l σ f) (b : K) :=
  (p.retune l.pitch l).ell + b * p.Φ

omit [PlaneTheory] in
theorem freq_twist (b j) :
    B.freq b j = B.twist b + j + σ * p.Ω := by
  have P : l.b ^2 / l.q = l.pitch * l.b := by
    rw [pow_two, mul_div_assoc, mul_comm l.b]
  simp only [freq, twist, Plane.tune, Plane.retune, jump, Label.ell]
  change l.2 + j + p.c * l.b ^ 2 / l.q + _ + _ = _
  rw [mul_div_assoc, P, show l.pitch * l.q = l.b from div_mul_cancel₀ _ B.charge]
  karith

theorem pitch_shift (b s) {i} (hi : IntK i) (hj : IntK j) :
    KC.phase (B.pitch b j (s + i * (2 * K.pi))) =
      KC.phase (i * (2 * K.pi) * B.twist b) * KC.phase (B.pitch b j s) := by
  have e : B.pitch b j (s + i * (2 * K.pi)) =
      2 * K.pi * (i * j) + (i * (2 * K.pi) * B.twist b + B.pitch b j s) := by
    unfold pitch
    rw [B.plane.calculus.S_quasi _ _ hi, B.plane.calculus.θ_quasi _ _ hi, B.freq_twist]
    karith
  rw [e, KC.phase_add, KC.phase_add,
    show KC.phase (2 * K.pi * (i * j)) = 1 from (hi.mul hj).wave_eq_one, one_mul]

theorem music_shift (b m x s) {i} (hi : IntK i) :
    B.music b m (x, s + i * (2 * K.pi)) = KC.phase (i * (2 * K.pi) * B.twist b) * B.music b m (x, s) := by
  unfold music
  rw [mul_int]
  refine integralZ_congr' fun z hz => ?_
  simp only [note, key, weight_shift B.plane s i hi, B.pitch_shift b s hi (((grid_pair z).mp hz).2)]
  rw [← mul_smul_comm, mul_left_comm]

theorem music_tilt (b m) (v : K × K) :
    KC.phase (b * p.ψ v.2) * B.music 0 m v = B.music b m v := by
  unfold music
  rw [mul_int]
  refine integralZ_congr' fun z _ => ?_
  unfold note key
  have e : b * p.ψ v.2 + B.pitch 0 z.2 v.2 = B.pitch b z.2 v.2 := by
    have E : p.ψ v.2 = p.θ v.2 * p.Φ := (div_mul_cancel₀ _ B.plane.bounds.Φ.ne).symm
    unfold pitch freq
    rw [E]
    karith
  rw [mul_left_comm, mul_smul_comm, ← KC.phase_add, e]

end Twist

/-! ## From spectrum to envelope -/

/-- Occupied levels in a prescribed set; occupied tilted frequencies within
cost r. -/
def Program (b : K) (r : ℝ) (P : K → Prop) : Prop :=
  ∀ ⦃h j : K⦄, IntK h → IntK j → B.c h j ≠ 0 →
    P h ∧ Price (-r) (B.freq b j)

/-- Tilt chosen to match a sector's key center. -/
def Aligned (p : Plane) (l : Label) (b k : K) (r : ℝ) : Prop :=
  Price (-r) (k + p.c * l.b ^ 2 / l.q + b * p.Φ)

section

variable {B : Bank p w l 0 f} {h₀ k : K} {L : ℝ}

theorem freq_iff (h : Aligned p l b k r) :
    Price (-r) (B.freq b j) ↔ Price (-r) (l.ell + j - k) := by
  have e : B.freq b j = l.ell + j - k + (k + p.c * l.b ^ 2 / l.q + b * p.Φ) := by
    simp only [freq, Plane.tune, jump, Label.q, Label.b, Label.ell]
    karith
  rw [e]
  exact ⟨fun g => by simpa only [add_sub_cancel_right] using g.sub h, fun g => g.add h⟩

theorem program_iff [ModeTheory] (ha : Aligned p l b k r) :
    B.Program b r (fun h => Price (-L) (h - h₀)) ↔ p.Sector l h₀ k L r f := by
  constructor
  · intro u h k' hi _ hj ne
    obtain ⟨a, d⟩ := u hi hj (by simpa only [c, add_sub_cancel] using ne)
    refine ⟨a, ?_⟩
    simpa only [add_sub_cancel] using (freq_iff ha).mp d
  · intro u h j hi hj ne
    obtain ⟨a, d⟩ := u hi (B.c_level hi hj ne) (jump_int (l := l) hj) ne
    exact ⟨a, (freq_iff ha).mpr d⟩

theorem aligned_center (hp : p.Valid w) (d : Price (-r) (b - |l.q| / l.q * h₀)) [PlaneTheory] :
    Aligned p l b (keyCenter p l h₀) r := by
  unfold Aligned
  rw [show _ + b * p.Φ = (b - |l.q| / l.q * h₀) * p.Φ by unfold keyCenter; karith]
  zprice [d, hp.bounds.Φ.price]

end

theorem Program.mono {B : Bank p w l σ f} {P Q : K → Prop}
    (u : B.Program b r P) (h : ∀ x, P x → Q x) : B.Program b r Q := by
  intro a j hi hj ne
  obtain ⟨p, k⟩ := u hi hj ne
  exact ⟨h _ p, k⟩
end Bank

/-- Ordinary radial level cap. -/
structure Node (q h : K) (C L : ℝ) : Prop where
  int : IntK h
  pos : 0 ≤ h
  charge : ExactPrice (-C) q
  cost : 0 ≤ L
  level : Price (-L) h

namespace Node

variable {q h : K} {C L : ℝ} (a : Node q h C L)
include a

theorem root : ExactPrice (-(C / 2)) (K.sqrt |q|) := by zprice [a.charge, abs_nonneg q]

variable [ModeTheory]

theorem uniform : UniformZ ((L + C) / 2) (Hermite.scaled q h) := by
  refine ⟨Radial.lift_scaled a.int, glide_iff.mpr fun _ g => ?_⟩
  have u := ModeTheory.hermite.regular a.int a.pos a.cost a.level
  exact (Arc.const _).mul (glide_iff.mp u.hol (g.times a.root.price (by karith)))

theorem short {x} (ne : Hermite.scaled q h x ≠ 0) : Price (-((L - C) / 2)) x := by
  have s := ModeTheory.hermite.short a.int a.pos a.cost a.level
    (x := K.sqrt |q| *x) (right_ne_zero_of_mul ne)
  zprice [a.root, s]

theorem price (x) : Price (-L / 2 - C / 4) (Hermite.scaled q h x) := by
  have p := ModeTheory.hermite.crude a.int a.pos a.cost a.level (K.sqrt |q| *x)
  unfold Hermite.scaled
  zprice [a.root, p]
end Node

namespace Bank

variable [ModeTheory] [PlaneTheory] [ArcTheory] [IntegrationTheory] [GenericTheory] [ElemTheory]
variable {B : Bank p w l σ f} {b : K} {C L r : ℝ}

theorem Program.cap
    (u : B.Program b r (fun h => Price (-L) h))
    (charge : ExactPrice (-C) l.q) (cost : 0 ≤ L) (e : w ≤ r) :
    SpanX ((L - C) / 2) (tilted p l b l.pitch f) ∧
    Width2 ((L + C) / 2) r (tilted p l b l.pitch f) := by
  have mk {h j} (hi : IntK h) (hj : IntK j) (ne : B.c h j ≠ 0) : Node l.q h C L :=
    ⟨hi, B.c_level hi hj ne, charge, cost, (u hi hj ne).1⟩
  constructor
  · intro v ne
    rw [B.synth] at ne
    obtain ⟨h, j, hi, hj, k, d⟩ := B.heard ne
    exact (mk hi hj k).short (fun a => d (by rw [basis, a]; push_cast; rfl))
  · refine Width2.glide_iff.mpr fun x s gx gs => ?_
    refine (B.arc_music (b := b) (x := x) (a := fun _ => 1) B.joint_basis gs e ?_).congr ?_
    · intro h j hi hj ne
      exact ⟨(Arc.const _).mul (glide_iff.mp (mk hi hj ne).uniform.hol gx).ofK,
        (u hi hj ne).2⟩
    · intro t _
      beta_reduce
      rw [B.synth, one_mul]
end Bank

/-! ## Solo synthesis

Feed the actual-charge radial split into the grid expansion. Only
the level terms with nonzero coefficient matter; this also localizes
the joint lifting argument in the level parameter.
-/

/-- Data for playing from an occupied solo packet. -/
structure Solo (p : Plane) (i : Trio) (N w : ℝ) (σ : K) (l : Label)
    (f : K4 → KC) : Prop where
  concert : Concert p i N w σ l
  profile : Profile l f
  sector : p.Sector l i.h (keyCenter p l i.h) 0 w f

namespace Solo

variable {i : Trio} {N : ℝ} (S : Solo p i N w σ l f)
include S

theorem bank : Bank p w l 0 f :=
  ⟨S.concert.hp, S.concert.charge_exact.ne_zero, .zero, S.profile⟩

theorem aligned [PlaneTheory] :
    Bank.Aligned p l (σ * (i.h + 1 / 2)) (keyCenter p l i.h) w := by
  have e : |l.q| / l.q = σ := by
    refine (div_eq_iff S.concert.charge_exact.ne_zero).mpr ?_
    have h := S.concert.charge_signed
    rcases S.concert.sign with a|a <;> rw [a] at h ⊢ <;> karith [h]
  refine Bank.aligned_center S.concert.hp ?_
  rw [e, mul_add, add_sub_cancel_left]
  zprice [S.concert.σ_price, S.concert.hp.nonneg]

theorem large {h} (hi : IntK h) (d : |h - i.h| < 2 * mon (-N / 2)) :
    Radial.Large N |l.q| h := by
  have n := S.concert.range.large
  have c := S.concert.charge_exact
  have p : Price (-N / 2) (2 * mon (-N / 2)) := by zprice []
  obtain ⟨y, z⟩ := Split.upgrade S.concert.large.level S.concert.large.level_pos
    ((p.of_abs_le (d.le.trans (le_abs_self _))).high (by karith [n]))
  exact ⟨n, c.abs, y, abs_pos.mpr c.ne_zero, z, hi⟩

def song (S : Solo p i N w σ l f) (b : Fork) :=
  S.bank.music 0 (Split.piece b w |l.q|)

variable [PlaneTheory] [ModeTheory]

theorem program :
    S.bank.Program (σ * (i.h + 1 / 2)) w (Split.Near i N w |l.q|) := by
  intro h j hi hj ne
  obtain ⟨d, k⟩ := (Bank.program_iff S.aligned).mpr S.sector hi hj ne
  rw [neg_zero] at d
  exact ⟨⟨S.concert.range, S.concert.large, S.concert.charge_abs, d, hi⟩, k⟩

theorem off {h j} (hi : IntK h) (hj : IntK j) (e : mon (-N / 2) < |h - i.h|) :
    S.bank.c h j = 0 := by
  by_contra ne
  have hi := (S.program hi hj ne).1.dh.high (show -N / 2 < 0 by karith [S.concert.range.large])
  have d := hi.abs_lt (ExactPrice.mon _).low
  exact (d.trans_le (abs_of_pos (mon_pos _)).le).not_gt e

variable [HermiteTheory]

theorem sum : S.song .plus + S.song .minus + S.song .turn = p.strip l l.pitch f := by
  funext v
  rw [Pi.add_apply, Pi.add_apply, ← tilted_zero, S.bank.synth]
  unfold song Bank.music
  rw [← integralZ_add, ← integralZ_add]
  refine integralZ_congr' fun ⟨h, j⟩ hz => ?_
  obtain ⟨hi, hj⟩ := (grid_pair _).mp hz
  simp only [Bank.note, ← add_mul, ← mul_add]
  by_cases ne : S.bank.c h j = 0
  · rw [ne, zero_mul, zero_mul (S.bank.key ..), zero_mul, zero_mul]
  · rw [Split.sum S.concert.range (S.program hi hj ne).1.node ..]
    simp [Bank.basis, Hermite.scaled]

variable [IntegrationTheory]

theorem joint (b : Fork) : S.bank.Joint (Split.piece b w |l.q|) := by
  intro a
  have u : LiftsOn (fun z : (K × K)×K × K => |z.2.1 - i.h|) (univ ×ˢ gridZ.set) := by zread []
  refine LiftsOn.glue₂ (.lt u (.const (2 * mon (-N / 2)))) (.lt (.const (mon (-N / 2))) u) ?_ ?_ ?_
  · exact fun z _ => (lt_or_ge _ _).imp_right ((show mon (-N / 2) < _ from
      by karith [mon_pos (-N / 2)]).trans_le)
  · refine LiftsOn.mul (LiftsOn.mul (S.bank.c_lifts.comp (f := Prod.snd) LiftsOn.id.snd
      (fun _ h => h.1.2)) ?_) ?_
    · zread [Split.lifts S.concert.range |l.q| b]
      exact fun _ h => S.large ((grid_pair _).mp h.1.2).1 h.2
    · zread [S.bank.key_lifts a]
  · refine (LiftsOn.const 0).congr fun z hz => ?_
    obtain ⟨hi, hj⟩ := (grid_pair _).mp hz.1.2
    unfold Function.uncurry Bank.note
    rw [S.off hi hj hz.2, zero_mul, zero_mul]

variable [ArcTheory] [ElemTheory] [GenericTheory]

theorem melody (b : Fork) : Melody p i N w σ b (S.song b) := by
  constructor
  · intro v h
    unfold song at h
    obtain ⟨h, j, hi, hj, ne, d⟩ := S.bank.heard h
    exact ((S.program hi hj ne).1.sound b).loc _ d
  · intro t ht
    refine Width2.glide_iff.mpr fun x s gx gs => ?_
    refine (S.bank.arc_music (b := σ * (i.h + 1 / 2)) (x := x)
      (a := fun z => KC.phase (-(t * i.R w (x z)))) (S.joint b) gs le_rfl ?_).congr ?_
    · intro h j hi hj ne
      obtain ⟨near, k⟩ := S.program hi hj ne
      exact ⟨glide_iff.mp ((near.sound b).hol t ht) gx, k⟩
    · intro z _
      beta_reduce
      rw [← S.bank.music_tilt, song]
      apply phase_pair
      simp only [score]
      karith

theorem play [TransferTheory] [FilterTheory] :
    ∃ f₁ f₂ f₃, i.Sheet p w σ l 1 f₁ ∧ i.Sheet p w σ l (-1) f₂ ∧
      i.Bend p w N σ l f₃ ∧ f₁ + f₂ + f₃ = f := by
  refine S.concert.assemble S.profile S.song
    (fun b => S.bank.lifts_music (S.joint b) 0) ?_ S.melody S.sum
  intro b x s i hi
  simpa [song, Bank.twist] using S.bank.music_shift 0 (Split.piece b w |l.q|) x s hi
end Solo

/-! ## Angular-frequency tests

Arcs after angular clock translation by δ. Apply arc detection in
Fourier synthesis to the coefficients carrying the phase of the
translation. Translation along a disc at the envelope width then
bounds the actual translated frequency of each nonzero coefficient.
-/

namespace Bank
variable (B : Bank p w l σ f)

def echo (b x d j : K) := KC.phase (B.freq b j * d) * B.ray j x

section
variable [ModeTheory]

theorem echo_lifts (b x d) : Lifts (B.echo b x d) := by
  unfold echo freq ray
  simp only [jump, Plane.tune, Label.q, Label.b, Label.ell]
  zread [B.analysis.lifts_radial]

theorem echo_support (b x d) : GridSupportZ (B.echo b x d) := by
  obtain ⟨a, h⟩ := B.ray_support
  exact ⟨a, fun j hj ne => (h j (cartInt_k.mp hj) x (right_ne_zero_of_mul ne)).1⟩

variable [PlaneTheory]

theorem echo_sum (b x d y s) (hs : p.θ s = 2 * K.pi * y + d) :
    synthZ (B.echo b x d) y =
      ((weight p s : KC) *
        KC.phase (-(σ * p.S s) - B.freq b 0 * (2 * K.pi * y))) * tilted p l b l.pitch f (x, s) := by
  rw [synthZ_apply, B.keys, mul_int]
  refine integralZ_congr' fun j _ => ?_
  simp only [term, key, echo, waveZ, pairZ_k, KC.wave, smul_eq_mul, KC.smul_def]
  have e : 2 * K.pi * (j * y) + B.freq b j * d =
      (-(σ * p.S s) - B.freq b 0 * (2 * K.pi * y)) + B.pitch b j s := by
    rw [pitch, hs, B.freq_twist, B.freq_twist]
    karith
  rw [←mul_assoc, ←KC.phase_add, e, KC.phase_add]
  have nz : (weight p s : KC) ≠ 0 := by exact_mod_cast (weight_price B.plane s).ne_zero
  push_cast
  tensor_ring! [mul_inv_cancel₀ nz]

variable [ArcTheory] [ElemTheory] [FourierTheory]
variable {b j : K} {r : ℝ} {x d : K → K}

omit [ModeTheory] [ElemTheory] [FourierTheory] in
include B in
theorem glide_clock (gd : Glide r d) (e : w ≤ r) (a : K) :
    Glide r (fun t => p.iθ (a + d t)) := by
  refine ((Glide.const _).add gd).transport₀ B.plane.calculus.iθ_uniform e fun t => ?_
  rw [B.plane.calculus.iθ_dif]
  zprice [(B.plane.bounds.ρ_unit (p.iθ t)).price, B.plane.bounds.Φ.price]

theorem echo_arc (gd : Glide r d) (e : w ≤ r)
    (h : ∀ y, Arc (fun t => tilted p l b l.pitch f (x t, p.iθ (y + d t))))
    (hj : IntK j) :
    Arc (fun t => B.echo b (x t) (d t) j) := by
  refine (arc_synthZ_iff (g := fun t => B.echo b (x t) (d t))
    (fun _ _ => (B.echo_lifts ..).mono (subset_univ _)) (fun _ _ => B.echo_support ..)).mp ?_
    _ (cartInt_k.mpr hj)
  intro y
  have g := B.glide_clock gd e (2 * K.pi * y)
  have ww := glide_iff.mp (weight_uniform B.plane).hol (g.mono e)
  have v := (glide_S B.plane g e).times (s := 0) B.spin (by karith [e, B.plane.nonneg])
  have d' := v.neg.sub (Glide.const (B.freq b 0 * (2 * K.pi * y)))
  refine ((ww.ofK.mul d'.phase).mul (h (2 * K.pi * y))).congr fun t _ => ?_
  exact (B.echo_sum _ _ _ _ _ (B.plane.calculus.θ_iθ _)).symm

theorem tap_arc (h : ∀ y, Arc (fun t => tilted p l b l.pitch f (x t, y)))
    (hj : IntK j) : Arc (fun t => B.ray j (x t)) := by
  simpa only [echo, mul_zero, KC.phase_zero, one_mul] using
    B.echo_arc (x := x) (b := b) (Glide.const 0) le_rfl (fun _ => h _) hj

theorem tap_freq {x : K} (e : w ≤ r)
    (h : ∀ s, Hol (fun t => tilted p l b l.pitch f (x, t)) (disc r s))
    (hj : IntK j) (ne : B.ray j x ≠ 0) : Price (-r) (B.freq b j) := by
  have g0 : Glide 0 (fun t : K => t) := .of (x := 0) Arc.id
    (fun _ ht => mem_disc.mpr (by rw [sub_zero]; exact mem_delta.mp ht))
  have g := g0.times (s := r) (ExactPrice.mon r).price (by karith)
  have k := B.echo_arc (b := b) (x := fun _ => x) g e
    (fun y => glide_iff.mp h (B.glide_clock g e y)) hj
  let c := B.freq b j * mon r
  have a : Arc (fun t => KC.phase (c * t)) := by
    unfold echo at k
    refine (k.mul (.const (B.ray j x)⁻¹)).congr fun t _ => ?_
    beta_reduce
    rw [mul_inv_cancel_right₀ ne, ←mul_assoc]
  have p := a.price_difZ (p := 0) (q := 0) (fun _ _ => .phase _) zero_mem_delta (v := 1) .one
  rw [((HasDifZ.const c).mul HasDifZ.id).phase.difZ] at p
  simp only [mul_zero, KC.phase_zero, one_mul, mul_one, zero_add] at p
  unfold c at p
  zprice [p]

end

/-- Occupied angular-frequency condition. -/
def Keys (b : K) (r : ℝ) : Prop :=
  ∀ ⦃j⦄, IntK j → B.ray j ≠ 0 → Price (-r) (B.freq b j)

variable {B} {b : K} {r : ℝ}

variable [ModeTheory]

theorem fwd {h j} (hi : IntK h) (hj : IntK j) (hne : B.c h j ≠ 0) :
    B.ray j ≠ 0 := by
  intro hh
  apply hne
  rw [B.coeff_ray hi hj, hh]
  simp

theorem bwd {j} (hj : IntK j) (hne : B.ray j ≠ 0) :
    ∃ h, IntK h ∧ B.c h j ≠ 0 := by
  by_contra! bad
  apply hne
  funext x
  rw [B.ray_grid hj]
  refine (integralZ_congr' (g := fun _ => 0) ?_).trans (integralZ_zero _)
  intro h hi
  rw [bad h ((grid_mem _).mp hi), smul_zero]

theorem Program.keys {P} (u : B.Program b r P) : B.Keys b r := by
  intro j hj ne
  obtain ⟨h, hi, d⟩ := bwd hj ne
  exact (u hi hj d).2

variable [PlaneTheory] [ArcTheory] [ElemTheory]

theorem to_keys [FourierTheory] (e : w ≤ r)
    (h : ∀ x s, Hol (fun t => tilted p l b l.pitch f (x, t)) (disc r s)) :
    B.Keys b r := by
  intro j hj ne
  obtain ⟨x, hx⟩ := Function.ne_iff.mp ne
  exact B.tap_freq e (h x) hj hx

variable [IntegrationTheory]

theorem Keys.arc (k : B.Keys b r) (e : w ≤ r)
    {x s : K → K} (gs : Glide r s)
    (h : ∀ j, IntK j → Arc (fun t => B.ray j (x t))) :
    Arc (fun t => tilted p l b l.pitch f (x t, s t)) := by
  simp_rw [B.keys]
  refine arc_integralZ ?_ (fun _ _ => B.term_integrable ..)
  intro j hj
  unfold term
  by_cases ne : B.ray j = 0
  · simp only [ne, Pi.zero_apply, mul_zero]
    exact .const _
  have hi := (grid_mem j).mp hj
  exact (B.key_arc gs e (k hi ne)).mul (h j hi)

theorem Keys.angle (k : B.Keys b r) (e : w ≤ r) (x) :
    ∀ s, Hol (fun t => tilted p l b l.pitch f (x, t)) (disc r s) :=
  glide_iff.mpr fun _ g => k.arc (x := fun _ => x) e g (fun _ _ => Arc.const _)

omit [ArcTheory] [ElemTheory] [IntegrationTheory] in
theorem dark (B : Bank p w l σ f) (b x) :
    (∀ s, tilted p l b l.pitch f (x, s) = 0) ↔ (∀ j, IntK j → B.ray j x = 0) := by
  constructor
  · intro h j _
    simp [B.ray_eq b, h]
  · intro h s
    rw [B.keys]
    refine (integralZ_congr' (g := fun _ => 0) ?_).trans (integralZ_zero _)
    intro j hj
    simp [term, h j ((grid_mem _).mp hj)]

end Bank

/-! ## Nearby-frame boxes -/

/-- Physical description of a packet box: joint envelope widths
after tilt, plus radial span. -/
def Packed (p : Plane) (l : Label) (X r w : ℝ) (b y : K) (f : K4 → KC) : Prop :=
  SpanX X (tilted p l b y f) ∧ Width2 r w (tilted p l b y f)

variable {X r C : ℝ} {b y z : K}

theorem packed_zero :
    Packed p l X r w 0 y f ↔
      SpanX X (p.strip l y f) ∧ Width2 r w (p.strip l y f) := by rw [Packed, tilted_zero]

/-- Reframing range. For high charges, radial width may be high,
but then the frame changes are small. -/
structure Shoulder (l : Label) (X r w C : ℝ) : Prop where
  x0 : 0 ≤ X
  xw : X ≤ w
  r0 : 0 ≤ r
  rw_cost : r ≤ w + C
  c0 : 0 ≤ C
  charge : ExactPrice (-C) l.q

theorem tilt_transition (hp : p.Valid w) (hf : Flo l f) (b y z v) :
    tilted p l b z f v = KC.phase (p.slip l z (y - z) v) * tilted p l b y f (p.nudge (y - z) v) := by
  unfold tilted
  rw [Chart.transition hp hf y, mul_left_comm]
  rfl

namespace Shoulder

variable [PlaneTheory] [ArcTheory]
variable (hp : p.Valid w) (c : Shoulder l X r w C)
include hp c

theorem nudge_arc {x s : K → K} (gx : Glide r x) (gs : Glide w s) {δ} (hd : Price C δ) :
    Glide r (fun t => (p.nudge δ (x t, s t)).1) :=
  gx.sub ((thread_glide (thread_d hp) gs le_rfl).times hd (by karith [c.rw_cost]))

/-- Cost of the angular chirp change. -/
theorem slip_glide {δ} (hd : Price C δ) (hz : Price C (l.pitch - z))
    {x s : K → K} (hx : Skim w w x) (gs : Glide w s) :
    Glide 0 (fun t => p.slip l z δ (x t, s t)) := by
  have a : Price 0 (δ ^ 2 * l.q / 2 - δ * (l.b - z * l.q)) := by
    rw [←show l.pitch * l.q = l.b from div_mul_cancel₀ _ c.charge.ne_zero, ← sub_mul]
    zprice [c.charge, hz, hd, c.c0]
  have d : Skim w 0 (fun _ => δ) := .const (by zprice [hd, c.c0])
  have q : Skim w 0 (fun _ => δ * l.q) := .const (by zprice [hd, c.charge])
  have small := (d.pre ((thread_d hp).skim gs le_rfl)).half.weaken hp.nonneg
  have mix := (q.pre ((thread_D hp).skim gs le_rfl)).pre (hx.sub small)
  exact ((gs.W hp le_rfl).times a (by karith [hp.nonneg])).add (mix.send (by karith))

theorem change [ElemTheory] (hf : Flo l f) (hy : Price C (l.pitch - y))
    (hz : Price C (l.pitch - z)) (h : Packed p l X r w b y f) :
    Packed p l X r w b z f := by
  have d : Price C (y - z) := by simpa using hz.sub hy
  have span : SpanX X (tilted p l b z f) := by
    rintro ⟨x, s⟩ ne
    rw [tilt_transition hp hf b y] at ne
    have u := h.1 _ (right_ne_zero_of_mul ne)
    simp only [Plane.nudge] at u ⊢
    zprice [u, d, (thread_d hp).price s, c.x0, c.c0]
  refine ⟨span, Width2.glide_iff.mpr fun x s gx gs => arc_if_live ?_⟩
  intro t ht live
  have ix : Skim w w x := .capture gx (by karith [c.r0]) hp.nonneg ht
    ((span (x t, s t) live).mono (neg_le_neg c.xw))
  have ar := h.2.arc (nudge_arc hp c gx gs d) gs
  exact phase_patch (slip_glide hp c d hz ix gs) ar
    (fun _ => (tilt_transition hp hf ..).symm)

theorem pitch [ElemTheory] (hf : Flo l f) (hy : Price C (l.pitch - y)) :
    Packed p l X r w b l.pitch f ↔ Packed p l X r w b y f :=
  have d : Price C (l.pitch - l.pitch) := by rw [sub_self]; exact .zero
  ⟨c.change hp hf d hy, c.change hp hf hy d⟩

end Shoulder

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.J.WF.Harp
