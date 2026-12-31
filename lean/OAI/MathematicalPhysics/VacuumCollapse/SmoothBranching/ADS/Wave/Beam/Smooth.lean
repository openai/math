module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.LatticeBeamAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.Beam.Kernel
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseZPrice

/-!
# Smooth part of the through operator

Here we define the regular parts of the angular potentials by multipliers,
verify their properties including the `Good` calculus, and relate them to
the singular kernels. Next comes the through boost identity.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.Beam

set_option autoImplicit false

@[expose] public section
noncomputable section

open ZoomCalc Set KS2 Through

section
variable [Zoom]

open Classical in
def timeSymbol (τ l : K) : K :=
  if IntK (l / 2) ∧ 0 < l then
    (-2 * τ.sin * legendreD l τ.cos) / ((l - 1) * l * (l + 1) * (l + 2))
  else 0

def regSymbol (τ l : K) : K :=
  -2 * poissonSymbol l * timeSymbol τ l

end

@[instance_reducible]
def through : Through where
  val τ := multiplier (valSymbol τ)
  time τ := multiplier (timeSymbol τ)
  poisson := multiplier poissonSymbol
  reg τ := multiplier (regSymbol τ)

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.ADS.Wave.Beam.through
attribute [local instance] through

variable [Zoom]
variable {n m τ : K}

lemma even_two_le (h : IntK (n/2) ∧ 0 < n) : 2 ≤ n := by
  have := IntK.zero.add_one_le h.1 (half_pos h.2)
  linarith only [this]

private lemma phase_half (n : K) : KC.wave (n/2) = KC.phase (K.pi*n) :=
  by unfold KC.wave; congr 1; ring

lemma cos_even (h : IntK (n/2)) : K.cos (K.pi*n) = 1 := by
  rw [← KC.phase_re, ← phase_half, h.wave_eq_one]
  simp

private lemma wave_half (h : IntK n) : KC.wave (n/2) = 1 ∨ KC.wave (n/2) = -1 := by
  rw [← sq_eq_one_iff, sq, ← KC.wave_add, add_halves, h.wave_eq_one]

lemma cos_odd (h : IntK n) (ho : ¬IntK (n/2)) : K.cos (K.pi*n) = -1 := by
  rw [← KC.phase_re, ← phase_half,
    (wave_half h).resolve_left (mt KC.wave_eq_one_iff.mp ho)]
  simp

lemma sin_int (h : IntK n) : K.sin (K.pi*n) = 0 := by
  rw [← KC.phase_im, ← phase_half]
  rcases wave_half h with h|h <;> simp [h]

variable {r : ℝ} {f g : KS2 → K}
variable [Peter]

lemma spec : PeterOn K := Peter.forTarget K

lemma ext (hf : Lifts f) (hg : Lifts g)
    (h : ∀ n ∈ labels, project n f = project n g) : f = g :=
  sub_eq_zero.mp (spec.complete (hf.sub hg) (fun n hn => by
    rw [spec.project_sub hf hg, h n hn, sub_self]))

lemma mean (f : KS2 → K) : project 0 f = fun _ => integralZ kProb2 f := by
  refine funext fun x => integralZ_congr fun y _ => ?_
  rw [KS2.kernel, Peter.legendre_zero _ (abs_le.mpr (dot_bound ..))]
  simp

lemma project_odd (h : EvenZ r f) (hn : n ∈ labels) (ho : ¬IntK (n/2)) :
    project n f = 0 := by
  have e := spec.project_orthogonal (-1) (fun x => -x) h.reg.liftsOn (by simp)
    (fun x => by change -x.1 = _; rw [Matrix.neg_mulVec, Matrix.one_mulVec]) n
  rw [show f ∘ (fun x => -x) = f from funext h.even] at e
  funext x
  have p := spec.parity (spec.project_deg h.reg.liftsOn n) x
  rw [cos_odd hn.2 ho, smul_eq_mul] at p
  change project n f x = 0
  linarith only [(congrFun e x).trans p]

lemma project_smooth (h : Lifts f) (n : K) : SmoothZ (project n f) univ := by
  obtain ⟨p,hp⟩ := exists_price n
  exact (spec.regular (le_max_left 0 (-p)) (hp.mono (neg_le.mpr (le_max_right ..)))
    (spec.project_deg h n)).smoothZ

/-! ## Diagonal angular operators -/

structure Op (a : K → K) (M : (KS2 → K) → KS2 → K) : Prop where
  parity {n : K} : ¬IntK (n/2) → a n = 0
  project_eq {f : KS2 → K} : SmoothZ f univ → ∀ n, project n (M f) = a n • project n f
  regular {r : ℝ} {f : KS2 → K} : 0 ≤ r → RegularZ r f univ → RegularZ r (M f) univ
  lifts {A R : Type} [Reps A R] {r : ℝ} {f : A → KS2 → K} {s : Set A} :
    (∀ t ∈ s, RegularZ r (f t) univ) → LiftsOn (Function.uncurry f) (s ×ˢ univ) →
    LiftsOn (fun z => M (f z.1) z.2) (s ×ˢ univ)

namespace Op

variable {M : (KS2 → K) → KS2 → K} {a : K → K} (h : Op a M)
include h

omit [Peter] in
lemma smooth (hf : SmoothZ f univ) : SmoothZ (M f) univ :=
  let ⟨_, hr, hr'⟩ := hf.exists_regularZ_ge 0
  (h.regular hr hr').smoothZ

lemma even (hf : SmoothZ f univ) (x : KS2) : M f (-x) = M f x := by
  rw [← spec.reconstruct (h.smooth hf), ← spec.reconstruct (h.smooth hf)]
  refine integralZ_congr fun n _ => ?_
  by_cases p : IntK (n/2)
  · rw [spec.parity (spec.project_deg (h.smooth hf).liftsOn n), cos_even p, one_smul]
  · rw [h.project_eq hf, h.parity p, zero_smul]
    rfl

lemma pair (hf : SmoothZ f univ) (hg : SmoothZ g univ) :
    (∫ᶻ x, M f x * g x ∂kProb2) = ∫ᶻ x, f x * M g x ∂kProb2 := by
  rw [Peter.parseval (h.smooth hf) hg.liftsOn,
    Peter.parseval hf (h.smooth hg).liftsOn]
  refine integralZ_congr fun n _ => integralZ_congr fun x _ => ?_
  rw [h.project_eq hf, h.project_eq hg, Pi.smul_apply, Pi.smul_apply]
  rw [smul_eq_mul, smul_eq_mul, mul_comm (a n), mul_assoc]

lemma pure (hf : SmoothZ f univ) (hd : HasDegree n f) :
    M f = a n • f := by
  refine ext (h.smooth hf).liftsOn ((LiftsOn.const (a n)).smul hf.liftsOn)
    fun k _ => ?_
  rw [h.project_eq hf, spec.project_smul hf.liftsOn, spec.project_of_deg hd]
  split
  · subst k; rfl
  · rw [smul_zero, smul_zero]

end Op

section
variable [KmanTheory] [ArcTheory]
omit [Peter]

lemma R_smul (hf : SmoothZ f univ) (c : K) (i : Fin 3) :
    kRderiv i (c • f) = c • kRderiv i f := by
  rcases hf with ⟨_,hf⟩
  exact funext fun x => ((hf.hol x (mem_univ _)).has_kRderiv i).const_smul c |>.difZ

omit [ArcTheory]
lemma smooth_R (hf : SmoothZ f univ) (i : Fin 3) : SmoothZ (kRderiv i f) univ :=
  hf.op _

lemma smooth_rotate (hf : SmoothZ f univ) (q : KS3) :
    SmoothZ (f ∘ rotate q) univ := by
  have h : TightZ (fun x : KS2 => (q,x)) := (TightZ.const q).pair .id
  have s := tightZ_ks2_rotate.comp_univ h
  exact hf.pre (f := rotate q) s (fun _ _ => mem_univ _)

end

section
variable {A R : Type} [Reps A R] (μ : MeasureZ A) [μ.Finite] {ρ : A → KS2 → K}
variable [GenericTheory]

lemma project_integral [KAreaRender]
    (hl : LiftsOn (Function.uncurry ρ) (μ.set ×ˢ univ)) (n : K) (x : KS2) :
    project n (fun y => ∫ᶻ a, ρ a y ∂μ) x = ∫ᶻ a, project n (ρ a) x ∂μ := by
  unfold project
  simp only [← integralZ_smul]
  symm
  exact integralZ_swap_finite
    (((LiftsOn.id.snd.post (Peter.kernel_deg n x).1).smul hl).mono
      (prod_mono .rfl (subset_univ _)))

omit [Peter] in
lemma regular_integral [IntegrationTheory]
    (hf : ∀ a ∈ μ.set, RegularZ r (ρ a) univ)
    (hl : LiftsOn (Function.uncurry ρ) (μ.set ×ˢ univ)) :
    RegularZ r (fun y => ∫ᶻ a, ρ a y ∂μ) univ :=
  regularZ_integralZ_finite
    (hl.comp (.pair (.snd .id) (.fst .id)) fun _ e => ⟨e.2,trivial⟩)
    (fun _ e a ha => (hf a ha).hol _ e)

end

namespace Op

variable {M : (KS2 → K) → KS2 → K} {a : K → K} (h : Op a M)
include h

lemma good [KmanTheory] [ArcTheory] [KAreaRender] [IntegrationTheory] [GenericTheory] :
    Good M where
  reg hr := h.regular hr
  even := h.even
  add {f g} hf hg := by
    have s : SmoothZ (f + g) univ := hf.add hg
    refine ext (h.smooth s).liftsOn
      ((h.smooth hf).liftsOn.add (h.smooth hg).liftsOn) fun n _ => ?_
    rw [h.project_eq s, spec.project_add hf.liftsOn hg.liftsOn,
      spec.project_add (h.smooth hf).liftsOn (h.smooth hg).liftsOn,
      h.project_eq hf, h.project_eq hg, smul_add]
  smul {f} hf c := by
    have s : SmoothZ (c • f) univ := (SmoothZ.const c).smul hf
    refine ext (h.smooth s).liftsOn
      ((LiftsOn.const c).smul (h.smooth hf).liftsOn) fun n _ => ?_
    rw [h.project_eq s, spec.project_smul hf.liftsOn, spec.project_smul (h.smooth hf).liftsOn,
      h.project_eq hf, smul_comm]
  deriv hf i := by
    refine ext (h.smooth (smooth_R hf i)).liftsOn (smooth_R (h.smooth hf) i).liftsOn fun n _ => ?_
    rw [h.project_eq (smooth_R hf i), ← spec.kRderiv_project hf,
      ← spec.kRderiv_project (h.smooth hf), h.project_eq hf,
      R_smul (project_smooth hf.liftsOn n)]
  rotate hf q := by
    refine ext (h.smooth (smooth_rotate hf q)).liftsOn (smooth_rotate (h.smooth hf) q).liftsOn
      fun n _ => ?_
    rw [h.project_eq (smooth_rotate hf q), spec.project_rotate hf.liftsOn,
      spec.project_rotate (h.smooth hf).liftsOn, h.project_eq hf]
    rfl
  pair := h.pair
  integral {A _} _ μ _ {_ ρ} hf hl x := by
    have s := regular_integral μ hf hl
    have t := h.lifts hf hl
    have l : Lifts (fun y => ∫ᶻ a, M (ρ a) y ∂μ) :=
      .integralZ_finite (t.comp (f := fun z : KS2 × A => (z.2,z.1))
        (.pair (.snd .id) (.fst .id)) fun _ e => ⟨e.2,e.1⟩)
    refine congrFun (ext (h.smooth s.smoothZ).liftsOn l fun n _ => ?_) x
    rw [h.project_eq s.smoothZ]
    funext y
    rw [Pi.smul_apply, project_integral μ hl,
      project_integral μ (ρ := fun a => M (ρ a)) t, ← integralZ_smul]
    refine integralZ_congr fun b hb => ?_
    rw [h.project_eq (hf b hb).smoothZ]
    rfl

lemma add {N} {b} (g : Op b N) : Op (a + b) (M + N) where
  parity ne := by rw [Pi.add_apply, h.parity ne, g.parity ne, add_zero]
  project_eq hf n := by
    rw [Pi.add_apply, spec.project_add (h.smooth hf).liftsOn (g.smooth hf).liftsOn,
      h.project_eq hf, g.project_eq hf, Pi.add_apply, add_smul]
  regular hr hf := (h.regular hr hf).add (g.regular hr hf)
  lifts hf hl := (h.lifts hf hl).add (g.lifts hf hl)

lemma smul (c : K) : Op (c • a) (c • M) where
  parity ne := by rw [Pi.smul_apply, h.parity ne, smul_zero]
  project_eq hf n := by
    rw [Pi.smul_apply, spec.project_smul (h.smooth hf).liftsOn,
      h.project_eq hf, Pi.smul_apply, smul_assoc]
  regular hr hf := (RegularZ.const c).smul (h.regular hr hf)
  lifts hf hl := (LiftsOn.const c).smul (h.lifts hf hl)

end Op

def kronecker (n : K) : K := if n = 0 then 1 else 0

lemma mean_op [KAreaRender] [GenericTheory] :
    Op kronecker (fun f _ => integralZ kProb2 f) where
  parity ne := ite_eq_right (by rintro rfl; exact ne (by simp))
  project_eq {f} hf n := by
    rw [← mean, spec.project_of_deg (spec.project_deg hf.liftsOn 0), kronecker]
    split
    · subst n; rw [one_smul]
    · rw [zero_smul]
  regular _ _ := .const _
  lifts _ hl := LiftsOn.integralZ_finite <| hl.comp (.pair (.fst (.fst .id)) (.snd .id))
    fun _ e => ⟨e.1.1,trivial⟩

/-! ## Compact spectral window for a regular input -/

lemma support_project (hr : 0 ≤ r) (hf : RegularZ r f univ) (hn : project n f ≠ 0) :
    n ∈ labels ∧ Price (-r) n := by
  have hl : n ∈ labels := by_contra fun h => hn (spec.project_none h)
  exact ⟨hl, by_contra fun h => hn (((spec.regular_iff hr).mp hf).2 n hl h)⟩

abbrev band (r : ℝ) := gridBoxZ 0 (mon (-r-1))

omit [Peter] in
lemma band_label (h : n ∈ (band r).set) : n ∈ labels := by
  obtain ⟨h,lo,_⟩ := mem_gridBoxZ_set_k.mp h
  exact ⟨lo,h⟩

lemma lifts_project (hf : Lifts f) (x : KS2) :
    LiftsOn (fun n => project n f x) gridZ.set :=
  (spec.liftsOn_project hf).comp (f := fun n : K => (n,x)) (.pair .id (.const x)) fun _ e =>
    ⟨cartInt_k.mp (mem_gridZ_set.mp e), trivial⟩

lemma multiplier_band [IntegrationTheory] {a : K → K}
    (ha : LiftsOn a gridZ.set) (hr : 0 ≤ r) (hf : RegularZ r f univ) (x : KS2) :
    multiplier a f x = ∫ᶻ n, a n • project n f x ∂band r := by
  refine gridZ_eq_gridBoxZ (ha.smul (lifts_project hf.liftsOn x)) fun n _ ne => ?_
  have p := support_project hr hf (n := n) (fun e => ne (by rw [e, Pi.zero_apply, smul_zero]))
  exact mem_gridBoxZ_set_k.mpr ⟨p.1.2,p.1.1, by zprice +sign [p.2]⟩

lemma reconstruct [IntegrationTheory] (hr : 0 ≤ r) (hf : RegularZ r f univ) (x : KS2) :
    (∫ᶻ n, project n f x ∂band r) = f x := by
  have e := multiplier_band (LiftsOn.const (1 : K)) hr hf x
  simp only [multiplier, one_smul] at e
  rw [← e, spec.reconstruct hf.smoothZ]

lemma window (hr : 0 ≤ r) (hf : RegularZ r f univ) {a : K → K} : Window r a f :=
  fun n hn p => Or.inr (((spec.regular_iff hr).mp hf).2 n hn p)

/-! ## Regular families of symbols -/

structure Regular (a : K → K → K) : Prop where
  support (τ n : K) : a τ n ≠ 0 → IntK (n/2) ∧ 0 < n
  period (τ : K) {j : K} : IntK j → a (τ + j*K.pi) = a τ
  lifts : LiftsOn (Function.uncurry a) (univ ×ˢ {n | IntK n})
  price {r : ℝ} : 0 ≤ r → ∀ (τ n : K), Price (-r) n → Price (-2*r) (a τ n)
  regular {r : ℝ} : 0 ≤ r → ∀ n, Price (-r) n → RegularZ r (fun τ => a τ n) univ

namespace Regular

variable {a : K → K → K} (h : Regular a)
include h

omit [Peter] in
lemma lifts_grid (τ : K) : LiftsOn (a τ) gridZ.set :=
  h.lifts.comp (.pair (.const τ) .id) fun _ e => ⟨trivial,cartInt_k.mp e⟩

omit [Peter] in
lemma lifts_label (τ : K) : LiftsOn (a τ) labels :=
  h.lifts.comp (.pair (.const τ) .id) fun _ e => ⟨trivial,e.2⟩

lemma lifts_param {A R : Type} [Reps A R] {ρ : A → KS2 → K} {u : A → K} {s : Set A}
    (hu : LiftsOn u s)
    (hr : ∀ t ∈ s, RegularZ r (ρ t) univ)
    (hl : LiftsOn (Function.uncurry ρ) (s ×ˢ univ)) :
    LiftsOn (fun z => multiplier (a (u z.1)) (ρ z.1) z.2) (s ×ˢ univ) := by
  have hu' : LiftsOn (fun z => u z.1) (s ×ˢ labels) :=
    hu.comp (.fst .id) fun _ e => e.1
  exact spec.liftsOn_multiplier (a := fun t => a (u t)) hl
    (h.lifts.comp (hu'.pair (.snd .id)) fun _ e => ⟨trivial,e.2.2⟩)
    (fun t ht => window (le_max_left 0 r) ((hr t ht).weaken (le_max_right ..)))

lemma op (τ : K) : Op (a τ) (multiplier (a τ)) where
  parity ne := by_contra fun nz => ne (h.support _ _ nz).1
  project_eq hf :=
    let ⟨_, hr, hf⟩ := hf.exists_regularZ_ge 0
    spec.project_multiplier (h.lifts_label τ) hf.liftsOn (window hr hf)
  regular hr hf := spec.regular_multiplier hr (h.lifts_label τ) hf.liftsOn (window hr hf)
  lifts := h.lifts_param (.const τ)

variable [IntegrationTheory]

lemma arc (hr : 0 ≤ r) {u : K → K} (hu : Arc u) (ht : MapsTo u delta (kBall r τ))
    {ρ : K → KS2 → K} (ha : Arc ρ) (hf : ∀ t ∈ delta, RegularZ r (ρ t) univ)
    (x : KS2) :
    Arc (fun t => multiplier (a (u t)) (ρ t) x) := by
  unfold multiplier
  refine arc_integralZ (fun n _ => ?_) (fun t et => ?_)
  · by_cases p : Price (-r) n
    · exact ((h.regular hr _ p).hol τ (mem_univ _) hu ht).smul
        ((spec.arc_project ha (fun t e => (hf t e).liftsOn) n).apply x)
    · refine (Arc.const 0).congr fun t et => ?_
      have e : project n (ρ t) = 0 :=
        by_contra fun nz => p (support_project hr (hf t et) nz).2
      rw [e, Pi.zero_apply, smul_zero]
  · refine ((h.lifts_grid _).smul (lifts_project (hf t et).liftsOn x)).integrable_gridZ
      ⟨-r, fun n _ nz => (support_project hr (hf t et) (n := n) ?_).2⟩
    intro e
    apply nz
    rw [e, Pi.zero_apply, smul_zero]

lemma temporal (hr : 0 ≤ r) (hf : RegularZ r f univ) (x : KS2) :
    RegularZ r (fun τ => multiplier (a τ) f x) univ where
  lifts := by
    have l := h.lifts_param (s := univ) (ρ := fun _ => f) .id (fun _ _ => hf)
      (hf.liftsOn.comp (.snd .id) fun _ _ => trivial)
    exact l.comp (f := fun τ => (τ,x)) (.pair .id (.const x)) fun _ _ => ⟨trivial,trivial⟩
  hol _ _ _ hu ht := h.arc hr hu ht (.const f) (fun _ _ => hf) x

lemma smoothOp [KmanTheory] [ArcTheory] [KAreaRender] [GenericTheory] :
    SmoothOp (fun τ => multiplier (a τ)) where
  good τ := (h.op τ).good
  mean_zero τ _ hf := by
    have ha0 : a τ 0 = 0 := by_contra fun nz => lt_irrefl _ (h.support τ 0 nz).2
    have e := (h.op τ).project_eq hf 0
    rw [ha0, zero_smul, mean] at e
    exact congrFun e (longitude 0 0)
  periodic τ {_} _ {_} hn := by rw [h.period τ hn]
  price {r p} hr τ {_} hf hp :=
    (spec.price_multiplier hr (h.lifts_label τ) hf.liftsOn (window hr hf)
      (fun n _ => h.price hr τ n) hp).mono (by linarith)
  lifts := h.lifts_param
  arc {r} _ hr {τ} hτ ht {_} ha hf _ := arc_pi_iff.mpr <|
    h.arc (τ := τ 0) hr hτ (fun _ e => hτ.high_sub_zero ht e) ha hf
  temporal hr := h.temporal hr

omit [IntegrationTheory] in
lemma lifts_band (r : ℝ) (hf : Lifts f) (x : KS2) :
    LiftsOn (fun z => a z.1 z.2 • project z.2 f x) (univ ×ˢ (band r).set) :=
  (h.lifts.mono (prod_mono .rfl (fun _ e => (band_label e).2))).smul
    ((lifts_project hf x).comp (.snd .id) fun _ e => cartInt_k.mpr (band_label e.2).2)

lemma hasDifZ {b} (g : Regular b)
    (d : ∀ τ n, HasDifZ (fun t => a t n) τ 1 (b τ n))
    (hf : SmoothZ f univ) (τ : K) (x : KS2) :
    HasDifZ (fun t => multiplier (a t) f x) τ 1 (multiplier (b τ) f x) := by
  obtain ⟨r,hr,hf⟩ := hf.exists_regularZ_ge 0
  simp_rw [fun t => multiplier_band (h.lifts_grid t) hr hf x]
  rw [multiplier_band (g.lifts_grid τ) hr hf x]
  exact hasDifZ_integralZ (g := fun t n => b t n • project n f x) .univ
    (h.lifts_band r hf.liftsOn x) (g.lifts_band r hf.liftsOn x)
    (fun t _ n _ => by
      simpa only [mul_zero, add_zero, smul_eq_mul] using
        (d t n).mul (.const (project n f x)))

end Regular

/-! ## Verification of symbols

For liftability of symbols on integers use an explicit cutoff for
the positive even integers. -/

section

omit [Peter]

def active (n : K) : Prop := IntK (n/2) ∧ 0 < n

def mask (n : K) : K :=
  (1 + K.cos (K.pi*n)) / 2 * max 0 (min 1 n)

lemma lifts_mask : Lifts mask :=
  (((LiftsOn.const 1).add (((LiftsOn.const K.pi).mul .id).cos)).div
    (.const 2) (fun _ _ => two_ne_zero)).mul
    ((LiftsOn.const 0).max ((LiftsOn.const 1).min .id))

open Classical in
lemma mask_eq (h : IntK n) : mask n = if active n then 1 else 0 := by
  unfold mask
  split
  next ha =>
    have p : 1 ≤ n := (by simp : (1 : K) ≤ 2).trans (even_two_le ha)
    rw [cos_even ha.1, min_eq_left p, max_eq_right zero_le_one, mul_one,
      one_add_one_eq_two, div_self two_ne_zero]
  next ha =>
    rcases le_or_gt n 0 with p|p
    · rw [max_eq_left ((min_le_right _ _).trans p), mul_zero]
    · rw [cos_odd h (fun e => ha ⟨e,p⟩), add_neg_cancel, zero_div, zero_mul]

open Classical in
def gated (d : K → K) (n : K) := if active n then (d n)⁻¹ else 0

structure Denom (d : K → K) : Prop where
  lifts : Lifts d
  large {n : K} : active n → 1 ≤ d n

lemma Denom.lifts_gated {d} (h : Denom d) :
    LiftsOn (gated d) {n | IntK n} := by
  have h' : Lifts (fun n => mask n * (max 1 (d n))⁻¹) :=
    lifts_mask.mul (((LiftsOn.const 1).max h.lifts).inv
      fun _ _ => (one_pos.trans_le (le_max_left ..)).ne')
  refine (h'.mono (subset_univ _)).congr fun n e => ?_
  beta_reduce
  rw [mask_eq e, gated]
  split
  next p => rw [max_eq_right (h.large p), one_mul]
  next => rw [zero_mul]

lemma Denom.price_gated {d} (h : Denom d) (n : K) : Price 0 (gated d n) := by
  unfold gated
  split
  next p =>
    exact Price.one.of_le (inv_nonneg.mpr (zero_le_one.trans (h.large p)))
      (inv_le_one_of_one_le₀ (h.large p))
  next => exact .zero

def quart (n : K) : K := (n-1)*n*(n+1)*(n+2)

lemma denom_quad : Denom (fun n => n*(n+1)) where
  lifts := LiftsOn.id.mul (.add .id (.const _))
  large h := by
    have p := even_two_le h
    exact one_le_mul_of_one_le_of_one_le (by linarith) (by linarith)

lemma denom_quart : Denom quart where
  lifts := (((LiftsOn.id.sub (.const _)).mul .id).mul
    (.add .id (.const _))).mul (.add .id (.const _))
  large h := by
    have p := even_two_le h
    unfold quart
    refine one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le
      (one_le_mul_of_one_le_of_one_le ?_ ?_) ?_) ?_ <;> linarith

lemma poisson_alt (n : K) :
    poissonSymbol n = -(gated (fun n => n*(n+1)) n) := by
  unfold poissonSymbol gated active
  split
  · rfl
  · rw [neg_zero]

lemma poisson_price (n : K) : Price 0 (poissonSymbol n) := by
  rw [poisson_alt]
  exact (denom_quad.price_gated n).neg

lemma regular_poisson : Regular (fun _ => poissonSymbol) where
  support _ n nz := by_contra fun h => nz (ite_eq_right h)
  period _ _ _ := rfl
  lifts := (denom_quad.lifts_gated.neg.comp (.snd .id) fun _ e => e.2).congr
    (fun _ _ => (poisson_alt _).symm)
  price hr _ n _ := (poisson_price n).mono (by linarith)
  regular _ _ _ := .const _

lemma val_alt (τ n : K) : valSymbol τ n =
    gated (fun n => n*(n+1)) n + 2 * legendre n τ.cos * gated quart n := by
  unfold valSymbol gated active quart
  split
  · rw [one_div, div_eq_mul_inv]
  · rw [mul_zero, add_zero]

lemma time_alt (τ n : K) : timeSymbol τ n =
    -2 * τ.sin * legendreD n τ.cos * gated quart n := by
  unfold timeSymbol gated active quart
  split
  · rw [div_eq_mul_inv]
  · rw [mul_zero]

lemma val_reflect (τ n : K) : valSymbol (-τ) n = valSymbol τ n := by
  rw [val_alt, K.cos_neg, ← val_alt]

lemma time_reflect (τ n : K) : timeSymbol (-τ) n = -timeSymbol τ n := by
  rw [time_alt, time_alt, K.cos_neg, K.sin_neg, mul_neg, neg_mul, neg_mul]

end

omit [Peter] in
lemma Denom.family {d} (h : Denom d) :
    LiftsOn (fun z : K × K => gated d z.2) (univ ×ˢ {n | IntK n}) :=
  h.lifts_gated.comp (.snd .id) fun _ e => e.2

lemma regular_val : Regular valSymbol where
  support τ n nz := by_contra fun h => nz (ite_eq_right h)
  period τ {j} hj := by
    funext n
    unfold valSymbol
    split
    · rename_i h
      rw [mul_comm j, K.cos_add, sin_int hj, mul_zero, sub_zero]
      by_cases e : IntK (j/2)
      · rw [cos_even e, mul_one]
      · rw [cos_odd hj e, mul_neg_one,
          Peter.legendre_neg n τ.cos (K.abs_cos_le_one _), cos_even h.1, one_mul]
    · rfl
  lifts := by
    have l : LiftsOn (fun z : K × K => legendre z.2 z.1.cos) (univ ×ˢ {n | IntK n}) :=
      Peter.liftsOn_legendre.comp (f := fun z : K × K => (z.2,z.1.cos))
        (.pair (.snd .id) (.cos (.fst .id)))
        fun _ e => ⟨e.2,abs_le.mp (K.abs_cos_le_one _)⟩
    exact (denom_quad.family.add (((LiftsOn.const 2).mul l).mul denom_quart.family)).congr
      (fun _ _ => (val_alt ..).symm)
  price hr τ n _ := by
    have b : Price 0 (legendre n τ.cos) :=
      Price.one.of_abs_le (by rw [abs_one]; exact Peter.legendre_bound n _ (K.abs_cos_le_one _))
    rw [val_alt]
    zprice [hr, b, denom_quad.price_gated n, denom_quart.price_gated n]
  regular hr n hp := by
    simp_rw [val_alt]
    exact .add (.const _) (.mul (.mul (.const _) (Peter.regular_cos hr hp)) (.const _))

variable [ArcTheory] [ElemTheory]

lemma val_dif (τ n : K) :
    HasDifZ (fun t => valSymbol t n) τ 1 (timeSymbol τ n) := by
  have h := legHol n (abs_le.mp (K.abs_cos_le_one τ))
  have d := (hasDifZ_cos τ 1).comp h
  rw [← smul_eq_mul, h.difZ_dir_smul, smul_eq_mul] at d
  simp_rw [val_alt, time_alt, KS2.legendreD]
  simpa only [zero_mul, mul_zero, zero_add, add_zero, neg_mul, mul_neg, mul_assoc] using
    (HasDifZ.const (gated (fun n => n*(n+1)) n)).add
      (((HasDifZ.const 2).mul d).mul (.const (gated quart n)))

lemma time_period (τ : K) {j} (hj : IntK j) : timeSymbol (τ + j*K.pi) = timeSymbol τ := by
  funext n
  have d : HasDifZ (fun t => valSymbol t n) (τ+j*K.pi) 1 (timeSymbol τ n) := by
    intro p
    obtain ⟨r,h⟩ := val_dif τ n p
    refine ⟨r,fun t ht hn => ?_⟩
    beta_reduce
    rw [add_right_comm, regular_val.period _ hj, regular_val.period _ hj]
    exact h t ht hn
  exact ((val_dif _ n).difZ).symm.trans d.difZ

variable [KmanTheory]

lemma regular_time : Regular timeSymbol where
  support τ n nz := by_contra fun h => nz (ite_eq_right h)
  period := time_period
  lifts := by
    have l : LiftsOn (fun z : K × K => legendreD z.2 z.1.cos) (univ ×ˢ {n | IntK n}) :=
      Peter.liftsOn_legendreD.comp (f := fun z : K × K => (z.2,z.1.cos))
        (.pair (.snd .id) (.cos (.fst .id)))
        fun _ e => ⟨e.2,abs_le.mp (K.abs_cos_le_one _)⟩
    exact ((((LiftsOn.const (-2)).mul (.sin (.fst .id))).mul l).mul denom_quart.family).congr
      (fun _ _ => (time_alt ..).symm)
  price {r} hr τ n pn := by
    have b : Price (-2*r) (legendreD n τ.cos) :=
      (show Price (-2*r) ((n+1)^2) by zprice [hr,pn]).of_abs_le
        ((Peter.legendreD_bound n _ (K.abs_cos_le_one τ)).trans (le_abs_self _))
    rw [time_alt]
    zprice [b, denom_quart.price_gated n]
  regular hr n hp := by
    simp_rw [← fun τ => (val_dif τ n).difZ]
    exact (regular_val.regular hr n hp).difZ_self (.const 1)

lemma regular_reg : Regular regSymbol where
  support τ n nz := regular_time.support τ n (fun h => nz (by rw [regSymbol,h,mul_zero]))
  period τ {j} hj := by funext n; rw [regSymbol,regSymbol,time_period _ hj]
  lifts := ((LiftsOn.const (-2)).mul regular_poisson.lifts).mul regular_time.lifts
  price hr τ n pn := by
    unfold regSymbol
    zprice [poisson_price n, regular_time.price hr τ n pn]
  regular hr n pn := (RegularZ.const _).mul (regular_time.regular hr n pn)

/-! ## Calculus consequences -/

section

omit [ArcTheory] [ElemTheory] [KmanTheory]

lemma op_val (τ : K) : Op (valSymbol τ) (Through.val τ) :=
  regular_val.op τ

lemma op_poisson : Op poissonSymbol poisson := regular_poisson.op 0

def sumSymbol (τ : K) : K → K := scalar τ • kronecker + valSymbol τ

lemma op_total [GenericTheory] [KAreaRender] (τ : K) :
    Op (sumSymbol τ) (total τ) :=
  (mean_op.smul (scalar τ)).add (op_val τ)

end

lemma op_time (τ : K) : Op (timeSymbol τ) (time τ) :=
  regular_time.op τ

lemma op_reg (τ : K) : Op (regSymbol τ) (reg τ) := regular_reg.op τ

def impactSymbol (τ : K) : K → K :=
  (-2 * (τ.cos/τ.sin)) • poissonSymbol + regSymbol τ

lemma op_impact (τ : K) : Op (impactSymbol τ) (impact τ) :=
  (op_poisson.smul _).add (op_reg τ)

lemma op_totalTime [GenericTheory] [KAreaRender] (τ : K) :
    Op ((-(τ.cos/τ.sin)) • kronecker + timeSymbol τ) (totalTime τ) :=
  (mean_op.smul _).add (op_time τ)

section
omit [Peter] [ArcTheory] [ElemTheory] [KmanTheory]

lemma neg_multiplier {a b : K → K} (e : ∀ n, a n = -b n) :
    multiplier a f = -(multiplier b f) := by
  funext x
  simp only [Pi.neg_apply,multiplier,e,neg_smul,integralZ_neg]

lemma val_neg (τ : K) : Through.val (-τ) f = Through.val τ f :=
  congrArg (fun a => multiplier a f) (funext (val_reflect τ))

lemma time_neg (τ : K) : time (-τ) f = -(time τ f) :=
  neg_multiplier (time_reflect τ)

lemma reg_neg (τ : K) : reg (-τ) f = -(reg τ f) := by
  refine neg_multiplier (a := regSymbol (-τ)) (b := regSymbol τ) (fun n => ?_)
  rw [regSymbol, regSymbol, time_reflect, mul_neg]

end

lemma reg_eq (τ : K) (hf : SmoothZ f univ) :
    reg τ f = (-2 : K) • poisson (time τ f) := by
  have s := (op_time τ).smooth hf
  have t := (op_poisson.smooth s).liftsOn
  refine ext ((op_reg τ).smooth hf).liftsOn ((LiftsOn.const (-2 : K)).smul t) fun n _ => ?_
  rw [(op_reg τ).project_eq hf, spec.project_smul t,
    op_poisson.project_eq s, (op_time τ).project_eq hf, regSymbol,
    smul_smul, smul_smul]

lemma val_hasDifZ [IntegrationTheory] (τ : K) (hf : SmoothZ f univ) (x : KS2) :
    HasDifZ (fun t => Through.val t f x) τ 1 (time τ f x) :=
  regular_val.hasDifZ regular_time val_dif hf τ x

lemma total_hasDifZ [IntegrationTheory] (ht : τ.sin ≠ 0) (hf : SmoothZ f univ) (x : KS2) :
    HasDifZ (fun t => total t f x) τ 1 (totalTime τ f x) := by
  have d := ((hasDifZ_sin τ 1).const_smul 2).log (mul_ne_zero two_ne_zero ht)
  have d' : HasDifZ scalar τ 1 (-(τ.cos/τ.sin)) := by
    simpa only [smul_eq_mul,mul_one,mul_div_mul_left τ.cos _ two_ne_zero,add_zero] using!
      d.neg.add (.const (K.real (2 * Real.log 2 - 1/2)))
  unfold total totalTime
  simpa only [mul_zero,add_zero] using
    (d'.mul (.const (integralZ kProb2 f))).add (val_hasDifZ τ hf x)

omit [Peter] [ArcTheory] [ElemTheory] in
lemma smooth_lap (hf : SmoothZ f univ) : SmoothZ (lap f) univ := by
  rw [lap, Finset.sum_fn]
  exact .sum (fun i _ => smooth_R (smooth_R hf i) i)

omit [ArcTheory] [ElemTheory] in
lemma lap_poisson (h : EvenZ r f) (x : KS2) :
    lap (poisson f) x = f x - integralZ kProb2 f := by
  have hf := h.reg.smoothZ
  have s := op_poisson.smooth hf
  have p := spec.project_deg hf.liftsOn 0
  suffices lap (poisson f) = f - project 0 f by rw [this, mean]; rfl
  refine ext (smooth_lap s).liftsOn (hf.liftsOn.sub p.1) fun n hn => ?_
  rw [spec.project_eigen s, op_poisson.project_eq hf, spec.project_sub hf.liftsOn p.1,
    spec.project_of_deg p]
  split
  · subst n; rw [sub_self, neg_zero, zero_mul, zero_smul]
  · rename_i ne
    rw [sub_zero, smul_smul]
    by_cases e : IntK (n/2)
    · have p := lt_of_le_of_ne hn.1 (Ne.symm ne)
      rw [poissonSymbol, ite_eq_left ⟨e,p⟩, neg_mul, neg_mul_neg,
        mul_inv_cancel₀ (by positivity), one_smul]
    · rw [project_odd h hn e, smul_zero]

/-! ## Identification with singular kernels -/

omit [KmanTheory]

section
omit [Peter] [ArcTheory] [ElemTheory]

lemma quart_eq (n : K) : eig n * (eig n - 2) = quart n := by
  unfold eig quart
  ring

lemma coeff_even (hn : active n) (τ : K) : coeff τ.cos n = valSymbol τ n := by
  have e : eig n * (eig n - 2) ≠ 0 := by
    rw [quart_eq]
    exact (one_pos.trans_le (denom_quart.large hn)).ne'
  unfold active at hn
  rw [coeff, cos_even hn.1, valSymbol, ite_eq_left hn]
  change _ = 1 / eig n + _ / quart n
  rw [← quart_eq]
  have ⟨h,h'⟩ := mul_ne_zero_iff.mp e
  field_simp
  ring

lemma sum_symbol (τ : K) (hn : n ≠ 0) : sumSymbol τ n = valSymbol τ n := by
  simp [sumSymbol, kronecker, hn]

end

variable [KAreaRender] [IntegrationTheory] [GenericTheory]

lemma matched {w a : K} {k : K → K → K} (c : Clip w a k) (t : T a w = 0)
    {M : (KS2 → K) → KS2 → K} {b : K → K}
    (op : Op b M)
    (h0 : LimZ Filter.atTop (fun r => coef (k (mon r)) 0) (b 0))
    (h2 : ∀ n : K, active n → coeff w n = b n)
    (hf : EvenZ r f) : result k f = M f := by
  have l := hf.reg.liftsOn
  refine ext (c.result_lifts l) (op.smooth hf.reg.smoothZ).liftsOn fun n hn => ?_
  rw [op.project_eq hf.reg.smoothZ]
  by_cases p : IntK (n/2)
  · have e : LimZ Filter.atTop (fun r => coef (k (mon r)) n) (b n) := by
      rcases hn.1.eq_or_lt with z|pos
      · exact z ▸ h0
      · rw [← h2 _ ⟨p,pos⟩]
        exact c.limit_coef t hn (one_lt_two.trans_le (even_two_le ⟨p,pos⟩))
    exact funext fun x => (c.project_limit l n x).uniq (e.smul (.const _))
  · have z := project_odd hf hn p
    rw [c.project_zero l n z, z, smul_zero]

lemma full_eq (ht : τ.sin ≠ 0) (hf : EvenZ r f) : full τ f = total τ f := by
  have p := cos_inside ht
  refine matched (clip_green p) (T_mid p) (op_total τ) ?_ ?_ hf
  · simpa [sumSymbol,kronecker,valSymbol] using coef_green_zero ht
  · intro n hn
    rw [coeff_even hn, sum_symbol τ hn.2.ne']

lemma oval_eq (hf : EvenZ r f) (x : KS2) :
    oval (fun y => (f y : KC)) x = (Through.val 0 f x : KC) := by
  have e : result Through.kernel f = Through.val 0 f := by
    refine matched clip_oval (T_r _) (op_val 0) ?_ ?_ hf
    · simpa [valSymbol] using coef_oval_zero
    · intro n hn
      simpa only [K.cos_zero] using coeff_even hn 0
  rw [← e]
  exact clip_oval.result_ofK hf.reg.liftsOn x

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.Beam
