module

public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Gear.Banded
public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.EAlg.Reduced.TransportAPI
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Bichar.Ray
meta import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Names

namespace OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Gear

/-!
# Thermal calibration

Apply the sharp metric-transport estimates of Ha2 to an actual periodic
chamber with a frequency bound. This yields rated coefficients, and a
blockwise estimate on the metric transport.

-/

set_option autoImplicit false

noncomputable section

open scoped Extensions.Matrix
open SmoothBranching SmoothBranching.Gear

open Filter Set SmoothBranching.Bichar
open scoped Topology ContDiff Matrix Matrix.Norms.Elementwise
open scoped SmoothBranching.FastInstances SmoothBranching.FastInstances.Elementwise

sb_fix_matrix

open SmoothBranching.WJ Branching.EAlg SmoothBranching.EAlg EAlg.Reduced

variable {K : Set (V 3)} {g : Met}
    {P ν v s t : ℝ} {z : Phase} {I : Type}

local notation "X" => V 4
local notation "Coeff " I:arg => V 4 → LC I ℝ
local notation "Slab " K:arg => sp ⁻¹' interior K

public section

/-- LC metric matches the normalized principal coefficient of a regular
metric in a chamber. -/
structure Match (K : Set (V 3)) (g : Met) (l : Coeff I) : Prop where
  top (x : X) : sp x ∈ interior K → (l x).a = symbol (g x)
  base (x : X) : sp x ∈ interior K → Regular g x

namespace Match

lemma of_rated [Fintype I] [DecidableEq I] {l : Ground (LC I ℝ)}
    (hg : Zephyr P ν g K) (hr : Rated P K g l v) :
    Match K g (l.uncurry) :=
  ⟨fun x hx => hr.principal x (interior_subset hx), fun x hx => hg.reg x (interior_subset hx)⟩

variable {l : Coeff I} (h : Match K g l)
include h

lemma reg (x) (hx : sp x ∈ interior K) : Regular (LC.met l) x :=
  regular_met (h.base x hx) <|
    (continuous_sp.continuousAt.eventually (isOpen_interior.eventually_mem hx)).mono h.top

lemma conformal (x) (hx : sp x ∈ interior K) :
    ∃ r : ℝ, 0 < r ∧ LC.met l x = r • g x := by
  rw [LC.met, h.top x hx]
  exact symbol_inv (h.base x hx).sliced

lemma through :
    Through (LC.met l) (Slab K) s z t ↔ Through g (Slab K) s z t :=
  through_conformal (isOpen_interior.preimage continuous_sp) h.base h.reg h.conformal

lemma ray_eq (hz : Through g (Slab K) s z t) : ray (LC.met l) s z t = ray g s z t :=
  (hz.conformal (isOpen_interior.preimage continuous_sp) h.reg h.conformal).2

lemma cov_eq (hz : tx s z.1 ∈ Slab K) :
    cov (LC.met l) s z = cov g s z := by
  obtain ⟨r, hp, e⟩ := h.conformal _ hz
  unfold cov
  rw [e, wav_scale hp]

end Match
end

section
open SmoothBranching.Extensions
variable {A : Type}

lemma as_period {f : Ground A} :
    Function.Periodic f.uncurry (tx P 0) ↔ Function.Periodic f P := by
  constructor
  · intro h s; funext x
    simpa [← tx_add] using h (tx s x)
  · intro h x
    simp [Ground.uncurry, h (x 0), sp_add]

lemma curry_period {f : X → A} (h : Function.Periodic f (tx P 0)) :
    Function.Periodic (Ground.curry f) P :=
  as_period.mp (by rwa [Ground.uncurry_curry])

lemma compact_range [TopologicalSpace A] {f : X → A}
    (h : Function.Periodic f (tx P 0)) (hc : ContinuousOn f (sp ⁻¹' K))
    (hp : 0 < P) (hK : IsCompact K) :
    IsCompact (f '' (sp ⁻¹' K)) := by
  let w (y : ℝ × V 3) := tx y.1 y.2
  have sw : MapsTo w (Icc 0 (0+P) ×ˢ K) (sp ⁻¹' K) := by
    intro y hy; simpa [w] using hy.2
  refine Eq.mp (congrArg IsCompact ?_) ((isCompact_Icc.prod hK).image_of_continuousOn
    (hc.comp (continuous_fst.tx continuous_snd).continuousOn sw))
  refine Subset.antisymm (image_subset_iff.mpr fun y hy => ⟨w y, sw hy, rfl⟩) ?_
  rintro _ ⟨x,hx,rfl⟩
  obtain ⟨t,ht,e⟩ := ((curry_period h).image_Icc hp 0).symm.subset (mem_range_self (x 0))
  exact ⟨(t,sp x), ⟨ht,hx⟩, by simpa [w, Ground.curry] using congrFun e (sp x)⟩

variable [NormedAddCommGroup A] [NormedSpace ℝ A] {f : X → A} {p : X}

lemma period_pd (h : Function.Periodic f p) (i) : Function.Periodic (pd i f) p := by
  intro x
  rw [pd, pd, ← fderiv_comp_add_right, funext h]

lemma period_j1 (h : Function.Periodic f p) : Function.Periodic (j1 f) p :=
  fun x => Prod.ext (h x) (funext fun i => period_pd h i x)

lemma period_j2 (h : Function.Periodic f p) : Function.Periodic (j2 f) p :=
  fun x => Prod.ext (period_j1 h x)
    (funext fun i => funext fun j => period_pd (period_pd h j) i x)

end

local notation "G" => Ten ℝ
local notation "Data" => Param × Jet1 G

variable {u : Ground G} {p : Ground Param}
local notation "geo" => decode ∘ Ground.uncurry u
local notation "data" => fun x => (p.uncurry x, j1 u.uncurry x)

lemma passages (h : Primed P K u p v) (hg : Zephyr P ν geo K) (hn : ν ≤ 1) :
    ∃ D B e, RayCompact D ∧
    ∀ {I : Type} {l : Coeff I} {s z t} (b : Data → Ix → Matrix I I ℝ),
      (∀ x, (l x).a = psym (u.uncurry x)) → (∀ x, (l x).b = b (data x)) →
      Through (LC.met l) (Slab K) s z t →
      Passage D B v u.uncurry p.uncurry e b l s z t := by
  obtain ⟨e, hp, he⟩ := h.damped
  obtain ⟨B,hB⟩ := (hg.mono hn).mild
  let f (x) := (data x, j1 e.uncurry x)
  refine ⟨_, B, e.uncurry, ⟨compact_range (f := f) ?_ ?_
    (zero_lt_one.trans_le hg.one) hg.basin.compact, ?_⟩, ?_⟩
  · intro x
    dsimp only [f]
    rw [as_period.mpr h.periodParam, period_j1 (as_period.mpr h.period),
      period_j1 (as_period.mpr hp)]
  · intro x hx
    apply ContinuousAt.continuousWithinAt
    exact ((h.cont x hx).prodMk
      (j1_cd (h.smooth x hx) (m := 0) (by decide)).continuousAt).prodMk
      (j1_cd (he x hx).1 (m := 0) (by decide)).continuousAt
  · rintro _ _ ⟨x,hx,ef⟩
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj ef
    exact (he x hx).2
  intro I l s z t b ha hb ht
  refine ⟨ht.mono (fun x hx => ?_), ?_⟩
  · have hx' := interior_subset hx
    exact ⟨(h.smooth x hx').of_le (by decide), h.cont x hx', (he x hx').1, ⟨x,hx',rfl⟩,
      h.dell x hx', congrArg (fun a => j1 a x) (funext ha), hb x⟩
  · have m : Match K geo l :=
      ⟨fun x _ => (ha x).trans (psym_decode _), fun x hx => hg.reg x (interior_subset hx)⟩
    have h' := m.through.mp ht
    intro r hr q hq
    dsimp only
    rw [m.ray_eq (h'.sub hq), m.ray_eq (h'.sub hr)]
    have k := hB _ _ _ (((h'.sub hr).changeStart (h'.sub hq)).mono
      (preimage_mono interior_subset))
    rwa [(h'.lives.sub hr).comp (h'.lives.sub hq), one_mul] at k

lemma unscale {A : Type} [NormedAddCommGroup A] [NormedSpace ℝ A]
    {x : A} {C δ : ℝ} (h : ‖Real.exp (-v * δ) • x‖ ≤ C) :
    ‖x‖ ≤ C * Real.exp (v * δ) := by
  rwa [norm_smul, Real.norm_of_nonneg (Real.exp_nonneg _), neg_mul, Real.exp_neg,
    ← div_eq_inv_mul, div_le_iff₀ (Real.exp_pos _)] at h

lemma unscale_decay {A : Type} [NormedAddCommGroup A] [NormedSpace ℝ A]
    {x : A} {C δ a b : ℝ} (hc : 1 ≤ C) (hd : 0 ≤ δ) (hv : a + v ≤ b)
    (h : ‖Real.exp (-v * δ) • x‖ ≤ C * Real.exp (a * δ)) :
    ‖x‖ ≤ C * Real.exp (b * δ) := by
  refine (unscale h).trans ?_
  rw [mul_assoc, ← Real.exp_add, ← add_mul]
  exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hv hd))
    (zero_le_one.trans hc)

local notation "coeff" => (fun x => form.lin (p.uncurry x, j2 u.uncurry x))

lemma sharp [TransportAPI] (h : Primed P K u p v) (hg : Zephyr P ν geo K) (hn : ν ≤ 1) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ {s z t}, Through (LC.met coeff) (Slab K) s z t →
      let g := LC.met coeff
      let y := ray g s z t
      Sharp C (t-s) (u s z.1) (cov g s z) (u t y.1) (cov g t y)
        (Real.exp (-v * (t-s)) • LC.transportHalf coeff s z t) := by
  obtain ⟨_,B,_,hd,hs⟩ := passages h hg hn
  obtain ⟨C,hc,hb⟩ := transport_sharp hd B
  refine ⟨C, hc, fun ht => ?_⟩
  simpa only [Ground.uncurry_tx] using! hb (hs form.linB (fun _ => rfl) (fun _ => rfl) ht)

lemma rated [TransportAPI] (h : Primed P K u p v) (hg : Zephyr P ν geo K) (hn : ν ≤ 1) :
    Rated P K geo (Ground.curry coeff) v := by
  obtain ⟨C,_,hb⟩ := sharp h hg hn
  refine ⟨?_, curry_period ?_, C, ?_⟩
  · rw [Ground.uncurry_curry]
    exact fun x _ => psym_decode _
  · intro x
    dsimp only
    rw [as_period.mpr h.periodParam, period_j2 (as_period.mpr h.period)]
  · rw [Ground.uncurry_curry]
    exact fun _ _ _ hs ht => unscale ((hb ht).bound (sub_nonneg.mpr hs))

public lemma rated_aux [TransportAPI] (h : Primed P K u p v) (hg : Zephyr P ν geo K)
    (hn : ν ≤ 1) (hv : v ≤ 1) {r : ℝ} (hr : -39 ≤ r)
    {w} (hw : w = cw ∨ w = xw) :
    Rated P K geo (Ground.curry fun x => w (data x)) r := by
  obtain ⟨_,B,_,hd,hs⟩ := passages h hg hn
  obtain ⟨C,hc,hb⟩ := transport_aux hd B
  have ha (x) : (w (data x)).a = psym (u.uncurry x) := by rcases hw with rfl|rfl <;> rfl
  refine ⟨?_, curry_period ?_, C, ?_⟩
  · rw [Ground.uncurry_curry]
    exact fun x _ => (ha x).trans (psym_decode _)
  · intro x; dsimp only
    rw [as_period.mpr h.periodParam, period_j1 (as_period.mpr h.period)]
  · rw [Ground.uncurry_curry]
    intro s t z le ht
    have ht' := hs (fun d => (w d).b) ha (fun _ => rfl) ht
    refine unscale_decay hc (sub_nonneg.mpr le)
      (show -40 + v ≤ r by linarith only [hv, hr]) ?_
    rcases hw with rfl|rfl
    · exact hb (.inl ht') le
    · exact hb (.inr ht') le

public theorem thermalLaw [TransportAPI] : ThermalLaw where
  rated h hg hn _ hv := ⟨rated h hg hn,
    rated_aux h hg hn hv (by norm_num) (.inl rfl),
    rated_aux h hg hn hv (by norm_num) (.inr rfl)⟩

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] Stabilization.Branching.Gear.thermalLaw

section
local notation "Op" => Mat 10 10

def split (u : G) (ζ : X) : Fin 3 → Op :=
  ![proj0 u ζ, proj1 u ζ, proj2 u ζ]

variable {C δ : ℝ} {a b : G} {ξ η : X} {L : Op}
  (h : Sharp C δ a ξ b η L)
include h

lemma gauge : proj0 b η * L * proj0 a ξ = L * proj0 a ξ := by
  have k := h.tri0
  rwa [sub_mul, sub_mul, one_mul, sub_eq_zero, eq_comm] at k

lemma constraint : proj2 b η * L * proj2 a ξ = proj2 b η * L := by
  have k := h.tri2
  rwa [mul_sub, mul_one, sub_eq_zero, eq_comm] at k

lemma triangle {i j : Fin 3} (hs : i < j) : split b η j * L * split a ξ i = 0 := by
  fin_cases i <;> fin_cases j <;> try exact ((by decide : ¬ _) hs).elim
  · change proj1 b η * L * proj0 a ξ = 0
    rw [mul_assoc, ← gauge h, ← mul_assoc, ← mul_assoc,
      proj10 h.right.good h.right.ne h.right.null, zero_mul, zero_mul]
  · change proj2 b η * L * proj0 a ξ = 0
    rw [mul_assoc, ← gauge h, ← mul_assoc, ← mul_assoc,
      proj20 h.right.good h.right.null, zero_mul, zero_mul]
  · change proj2 b η * L * proj1 a ξ = 0
    rw [← constraint h, mul_assoc, proj21 h.left.good h.left.ne h.left.null, mul_zero]
end

public lemma complex_bound [Fintype I] (m : Matrix I I ℝ) :
    ‖m.map Complex.ofReal‖ ≤ ‖m‖ :=
  (Matrix.norm_le_iff (norm_nonneg _)).mpr fun i j => by
    simpa using (Matrix.norm_le_iff (norm_nonneg m)).mp le_rfl i j

local notation "cx" => Complex.ofRealHom.mapMatrix

lemma band_eq (u : G) (ξ : X) (i : Fin 3) :
    Banded.band u ξ i = cx (split u ξ i) := by fin_cases i <;> rfl

lemma band_sharp {C δ : ℝ} {a b : G} {ξ η : X} {L : Mat 10 10}
    (hc : 1 ≤ C) (hv : v ≤ 1)
    (h : Sharp C δ a ξ b η (Real.exp (-v * δ) • L)) :
    Banded.Sharp v C δ (Banded.band a ξ) (Banded.band b η) (cx L) := by
  refine ⟨?_, ?_, ?_, fun hd => (complex_bound L).trans (unscale (h.bound hd))⟩
  · intro i j hs
    have ht := triangle h hs
    rw [mul_smul_comm, smul_mul_assoc, smul_eq_zero] at ht
    rw [band_eq, band_eq, ← map_mul, ← map_mul, ht.resolve_left (Real.exp_ne_zero _),
      map_zero]
  · rw [band_eq, band_eq, ← map_mul, ← map_mul]
    refine (complex_bound _).trans (unscale ?_)
    rw [← smul_mul_assoc, ← mul_smul_comm]
    exact h.diag
  · intro i hi hd
    rw [band_eq, band_eq, ← map_mul, ← map_mul]
    refine (complex_bound _).trans (unscale_decay hc hd
      (show -39 + v ≤ -30 by linarith only [hv]) ?_)
    rw [← smul_mul_assoc, ← mul_smul_comm]
    fin_cases i
    · exact (congrArg norm (gauge h)).trans_le (h.damp0 hd)
    · exact (hi rfl).elim
    · exact (congrArg norm (constraint h)).trans_le (h.damp2 hd)

public theorem sharp_transport [TransportAPI] (h : Primed P K u p v)
    (hg : Zephyr P ν geo K) (hn : ν ≤ 1) (hv : v ≤ 1) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ {s z t}, Through geo (Slab K) s z t →
      Banded.Sharp v C (t-s) (Banded.there u s z) (Banded.there u t (ray geo s z t))
        ((LC.transportHalf (Ground.curry coeff).uncurry s z t).map Complex.ofReal) := by
  obtain ⟨_,hc,hs⟩ := sharp h hg hn
  refine ⟨_,hc,fun {s z t} ht => ?_⟩
  have m : Match K geo coeff :=
    ⟨fun x _ => psym_decode _, fun x hx => hg.reg x (interior_subset hx)⟩
  have k := hs (m.through.mpr ht)
  dsimp only at k
  rw [m.ray_eq ht, m.cov_eq ht.start, m.cov_eq ht.finish] at k
  rw [Ground.uncurry_curry]
  exact band_sharp hc hv k

end

end OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Gear
