module
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcXLemmas
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Torus.SobFourierPeriod
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.StatPriceAPI
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcDominance
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoLorentzCone
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.HalfCylinderAPI
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.Roll.Coord
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.Parametrix.HalfScript
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.TaylorField
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.Tay.TaylorAPI

/-!
# Drawing: local linearized operator in a periodic cylinder chart ([V] D1)

Key results:
* `leads_draw`: principal action
* `view_draw`, `deposit_assembly`: exact relation to applying L before viewing
  or after assembling.
-/

@[expose] public section
noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.Parametrix

set_option autoImplicit false

open Beam Beam.Path Roll Semi
open Torus hiding Slow D
open Filter Topology
open scoped Accelerate ComplexConjugate

local notation "ii" => (Deck.spiral)
set_option synthInstance.maxSize 512 -- nested Pi spaces

attribute [local instance] Run.curr
open Gauge
open Stat
local notation "I" => (Complex.I)

/-! ### Periodic scaled gradient and operator

The normalization uses real frequencies, so scaled jets include
a factor `(-i)^length`.
-/

section
variable [Trial]

def margin (n : ℕ) : X 4 → ℝ := tile (zone n)

def stageMask {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] (f : X 4 → E) :=
  tile (fun z => zone 4 z • f z)

def pencil (a : D) := stageMask (dir a)
def taper (a : D) (n : ℕ) :=
  stageMask (fun z => dir a z 0 * C (z 0) * n)

/-- Prepend a signed jet letter; `taper` corrects for the rescaling of previous letters. -/
def mark (ε : ℝ) (a : D) (n : ℕ) (f : Stereo) (z : X 4) : CX :=
  ii ε • (fderiv ℝ f z (pencil a z) - taper a n z • f z)

/-- Signed jet, indexed by word. -/
def sketch (ε : ℝ) (f : Stereo) : List D → Stereo
  | [] => f
  | a :: w => mark ε a w.length (sketch ε f w)

def inkFreq (p : Stage) : X 4 := fun a => p.2 ⬝ᵥ pencil a p.1

def vellum (g : Met) (j : Tay.Slot) : X 4 → Mat 4 :=
  stageMask fun z =>
    u z ^ Tay.deg j • Tay.l (Tay.atx g (pun z)) (Tay.atx g (pun z)) j

/-- Evaluate the operator on a signed jet. The minus sign is due to
passing from ε² to (-iε)². -/
def tint (ε : ℝ) (g : Met) (z : X 4) (h : List D → CX) : CX :=
  ∑ j : Tay.Slot, -(ii ε ^ (2 - Tay.deg j)) •
    h j.1.word j.2.1 j.2.2 • Tay.cx (vellum g j z)

/-- Principal part on a signed jet. -/
def hue (g : Met) (z : X 4) (h : List D → Mat 4) : Mat 4 :=
  ∑ j : Tay.Slot, if Tay.deg j = 2 then
    -(h j.1.word j.2.1 j.2.2 • vellum g j z) else 0

/-- Periodic analogue of ε² L in cylinder coordinates. -/
def draw (g : Met) (ε : ℝ) (f : Stereo) (z : X 4) : CX :=
  tint ε g z fun w => sketch ε f w z

/-- Principal symbol of `draw`. -/
def color (g : Met) (p : Stage) (h : Mat 4) : Mat 4 :=
  margin 4 p.1 • ℓ g (torCell p.1) (inkFreq p) h

lemma tint_linear (ε g z) : Tay.Linear ℂ (tint ε g z) := by
  constructor
  · intros
    simp only [tint, Pi.add_apply, add_smul, smul_add, Finset.sum_add_distrib]
  · intros
    simp only [tint, Pi.smul_apply, smul_eq_mul, mul_smul, Finset.smul_sum]
    exact Finset.sum_congr rfl fun _ _ => smul_comm ..

lemma hue_linear (g z) : Tay.Linear ℝ (hue g z) := by
  constructor
  · intros
    simp only [hue, Pi.add_apply, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun _ _ => ?_
    split <;> simp [add_smul, add_comm]
  · intros
    simp only [hue, Pi.smul_apply, smul_eq_mul, mul_smul, Finset.smul_sum]
    refine Finset.sum_congr rfl fun _ _ => ?_
    split <;> simp

def traceRay (ξ : X 4) (h : Mat 4) (w : List D) : Mat 4 :=
  ((w.map ξ).prod : ℝ) • h

lemma vellum_eq (g j x) :
    vellum g j x = margin 4 x • u (torCell x) ^ Tay.deg j •
      Tay.l (Tay.atx g (pun (torCell x))) (Tay.atx g (pun (torCell x))) j := rfl

lemma hue_freq {g : Met} {x}
    (hg : margin 4 x ≠ 0 → Temporal (g (pun (torCell x))))
    (ξ : X 4) (h : Mat 4) :
    hue g x (traceRay ξ h) =
      margin 4 x • ℓ g (torCell x) ξ h := by
  unfold hue ℓ Tay.lsym Tay.lin
  simp only [smul_neg, Finset.smul_sum, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [vellum_eq, Tay.cx_real]
  by_cases hx : margin 4 x = 0
  · simp [hx]
  specialize hg hx
  split
  · rename_i hj
    rw [Tay.l_top (Tay.atx_nondeg hg.isMetric) _ hj, Tay.atx_met hg.isMetric.symm, hj]
    change - (Tay.expo ξ h j • _) = _
    module
  · rw [Tay.l_base_zero hg.isMetric ‹_›]
    simp

lemma inkFreq_eq (p : Stage) :
    inkFreq p = margin 4 p.1 • covector (torCell p.1) p.2 := by
  funext a
  exact dotProduct_smul _ _ _

end

section
open scoped Est
variable [Run]

lemma ribbon_margin (n : ℕ) : Ribbon 0 (margin n) where
  per := Ev.all (tile_per _)
  calm x := by
    refine (breeze_zero _ _).mpr (sym_tile ?_ (zone_sym _ _))
    evt [zone_spec n] with h
    exact fun z hz => (h.2.1 _ hz).norm_le.trans_lt room_lt

lemma ribbon_stage {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {f : ℋ (X 4 → E)}
    (hf : ∀ x : ℋ (X 4), Ev (Large x) → Fresh x f) :
    Ribbon 0 (stageMask f) where
  per := Ev.all (tile_per _)
  calm x := by
    refine (breeze_zero _ _).mpr (sym_tile ?_ (Fresh.masked (zone_sym 4 _) ?_))
    · evt [zone_spec 4] with h
      exact fun z hz => (h.2.1 _ (tsupport_smul_subset_left _ _ hz)).norm_le.trans_lt room_lt
    · intro hz
      apply hf
      evt [zone_spec 4, hz] with h hz
      exact h.2.1 _ hz

lemma ribbon_pencil (a : D) : Ribbon 0 (pencil a) :=
  ribbon_stage fun _ hx => dir_f hx a

lemma ribbon_taper (a : D) (n : ℕ) : Ribbon 0 (taper a n) := by
  apply ribbon_stage
  intro x hx
  est [dir_f hx a, C_f hx]

lemma ribbon_vellum {g : ℋ Met} (hg : Climate g) (i : Tay.Slot) : Ribbon 0 (vellum g i) := by
  apply ribbon_stage
  intro z hz
  have h := ((play hg .center).ready (active_one hz)).coeff_ac.unit
  have hf : Fresh z (fun x => coeff g g (x, 1)) := Voices.slice h
  exact Fresh.smul (Fresh.pow (u_sym hz) _) (hf.clm (.proj i))

lemma color_formula {g : ℋ Met} (hg : Climate g) :
    Ev (∀ p h, hue g p.1 (traceRay (inkFreq p) h) = color g p h) := by
  evt [hg.temporal, zone_spec 4] with hg hz
  intro p h
  exact hue_freq (fun hp => (hg _ (hz.2.1 _ (subset_tsupport _ hp)).ne).1) _ _

end

/-! ### Leader action -/

section
open scoped Dominance
variable [Run] {s : Studio} {ε : ℋ ℝ} {p : ℝ} {m : Mode} {e : ℝ}
  {κ : Type} [Fintype κ] {r : Screen s ε p m e κ}

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedSpace ℂ E]
  [IsScalarTower ℝ ℂ E] [FiniteDimensional ℝ E]

omit [Run] [FiniteDimensional ℝ E] in
lemma as_complex (t : ℝ) (x : E) : (t : ℂ) • x = t • x :=
  algebraMap_smul ℂ t x

lemma leads_mul_real {c : ℋ (X 4 → ℝ)} {f : ℋ (s.Fields E)}
    {h : ℋ (Stage → κ → E)} (hc : Ribbon 0 c) (hf : Leads r f h) :
    Leads r (fun t i j x => c x • f t i j x) (fun z l => c z.1 • h z l) := by
  simpa only [Complex.ofRealCLM_apply, as_complex] using hf.smul (hc.clm Complex.ofRealCLM)

lemma priceTwist {a b c : ℝ} {f : ℋ (s.Fields E)} {t : ℋ ℂ}
    (hf : PriceT N a b m e f) (ht : N.Bd c t) :
    PriceT N a b m (c+e) (fun h i j x => t • f h i j x) :=
  Ribbon.tap (t := c) (r := fun _ => t)
    ⟨Ev.all fun _ _ => rfl, fun _ => Sym.const (by dominance only [ht])⟩ hf

lemma spiral_mag (h : WaveLen ε p) : N.Mag (-p) (ii ε) := by
  have he : Ev (‖ii ε‖ = ‖ε‖) := by evt []; simp [Deck.spiral]
  dominance only [h.mag, he]

lemma leads_iipd {f : ℋ (s.Fields E)} {b : ℋ (Stage → κ → E)}
    (hf : Leads r f b) (a : D) :
    Leads r (fun t i j x => ii ε • pd a (f t i j) x)
      (fun z k => z.2 a • b z k) := by
  apply ((hf.pd_step a).clm ((-I) • ContinuousLinearMap.id ℂ E)).congr
  · evt []
    funext
    rw [Deck.spiral, mul_smul, as_complex]
    rfl
  · evt []
    funext z k
    change -I • ((I * ↑(z.2 a)) • b z k) = _
    rw [smul_smul, ← mul_assoc, neg_mul, Complex.I_mul_I, neg_neg, one_mul, as_complex]

lemma leads_mark {f : ℋ (s.Fields CX)} {b : ℋ (Stage → κ → CX)}
    (hf : Leads r f b) (a : D) (n : ℕ) :
    Leads r (fun t i j => mark ε a n (f t i j))
      (fun z k => inkFreq z a • b z k) := by
  have h₁ := Leads.sum fun d =>
    leads_mul_real ((ribbon_pencil a).clm (.proj d)) (leads_iipd hf d)
  have h₂ := priceTwist ((ribbon_taper a n).tap hf.price) (spiral_mag r.wl).1
  rw [zero_add, neg_add_eq_sub] at h₂
  apply (h₁.sub (Leads.at_zero.mpr h₂)).congr
  · evt []
    funext t i j x
    rw [mark, smul_sub, fderiv_eq_sum, Finset.smul_sum]
    congr 1
    exact Finset.sum_congr rfl fun _ _ => smul_comm _ (ii ε) _
  · evt []
    funext z k
    rw [sub_zero, inkFreq, dotProduct, Finset.sum_smul]
    exact Finset.sum_congr rfl fun d _ => (smul_comm _ _ _).trans (smul_smul ..)

lemma leads_sketch {f : ℋ (s.Fields CX)} {b : ℋ (Stage → κ → Mat 4)}
    (hf : Leads r f (fun z k => Tay.cx (b z k))) (w : List D) :
    Leads r (fun t i j => sketch ε (f t i j) w)
      (fun z k => Tay.cx (traceRay (inkFreq z) (b z k) w)) := by
  induction w with
  | nil => simpa [traceRay, sketch]
  | cons a w ih =>
    simpa only [sketch, traceRay, List.map_cons, List.prod_cons, mul_smul, Tay.cx_linear.map_smul]
      using leads_mark ih a w.length

lemma leads_tint {f : ℋ (List D → s.Fields CX)} {b : ℋ (Stage → κ → List D → Mat 4)}
    (hf : ∀ w, Leads r (f w) (fun z k => Tay.cx (b z k w)))
    {g : ℋ Met} (hg : Climate g) :
    Leads r (fun t i j x => tint ε g x (fun w => f w t i j x))
      (fun z k => Tay.cx (hue g z.1 (b z k))) := by
  simp only [tint, hue, Tay.Linear.map_sum Tay.cx_linear]
  refine Leads.sum fun j => ?_
  apply Leads.pi
  intro d
  apply Leads.pi
  intro n
  have h := leads_mul_real (((ribbon_vellum hg j).clm (.proj d)).clm (.proj n))
    (((hf j.1.word).apply j.2.1).apply j.2.2)
  by_cases hj : Tay.deg j = 2
  · apply h.neg.congr <;> evt [] <;> funext <;>
      simp [hj, Tay.cx, Complex.real_smul, mul_comm]
  · have ht : N.Bd (-p) (-(ii ε ^ (2 - Tay.deg j))) := by
      have hd : Tay.deg j = 0 ∨ Tay.deg j = 1 := by have := Tay.deg_le j; omega
      rcases hd with h | h <;> rw [h] <;> dominance only [spiral_mag r.wl, r.wl.exponent]
    have hc := priceTwist h.price ht
    rw [neg_add_eq_sub] at hc
    apply (Leads.at_zero.mpr hc).congr
    · evt []
      funext
      simp [Tay.cx, Complex.real_smul, mul_comm]
    · evt []
      funext
      simp [hj, Tay.cx]

lemma leads_draw {f : ℋ (s.Fields CX)} {b : ℋ (Stage → κ → Mat 4)}
    (hf : Leads r f (fun z k => Tay.cx (b z k))) {g : ℋ Met} (hg : Climate g) :
    Leads r (fun t i j => draw g ε (f t i j))
      (fun z k => Tay.cx (color g z (b z k))) := by
  exact (leads_tint (f := fun w t i j => sketch ε (f t i j) w)
    (b := fun z k => traceRay (inkFreq z) (b z k)) (leads_sketch hf) hg).congr
    (Ev.all rfl) (by evt [color_formula hg] with h; simp only [h])

end

/-! ### Exact relation to stroke jets -/

section
variable [Trial]

lemma margin_eq (n) {z} (hz : z ∈ Torus.cube 4) : margin n z = zone n z := tile_eq _ hz

lemma mark_ink {z} (hz : z ∈ Torus.cube 4) (hm : zone 4 z = 1)
    {f g : Stereo} {s : ℂ} (he : f =ᶠ[𝓝 z] s • g)
    (ε a n) :
    mark ε a n f z = -I • s • ink ε a n g z := by
  rw [mark, he.fderiv_eq, he.eq_of_nhds, fderiv_const_smul_field]
  simp only [pencil, taper, stageMask, tile_eq _ hz, hm, one_smul, Deck.spiral, mul_smul,
    as_complex, ink, Pi.smul_apply, smul_apply]
  module

lemma sketch_stroke {z} (hz : ‖z‖ < Real.pi) (hm : zone 4 =ᶠ[𝓝 z] 1)
    (ε w) {f} (hf : CAt w.length f z) :
    sketch ε f w z = (-I)^w.length • stroke ε w f z := by
  induction w generalizing z with
  | nil => simp [sketch, stroke_nil]
  | cons a w ih =>
    simp only [List.length_cons, Nat.cast_add, Nat.cast_one] at hf
    have he : sketch ε f w =ᶠ[𝓝 z] (-I)^w.length • stroke ε w f := by
      filter_upwards [hf.eventually (by simp), hm.eventually_nhds,
        continuous_norm.continuousAt.eventually (gt_mem_nhds hz)] with x hx hm hz
      exact ih hz hm (CAt.lower hx le_self_add)
    rw [sketch, mark_ink (mem_cube_of_lt hz) hm.self_of_nhds he, stroke_cons _ _ _ hf,
      List.length_cons, pow_succ', mul_smul]

omit [Trial] in
lemma per_cell {E : Type} {f : X 4 → E} (hf : Per f) (x : X 4) :
    f (torCell x) = f x := hf x _

lemma mark_per {f : Stereo} (hf : Per f) (ε a n) : Per (mark ε a n f) := by
  intro x k
  simp only [mark, pencil, taper, stageMask, tile_per _ x k, hf x k]
  rw [← fderiv_comp_add_right, funext (fun x => hf x k)]

lemma sketch_per {f : Stereo} (hf : Per f) (ε w) : Per (sketch ε f w) := by
  induction w with
  | nil => exact hf
  | cons a w ih => exact mark_per ih _ _ _

lemma draw_per {f : Stereo} (hf : Per f) (g ε) : Per (draw g ε f) := by
  intro x k
  simp only [draw, tint, vellum, stageMask, tile_per _ x k, sketch_per hf _ _ x k]

lemma sketch_germ {z} {f h : Stereo} (he : f =ᶠ[𝓝 z] h) (ε w) :
    sketch ε f w =ᶠ[𝓝 z] sketch ε h w := by
  induction w with
  | nil => exact he
  | cons a w ih =>
    filter_upwards [ih.eventually_nhds] with x hx
    change sketch ε f w =ᶠ[𝓝 x] sketch ε h w at hx
    rw [sketch, sketch, mark, mark, hx.fderiv_eq, hx.eq_of_nhds]

lemma tint_stroke (z) {ε} (he : ε ≠ 0) (g) (h : List D → CX) :
    tint ε g z (fun w => (-I)^w.length • h w) =
      margin 4 z • ε^2 • Tay.lin (Tay.atx g (pun (torCell z))) (Tay.atx g (pun (torCell z)))
        (Tay.scale (u (torCell z) / ε) (fun j => h j.1.word j.2.1 j.2.2)) := by
  rw [tint, Tay.lin, Finset.smul_sum, Finset.smul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [vellum_eq, Tay.cx_linear.map_smul, Tay.cx_linear.map_smul,
    smul_comm _ (margin 4 z), smul_comm _ (margin 4 z)]
  refine congrArg (margin 4 z • ·) ?_
  rw [Tay.scale]
  simp only [Pi.smul_apply, smul_eq_mul, ← as_complex, smul_smul,
    ← show Tay.deg j = j.1.word.length from rfl]
  congr 1
  simp only [Deck.spiral]
  push_cast
  rw [mul_pow]
  have he' : (ε:ℂ) ≠ 0 := by exact_mod_cast he
  rw [pow_sub₀ _ he' (Tay.deg_le j), div_pow, neg_mul,
    mul_assoc ((-I)^Tay.deg j), mul_mul_mul_comm, ← pow_add,
    Nat.sub_add_cancel (Tay.deg_le j), neg_sq, Complex.I_sq]
  ring

lemma draw_exact {z} (hz : ‖z‖ < Real.pi) (hm : zone 4 =ᶠ[𝓝 z] 1)
    {ε} (he : ε ≠ 0) (g) {f} (hf : CAt 2 f z) :
    draw g ε f z = ε^2 • Tay.L g g (f ∘ back) (pun z) := by
  calc
    _ = tint ε g z (fun w => (-I)^w.length • stroke ε w f z) := by
      rw [draw, tint, tint]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [sketch_stroke hz hm ε _ (hf.lower (Tay.len_word _))]
    _ = _ := by
      have hc := mem_cube_of_lt hz
      rw [tint_stroke _ he, torCell_eq hc, margin_eq _ hc, hm.self_of_nhds,
        Pi.one_apply, one_smul, Tay.L]
      congr 2
      change Tay.scale _ (Tay.jet (ε * S (z 0)) (f ∘ back) (pun z)) = _
      rw [Tay.scale_jet, u, Tay.atx]
      congr 1
      field_simp [(S_pos _).ne']

end

section
variable {R : Type} [RCLike R]

lemma L_patch (g) (f : X 4 → Tay.MX R) (i : ℤ) :
    Tay.L (DSS.patch i g) (DSS.patch i g) (DSS.patch i f) =
      DSS.patch i (Tay.L g g f) := by
  funext
  unfold DSS.patch
  simp only [Tay.L, Tay.atx_dilate' (show (0:ℝ) < 2^i by positivity)]

lemma L_germ {x} {f h : X 4 → Tay.MX R} (he : f =ᶠ[𝓝 x] h) (g) :
    Tay.L g g f x = Tay.L g g h x := by
  simp only [Tay.L, Tay.atx, Tay.jet, pds_congr _ he]

lemma L_zero {x} {f : X 4 → Tay.MX R} (he : f =ᶠ[𝓝 x] 0) (g) :
    Tay.L g g f x = 0 := by
  rw [L_germ he, Tay.L]
  convert (Tay.lin_linear _ _).map_zero using 2
  apply Tay.jt_ext
  intro d
  rw [Tay.atx, Tay.mat_jet, show pds d.word 0 x = (0 : Tay.MX R) from pds_zero _, smul_zero]
  rfl

lemma L_sum {J : Type} (s : Finset J) {f : J → X 4 → Tay.MX R} {x}
    (hf : ∀ j ∈ s, CAt 2 (f j) x) (g) :
    Tay.L g g (fun y => ∑ j ∈ s, f j y) x = ∑ j ∈ s, Tay.L g g (f j) x := by
  simp only [Tay.L]
  rw [← Tay.Linear.map_sum (Tay.lin_linear _ _)]
  congr 1
  apply Tay.jt_ext
  intro d
  simp only [Tay.Linear.map_sum (Tay.mat_linear d), Tay.atx, Tay.mat_jet]
  rw [pds_sum, Finset.smul_sum]
  exact fun j hj => (hf j hj).lower (Tay.len_word d)

lemma L_stereo (g) {f : Met} {x} (hf : x ≠ 0 → CAt 2 f x) :
    promote (Tay.L g g f x) = Tay.L g g (stereo f) x := by
  rw [Tay.L, Tay.L, show Tay.atx (stereo f) x = _ from Tay.atx_cx hf, Tay.lin_cxj]
  rfl

lemma double_mul (z : ℂ) (a : Mat 4) :
    double (z • Tay.cx a) = (2 * z.re) • a := by
  funext i j
  change 2 * (z * ↑(a i j)).re = _
  simp [mul_assoc]

lemma L_twice (g) {f : Stereo} {x} (hf : CAt 2 f x) :
    Tay.L g g (twice f) x = double (Tay.L g g f x) := by
  simp only [Tay.L, Tay.lin, Tay.cx_real, map_sum, double_mul]
  refine Finset.sum_congr rfl fun j _ => ?_
  congr 1
  have he : Tay.mat (Tay.atx (twice f) x) j.1 =
      double (Tay.mat (Tay.atx f x) j.1) :=
    Tay.mat_jet_linear double.isLinear hf _ _
  exact congrFun (congrFun he j.2.1) j.2.2

end

/-! ### View and assembly -/

section
variable [Run]

lemma view_germ (a b : ℕ) (hab : a < b) {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] :
    Ev (∀ (i : ℤ) (f : X 4 → E), ∀ z ∈ tsupport (zone a),
      (view b i f) ∘ back =ᶠ[𝓝 (pun z)] DSS.patch i f) := by
  evt [zone_spec a, zone_spec b] with ha hb
  intro i f z hz
  have ht := (ha.2.1 _ hz).norm_le.trans_lt room_lt
  have hc : Tendsto back (𝓝 (pun z)) (𝓝 z) := by
    simpa [ContinuousAt, back_pun] using back_contDiff.continuous.continuousAt (x := pun z)
  filter_upwards [hc.eventually (hb.2.2.2 _ hab _ hz),
    (continuous_norm.continuousAt.tendsto.comp hc).eventually (gt_mem_nhds ht)] with y hy hm
  change zone b (torCell (back y)) • DSS.patch i f (pun _) = _
  rw [torCell_eq (mem_cube_of_lt hm), hy, Pi.one_apply, pun_back, one_smul]

/-- View on a bigger zone, draw, then mask oneself back down —
this calculates view of ε² L of a field. -/
lemma view_draw (a b : ℕ) (hab : a < b) (ha4 : a < 4) :
    Ev (∀ i g (f : Met),
      (∀ x, x ≠ 0 → CAt 2 f x) → ContDiff ℝ 2 (stereo (view b i f)) →
      ∀ ε, ε ≠ 0 →
        stereo (view a i (ε ^ 2 • Tay.L g g f)) =
          fun z => margin a z • draw (DSS.patch i g) ε (stereo (view b i f)) z) := by
  evt [view_germ a b hab (E := Mat 4), zone_spec a, zone_spec 4] with hv ha hm
  intro i g f hf hd ε he
  funext y
  let z := torCell y
  let k := stereo (view b i f)
  have hp : Per k := fun x n => congrArg promote (tile_per (zoom b i f) x n)
  change promote (zone a z • (ε ^ 2 • Tay.L g g f (_ • pun z))) =
    zone a z • draw _ ε k y
  rw [map_smul, map_smul, L_stereo _ (hf _)]
  by_cases hz : zone a z = 0
  · simp [hz]
  have ht := subset_tsupport _ hz
  have hx := (ha.2.1 _ ht).norm_le.trans_lt room_lt
  have hk : k ∘ back =ᶠ[𝓝 (pun z)] DSS.patch i (stereo f) :=
    (hv i f z ht).mono fun _ hy => congrArg promote hy
  rw [← per_cell (draw_per hp _ _) y, draw_exact hx (hm.2.2.2 _ ha4 _ ht) he _ hd.contDiffAt,
    L_germ hk, L_patch]
  rfl

end

section
variable [Trial]

def trim {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] (a : ℕ) (f : X 4 → E) (z : X 4) :=
  zone a z • f z

def frameIn {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] (a : ℕ) (f : X 4 → E) (z : X 4) :=
  margin a z • f z

/-- Transform input before assembling: draw after masking. Also take twice real part. -/
def deposit (g : Met) (ε : ℝ) (f : Stereo) : Met :=
  twice (draw g ε (frameIn 1 f))

def outOf (i : ℤ) (f : Stereo) : Met :=
  twice (trim 1 f) ∘ atPatch i

lemma patch_outOf (i f) :
    DSS.patch i (outOf i f) = twice (trim 1 f ∘ back) := by
  funext x
  rw [DSS.patch, outOf, Function.comp_apply, atPatch, DSS.patch, smul_smul]
  rw [← zpow_add₀ (by norm_num), neg_add_cancel, zpow_zero, one_smul]
  rfl

lemma atPatch_eq (i x) :
    (2:ℝ)^i • pun (atPatch i x) = x := by
  rw [atPatch, DSS.patch, pun_back, smul_smul, ← zpow_add₀ (by norm_num),
    add_neg_cancel, zpow_zero, one_smul]

lemma L_atPatch (i g f x) :
    Tay.L g g f x =
      Tay.L (DSS.patch i g) (DSS.patch i g) (DSS.patch i (f : Met)) (pun (atPatch i x)) := by
  rw [L_patch, DSS.patch, atPatch_eq]

lemma draw_germ {z} {f h : Stereo} (he : f =ᶠ[𝓝 z] h) (g ε) :
    draw g ε f z = draw g ε h z := by
  simp only [draw, (sketch_germ he _ _).eq_of_nhds]

end

section
variable [Run]

lemma zone_cd (n) : Ev (ContDiff ℝ 2 (zone n)) := by
  simp only [contDiff_iff_contDiffAt, Ev.forall_iff]
  exact fun z => (zone_sym n z).uc 2 le_top

lemma trim_cd : Ev (∀ f : Stereo, ContDiff ℝ 2 f →
    ContDiff ℝ 2 (trim 1 f) ∧ ContDiff ℝ 2 (trim 1 f ∘ back) ∧
    ∀ i, ContDiff ℝ 2 (outOf i f)) := by
  evt [zone_cd 1] with h
  intro f hf
  have ht : ContDiff ℝ 2 (trim 1 f) := h.smul hf
  have hb := ht.comp (back_contDiff.of_le (by decide))
  exact ⟨ht, hb, fun i =>
    (double.contDiff.comp hb).comp (by fun_prop)⟩

lemma outOf_L : Ev (∀ g i f, ContDiff ℝ 2 f → ∀ ε, ε ≠ 0 → ∀ x,
    ε ^ 2 • Tay.L g g (outOf i f) x =
      zone 2 (atPatch i x) • deposit (DSS.patch i g) ε f (atPatch i x)) := by
  evt [trim_cd, zone_spec 2, zone_spec 4] with ht h₁ h₂
  intro g i f hf ε he x
  rw [L_atPatch i, patch_outOf, L_twice _ (ht f hf).2.1.contDiffAt]
  let z := atPatch i x
  let A := ε ^ 2 • double (Tay.L (DSS.patch i g) (DSS.patch i g) (trim 1 f ∘ back) (pun z))
  change A = zone 2 z • double (draw _ _ _ _)
  have hu : A = zone 2 z • A := by
    by_cases hz : z ∈ tsupport (zone 1)
    · rw [(h₁.2.2.2 _ (by decide) _ hz).self_of_nhds, Pi.one_apply, one_smul]
    have hc : Tendsto back (𝓝 (pun z)) (𝓝 z) := by
      simpa [ContinuousAt, back_pun] using back_contDiff.continuous.continuousAt (x := pun z)
    have hv : trim 1 f ∘ back =ᶠ[𝓝 (pun z)] 0 :=
      (hc.eventually (notMem_tsupport_iff_eventuallyEq.mp hz)).mono fun _ hy =>
        by rw [Function.comp_apply, trim, hy, Pi.zero_apply, zero_smul, Pi.zero_apply]
    simp [A, L_zero hv]
  rw [hu]
  by_cases hz : zone 2 z = 0
  · simp [hz]
  have hm := subset_tsupport _ hz
  have hw := (h₁.2.1 _ hm).norm_le.trans_lt room_lt
  have hv : frameIn 1 f =ᶠ[𝓝 z] trim 1 f := by
    filter_upwards [continuous_norm.continuousAt.eventually (gt_mem_nhds hw)] with y hy
    rw [frameIn, margin_eq _ (mem_cube_of_lt hy)]
    rfl
  rw [draw_germ hv, draw_exact hw (h₂.2.2.2 2 (by decide) _ hm) he _ (ht f hf).1.contDiffAt,
    map_smul]

/-- Exact action of L on assembly, via deposit. -/
lemma deposit_assembly : Ev (∀ g (f : ℤ → Stereo), (∀ i, ContDiff ℝ 2 (f i)) →
    ∀ ε, ε ≠ 0 →
    ε ^ 2 • Tay.L g g (assemble 1 fun i => twice (f i)) =
      assemble 2 fun i => deposit (DSS.patch i g) ε (f i)) := by
  evt [trim_cd, outOf_L, assemble_near_raw (E := Mat 4) 1] with ht hL near
  intro g f hf ε he
  funext x
  let ret := assemble 1 fun i => twice (f i)
  have heq : Tay.atx ret x = Tay.atx (fun y => ∑ i ∈ patches x, outOf i (f i) y) x := by
    have h : ∀ y, len y ∈ Set.Icc (len x / 10) (len x * 10) →
        ret y = ∑ i ∈ patches x, outOf i (f i) y := by
      intro y hy
      refine (near _ _ _ hy).trans ?_
      exact Finset.sum_congr rfl fun _ _ => (double.map_smul _ _).symm
    by_cases hx : x = 0
    · rw [hx, Tay.atx_origin, Tay.atx_origin, h 0 (by simp [hx]), ← hx]
    have hg : ret =ᶠ[𝓝 x] (fun y => ∑ i ∈ patches x, outOf i (f i) y) := by
      have hp : 0 < len x := len_pos.mpr hx
      filter_upwards [continuous_len.continuousAt.eventually
        (Icc_mem_nhds (show len x / 10 < len x by linarith only [hp])
          (show _ < len x * 10 by linarith only [hp]))]
        with y hy using h y hy
    simp only [Tay.atx, Tay.jet, pds_congr _ hg]
  change ε ^ 2 • Tay.L _ _ ret _ = _
  rw [Tay.L, heq, ← Tay.L, L_sum, Finset.smul_sum]
  · exact Finset.sum_congr rfl fun i _ => hL _ i _ (hf i) _ he _
  · exact fun i _ => ((ht _ (hf i)).2.2 i).contDiffAt

end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.Parametrix
