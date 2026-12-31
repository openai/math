module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.RM.CapsCapSysKernel

/-!
# Page-generic chart geometry

We collect parts of `LocalGeoAPI` that have a common form across spatial
and space-time charts. Same names but take the page `d` as first explicit
argument. Use `[LocalGeoAPI]`.

-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.RM.Page

set_option autoImplicit false

@[expose] public section
noncomputable section

open scoped Extensions.Matrix
open Micro Ultra
open scoped ContDiff Matrix Matrix.Norms.Elementwise ComplexConjugate
open scoped FastInstances FastInstances.Elementwise
sb_fix_matrix

open MeasureTheory
open scoped Topology

instance : (d : Page) → BorelSpace d.M
  | .space => inferInstanceAs (BorelSpace S3)
  | .cyl => inferInstanceAs (BorelSpace ESU)

instance : (d : Page) → SecondCountableTopology d.M
  | .space => inferInstanceAs (SecondCountableTopology S3)
  | .cyl => inferInstanceAs (SecondCountableTopology ESU)

instance : (d : Page) → Nonempty d.M
  | .space => inferInstanceAs (Nonempty S3)
  | .cyl => inferInstanceAs (Nonempty ESU)

instance : (d : Page) → Nonempty d.Chart
  | .space => ⟨⟨true⟩⟩
  | .cyl => ⟨⟨⟨true⟩,0⟩⟩

instance (d : Page) : NeZero d.dim := by cases d <;> constructor <;> decide

def valid : (d : Page) → d.Chart → d.M → Prop
  | .space => SPatch.valid
  | .cyl => Patch.valid

def loc : (d : Page) → d.Chart → d.M → d.Vec
  | .space => SPatch.loc
  | .cyl => Patch.loc

def cot : (d : Page) → d.Chart → d.Vec → Mat d.dim d.dim
  | .space => SPatch.cot
  | .cyl => Patch.cot

abbrev Tile [Period] : Page → Type
  | .space => Bool
  | .cyl => Pane × Bool

instance [Period] : (d : Page) → Fintype d.Tile
  | .space => inferInstanceAs (Fintype Bool)
  | .cyl => inferInstanceAs (Fintype (Pane × Bool))

instance [Period] : (d : Page) → Nonempty d.Tile
  | .space => inferInstanceAs (Nonempty Bool)
  | .cyl => inferInstanceAs (Nonempty (Pane × Bool))

def meshChart [Period] : (d : Page) → d.Tile → d.Chart
  | .space => spChart
  | .cyl => RM.meshChart

def mesh [Period] : (d : Page) → d.Vec → ℝ
  | .space => spMesh
  | .cyl => RM.mesh

variable [LocalGeoAPI] (d : Page)

section
variable [Period]

lemma cdist_self (p) : d.cdist p p = 0 := by
  cases d
  · exact dist_self _
  · exact RM.cdist_self p

lemma cdist_comm (p q) : d.cdist p q = d.cdist q p := by
  cases d
  · exact dist_comm p q
  · exact RM.cdist_comm p q

lemma cdist_nonneg (p q) : 0 ≤ d.cdist p q := by
  cases d
  · exact dist_nonneg
  · exact RM.cdist_nonneg p q

lemma cdist_triangle (p q r) : d.cdist p r ≤ d.cdist p q + d.cdist q r := by
  cases d
  · exact dist_triangle p q r
  · exact RM.cdist_triangle p q r

lemma cdist_le_dist (p q) : d.cdist p q ≤ dist p q := by
  cases d
  · exact le_rfl
  · exact RM.cdist_le_dist p q

lemma continuous_cdist : Continuous (fun x : d.M × d.M => d.cdist x.1 x.2) := by
  cases d
  · exact continuous_fst.dist continuous_snd
  · exact RM.continuous_cdist

lemma per_cdist (p) : d.Per (d.cdist p) := by
  cases d
  · trivial
  · exact RM.per_cdist p

lemma cdist_zero_iff {p q} : d.cdist p q = 0 ↔ d.waves.wrap p = d.waves.wrap q := by
  cases d
  · exact dist_eq_zero
  · exact RM.cdist_zero_iff

omit [LocalGeoAPI] in
lemma Per.wrap [BaseAPI] {E : Type} {f : d.M → E} (hf : d.Per f) (x) :
    f (d.waves.wrap x) = f x := by
  cases d
  · rfl
  · exact RM.Per.wrap hf x

lemma Per.eq_of_cdist [BaseAPI] {E : Type} {f : d.M → E} (hf : d.Per f) {p q}
    (h : d.cdist p q = 0) : f p = f q := by
  rw [← hf.wrap d p, ← hf.wrap d q, (d.cdist_zero_iff).mp h]

lemma per_of_eq_of_cdist {E : Type} {f : d.M → E}
    (h : ∀ p q, d.cdist p q = 0 → f p = f q) : d.Per f := by
  cases d
  · trivial
  · exact fun p => h _ _ ((cyl.cdist_zero_iff).mpr (cylWrap_per p))

end

lemma valid_pt (s : d.Chart) (x) : d.valid s (d.pt s x) := by
  cases d
  · exact SPatch.valid_pt s x
  · exact Patch.valid_pt s x

lemma loc_pt (s : d.Chart) (x) : d.loc s (d.pt s x) = x := by
  cases d
  · exact SPatch.loc_pt s x
  · exact Patch.loc_pt s x

lemma pt_loc (s : d.Chart) {p} (hp : d.valid s p) : d.pt s (d.loc s p) = p := by
  cases d
  · exact SPatch.pt_loc s hp
  · exact Patch.pt_loc s hp

lemma isOpen_valid (s : d.Chart) : IsOpen {p | d.valid s p} := by
  cases d
  · exact SPatch.isOpen_valid s
  · exact Patch.isOpen_valid s

lemma measurable_focus [Period] (s : d.Chart) : Measurable (d.focus s) := by
  cases d
  · exact SPatch.measurable_loc s
  · exact Patch.measurable_focus s

lemma per_valid [Period] (s : d.Chart) : d.Per (d.valid s) := by
  cases d
  · trivial
  · exact Patch.per_valid s

lemma per_focus [Period] (s : d.Chart) : d.Per (d.focus s) := by
  cases d
  · trivial
  · exact Patch.per_focus s

lemma focus_pt [Period] (s : d.Chart) {x} (hx : ‖x‖ ≤ 25/64) : d.focus s (d.pt s x) = x := by
  cases d
  · exact SPatch.loc_pt s _
  · exact Patch.focus_pt s hx

lemma pt_focus [Period] (s : d.Chart) {p} (hp : d.valid s p) : d.cdist (d.pt s (d.focus s p)) p = 0 := by
  cases d
  · exact dist_eq_zero.mpr (SPatch.pt_loc s hp)
  · exact Patch.pt_focus s hp

lemma dist_pt : ∃ C : ℝ, 0 < C ∧ ∀ [Period] (s : d.Chart) (x y : d.Vec),
    ‖x‖ ≤ 25/64 → ‖y‖ ≤ 25/64 →
      d.cdist (d.pt s x) (d.pt s y) ≤ C * ‖x - y‖ ∧ ‖x - y‖ ≤ C * d.cdist (d.pt s x) (d.pt s y) := by
  cases d
  · obtain ⟨C,hC,h⟩ := SPatch.dist_pt
    exact ⟨C, hC, fun [_] => h⟩
  · exact Patch.dist_pt

lemma near_pt {a b : ℝ} (ha : a ≤ 25/64) (hab : a < b) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ [Period] (s : d.Chart) x, ‖x‖ ≤ a →
      ∀ q, d.cdist (d.pt s x) q ≤ ε → d.valid s q ∧ ‖d.focus s q‖ < b := by
  cases d
  · obtain ⟨C,hC,h⟩ := SPatch.near_pt ha hab
    exact ⟨C, hC, fun [_] => h⟩
  · exact Patch.near_pt ha hab

lemma cover (p : d.M) : ∃ (s : d.Chart) (x : d.Vec), ‖x‖ ≤ 1/16 ∧ d.pt s x = p := by
  cases d
  · exact SPatch.cover p
  · exact Patch.cover p

lemma cover_mesh [Period] (p : d.M) :
    ∃ i, d.valid (d.meshChart i) p ∧ ‖d.focus (d.meshChart i) p‖ ≤ 1/16 := by
  cases d
  · exact SPatch.cover_mesh p
  · exact Patch.cover_mesh p

lemma vol_le : ∃ C : ℝ, ∀ [Period] (p : d.M) (r : ℝ), 0 ≤ r →
    d.waves.μ.real {q | d.cdist p q ≤ r} ≤ C * r ^ d.dim := by
  cases d
  · obtain ⟨C,h⟩ := SPatch.vol_le
    exact ⟨C, fun [_] => h⟩
  · exact Patch.vol_le

lemma integral_pt [Period] (s : d.Chart) {K : Set d.Vec} (hm : MeasurableSet K)
    (hK : ∀ x ∈ K, ‖x‖ ≤ 25/64) {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] (f : d.M → E) :
    ∫ p in {q | d.valid s q ∧ d.focus s q ∈ K}, f p ∂d.waves.μ =
      ∫ x in K, (d.half s x ^ 2) • f (d.waves.wrap (d.pt s x)) := by
  cases d
  · exact SPatch.integral_pt s hm hK f
  · exact Patch.integral_pt s hm hK f

lemma integrableOn_pt [Period] (s : d.Chart) {K : Set d.Vec} (hm : MeasurableSet K)
    (hK : ∀ x ∈ K, ‖x‖ ≤ 25/64) {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] (f : d.M → E) :
    IntegrableOn f {q | d.valid s q ∧ d.focus s q ∈ K} d.waves.μ ↔
      IntegrableOn (fun x => (d.half s x ^ 2) • f (d.waves.wrap (d.pt s x))) K := by
  cases d
  · exact SPatch.integrableOn_pt s hm hK f
  · exact Patch.integrableOn_pt s hm hK f

lemma not_mem_cube [Period] (s : d.Chart) {p} (hp : ¬ (d.valid s p ∧ ‖d.focus s p‖ ≤ 25/64)) :
    ∀ᶠ q in 𝓝 p, ¬ (d.valid s q ∧ ‖d.focus s q‖ ≤ 25/64) := by
  cases d
  · exact SPatch.not_mem_cube s hp
  · exact Patch.not_mem_cube s hp

lemma half_pos (s : d.Chart) (x) : 0 < d.half s x := by
  cases d
  · exact SPatch.half_pos s x
  · exact Patch.half_pos s x

lemma freq_cot (s : d.Chart) (x) : d.freq s x * d.cot s x = 1 := by
  cases d
  · exact SPatch.freq_cot s x
  · exact Patch.freq_cot s x

lemma cot_freq (s : d.Chart) (x) : d.cot s x * d.freq s x = 1 := by
  cases d
  · exact SPatch.cot_freq s x
  · exact Patch.cot_freq s x

lemma det_cot (s : d.Chart) (x) : |(d.cot s x).det| = d.half s x ^ 2 := by
  cases d
  · exact SPatch.det_cot s x
  · exact Patch.det_cot s x

lemma contDiff_half (s : d.Chart) : ContDiff ℝ ∞ (d.half s) := by
  cases d
  · exact SPatch.contDiff_half s
  · exact Patch.contDiff_half s

lemma contDiff_freq (s : d.Chart) : ContDiff ℝ ∞ (d.freq s) := by
  cases d
  · exact SPatch.contDiff_freq s
  · exact Patch.contDiff_freq s

lemma contDiff_cot (s : d.Chart) : ContDiff ℝ ∞ (d.cot s) := by
  cases d
  · exact SPatch.contDiff_cot s
  · exact Patch.contDiff_cot s

lemma jet_half (s : Hy d.Chart) (b : Budget) {x : Hy d.Vec} (hx : Ev (‖x‖ ≤ 25/64)) :
    AllJetAt b 1 (d.half s) x := by
  cases d
  · exact SPatch.jet_half s b hx
  · exact Patch.jet_half s b hx

lemma jet_freq (s : Hy d.Chart) (b : Budget) {x : Hy d.Vec} (hx : Ev (‖x‖ ≤ 25/64)) :
    AllJetAt b 1 (d.freq s) x := by
  cases d
  · exact SPatch.jet_freq s b hx
  · exact Patch.jet_freq s b hx

lemma jet_cot (s : Hy d.Chart) (b : Budget) {x : Hy d.Vec} (hx : Ev (‖x‖ ≤ 25/64)) :
    AllJetAt b 1 (d.cot s) x := by
  cases d
  · exact SPatch.jet_cot s b hx
  · exact Patch.jet_cot s b hx

lemma jet_half_inv (s : Hy d.Chart) (b : Budget) {x : Hy d.Vec} (hx : Ev (‖x‖ ≤ 25/64)) :
    AllJetAt b 1 (fun y => (d.half s y)⁻¹) x := by
  cases d
  · exact SPatch.jet_half_inv s b hx
  · exact Patch.jet_half_inv s b hx

lemma jac_transition [Period] (s t : d.Chart) {x} (hv : d.valid t (d.pt s x))
    (ht : ‖d.focus t (d.pt s x)‖ ≤ 25/64) :
    (d.cot t (d.focus t (d.pt s x)))ᵀ *
      jac (flat d.dim) (flat d.dim) (fun y => d.focus t (d.pt s y)) x = (d.cot s x)ᵀ := by
  cases d
  · exact SPatch.jac_transition s t hv ht
  · exact Patch.jac_transition s t hv ht

lemma jet_transition [HPeriod] (s t : Hy d.Chart) (b : Budget) {x : Hy d.Vec}
    (hx : Ev (‖x‖ ≤ 25/64)) (hv : Ev (d.valid t (d.pt s x)))
    (ht : Ev (‖d.focus t (d.pt s x)‖ ≤ 25/64)) :
    AllJetAt b 1 (fun y => d.focus t (d.pt s y)) x := by
  cases d
  · exact SPatch.jet_transition s t b hx hv ht
  · exact Patch.jet_transition s t b hx hv ht

lemma continuous_pt (s : d.Chart) : Continuous (d.pt s) := by
  cases d
  · exact (SPatch.cd_pt s).continuous
  · exact (Patch.cd_pt s).continuous

lemma continuousAt_loc (s : d.Chart) {p} (hp : d.valid s p) :
    ContinuousAt (d.loc s) p := by
  cases d
  · exact (SPatch.cdAt_loc s hp).continuousAt
  · exact (Patch.cdAt_loc s hp).continuousAt

lemma continuousAt_focus [Period] (s : d.Chart) {p} (hp : d.valid s p)
    (hx : ‖d.focus s p‖ ≤ 25/64) : ContinuousAt (d.focus s) p := by
  cases d
  · exact (SPatch.cdAt_loc s hp).continuousAt
  · exact (Patch.cdAt_focus s hp hx).continuousAt

lemma contDiffAt_transition [Period] (s t : d.Chart) {x} (hv : d.valid t (d.pt s x))
    (ht : ‖d.focus t (d.pt s x)‖ ≤ 25/64) :
    ContDiffAt ℝ ∞ (fun y => d.focus t (d.pt s y)) x := by
  apply cdAt_flat_iff.mp
  cases d
  · exact (SPatch.cdAt_loc t hv).comp (M := flat 3) (f := SPatch.pt s) x
      (SPatch.cd_pt s x)
  · exact (Patch.cdAt_focus t hv ht).comp (M := flat 4) (f := Patch.pt s) x
      (Patch.cd_pt s x)

lemma per_weight [Period] (s : d.Chart) (g : d.Vec → ℝ) : d.Per (d.weight s g) := by
  cases d
  · trivial
  · exact Patch.per_weight s g

omit [LocalGeoAPI] in
open Classical in
lemma weight_def [Period] (s : d.Chart) (g : d.Vec → ℝ) (p) :
    d.weight s g p = if d.valid s p then g (d.focus s p) else 0 := by
  cases d <;> rfl

lemma continuous_weight [Period] (s : d.Chart) {g : d.Vec → ℝ} (hs : InCube g)
    (hg : Continuous g) : Continuous (d.weight s g) := by
  have k : (0 : ℕ∞ω) ≤ ∞ := bot_le
  cases d
  · exact (SPatch.cm_weight s hs k (contDiff_zero.mpr hg)).continuous
  · exact (Patch.cm_weight s hs k (contDiff_zero.mpr hg)).continuous

lemma contDiff_mesh [Period] : ContDiff ℝ ∞ d.mesh := by
  cases d
  · exact contDiff_spMesh
  · exact RM.contDiff_mesh

lemma mesh_eq_zero [Period] {x} (hx : 1/8 ≤ ‖x‖) : d.mesh x = 0 := by
  cases d
  · exact spMesh_eq_zero hx
  · exact RM.mesh_eq_zero hx

lemma bump_mesh [HPeriod] (b : Budget) : Bump b 1 d.mesh := by
  cases d
  · exact bump_spMesh b
  · exact RM.bump_mesh b

lemma sum_mesh [Period] (p : d.M) :
    ∑ i, d.weight (d.meshChart i) d.mesh p ^ 2 = 1 := by
  cases d
  · exact sum_spMesh p
  · exact RM.sum_mesh p

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.RM.Page
