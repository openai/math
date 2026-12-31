module

public import OAI.AlgebraicGeometry.Langlands.Betti.Jac
public import OAI.AlgebraicGeometry.Langlands.Betti.PartitionForm

/-!
A positive reference form on any complex manifold, and continuous density ratios.
-/

@[expose] public section
noncomputable section
namespace OAI.AlgebraicGeometry.Langlands.Betti

open Filter Topology Set
open scoped ComplexOrder

namespace Form
variable {X : Type} [TopologicalSpace X] [PlotSpace X] {n : ℕ}

/-- Read the top coefficient on patch. Integrate against real Lebesgue
for 2^(-n) times conventional top-form integral. -/
def read (a : Form X) (e : Patch X n) (z : V n) : ℂ :=
  Blade.top (a.ev e z)

lemma read_cont (a : Form X) (e : Patch X n) {z} (hz : z ∈ e.source) :
    ContinuousAt (a.read e) z :=
  Blade.top.continuous_of_finiteDimensional.continuousAt.comp
    (a.cd (e.plot hz)).continuousAt

lemma read_change (a : Form X) {e d : Patch X n} {z} (hz : z ∈ e.source)
    (hx : e z ∈ d.target) :
    a.read e z = ((fderiv ℝ (d.symm ∘ e) z).det : ℂ) * a.read d (d.symm (e z)) :=
  a.top_patch (e.plot hz) hx

variable [Nice X]

lemma patch_partition (n : ℕ) [PureDim X n] :
    ∃ f : Patch X n → X → ℝ, IsPartition f ∧ ∀ e, tsupport (f e) ⊆ e.target :=
  psmooth_partition _ (fun e => e.open_target) (eq_univ_of_forall fun x =>
    mem_iUnion.mpr (PureDim.patch (n := n) x))

lemma exists_pos (n : ℕ) [PureDim X n] :
    ∃ a : Form X, ∀ e : Patch X n, ∀ z ∈ e.source, 0 < a.read e z := by
  obtain ⟨f,hf,h⟩ := patch_partition (X := X) n
  let a (e : Patch X n) := Raw.pull e.symm (Raw.chart fun _ => Blade.volumeBlade n)
  have ha e x (hx : x ∈ tsupport (f e)) : (a e).Regular x :=
    (Raw.regular_chart contDiffAt_const).pull (e.holoAt_symm (h e hx))
  refine ⟨hf.blend a ha, fun e z hz => ?_⟩
  have hs := hf.finite.point_finite (e z)
  rw [read, hf.ev_blend_sum _ _ (e.plot hz) hs.toFinset
    (fun _ hn => hs.mem_toFinset.mpr (subset_closure hn)), map_sum]
  have hp i (hi : i ∈ hs.toFinset) : 0 < Blade.top (a i n e z) := by
    change 0 < Blade.top (Blade.pull (fderiv ℝ (i.symm ∘ e) z) (Blade.volumeBlade n))
    rw [Blade.top_pull, Blade.top_volumeBlade, mul_one]
    have hiso : IsoAt (i.symm ∘ e) z :=
      (i.flip.isoAt (h i (hs.mem_toFinset.mp hi))).comp (e.isoAt hz)
    exact_mod_cast hiso.jac_pos
  simp only [map_smul, smul_eq_mul]
  apply Finset.sum_pos'
  · exact fun i hi => mul_nonneg (by exact_mod_cast hf.nonneg i (e z)) (hp i hi).le
  obtain ⟨i,hi,hfi⟩ : ∃ i ∈ hs.toFinset, 0 < f i (e z) := by
    by_contra! hn
    have hle := Finset.sum_nonpos hn
    rw [hf.sum_eq (e z) (fun _ => hs.mem_toFinset.mpr)] at hle
    exact zero_lt_one.not_ge hle
  exact ⟨i,hi,mul_pos (by exact_mod_cast hfi) (hp i hi)⟩

def reference (X : Type) [TopologicalSpace X] [PlotSpace X] [Nice X]
    (n : ℕ) [PureDim X n] : Form X :=
  (exists_pos (X := X) n).choose

variable [PureDim X n]

lemma reference_pos (e : Patch X n) {z} (hz : z ∈ e.source) :
    0 < (reference X n).read e z :=
  (exists_pos (X := X) n).choose_spec e z hz

def weight (e : Patch X n) (z : V n) : ℝ := ‖(reference X n).read e z‖

lemma weight_pos {e : Patch X n} {z} (hz : z ∈ e.source) : 0 < weight e z :=
  norm_pos_iff.mpr (reference_pos e hz).ne'

lemma weight_cont {e : Patch X n} {z} (hz : z ∈ e.source) :
    ContinuousAt (weight e) z :=
  (read_cont _ _ hz).norm

lemma weight_cast {e : Patch X n} {z} (hz : z ∈ e.source) :
    (weight e z : ℂ) = (reference X n).read e z :=
  Complex.norm_of_nonneg' (reference_pos e hz).le

lemma weight_change {e d : Patch X n} {z} (hz : z ∈ e.source) (hx : e z ∈ d.target) :
    weight e z = (fderiv ℝ (d.symm ∘ e) z).det * weight d (d.symm (e z)) := by
  apply Complex.ofReal_injective
  rw [Complex.ofReal_mul, weight_cast hz, weight_cast (d.map_target hx), read_change _ hz hx]

variable (n) in
/-- Density relative to the reference. -/
def ratio : Form X →ₗ[ℂ] X → ℂ where
  toFun a x :=
    let d := (PureDim.patch (n := n) x).choose
    a.read d (d.symm x) / weight d (d.symm x)
  map_add' _ _ := by funext; simp [read, add_div]
  map_smul' _ _ := by funext; simp [read, mul_div_assoc]

lemma ratio_patch (a : Form X) {e : Patch X n} {z} (hz : z ∈ e.source) :
    ratio n a (e z) = a.read e z / weight e z := by
  let d := (PureDim.patch (n := n) (e z)).choose
  have hx : e z ∈ d.target := (PureDim.patch (n := n) (e z)).choose_spec
  have hi : IsoAt (d.symm ∘ e) z := (d.flip.isoAt hx).comp (e.isoAt hz)
  rw [a.read_change hz hx, weight_change hz hx, Complex.ofReal_mul,
    mul_div_mul_left _ _ (Complex.ofReal_ne_zero.mpr hi.jac_pos.ne')]
  rfl

lemma weight_mul_ratio (a : Form X) {e : Patch X n} {z} (hz : z ∈ e.source) :
    (weight e z : ℂ) * ratio n a (e z) = a.read e z := by
  rw [ratio_patch _ hz, mul_div_cancel₀ _ (Complex.ofReal_ne_zero.mpr (weight_pos hz).ne')]

variable (n)

lemma ratio_cont (a : Form X) : Continuous (ratio n a) := by
  refine continuous_iff_continuousAt.mpr fun x => ?_
  obtain ⟨e,hx⟩ := PureDim.patch (n := n) x
  have hz := e.map_target hx
  apply ContinuousAt.congr (((read_cont a e hz).div
    (Complex.continuous_ofReal.continuousAt.comp (weight_cont hz))
    (Complex.ofReal_ne_zero.mpr (weight_pos hz).ne')).comp (e.holoAt_symm hx).continuousAt)
  filter_upwards [e.open_target.mem_nhds hx] with y hy
  exact (by simpa [e.right_inv hy] using (a.ratio_patch (e.map_target hy)).symm)

lemma ratio_cc (a : Form X) (x) :
    ratio n (cc a) x = (starRingEnd ℂ) (ratio n a x) := by
  obtain ⟨e,z,hz,rfl⟩ := PureDim.param n x
  simp [ratio_patch _ hz, read, Blade.top_cc]

lemma ratio_zero_off {a : Form X} {x} (hx : x ∉ a.supp) : ratio n a x = 0 := by
  obtain ⟨e,z,hz,rfl⟩ := PureDim.param n x
  rw [ratio_patch _ hz, read, ev_zero_off (e.plot hz) hx, map_zero, zero_div]

lemma ratio_support (a : Form X) : Function.support (ratio n a) ⊆ a.supp :=
  fun _ hn => by_contra fun hx => hn (ratio_zero_off n hx)

lemma Compactly.ratio {a : Form X} (ha : a.Compactly) :
    HasCompactSupport (Form.ratio n a) :=
  ha.of_isClosed_subset (isClosed_tsupport _) (closure_minimal (ratio_support n a) a.closed_supp)

lemma ratio_congr {a b : Form X}
    (h : ∀ e : Patch X n, ∀ z ∈ e.source, a.read e z = b.read e z) :
    ratio n a = ratio n b := by
  funext x
  obtain ⟨e,z,hz,rfl⟩ := PureDim.param n x
  rw [ratio_patch a hz, ratio_patch b hz, h e z hz]

end Form
end OAI.AlgebraicGeometry.Langlands.Betti
