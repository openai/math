module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Coord.ManConformalBridge
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.NP.Alt.ModelCore
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.NewsGeometryDivision
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.NP.ModelCottonDivision

/-!
# Regular conformal equations at past infinity

CLK NF2 (CE). For any valid past collar, not just our constructions,
throughout an open neighborhood of the boundary including vertex:

* there are smooth fields s and W;
* the conformal equations hold up to the boundary, on the closed physical side.

After smooth Weyl division, this follows by continuity.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching

set_option autoImplicit false

noncomputable section
open scoped VacuumCollapse.Extensions.Matrix

open Set Filter Topology NP Coord
open scoped ContDiff Matrix Matrix.Norms.Elementwise

@[expose] public section

/-- Regular conformal equations. `MaxwellAt` includes algebraic Weyl
conditions and zero divergence. All Weyl indices lowered. -/
structure News.CEAt (g : V 4 → Mat 4 4) (Ω s : V 4 → ℝ) (W : V 4 → T4 4) (x : V 4) :
    Prop extends Alt.MaxwellAt g W x where
  hessian_eq : hessian g Ω x = s x • g x - Ω x • schouten g x
  ds (k) : pd k s x = -∑ i, schouten g x i k * gradUp g Ω x i
  norm_eq : fderiv ℝ Ω x (gradUp g Ω x) = 2 * s x * Ω x
  weyl_eq : Coord.weyl g x = Ω x • W x
  cotton_eq (j k l) : cotton g x j k l = ∑ i, W x i j k l * gradUp g Ω x i

def News.Collar.CE (X : News.Collar) : Prop :=
  ∃ (U : Set (V 4)), IsOpen U ∧ scri ⊆ U ∧ U ⊆ X.U ∧
    ∃ s W, ContDiffOn ℝ ∞ s U ∧ ContDiffOn ℝ ∞ W U ∧
      ∀ x ∈ U ∩ cone, CEAt X.g X.Ω s W x

class NewsCEAPI : Prop where
  equations {f : News} {X : News.Collar} (h : X.Valid f) : X.CE

end

open scoped FastInstances FastInstances.Elementwise FastInstances.Normed

sb_fix_matrix

namespace News.CEAt
open SmoothBranching.Extensions
open NP.Alt.Cotton
variable {g : V 4 → Mat 4 4} {Ω s : V 4 → ℝ} {W : V 4 → T4 4} {x : V 4}

lemma physical [CurvatureAPI] [BianchiAPI] (hw : ContDiffAt ℝ ∞ W x)
    (h : ∀ᶠ y in 𝓝 x, RegVac g Ω y ∧ Ω y ≠ 0 ∧ Coord.weyl g y = Ω y • W y) :
    CEAt g Ω (scaleS g Ω) W x := by
  have a := RegVac.einScale (by decide) (h.mono fun _ hh => hh.1)
  have w : W =ᶠ[𝓝 x] fun y => (Ω y)⁻¹ • Coord.weyl g y := by
    filter_upwards [h] with y hy
    rw [hy.2.2, inv_smul_smul₀ hy.2.1]
  obtain ⟨v, n, e⟩ := h.self_of_nhds
  exact ⟨einstein_maxwell a hw w n, a.eq.self_of_nhds, a.ds, v.norm (by decide) n, e,
    a.cotton_divided n w.self_of_nhds⟩

lemma limit (m : IsMetricAt ∞ g x) (u : ContDiffAt ℝ ∞ Ω x) (v : ContDiffAt ℝ ∞ s x)
    (w : ContDiffAt ℝ ∞ W x) (f : ∃ᶠ y in 𝓝 x, CEAt g Ω s W y) : CEAt g Ω s W x := by
  have pass {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
      {p q : V 4 → E} (a : ContDiffAt ℝ ∞ p x) (b : ContDiffAt ℝ ∞ q x)
      (e : ∀ y, CEAt g Ω s W y → p y = q y) : p x = q x :=
    tendsto_nhds_unique_of_frequently_eq a.continuousAt b.continuousAt (f.mono e)
  have P := m.schouten_contDiffAt (s := ∞) le_rfl
  have N := m.gradUp_contDiffAt u
  have n := contDiffAt_pi.mp N
  refine ⟨limit_maxwell m w (f.mono fun _ h => h.toMaxwellAt), ?_, ?_, ?_, ?_, ?_⟩
  · exact pass (m.hessian_contDiffAt u) ((v.smul m.contDiffAt).sub (u.smul P))
      (fun _ h => h.hessian_eq)
  · intro k
    have a : ContDiffAt ℝ ∞ (fun y => -∑ i, schouten g y i k * gradUp g Ω y i) x :=
      .neg (.sum fun i _ => (P.matrix_elem i k).mul (n i))
    exact pass (v.pd k le_rfl) a (fun _ h => h.ds k)
  · exact pass ((u.fderiv_right le_rfl).clm_apply N) ((contDiffAt_const.mul v).mul u)
      (fun _ h => h.norm_eq)
  · exact pass (m.weyl_contDiffAt le_rfl) (u.smul w) (fun _ h => h.weyl_eq)
  · intro j k l
    have a : ContDiffAt ℝ ∞ (fun y => ∑ i, W y i j k l * gradUp g Ω y i) x :=
      .sum fun i _ => (w.t4 i j k l).mul (n i)
    exact pass ((m.cotton_contDiffAt le_rfl).t3 j k l) a (fun _ h => h.cotton_eq ..)

end News.CEAt

-- Open cone points are dense.

lemma cone_freq {x : V 4} (hx : x ∈ cone) :
    ∃ᶠ y in 𝓝 x, rad (sp y) < y 0 := by
  have t : Tendsto (fun t => tx t (sp x)) (𝓝[>] (x 0)) (𝓝 x) := by
    rw [show 𝓝 x = 𝓝 (tx (x 0) (sp x)) by rw [tx_sp]]
    exact (hasDerivAt_tx_left' ..).continuousAt.continuousWithinAt
  refine t.frequently ?_
  exact (eventually_mem_nhdsWithin.mono fun y hy => by
    simp; exact lt_of_le_of_lt hx hy).frequently

public theorem makeNewsCEAPI [CurvatureAPI] [BianchiAPI] : NewsCEAPI where
  equations {f X} h := by
    obtain ⟨U, o, sub, dom, W, cw, e⟩ := h.divided_weyl
    let S := U ∩ {x | x 0 < topTime}
    have os : IsOpen S := o.inter (isOpen_lt (continuous_apply 0) continuous_const)
    have us : S ⊆ X.U := inter_subset_left.trans dom
    have m x (hx : x ∈ S) : IsMetricAt ∞ X.g x :=
      ⟨h.cdG.contDiffAt (h.isOpen.mem_nhds (us hx)),
       (os.eventually_mem hx).mono fun _ hy => (h.sliced _ (us hy)).isSymm,
       (h.sliced _ (us hx)).det_ne⟩
    have u x hx := h.cdΩ.contDiffAt (x := x) (h.isOpen.mem_nhds (us hx))
    have s x hx := cd_scaleS (m x hx) (u x hx) (m := ∞) le_rfl
    have w x (hx : x ∈ S) := cw.contDiffAt (o.mem_nhds hx.1)
    refine ⟨S, os, fun _ hx => ⟨sub hx, hx.2⟩, us, scaleS X.g X.Ω, W,
      fun _ hx => (s _ hx).contDiffWithinAt, cw.mono inter_subset_left, ?_⟩
    rintro x ⟨hx, hc⟩
    refine News.CEAt.limit (m _ hx) (u _ hx) (s _ hx) (w _ hx) ?_
    apply ((cone_freq hc).and_eventually (os.eventually_mem hx)).mono
    rintro y ⟨hc, hy⟩
    refine News.CEAt.physical (w _ hy) ?_
    filter_upwards [os.eventually_mem hy, (isOpen_lt (continuous_rad.comp continuous_sp)
      (continuous_apply 0)).eventually_mem hc] with z hz hc
    have b : z ∈ X.body := ⟨us hz, hc, hz.2⟩
    have n := (h.positive _ b).ne'
    exact ⟨⟨m z hz, (h.sliced _ b.1).toLorentz, u z hz, subset_closure n,
      fun _ => h.vacuum _ b⟩, n, e z ⟨hz.1, hc.le⟩⟩

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.makeNewsCEAPI

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching
