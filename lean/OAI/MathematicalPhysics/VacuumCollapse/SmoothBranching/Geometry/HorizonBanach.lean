module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Geometry.Sheet.HorizonParameter
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.GeometryHorizonWindow
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.CubeRegularity
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.SatBound
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.RealArith

/-!
# Strict persistence in Banach parameters

A corollary of high finite-dimensional parameter comparison, paying one extra
derivative. Here we also give the underlying testing lemma for an ordinary function f:
to check C^k it suffices that *on infinitesimal affine plots through infinitesimally
near points*, the function tends through k+1 jets at 0 to the constant model.
The proof uses the affine cube criterion.
-/

@[expose] public section

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Geometry

set_option autoImplicit false
noncomputable section

open Ultra Filter Set Metric
open scoped ContDiff Topology FastInstances

section Test

variable {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y] {k : ℕ} {f : X → Y} {x₀ : X}

private lemma plot_bound
    (hp : ∀ (y : Hy X) (A : Hy (V k →L[ℝ] X)), Near (𝓝 x₀) y → Near (𝓝 0) A →
      TendsCAt k uf (fun _ z => f (y + A z)) (fun _ => f x₀) 0) :
    ∃ R : ℝ, 0 < R ∧ ∃ M : ℕ → ℝ,
      ∀ y ∈ ball x₀ R, ∀ A : V k →L[ℝ] X, ‖A‖ < R → ∀ z ∈ ball 0 R,
      ContDiffAt ℝ k (fun v => f (y + A v)) z ∧
      ∀ i ≤ k, ‖iteratedFDeriv ℝ i (fun v => f (y + A v)) z‖ ≤ M i := by
  let M (i : ℕ) := ‖iteratedFDeriv ℝ i (fun _ : V k => f x₀) 0‖ + 1
  have h : ∀ᶠ p : X × (V k →L[ℝ] X) × V k in 𝓝 (x₀,0,0),
      ContDiffAt ℝ k (fun v => f (p.1 + p.2.1 v)) p.2.2 ∧
      ∀ i ≤ k, ‖iteratedFDeriv ℝ i (fun v => f (p.1 + p.2.1 v)) p.2.2‖ ≤ M i := by
    refine eventually_iff_near.mpr fun p hn => ?_
    have ht := hp p.1 p.2.1 hn.tendsto.fst_nhds hn.tendsto.snd_nhds.fst_nhds
    have hi := tendsto_id.prodMk hn.tendsto.snd_nhds.snd_nhds
    refine Ev.and (hi.eventually (ht.eventually_contDiffAt le_rfl (by simp))) ?_
    refine Sheet.ev_nat_le fun i hik => ?_
    exact ((ht.tendsto_jet i (Nat.cast_le.mpr hik)).norm.comp hi).eventually
      (eventually_le_nhds (lt_add_of_pos_right _ zero_lt_one))
  obtain ⟨R,hR,hb⟩ := Metric.eventually_nhds_iff.mp h
  refine ⟨R,hR,M, fun y hy A hA z hz => @hb (y,A,z) ?_⟩
  rw [Prod.dist_eq, Prod.dist_eq]
  exact max_lt hy (max_lt (by simpa only [dist_zero_right]) hz)

private lemma edge_plot {r : ℝ} {b : Box} {v : ℕ → X}
    (hk : 0 < k) (hr : 0 < r) (hd : b.dim ≤ k)
    (hv : ∀ i ∈ b.axes, ‖v i‖ ≤ r * b.len i) :
    ∃ (A : V k →L[ℝ] X) (w : ℕ → V k), ‖A‖ ≤ k*r ∧
      (∀ i, ‖w i‖ = b.len i) ∧ (∀ i ∈ b.axes, A (w i) = v i) := by
  obtain ⟨e⟩ : Nonempty (b.axes ↪ Fin k) := Function.Embedding.nonempty_of_card_le
    (by simpa [Box.dim] using hd)
  let j (i : ℕ) := if h : i ∈ b.axes then e ⟨i,h⟩ else ⟨0,hk⟩
  let P (i : ℕ) : V k →L[ℝ] ℝ := ContinuousLinearMap.proj (j i)
  let L (i : ℕ) := (P i).smulRight ((b.len i)⁻¹ • v i)
  let w (i : ℕ) : V k := Pi.single (j i) (b.len i)
  refine ⟨∑ i ∈ b.axes, L i, w, ?_, ?_, ?_⟩
  · have hL (i) (hi : i ∈ b.axes) : ‖L i‖ ≤ r := by
      have hp : ‖P i‖ ≤ 1 := (P i).opNorm_le_bound zero_le_one
        (fun x => by rw [one_mul]; exact norm_le_pi_norm x _)
      unfold L
      rw [ContinuousLinearMap.norm_smulRight_apply]
      apply (mul_le_of_le_one_left (norm_nonneg _) hp).trans
      rw [norm_smul, Real.norm_of_nonneg (inv_pos.mpr (b.pos i)).le,
        inv_mul_le_iff₀ (b.pos i), mul_comm]
      exact hv i hi
    apply (norm_sum_le_of_le b.axes (n := fun _ => r) hL).trans
    rw [Finset.sum_const, nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hd) hr.le
  · intro i
    exact (Pi.norm_single _).trans (Real.norm_of_nonneg (b.pos i).le)
  · intro i hi
    rw [sum_apply, Finset.sum_eq_single_of_mem i hi]
    · change (Pi.single (j i) (b.len i) : V k) (j i) • (b.len i)⁻¹ • v i = _
      rw [Pi.single_eq_same, smul_inv_smul₀ (b.pos i).ne']
    · intro l hk hne
      have hj : j l ≠ j i := by
        simp only [j, dite_eq_left hk, dite_eq_left hi]
        exact fun h => hne (congrArg Subtype.val (e.injective h))
      change (Pi.single (j i) (b.len i) : V k) (j l) • (b.len l)⁻¹ • v l = _
      rw [Pi.single_apply, ite_eq_right hj, zero_smul]

/-- Regularity tested on affine plots of a fixed finite dimension. -/
lemma contDiffAt_of_small_plots [CompleteSpace Y]
    (hp : ∀ (y : Hy X) (A : Hy (V k →L[ℝ] X)), Near (𝓝 x₀) y → Near (𝓝 0) A →
      TendsCAt k uf (fun _ z => f (y + A z)) (fun _ => f x₀) 0)
    {n : ℕ} (hn : n < k) :
    ContDiffAt ℝ n f x₀ := by
  obtain ⟨R,hR,M,hp'⟩ := plot_bound hp
  obtain ⟨r,hr,hr'⟩ : ∃ r : ℝ, 0 < r ∧ k*r < R := by
    obtain ⟨r,h₁,h₂⟩ := exists_between (div_pos hR (Nat.cast_pos.mpr (by omega : 0 < k)))
    exact ⟨r,h₁, (lt_div_iff₀' (by exact_mod_cast Nat.zero_lt_of_lt hn)).mp h₂⟩
  suffices h : AxBound k (ball x₀ R) r r M f from
    (h.contDiffOn hr hr (Or.inl isOpen_ball) hn).contDiffAt (ball_mem_nhds x₀ hR)
  rintro b hd hm x ⟨y,v,hv,hx⟩ hb
  have hy : y ∈ ball x₀ R := by
    have e : vertex ∅ x = vertex ∅ (affCu y v) := hx.vertex (Finset.empty_subset _)
    have h : vertex ∅ x ∈ ball x₀ R := hb.vertex (Finset.empty_subset _)
    rwa [e, vertex_empty_affCu] at h
  obtain ⟨A,w,hA,hw,hv⟩ := edge_plot (by omega) hr hd hv
  let z : Cu (V k) := affCu 0 w
  let g (t : V k) := f (y + A t)
  have hz : b.Aff 1 z := Box.aff_affCu 0 (by simp only [hw, one_mul, le_refl, implies_true])
  have hmz : b.At (z ∈ ball 0 R) := by
    intro i hi
    change z ∈ ball 0 R
    rw [mem_ball, dist_zero_right]
    unfold z affCu
    rw [zero_add]
    apply lt_of_le_of_lt _ hr'
    apply (norm_sum_le_of_le bits (n := fun _ => r) (fun i hi' =>
      (hw i).le.trans ((b.len_le_mesh (hi hi')).trans hm))).trans
    rw [Finset.sum_const, nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right
      (Nat.cast_le.mpr ((Finset.card_le_card hi).trans hd)) hr.le
  have he : b.At (f x = g z) := by
    intro i hi
    change f x = g z
    have h : x = affCu y v := hx hi
    rw [h]
    unfold z g affCu
    rw [zero_add, map_sum, Finset.sum_congr rfl (fun i hi' => hv i (hi hi'))]
  specialize hp' y hy A (hA.trans_lt hr')
  rw [cdif_congr he]
  simpa only [one_pow, mul_one] using
    hz.cdif_le (f := g) (M := M b.dim) hmz (convex_ball _ _) isOpen_ball.uniqueDiffOn
      (fun t ht => ((hp' t ht).1.of_le (Nat.cast_le.mpr hd)).contDiffWithinAt)
      (fun t ht => by
        rw [iteratedFDerivWithin_of_isOpen _ isOpen_ball ht]
        exact (hp' t ht).2 _ hd)

end Test

namespace Sheet
open Bichar
open scoped Matrix.Norms.Elementwise FastInstances.Elementwise

variable {k : ℕ} {h : Sheet} {P σ : ℝ}

/-! ## Uniform success pointwise in parameters -/

lemma Success.shrink {g : Met} {ε δ : ℝ} (hs : h.Success g k P σ ε)
    (he : δ ≤ ε) (hc : h.Close δ (h.persist g)) :
    h.Success g k P σ δ where
  valid := hs.valid
  close := hc
  unique hv hc' := hs.unique hv (hc'.mono he)
  periodic := hs.periodic
  reg := hs.reg
  strict := hs.strict
  isolates s e hu hi := hs.isolates s e hu fun t ht =>
    ⟨(hi t ht).1, (hi t ht).2.trans he⟩

lemma uniform_success {E : Type*} {l : Filter E} [l.IsCountablyGenerated] {G : Hy (E → Met)}
    (hok : ∀ b : Hy E, Near l b → ∃ δ : ℝ, 0 < δ ∧ Ev (h.Success (G b) k P σ δ))
    (hc : ∀ b : Hy E, Near l b → ∀ δ : ℝ, 0 < δ → Ev (h.Close δ (h.persist (G b)))) :
    ∀ᶠ δ in 𝓝[>] (0:ℝ), ∀ b : Hy E, Near l b → Ev (h.Success (G b) k P σ δ) := by
  let p : Hy (ℝ × E → Prop) := fun v => ∃ ε ≥ v.1, h.Success (G v.2) k P σ ε
  have hp (v : Hy (ℝ × E)) (hv : Near (𝓝 0 ×ˢ l) v) : Ev (p v) := by
    obtain ⟨ε,hε,hs⟩ := hok v.2 hv.tendsto.snd
    filter_upwards [hv.tendsto.fst.eventually (eventually_le_nhds hε), hs] with i he hs
    exact ⟨ε,he,hs⟩
  obtain ⟨s,hs,hh⟩ := exists_set_of_near p hp
  obtain ⟨d,hd,t,ht,hsub⟩ := mem_prod_iff.mp hs
  filter_upwards [eventually_mem_nhdsWithin, eventually_mem_set.mpr (mem_nhdsWithin_of_mem_nhds hd)]
    with δ hδ hd
  intro b hb
  filter_upwards [hh, hb.ev (eventually_mem_set.mpr ht), hc b hb δ hδ] with i hh hb hc
  obtain ⟨_, he, hs⟩ := hh (δ,b) (hsub ⟨hd,hb⟩)
  exact hs.shrink he hc

variable {E Z : Type}
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup Z] [NormedSpace ℝ Z]
  {G : Hy (E → Met)} {G₀ : E → Met} {a : E}

lemma FamilyMatchAt.slice {x : V 4} (hm : FamilyMatchAt k G₀ G (a,x))
    {b : Hy E} (hb : Near (𝓝 a) b) :
    MetricMatchAt k (G₀ a) (G b) x := by
  have ht : TendsCAt (k+3 : ℕ) uf (fun _ y => (b,y)) (fun y => (a,y)) x :=
    (tendsCAt_const hb.tendsto).prodMk tendsCAt_id
  exact ⟨ht.andThen hm.tends, hm.sliced, (tendsto_fst.prodMk ht.tendsto).eventually hm.ev_sliced⟩

lemma FamilyMatchAt.comp {φ₀ : Z → E} {φ : Hy (Z → E)} {z : Z} {x : V 4}
    (hm : FamilyMatchAt k G₀ G (φ₀ z,x))
    (hp : TendsCAt (k+3 : ℕ) uf (fun _ => φ) φ₀ z) :
    FamilyMatchAt k (G₀ ∘ φ₀) (G ∘ φ) (z,x) := by
  have ht : TendsCAt (k+3 : ℕ) uf (fun _ y => (φ y.1,y.2)) (fun y => (φ₀ y.1,y.2)) (z,x) :=
    (tendsCAt_fst.andThen hp).prodMk tendsCAt_snd
  exact ⟨ht.andThen hm.tends, hm.sliced, (tendsto_fst.prodMk ht.tendsto).eventually hm.ev_sliced⟩

/-! ## Fixed metric family -/

structure BaseFamily (F : E → Met) (a : E) (h : Sheet) (k : ℕ) (P σ : ℝ) : Prop where
  order : 2 ≤ k
  sign : |σ| = 1
  valid : h.Valid (F a)
  periodic : h.Periodic (F a) P
  strict : h.Strict (F a) σ (k+3)
  period : ∀ᶠ b in 𝓝 a, Bichar.shift P (F b) = F b
  regular (s x) : rad x = 1 →
    ContDiffAt ℝ (k+3 : ℕ) (fun z => F z.1 z.2) (a, h.pt s x) ∧
    ∀ᶠ z in 𝓝 (a, h.pt s x), Sliced (F z.1 z.2)

namespace BaseFamily
open SmoothBranching.Extensions
variable {F : E → Met} (hf : BaseFamily F a h k P σ)
include hf

lemma self_match (s : ℝ) {x : V 3} (hx : rad x = 1) :
    ∀ᶠ z in 𝓝 (a, h.pt s x), FamilyMatchAt k F F z := by
  obtain ⟨hc,hs⟩ := hf.regular s x hx
  filter_upwards [hc.eventually (by generalize k+3 = n; simp), hs.eventually_nhds]
    with z hc hs
  exact ⟨hc.tendsCAt, hs.self_of_nhds, tendsto_snd.eventually hs⟩

variable [ParameterAPI]

lemma success : ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ b in 𝓝 a, h.Success (F b) k P σ δ := by
  have hm (b : Hy E) (hb : Near (𝓝 a) b) :=
    ParameterAPI.single hf.order hf.sign hf.valid hf.periodic hf.strict
      (hb.ev hf.period) (fun s x hx =>
        ((tendsto_const_nhds.prodMk_nhds tendsto_id).eventually (hf.self_match s hx)).mono
          (fun _ h => h.slice hb))
  have hu := uniform_success (G := F)
    (fun b hb => (hm b hb).1) (fun b hb => (hm b hb).2.2)
  obtain ⟨δ,hδ,h⟩ := (eventually_mem_nhdsWithin.and hu).exists
  exact ⟨δ,hδ,eventually_iff_near.mpr h⟩

/-- Comparison on finite-dimensional plots tending to constant. -/
lemma plot [FiniteDimensional ℝ Z] {φ : Hy (Z → E)} (z₀ : Z)
    (hp : ∀ z : Z, TendsCAt (k+3 : ℕ) uf (fun _ => φ) (fun _ => a) z)
    (s : ℝ) {x : V 3} (hx : rad x = 1) :
    TendsCAt k uf (fun _ v => (h.persist (F (φ v.1))).state v.2)
      (fun v => (h.persist (F a)).state v.2) (z₀,s,x) := by
  have he : ∀ᶠ y in uf ×ˢ 𝓝 z₀, Bichar.shift P (F (@φ y.1 y.2)) = F (@φ y.1 y.2) :=
    (hp z₀).tendsto.eventually hf.period
  have hm (t : ℝ) (y : V 3) (hy : rad y = 1) :
      ∀ᶠ v in 𝓝 (z₀,h.pt t y), FamilyMatchAt k (fun _ => F a) (F ∘ φ) v := by
    filter_upwards [(tendsto_const_nhds.prodMk_nhds continuousAt_snd.tendsto).eventually
      (hf.self_match t hy)] with v hv
    exact hv.comp (φ₀ := fun _ => a) (hp v.1)
  obtain ⟨_,_,_,_,ht⟩ := ParameterAPI.family (G₀ := fun _ => F a) (G := F ∘ φ) (a := z₀)
    hf.order hf.sign hf.valid hf.periodic hf.strict
    (Eventually.of_forall fun _ => hf.periodic.metric) he hm
  exact ht.self_of_nhds s x hx

lemma joint_at {n : ℕ} (hn : n < k) (s : ℝ) {x : V 3} (hx : rad x = 1) :
    ContDiffAt ℝ n (fun v => (h.persist (F v.1)).state v.2) (a,s,x) := by
  apply contDiffAt_of_small_plots _ hn
  intro y A hy hA
  have hp (i : ℕ∞ω) (z : V k) :
      TendsCAt i uf (fun _ z => y + A z) (fun _ => (a,s,x)) z := by
    have ht := (tendsCAt_const (n := i) (x := z) hy.tendsto).add
      ((tendsCAt_const hA.tendsto).clm_apply tendsCAt_id)
    simpa only [zero_apply, add_zero] using ht
  exact (tendsCAt_id.prodMk (hp k 0).snd).andThen
    (hf.plot (φ := fun z => (y + A z).1) 0 (fun z => (hp _ z).fst) s hx)

lemma joint {n : ℕ} (hn : n < k) :
    ∀ᶠ b in 𝓝 a, ∀ s x, rad x = 1 →
      ContDiffAt ℝ n (fun v => (h.persist (F v.1)).state v.2) (b,s,x) := by
  obtain ⟨_,_,he⟩ := hf.success
  refine eventually_iff_near.mpr fun b hb => ev_forall.mpr fun s => ev_forall.mpr fun x =>
    ev_imp.mpr fun hx => ?_
  obtain ⟨s₀,j,hs⟩ := recenter hf.periodic.pos s
  obtain ⟨x₀,hx₀,hx⟩ := near_angle hx
  have ht := hb.tendsto.prodMk_nhds (hs.tendsto.prodMk_nhds hx.tendsto)
  filter_upwards [hb.ev he.eventually_nhds,
    ht.eventually ((hf.joint_at hn s₀ hx₀).eventually (by simp))] with i he hc
  let φ (v : E × ℝ × V 3) := (v.1,v.2.1 + j•P,v.2.2)
  have hp : ContDiffAt ℝ n φ (b,s,x) :=
    contDiffAt_fst.prodMk ((contDiffAt_snd.fst.add contDiffAt_const).prodMk contDiffAt_snd.snd)
  apply (hc.comp (f := φ) _ hp).congr_of_eventuallyEq
  filter_upwards [continuousAt_fst.tendsto.eventually he] with v hv
  have he : Function.Periodic (fun s => (h.persist (F v.1)).state (s,v.2.2)) P :=
    fun s => hv.periodic.state_period s _
  exact (he.zsmul j v.2.1).symm

end BaseFamily

/-- Normed parameter version, one extra input derivative vs `persist_family`. -/
lemma persist_banach [ParameterAPI] {F : E → Met} {n : ℕ}
    (hk : 2 ≤ k) (hn : n < k) (hσ : |σ| = 1)
    (hv : h.Valid (F a)) (hp : h.Periodic (F a) P) (hs : h.Strict (F a) σ (k+3))
    (hper : ∀ᶠ b in 𝓝 a, Bichar.shift P (F b) = F b)
    (hr : ∀ s x, rad x = 1 →
      ContDiffAt ℝ (k+3 : ℕ) (fun z => F z.1 z.2) (a, h.pt s x) ∧
      ∀ᶠ z in 𝓝 (a, h.pt s x), Sliced (F z.1 z.2)) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ b in 𝓝 a, h.Success (F b) k P σ δ ∧
      ∀ s x, rad x = 1 →
        ContDiffAt ℝ n (fun v => (h.persist (F v.1)).state v.2) (b, s, x) := by
  have hf : BaseFamily F a h k P σ := ⟨hk,hσ,hv,hp,hs,hper,hr⟩
  obtain ⟨δ,hd,he⟩ := hf.success
  exact ⟨δ,hd,he.and (hf.joint hn)⟩

end Sheet

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Geometry
