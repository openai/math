module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Future.Avoidance
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Record.Faint

/-!
# Stable and attainable slopes

Minor lemmas on coupling secant tests, to work with attainable output
spaces under stable perturbations.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Record.Slew

set_option autoImplicit false

@[expose] public section
noncomputable section

open scoped Extensions.Matrix

open Set Filter Topology
open scoped ContDiff Matrix Matrix.Norms.Elementwise

open scoped FastInstances FastInstances.Elementwise FastInstances.Normed
sb_fix_matrix

open Future

open SmoothBranching.Extensions

variable {E X Y : Type} [TopologicalSpace E] [AddCommGroup E] [Module ℝ E]
    [TopologicalSpace X] [AddCommGroup X] [Module ℝ X]
    [TopologicalSpace Y] [AddCommGroup Y] [Module ℝ Y]
    {B : Submodule ℝ E} {F : E → X} {p : E} {x y : X}

lemma zero : Attain B F p 0 :=
  fun _ u => ⟨0, B.zero_mem, .of_forall fun _ => by
    rw [smul_zero, add_zero, sub_self, smul_zero]
    exact mem_of_mem_nhds u⟩

lemma mono (h : Attain B F p x) {A} (s : B ≤ A) : Attain A F p x :=
  fun U u => let ⟨w, b, e⟩ := h U u; ⟨w, s b, e⟩

lemma smul [ContinuousSMul ℝ X] (h : Attain B F p x) (a : ℝ) :
    Attain B F p (a • x) := by
  obtain rfl | a0 := eq_or_ne a 0
  · rw [zero_smul]; exact zero
  intro U u
  obtain ⟨w, b, e⟩ := h _ ((continuous_const.smul continuous_id).continuousAt u)
  refine ⟨a • w, B.smul_mem a b, ?_⟩
  have t : Tendsto (fun z => z * a) (𝓝[≠] 0) (𝓝[≠] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, eventually_mem_nhdsWithin.mono fun _ z => mul_ne_zero z a0⟩
    simpa using (tendsto_id.mono_left (show 𝓝[≠] (0 : ℝ) ≤ _ from nhdsWithin_le_nhds)).mul_const a
  filter_upwards [(tendsto_fst.prodMk (t.comp tendsto_snd)).eventually e] with z ez
  rw [smul_smul]
  change a • ((z.2 * a)⁻¹ • _) ∈ U at ez
  rwa [smul_smul, mul_inv_rev, mul_inv_cancel_left₀ a0] at ez

variable [IsTopologicalAddGroup E] [ContinuousSMul ℝ E]

lemma shifted (p w : E) :
    Tendsto (fun z => z.1 + z.2 • w) (𝓝 p ×ˢ 𝓝[≠] (0 : ℝ)) (𝓝 p) := by
  have t : Tendsto Prod.snd (𝓝 p ×ˢ 𝓝[≠] (0 : ℝ)) (𝓝 0) :=
    tendsto_snd.mono_right nhdsWithin_le_nhds
  simpa using tendsto_fst.add (t.smul_const w)

lemma add [ContinuousAdd X] (h : Attain B F p x) (g : Attain B F p y) :
    Attain B F p (x+y) := by
  intro U u
  obtain ⟨V, v, W, w, s⟩ := mem_prod_iff.mp ((tendsto_fst.add tendsto_snd) u)
  obtain ⟨a, ha, e⟩ := h V v
  obtain ⟨b, hb, f⟩ := g W w
  refine ⟨b+a, B.add_mem hb ha, ?_⟩
  filter_upwards [((shifted p b).prodMk tendsto_snd).eventually e, f] with z ez fz
  rw [smul_add, ← add_assoc,
    ← sub_add_sub_cancel _ (F (z.1 + z.2 • b)) (F z.1), smul_add]
  exact @s (_, _) ⟨ez, fz⟩

def space [ContinuousAdd X] [ContinuousSMul ℝ X] (B : Submodule ℝ E)
    (F : E → X) (p : E) : Submodule ℝ X where
  carrier := {v | Attain B F p v}
  add_mem' := add
  zero_mem' := zero
  smul_mem' a _ h := smul h a

lemma mem_space [ContinuousAdd X] [ContinuousSMul ℝ X] :
    x ∈ space B F p ↔ Attain B F p x := Iff.rfl

lemma congr_attain (h : Attain B F p x) {G : E → X} (eq : G =ᶠ[𝓝 p] F) :
    Attain B G p x := by
  intro U u
  obtain ⟨w, b, e⟩ := h U u
  refine ⟨w, b, ?_⟩
  filter_upwards [e, tendsto_fst.eventually eq, (shifted p w).eventually eq] with z ez a d
  rwa [a, d]

lemma in_closed (h : Attain B F p x) {S : Submodule ℝ X} (s : IsClosed (S : Set X))
    (m : ∀ᶠ z in 𝓝 p, F z ∈ S) : x ∈ S := by
  by_contra c
  obtain ⟨w, _, e⟩ := h _ (s.isOpen_compl.mem_nhds c)
  obtain ⟨_, k, a, b⟩ := (e.and (((shifted p w).eventually m).and
    (tendsto_fst.eventually m))).exists
  exact k (S.smul_mem _ (S.sub_mem a b))

omit [IsTopologicalAddGroup E] [ContinuousSMul ℝ E] in
lemma sub_attain (h : Attain B F p x) {G : E → X} (eq : ∀ w ∈ B, ∀ z, G (z+w) = G z) :
    Attain B (F-G) p x := by
  intro U u
  obtain ⟨w, b, e⟩ := h U u
  refine ⟨w, b, ?_⟩
  filter_upwards [e] with z ez
  rwa [Pi.sub_apply, Pi.sub_apply, eq _ (B.smul_mem z.2 b), sub_sub_sub_cancel_right]

lemma post (h : Attain B F p x) (c : ContinuousAt F p)
    {G : X → Y} {y : Y} (g : Moves G (F p) x y) :
    Attain B (G ∘ F) p y := by
  let ι := {V : Set X // V ∈ 𝓝 x}
  have ne : Nonempty ι := ⟨⟨_, univ_mem⟩⟩
  have : IsCodirectedOrder ι := by
    constructor
    intro a b
    exact ⟨⟨_, inter_mem a.prop b.prop⟩, inter_subset_left, inter_subset_right⟩
  choose w b e using fun V : ι => h V V.prop
  let l : Filter (ι × E × ℝ) := atBot.curry (𝓝 p ×ˢ 𝓝[≠] 0)
  let u := fun z : ι × E × ℝ => z.2.1
  let t := fun z : ι × E × ℝ => z.2.2
  let v := fun z => u z + t z • w z.1
  have tu : Tendsto u l (𝓝 p) := tendsto_fst.comp inner_tendsto
  have tt : Tendsto t l (𝓝[≠] 0) := tendsto_snd.comp inner_tendsto
  have tv : Tendsto v l (𝓝 p) := fun _ m =>
    eventually_curry_iff.mpr (.of_forall fun V => shifted p (w V) m)
  have ts : Tendsto (fun z => (t z)⁻¹ • (F (v z) - F (u z))) l (𝓝 x) := by
    intro W m
    refine eventually_curry_iff.mpr ?_
    filter_upwards [eventually_le_atBot (⟨W, m⟩ : ι)] with V s
    exact (e V).mono fun _ hv => s hv
  have r := g.sec (c.tendsto.comp tu) (c.tendsto.comp tv)
    (tt.mono_right nhdsWithin_le_nhds) (tt.eventually self_mem_nhdsWithin) ts
  intro U m
  obtain ⟨V, d⟩ := (eventually_curry_iff.mp (r m)).exists
  exact ⟨w V, b V, d⟩

omit [IsTopologicalAddGroup E] [ContinuousSMul ℝ E] in
lemma congr_stable (h : StableAt F p) {G : E → X} (eq : G =ᶠ[𝓝 p] F) :
    StableAt G p where
  continuousAt := h.continuousAt.congr eq.symm
  sec hu hv ht n s := by
    refine (h.sec hu hv ht n s).congr' ?_
    filter_upwards [hu.eventually eq, hv.eventually eq] with _ a b
    rw [a, b]

variable {A D : Type} [NormedAddCommGroup A] [NormedSpace ℝ A]
    [NormedAddCommGroup D] [NormedSpace ℝ D] [CompleteSpace D]
    {g : A → D} {a : A}

lemma smooth (c : ContDiffAt ℝ 1 g a) (d : A) : Moves g a d (fderiv ℝ g a d) where
  continuousAt := c.continuousAt
  sec {ι l u v t} hu hv _ _ s := by
    have r := (tendsCAt_const (x := (0 : ℝ)) (n := 0) hu).smul_sub_post
      (c := fun i => (t i)⁻¹) (tendsCAt_const hv) (tendsCAt_const s)
      c.tendsCAt (by simp) (by simp)
    exact r.tendsto.comp (tendsto_id.prodMk tendsto_const_nhds)

lemma stable (c : ContDiffAt ℝ 1 g a) : StableAt g a := by
  simpa only [map_zero] using smooth c 0

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Record.Slew
