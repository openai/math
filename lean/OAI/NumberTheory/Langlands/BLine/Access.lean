module

public import OAI.NumberTheory.Langlands.BLine.HarmBasic
public import OAI.NumberTheory.Langlands.BLine.Box.Test
public import OAI.NumberTheory.Langlands.Mean.Mass
import OAI.NumberTheory.Langlands.BLine.PSH
import OAI.NumberTheory.Langlands.MeanLimit

/-!
# Simultaneous upper-limit filter

A canonical filter of classical points approaching a given tree point,
along which every WPSH germ converges to its upper extension.
-/

noncomputable section
namespace OAI.NumberTheory.Langlands.BLine

open Filter Topology

variable {K : Type*} [NontriviallyNormedField K] [IsUltrametricDist K]
  [IsAlgClosed K] [CompleteSpace K]

private def Has (x : BLine K) (S : Set K) : Prop :=
  ∃ (f : K → ℝ), WPSHAt x f ∧ ∃ c < extend f x,
    ∀ᶠ z in x.cn, c < f z → z ∈ S

variable {x : BLine K}

omit [CompleteSpace K] in
private theorem has_of_mem {S : Set K} (h : S ∈ x.cn) : Has x S :=
  ⟨_, wpshAt_const 1, 0, by rw [extend_const]; exact zero_lt_one,
    Eventually.mono h (fun _ hz _ => hz)⟩

private theorem has_inter {S T : Set K} (hs : Has x S) (ht : Has x T) :
    Has x (S ∩ T) := by
  obtain ⟨f, hf, a, ha, hs⟩ := hs
  obtain ⟨g, hg, b, hb, ht⟩ := ht
  obtain ⟨c, hc, hc'⟩ := exists_between (max_lt
    (add_lt_add_left ha (extend g x)) (add_lt_add_right hb (extend f x)))
  refine ⟨_, hf.add hg, c, (hf.extend_add hg).symm ▸ hc', ?_⟩
  obtain ⟨hc₁, hc₂⟩ := max_lt_iff.mp hc
  filter_upwards [hg.boundedAt.eventually_lt (lt_sub_iff_add_lt'.mpr hc₁),
    hf.boundedAt.eventually_lt (lt_sub_iff_add_lt.mpr hc₂), hs, ht] with z h₁ h₂ hs ht hz
  exact ⟨hs (lt_of_add_lt_add_right ((lt_sub_iff_add_lt'.mp h₁).trans hz)),
    ht (lt_of_add_lt_add_left ((lt_sub_iff_add_lt.mp h₂).trans hz))⟩

public def access (x : BLine K) : Filter K where
  sets := {S | Has x S}
  univ_sets := has_of_mem univ_mem
  sets_of_superset := by
    rintro _ _ ⟨f, hf, c, hc, h⟩ hs
    exact ⟨f, hf, c, hc, h.mono fun _ hz he => hs (hz he)⟩
  inter_sets := has_inter

public section

theorem access_le (x : BLine K) : x.access ≤ x.cn :=
  fun _ h => has_of_mem h

theorem eventually_access {P : K → Prop} :
    (∀ᶠ z in x.access, P z) ↔ ∃ f, WPSHAt x f ∧ ∃ c < extend f x,
      ∀ᶠ z in x.cn, c < f z → P z := Iff.rfl

instance access_neBot (x : BLine K) : x.access.NeBot := by
  rw [Filter.neBot_iff]
  rw [Ne, ← empty_mem_iff_bot]
  rintro ⟨f, hf, c, hc, h⟩
  exact (hf.boundedAt.frequently_lt hc) h

theorem tendsto_pt_access (x : BLine K) : Tendsto pt x.access (𝓝 x) :=
  (tendsto_pt_cn x).mono_left x.access_le

theorem WPSHAt.tendsto_access {f : K → ℝ} (hf : WPSHAt x f) :
    Tendsto f x.access (𝓝 (extend f x)) :=
  tendsto_order.2 ⟨fun a ha => eventually_access.mpr ⟨f, hf, a, ha, Eventually.of_forall fun _ => id⟩,
    fun _ ha => x.access_le (hf.boundedAt.eventually_lt ha)⟩

/-- It suffices to test the **global** bound property, thanks to
being allowed to modify a WPSH germ off any neighborhood. -/
theorem frequently_access {P : K → Prop}
    (h : ∀ f, WPSHAt x f → ∀ c, (∀ z, P z → f z ≤ c) → extend f x ≤ c) :
    ∃ᶠ z in x.access, P z := by
  classical
  intro hn
  obtain ⟨f, hf, c, hc, he⟩ := eventually_access.mp hn
  let g z := if P z ∧ c < f z then c else f z
  have eq : f =ᶠ[x.cn] g := he.mono (by
    intro z hz
    dsimp +zetaDelta
    exact (ite_eq_right (fun h => hz h.2 h.1)).symm)
  refine hc.not_ge ((show extend f x = extend g x by exact limsup_congr eq).trans_le
    (h g (hf.congr eq) c (fun z hz => ?_)))
  by_cases ht : c < f z
  · exact le_of_eq (ite_eq_left (And.intro hz ht))
  · simpa [g, ht] using le_of_not_gt ht

theorem Disk.frequently_access (d : Disk K) :
    ∃ᶠ z in d.g.access, pt z ∈ d.opened :=
  BLine.frequently_access fun _ hf _ h => hf.extend_le_of_opened h

theorem Box.frequently_access (b : Box K) (hx : x ∈ b.set) :
    ∃ᶠ z in x.access, pt z ∈ b.set :=
  BLine.frequently_access fun _ hf _ h =>
    (hf.extend_mono_of_box (wpshAt_const _) hx h).trans_eq (extend_const ..)

end
end OAI.NumberTheory.Langlands.BLine
end

/-! Single Jensen tests accessing all upper limits at the boundary. -/

namespace OAI.NumberTheory.Langlands.BLine

open Filter Topology

variable {K : Type*} [NontriviallyNormedField K] [IsUltrametricDist K]
  [IsAlgClosed K]

namespace Box

omit [IsAlgClosed K] in
public theorem Test.harm_mem {b : Box K} (T : b.Test)
    {f : K → ℝ} (hf : HarmOn b.set f) :
    (fun z : b.Sample => f z) ∈ T.h :=
  (T.mem_h _).mpr ⟨f, hf, rfl⟩

omit [IsAlgClosed K] in
public theorem hasBound {b : Box K} {f : K → ℝ}
    (hf : ∀ x ∈ b.set, ∃ C : ℝ, ∀ᶠ z in x.cn, |f z| ≤ C) :
    HasBound (fun z : b.Sample => f z) := by
  obtain ⟨C, hC⟩ := exists_bound_of_compact b.isCompact hf
  apply HasBound.of_abs_le (C := C)
  intro z
  have hz := hC _ z.prop
  rw [cn_pt] at hz
  exact hz.self_of_nhds

variable {b : Box K}

omit [IsAlgClosed K] in
public theorem wpsh_hasBound {f : K → ℝ} (hf : WPSHOn b.set f) :
    HasBound (fun z : b.Sample => f z) :=
  hasBound (fun x hx => (hf x hx).boundedAt)

public theorem mk_test (z : b.Sample) (μ : Mean b.Sample)
    (h : ∀ f : K → ℝ, WPSHOn b.set f → f z ≤ μ (fun y => f y)) :
    ∃ T : b.Test, T.center = z ∧ T.source = μ := by
  let H : Submodule ℝ (b.Sample → ℝ) := {
    carrier := {f | ∃ g, HarmOn b.set g ∧ f = fun y : b.Sample => g y}
    add_mem' := by
      rintro _ _ ⟨_, hf, rfl⟩ ⟨_, hg, rfl⟩
      exact ⟨_, hf.add hg, rfl⟩
    smul_mem' := by
      rintro c _ ⟨_, hf, rfl⟩
      exact ⟨_, hf.const_mul c, rfl⟩
    zero_mem' := ⟨_, harmOn_const 0, rfl⟩
  }
  refine ⟨{
    center := z
    source := μ
    h := H
    const_mem c := ⟨_, harmOn_const c, rfl⟩
    bounded := ?_
    harmonic := ?_
    mem_h _ := Iff.rfl
    good := fun hf => h _ hf
  }, rfl, rfl⟩
  · rintro _ ⟨_, hf, rfl⟩
    exact wpsh_hasBound hf.wpshOn
  · rintro _ ⟨f, hf, rfl⟩
    apply le_antisymm _ (h _ hf.wpshOn)
    rw [← neg_le_neg_iff, ← μ.neg]
    exact h _ hf.neg.wpshOn

variable [CompleteSpace K]

/-- Test centered at z, supported on collars of b.bd; in fact its AE filter
is supported on every property accessed at all boundary points. -/
public theorem exists_test (z : b.Sample) :
    ∃ T : b.Test, T.center = z ∧
      ∀ P : K → Prop, (∀ x ∈ b.bd, ∀ᶠ y in x.access, P y) →
        ∀ᶠ y in T.source.ae, P (y : b.Sample).val := by
  have h : ∀ x : BLine K, ∃ μ : Mean b.Sample, x ∈ b.bd →
      Tendsto Subtype.val μ.ae x.access ∧
      ∀ f : K → ℝ, WPSHOn b.set f → μ (fun y => f y) = extend f x := by
    intro x
    by_cases hx : x ∈ b.bd
    · have : (comap (Subtype.val : b.Sample → K) x.access).NeBot := by
        rw [comap_neBot_iff_frequently]
        exact (b.frequently_access (b.bd_subset hx)).mono fun y hy => ⟨⟨y, hy⟩, rfl⟩
      let u : Ultrafilter b.Sample := Ultrafilter.of (comap Subtype.val x.access)
      have hu : Tendsto Subtype.val (u : Filter b.Sample) x.access := tendsto_iff_comap.mpr (Ultrafilter.of_le _)
      refine ⟨Mean.ultra u, fun _ => ⟨by simpa, fun f hf => ?_⟩⟩
      exact tendsto_nhds_unique (Mean.tendsto_ultra u (wpsh_hasBound hf))
        ((hf x (b.bd_subset hx)).tendsto_access.comp hu)
    · exact ⟨Mean.dirac z, fun he => (hx he).elim⟩
  choose μ hμ using h
  let m := Mean.finset b.bd (b.weight (pt z.val))
    (fun x _ => b.weight_nonneg z.prop x) (b.sum_weight z.prop)
  let M := m.bind μ
  have hm (f : K → ℝ) (hf : WPSHOn b.set f) : f z ≤ M (fun y => f y) := by
    rw [← (hf _ z.prop).extend_pt]
    apply (hf.extend_le_sum z.prop).trans_eq
    unfold M m
    rw [Mean.bind_apply, Mean.finset_apply]
    exact Finset.sum_congr rfl fun x hx => congrArg (_ * ·) ((hμ x hx).2 f hf).symm
  obtain ⟨T, hc, hs⟩ := mk_test z M hm
  refine ⟨T, hc, fun P hP => ?_⟩
  rw [hs]
  refine m.ae_bind ?_
  filter_upwards [Mean.ae_finset ..] with x hx using (hμ x hx).1 (hP x hx)

/-- Transfer an inequality with a fixed budget from the tests to box
comparison. -/
public theorem compare_tests {f : K → ℝ} (hb : HasBound (fun y : b.Sample => f y))
    {z : K} (hz : pt z ∈ b.set) {E : ℝ}
    (ht : ∀ T : b.Test, T.center.val = z → f z ≤ E + T.source (fun y => f y))
    {h : K → ℝ} (hh : HarmOn b.set h)
    (hc : ∀ x ∈ b.bd, ∀ᶠ y in x.access, f y ≤ h y) :
    f z ≤ E + h z := by
  obtain ⟨T, hT, hs⟩ := exists_test (b := b) ⟨z, hz⟩
  have he := congrArg Subtype.val hT
  refine (ht T he).trans (add_le_add le_rfl ?_)
  have hm := T.harm_mem hh
  refine (T.source.mono_ae hb (T.test.bounded hm) (hs _ hc)).trans_eq ?_
  exact (T.test.harmonic hm).trans (congrArg h he)

end Box

public theorem boundPSH_of_tests [CompleteSpace K] {U : Set (BLine K)} {f : K → ℝ}
    (hb : ∀ x ∈ U, ∃ C : ℝ, ∀ᶠ z in x.cn, |f z| ≤ C)
    (hu : ∀ z, pt z ∈ U → UpperSemicontinuousAt f z)
    (ht : ∀ (b : Box K), b.set ⊆ U → ∀ T : b.Test,
      f T.center ≤ T.source (fun y => f y)) :
    BoundPSH U f := by
  refine ⟨hb, hu, ?_⟩
  intro b hB h hh hc z hz
  rw [← zero_add (h z)]
  refine Box.compare_tests (Box.hasBound (fun x hx => hb x (hB hx))) hz ?_ hh
    (fun x hx => x.access_le (hc x hx))
  rintro T rfl
  rw [zero_add]
  exact ht b hB T

end OAI.NumberTheory.Langlands.BLine
