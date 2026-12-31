module

public import OAI.AlgebraicGeometry.Langlands.Betti.Nest.T.TLocal
public import OAI.AlgebraicGeometry.Langlands.Betti.Port.Compact

/-! # T satisfies compact Mayer–Vietoris -/

@[expose] public section

noncomputable section

namespace OAI.AlgebraicGeometry.Langlands.Betti.Nest.T

open EtaleTheory Function Set Filter Topology TopologicalSpace

variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y] {A : Ab} {n : ℕ}

lemma c_in {U V : Opens X} (h : U ≤ V) : Continuous (Opens.inclusion h) :=
  (Opens.isOpenEmbedding_of_le h).continuous

def port (X : Type) [TopologicalSpace X] (A : Ab) : Port X where
  obj U := T U A
  res h := pull A (c_in h)
  id U i x := by
    change (pull A continuous_id).f i x = x
    rw [pull_id]
    rfl
  comp h k i x := pull_pull_f (c_in h) (c_in k) x

lemma good : (port X A).Good := by
  constructor
  · have : IsEmpty (⊥ : Opens X) := ⟨fun x => x.2⟩
    exact fun _ => sub_empty
  · intro U V
    refine mv (Opens.isOpenEmbedding_of_le le_sup_left)
      (Opens.isOpenEmbedding_of_le le_sup_right)
      (Opens.isOpenEmbedding_of_le inf_le_left)
      (c_in inf_le_right) rfl ?_ ?_
    · rintro ⟨x, h | h⟩
      · exact .inl ⟨⟨x, h⟩, rfl⟩
      · exact .inr ⟨⟨x, h⟩, rfl⟩
    · rintro _ ⟨⟨⟨x, h⟩, rfl⟩, ⟨⟨y, k⟩, e⟩⟩
      obtain rfl : y = x := congrArg Subtype.val e
      exact ⟨⟨_, h, k⟩, rfl⟩

private lemma narrow {f : Y → X} (hf : IsInducing f) {y : Y} {s : Set Y} (hs : s ∈ 𝓝 y)
    {U : Opens X} (hu : f y ∈ U) :
    ∃ V ≤ U, ({f y} : Set X) ⊆ V ∧ f ⁻¹' V ⊆ s := by
  rw [hf.nhds_eq_comap] at hs
  obtain ⟨t, ht, e⟩ := hs
  obtain ⟨V, k, o, h⟩ := mem_nhds_iff.mp (inter_mem (U.isOpen.mem_nhds hu) ht)
  exact ⟨⟨V, o⟩, k.trans inter_subset_left, singleton_subset_iff.mpr h, fun _ l => e (k l).2⟩

section

variable (K : Set X)

private def onK (U : Opens X) : Opens K :=
  ⟨_, U.isOpen.preimage continuous_subtype_val⟩

private def nearK (A : Ab) : Port X where
  obj U := (port K A).obj (onK K U)
  res h := (port K A).res (fun _ hx => h hx)
  id _ := (port K A).id _
  comp _ _ := (port K A).comp _ _

private lemma cinK (U : Opens X) :
    Continuous (fun x : onK K U => (⟨x.1, x.2⟩ : U)) := by fun_prop

private def project : (port X A).Hom (nearK K A) where
  app U := pull A (cinK K U)
  nat {U V} h _ x :=
    (pull_pull_f (c_in h) (cinK K V) x).trans
      (pull_pull_f (cinK K U) (c_in (show onK K V ≤ onK K U from fun _ hx => h hx)) x).symm

private lemma point {x : X} (hx : x ∈ K) : (project (A := A) K).QINear {x} := by
  constructor
  · intro i U hu u e
    let x' : U := ⟨x, hu rfl⟩
    cases i with
    | succ i =>
      obtain ⟨s, hs, l⟩ := local_pos u x'
      obtain ⟨V, hv, hx, k⟩ := narrow .subtypeVal hs x'.2
      exact ⟨V, hv, hx, l (c_in hv) (fun y => k y.2)⟩
    | zero =>
      obtain ⟨a, s, hs, l⟩ := local_zero u x'
      obtain ⟨V, hv, hy, k⟩ := narrow .subtypeVal hs x'.2
      have g : ((port X A).res hv).H 0 u = unit V A a := l (c_in hv) (fun y => k y.2)
      have d := (project K).natH hv 0 u
      rw [e, map_zero, g] at d
      have : Nonempty (onK K V) := ⟨⟨⟨x, hx⟩, hy rfl⟩⟩
      have z := unit_inj _ (((pull_unit (cinK K V) a).symm.trans d).trans (map_zero _).symm)
      rw [z, map_zero] at g
      exact ⟨V, hv, hy, g⟩
  · intro i U hu u
    let y : onK K U := ⟨⟨x, hx⟩, hu rfl⟩
    have hf : IsInducing (fun z : onK K U => z.val.val) :=
      IsInducing.subtypeVal.comp IsInducing.subtypeVal
    have hh {V : Opens X} (h : V ≤ U) : onK K V ≤ onK K U := fun _ e => h e
    cases i with
    | succ i =>
      obtain ⟨s, hs, l⟩ := local_pos u y
      obtain ⟨V, hv, hy, k⟩ := narrow hf hs (hu rfl)
      refine ⟨V, hv, hy, 0, (map_zero _).trans ?_⟩
      exact (l (c_in (hh hv)) (fun z => k z.2)).symm
    | zero =>
      obtain ⟨a, s, hs, l⟩ := local_zero u y
      obtain ⟨V, hv, hy, k⟩ := narrow hf hs (hu rfl)
      refine ⟨V, hv, hy, unit V A a, (pull_unit (cinK K V) a).trans ?_⟩
      exact (l (c_in (hh hv)) (fun z => k z.2)).symm

end

def restrict (u : (T X A).H n) (K : Set X) : (T K A).H n :=
  (pull A continuous_subtype_val).H n u

/-- Detect equality near a compactum by restriction to it.
Comparison by compact MV: pointwise both sides of the comparison
are locally just constants. -/
lemma restrict_near [T2Space X] (u v : (T X A).H n) {K : Set X} (hK : IsCompact K)
    (e : restrict u K = restrict v K) :
    ∃ U, IsOpen U ∧ K ⊆ U ∧ restrict u U = restrict v U := by
  have g : (nearK K A).Good :=
    ⟨good.empty, fun U V => good.mv (onK K U) (onK K V)⟩
  have qi := (project K).qiNear_compact good g hK (fun _ => point K)
  obtain ⟨U, h, k, d⟩ := qi.inj n (U := ⊤) (subset_univ _) (restrict (u - v) _) (by
    refine (pull_pull continuous_subtype_val (cinK K ⊤) _).trans ?_
    have r : Continuous (Subtype.val (p := (· ∈ onK K ⊤))) := continuous_subtype_val
    refine (pull_pull continuous_subtype_val r _).symm.trans ?_
    unfold restrict at e
    rw [map_sub, e, sub_self, map_zero]
    rfl)
  refine ⟨U, U.isOpen, k, sub_eq_zero.mp ?_⟩
  unfold restrict
  rw [← map_sub]
  exact (pull_pull continuous_subtype_val (c_in h) _).symm.trans d

end OAI.AlgebraicGeometry.Langlands.Betti.Nest.T
