module

public import OAI.NumberTheory.BSD.Cat.Arrow.Rank
public import Mathlib.Analysis.Normed.Group.Basic
public import Mathlib.Analysis.Normed.Group.Uniform
public import Mathlib.Topology.MetricSpace.Antilipschitz

/-!
# Rank metric on Stage arrows

On strict stages we take the norm on the additive group of arrows to be
rank. Composition contracts separately and is jointly continuous. Endrings
are topological rings (we do *not* assert a normed-ring inequality).
On full stages the rank metric is complete and cut operations are continuous.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.ShaFiniteness.Stage.Obj.Hom
open HeckeWeil.AR Function

variable {C : Stage} {X Y Z : C.Obj}

section Metric
variable [C.Strict]

instance : NormedAddCommGroup (X ⟶ₒ Y) where
  norm := rk
  dist f g := (f - g).rk
  dist_self f := by simp
  dist_comm f g := by rw [← rk_neg, neg_sub]
  dist_triangle f g h := by
    simpa only [sub_add_sub_cancel] using rk_add_le (f-g) (g-h)
  eq_of_dist_eq_zero h := sub_eq_zero.mp (rk_eq_zero.mp h)
  dist_eq f g := by
    change (f-g).rk = (-f + g).rk
    rw [← rk_neg, neg_sub, sub_eq_add_neg, add_comm]

theorem norm_eq_rk (f : X ⟶ₒ Y) : ‖f‖ = f.rk := rfl
theorem dist_eq (f g : X ⟶ₒ Y) : dist f g = (f-g).rk := rfl

@[fun_prop] theorem continuous_rk : Continuous (rk : (X ⟶ₒ Y) → ℝ) :=
  continuous_norm

theorem dist_post_le (g : Y ⟶ₒ Z) (f f' : X ⟶ₒ Y) :
    dist (g.comp f) (g.comp f') ≤ dist f f' := by
  have h : g.comp f - g.comp f' = g.comp (f - f') := by ext; simp
  rw [dist_eq, dist_eq, h]
  exact rk_comp_le_right ..

theorem dist_pre_le (f : X ⟶ₒ Y) (g g' : Y ⟶ₒ Z) :
    dist (g.comp f) (g'.comp f) ≤ dist g g' :=
  (g-g').rk_comp_le_left f

theorem dist_comp_le (g g' : Y ⟶ₒ Z) (f f' : X ⟶ₒ Y) :
    dist (g.comp f) (g'.comp f') ≤ dist g g' + dist f f' :=
  (dist_triangle _ (g'.comp f) _).trans (add_le_add (dist_pre_le ..) (dist_post_le ..))

theorem lipschitz_comp :
    LipschitzWith 2 (fun p : (Y ⟶ₒ Z) × (X ⟶ₒ Y) => p.1.comp p.2) := by
  refine LipschitzWith.of_dist_le_mul fun p q => (dist_comp_le ..).trans ?_
  rw [NNReal.coe_ofNat, two_mul, Prod.dist_eq]
  exact add_le_add (le_max_left ..) (le_max_right ..)

@[fun_prop] theorem continuous_comp :
    Continuous (fun p : (Y ⟶ₒ Z) × (X ⟶ₒ Y) => p.1.comp p.2) :=
  lipschitz_comp.continuous

instance : ContinuousMul (X ⟶ₒ X) :=
  ⟨continuous_comp⟩

instance : IsTopologicalRing (X ⟶ₒ X) where

end Metric

section gap

theorem gap_map_same_le (f f' : X ⟶ₒ Y) (U : X.Cut) :
    gap (f.map U) (f'.map U) ≤ (f - f').rk := by
  rw [gap_map, gap_eq]
  have h : U ⊓ (f - f').ker ≤ U ⊓ f.comap (f'.map U) := by
    intro x hx
    rw [Cut.mem_inf, mem_comap, show f x = f' x from sub_eq_zero.mp (mem_ker.mp hx.2)]
    exact ⟨hx.1, f'.map_mem hx.1⟩
  apply (sub_le_sub le_rfl (len_mono h)).trans
  rw [← gap_eq, ← len_map]
  exact len_map_le_rk _ _

theorem gap_comap_same_le (f f' : X ⟶ₒ Y) (V : Y.Cut) :
    gap (f.comap V) (f'.comap V) ≤ (f - f').rk := by
  rw [← gap_map]
  have h : f.map (f.comap V) ≤ V := (f.gc _ _).mpr le_rfl
  apply (gap_anti_right _ h).trans
  rw [← rk_neg, neg_sub]
  exact gap_map_same_le ..

theorem gap_graph (f f' : X ⟶ₒ Y) :
    gap f.graph f'.graph = (f - f').rk := by
  have h : f.graph ⊓ f'.graph = f.graphOn (f - f').ker := by
    ext p
    rw [Cut.mem_inf, mem_graph, mem_graph, mem_graphOn, mem_ker, sub_apply, sub_eq_zero]
    exact ⟨fun ⟨a,b⟩ => ⟨a.trans b.symm,a⟩, fun ⟨a,b⟩ => ⟨b,a.symm.trans b⟩⟩
  have t : f.graph = f.graphOn ⊤ := by ext; simp
  rw [gap_eq, h, len_graphOn, t, len_graphOn, len_top, ← rk_eq_sub]

theorem d1_graph (f f' : X ⟶ₒ Y) :
    d1 f.graph f'.graph = 2 * (f-f').rk := by
  rw [d1, gap_graph, gap_graph, ← rk_neg (f'-f), neg_sub, two_mul]

theorem d1_map_same_le (f f' : X ⟶ₒ Y) (U : X.Cut) :
    d1 (f.map U) (f'.map U) ≤ 2 * (f-f').rk :=
  (add_le_add (gap_map_same_le ..) (gap_map_same_le ..)).trans_eq
    (by rw [← rk_neg (f'-f), neg_sub, two_mul])

theorem d1_comap_same_le (f f' : X ⟶ₒ Y) (V : Y.Cut) :
    d1 (f.comap V) (f'.comap V) ≤ 2 * (f-f').rk :=
  (add_le_add (gap_comap_same_le ..) (gap_comap_same_le ..)).trans_eq
    (by rw [← rk_neg (f'-f), neg_sub, two_mul])

end gap

section Lipschitz
variable [C.Strict]

theorem lipschitz_graph : LipschitzWith 2 (graph : (X ⟶ₒ Y) → _) :=
  LipschitzWith.of_dist_le_mul fun f g => by rw [NNReal.coe_ofNat]; exact (d1_graph f g).le

@[fun_prop] theorem continuous_graph : Continuous (graph : (X ⟶ₒ Y) → _) :=
  lipschitz_graph.continuous

theorem dist_graph (f g : X ⟶ₒ Y) : dist f.graph g.graph = 2 * dist f g :=
  d1_graph ..

theorem uniform_graph : IsUniformEmbedding (graph : (X ⟶ₒ Y) → _) :=
  have h : AntilipschitzWith 1 (graph : (X ⟶ₒ Y) → _) :=
    AntilipschitzWith.of_le_mul_dist fun _ _ => by
      rw [dist_graph, NNReal.coe_one, one_mul, two_mul]
      exact le_add_of_nonneg_right dist_nonneg
  h.isUniformEmbedding lipschitz_graph.uniformContinuous

theorem joint_dist_map_le (f g : X ⟶ₒ Y) (U V : X.Cut) :
    dist (f.map U) (g.map V) ≤ 2 * dist f g + dist U V :=
  (dist_triangle _ (g.map U) _).trans <|
    add_le_add (d1_map_same_le ..) <|
      add_le_add (gap_map_le_map ..) (gap_map_le_map ..)

theorem joint_dist_comap_le (f g : X ⟶ₒ Y) (U V : Y.Cut) :
    dist (f.comap U) (g.comap V) ≤ 2 * dist f g + dist U V :=
  (dist_triangle _ (g.comap U) _).trans <|
    add_le_add (d1_comap_same_le ..) <|
      add_le_add (gap_comap_le_comap ..) (gap_comap_le_comap ..)

private theorem coeff (x y : ℝ) : 2 * x + y ≤ 3 * max x y := by
  rw [show (3:ℝ) = 2+1 by norm_num, add_mul, one_mul]
  exact add_le_add (mul_le_mul_of_nonneg_left (le_max_left ..) (by norm_num)) (le_max_right ..)

theorem joint_lipschitz_map :
    LipschitzWith 3 (fun p : (X ⟶ₒ Y) × X.Cut => p.1.map p.2) :=
  LipschitzWith.of_dist_le_mul fun _ _ => by
    rw [NNReal.coe_ofNat, Prod.dist_eq]
    exact (joint_dist_map_le ..).trans (coeff ..)

theorem joint_lipschitz_comap :
    LipschitzWith 3 (fun p : (X ⟶ₒ Y) × Y.Cut => p.1.comap p.2) :=
  LipschitzWith.of_dist_le_mul fun _ _ => by
    rw [NNReal.coe_ofNat, Prod.dist_eq]
    exact (joint_dist_comap_le ..).trans (coeff ..)

@[fun_prop] theorem joint_continuous_map :
    Continuous (fun p : (X ⟶ₒ Y) × X.Cut => p.1.map p.2) :=
  joint_lipschitz_map.continuous

@[fun_prop] theorem joint_continuous_comap :
    Continuous (fun p : (X ⟶ₒ Y) × Y.Cut => p.1.comap p.2) :=
  joint_lipschitz_comap.continuous

@[fun_prop] theorem continuous_range : Continuous (range : (X ⟶ₒ Y) → Y.Cut) :=
  joint_continuous_map.comp (continuous_id.prodMk continuous_const)

@[fun_prop] theorem continuous_ker : Continuous (ker : (X ⟶ₒ Y) → X.Cut) :=
  joint_continuous_comap.comp (continuous_id.prodMk continuous_const)

end Lipschitz

section complete

theorem exists_graph_iff (U : (X ×ₒ Y).Cut) :
    (∃ f : X ⟶ₒ Y, f.graph = U) ↔
    (fst X Y).map U = ⊤ ∧ U ⊓ (fst X Y).ker = ⊥ := by
  constructor
  · rintro ⟨f,rfl⟩
    constructor
    · apply top_le_iff.mp
      intro x _
      exact mem_map.mpr ⟨(x,f x), mem_graph.mpr rfl, rfl⟩
    · apply le_bot_iff.mp
      rintro ⟨x,y⟩ h
      rw [Cut.mem_inf, mem_graph, mem_ker, fst_apply] at h
      change f x = y ∧ x = 0 at h
      rcases h with ⟨rfl,rfl⟩
      rw [map_zero]; exact Cut.zero_mem _
  · rintro ⟨hm,hk⟩
    have ht (x : X) : ∃ y : Y, (x,y) ∈ U := by
      obtain ⟨⟨_,y⟩,h,rfl⟩ := mem_map.mp (show x ∈ (fst X Y).map U by rw [hm]; trivial)
      exact ⟨y,h⟩
    let f : X → Y := fun x => (ht x).choose
    have h (x : X) (y : Y) : f x = y ↔ (x,y) ∈ U := by
      constructor
      · rintro rfl; exact (ht x).choose_spec
      · intro hx
        have e : (x,f x) - (x,y) ∈ U ⊓ (fst X Y).ker :=
          ⟨U.sub_mem (ht x).choose_spec hx, mem_ker.mpr (sub_self x)⟩
        rw [hk] at e
        exact congrArg Prod.snd (sub_eq_zero.mp (Cut.mem_bot.mp e))
    exact ⟨⟨f, U.isCut.congr fun _ => (h _ _).symm⟩, Cut.ext fun _ => h _ _⟩

theorem isClosed_graphs [C.Full] :
    IsClosed (Set.range (graph : (X ⟶ₒ Y) → _)) := by
  rw [show Set.range graph = {U : (X ×ₒ Y).Cut | (fst X Y).map U = ⊤} ∩
    {U | U ⊓ (fst X Y).ker = ⊥} from Set.ext exists_graph_iff]
  exact (isClosed_eq (continuous_map _) continuous_const).inter
    (isClosed_eq (continuous_id.inf continuous_const) continuous_const)

instance [C.Full] : CompleteSpace (X ⟶ₒ Y) :=
  uniform_graph.completeSpace isClosed_graphs.isComplete

end complete

end OAI.NumberTheory.ShaFiniteness.Stage.Obj.Hom
