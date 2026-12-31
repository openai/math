module

public import OAI.NumberTheory.Langlands.CocycleCalculus

/-!
# Changing the target group of a cocycle

If a subgroup-valued cocycle splits with labels in the big group, it
already splits in the subgroup: the splitting label lies in a coset, as
iid readings have ratio in the subgroup.
-/

public section
noncomputable section

namespace OAI.NumberTheory.Langlands
open MeasureTheory Set Filter

variable {G H : Type*} [MeasurableSpace G] [MeasurableSpace H]

namespace Meter

variable {α : Type*} [Lattice α] [BoundedOrder α] [Ranked α]

section
variable {f : G → H} (hf : MeasurableEmbedding f)


theorem map_injective : Function.Injective (fun m : Meter α G ↦ m.map f hf.measurable) := by
  intro m n he
  apply Meter.ext
  intro D hD
  have := congrArg (fun p ↦ p.cell (f '' D)) he
  simpa only [cell_map _ (hf.measurableSet_image' hD), preimage_image_eq _ hf.injective] using this

variable [Nonempty G]

theorem exists_map {m : Meter α H} (h : ∀ᵐ x ∂m.measure, x ∈ range f) :
    ∃ n : Meter α G, n.map f hf.measurable = m := by
  obtain ⟨g, hg, he⟩ := hf.exists_measurable_extend measurable_id (fun _ ↦ ‹Nonempty G›)
  refine ⟨m.map g hg, ((m.read_map g hg).map f hf.measurable).eq m.read_self ?_⟩
  filter_upwards [h]
  rintro _ ⟨a, rfl⟩
  exact congrArg f (congrFun he a)

theorem joint_of_map {m n : Meter α G}
    (h : (m.map f hf.measurable).Joint (n.map f hf.measurable)) :
    m.Joint n := by
  obtain ⟨g, hg, he⟩ := hf.exists_measurable_extend measurable_id (fun _ ↦ ‹Nonempty G›)
  have hi (p : Meter α G) : (p.map f hf.measurable).map g hg = p :=
    ((p.read_map ..).map ..).eq p.read_self (Eventually.of_forall (congrFun he))
  simpa only [hi] using (h.map_left g hg).map_right g hg

end

end Meter

open scoped Ac

variable [Group G] [Group H] [MeasurableMul₂ G] [MeasurableMul₂ H]
  {F : Type*} [FunLike F G H] [MonoidHomClass F G H]
  {C : Ac} [Tensor C] {S : WireSys C} {X Y Z : C}

theorem Meter.hasMul_map_iff {α : Type*} [Lattice α] [BoundedOrder α] [Ranked α]
    {x y z : Meter α G} (f : F) (hf : MeasurableEmbedding f) :
    (x.map f hf.measurable).HasMul (y.map f hf.measurable) (z.map f hf.measurable) ↔
      x.HasMul y z := by
  refine ⟨fun h ↦ ?_, fun h ↦ h.map f hf.measurable (map_mul f)⟩
  have hj := joint_of_map hf h.joint
  exact ⟨hj, map_injective hf ((hj.map_mul f hf.measurable (map_mul f)).trans h.eq)⟩

namespace WireSys
open Meter

variable {p : S.Label (X ⊗ₒ Y) G} {q : S.Label (Y ⊗ₒ Z) G} {r : S.Label (X ⊗ₒ Z) G}
  {d : S.Label (X ⊗ₒ X) G}

theorem Triangle.map (h : S.Triangle X Y Z p q r) (f : F) (hf : Measurable f) :
    S.Triangle X Y Z (p.map f hf) (q.map f hf) (r.map f hf) := by
  rw [Triangle, cyl12, lcyl, cyl13, push_map, push_map, push_map]
  exact HasMul.map h f hf (map_mul f)

theorem IsCocycle.map (h : S.IsCocycle X d) (f : F) (hf : Measurable f) :
    S.IsCocycle X (d.map f hf) :=
  ⟨h.pos, h.triangle.map f hf⟩

theorem triangle_map_iff (f : F) (hf : MeasurableEmbedding f) :
    S.Triangle X Y Z (p.map f hf.measurable) (q.map f hf.measurable) (r.map f hf.measurable) ↔
      S.Triangle X Y Z p q r := by
  rw [Triangle, cyl12, lcyl, cyl13, push_map, push_map, push_map]
  exact hasMul_map_iff f hf

theorem isCocycle_map_iff (f : F) (hf : MeasurableEmbedding f) :
    S.IsCocycle X (d.map f hf.measurable) ↔ S.IsCocycle X d :=
  ⟨fun h ↦ ⟨h.pos, (triangle_map_iff f hf).mp h.triangle⟩, fun h ↦ h.map f hf.measurable⟩

end WireSys

variable [MeasurableInv G] [MeasurableInv H] [StandardBorelSpace G]
  [S.Complete] [S.Independent]

namespace Meter

variable (u : S.Label X G) (v : S.Label Y G)

theorem map_cross (f : F) (hf : Measurable f) :
    (u.cross v).map f hf = (u.map f hf).cross (v.map f hf) := by
  have h := (u.cross_hasMul v).map f hf (map_mul f)
  conv_rhs => rw [cross, cyl, lcyl, push_map, push_map]
  exact h.inv_right.eq.symm

theorem map_edge (f : F) (hf : Measurable f) :
    u.edge.map f hf = (u.map f hf).edge :=
  map_cross ..

theorem read_cross : (u.pair v).Read (u.cross v) (fun p ↦ p.1 * p.2⁻¹) :=
  (u.joint_cyl_lcyl v).left.mul (u.joint_cyl_lcyl v).right.inv

theorem law_cross :
    (u.cross v).law = (u.law.prod v.law).map (fun p ↦ p.1 * p.2⁻¹) := by
  rw [(u.read_cross v).law_eq, law_pair]

theorem exists_shift_ae {D : Set G} (hD : MeasurableSet D)
    (hY : 0 < S.mass Y) (h : ∀ᵐ z ∂(u.cross v).measure, z ∈ D) :
    ∃ g : G, ∀ᵐ z ∂(u.shift g).measure, z ∈ D := by
  have := WireSys.mass_pos_iff.mp hY
  have ht := (u.read_cross v).ae h
  rw [measure_pair] at ht
  have ht' : ∀ᵐ y ∂v.measure, ∀ᵐ x ∂u.measure, x * y⁻¹ ∈ D := by
    apply (Measure.ae_ae_comm _).mp (Measure.ae_ae_of_ae_prod ht)
    exact (measurable_fst.mul measurable_snd.inv) hD
  obtain ⟨y, hy⟩ := ht'.exists
  exact ⟨y⁻¹, (ae_map_iff (measurable_id.mul_const _).aemeasurable hD).mpr hy⟩

end Meter

namespace WireSys

open Meter

variable {p : S.Label (X ⊗ₒ X) G} {u : S.Label X G}

theorem Splits.map (h : S.Splits X p u) (f : F) (hf : Measurable f) :
    S.Splits X (p.map f hf) (u.map f hf) :=
  h.symm ▸ u.map_edge f hf

theorem CanSplit.map (h : S.CanSplit X p) (f : F) (hf : Measurable f) :
    S.CanSplit X (p.map f hf) :=
  let ⟨_, hu⟩ := h
  ⟨_, hu.map f hf⟩

theorem splits_map_iff (f : F) (hf : MeasurableEmbedding f) :
    S.Splits X (p.map f hf.measurable) (u.map f hf.measurable) ↔ S.Splits X p u := by
  rw [Splits, ← u.map_edge f]
  exact (map_injective hf).eq_iff

theorem canSplit_map_iff [StandardBorelSpace H] (hX : 0 < S.mass X)
    (f : F) (hf : MeasurableEmbedding f) :
    S.CanSplit X (p.map f hf.measurable) ↔ S.CanSplit X p := by
  refine ⟨?_, fun h ↦ h.map f hf.measurable⟩
  rintro ⟨v, hv⟩
  obtain ⟨g, hg⟩ := v.exists_shift_ae v hf.measurableSet_range hX
    (show ∀ᵐ z ∂v.edge.measure, _ from (show _ = v.edge from hv) ▸
      ae_map_mem_range hf.measurableSet_range (μ := p.measure) hf.measurable.aemeasurable)
  obtain ⟨u, hu⟩ := exists_map hf hg
  exact ⟨u, (splits_map_iff f hf).mp (hu.symm ▸ hv.shift g)⟩

end WireSys
end OAI.NumberTheory.Langlands
