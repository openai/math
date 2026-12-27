module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Normed.Module.Connected
public import Mathlib.Topology.OpenPartialHomeomorph.Basic
public import Mathlib.Topology.OpenPartialHomeomorph.Continuity
import Mathlib.Topology.OpenPartialHomeomorph.Composition

/-!
# Punctured polydisc neighborhoods
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate

namespace MHS

open Set Topology Filter

variable {X Y I J : Type} [TopologicalSpace X] [TopologicalSpace Y]

/-- Standard punctured disc. -/
abbrev punctured (r : ℝ) : Set ℂ := Metric.ball 0 r \ {0}

/-- Space homeomorphic to a product of punctured discs (via the specified
coordinates) times a contractible factor. -/
def Reel (T : Finset I) (z : I → Y → ℂ) : Prop :=
  ∃ r : ℝ, 0 < r ∧
  ∃ (C : Type) (_ : TopologicalSpace C), ContractibleSpace C ∧
  ∃ e : Y ≃ₜ ((T → punctured r) × C),
    ∀ (t : T) (y : Y), ((e y).1 t : ℂ) = z t y

theorem Reel.nonzero {T : Finset I} {z : I → Y → ℂ}
    (h : Reel T z) {t : I} (ht : t ∈ T) (y) : z t y ≠ 0 := by
  obtain ⟨r, _, C, _, _, e, he⟩ := h
  rw [← he ⟨t, ht⟩ y]
  exact ((e y).1 _).prop.2


private theorem homeo_of_emb {Z : Type} [TopologicalSpace Z] {f : X → Z} {g : Y → Z}
    (a : IsEmbedding f) (b : IsEmbedding g) (e : range f = range g) :
    ∃ h : X ≃ₜ Y, ∀ x, g (h x) = f x := by
  refine ⟨a.toHomeomorph.trans ((Homeomorph.setCongr e).trans b.toHomeomorph.symm), fun x => ?_⟩
  exact congrArg Subtype.val (b.toHomeomorph.apply_symm_apply ((Homeomorph.setCongr e) (a.toHomeomorph x)))

private theorem emb_chart {Z : Type} [TopologicalSpace Z] {f : X → Y}
    (a : IsEmbedding f) (e : OpenPartialHomeomorph Y Z) (h : ∀ x, f x ∈ e.source) :
    IsEmbedding (fun x => e (f x)) := by
  have : IsEmbedding (fun x => (⟨f x, h x⟩ : e.source)) :=
    IsEmbedding.of_comp (a.continuous.subtype_mk _) continuous_subtype_val a
  exact IsEmbedding.subtypeVal.comp (e.toHomeomorphSourceTarget.isEmbedding.comp this)


/-- Arbitrarily small neighborhoods with preimage a reel. -/
def Replete (j : Y → X) (x : X) (T : Finset I) (z : I → X → ℂ) : Prop :=
  ∀ S ∈ 𝓝 x, ∃ U ⊆ S, IsOpen U ∧ x ∈ U ∧
    Reel T (fun i (y : j ⁻¹' U) => z i (j y))

variable {j : Y → X} {x : X} {T : Finset I} {z : I → X → ℂ}

private theorem replete_split {Z : Type} [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    (hj : IsEmbedding j)
    (e : OpenPartialHomeomorph X ((T → ℂ) × Z))
    (hx : x ∈ e.source)
    (hz : ∀ i ∈ T, z i x = 0)
    (he : ∀ᶠ a in 𝓝 x, ∀ i : T, (e a).1 i = z i a)
    (hr : ∀ᶠ a in 𝓝 x, a ∈ range j ↔ ∀ i ∈ T, z i a ≠ 0) :
    Replete j x T z := by
  intro S hS
  have h0 : (e x).1 = 0 := funext fun i => (he.self_of_nhds i).trans (hz i i.prop)
  obtain ⟨V, hV, op, xv⟩ := mem_nhds_iff.mp
    (inter_mem (inter_mem hS (e.open_source.mem_nhds hx)) (inter_mem he hr))
  have sub : V ⊆ e.source := fun _ h => (hV h).1.2
  obtain ⟨r, pos, ball⟩ := Metric.mem_nhds_iff.mp
    ((e.isOpen_image_of_subset_source op sub).mem_nhds (mem_image_of_mem e xv))
  let U := V ∩ e ⁻¹' Metric.ball (e x) r
  let S' := Metric.ball (e x).2 r
  have mem (p : (T → ℂ) × Z) : p ∈ Metric.ball (e x) r ↔
      (∀ i, p.1 i ∈ Metric.ball 0 r) ∧ p.2 ∈ S' := by
    rw [Metric.mem_ball, Prod.dist_eq, max_lt_iff, h0, ← Metric.mem_ball, ball_pi _ pos]
    simp [Set.mem_pi, S', Metric.mem_ball]
  refine ⟨U, fun _ h => (hV h.1).1.1,
    (e.continuousOn.mono sub).isOpen_inter_preimage op Metric.isOpen_ball,
    ⟨xv, Metric.mem_ball_self pos⟩, r, pos, S', inferInstance,
    Metric.contractibleSpace_ball pos, ?_⟩
  let f (a : j ⁻¹' U) := e (j a)
  let g (b : (T → punctured r) × S') : (T → ℂ) × Z := (fun i => b.1 i, b.2)
  have hf : IsEmbedding f := emb_chart (hj.comp IsEmbedding.subtypeVal) e (fun a => sub a.prop.1)
  have hg : IsEmbedding g := (IsEmbedding.piMap (fun _ => IsEmbedding.subtypeVal)).prodMap
    IsEmbedding.subtypeVal
  have eq : range f = range g := by
    apply Subset.antisymm
    · rintro _ ⟨a, rfl⟩
      obtain ⟨near, rest⟩ := (mem (f a)).mp a.prop.2
      have nz (i : T) : (f a).1 i ≠ 0 := by
        obtain ⟨he', hr'⟩ := (hV a.prop.1).2
        dsimp [f]; rw [he' i]
        exact hr'.mp ⟨a, rfl⟩ i i.prop
      exact ⟨(fun i => ⟨_, near i, nz i⟩, ⟨_, rest⟩), rfl⟩
    · rintro _ ⟨b, rfl⟩
      have m := (mem (g b)).mpr ⟨fun i => (b.1 i).prop.1, b.2.prop⟩
      obtain ⟨a, ha, ea⟩ := ball m
      obtain ⟨he', hr'⟩ := (hV ha).2
      have nz (i) (hi : i ∈ T) : z i a ≠ 0 := by
        rw [← he' ⟨i, hi⟩, ea]
        exact (b.1 _).prop.2
      obtain ⟨y, rfl⟩ := hr'.mpr nz
      rw [← ea] at m
      exact ⟨⟨y, ha, m⟩, ea⟩
  obtain ⟨h, eh⟩ := homeo_of_emb hf hg eq
  exact ⟨h, fun i a => (congrArg (fun p => p.1 i) (eh a)).trans ((hV a.prop.1).2.1 i)⟩

theorem replete [Finite J]
    (hj : IsEmbedding j)
    (e : OpenPartialHomeomorph X (J → ℂ))
    (p : T → J) (hp : Function.Injective p)
    (hx : x ∈ e.source)
    (hz : ∀ i ∈ T, z i x = 0)
    (he : ∀ᶠ a in 𝓝 x, ∀ i : T, e a (p i) = z i a)
    (hr : ∀ᶠ a in 𝓝 x, a ∈ range j ↔ ∀ i ∈ T, z i a ≠ 0) :
    Replete j x T z := by
  classical
  let := Fintype.ofFinite J
  let idx := Equiv.ofInjective p hp
  let g := (Homeomorph.piCongrLeft (Y := fun _ => ℂ) idx).symm
  let h := (Homeomorph.piEquivPiSubtypeProd (· ∈ range p) (fun _ => ℂ)).trans
    (g.prodCongr (Homeomorph.refl _))
  refine replete_split hj (e.trans h.toOpenPartialHomeomorph) ?_ hz ?_ hr
  · rw [OpenPartialHomeomorph.trans_source]
    exact ⟨hx, trivial⟩
  exact he

/-! Splitting off one factor of a standard product. -/

abbrev Rack (T : Finset I) (Y C : Type) := (T → Y) × C

abbrev Petals (T : Finset I) := {s : Finset I // s ⊆ T}

theorem petals_empty (s : Petals (∅ : Finset I)) : s.val = ∅ :=
  Finset.Subset.antisymm s.prop (Finset.empty_subset _)

variable [DecidableEq I] {a : I}

def petalsInsert (ha : a ∉ T) : Bool × Petals T ≃ Petals (insert a T) where
  toFun p := ⟨if p.1 then insert a p.2.val else p.2.val, by
    split
    · exact Finset.insert_subset_insert _ p.2.prop
    · exact p.2.prop.trans (Finset.subset_insert ..)⟩
  invFun s := (decide (a ∈ s.val), ⟨s.val.erase a, fun _ h =>
    ((Finset.mem_insert.mp (s.prop (Finset.mem_erase.mp h).2)).resolve_left
      (Finset.mem_erase.mp h).1)⟩)
  left_inv := by
    rintro ⟨b, s⟩
    have : a ∉ s.val := fun h => ha (s.prop h)
    cases b <;> simp [this]
  right_inv := by
    intro s
    ext : 1
    by_cases h : a ∈ s.val
    · simp [h]
    · simp [h]

@[simp] theorem petalsInsert_false (ha : a ∉ T) (s) :
    (petalsInsert ha (false, s)).val = s.val := rfl

@[simp] theorem petalsInsert_true (ha : a ∉ T) (s) :
    (petalsInsert ha (true, s)).val = insert a s.val := rfl

variable (Y) (C : Type) [TopologicalSpace C]

def rackInsert (ha : a ∉ T) : Rack (insert a T) Y C ≃ₜ Y × Rack T Y C :=
  let U := insert a T
  let a' : U := ⟨a, Finset.mem_insert_self ..⟩
  let p : T ≃ {i : U // i ≠ a'} :=
    { toFun := fun i => ⟨⟨i, Finset.mem_insert_of_mem i.prop⟩, fun e => by
        have : i.val = a := congrArg Subtype.val e
        exact ha (this ▸ i.prop)⟩
      invFun := fun i => ⟨i.val, (Finset.mem_insert.mp i.val.prop).resolve_left
        (fun e => i.prop (Subtype.ext e))⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  let g := (Homeomorph.piSplitAt a' (fun _ => Y)).trans
    ((Homeomorph.refl _).prodCongr (Homeomorph.piCongrLeft p).symm)
  (g.prodCongr (Homeomorph.refl _)).trans (Homeomorph.prodAssoc ..)

theorem rackInsert_fst (ha : a ∉ T) (x) :
    (rackInsert Y C ha x).1 = x.1 ⟨a, Finset.mem_insert_self ..⟩ := rfl

theorem rackInsert_snd (ha : a ∉ T) (x) (i : T) :
    (rackInsert Y C ha x).2.1 i = x.1 ⟨i, Finset.mem_insert_of_mem i.prop⟩ := rfl

end MHS
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate
