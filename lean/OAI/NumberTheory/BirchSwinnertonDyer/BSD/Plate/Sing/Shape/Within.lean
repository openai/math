module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Sing.Chain

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Sing

/-! Support and small cubes. Retraction operator along injective maps. -/

open scoped unitInterval
namespace Shape

variable {X Y Z : Type} {n : ℕ}
variable {S : Shape X} {T : Shape Y} {U : Shape Z}
variable {f : X → Y} {g : Y → Z}

/-- Shape of just the cubes supported in a set. -/
def within (S : Shape X) (U : Set X) : Shape X where
  good c := S.good c ∧ Set.range c ⊆ U
  pre hc _ _ hp :=
    ⟨S.pre hc.1 hp, (Set.range_comp_subset_range ..).trans hc.2⟩

theorem within_map (S : Shape X) (U : Set X) : (S.within U).Map S id :=
  fun _ _ h => h.1

/-- Cubes supported in some one member of a family. -/
def small (S : Shape X) {ι : Type} (U : ι → Set X) : Shape X where
  good c := S.good c ∧ ∃ i, Set.range c ⊆ U i
  pre hc _ _ hp :=
    let ⟨i,h⟩ := hc.2
    ⟨S.pre hc.1 hp, i, (Set.range_comp_subset_range ..).trans h⟩

theorem small_map (S : Shape X) {ι : Type} (U : ι → Set X) :
    (S.small U).Map S id := fun _ _ h => h.1

/-- Reflection of good cubes. -/
def Reflects (S : Shape X) (T : Shape Y) (f : X → Y) : Prop :=
  ∀ ⦃n⦄ ⦃c : Box n → X⦄, T.good (f ∘ c) → S.good c

theorem Reflects.lift (h : S.Reflects T f) (hf : S.Map T f) (c : T.Cube n)
    (hc : Set.range c ⊆ Set.range f) : ∃ b : S.Cube n, b.map hf = c := by
  choose p hp using fun x => hc (Set.mem_range_self x)
  have e : f ∘ p = c := funext hp
  exact ⟨⟨p, h (e.symm ▸ c.good)⟩, Cube.ext hp⟩

theorem space_reflects [TopologicalSpace X] [TopologicalSpace Y]
    (hf : Topology.IsInducing f) :
    (space X).Reflects (space Y) f :=
  fun _ _ hc => hf.continuous_iff.mpr hc

theorem Cube.map_injective (hf : S.Map T f) (hi : Function.Injective f) :
    Function.Injective (Cube.map (n := n) hf) :=
  fun _ _ e => Cube.ext fun x => hi (congrArg (fun c : T.Cube _ => c x) e)

open Classical in
/-- Projection onto the cubes coming from a subshape. Not a chain map in general. -/
def retract (hf : S.Map T f) : T.ch →+ S.ch :=
  chainLift fun _ c =>
    if h : ∃ b, Cube.map hf b = c then h.choose.gen else 0

theorem retract_gen_zero (hf : S.Map T f) (c : T.Cube n)
    (hc : ¬ ∃ b, Cube.map hf b = c) : retract hf c.gen = 0 := by
  rw [retract, chainLift_gen] <;> simp [hc]

theorem retract_gen_map (hf : S.Map T f) (hi : Function.Injective f) (b : S.Cube n) :
    retract hf (b.map hf).gen = b.gen := by
  have h : ∃ c, Cube.map hf c = b.map hf := ⟨_, rfl⟩
  have e : h.choose = b := Cube.map_injective hf hi h.choose_spec
  rw [retract, chainLift_gen]
  · rw [_root_.dite_eq_left h, e]
  · intro hb
    rw [_root_.dite_eq_left h, e]
    apply Cube.gen_zero
    exact Degen.of_comp hb hi

theorem retract_mapCh (hf : S.Map T f) (hi : Function.Injective f) (x) :
    retract hf (mapCh hf x) = x := by
  induction x using chain_ind <;> simp [retract_gen_map hf hi, *]

theorem retract_graded (hf : S.Map T f) (hi : Function.Injective f) :
    DG.Graded T.ch S.ch (retract hf) := by
  intro i x hx
  induction x,hx using chain_ind_deg with
  | zero => simp
  | neg => simp [*]
  | add _ _ _ _ a b => simpa using a.add b
  | gen n c e =>
    by_cases h : ∃ b, Cube.map hf b = c
    · obtain ⟨b,rfl⟩ := h
      rw [retract_gen_map hf hi]
      exact b.deg_gen.cast e
    · simp [retract_gen_zero hf c h]

theorem mapCh_injective (hf : S.Map T f) (hi : Function.Injective f) :
    Function.Injective (mapCh hf) :=
  Function.LeftInverse.injective (retract_mapCh hf hi)

theorem mapCh_surjective (hf : S.Map T f)
    (hc : ∀ n (c : T.Cube n), ∃ b, Cube.map hf b = c) :
    Function.Surjective (mapCh hf) := by
  intro y
  induction y using chain_ind with
  | zero => exact ⟨_, map_zero _⟩
  | gen n c =>
    obtain ⟨b,rfl⟩ := hc n c
    exact ⟨_, mapCh_gen hf _⟩
  | neg _ ih =>
    obtain ⟨x,rfl⟩ := ih
    exact ⟨_, map_neg _ _⟩
  | add _ _ ih jh =>
    obtain ⟨x,rfl⟩ := ih
    obtain ⟨y,rfl⟩ := jh
    exact ⟨_, map_add _ _ _⟩

/-! Chain excision on a cover. -/

variable {W : Type} {V : Shape W}
variable {p : X → Y} {q : X → Z} {i : Y → W} {j : Z → W}

theorem chain_intersection
    (hp : S.Map T p) (hq : S.Map U q) (hi : T.Map V i) (hj : U.Map V j)
    (h : ∀ x, i (p x) = j (q x))
    (hii : Function.Injective i) (hji : Function.Injective j)
    (hqr : S.Reflects U q) (hs : j ⁻¹' Set.range i ⊆ Set.range q)
    (y z) (e : mapCh hi y = mapCh hj z) :
    ∃ x, mapCh hp x = y ∧ mapCh hq x = z := by
  have comm (x) : mapCh hi (mapCh hp x) = mapCh hj (mapCh hq x) := by
    rw [mapCh_mapCh, mapCh_mapCh,
      mapCh_congr (hi.comp hp) (hj.comp hq) h]
  have hr (a) : ∃ x, mapCh hp x = retract hi (mapCh hj a) := by
    induction a using chain_ind with
    | zero => exact ⟨0, by simp⟩
    | gen n c =>
      by_cases hc : ∃ b, Cube.map hi b = c.map hj
      · obtain ⟨b,hb⟩ := hc
        have hsub : Set.range c ⊆ Set.range q := by
          rintro _ ⟨t,rfl⟩
          exact hs ⟨b t, congrArg (fun u : V.Cube n => u t) hb⟩
        obtain ⟨d,rfl⟩ := hqr.lift hq c hsub
        exact ⟨d.gen, by rw [← mapCh_gen, ← comm, retract_mapCh hi hii]⟩
      · rw [mapCh_gen, retract_gen_zero hi _ hc]
        exact ⟨0, by simp⟩
    | neg _ ih =>
      obtain ⟨x,hx⟩ := ih
      exact ⟨-x, by simp [hx]⟩
    | add _ _ ih jh =>
      obtain ⟨x,hx⟩ := ih
      obtain ⟨b,hb⟩ := jh
      exact ⟨x+b, by simp [hx,hb]⟩
  obtain ⟨x,hx⟩ := hr z
  rw [← e, retract_mapCh hi hii] at hx
  exact ⟨x,hx, mapCh_injective hj hji (by rw [← comm, hx, e])⟩

theorem chain_union
    (hi : T.Map V i) (hj : U.Map V j)
    (hir : T.Reflects V i) (hjr : U.Reflects V j)
    (hs : ∀ n (c : V.Cube n), Set.range c ⊆ Set.range i ∨ Set.range c ⊆ Set.range j)
    (w : V.ch) : ∃ y z, mapCh hi y + mapCh hj z = w := by
  induction w using chain_ind with
  | zero => exact ⟨0,0, by simp⟩
  | gen n c =>
    rcases hs n c with e | e
    · obtain ⟨b,rfl⟩ := hir.lift hi c e
      exact ⟨b.gen, 0, by simp⟩
    · obtain ⟨b,rfl⟩ := hjr.lift hj c e
      exact ⟨0, b.gen, by simp⟩
  | neg _ ih =>
    obtain ⟨y,z,rfl⟩ := ih
    exact ⟨-y,-z, by simp [add_comm]⟩
  | add _ _ ih jh =>
    obtain ⟨y,z,rfl⟩ := ih
    obtain ⟨u,v,rfl⟩ := jh
    exact ⟨y+u,z+v, by rw [map_add, map_add]; abel⟩

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Sing.Shape
