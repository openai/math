module
public import Mathlib.Topology.Sequences
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.Events.Basic
import Mathlib.Algebra.Ring.Subring.Basic

/-!
# Completeness properties for event systems

* `Events.HasCube R`: every sequence of commuting idempotents is realized by a countably
  additive system of events on Cantor space. Foundation for taking joint distributions.
* `Events.HasPasting R`: can paste elements of R along events. Foundation for functional
  calculus with countably valued functions.

Also: lift event systems along closed embeddings, `Events.pi`, permanence of both properties
under products and closed subrings.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open MeasurableSpace

open Set Filter Topology

namespace BSD.SharedCat.Events

variable {X Y Z : Type*} {m : MeasurableSpace X} [MeasurableSpace Y] [MeasurableSpace Z]
variable {R S T : Type*} [Ring R] [Ring S] [Ring T]
variable (E : Events X R) {s t : Set X}


/-- Every sequence of commuting idempotents is realized on Cantor space. -/
class HasCube (R : Type*) [Ring R] [TopologicalSpace R] : Prop where
  exists_events (a : ℕ → R) (hid : ∀ i, IsIdempotentElem (a i))
      (hc : ∀ i j, Commute (a i) (a j)) :
    ∃ F : Events (ℕ → Bool) R, F.IsCountablyAdditive ∧ ∀ i, F {x | x i = true} = a i

/-- One can paste elements along events. We multiply by events on the right. -/
class HasPasting (R : Type*) [Ring R] [TopologicalSpace R] : Prop where
  exists_paste (E : Events ℕ R) (hE : E.IsCountablyAdditive) (a : ℕ → R) :
    ∃ b : R, ∀ i, b * E {i} = a i * E {i}

variable {ι : Type*}

theorem measurableSet_bit (i : ι) : MeasurableSet {x : ι → Bool | x i = true} :=
  measurable_pi_apply (X := fun _ => Bool) i (measurableSet_singleton true)

theorem cube_generate :
    (inferInstance : MeasurableSpace (ι → Bool)) =
      generateFrom (range fun i : ι => {x : ι → Bool | x i = true}) := by
  apply le_antisymm
  · let m := generateFrom (range fun i : ι => {x : ι → Bool | x i = true})
    have h : @Measurable _ _ m MeasurableSpace.pi (id : (ι → Bool) → (ι → Bool)) :=
      measurable_pi_iff.mpr fun i => measurable_to_bool <| measurableSet_generateFrom ⟨i, rfl⟩
    exact fun _ hs => h hs
  · apply generateFrom_le
    rintro _ ⟨i, rfl⟩
    exact measurableSet_bit i

theorem map_injective (φ : R →+* S) (hφ : Function.Injective φ) :
    Function.Injective (fun E : Events X R => E.map φ) :=
  fun _ _ h => ext fun s _ => hφ <| DFunLike.congr_fun h s

theorem exists_map_eq (φ : R →+* S) (hφ : Function.Injective φ)
    (F : Events X S) (h : ∀ s, F s ∈ range φ) :
    ∃ E : Events X R, E.map φ = F := by
  choose f hf using h
  let E : Events X R :=
    { toFun := f
      not_measurable' := fun hs => hφ <| by rw [hf, map_zero, F.not_measurable hs]
      univ' := hφ <| by rw [hf, map_one, F.univ]
      compl' := fun hs => hφ <| by rw [hf, map_sub, map_one, hf, F.compl hs]
      inter' := fun hs ht => hφ <| by rw [hf, map_mul, hf, hf, F.inter hs ht] }
  exact ⟨E, DFunLike.ext _ _ hf⟩

theorem IsCountablyAdditive.exists_map_eq [TopologicalSpace S] {F : Events X S}
    (hF : F.IsCountablyAdditive)
    (φ : R →+* S) (hφ : Function.Injective φ) (hc : IsSeqClosed (range φ))
    {G : Set (Set X)} (hG : m = generateFrom G) (h : ∀ s ∈ G, F s ∈ range φ) :
    ∃ E : Events X R, E.map φ = F :=
  Events.exists_map_eq _ hφ _ (hF.all hG (fun a => a ∈ φ.range) φ.range.zero_mem h
    (fun _ => φ.range.sub_mem φ.range.one_mem) (fun _ _ => φ.range.mul_mem)
    (fun _ _ ht ha => hc ha ht))

section Transfer

variable [TopologicalSpace R] [TopologicalSpace S]

theorem map_isCountablyAdditive_iff (φ : R →+* S) (hφ : IsInducing φ) :
    (E.map φ).IsCountablyAdditive ↔ E.IsCountablyAdditive :=
  ⟨fun h _ hs hm => hφ.tendsto_nhds_iff.mpr (h hs hm), fun h => h.map φ hφ.continuous⟩

theorem HasCube.of_isEmbedding [HasCube S] (φ : R →+* S)
    (hφ : IsEmbedding φ) (hc : IsSeqClosed (range φ)) : HasCube R where
  exists_events a hid h := by
    obtain ⟨F, hF, hFa⟩ := HasCube.exists_events (φ ∘ a)
      (fun i => (hid i).map φ) (fun i j => (h i j).map φ)
    obtain ⟨E, rfl⟩ := hF.exists_map_eq φ hφ.injective hc cube_generate (by
      rintro _ ⟨i, rfl⟩
      exact ⟨_, (hFa i).symm⟩)
    exact ⟨E, (map_isCountablyAdditive_iff _ _ hφ.toIsInducing).mp hF,
      fun i => hφ.injective (hFa i)⟩

theorem HasCube.of_isClosedEmbedding [HasCube S] (φ : R →+* S)
    (hφ : IsClosedEmbedding φ) : HasCube R :=
  of_isEmbedding φ hφ.isEmbedding hφ.isClosed_range.isSeqClosed

open scoped Function in
theorem IsCountablyAdditive.hasSum_of_paste [SeparatelyContinuousMul R] [Countable ι]
    {E : Events X R} (hE : E.IsCountablyAdditive)
    {f : ι → Set X} (hf : ∀ i, MeasurableSet (f i)) (hd : Pairwise (Disjoint on f))
    (hu : (⋃ i, f i) = Set.univ) {a : ι → R} {b : R} (h : ∀ i, b * E (f i) = a i * E (f i)) :
    HasSum (fun i => a i * E (f i)) b := by
  have ht := (hE.hasSum hf hd).map (AddMonoidHom.mulLeft b) (continuous_id.const_mul b)
  change HasSum _ (b * E _) at ht
  rw [hu, E.univ, mul_one] at ht
  exact ht.congr_fun (fun i => (h i).symm)

variable [HasPasting S] [SeparatelyContinuousMul S]

theorem HasPasting.of_injective (φ : R →+* S) (hφ : Continuous φ)
    (hi : Function.Injective φ) (hc : IsSeqClosed (range φ)) : HasPasting R where
  exists_paste E hE a := by
    have h := hE.map φ hφ
    obtain ⟨b, hb⟩ := HasPasting.exists_paste _ h (φ ∘ a)
    have ht := h.hasSum_of_paste measurableSet_singleton
      (fun _ _ hij => disjoint_singleton.mpr hij) (by ext; simp) hb
    obtain ⟨x, rfl⟩ := hc (fun n => by
      apply φ.range.sum_mem
      intro i _
      exact ⟨a i * E {i}, map_mul φ _ _⟩) ht.tendsto_sum_nat
    exact ⟨x, fun i => hi <| by rw [map_mul, map_mul]; exact hb i⟩

theorem HasPasting.of_isClosedEmbedding (φ : R →+* S)
    (hφ : IsClosedEmbedding φ) : HasPasting R :=
  of_injective φ hφ.continuous hφ.injective hφ.isClosed_range.isSeqClosed

end Transfer

section Pi

variable {A : ι → Type*} [∀ i, Ring (A i)] (F : ∀ i, Events X (A i))

/-- Componentwise events in a product ring. -/
def pi : Events X (∀ i, A i) where
  toFun s i := F i s
  not_measurable' hs := funext fun i => (F i).not_measurable hs
  univ' := funext fun i => (F i).univ
  compl' hs := funext fun i => (F i).compl hs
  inter' hs ht := funext fun i => (F i).inter hs ht

@[simp] theorem pi_apply (s) (i) : pi F s i = F i s := rfl

@[simp] theorem pi_map_eval (i) : (pi F).map (Pi.evalRingHom _ i) = F i := rfl

@[simp] theorem pi_of_map_eval (E : Events X (∀ i, A i)) :
    pi (fun i => E.map (Pi.evalRingHom _ i)) = E := rfl

variable [∀ i, TopologicalSpace (A i)]

@[simp] theorem pi_isCountablyAdditive_iff :
    (pi F).IsCountablyAdditive ↔ ∀ i, (F i).IsCountablyAdditive :=
  ⟨fun h i => h.map (Pi.evalRingHom _ i) (continuous_apply i),
   fun h _ hs hm => tendsto_pi_nhds.mpr fun i => h i hs hm⟩

theorem isCountablyAdditive_iff_forall_eval (E : Events X (∀ i, A i)) :
    E.IsCountablyAdditive ↔ ∀ i, (E.map (Pi.evalRingHom _ i)).IsCountablyAdditive :=
  pi_isCountablyAdditive_iff (fun i => E.map (Pi.evalRingHom _ i))

instance [∀ i, HasCube (A i)] : HasCube (∀ i, A i) where
  exists_events a hid hc := by
    choose E hE hEa using fun i =>
      HasCube.exists_events (Pi.evalRingHom A i ∘ a)
        (fun n => (hid n).map _) (fun n m => (hc n m).map _)
    exact ⟨pi E, (pi_isCountablyAdditive_iff E).mpr hE, fun n => funext fun i => hEa i n⟩

instance [∀ i, HasPasting (A i)] : HasPasting (∀ i, A i) where
  exists_paste E hE a := by
    choose b hb using fun i =>
      HasPasting.exists_paste _ ((isCountablyAdditive_iff_forall_eval E).mp hE i)
        (Pi.evalRingHom A i ∘ a)
    exact ⟨b, fun n => funext fun i => hb i n⟩

end Pi

section Pair

variable (F : Events X S)

/-- Componentwise events in a binary product ring. -/
def pair : Events X (R × S) where
  toFun s := (E s, F s)
  not_measurable' hs := Prod.ext (E.not_measurable hs) (F.not_measurable hs)
  univ' := Prod.ext E.univ F.univ
  compl' hs := Prod.ext (E.compl hs) (F.compl hs)
  inter' hs ht := Prod.ext (E.inter hs ht) (F.inter hs ht)

@[simp] theorem pair_apply (s) : E.pair F s = (E s, F s) := rfl

@[simp] theorem pair_map_fst : (E.pair F).map (RingHom.fst _ _) = E := rfl
@[simp] theorem pair_map_snd : (E.pair F).map (RingHom.snd _ _) = F := rfl

variable [TopologicalSpace R] [TopologicalSpace S]

theorem IsCountablyAdditive.pair {E : Events X R} {F : Events X S}
    (hE : E.IsCountablyAdditive) (hF : F.IsCountablyAdditive) :
    (E.pair F).IsCountablyAdditive :=
  fun _ hs hm => (hE hs hm).prodMk_nhds (hF hs hm)

@[simp] theorem pair_isCountablyAdditive_iff :
    (E.pair F).IsCountablyAdditive ↔ E.IsCountablyAdditive ∧ F.IsCountablyAdditive :=
  ⟨fun h => ⟨h.map (RingHom.fst _ _) continuous_fst, h.map (RingHom.snd _ _) continuous_snd⟩,
    fun h => h.1.pair h.2⟩

instance [HasCube R] [HasCube S] : HasCube (R × S) where
  exists_events a hid hc := by
    obtain ⟨E, hE, hEa⟩ := HasCube.exists_events (RingHom.fst _ _ ∘ a)
      (fun n => (hid n).map _) (fun n m => (hc n m).map _)
    obtain ⟨F, hF, hFa⟩ := HasCube.exists_events (RingHom.snd _ _ ∘ a)
      (fun n => (hid n).map _) (fun n m => (hc n m).map _)
    exact ⟨E.pair F, hE.pair hF, fun n => Prod.ext (hEa n) (hFa n)⟩

instance [HasPasting R] [HasPasting S] : HasPasting (R × S) where
  exists_paste E hE a := by
    obtain ⟨b, hb⟩ := HasPasting.exists_paste _
      (hE.map (RingHom.fst _ _) continuous_fst) (Prod.fst ∘ a)
    obtain ⟨c, hc⟩ := HasPasting.exists_paste _
      (hE.map (RingHom.snd _ _) continuous_snd) (Prod.snd ∘ a)
    exact ⟨(b, c), fun n => Prod.ext (hb n) (hc n)⟩

end Pair

end BSD.SharedCat.Events

end OAI.NumberTheory.BirchSwinnertonDyer
