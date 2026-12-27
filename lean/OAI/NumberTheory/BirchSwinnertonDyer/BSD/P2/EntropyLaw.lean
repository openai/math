module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Protocol
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Sensor

/-!
Entropy inequality for the sensors of a family of flags,
weighted by size of intersections. Quantifying over arbitrary sectors
no worse than indexing by the sensors themselves (`sectors`).
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2
open SharedCat Filter Topology

universe u

variable {L : Type u} [CompleteLattice L] [MetricSpace L] [LengthLattice L] [CompleteSpace L]
variable {α : Type*}

/-- Inequality for general protocols and the full set of sensors. -/
structure EntropyLaw (v : α → Score L) : Prop where
  holds : EntropyIneq fun A : Finset {x // IsSensor v x} => size (A.inf Subtype.val)

variable {v : α → Score L}
variable {S T : Type*}

namespace EntropyIneq

/-- Adjoin the same sector to every input assignment and every predictor set.
It can predict all outputs, since it knows all inputs. -/
theorem addSector [DecidableEq S] {w : Finset S → ℝ} (h : EntropyIneq w) (s : S) :
    EntropyIneq fun A => w (insert s A) := by
  intro I O _ _ _ A B X Y _ p y hpos hnorm inj pred
  apply h (fun i => insert s (A i)) (fun o => insert s (B o)) _ _ p y hpos hnorm inj
  intro o t ht x x' know
  rcases Finset.mem_insert.mp ht with rfl | ht
  · have he : x = x' := funext fun i => know i (Finset.mem_insert_self _ _)
    simp [he]
  · exact pred o t ht x x' (fun i hi => know i (Finset.mem_insert_of_mem hi))

theorem mul {w : Finset S → ℝ} (h : EntropyIneq w) {c : ℝ} (hc : 0 ≤ c) :
    EntropyIneq fun A => c * w A := by
  intro I O _ _ _ A B X Y _ p y hpos hnorm inj pred
  simpa only [mul_assoc, ← Finset.mul_sum] using
    mul_le_mul_of_nonneg_left (h A B X Y p y hpos hnorm inj pred) hc

theorem sum [Fintype T] {w : T → Finset S → ℝ}
    (h : ∀ t, EntropyIneq (w t)) :
    EntropyIneq fun A => ∑ t, w t A := by
  intro I O _ _ _ A B X Y _ p y hpos hnorm inj pred
  simp only [Finset.sum_mul]
  rw [Finset.sum_comm, Finset.sum_comm (s := Finset.univ (α := O))]
  exact Finset.sum_le_sum fun t _ => h t A B X Y p y hpos hnorm inj pred

theorem closed : IsClosed {w : Finset S → ℝ | EntropyIneq w} := by
  simp only [EntropyIneq, _root_.Set.ofPred_forall]
  repeat' apply isClosed_iInter; intro
  apply isClosed_le <;> fun_prop

theorem of_tendsto {w : Finset S → ℝ} {W : T → Finset S → ℝ} {F : Filter T} [F.NeBot]
    (h : ∀ A, Tendsto (fun i => W i A) F (𝓝 (w A))) (hW : ∀ᶠ i in F, EntropyIneq (W i)) :
    EntropyIneq w :=
  closed.mem_of_tendsto (tendsto_pi_nhds.mpr h) hW

end EntropyIneq

lemma EntropyIneq.sectors [DecidableEq T] {w : Finset T → ℝ}
    (h : EntropyIneq w) (f : S → T) : EntropyIneq fun A => w (A.image f) := by
  intro I O _ _ _ A B X Y _ p y hpos hnorm inj pred
  apply h (fun i => (A i).image f) (fun o => (B o).image f) _ _ p y hpos hnorm inj
  intro o t ht x z know
  obtain ⟨s, hs, rfl⟩ := Finset.mem_image.mp ht
  exact pred o s hs x z (fun i hi => know i (Finset.mem_image_of_mem _ hi))

theorem EntropyLaw.sectors (h : EntropyLaw v)
    (x : S → L) (hx : ∀ s, IsSensor v (x s)) :
    EntropyIneq fun A => size (A.inf x) := by
  classical
  simpa only [Finset.inf_image] using!
    @EntropyIneq.sectors _ _ _ _ (@EntropyLaw.holds _ _ _ _ _ _ _ h) (fun s => ⟨_, hx s⟩)

namespace EntropyLaw

theorem terms (h : EntropyLaw v) :
    EntropyIneq fun A : Finset (Term α) => size (A.inf fun e => (e.eval v).level 0) :=
  h.sectors _ (fun e => IsSensor.level v e 0)

theorem of_terms
    (h : EntropyIneq fun A : Finset (Term α) => size (A.inf fun e => (e.eval v).level 0)) :
    EntropyLaw v := by
  classical
  constructor
  choose e he using fun x : {x // IsSensor v x} => x.prop.seq
  refine @EntropyIneq.of_tendsto _ _ _ _ atTop _ ?_
    (Eventually.of_forall fun n => @EntropyIneq.sectors _ _ _ _ @h (fun x => e x n))
  intro A
  simp only [Finset.inf_image]
  exact continuous_size.continuousAt.tendsto.comp
    (Tendsto.finset_inf_nhds_apply (fun i _ => he i))

theorem inherit {w : S → Score L} (h : EntropyLaw v)
    (hw : ∀ s, Readable v (w s)) : EntropyLaw w :=
  ⟨h.sectors _ (fun x => x.prop.transfer hw)⟩

theorem reindex (h : EntropyLaw v) (f : S → α) : EntropyLaw (v ∘ f) :=
  h.inherit (fun _ => .atom _ _)

theorem clipped (h : EntropyLaw v)
    (c : L) (hc : IsSensor v c) (x : S → L) (hx : ∀ s, IsSensor v (x s)) :
    EntropyIneq fun A => size (c ⊓ A.inf x) := by
  classical
  simpa only [Finset.inf_insert, Finset.inf_image] using!
    @EntropyIneq.sectors _ _ _ _
      (@EntropyIneq.addSector _ _ _ (@EntropyLaw.holds _ _ _ _ _ _ _ h) ⟨_, hc⟩)
      (fun s => ⟨_, hx s⟩)

variable {K : Type*} [CompleteLattice K] [MetricSpace K] [LengthLattice K] [CompleteSpace K]

/-- Embed a smaller object preserving meets and sensors; the top may map
to any sensor. -/
theorem via (h : EntropyLaw v) {w : S → Score K}
    (f : K → L)
    (hs : ∀ a, IsSensor w a → IsSensor v (f a))
    (hi : ∀ a b, f (a ⊓ b) = f a ⊓ f b)
    (hl : ∀ a, size (f a) = size a) : EntropyLaw w := by
  classical
  constructor
  have hf (A : Finset {x // IsSensor w x}) :
      f ⊤ ⊓ A.inf (fun a => f a.val) = f (A.inf Subtype.val) := by
    induction A using Finset.induction with
    | empty => simp
    | insert a A _ ih =>
      rw [Finset.inf_insert, Finset.inf_insert, hi, ← ih, inf_left_comm]
  intro I O _ _ _ A B
  simpa only [hf, hl] using!
    @clipped _ _ _ _ _ _ _ {x // IsSensor w x}
      h _ (hs _ (.top _)) (fun a => f a.val) (fun a => hs _ a.prop) _ _ _ _ _ A B

end EntropyLaw

open Finset

theorem EntropyLaw.of_finite
    (h : ∀ (S : Type) [Finite S] (x : S → L), (∀ i, IsSensor v (x i)) →
      EntropyIneq fun A => size (A.inf x)) : EntropyLaw v := by
  constructor
  classical
  intro I O _ _ _ A B X Y _ p y hp hn inj pred
  let U := univ.biUnion A ∪ univ.biUnion B
  let S := Fin (Fintype.card ↥U)
  let g := (Fintype.equivFin ↥U).symm
  let f := fun s : S => (g s).val
  let cut := fun P => univ.filter fun s => f s ∈ (P : Finset _)
  have e := h S (fun s => (f s).val) (fun s => (f s).prop)
    (cut ∘ A) (cut ∘ B) X Y p y hp hn inj (fun o s hs x z know =>
      pred o (f s) (mem_filter.mp hs).2 x z
        (fun i hi => know i (mem_filter.mpr ⟨mem_univ _,hi⟩)))
  have back (P) (h : P ⊆ U) :
      (cut P).inf (fun s => (f s).val) = P.inf Subtype.val := by
    have : (cut P).image f = P := by
      ext z
      simp only [cut,mem_image,mem_filter,mem_univ,true_and]
      constructor
      · rintro ⟨_,hz,rfl⟩; exact hz
      · intro hz
        obtain ⟨s,hs⟩ := g.surjective ⟨z,h hz⟩
        have : f s = z := congrArg Subtype.val hs
        exact ⟨s,by rwa [this],this⟩
    change (cut P).inf (Subtype.val ∘ f) = _
    rw [← Finset.inf_image,this]
  have ha i : A i ⊆ U := fun _ hx =>
    mem_union_left _ <| mem_biUnion.mpr ⟨i,mem_univ _,hx⟩
  have hb o : B o ⊆ U := fun _ hx =>
    mem_union_right _ <| mem_biUnion.mpr ⟨o,mem_univ _,hx⟩
  simpa only [Function.comp_apply, back _ (ha _), back _ (hb _)] using e

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2
