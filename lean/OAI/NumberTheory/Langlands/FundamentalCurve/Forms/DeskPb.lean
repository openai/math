module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Forms.Desk.DeskBaire

/-!
# Power boundedness

In any window a scalar is power bounded iff its powers are cleared into
the strict chart by a common key.
-/

@[expose] public section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Forms

open Filter

lemma Mask.Packable.mul {R : Type} [CommRing R] {ι : Type} {x : ι → R} {m : Mask R}
    (h : m.Packable x) (b : R) : m.Packable (fun i => b*x i) := by
  obtain ⟨c,h⟩ := h
  refine ⟨c,h.1,fun s l hs hl => ?_⟩
  obtain ⟨a,ha⟩ := h.2 s l hs hl
  refine ⟨b*a,fun n => ?_⟩
  rw [mul_left_comm, ha, mul_left_comm]
  cases l n <;> simp

variable {k : Type} [Field k]

namespace Desk

lemma packable {X : Desk k} [X.Geared] (x : ℕ → X.R) (I)
    (hI : ∀ n, x n ∈ X.B.word I) (hs : ∀ n, X.strict (x n)) :
    ∃ m, X.d.Trusted m ∧ m.Packable x := by
  obtain ⟨m,hm,h⟩ := X.gear.marked.pack I
  refine ⟨m,hm,(fun n => max 1 (X.s.height (X.act (x n)))), h _ _ 1 hI hs
    (fun _ => le_max_left ..) (fun _ => ?_)⟩
  rw [one_mul]; exact le_max_right ..

namespace Window

variable [Points k] {X : Desk k} [X.Geared] (V : X.Window)

lemma pb_of_powers {a x} (ha : V.Key a)
    (h : ∀ n : ℕ, a*x^n ∈ V.base) : x ∈ V.dec.pb := by
  obtain ⟨w,hw,he⟩ := ha.mem
  change V.map w = a at he
  subst a
  have hx n : ∃ z, X.strict z ∧ V.map z = V.map w * x^n := h n
  choose z hz he using hx
  obtain ⟨I,hI,hi⟩ := V.retrace_holding x w
  have hf : ∀ᶠ c in X.fuse I, ∀ n, c.f.map (z n) ∈ X.B.word c.J :=
    eventually_countable_forall.mpr fun n => Shadow.Stage.map_coalesce ..
  obtain ⟨c,hc⟩ := hf.exists
  obtain ⟨j,hj,hjx⟩ := hi c
  have hf' n : c.f.map (z n) = z n := by
    apply V.map_injective
    rw [← hj.map, he, map_mul, hj.fixed hI, map_pow, hjx]
  obtain ⟨m,hm,hp⟩ := packable z c.J (fun n => by rw [← hf' n]; exact hc n) hz
  apply V.dec.pb_pack (V.ok.trusted hm)
  obtain ⟨u,hu⟩ := ha.unit
  convert (hp.map V.map.hom.toRingHom).mul (↑u⁻¹) using 1
  funext n
  change _ = ↑u⁻¹ * V.map (z n)
  rw [he, ← hu]
  simp

lemma base_le : V.base ≤ V.dec.pb := fun _ hx =>
  V.pb_of_powers V.key_one fun n => mul_mem (one_mem _) (pow_mem hx n)

structure Shelf (A : Subalgebra k V.S) : Prop where
  le : V.base ≤ A
  bounded : ∃ a, V.Key a ∧ ∀ x ∈ A, a*x ∈ V.base

lemma shelf_base : V.Shelf V.base :=
  ⟨le_rfl, 1, V.key_one, by simp⟩

def Extensible (x : V.S) : Prop :=
  ∀ A, V.Shelf A → ∃ B, V.Shelf B ∧ A ≤ B ∧ x ∈ B

lemma extensible_of_powers {a x} (ha : V.Key a)
    (h : ∀ n : ℕ, a*x^n ∈ V.base) : V.Extensible x := by
  intro A hA
  obtain ⟨b,hb,hb'⟩ := hA.bounded
  let M t := ∀ y ∈ A, ∀ n : ℕ, t * (y * x^n) ∈ V.base
  have hm : M (a*b) := by
    intro y hy n
    rw [show a*b*(y*x^n) = (a*x^n)*(b*y) from by ring]
    exact mul_mem (h _) (hb' _ hy)
  have stable (t) (ht : t ∈ A) (s) (hs : M s) : M (s*t) := by
    intro y hy n
    rw [mul_assoc, ← mul_assoc t]
    exact hs _ (mul_mem ht hy) _
  let B : Subalgebra k V.S := {
    carrier := {t | ∀ s, M s → M (s*t)}
    algebraMap_mem' c := stable _ (A.algebraMap_mem _)
    add_mem' := fun ht ht' s hs y hy n => by
      rw [mul_add, add_mul]
      exact add_mem (ht s hs y hy n) (ht' s hs y hy n)
    mul_mem' := fun ht ht' s hs => by
      rw [← mul_assoc]; exact ht' _ (ht s hs) }
  have hab : A ≤ B := stable
  refine ⟨B, ⟨hA.le.trans hab, _, ha.mul hb, ?_⟩, hab, ?_⟩
  · intro t ht
    simpa using ht _ hm 1 (one_mem _) 0
  · intro s hs y hy n
    rw [mul_assoc, mul_left_comm x, ← pow_succ']
    exact hs _ hy _

variable [HaveComponent k] [ClockRead k]

lemma extensible {x} (hx : x ∈ V.dec.pb) : V.Extensible x := by
  induction hx using Algebra.adjoin_induction with
  | mem x hx =>
    rcases hx with e | ⟨m,hm,h⟩
    · obtain ⟨a,ha,he⟩ := V.key x
      apply V.extensible_of_powers ha
      rintro (_ | n)
      · simpa using ha.mem
      · rwa [e.pow_succ_eq]
    obtain ⟨a,ha,h'⟩ := V.packable_key hm h
    exact V.extensible_of_powers ha h'
  | algebraMap => exact fun A hA => ⟨_,hA,le_rfl,A.algebraMap_mem _⟩
  | add _ _ _ _ ih jh =>
    intro A hA
    obtain ⟨_,hB,hb,hx⟩ := ih A hA
    obtain ⟨_,hC,hc,hy⟩ := jh _ hB
    exact ⟨_,hC,hb.trans hc,add_mem (hc hx) hy⟩
  | mul _ _ _ _ ih jh =>
    intro A hA
    obtain ⟨_,hB,hb,hx⟩ := ih A hA
    obtain ⟨_,hC,hc,hy⟩ := jh _ hB
    exact ⟨_,hC,hb.trans hc,mul_mem (hc hx) hy⟩

lemma pb_iff {x} : x ∈ V.dec.pb ↔ ∃ a, V.Key a ∧ ∀ n : ℕ, a*x^n ∈ V.base := by
  refine ⟨fun hx => ?_, by rintro ⟨_,ha,h⟩; exact V.pb_of_powers ha h⟩
  obtain ⟨A,hA,_,h⟩ := V.extensible hx _ V.shelf_base
  obtain ⟨_,ha,hb⟩ := hA.bounded
  exact ⟨_,ha,fun _ => hb _ (pow_mem h _)⟩

lemma shelf_finite {s : Set V.S} (hs : s.Finite) (h : s ⊆ V.dec.pb) :
    ∃ A, V.Shelf A ∧ s ⊆ A := by
  induction s,hs using Set.Finite.induction_on with
  | empty => exact ⟨_, V.shelf_base, Set.empty_subset _⟩
  | @insert x s _ _ ih =>
    obtain ⟨_,hA,h'⟩ := ih ((Set.subset_insert ..).trans h)
    obtain ⟨_,hB,hb,hx⟩ := V.extensible (h (Set.mem_insert _ _)) _ hA
    exact ⟨_,hB,Set.insert_subset hx (h'.trans hb)⟩
