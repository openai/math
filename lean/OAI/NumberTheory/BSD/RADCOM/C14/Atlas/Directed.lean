module

public import OAI.NumberTheory.ShaFiniteness.Flags.Sub
public import OAI.NumberTheory.ShaFiniteness.Flags.Push

/-!
# Directed rank lattices and their completed limit

Here definitions and the universal property. See `DirectedExist` for existence.
-/

@[expose] public section
noncomputable section
open OAI.NumberTheory.HeckeWeil.AR OAI.NumberTheory.ShaFiniteness

namespace OAI.NumberTheory.BSD.RADCOM

/-- System of rank lattices with rank-preserving embeddings. -/
structure RankDir {ι : Type*} [Preorder ι] (L : ι → Type*) [∀ i, RankLat (L i)] where
  up : ∀ i j, L i → L j
  embed {i j} : i ≤ j → Embed 1 (up i j)
  self (i x) : up i i x = x
  trans {i j k} : i ≤ j → j ≤ k → ∀ x, up j k (up i j x) = up i k x

namespace RankDir
variable {ι : Type*} [Preorder ι] {L : ι → Type*} [∀ i, RankLat (L i)] (D : RankDir L)

/-- A cocone. -/
structure Scene (M : Type*) [RankLat M] where
  inc : ∀ i, L i → M
  embed (i) : Embed 1 (inc i)
  up {i j} : i ≤ j → ∀ x, inc j (D.up i j x) = inc i x

/-- A cocone with dense union. -/
structure Horizon (M : Type*) [RankLat M] extends D.Scene M where
  dense : Dense {x | ∃ i, x ∈ Set.range (inc i)}

variable {D} {M N : Type*} [RankLat M] [RankLat N]

namespace Scene
variable (H : D.Scene M)

def region (s : Set ι) : Set M := {x | ∃ i ∈ s, x ∈ Set.range (H.inc i)}

theorem region_mono : Monotone H.region := by
  rintro s t h x ⟨i, hi, hx⟩
  exact ⟨i, h hi, hx⟩

/-- Closed region associated to a sub-diagram. -/
def closed (s : Set ι) (hs : s.Nonempty) (dir : DirectedOn (· ≤ ·) s) :
    CompleteSublattice M :=
  .ofClosed (closure (H.region s))
    (subset_closure ⟨_, hs.some_mem, _, (H.embed _).toPush.bot⟩)
    (subset_closure ⟨_, hs.some_mem, _, (H.embed _).top⟩)
    (fun _ _ hx hy => map_mem_closure₂ continuous_sup hx hy (by
      rintro _ ⟨i, hi, x, rfl⟩ _ ⟨j, hj, y, rfl⟩
      obtain ⟨k, hk, a, b⟩ := dir i hi j hj
      rw [← H.up a, ← H.up b, ← (H.embed _).sup]
      exact ⟨k, hk, _, rfl⟩))
    (fun _ _ hx hy => map_mem_closure₂ continuous_inf hx hy (by
      rintro _ ⟨i, hi, x, rfl⟩ _ ⟨j, hj, y, rfl⟩
      obtain ⟨k, hk, a, b⟩ := dir i hi j hj
      rw [← H.up a, ← H.up b, ← (H.embed _).inf]
      exact ⟨k, hk, _, rfl⟩))
    isClosed_closure

end Scene

namespace Horizon
variable [IsDirectedOrder ι] (H : D.Horizon M)

theorem dense_tail (a : ι) : Dense (H.region (Set.Ici a)) := by
  apply H.dense.mono
  rintro _ ⟨i, x, rfl⟩
  obtain ⟨k, ha, hi⟩ := directed_of (· ≤ ·) a i
  exact ⟨k, ha, _, H.up hi x⟩

theorem ind (a : ι) {p : M → Prop} (closed : IsClosed {x | p x})
    (step : ∀ i, a ≤ i → ∀ x, p (H.inc i x)) (x : M) : p x :=
  closure_minimal (by rintro _ ⟨i, hi, y, rfl⟩; exact step _ hi y)
    closed (H.dense_tail a x)

theorem ind₂ (a : ι) {p : M → M → Prop} (closed : IsClosed {z : M × M | p z.1 z.2})
    (step : ∀ i, a ≤ i → ∀ x y, p (H.inc i x) (H.inc i y)) (x y : M) : p x y := by
  refine (H.dense_tail a).denseRange_val.induction_on₂ closed ?_ x y
  rintro ⟨_, i, hi, x, rfl⟩ ⟨_, j, hj, y, rfl⟩
  change p (H.inc i x) (H.inc j y)
  obtain ⟨k, ik, jk⟩ := directed_of (· ≤ ·) i j
  rw [← H.up ik, ← H.up jk]
  exact step _ (le_trans hi ik) _ _

theorem extend (a : ι) (f : ∀ i, L i → N) (e : ∀ i, a ≤ i → Embed 1 (f i))
    (up : ∀ i j, a ≤ i → i ≤ j → ∀ x, f j (D.up i j x) = f i x) :
    ∃ g : M → N, Embed 1 g ∧ ∀ i, a ≤ i → ∀ x, g (H.inc i x) = f i x := by
  let s := H.region (Set.Ici a)
  have ex (y : s) : ∃ z, ∃ i, a ≤ i ∧ ∃ x, H.inc i x = y.1 ∧ f i x = z := by
    obtain ⟨i, hi, x, hx⟩ := y.2
    exact ⟨_, i, hi, x, hx, rfl⟩
  choose h hh using ex
  have dist_h (z : s) (j) (hj : a ≤ j) (y) :
      dist (h z) (f j y) = dist z.1 (H.inc j y) := by
    obtain ⟨i, hi, x, hx, fx⟩ := hh z
    obtain ⟨k, ik, jk⟩ := directed_of (· ≤ ·) i j
    rw [← hx, ← fx, ← H.up ik, ← H.up jk, ← up _ _ hi ik, ← up _ _ hj jk,
      (H.embed k).dist_eq, (e k (hi.trans ik)).dist_eq]
  have iso : Isometry h := by
    refine .of_dist_eq fun x y => ?_
    obtain ⟨i, hi, z, hz, fz⟩ := hh y
    rw [← fz, dist_h _ i hi, hz]
    rfl
  let d := H.dense_tail a
  let g := d.extend h
  have cont : Continuous g := (d.uniformContinuous_extend iso.uniformContinuous).continuous
  have eq (i) (hi : a ≤ i) (x) : g (H.inc i x) = f i x := by
    let u : s := ⟨_, i, hi, x, rfl⟩
    refine (d.extend_eq iso.continuous u).trans (dist_eq_zero.mp ?_)
    rw [dist_h _ i hi]
    exact dist_self _
  have inf : ∀ x y, g (x ⊓ y) = g x ⊓ g y := by
    refine H.ind₂ a (isClosed_eq (cont.comp continuous_inf)
      ((cont.comp continuous_fst).inf (cont.comp continuous_snd))) ?_
    intro i hi x y
    rw [← (H.embed i).inf, eq i hi, eq i hi, eq i hi, (e i hi).inf]
  refine ⟨g, {
    nonneg := zero_le_one
    top := by rw [← (H.embed a).top, eq a le_rfl, (e a le_rfl).top]
    inf := inf
    mono := fun x y h => inf_eq_left.mp (by rw [← inf, inf_eq_left.mpr h])
    len_eq := ?_ }, eq⟩
  refine H.ind a (isClosed_eq (continuous_len.comp cont)
    (continuous_const.mul continuous_len)) ?_
  intro i hi x
  rw [eq i hi, (H.embed i).len_eq, (e i hi).len_eq, one_mul, one_mul]

theorem auto (a : ι) (f : ∀ i, L i → M) (e : ∀ i, a ≤ i → Embed 1 (f i))
    (up : ∀ i j, a ≤ i → i ≤ j → ∀ x, f j (D.up i j x) = f i x)
    (onto : ∀ i, a ≤ i → ∀ x, ∃ j, a ≤ j ∧ H.inc i x ∈ Set.range (f j)) :
    ∃ g : RIso M M, ∀ i, a ≤ i → ∀ x, g (H.inc i x) = f i x := by
  obtain ⟨g, hg, eq⟩ := H.extend a f e up
  have iso : Isometry g := .of_dist_eq fun _ _ => by rw [hg.dist_eq, one_mul]
  have surj : ∀ x, x ∈ Set.range g := by
    refine H.ind a iso.isClosedEmbedding.isClosed_range ?_
    intro i hi x
    obtain ⟨j, hj, y, hy⟩ := onto i hi x
    exact ⟨_, (eq j hj y).trans hy⟩
  refine ⟨{
    toOrderIso := {
      toEquiv := Equiv.ofBijective g ⟨iso.injective, surj⟩
      map_rel_iff' := ?_
    }
    len_eq := fun x => (hg.len_eq x).trans (one_mul _)
  }, eq⟩
  intro x y
  change g x ≤ g y ↔ x ≤ y
  rw [← inf_eq_left, ← hg.inf, iso.injective.eq_iff, inf_eq_left]

end Horizon
end RankDir
end OAI.NumberTheory.BSD.RADCOM
