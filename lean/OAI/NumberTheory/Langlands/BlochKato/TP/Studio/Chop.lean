module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Scale.Batch
public import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.HD

/-!
# Row-dependent twists and chopping
-/

open OAI.NumberTheory.Langlands.BlochKato

variable {epochIndex : Unit} [epoch : TP.Epoch epochIndex]

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Studio

open Filter Scale

variable {R : Type} [Ring R]

variable {I : Batch} {X A : Type} [Reel X I A]

/-- Row data are locally constant for mixing by `f`. -/
abbrev Laid (f : I.Mix) (x : X) : Prop := Batch.Flat f (rows x)

/-- A whole set of labels is constant along `f`. -/
def Spread (f : I.Mix) (s : Set X) : Prop := ∀ x ∈ s, Laid f x

theorem Draw.laid {x : X} {r} (h : Draw x r) (f : I.Mix) :
    Laid f x ↔ ∀ᶠ n in uf.f, ∀ i j, f.val n i j ≠ 0 → r n i = r n j := by
  unfold Laid
  rw [h.rows_eq, Batch.flat_cls]

namespace Slices

@[scoped ultra_rule] theorem laid_iff {x : X} {r} (h : Draw x r) (f : I.Mix) :
    Laid f (reel h) ↔ ∀ᶠ n in uf.f, ∀ i j, f.val n i j ≠ 0 → r n i = r n j :=
  h.laid f

end Slices

open scoped Slices

namespace Laid

variable {x : X} {f g : I.Mix}

theorem mul (h : Laid f x) (k : Laid g x) : Laid (f*g) x := Batch.Flat.mul h k

theorem diag (z hz) : Laid (I.diag z hz) x := Batch.Flat.diag z hz

theorem e : Laid I.e x := Batch.Flat.e


theorem of_all (h : Laid I.all x) (f : I.Mix) : Laid f x := Batch.Flat.of_all h f

variable {Y B : Type} [Reel Y I B]

theorem image (h : Laid f x) {y : Y} (w : A → B)
    (k : Draw y fun n i => w (reps x n i)) : Laid f y :=
  (k.laid f).mpr (h.mono fun _ hi i j hij => congrArg w (hi i j hij))

section

variable [AddCommGroup X] [AddCommGroup A] [ReelAdd X I A] {y : X}

theorem zero : Laid f (0 : X) := by
  ultra
  simp

theorem add (h : Laid f x) (k : Laid f y) : Laid f (x+y) := by
  ultra [h, k] with n h k i j s
  rw [h i j s, k i j s]

theorem neg (h : Laid f x) : Laid f (-x) := by
  ultra [h] with n h i j s
  rw [h i j s]

theorem sub (h : Laid f x) (k : Laid f y) : Laid f (x-y) := by
  rw [sub_eq_add_neg]
  exact h.add k.neg

end

variable {K : Type} [Group K] [TopologicalSpace K] [IsTopologicalGroup K]
  [CompactSpace K] [MeasurableSpace K] [BorelSpace K]

theorem mark {a : HP I K} (h : Laid f a) (j) :
    Laid f (mark j a : HD I K) :=
  h.image (Studio.mark j) ((draw a).mark j)

theorem seam {a : HS I K} (h : Laid f a) (j k) :
    Laid f (seam j k a : HD I K) :=
  h.image (Studio.seam j k) ((draw a).seam j k)

end Laid

namespace Spread

variable {f g : I.Mix} {s t : Set X} {x : X}

theorem empty : Spread f (∅ : Set X) := by simp [Spread]

theorem insert (h : Laid f x) (k : Spread f s) : Spread f (insert x s) := by
  rintro _ (rfl|h')
  · exact h
  · exact k _ h'

theorem singleton (h : Laid f x) : Spread f {x} :=
  fun _ e => (Set.mem_singleton_iff.mp e).symm ▸ h

theorem sub (h : Spread f s) (k : t ⊆ s) : Spread f t :=
  fun x hx => h x (k hx)

theorem mul (h : Spread f s) (k : Spread g s) : Spread (f*g) s :=
  fun x hx => (h x hx).mul (k x hx)

theorem e : Spread I.e s := fun _ _ => .e

theorem diag (z hz) : Spread (I.diag z hz) s := fun _ _ => .diag z hz

theorem of_all (h : Spread I.all s) (f : I.Mix) : Spread f s :=
  fun x hx => (h x hx).of_all f

end Spread

variable {K : Type} [Group K] [TopologicalSpace K] [IsTopologicalGroup K]
  [CompactSpace K] [MeasurableSpace K] [BorelSpace K]

/-- Disjoint cell decomposition of one mark, indexed by each block of rows. -/
structure Chop (p : I.Blocks) (A a : HP I K) : Prop where
  nonneg : 0 ≤ a
  smaller : a ≤ A
  apart : a ⊓ (A-a) = 0
  total : ∀ᶠ n in uf.f, ∀ i,
    (∑ j with p.pick n j = p.pick n i, reps a n j) = reps A n i
  split : ∀ᶠ n in uf.f, ∀ i j, i ≠ j → p.pick n i = p.pick n j →
    reps a n i ⊓ reps a n j = 0

namespace Chop

variable {p : I.Blocks} {a b : HP I K}

theorem laid (h : Chop p b a) : Laid p.ν b := by
  rw [(draw b).laid]
  filter_upwards [h.total] with n hn i j hij
  have e : p.pick n i = p.pick n j := by simpa using hij
  rw [← hn, ← hn, e]

theorem inf_sum_of_zero {P : Type} [AddCommGroup P] [Lattice P] [IsOrderedAddMonoid P]
    {ι : Type} {s : Finset ι} {x : P} {f : ι → P} (hx : 0 ≤ x)
    (h : ∀ i ∈ s, x ⊓ f i = 0) : x ⊓ (∑ i ∈ s, f i) = 0 := by
  classical
  induction s using Finset.induction with
  | empty => simpa
  | @insert i s hi ih =>
    specialize ih (fun j hj => h j (Finset.mem_insert_of_mem hj))
    have hz := ih.ge.trans inf_le_right
    have hy := h i (Finset.mem_insert_self ..)
    have hy' := hy.ge.trans inf_le_right
    rw [Finset.sum_insert hi]
    refine le_antisymm ?_ (le_inf hx (add_nonneg hy' hz))
    refine le_trans (le_inf inf_le_left ?_) hy.le
    calc
      _ ≤ (f i + x) ⊓ (f i + ∑ j ∈ s, f j) :=
        inf_le_inf (le_add_of_nonneg_left hy') le_rfl
      _ = _ := by rw [← add_inf, ih, add_zero]

theorem make {f g} (ha : Draw a f) (hb : Draw b g)
    (h : ∀ᶠ n in uf.f,
      (∀ i, 0 ≤ f n i) ∧
      (∀ i, (∑ j with p.pick n j = p.pick n i, f n j) = g n i) ∧
      (∀ i j, i ≠ j → p.pick n i = p.pick n j → f n i ⊓ f n j = 0)) :
    Chop p b a := by
  have hk : a ⊓ (b-a) = 0 := by
    rw [(ha.inf (hb.sub ha)).eq draw_zero]
    filter_upwards [h] with n hn i
    let s := Finset.univ.filter (fun j => p.pick n j = p.pick n i)
    have hi : i ∈ s := by simp [s]
    rw [← hn.2.1, ← Finset.sum_erase_eq_sub hi]
    refine inf_sum_of_zero (hn.1 i) (fun j hj => ?_)
    obtain ⟨hji, hs⟩ := Finset.mem_erase.mp hj
    exact hn.2.2 i j hji.symm (Finset.mem_filter.mp hs).2.symm
  refine ⟨hk.ge.trans inf_le_left, sub_nonneg.mp (hk.ge.trans inf_le_right), hk, ?_, ?_⟩
  · filter_upwards [h, ha.eventually, hb.eventually] with n hn hf hg
    simpa only [hf, hg] using hn.2.1
  · filter_upwards [h, ha.eventually] with n hn hf
    simpa only [hf] using hn.2.2

end Chop
end OAI.NumberTheory.Langlands.BlochKato.TP.Studio
