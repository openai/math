module

public import OAI.NumberTheory.ShaFiniteness.Flags.Maps
public import OAI.NumberTheory.ShaFiniteness.Flags.Basis

import OAI.NumberTheory.BSD.C05.Var.Call.RankCompletion
import OAI.NumberTheory.ShaFiniteness.Flags.Push

/-!
# Directed colimits of rank lattices

We need a single rank lattice containing a directed family of
sublattices, with a universal property to extend families of maps.
The structure maps scale length, and lengths are compared using
positive normalizations.

For existence: eventually compatible families are a bounded lattice
with a valuation (stabilized normalized length); its separated
completion has the desired property.
-/

noncomputable section
open OAI.NumberTheory.ShaFiniteness OAI.NumberTheory.HeckeWeil.AR Filter Topology

namespace OAI.NumberTheory.BSD
universe u v

/-- A directed system of rank lattices with scale factors (>0).
`scale` is the factor by which one multiplies local lengths to
compare them. -/
public structure RankNet (ι : Type u) [Preorder ι] where
  A : ι → Type v
  [rank (i) : RankLat (A i)]
  scale : ι → ℝ
  pos (i) : 0 < scale i
  up {i j} : i ≤ j → A i → A j
  embed {i j} (h : i ≤ j) : Embed (scale i / scale j) (up h)
  up_up {i j k} (h : i ≤ j) (g : j ≤ k) (x) : up g (up h x) = up (h.trans g) x

attribute [instance] RankNet.rank

namespace RankNet

variable {ι : Type u} [Preorder ι] (N : RankNet.{u, v} ι)

/-- Separated completion of the directed union. -/
public structure Limit where
  L : Type (max u v)
  [rank : RankLat L]
  incl (i) : N.A i → L
  embed (i) : Embed (N.scale i) (incl i)
  incl_up {i j} (h : i ≤ j) (x) : incl j (N.up h x) = incl i x
  dense : Dense (⋃ i, Set.range (incl i))

attribute [instance] Limit.rank

public theorem scale_len_up {i j} (h : i ≤ j) (x) :
    N.scale j * len (N.up h x) = N.scale i * len x := by
  rw [(N.embed h).len_eq, ← mul_assoc, mul_div_cancel₀ _ (N.pos j).ne']

public theorem inj_up {i j} (h : i ≤ j) : Function.Injective (N.up h) :=
  (N.embed h).injective (div_pos (N.pos _) (N.pos _))

@[simp] public theorem up_self {i} (x) : N.up (le_refl i) x = x :=
  N.inj_up le_rfl (N.up_up _ _ _)

section

/-- Eventually compatible families. -/
def families : Sublattice (∀ i, N.A i) where
  carrier := {x | ∀ᶠ i in atTop, ∀ j (h : i ≤ j), N.up h (x i) = x j}
  supClosed' := by
    intro x hx y hy
    simp only [Set.mem_ofPred_eq] at *
    filter_upwards [hx, hy] with i hi hj j h
    change N.up h (x i ⊔ y i) = _
    rw [(N.embed h).sup, hi, hj]
    rfl
  infClosed' := by
    intro x hx y hy
    simp only [Set.mem_ofPred_eq] at *
    filter_upwards [hx, hy] with i hi hj j h
    change N.up h (x i ⊓ y i) = _
    rw [(N.embed h).inf, hi, hj]
    rfl

instance : BoundedOrder N.families where
  bot := ⟨⊥, Eventually.of_forall fun _ _ h => (N.embed h).toGrade.bot⟩
  top := ⟨⊤, Eventually.of_forall fun _ _ h => (N.embed h).top⟩
  bot_le _ := Subtype.coe_le_coe.mp bot_le
  le_top _ := Subtype.coe_le_coe.mp le_top

open Classical in
def cylinder (i) (x : N.A i) : N.families :=
  ⟨fun j => if h : i ≤ j then N.up h x else ⊥, by
    apply Eventually.mono (eventually_ge_atTop i)
    intro j hj k hk
    dsimp
    rw [dite_eq_left hj, dite_eq_left (hj.trans hk), N.up_up]⟩

theorem cylinder_eq {i j} (h : i ≤ j) (x) : (N.cylinder i x).val j = N.up h x :=
  dite_eq_left h

def weight (x : N.families) : ℝ := limUnder atTop (fun i => N.scale i * len (x.val i))

variable [IsDirectedOrder ι] [Nonempty ι]

theorem eventually_weight (x : N.families) :
    ∀ᶠ i in atTop, N.weight x = N.scale i * len (x.val i) := by
  apply Eventually.mono x.property
  intro i hi
  apply Tendsto.limUnder_eq
  apply Tendsto.congr' _ tendsto_const_nhds
  filter_upwards [eventually_ge_atTop i] with j hj
  exact ((N.scale_len_up hj _).symm.trans (by rw [hi]))

def valuation : Val N.families where
  eval := N.weight
  mono := by
    intro x y h
    obtain ⟨i, hx, hy⟩ := ((N.eventually_weight x).and (N.eventually_weight y)).exists
    rw [hx, hy]
    exact mul_le_mul_of_nonneg_left (len_mono (h i)) (N.pos _).le
  add x y := by
    obtain ⟨i, hx, hy, hi, hs⟩ := ((N.eventually_weight x).and ((N.eventually_weight y).and
      ((N.eventually_weight (x ⊓ y)).and (N.eventually_weight (x ⊔ y))))).exists
    rw [hi, hs, hx, hy, ← mul_add, ← mul_add, ← len_val (x.val i)]
    rfl

theorem valuation_bot : N.valuation ⊥ = 0 := by
  obtain ⟨i, h⟩ := (N.eventually_weight ⊥).exists
  exact h.trans (show _ * len (⊥ : N.A i) = 0 by rw [len_bot, mul_zero])

variable (C : RankCompletion N.valuation)

theorem cut_congr {x y : N.families} (h : ∀ᶠ i in atTop, x.val i = y.val i) :
    C.cut x = C.cut y := by
  rw [← dist_eq_zero, C.dist_cut, sub_eq_zero]
  obtain ⟨i, he, hs, hi⟩ := (h.and ((N.eventually_weight (x ⊔ y)).and
    (N.eventually_weight (x ⊓ y)))).exists
  change N.weight _ = N.weight _
  rw [hs, hi]
  change _ * len (x.val i ⊔ y.val i) = _ * len (x.val i ⊓ y.val i)
  rw [he, sup_idem, inf_idem]

theorem cut_cylinder_inf (i) (x y) :
    C.cut (N.cylinder i (x ⊓ y)) = C.cut (N.cylinder i x) ⊓ C.cut (N.cylinder i y) := by
  rw [← InfHomClass.map_inf]
  apply N.cut_congr
  filter_upwards [eventually_ge_atTop i] with j h
  change _ = (N.cylinder i x).val j ⊓ (N.cylinder i y).val j
  simp only [N.cylinder_eq h, (N.embed h).inf]

def mkLimit (C : RankCompletion N.valuation) : N.Limit where
  L := C.L
  incl i x := C.cut (N.cylinder i x)
  embed i :=
    { nonneg := (N.pos i).le
      top := by
        rw [← TopHomClass.map_top C.cut]
        apply N.cut_congr
        filter_upwards [eventually_ge_atTop i] with j h
        rw [N.cylinder_eq h]
        exact (N.embed h).top
      mono := by
        intro x y h
        rw [← inf_eq_left, ← N.cut_cylinder_inf, inf_eq_left.mpr h]
      len_eq := by
        intro x
        obtain ⟨j, hj, h⟩ := ((eventually_ge_atTop i).and (N.eventually_weight (N.cylinder i x))).exists
        rw [C.len_cut]
        change N.weight _ = _
        rw [h, N.cylinder_eq hj, N.scale_len_up]
      inf := N.cut_cylinder_inf C i }
  incl_up {i j} h x := by
    apply N.cut_congr
    filter_upwards [eventually_ge_atTop j] with k hk
    rw [N.cylinder_eq hk, N.cylinder_eq (h.trans hk), N.up_up]
  dense := by
    apply C.dense.mono
    rintro _ ⟨x, rfl⟩
    have hx : ∀ᶠ i in atTop, ∀ j (h : i ≤ j), N.up h (x.val i) = x.val j := x.property
    obtain ⟨i, h⟩ := hx.exists
    refine Set.mem_iUnion.mpr ⟨i, x.val i, N.cut_congr _ ?_⟩
    filter_upwards [eventually_ge_atTop i] with j hj
    rw [N.cylinder_eq hj, h]

/-- Complete the union. -/
public def limit : N.Limit := N.mkLimit (rankCompletion _ N.valuation_bot)

end

public section

namespace Limit

variable {N} (C : N.Limit)

theorem injective (i) : Function.Injective (C.incl i) :=
  (C.embed i).injective (N.pos i)

theorem total_eq (i) : total C.L = N.scale i * total (N.A i) :=
  (C.embed i).toGrade.total_eq

theorem isClosed_range (i) : IsClosed (Set.range (C.incl i)) := by
  have h : AntilipschitzWith ⟨(N.scale i)⁻¹, inv_nonneg.mpr (N.pos i).le⟩ (C.incl i) := by
    refine .of_le_mul_dist fun x y => ?_
    change _ ≤ (N.scale i)⁻¹ * _
    rw [(C.embed i).dist_eq, inv_mul_cancel_left₀ (N.pos i).ne']
  exact h.isClosed_range (C.embed i).toPush.lipschitz.uniformContinuous

@[elab_as_elim] theorem induction {P : C.L → Prop} (h : IsClosed {x | P x})
    (hp : ∀ i x, P (C.incl i x)) (x) : P x := by
  refine closure_minimal ?_ h (C.dense x)
  rw [Set.iUnion_subset_iff]; rintro i _ ⟨x, rfl⟩; exact hp i x

section
variable [IsDirectedOrder ι]

@[elab_as_elim] theorem induction' {P : C.L → Prop} (h : IsClosed {x | P x})
    (hp : ∀ᶠ i in atTop, ∀ x, P (C.incl i x)) (x) : P x := by
  refine C.induction h (fun i y => ?_) x
  have : Nonempty ι := ⟨i⟩
  obtain ⟨j, hj, hij⟩ := (hp.and (eventually_ge_atTop i)).exists
  rw [← C.incl_up hij]; exact hj _

@[elab_as_elim] theorem induction₂' {P : C.L → C.L → Prop} (h : IsClosed {x : C.L × C.L | P x.1 x.2})
    (hp : ∀ᶠ i in atTop, ∀ x y, P (C.incl i x) (C.incl i y)) (x y) : P x y := by
  change (x, y) ∈ {x : C.L × C.L | P x.1 x.2}
  refine closure_minimal ?_ h ((C.dense.prod C.dense) (x, y))
  rintro ⟨x, y⟩ ⟨hx, hy⟩
  obtain ⟨i, x, rfl⟩ := Set.mem_iUnion.mp hx
  obtain ⟨j, y, rfl⟩ := Set.mem_iUnion.mp hy
  have : Nonempty ι := ⟨i⟩
  obtain ⟨k, hk, hi, hj⟩ := (hp.and ((eventually_ge_atTop i).and (eventually_ge_atTop j))).exists
  rw [← C.incl_up hi, ← C.incl_up hj]
  exact hk _ _

/-- Extend a contraction defined on a tail. -/
theorem extend {M : Type*} [MetricSpace M] [CompleteSpace M]
    {p : ι → Prop} (hp : ∀ᶠ i in atTop, p i) (f : ∀ i, p i → N.A i → M)
    (up : ∀ i j (h : i ≤ j) (hi : p i) (hj : p j) x, f j hj (N.up h x) = f i hi x)
    (lip : ∀ i (hi : p i) x y, dist (f i hi x) (f i hi y) ≤ N.scale i * dist x y) :
    ∃ F : C.L → M, Continuous F ∧ ∀ i hi x, F (C.incl i x) = f i hi x := by
  let S := ⋃ i, Set.range (C.incl i)
  have h (x : S) : ∃ i, p i ∧ ∃ y, C.incl i y = x := by
    obtain ⟨i, y, hy⟩ := Set.mem_iUnion.mp x.property
    have : Nonempty ι := ⟨i⟩
    obtain ⟨j, hj, hij⟩ := (hp.and (eventually_ge_atTop i)).exists
    exact ⟨j, hj, _, (C.incl_up hij y).trans hy⟩
  choose i hi hi' using h
  choose y hy using hi'
  have hd (j k : ι) (hj hk) (a b) :
      dist (f j hj a) (f k hk b) ≤ dist (C.incl j a) (C.incl k b) := by
    have : Nonempty ι := ⟨j⟩
    obtain ⟨m, hm, h₁, h₂⟩ := (hp.and ((eventually_ge_atTop j).and (eventually_ge_atTop k))).exists
    rw [← up _ _ h₁ hj hm, ← up _ _ h₂ hk hm, ← C.incl_up h₁, ← C.incl_up h₂, (C.embed m).dist_eq]
    exact lip m hm _ _
  let g (x : S) := f (i x) (hi x) (y x)
  have hg : UniformContinuous g := by
    refine LipschitzWith.uniformContinuous (K := 1) (.of_dist_le_mul fun a b => ?_)
    rw [NNReal.coe_one, one_mul, Subtype.dist_eq]
    exact (hd _ _ _ _ _ _).trans_eq (by rw [hy, hy])
  have hs : Dense S := C.dense
  refine ⟨_, (hs.uniformContinuous_extend hg).continuous, fun j hj a => ?_⟩
  let x : S := ⟨C.incl j a, Set.mem_iUnion.mpr ⟨j, a, rfl⟩⟩
  refine (hs.extend_of_ind hg x).trans ?_
  apply dist_le_zero.mp
  exact (hd _ _ _ _ _ _).trans_eq (by rw [hy]; exact dist_self _)

variable [Nonempty ι]

/-- Extend compatible embeddings. -/
theorem extend_embed {M : Type*} [RankLat M]
    {p : ι → Prop} (hp : ∀ᶠ i in atTop, p i) (f : ∀ i, p i → N.A i → M)
    (up : ∀ i j (h : i ≤ j) (hi : p i) (hj : p j) x, f j hj (N.up h x) = f i hi x)
    (emb : ∀ i hi, Embed (N.scale i) (f i hi)) :
    ∃ F : C.L → M, Embed 1 F ∧ ∀ i hi x, F (C.incl i x) = f i hi x := by
  obtain ⟨F, hF, H⟩ := C.extend hp f up (fun i hi x y => ((emb i hi).dist_eq x y).le)
  have hf (x y) : F (x ⊓ y) = F x ⊓ F y := by
    refine C.induction₂' (by apply isClosed_eq <;> fun_prop) ?_ x y
    filter_upwards [hp] with i hi x y
    rw [← (C.embed i).inf, H i hi, H i hi, H i hi, (emb i hi).inf]
  refine ⟨F, { nonneg := zero_le_one, top := ?_, mono := ?_, len_eq := ?_, inf := hf }, H⟩
  · obtain ⟨i, hi⟩ := hp.exists
    rw [← (C.embed i).top, H i hi, (emb i hi).top]
  · intro x y h
    rw [← inf_eq_left, ← hf, inf_eq_left.mpr h]
  · refine C.induction' (by apply isClosed_eq <;> fun_prop) ?_
    filter_upwards [hp] with i hi x
    rw [H i hi, (emb i hi).len_eq, one_mul, (C.embed i).len_eq]

/-- Extend to an automorphism. -/
theorem extend_iso
    {p : ι → Prop} (hp : ∀ᶠ i in atTop, p i) (f : ∀ i, p i → N.A i → C.L)
    (up : ∀ i j (h : i ≤ j) (hi : p i) (hj : p j) x, f j hj (N.up h x) = f i hi x)
    (emb : ∀ i hi, Embed (N.scale i) (f i hi))
    (onto : ∀ᶠ i in atTop, ∀ x, ∃ j hj y, f j hj y = C.incl i x) :
    ∃ F : RIso C.L C.L, ∀ i hi x, F (C.incl i x) = f i hi x := by
  obtain ⟨F, hF, H⟩ := C.extend_embed hp f up emb
  have hf : Isometry F := Isometry.of_dist_eq (fun x y => by rw [hF.dist_eq, one_mul])
  have hs : Function.Surjective F := by
    refine C.induction' hf.isClosedEmbedding.isClosed_range ?_
    filter_upwards [onto] with i hi x
    obtain ⟨j, hj, y, he⟩ := hi x
    exact ⟨_, (H j hj y).trans he⟩
  let e : C.L ≃o C.L :=
    { Equiv.ofBijective F ⟨hf.injective, hs⟩ with
      map_rel_iff' := by
        intro x y
        change F x ≤ F y ↔ _
        rw [← inf_eq_left, ← hF.inf, hf.injective.eq_iff, inf_eq_left] }
  exact ⟨⟨e, fun x => (hF.len_eq x).trans (one_mul _)⟩, H⟩

end

/-- A directed union of sublattices, as a basis in the limit. -/
theorem isBasis_union {s : Set ι} (hs : s.Nonempty) (hd : DirectedOn (· ≤ ·) s)
    {P : ∀ i, Set (N.A i)} (hb : ∀ i ∈ s, IsBasisLattice (P i))
    (hu : ∀ i ∈ s, ∀ j ∈ s, ∀ h : i ≤ j, Set.MapsTo (N.up h) (P i) (P j)) :
    IsBasisLattice {x : C.L | ∃ i ∈ s, ∃ y ∈ P i, C.incl i y = x} where
  supClosed := by
    rintro _ ⟨i, hi, x, hx, rfl⟩ _ ⟨j, hj, y, hy, rfl⟩
    obtain ⟨k, hk, a, b⟩ := hd i hi j hj
    exact ⟨k, hk, _, (hb k hk).sup_mem (hu i hi k hk a hx) (hu j hj k hk b hy),
      by rw [(C.embed k).sup, C.incl_up, C.incl_up]⟩
  infClosed := by
    rintro _ ⟨i, hi, x, hx, rfl⟩ _ ⟨j, hj, y, hy, rfl⟩
    obtain ⟨k, hk, a, b⟩ := hd i hi j hj
    exact ⟨k, hk, _, (hb k hk).inf_mem (hu i hi k hk a hx) (hu j hj k hk b hy),
      by rw [(C.embed k).inf, C.incl_up, C.incl_up]⟩
  bot_mem := by
    obtain ⟨i, hi⟩ := hs
    exact ⟨i, hi, _, (hb i hi).bot_mem, (C.embed i).toGrade.bot⟩
  top_mem := by
    obtain ⟨i, hi⟩ := hs
    exact ⟨i, hi, _, (hb i hi).top_mem, (C.embed i).top⟩

theorem isBasis_sub {s : Set ι} (hs : s.Nonempty) (hd : DirectedOn (· ≤ ·) s) :
    IsBasisLattice {x : C.L | ∃ i ∈ s, ∃ y, C.incl i y = x} := by
  simpa using C.isBasis_union hs hd (fun _ _ => isBasisLattice_univ)
    (fun _ _ _ _ _ _ _ => trivial)

theorem isBasis_cocone [Nonempty ι] [IsDirectedOrder ι] {P : ∀ i, Set (N.A i)}
    (hb : ∀ i, IsBasisLattice (P i))
    (hu : ∀ i j, ∀ h : i ≤ j, Set.MapsTo (N.up h) (P i) (P j)) :
    IsBasisLattice {x : C.L | ∃ i, ∃ y ∈ P i, C.incl i y = x} := by
  simpa using C.isBasis_union Set.univ_nonempty directedOn_univ (fun i _ => hb i)
    (fun i _ j _ => hu i j)

end Limit
end
end RankNet
end OAI.NumberTheory.BSD
