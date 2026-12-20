module
public import OAI.NumberTheory.BSD.RADCOM.C04.Packet.Grid
public import OAI.NumberTheory.BSD.RADCOM.C04.Fan.KerRank

/-!
# Grid calculations

For a compatible fan family we get an exact cell decomposition: choose a
dyadic grid, assign equal depths giving a partition on each axis; these fuse
to give the decomposition for the multidimensional grid of all axes.
Thus grid kernels give a lattice anti-map, satisfy the cylinder rule, induce
exactly for subintervals by stable cuts, and have expected lengths there.

Also raw transfer lemmas independent of fan hypotheses.
-/

public section
namespace OAI.NumberTheory.BSD.RADCOM
open Set

variable {L M N ι : Type*} [Lattice L] [Lattice M] [Lattice N] {E : Curve}
variable {lo hi u : L}

namespace PacketGrid

section Depth

variable {a : ℝ}

theorem depth_pos (ha : 0 < a) (n) : 0 < depth a n :=
  div_pos ha (by positivity)

theorem depth_mem (ha : 0 ≤ a) (n) : depth a n ∈ Icc 0 a :=
  ⟨div_nonneg ha (by positivity),
    div_le_self ha (one_le_pow₀ (one_le_pow₀ (by norm_num)))⟩

theorem depth_sum (E : Curve) (a : ℝ) (n) :
    ∑ _ : E.grid (2 ^ n), depth a n = a := by
  rw [Finset.sum_const, Finset.card_univ, Curve.card_grid, nsmul_eq_mul, depth]
  push_cast
  exact mul_div_cancel₀ _ (by positivity)

theorem depthClip_div (ha : 0 < a) (n) :
    min (max (depth a n) 0) a / a = 1 / (2 ^ n)^2 := by
  rw [max_eq_left (depth_mem ha.le n).1, min_eq_left (depth_mem ha.le n).2,
    depth, div_right_comm, div_self ha.ne']

end Depth

section Raw

variable {a b k : ι → ℝ} {P : ι → E.dyadic → ℝ → L}
  {I : Finset ι} {n : ℕ} {c : Set (I → E.grid (2 ^ n))}

theorem ker_mem {R : L → Prop}
    (h₁ : ∀ ⦃u v⦄, R u → R v → R (u ⊓ v))
    (h₂ : ∀ ⦃u v⦄, R u → R v → R (u ⊔ v))
    (hl : R lo) (hh : R hi)
    (hp : ∀ i ∈ I, ∀ g, R (single (a i) (P i) n g)) :
    R (ker lo hi a P I n c) :=
  kerSet_mem h₁ hh (fun _ _ => fjoin_mem h₂ hl (fun i _ => hp i i.property _))

private theorem fmeet_rel₃ {R : L → M → N → Prop}
    {x₁ : L} {x₂ : M} {x₃ : N} {f₁ : ι → L} {f₂ : ι → M} {f₃ : ι → N}
    (hh : ∀ ⦃u v w u' v' w'⦄, R u v w → R u' v' w' → R (u ⊓ u') (v ⊓ v') (w ⊓ w'))
    (hx : R x₁ x₂ x₃) (hf : ∀ i, R (f₁ i) (f₂ i) (f₃ i)) :
    R (fmeet x₁ I f₁) (fmeet x₂ I f₂) (fmeet x₃ I f₃) := by
  classical
  induction I using Finset.induction_on with
  | empty => exact hx
  | @insert i I _ ih =>
    rw [fmeet_insert, fmeet_insert, fmeet_insert]
    exact hh (hf i) ih

section Rel

variable {lo' hi' : M} {lo'' hi'' : N}
  {Q : ι → E.dyadic → ℝ → M} {S : ι → E.dyadic → ℝ → N}

theorem ker_rel₃ {R : L → M → N → Prop}
    (h₁ : ∀ ⦃u v w u' v' w'⦄, R u v w → R u' v' w' → R (u ⊓ u') (v ⊓ v') (w ⊓ w'))
    (h₂ : ∀ ⦃u v w u' v' w'⦄, R u v w → R u' v' w' → R (u ⊔ u') (v ⊔ v') (w ⊔ w'))
    (hl : R lo lo' lo'') (hh : R hi hi' hi'')
    (hp : ∀ i ∈ I, ∀ g, R (single (a i) (P i) n g) (single (b i) (Q i) n g)
      (single (k i) (S i) n g)) :
    R (ker lo hi a P I n c) (ker lo' hi' b Q I n c) (ker lo'' hi'' k S I n c) := by
  apply fmeet_rel₃ h₁ hh
  intro g
  exact fmeet_rel₃ (L := Lᵒᵈ) (M := Mᵒᵈ) (N := Nᵒᵈ)
    h₂ hl (fun i => hp i i.property _)

theorem ker_rel {R : L → M → Prop}
    (h₁ : ∀ ⦃u v u' v'⦄, R u v → R u' v' → R (u ⊓ u') (v ⊓ v'))
    (h₂ : ∀ ⦃u v u' v'⦄, R u v → R u' v' → R (u ⊔ u') (v ⊔ v'))
    (hl : R lo lo') (hh : R hi hi')
    (hp : ∀ i ∈ I, ∀ g, R (single (a i) (P i) n g) (single (b i) (Q i) n g)) :
    R (ker lo hi a P I n c) (ker lo' hi' b Q I n c) :=
  ker_rel₃ (lo'' := lo) (hi'' := hi) (k := a) (S := P) (R := fun u v _ => R u v)
    (fun _ _ _ _ _ _ h => h₁ h) (fun _ _ _ _ _ _ h => h₂ h) hl hh hp

theorem map_ker {f : L → M} (hf : LatMapOn lo hi lo' hi' f)
    (hle : lo ≤ hi) (hm : ∀ i ∈ I, ∀ g, single (a i) (P i) n g ∈ Icc lo hi)
    (hp : ∀ i ∈ I, ∀ g, f (single (a i) (P i) n g) = single (b i) (Q i) n g) :
    f (ker lo hi a P I n c) = ker lo' hi' b Q I n c := by
  apply hf.kerSet hle
  · intro g
    exact fjoin_mem_Icc (left_mem_Icc.mpr hle) (fun i _ => hm i i.property _)
  intro g
  unfold cell cellKer
  rw [hf.fjoin (left_mem_Icc.mpr hle)
    (fun (i : I) _ => hm i i.property (g i)), hf.lo]
  exact fjoin_congr fun i _ => hp i i.property _

end Rel

theorem ker_congr {Q : ι → E.dyadic → ℝ → L}
    (hp : ∀ i ∈ I, ∀ g, single (a i) (P i) n g = single (b i) (Q i) n g) :
    ker lo hi a P I n c = ker lo hi b Q I n c :=
  kerSet_congr fun _ _ => cellKer_congr _ _ _ _ hp

variable {g : I → E.grid (2 ^ n)}

theorem cell_le_iff :
    cell lo a P I n g ≤ u ↔
    lo ≤ u ∧ ∀ i : I, single (a i) (P i) n (g i) ≤ u :=
  cellKer_le_iff

theorem le_ker_iff :
    u ≤ ker lo hi a P I n c ↔ u ≤ hi ∧ ∀ g ∈ c, u ≤ cell lo a P I n g :=
  le_kerSet_iff

theorem ker_mem_Icc (hle : lo ≤ hi) : ker lo hi a P I n c ∈ Icc lo hi :=
  ⟨le_kerSet hle (fun _ _ => lo_le_cellKer ..), kerSet_le_hi ..⟩

variable (lo hi a P I n)

theorem ker_le_cell (hg : g ∈ c) : ker lo hi a P I n c ≤ cell lo a P I n g :=
  kerSet_le _ _ hg

@[simp] theorem ker_le_hi (c) : ker lo hi a P I n c ≤ hi := kerSet_le_hi ..

theorem ker_anti : Antitone (ker lo hi a P I n) := kerSet_anti ..

@[simp] theorem ker_empty : ker lo hi a P I n ∅ = hi := kerSet_empty ..

theorem ker_union (c d) :
    ker lo hi a P I n (c ∪ d) = ker lo hi a P I n c ⊓ ker lo hi a P I n d :=
  kerSet_union ..

theorem ker_singleton' (g) :
    ker lo hi a P I n {g} = cell lo a P I n g ⊓ hi :=
  kerSet_singleton ..

theorem cell_one (i) (g : ({i} : Finset ι) → E.grid (2 ^ n)) :
    cell lo a P {i} n g = single (a i) (P i) n (g ⟨i, by simp⟩) ⊔ lo :=
  eq_of_forall_ge_iff fun _ => by
    rw [cell_le_iff, sup_le_iff, and_comm]
    refine and_congr ⟨fun h => h ⟨i, by simp⟩, fun h => ?_⟩ Iff.rfl
    rintro ⟨j,hj⟩
    obtain rfl := Finset.mem_singleton.mp hj
    exact h

end Raw

/-- Fraction of cells selected. -/
@[expose] noncomputable def frac {I : Finset ι} {n : ℕ} (c : Set (I → E.grid (2 ^ n))) : ℝ :=
  c.ncard / ((2 ^ n)^2)^I.card

theorem frac_eq {I : Finset ι} {n : ℕ} (c : Set (I → E.grid (2 ^ n))) :
    frac c = c.ncard / (Nat.card (I → E.grid (2 ^ n)) : ℝ) := by
  rw [frac, Nat.card_fun, Curve.nat_card_grid]
  simp

end PacketGrid

open PacketGrid

namespace IsFan

variable {a : ℝ} {P : E.dyadic → ℝ → L} (h : IsFan lo hi a P)
include h

theorem gridSingle (n) : KernelPart lo hi (single a P n) :=
  (h.comp _ (injective_label E n)).part (fun _ => (depth_pos h.pos n).le) (depth_sum ..)

theorem gridSingle_stable (hu : FanStable lo hi a P u) (n) :
    KerStable lo hi (single a P n) u :=
  (h.comp _ (injective_label E n)).kerStable (fun _ => (depth_pos h.pos n).le)
    (depth_sum ..) (hu.comp _ (injective_label E n))

end IsFan

namespace IsFanFam

variable {a : ι → ℝ} {P : ι → E.dyadic → ℝ → L}

section Family
variable {s : Set ι} (h : IsFanFam lo hi s a P)
include h

theorem gridFam (n) :
    KernelPartFam lo hi s (fun i => single (a i) (P i) n) :=
  ⟨h.le, fun hi => (h.fan hi).gridSingle n,
    fun hi hj hn _ => (h.fan hi).gridSingle_stable (h.stable hi hj hn ..) n⟩

theorem gridFam_stable (hu : FamStable lo hi s a P u) (n) :
    FamKerStable lo hi s (fun i => single (a i) (P i) n) u :=
  ⟨hu.mem, fun hi => (h.fan hi).gridSingle_stable (hu.stable hi) n⟩

end Family

variable [IsModularLattice L] {I : Finset ι}
variable (h : IsFanFam lo hi I a P)
include h

/-- Partition by grid cells. In these lemmas the fan family is already
restricted to the set of axes used by the grid. Use `IsFanFam.subset`. -/
theorem gridCell (n) :
    KernelPart lo hi (cell lo a P I n) :=
  (h.gridFam n).cell (Subset.refl _)

theorem gridCell_stable (hu : FamStable lo hi I a P u) (n) :
    KerStable lo hi (cell lo a P I n) u :=
  (h.gridFam n).kerStable_cell (Subset.refl _) (h.gridFam_stable hu n)

theorem grid_univ (n) : ker lo hi a P I n univ = lo :=
  (h.gridCell n).univ

theorem grid_singleton (n g) : ker lo hi a P I n {g} = cell lo a P I n g :=
  (h.gridCell n).singleton g

theorem grid_inter (n c d) :
    ker lo hi a P I n (c ∩ d) = ker lo hi a P I n c ⊔ ker lo hi a P I n d :=
  (h.gridCell n).inter c d

theorem grid_compl (n c) :
    IsComplOn lo hi (ker lo hi a P I n c) (ker lo hi a P I n cᶜ) :=
  (h.gridCell n).compl c

theorem grid_fiber (n) (i : I) (x) :
    ker lo hi a P I n {g | g i = x} = single (a i) (P i) n x :=
  (h.gridFam n).kerSet_eval_singleton (Subset.refl _) i x

theorem grid_cylinder {κ : Type*} {b : κ → ℝ} {Q : κ → E.dyadic → ℝ → L}
    {J : Finset κ} {n} (f : J → I)
    (hf : ∀ j : J, ∀ x,
      single (a (f j)) (P (f j)) n x = single (b j) (Q j) n x) (c) :
    ker lo hi a P I n {g | g ∘ f ∈ c} = ker lo hi b Q J n c :=
  (h.gridFam n).kerSet_cylinder (Subset.refl _) f hf c

theorem grid_restrict {J : Finset ι} (hj : J ⊆ I) (n c) :
    ker lo hi a P I n {g | (fun j : J => g ⟨j, hj j.property⟩) ∈ c} =
      ker lo hi a P J n c :=
  (h.gridFam n).kerSet_restrict (Subset.refl _) hj c

theorem grid_lower (hu : FamStable lo hi I a P u) (n c) :
    ker lo u a (fun i g t => u ⊓ P i g t) I n c = u ⊓ ker lo hi a P I n c :=
  (h.gridFam n).kerSet_lower (Subset.refl _) (h.gridFam_stable hu n) c

theorem grid_upper (hu : FamStable lo hi I a P u) (n c) :
    ker u hi a (fun i g t => u ⊔ P i g t) I n c = u ⊔ ker lo hi a P I n c :=
  (h.gridFam n).kerSet_upper (Subset.refl _) (h.gridFam_stable hu n) c

variable {r : L → ℝ} (hr : IsValOn lo hi r)
include hr

omit [IsModularLattice L] in
theorem rank_gridCell (n g) :
    r hi - r (cell lo a P I n g) = (r hi - r lo) / ((2 ^ n)^2)^I.card := by
  refine (h.rank_cell hr h.stable_lo (Subset.refl _) (fun _ x => label x)
    (fun i _ => depth (a i) n) g).trans ?_
  rw [Finset.prod_congr rfl (show ∀ i ∈ I.attach,
      min (max (depth (a i) n) 0) (a i) / (a i) = 1 / (2^n)^2 from
    fun i _ => depthClip_div (h.fan i.property).pos n),
    Finset.prod_const, Finset.card_attach, div_pow, one_pow, mul_one_div]

theorem rank_grid (n c) :
    r hi - r (ker lo hi a P I n c) = (r hi - r lo) * frac c := by
  refine ((h.gridCell n).rank hr c).trans ?_
  rw [Finset.sum_congr rfl (fun g _ => h.rank_gridCell hr n g), Finset.sum_const,
    nsmul_eq_mul, ← ncard_eq_toFinset_card, frac, div_eq_mul_inv,
    div_eq_mul_inv, mul_left_comm]

theorem rank_sup_grid (hu : FamStable lo hi I a P u) (n c) :
    r hi - r (u ⊔ ker lo hi a P I n c) = (r hi - r u) * frac c := by
  rw [← h.grid_upper hu]
  exact (h.upper hu).rank_grid (hr.above hu.mem) n c

theorem gap_grid (hu : FamStable lo hi I a P u) (n c) :
    rankGap r u (ker lo hi a P I n c) = (r u - r lo) * frac c := by
  rw [rankGap, ← h.grid_lower hu]
  exact (h.lower hu).rank_grid (hr.below hu.mem) n c

end IsFanFam

end OAI.NumberTheory.BSD.RADCOM
