module
public import OAI.NumberTheory.BSD.C02.Sync.Emp
public import OAI.NumberTheory.BSD.C02.Sync.Result
public import OAI.NumberTheory.BSD.C02.Win.Transfer

/-!
# Window transfers

Via Win's general criterion, with reflection of stacks the only
non-immediate requirement.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BSD.C02.Sync

open HeckeWeil.AR HeckeWeil.G Emp Win Filter
open Finset hiding prod
open scoped Topology

variable {F : Frame} [Copies F] {A : F}

section
variable {X : Web F} [Lat X] [Blocks X]
variable (I : Slots)

lemma sq_le_stack (x y : I → X A) (i : I) :
    dist (x i) (y i)^2 ≤ Fintype.card I * dist (stack I x) (stack I y)^2 := by
  rw [Blocks.dist_stack, mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)]
  exact single_le_sum (fun j _ => sq_nonneg (dist (x j) (y j))) (mem_univ i)

lemma dist_le_stack (x y : I → X A) (i : I) :
    dist (x i) (y i) ≤ √(Fintype.card I) * dist (stack I x) (stack I y) := by
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow, Real.sq_sqrt (by positivity)]
  exact sq_le_stack I x y i

lemma size_sq_le_stack (x : I → X A) (i : I) :
    size (x i)^2 ≤ Fintype.card I * size (stack I x)^2 := by
  simpa [size] using sq_le_stack I x 0 i

/-! ### Transfer to sky -/

lemma radial_of_rayed {Y : Type*} [Cat Y] {x : ℝ → Y} (h : Rayed x)
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ s in atTop, ∀ t, s ≤ t →
      dist (x s) (chord 0 (x t) (fraction s t)) ≤ ε * s := by
  obtain ⟨r,hr⟩ := h
  unfold Heads at hr
  obtain ⟨N,b⟩ := eventually_atTop.mp (hr.eventually (gt_mem_nhds (half_pos hε)))
  filter_upwards [eventually_gt_atTop (0 : ℝ), eventually_ge_atTop N] with s hs bs
  intro t ht
  refine (dist_triangle _ (r s) _).trans ?_
  rw [show ε*s = ε/2*s + ε/2*s by ring]
  apply add_le_add ((div_le_iff₀ hs).mp (b s bs).le)
  rw [← r.isRay.chord_fraction hs.le ht, r.nonpos le_rfl]
  refine (dist_chord_tip ..).trans ?_
  rw [fraction_eq hs.le ht, dist_comm, div_mul_eq_mul_div, mul_div_assoc, mul_comm]
  exact mul_le_mul_of_nonneg_right (b t (bs.trans ht)).le hs.le

lemma rayed_of_stack {x : ℝ → I → X A} (h : Rayed (fun t => stack I (x t))) (i : I) :
    Rayed (fun t => x t i) := by
  let K : ℝ := √(Fintype.card I)
  have hk : 0 < K := Real.sqrt_pos.2 (by exact_mod_cast Fintype.card_pos)
  refine Rayed.of_radial fun ε hε => ?_
  filter_upwards [radial_of_rayed h (div_pos hε hk)] with s hs
  intro t ht
  refine (dist_le_stack I (x s) (fun j => chord 0 (x t j) (fraction s t)) i).trans ?_
  rw [stack_chord I (fun _ => 0), stack_zero]
  refine (mul_le_mul_of_nonneg_left (hs t ht) hk.le).trans ?_
  rw [← mul_assoc, mul_div_cancel₀ _ hk.ne']

variable (X)

def transferSky : WebTransfer X.sky (fun _ : ℝ => X) where
  t _ :=
    { lim := Heads
      lift x := ⟨_, Tits.heads x⟩
      unique := Heads.unique
      inf := Heads.inf
      sup := Heads.sup }
  lim_act g _ _ h := Heads.gact h g
  lim_mix I g _ _ h := Heads.gmix I h g
  lim_stack I _ _ h := Sky.heads_stack I h
  stack_reflect I _ _ h := rayed_of_stack I (Heads.rayed h)

lemma windows_sky [Box.HSP] [Windows X] : Windows X.sky :=
  (transferSky X).windows

end

/-! ### Transfer along a plate -/

namespace Plate
open scoped BigOperators

variable {P : Type} {ν : P → ℝ} {M : Mesh ν} {v : P} {s : ℕ → ℝ}
  {D : Persona M F} {V : View M v s}
  {Y : Web F} [Lat Y] [Blocks Y] (p : Plate D V Y)

lemma stack_reflect (I : Slots)
    {u : ∀ (i : V.ι) (j : V.J i), I → D.W (V.obs i j) A} {x}
    (h : p.Lim (fun i j => HeckeWeil.G.stack I (u i j)) x) (a : I) :
    ∃ y, p.Lim (fun i j => u i j a) y := by
  apply p.lift
  obtain ⟨K,hK⟩ := exists_gt (size x ^ 2)
  refine ⟨Fintype.card I * K, ?_⟩
  filter_upwards [(p.size_sq h).eventually (gt_mem_nhds hK)] with i hi
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hi.le (Nat.cast_nonneg _))
  rw [mul_expect]
  refine expect_le_expect fun j _ => ?_
  rw [div_pow, div_pow, ← mul_div_assoc]
  exact div_le_div_of_nonneg_right (size_sq_le_stack I _ _) (sq_nonneg _)

def transfer : WebTransfer Y
    (fun ij : Σ i, (V.J i).idx => D.W (V.obs ij.1 ij.2)) where
  t _ :=
    { lim := fun u => p.Lim (fun i j => u ⟨i,j⟩)
      lift x := by
        obtain ⟨f,h⟩ := p.repr x
        exact ⟨fun ij => f ij.1 ij.2, h⟩
      unique := p.unique
      inf := p.inf
      sup := p.sup }
  lim_act g _ _ h := p.act g h
  lim_mix I g _ _ h := p.mix I g h
  lim_stack I _ _ h := p.stack I h
  stack_reflect I _ _ h := p.stack_reflect I h

include p in
lemma windows [Box.HSP] [∀ ω, Windows (D.W ω)] : Windows Y :=
  p.transfer.windows

end Plate

variable {J : Type} [Fintype J] [Nonempty J] (W : J → Web F)
  [∀ i, Lat (W i)] [∀ i, Blocks (W i)]

def transferProduct : WebTransfer (prod W) W where
  t _ :=
    { lim := fun u x => ∀ i, u i = pr i x
      lift _ := ⟨_, fun _ => rfl⟩
      unique a b := Emp.ext (fun i => (a i).symm.trans (b i))
      inf a b i := congrArg₂ _ (a i) (b i)
      sup a b i := congrArg₂ _ (a i) (b i) }
  lim_act _ _ _ h i := congrArg _ (h i)
  lim_mix _ _ _ _ h i := congrArg _ (h i)
  lim_stack I _ _ h i := stack_congr I (fun j => h j i)
  stack_reflect _ u _ _ a := ⟨put (fun i => u i a), fun _ => rfl⟩

lemma windows_prod [Box.HSP] [∀ i, Windows (W i)] : Windows (prod W) :=
  (transferProduct W).windows

end OAI.NumberTheory.BSD.C02.Sync
