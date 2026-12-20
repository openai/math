module

public import OAI.NumberTheory.BSD.RADCOM.C05.FrameBridge.Output
import OAI.NumberTheory.BSD.RADCOM.C05.Energy.Window
import OAI.NumberTheory.BSD.RADCOM.C05.Energy.Side

/-!
# Safe chain (lane prefixes)

Supermodularity forces exact split of the degree on lane prefixes.
When energy finite, apply the same argument to the support from the
optimizer. This proves grading by lane preserves energy.
-/

noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.C11.CAL

open OAI.NumberTheory.HeckeWeil.AR OAI.NumberTheory.ShaFiniteness FrameBridge

namespace Safe

variable {L : Type*} [RankLat L] {I : Type} [Fintype I] [LinearOrder I]
  (b : Blocks L I)

def chain : FChain L where
  ι := I
  lo i := b.mask (Set.Iio i)
  hi i := b.mask (Set.Iic i)
  le _ := b.mono_mask Set.Iio_subset_Iic_self
  disjoint h := b.mono_mask (show (Set.Iic _) ⊆ Set.Iio _ from
    fun _ hi => lt_of_le_of_lt hi h)
  telesc f := by simpa using Blocks.sum_prefix_diff (fun s => f (b.mask s))

local notation "c" => chain b

lemma sup (i) : b.block i ⊔ (c).lo i = (c).hi i := (b.mask_Iic _).symm

lemma inf (i) : b.block i ⊓ (c).lo i = ⊥ := by
  classical
  simp [chain, b.block_inf_mask]

lemma mass (i) : (c).mass i = len (b.block i) := by
  have h := len_val (b.block i) ((c).lo i)
  rw [sup, inf, len_bot] at h
  rw [FChain.mass]
  linarith only [h]

variable {d : Deg L ℝ}

lemma reg (h : d.EBase) (r : ∀ i, d.Reg (b.block i)) : d.ChainReg c := by
  have all (s : Set I) : d.Reg (b.mask s) := by
    induction s, s.toFinite using Set.Finite.induction_on with
    | empty => rw [b.mask_empty]; exact h.bot
    | @insert i s _ _ ih =>
      rw [← Set.singleton_union, b.mask_union, b.mask_singleton]
      exact h.sup (r _) ih
  exact ⟨fun i => all _, fun i => all _⟩

variable {v : I → ℝ}

lemma diff (h : d.EBase) (r : ∀ i, d.Reg (b.block i))
    (hv : ∀ i, v i ≤ d.deg (b.block i)) (ht : d.deg ⊤ ≤ ∑ i, v i)
    (i) : d.deg ((c).hi i) - d.deg ((c).lo i) = v i := by
  have le (i) : v i ≤ d.deg ((c).hi i) - d.deg ((c).lo i) := by
    have m := h.supermod (r i) ((reg b h r).lo i)
    rw [sup, inf, h.deg_bot, zero_add] at m
    exact (hv i).trans (le_sub_iff_add_le.mpr m)
  refine Eq.symm ((Finset.sum_eq_sum_iff_of_le fun i _ => le i).mp ?_ i (Finset.mem_univ _))
  refine (Finset.sum_le_sum fun i _ => le i).antisymm ?_
  refine ((c).telesc d.deg).trans_le ?_
  rw [h.deg_bot, sub_zero]
  exact ht

lemma lo (h : d.EBase) (r : ∀ i, d.Reg (b.block i))
    (hv : ∀ i, v i ≤ d.deg (b.block i)) (ht : d.deg ⊤ ≤ ∑ i, v i)
    (i) : d.deg ((c).lo i) = ∑ j : (c).ι with j < i, v j := by
  have eq := (c).telesc_lo d.deg i
  simpa only [h.deg_bot, sub_zero, diff b h r hv ht] using eq.symm

lemma support (h : d.EFin) (r : ∀ i, d.Reg (b.block i))
    (hv : ∀ i, v i ≤ d.deg (b.block i)) (ht : d.deg ⊤ ≤ ∑ i, v i)
    (i) : d.deg ((c).lo i) = pair d.opt (indic ((c).lo i)) := by
  rw [lo b h.toEBase r hv ht]
  exact (lo b (Deg.eBase_pairDeg _) (fun _ => trivial)
    (fun i => (hv i).trans (h.deg_le_pair (r i)))
    (h.deg_top_eq_pair.ge.trans ht) _).symm

end Safe

public structure Harbor (A : Data) (c : FChain A.L) : Prop where
  strict : c.Strict
  reg : A.d.ChainReg c
  energy (i z) : ((A.d.test (A.test i z)).grade c).energy = (A.d.test (A.test i z)).energy
  gram (i j z w) : A.gram c i j z w = A.cgram z w
  quiet (i z) : A.lane.c z = 0 → ∀ a, A.g c i z a = 0

private lemma strictify {L : Type*} [RankLat L] (c : FChain L) (f : c.ι → ℝ) :
    ∑ a : c.strictify.ι, c.strictify.mass a * f a.1 = ∑ a, c.mass a * f a := by
  classical
  rw [← Fintype.sum_subtype_add_sum_subtype (fun a => c.lo a < c.hi a)
    (fun a => c.mass a * f a)]
  refine (add_zero _).symm.trans (congrArg₂ (· + ·) (by rfl) ?_)
  refine Eq.symm (Finset.sum_eq_zero fun a _ => ?_)
  rw [FChain.mass, (c.le a).eq_or_lt.resolve_right a.2, sub_self, zero_mul]

public lemma harbor {A : Data} (h : A.Valid) : ∃ c, Harbor A c := by
  let : LinearOrder A.Λ := LinearOrder.lift' _ (Fintype.equivFin A.Λ).injective
  let b := Safe.chain A.lanes
  let c := b.strictify
  have strict : c.Strict := b.strict_strictify
  have base (i z) : (A.d.test (A.test i z)).EFin :=
    h.good.toEGrowth.test (Energy.Form.sq_nonneg _ _)
  have reg : A.d.ChainReg c :=
    let r := Safe.reg _ (base false 0).toEBase h.reg
    ⟨fun a => r.lo a.1, fun a => r.hi a.1⟩
  have mass (a : b.ι) : b.mass a = A.lane.w a :=
    (Safe.mass _ _).trans (h.weight _).symm
  have g (i z a) : A.g c i z a = A.lane.c z a.1 := by
    rw [Data.g, ← Deg.test_means, Deg.means_def, smul_eq_mul,
      inv_mul_eq_iff_eq_mul₀ (strict.mass_pos a).ne']
    rw [show c.mass a = A.lane.w a.1 from mass a.1]
    exact Safe.diff _ (base i z).toEBase h.reg (h.value i z) (h.top i z) a.1
  refine ⟨c, strict, reg, ?_, ?_, ?_⟩
  · exact fun i z => (base i z).energy_grade_of_support ⟨reg.lo,reg.hi⟩ fun a =>
      Safe.support _ (base i z) h.reg (h.value i z) (h.top i z) a.1
  · intro i j z w
    simp only [Data.gram, g]
    refine (strictify b (fun a => A.lane.c z a * A.lane.c w a)).trans ?_
    simp only [mass]
    rfl
  · intro i z hz a
    rw [g, hz]; rfl

end OAI.NumberTheory.BSD.RADCOM.C11.CAL
