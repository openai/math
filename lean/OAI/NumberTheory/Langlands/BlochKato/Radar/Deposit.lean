module

public import OAI.NumberTheory.Langlands.BlochKato.Dye
public import OAI.NumberTheory.Langlands.BlochKato.EnergyAPI

/-!
# Energy deposits at a prime

A ray deposit is a field over phases, with strain paid for
pointwise by defect plus an integrable fee. Thus the field automatically
takes values in L² and satisfies the integrated estimate.
-/

public noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato

open EN Lab Section Mark _root_.MeasureTheory _root_.Filter _root_.Topology TimeGroup ArithmeticIntersections.Packet
open scoped RealInnerProductSpace

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
  {B : Surface G} {F : Fam B.D}

variable {H : Type} [NormedAddCommGroup H]
  {n : ℕ}

namespace Radar

@[expose]
def stress (C : FlagChain F.Generic n) (d : F.Generic → H) :=
  ∑ i, ‖d (C.hi i) - d (C.lo i)‖ ^ 2 / C.mass i

lemma atom_le_stress (C : FlagChain F.Generic n) (d : F.Generic → H) (i) :
    ‖d (C.hi i) - d (C.lo i)‖ ^ 2 / C.mass i ≤ stress C d :=
  Finset.single_le_sum (f := fun i => ‖d (C.hi i) - d (C.lo i)‖ ^ 2 / C.mass i)
    (fun j _ => div_nonneg (sq_nonneg _) (C.mass_nonneg j)) (Finset.mem_univ i)

structure Deposit (R : Radar F) (M : F.Model) (p : Nat.Primes)
    (d : F.Generic → PhasePair G p → H) (a : ℝ) : Prop where
  bot : d ⊥ =ᵐ[legMeasure G p] 0
  meas {x} (hx : F.Regular x) : AEStronglyMeasurable (d x) (legMeasure G p)
  pays {n : ℕ} (C : FlagChain F.Generic n) (hc : ∀ i, F.Regular (C.cut i)) :
    ∃ g, Integrable g (legMeasure G p) ∧
      (∫ z, g z ∂legMeasure G p) ≤
        2 * (∫ z, R.defect M C p z ∂legMeasure G p) + a ∧
      ∀ᵐ z ∂legMeasure G p, stress C (fun x => d x z) ≤ g z

variable {R : Radar F} {M : F.Model} {p : Nat.Primes}
  {d : F.Generic → PhasePair G p → H} {a : ℝ}

lemma Deposit.of_fee (r : R.EnergyLaws) (hm : M.Tame) (hp : p ∈ B.good)
    (hb : d ⊥ =ᵐ[legMeasure G p] 0)
    (he : ∀ {x}, F.Regular x → AEStronglyMeasurable (d x) (legMeasure G p))
    {f : PhasePair G p → ℝ} (hf : Integrable f (legMeasure G p))
    (ha : (∫ z, f z ∂legMeasure G p) ≤ a)
    (h : ∀ {n} (C : FlagChain F.Generic n), (∀ i, F.Regular (C.cut i)) →
      ∀ᵐ z ∂legMeasure G p, stress C (fun x => d x z) ≤ 2 * R.defect M C p z + f z) :
    R.Deposit M p d a where
  bot := hb
  meas := he
  pays C hc := by
    have i := (r.defect_integrable hm C hc hp).const_mul 2
    refine ⟨_,i.add hf,?_,h C hc⟩
    rw [integral_add' i hf, integral_const_mul]
    exact add_le_add le_rfl ha

variable [F.Sound] [Fam.RRAPI]

lemma Deposit.mem (h : R.Deposit M p d a) {x} (hx : F.Regular x) :
    MemLp (d x) 2 (legMeasure G p) := by
  rcases (bot_le : ⊥ ≤ x).eq_or_lt with e|e
  · subst x; exact MemLp.zero.ae_eq h.bot.symm
  let C := FlagChain.two x
  have t : 0 < C.mass 0 := C.mass_pos.mpr e
  obtain ⟨g,i,-,l⟩ := h.pays C (by
    intro j; fin_cases j
    · exact F.rr.regular_bot
    · exact hx
    · exact F.rr.regular_top)
  refine (memLp_two_iff_integrable_sq_norm (h.meas hx)).mpr
    ((i.mul_const (C.mass 0)).mono' ((h.meas hx).norm.pow _) ?_)
  filter_upwards [l,h.bot] with z l e0
  rw [Real.norm_of_nonneg (sq_nonneg _)]
  have b := (atom_le_stress C _ 0).trans l
  change ‖d x z - d ⊥ z‖ ^ 2 / _ ≤ _ at b
  rw [e0,Pi.zero_apply,sub_zero] at b
  exact (div_le_iff₀ t).mp b

variable [InnerProductSpace ℝ H]

lemma Deposit.stress_le (h : R.Deposit M p d a) (C : FlagChain F.Generic n)
    (hc : ∀ i, F.Regular (C.cut i)) :
    stress C (fun x => wrap₂ (legMeasure G p) (d x)) ≤
      2 * (∫ z, R.defect M C p z ∂legMeasure G p) + a := by
  obtain ⟨g,i,q,b⟩ := h.pays C hc
  have hi j := h.mem (show F.Regular (C.hi j) from hc _)
  have lo j := h.mem (show F.Regular (C.lo j) from hc _)
  have integrable (j) : Integrable
      (fun z => ‖d (C.hi j) z - d (C.lo j) z‖ ^ 2 / C.mass j) (legMeasure G p) := by
    have m := (hi j).sub (lo j)
    exact ((memLp_two_iff_integrable_sq_norm m.aestronglyMeasurable).mp m).div_const _
  have v := (integral_mono_ae (integrable_finsetSum _ (fun j _ => integrable j)) i b).trans q
  rw [integral_finsetSum _ (fun j _ => integrable j)] at v
  refine le_trans (Finset.sum_le_sum fun j _ => le_of_eq ?_) v
  rw [← real_inner_self_eq_norm_sq, L2.inner_def, ← integral_div]
  apply integral_congr_ae
  filter_upwards [Lp.coeFn_sub (wrap₂ _ (d (C.hi j))) (wrap₂ _ (d (C.lo j))),
    wrap₂_ae (hi j),wrap₂_ae (lo j)] with z e t u
  rw [e,Pi.sub_apply,t,u,real_inner_self_eq_norm_sq]

end Radar
end OAI.NumberTheory.Langlands.BlochKato
