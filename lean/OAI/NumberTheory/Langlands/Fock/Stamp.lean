module

public import OAI.NumberTheory.Langlands.Fock.Tally
public import OAI.NumberTheory.Langlands.Fock.Panel
import Mathlib.Tactic.Choose

/-!
Aggregate lengths and belts on finite convolution panels.
-/

@[expose] public section

noncomputable section
namespace OAI.NumberTheory.Langlands.Fock

variable {I : Type} {P : I → Ac.{0}} (h : I → Prop) [Finite (Subtype h)]
variable (g : I → Grade)

attribute [local instance] Fintype.ofFinite

def stamp (f : ∀ i, P i → ℝ) (X : panel P h) : Ink :=
  ∑ i : Subtype h, spike (g i) (f i (X i))

def stampRead {σ : Type} (f : ∀ i, (σ → ℝ) →ₗ[ℝ] (P i → ℝ)) :
    (σ → ℝ) →ₗ[ℝ] (panel P h → Ink) where
  toFun x := stamp h g (fun i => f i x)
  map_add' x y := by
    funext X
    simp only [Pi.add_apply, stamp, map_add, spike_add, Finset.sum_add_distrib]
  map_smul' r x := by
    funext X
    simp only [Pi.smul_apply, stamp, map_smul, Finset.smul_sum, smul_spike]
    rfl

namespace stamp

variable {h} {f : ∀ i, P i → ℝ}

lemma mark_value (t : ∀ i, Tally (f i)) {i} (a : h i) (X) :
    stamp h g f (mark P h i X) = spike (g i) (f i X) := by
  unfold stamp
  rw [Fintype.sum_eq_single ⟨i,a⟩]
  · exact congrArg (spike (g i)) ((t i).iso (mark.diag (h := h) (P := P) ⟨i,a⟩ X))
  intro j ne
  rw [(t j).isZero (mark.off j (fun e => ne (Subtype.ext e.symm)) _), spike_zero]

variable (h)

lemma tally (t : ∀ i, Tally (f i)) :
    Tally (stamp h g f) where
  zero := by
    unfold stamp
    exact Finset.sum_eq_zero (fun i _ => show spike (g i) (f i 0) = 0 by
      rw [(t i).zero, spike_zero])
  add _ _ := by
    unfold stamp
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl (fun i _ =>
      (congrArg (spike (g i)) ((t i).add ..)).trans (spike_add ..))
  iso e := Finset.sum_congr rfl (fun i _ =>
    congrArg (spike (g i)) ((t i).iso ((Ac.eval _ i).iso e)))

lemma abs_le {f' : ∀ i, P i → ℝ} (b : ∀ i X, |f i X| ≤ f' i X) (X) :
    |stamp h g f X| ≤ stamp h g f' X := by
  unfold stamp
  intro u
  change |(∑ i : Subtype h, spike (g i) (f i (X i))) u| ≤ _
  rw [Finset.sum_apply, Finset.sum_apply]
  apply le_trans (Finset.abs_sum_le_sum_abs ..)
  apply Finset.sum_le_sum
  exact fun i _ => ((abs_spike (g i) _).trans_le (spike_mono _ (b i (X i)))) u

lemma abs_le_smul {f' : ∀ i, P i → ℝ} {r : ℝ} (b : ∀ i X, |f i X| ≤ r * f' i X) (X) :
    |stamp h g f X| ≤ r • stamp h g f' X := by
  refine (abs_le h g (f' := fun i X => r * f' i X) b X).trans ?_
  simp only [stamp, Finset.smul_sum, smul_spike, le_refl]

lemma le_add {X Y Z : panel P h} (b : ∀ i : Subtype h,
    f i (X i) ≤ f i (Y i) + f i (Z i)) :
    stamp h g f X ≤ stamp h g f Y + stamp h g f Z := by
  unfold stamp
  rw [← Finset.sum_add_distrib]
  exact Finset.sum_le_sum (fun i _ => (spike_mono _ (b i)).trans_eq (spike_add ..))

lemma eq_add {X Y Z : panel P h} (b : ∀ i : Subtype h,
    f i (X i) = f i (Y i) + f i (Z i)) :
    stamp h g f X = stamp h g f Y + stamp h g f Z := by
  unfold stamp
  rw [← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl (fun i _ => by rw [b, spike_add])

variable [∀ i, Abel (P i)]

lemma counts (t : ∀ i, Counts (f i)) :
    Counts (stamp h g f) := by
  intro _ _ _ _ _ s
  exact eq_add h g (fun i => t _ ((ShortExactA.pi_iff ..).mp s i))

lemma span (r : ∀ i, Length (P i) ℝ) :
    Span (stamp h g (fun i => r i)) where
  adds := counts h g (fun i => length_counts (r i))
  nonneg X := by
    unfold stamp
    exact Finset.sum_nonneg (fun i _ => spike_nonneg _ ((r i).nonneg _))

end stamp

variable [∀ i, Abel (P i)] (r : ∀ i, Length (P i) ℝ) (b : ∀ i, Belt (P i))

@[instance_reducible] def stampBill : Bill (panel P h) where
  rank := stamp h g (fun i => r i)
  deg := stamp h g (fun i => (b i).deg)
  mass := stamp h g (fun i => (b i).mass)
  hi t X := ∀ i : Subtype h, (b i).hi t (X i)
  lo t X := ∀ i : Subtype h, (b i).lo t (X i)

namespace stampBill

variable {r b} (v : ∀ i, (b i).Valid (r i))

lemma on (s t X) :
    (stampBill h g r b).on s t X ↔ ∀ i : Subtype h, (b i).on s t (X i) := by
  cases s <;> exact Iff.rfl

include v

lemma insert {s t i X} (x : (b i).on s t X) :
    (stampBill h g r b).on s t (mark P h i X) := by
  rw [on]
  intro j
  by_cases e : i = j
  · subst i
    exact ((v j).closed s t).iso (mark.diag j X) x
  exact ((v j).closed s t).isZero (mark.off j e X)

lemma valid (k : ∀ i, (b i).Tame) : (stampBill h g r b).Valid where
  span := stamp.span h g r
  adds := stamp.counts h g (fun i => (v i).adds.counts)
  tally := stamp.tally h g (fun i => (v i).tally)
  rank_le X := by
    simp only [stampBill, stamp]
    exact Finset.sum_le_sum (fun i _ => spike_mono _ ((v i).rank_le _))
  deg_le := stamp.abs_le h g (fun i => (v i).deg_le)
  hi_mono x e i := (v i).hi_mono (x i) e
  lo_mono x e i := (v i).lo_mono (x i) e
  hi_epi m x i := (v i).hi_epi ((Mor.epic_pi_iff _).mp m i) (x i)
  lo_monoMap m x i := (v i).lo_monoMap ((Mor.monic_pi_iff _).mp m i) (x i)
  hi_zero t i := (v i).hi_zero t
  lo_zero t i := (v i).lo_zero t
  hi_bip x y i := (v i).hi_bip (x i) (y i)
  lo_bip x y i := (v i).lo_bip (x i) (y i)
  hi_deg x := by
    simp only [stampBill, stamp, Finset.smul_sum, smul_spike]
    exact Finset.sum_le_sum (fun i _ => spike_mono _ ((v i).hi_deg (x i)))
  lo_deg x := by
    simp only [stampBill, stamp, Finset.smul_sum, smul_spike]
    exact Finset.sum_le_sum (fun i _ => spike_mono _ ((v i).lo_deg (x i)))
  hi_mass x := by
    simp only [stampBill, stamp, ← Finset.sum_add_distrib, ← spike_add]
    exact Finset.sum_le_sum (fun i _ => spike_mono _ ((v i).hi_mass (x i)))
  lo_mass x := by
    simp only [stampBill, stamp, ← Finset.sum_sub_distrib]
    refine Finset.sum_le_sum (fun i _ => ?_)
    rw [sub_eq_add_neg, ← spike_neg, ← spike_add, ← sub_eq_add_neg]
    exact spike_mono _ ((v i).lo_mass (x i))
  cut t X := by
    choose H L a c s hi lo add using fun i : Subtype h => (v i).cut t (X i)
    refine ⟨Ac.piObj H, Ac.piObj L, Ac.piMor a, Ac.piMor c,
      (ShortExactA.pi_iff ..).mpr s, hi, lo, ?_⟩
    simp only [stampBill]; exact stamp.eq_add h g add
  ker f := by
    simp only [stampBill]
    apply stamp.le_add
    intro i
    obtain ⟨e⟩ := ker_iso (Ac.eval_exact _ i) f
    exact ((v i).mass_iso e).trans_le ((k i).ker _)
  coker f := by
    simp only [stampBill]
    apply stamp.le_add
    intro i
    obtain ⟨e⟩ := coker_iso (Ac.eval_exact _ i) f
    exact ((v i).mass_iso e).trans_le ((k i).coker _)

end stampBill

end OAI.NumberTheory.Langlands.Fock
