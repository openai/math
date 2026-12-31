module

public import OAI.NumberTheory.Langlands.FundamentalCurve.AlignCal.Bud
public import OAI.NumberTheory.Langlands.FundamentalCurve.AlignCal.Tuning
public import OAI.NumberTheory.Langlands.FundamentalCurve.MatchRecord.API

/-!
Active sets on left/right wings through both passes.
Formulas for `Hall` windows, labels seen from either side,
and `Voucher` criterion ready to plug into `Ink.audit_chain`.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.AlignCal

open scoped Ac

open Var Gap MatchRecord Recording

variable {I σ K : Type}

open scoped Classical

def right (R : Finset I) (d : K → Bool) (z : Both (I × K)) : Finset I :=
  R.filter (fun i => ∀ k, z.right (i,k) = d k)

lemma Wing.out {m : Match I σ} {R} (h : Wing m R) (d : K → Bool) (z : Both (I × K)) :
    Wing (outMatch m d z) (right R d z) := by
  intro a i
  change _ ↔ m.p a.1.1 i ∈ _
  simp only [mem_outMatch, right, Finset.mem_filter, h a.1.1 i, MatchRecord.agree m a]

namespace First

abbrev desired : Fin 2 → Bool := fun _ => false

abbrev Roll (I : Type) := Both (Seat I)

variable [Fintype I]

/-- On first pass, all positions active originally. -/
def W (z : Roll I) : Finset (Keys I) :=
  Finset.univ.filter (Sum.elim
    (fun j => ∀ k, z.left (j.1,k) = false)
    (fun j => ∀ k, z.right (j.1,k) = false))

variable {m : Match I σ} {z : Roll I}

lemma suits (a : Fiber m z) : Hall.Suits (W z) (rep m (Fin 2) a.1.1) a.1.2 where
  iff := by
    rintro ⟨i,k⟩
    change _ ↔ .inr (m.p a.1.1 i,k) ∈ W z
    simp [W, MatchRecord.agree m a]
  ok := by
    rintro ⟨i,k⟩ h
    simpa only [← Both.left_eq a] using (Finset.mem_filter.mp h).2 k

lemma left (hm : m.A = Finset.univ) (i) (k) :
    .inl (i,k) ∈ W z ↔ i ∈ (outMatch m desired z).A := by
  simp [W, mem_outMatch, hm]

lemma exists_live (hm : m.A = Finset.univ) (h : (outMatch m desired z).A.Nonempty) :
    (W z).Nonempty := by
  obtain ⟨i,hi⟩ := h
  exact ⟨_, (left hm i 0).mpr hi⟩

open Pivot
variable {M : ModeAlg} {N C : Ac.{0}} [Tensor N] [Abel C] [Tensor C]
variable {S : Stage M N C}

lemma voucher {Y : Fiber m z → C} {w : Ctx Noise} {r : Roots S w Y}
    (hm : m.A = Finset.univ) (tag : w.pos → Keys I) (hi : Function.Injective tag)
    (x : Keys I → Noise) {ε : ℝ} (hu : ∀ i j, |u (x i) (x j)| ≤ ε)
    (hv : ∀ i j, |v (x i) (x j)-1| ≤ ε)
    (h : ∀ a (q : Keys I → ℝ), invoice M (r.mat a) (q ∘ tag) =
      (Hall.window (W z) x).fee (rep m (Fin 2) a.1.1) x q) :
    Voucher (outMatch m desired z) r ε := by
  refine ⟨tag,hi,fun a => ?_⟩
  let coeff (f : Noise → Noise → ℝ) (j : Seat I) :=
    f (x (.inl j)) (x (.inr (rep m (Fin 2) a.1.1 j)))

  refine ⟨coeff u,coeff v,fun _ => hu ..,fun _ => hv ..,fun q => ?_⟩
  rw [h,(suits a).fee,Fintype.sum_prod_type]
  simp_rw [left hm, ← Finset.ite_sum_zero]
  rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter]
  rfl

end First
end OAI.NumberTheory.Langlands.FundamentalCurve.AlignCal
