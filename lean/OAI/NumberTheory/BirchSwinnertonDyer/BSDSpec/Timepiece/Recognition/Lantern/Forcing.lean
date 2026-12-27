module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Timepiece.Recognition.Lantern.Transport
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Timepiece.Recognition.Factor
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Timepiece.Hub.Cyclic

/-!
# Forcing Frobenius powers

The transition along a cyclic degree p step and its conjugate have
derivatives of identical order d = (p−1)(break+1) with unit leading
coefficients, by synthetic division at all the conjugates.
Equivariance for the anchor (geometric Frobenius) and unbounded d then
force vanishing of the derivative of this Frobenius substitution.
We also record how the breaks force normal-step faithfulness.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Timepiece.Recognition.Lantern

open Filter Function
open scoped LaurentSeries
open BSD BSD.P3 BSD.P3.Timepiece BSD.Common.Hodge
open WeilGroup Cyc Hub

variable {p : Nat.Primes} {W : Subgroup (WeilGroup p)} {g f : WeilGroup p}
  {H K U : Level p} {σ : J p}
  {R S A : Type*} [CommRing R] [CommRing S] [CommRing A]

/-- Local ramification facts used here. -/
structure Tall (H K : Level p) (b : ℕ) : Prop where
  step : Step H K
  rel_eq : rel H K = p
  lower {σ : J p} : σ ∈ H → σ ∉ K → Lower K σ b

structure Supply (p : Nat.Primes) : Prop where
  unbounded (H : Level p) (n : ℕ) : ∃ K b, n ≤ b ∧ Tall H K b
  breaks {H K : Level p} {σ : J p} : Step H K → σ ∈ H → σ ∉ K → ∃ b, Lower K σ b

theorem Tall.turn_both {b} (h : Tall H K b) (g : WeilGroup p) :
    Tall (turn g H) (turn g K) b := by
  refine ⟨step_map h.step g, (rel_turn ..).trans h.rel_eq, ?_⟩
  intro τ
  obtain ⟨σ,rfl⟩ := (adj g).surjective τ
  rw [adj_mem_turn, adj_mem_turn]
  exact fun mem gen => lower_turn g (h.lower mem gen)

theorem reps (H K : Level p) :
    ∃ (I : Type) (_ : Fintype I) (r : I → J p), Fintype.card I = rel H K ∧
      (∀ i, r i ∈ H) ∧ (∀ i j, i ≠ j → (r i)⁻¹ * r j ∉ K) ∧ ∃ i, r i ∈ K := by
  let M := K.toSubgroup.subgroupOf H.toSubgroup
  let := Fintype.ofFinite (H.toSubgroup ⧸ M)
  refine ⟨H.toSubgroup ⧸ M, _, fun i => i.out.val, Nat.card_eq_fintype_card.symm,
    fun i => i.out.property, ?_, ?_⟩
  · intro i j hij hm
    change i.out⁻¹ * j.out ∈ M at hm
    exact hij (by rw [← QuotientGroup.eq, QuotientGroup.out_eq', QuotientGroup.out_eq'] at hm; exact hm)
  · let k := QuotientGroup.mk (s := M) 1
    refine ⟨k,?_⟩
    change k.out ∈ M
    simpa using (QuotientGroup.eq.mp (show QuotientGroup.mk (s := M) 1 = _ from
      (QuotientGroup.out_eq' k).symm))

variable (hw : Admits W) (D : Board W R)

include hw

abbrev loc (K : Level p) (σ : J p) := mv D σ.val K K

theorem loc_mul (hu : Under H K) (hm : σ ∈ H) {τ : J p} (ht : τ ∈ H) (x) :
    loc D K (σ * τ) x = loc D K σ (loc D K τ x) :=
  mul D (hw.cross_stable (hu.stable hm)) (hw.cross_stable (hu.stable ht)) x

/-- Fixes all elements from the smaller stage. -/
theorem loc_fix (hu : Under H K) (hm : σ ∈ H) (x) :
    loc D K σ (mv D 1 H K x) = mv D 1 H K x := by
  unfold loc
  rw [← mul D (hw.cross_stable (hu.stable hm)) (cross_one W hu.le), mul_one]
  exact (one_mul σ.val ▸ D.coset hw (cross_one W hu.le) hm x)

theorem loc_diff (hu : Under H K) {σ τ : J p} (hm : σ ∈ H) (ht : τ ∈ H) (x) :
    loc D K τ x - loc D K σ x = loc D K σ (loc D K (σ⁻¹ * τ) x - x) := by
  rw [map_sub, ← loc_mul hw D hu hm (mul_mem (inv_mem hm) ht), mul_inv_cancel_left]

def delta (p : Nat.Primes) (b : ℕ) : ℤ := ((p : ℕ) - (1 : ℤ)) * (b + 1)

theorem tall_different {b} (h : Tall H K b) :
    Exact (delta p b) (DT (mv D 1 H K (T R))) := by
  obtain ⟨I,_,r,card,mem,apart,k,hk⟩ := reps H K
  have hu := under_step h.step
  unfold delta
  rw [← h.rel_eq, ← card]
  refine different ?_ (fun i => loc D K (r i))
    (fun i => subst_stable D hw (hu.stable (mem i)))
    (fun i => loc_fix hw D hu (mem i) _) k (D.trivial hk _) ?_
  · rw [card]; exact (subst_one D hu.le).leading
  · intro i j ne
    rw [loc_diff hw D hu (mem j) (mem i)]
    have hm := mul_mem (inv_mem (mem j)) (mem i)
    have hn := apart j i ne.symm
    have s : Substitution 1 (loc D K (r j)) := subst_stable D hw (hu.stable (mem j))
    simpa only [Nat.cast_one,one_mul] using
      s.exact (D.breaks h.step hm hn (h.lower hm hn))

theorem subst_anchor (H : Level p) :
    Substitution p (mv D (anchor p) H (turn (anchor p) H)) := by
  simpa [deg_anchor] using subst_turn D hw.mem_anchor (hw.cross_anchor H).deg H

theorem vanishes (supply : Supply p) (H : Level p) :
    DT (mv D (anchor p) H (turn (anchor p) H) (T R)) = 0 := by
  apply laur.separate
  intro n
  obtain ⟨K,b,large,h⟩ := supply.unbounded H (2*n).toNat
  have h' := h.turn_both (anchor p)
  have src := tall_different hw D h
  have tgt := tall_different hw D h'
  have tr := subst_one D h'.step.le
  rw [h'.rel_eq] at tr
  apply tr.reflect p.2.pos
  apply tgt.strong.right
  rw [← tr.chain p.2.pos, ← mul D (cross_one W h'.step.le) (hw.cross_anchor H), one_mul]
  nth_rw 1 [← mul_one (anchor p)]
  rw [mul D (hw.cross_anchor K) (cross_one W h.step.le)]
  -- The other composite.
  have sub := subst_anchor hw D K
  rw [sub.chain p.2.pos]
  apply ((sub.shift src.lv).mul sub.leading.lv.diff).down
  have hp : (2 : ℤ) ≤ p.val := by exact_mod_cast p.2.two_le
  have hd : (b:ℤ)+1 ≤ delta p b :=
    le_mul_of_one_le_left (by omega) (by omega)
  have := mul_le_mul_of_nonneg_right hp (show 0 ≤ delta p b - n by omega)
  rw [mul_sub (p.val:ℤ)] at this
  omega

section Thin

variable (supply : Supply p) [CharP R p]
include supply

theorem thin_anchor (H) (x) : Thin p (mv D (anchor p) H (turn (anchor p) H) x) := by
  apply thin_of_zero
  rw [(subst_anchor hw D H).chain p.2.pos, vanishes hw D supply,mul_zero]

theorem thin_anchor_pow (H) (x) (n : ℕ) :
    Thin ((p:ℕ)^n) (mv D (anchor p ^ n) H (turn (anchor p ^ n) H) x) := by
  induction n with
  | zero =>
    intro _ ne; exact (ne (by simp)).elim
  | succ n ih =>
    rw [pow_succ, pow_succ' (anchor p), turn_mul,
      mul D (hw.cross_anchor _) (hw.cross_pow _ _)]
    exact (subst_anchor hw D _).thin p p.2.pos (thin_anchor hw D supply _) ih

/-- All actions and even composites with transitions. We factor with the
anchor power on the **left**, which puts it outermost as a map. -/
theorem forced (hg : Cross W g H K) (x) :
    Thin ((p:ℕ)^(-g.deg).toNat) (mv D g H K x) := by
  let n := (-g.deg).toNat
  let a := anchor p ^ n
  have ha := hw.cross_pow n (turn a⁻¹ K)
  have hf : Cross W (a⁻¹ * g) H (turn a⁻¹ K) := by
    refine cross_iff.mpr ⟨mul_mem (inv_mem ha.mem) hg.mem, ?_, ?_⟩
    · rw [deg_mul,deg_inv,deg_anchor_pow]
      have := hg.deg
      omega
    · rw [turn_mul]
      exact turn_mono _ hg.le
  have t := thin_anchor_pow hw D supply (turn a⁻¹ K) (mv D (a⁻¹*g) H (turn a⁻¹ K) x) n
  rwa [← mul D ha hf, turn_turn_inv, mul_inv_cancel_left] at t

end Thin

/-- Faithfulness in every normal step. If an action is invisible, so are
its powers; if nontrivial some power already makes a prime step, impossible. -/
theorem detects (supply : Supply p) [Nontrivial R] (hu : Under H K)
    (hm : σ ∈ H) (hn : σ ∉ K) : loc D K σ (T R) ≠ T R := by
  intro e
  have fix (n : ℕ) : loc D K (σ^n) (T R) = T R := by
    induction n with
    | zero =>
      rw [pow_zero]
      exact D.trivial (one_mem K) _
    | succ n ih =>
      rw [pow_succ,loc_mul hw D hu (pow_mem hm _) hm,e,ih]
  obtain ⟨U,-,step,n,-,mem,gen⟩ := hu.exists_pow_step hm hn
  obtain ⟨b,hb⟩ := supply.breaks step mem gen
  exact (D.breaks step mem gen hb).ne_zero (sub_eq_zero.mpr (fix n))

theorem apart (supply : Supply p) [Nontrivial R] (hu : Under H K)
    {σ τ : J p} (hm : σ ∈ H) (ht : τ ∈ H) (hn : σ⁻¹ * τ ∉ K) :
    loc D K σ (T R) ≠ loc D K τ (T R) := by
  intro e
  apply detects hw D supply hu (mul_mem (inv_mem hm) ht) hn
  rw [loc_mul hw D hu (inv_mem hm) ht, ← e, ← loc_mul hw D hu (inv_mem hm) hm, inv_mul_cancel]
  exact D.trivial (one_mem K) _

open Polynomial

/-- Fixed elements descend: express x in powers 0..e−1 of T. Its values
at all e conjugates are the same, so it's just the constant coefficient. -/
theorem invariants (supply : Supply p) [IsDomain R] (hu : Under H K)
    (x : R⸨X⸩) (hx : ∀ σ ∈ H, loc D K σ x = x) :
    ∃ y, mv D 1 H K y = x := by
  obtain ⟨I,_,r,card,mem,sep,-⟩ := reps H K
  have pos := rel_pos H K
  obtain ⟨a,ha⟩ := (subst_one D hu.le).span pos x
  have inj : Injective (fun i => loc D K (r i) (T R)) :=
    fun _ _ e => by_contra fun ne => apart hw D supply hu (mem _) (mem _) (sep _ _ ne) e
  have eq : ∑ i, C (mv D 1 H K (a i)) * X^i.val = C x := by
    apply eq_of_natDegree_lt_card_of_eval_eq _ _ inj
    · intro j
      have e := congrArg (loc D K (r j)) ha
      rw [hx _ (mem j)] at e
      simpa [eval_finsetSum,loc_fix hw D hu (mem j)] using e
    · rw [card,natDegree_C]
      refine max_lt ((natDegree_sum_le_of_forall_le (n := rel H K - 1) _ _ ?_).trans_lt
        (by omega)) pos
      intro i _
      exact (natDegree_C_mul_X_pow_le ..).trans (by omega)
  refine ⟨∑ i, a i * 0 ^ i.val,?_⟩
  simpa [eval_finsetSum] using congrArg (Polynomial.eval 0) eq

end OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Timepiece.Recognition.Lantern
