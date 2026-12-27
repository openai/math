module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Modular.B.Budget
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Modular.Density
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Modular.Switch.Detection

/-!
# Planning the auxiliary primes
-/

public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Modular.B

open Nat (Primes)


open Common Function Filter Topology

namespace Twisted

variable {p : Primes} (X : Start p)

private lemma witness (m : ℕ) (z : (twisted X.r).Z1) :
    ∃ g : Gℚ, (p.val : ℤ_[p])^m ∣ (cyc ℚ p g : ℤ_[p]) - 1 ∧
      (X.r g).det = 1 ∧ X.r.tr g ^ 2 ≠ 4 ∧
        (Ad.test (X.r g) (z g) = 0 → CRep.H1.mk z = 0) := by
  rcases Switch.detect X X.small m (fun g => (z g).val) (fun g => Ad.trace _)
      (fun g h => congrArg Subtype.val (z.mul g h)) with
    ⟨u,tu,hu⟩ | ⟨g,hg,dg,rt,h⟩
  · obtain ⟨g,hg,dg,rt⟩ := Switch.regular X X.small m
    refine ⟨g,hg,dg,rt,fun _ => (CRep.H1.mk_eq_zero_iff z).mpr ?_⟩
    exact ⟨⟨u,tu⟩, CRep.Z1.ext fun g => Subtype.ext (hu g).symm⟩
  · exact ⟨g,hg,dg,rt,fun e => (h e).elim⟩


private lemma conj {M : CRep ℤ Gℚ} (z : M.Z1) (u : Gℚ) (q : Primes)
    (hz : M.restH1 (loc q) (CRep.H1.mk z) = 0) :
    ∃ x, z (u * Frob q * u⁻¹) = M.ρ (u * Frob q * u⁻¹) x - x := by
  rw [M.restH1_mk,CRep.H1.mk_eq_zero_iff] at hz
  obtain ⟨v,hv⟩ := hz
  have he : z (Frob q) = M.ρ (Frob q) v - v := congrArg (· (Fq q)) hv.symm
  refine ⟨M.ρ u v - z u, ?_⟩
  rw [← add_left_inj (M.ρ (u * Frob q * u⁻¹) (z u)), ← z.mul,inv_mul_cancel_right,
    z.mul, he,map_sub,map_sub, ← Module.End.mul_apply,← Module.End.mul_apply,
    ← map_mul,← map_mul,inv_mul_cancel_right]
  abel

private def Good (m : ℕ) (q : Primes) : Prop :=
  p.val^m ∣ q.val-1 ∧ (q.val : ZMod p) = 1 ∧ X.r.tr (Frob q)^2 ≠ 4

private lemma frequent (m : ℕ) (c : (twisted X.r).H1) :
    ∃ᶠ q in cofinite, Good X m q ∧ ((twisted X.r).restH1 (loc q) c = 0 → c = 0) := by
  obtain ⟨z,rfl⟩ := CRep.H1.mk_surjective c
  obtain ⟨g,hg,dg,rt,h⟩ := witness X (m+1) z
  have hr : ∀ᶠ x in 𝓝 g, X.r x = X.r g := X.r.continuous.continuousAt ((isOpen_discrete {_}).mem_nhds rfl)
  have hz : ∀ᶠ x in 𝓝 g, z x = z g := z.continuous.continuousAt ((isOpen_discrete {_}).mem_nhds rfl)
  apply (frequent_frob_mod (p.val^(m+1)) (hr.and hz)).mono
  rintro q ⟨eq,u,eu,zu⟩
  rw [← Ideal.mem_span_singleton, ← PadicInt.ker_toZModPow, RingHom.mem_ker,
    map_sub,cyc_toZModPow,map_one, ← eq, ← Nat.cast_one (R := ZMod _), ← Nat.cast_sub q.2.one_lt.le,
    ZMod.natCast_eq_zero_iff] at hg
  refine ⟨⟨(pow_dvd_pow _ (Nat.le_succ _)).trans hg, ?_,?_⟩, ?_⟩
  · rw [← sub_eq_zero, ← Nat.cast_one, ← Nat.cast_sub q.2.one_lt.le,
      ZMod.natCast_eq_zero_iff]
    exact (dvd_pow_self _ (Nat.succ_ne_zero _)).trans hg
  · rwa [← X.r.tr_conj u,GRep.tr,eu]
  · intro he
    obtain ⟨x,hx⟩ := conj z u q he
    apply h
    rw [← eu, ← zu,hx,map_sub,test_fixed,eu,dg,one_mul,sub_self]


private lemma pick (m : ℕ) (avoid : Finset Primes) (list : List (twisted X.r).H1) :
    ∃ Q : Finset Primes, Disjoint avoid Q ∧ Q.card = list.length ∧
      (∀ q ∈ Q, Good X m q) ∧
      ∀ c ∈ list, (∀ q ∈ Q, (twisted X.r).restH1 (loc q) c = 0) → c = 0 := by
  induction list with
  | nil => exact ⟨∅, by simp⟩
  | cons c list ih =>
    obtain ⟨Q,d,e,f,h⟩ := ih
    have hq : ∀ᶠ q in cofinite, q ∉ avoid ∪ Q :=
      (avoid ∪ Q).finite_toSet.compl_mem_cofinite
    obtain ⟨q,⟨g,hc⟩,n⟩ := ((frequent X m c).and_eventually hq).exists
    rw [Finset.mem_union,not_or] at n
    refine ⟨insert q Q, by simpa [n.1], by simp [n.2,e], by simpa [g], ?_⟩
    intro c' h' hz
    rcases List.mem_cons.mp h' with rfl|hl
    · exact hc (hz q (Finset.mem_insert_self ..))
    · exact h _ hl (fun v hv => hz v (Finset.mem_insert_of_mem hv))


end Twisted

open Twisted in
/-- TW primes with uniform budget control. -/
theorem planning {p : Primes} (X : Start p) (S : Finset Primes)
    (hp : p ∈ S) (hu : ∀ q ∉ S, X.r.UnramAt q) :
    ∃ b : ℕ, ∀ (m : ℕ) (avoid : Finset Primes),
      ∃ Q, Disjoint avoid Q ∧ TW X S Q m ∧ Budget X S Q b := by
  classical
  let Z := PT.silent (twisted X.r) S ∅
  have ur := (unram X hu).1
  have hz : Z.Finite := PT.finite ur (Ad.killed.admissible (.prime hp))
  let l := hz.toFinset.toList
  refine ⟨l.length, fun m avoid => ?_⟩
  obtain ⟨Q,d,e,f,h⟩ := pick X m (avoid ∪ S) (l ++ List.replicate (3*S.card+1) 0)
  rw [Finset.disjoint_union_left] at d
  have size : Q.card = 3*S.card+l.length+1 := by
    rw [e,List.length_append,List.length_replicate]
    omega
  have tw : TW X S Q m :=
    ⟨d.2,fun q h => (f q h).1, fun q h => (f q h).2.1, fun q h => (f q h).2.2⟩
  refine ⟨Q,d.1,tw,budget X hp hu tw size ?_⟩
  intro c hc
  have hz' : c ∈ Z := ⟨(PT.narrower ur hc).1,by simp⟩
  have hl : c ∈ l := by simpa [l]
  exact h _ (List.mem_append_left _ hl) hc.2

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Modular.B
