module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Realization.Chart
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.AQSupport
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Realization.Driver
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Realization.Contract.ContractAccess

public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Realization

open _root_.OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory P3 P3.Support P3.Vol SharedCat

variable (R : Realization)

private theorem spectator [R.World] {f : Digits.Word R} (hf : Digits.Integral f) :
    ∃ t : Set ℝ, t.Countable ∧ Digits.Spectator t hf := by
  have e (m : {m : ℕ // m ≠ 0}) :
      ∃ t : Set ℝ, t.Countable ∧ Digits.Quiet t (Digits.ink m.val hf) := by
    have : NeZero m.val := ⟨m.property⟩
    exact Driver.stable (Digits.ink m.val hf)
  choose t ct ht using e
  refine ⟨_,Set.countable_iUnion ct,fun m h g hg q => ?_⟩
  exact ht ⟨m,h⟩ g hg fun i hi => q i (Set.mem_iUnion.mpr ⟨⟨m,h⟩,hi⟩)

variable (f : R.W ⟶ R.W) (hf : f.Integral) (p : Nat.Primes)

attribute [local irreducible] Adic.Hat

private theorem adic_lift :
    ∃ x : R.Fi p, (R.fc p x).coeHom = f.adic p ∧ ∀ k,
      R.red (dvd_zero (p.val^k)) (End.of (f.disc hf)) = R.redF p k x := by
  obtain ⟨x,hx⟩ := R.fci_surjective p (End.of (Adic.Hat.map p (f.disc hf)))
  have e : (R.fci p x).coeHom = Adic.Hat.map p (f.disc hf) := congrArg End.coeHom hx
  refine ⟨x, ?_, fun k => (R.red_iff ..).mpr ?_⟩
  · rw [R.fc_val, e, Lat.adic_integral p f hf]
  · change f.disc hf ≫ _ = _
    rw [← ι_fcπ, ← Adic.Hat.ι_map_assoc, ← e, fci_π]
    exact (Category.assoc (Adic.ι ..) (R.fcπ p k) _).symm

private theorem F_comm {s : Set ℝ} (x : R.Fi p)
    (h : ∀ k y, y ∈ R.finiteSupport (p.val ^ k) s → Commute (R.redF p k x) y)
    (y : R.F p) (hy : y ∈ R.Fsupport p s) : Commute (x : R.F p) y := by
  obtain ⟨k,z,hz,e⟩ := hy
  have c : Commute x z := by
    refine R.redF_ext p fun j => ?_
    rw [map_mul,map_mul]
    exact h j _ (hz j)
  have c' : Commute (x : R.F p) z := c.map (R.fi p).subtype
  apply smul_right_injective _ (show ((p.val^k : ℕ) : ℚ_[p]) ≠ 0 from
    Nat.cast_ne_zero.mpr (pow_ne_zero k p.prop.ne_zero))
  dsimp only
  rw [Nat.cast_smul_eq_nsmul, Nat.cast_smul_eq_nsmul]
  rw [← mul_smul_comm, ← smul_mul_assoc, e]
  exact c'

include hf in
theorem safety [R.World] :
    ∃ t : Set ℝ, t.Countable ∧ ∀ s, Disjoint s t →
      (∀ x ∈ R.realSupport s, Commute (End.of f.arch) x) ∧
      ∀ p x, x ∈ R.Fsupport p s → Commute (End.of (f.adic p)) (R.fc p x) := by
  obtain ⟨t,ct,ht⟩ := spectator R (f := End.of f) hf
  refine ⟨t,ct,fun s hd => ⟨?_,?_⟩⟩
  · intro x hx
    rw [Contract.eq_realSupport] at hx
    exact Commute.symm (Digits.hut_comm hx (y := Digits.arch R (End.of f))
      fun _ hy => ((R.program.watch rfl ct hd ht).comm hy).map _)
  · intro p x hx
    obtain ⟨z,e,hz⟩ := adic_lift R f hf p
    rw [←e]
    refine (F_comm R p z ?_ x hx).map (R.fc p)
    intro k y hy
    rw [finiteSupport,Contract.eq_relations] at hy
    rw [←hz]
    exact ((preserves_graphRel _ _).mp
      (R.program.system_watch rfl ct hd ht (A := Digits.picture y) hy)).symm

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Realization
