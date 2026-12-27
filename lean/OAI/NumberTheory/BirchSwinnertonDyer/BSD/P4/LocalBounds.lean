module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.WrdCoeff
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Coeff.LocalAccess
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.MatRep.Fee
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Hodge.D
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.CoeffAPI
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Height
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Coeff.LocalClosure
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.MatRep.Finish
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.MatRep.VIso
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Hodge.BaseExtension
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.LocalBasic


@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4

open Common Hodge

variable {p q : Nat.Primes}

namespace Coeff

/-- No positive upper action above U for this pair of primes.
Applications take U nonnegative. -/
def Stops (X : Coeff) (q p : Nat.Primes) (U : ℝ) : Prop :=
  ∀ u > U, ∀ g ∈ localUpper ℚ_[q] u, (X.atPrime q p).act g = 1

/-- Local bounds at q, with explicit semistability field. -/
structure LocalBound (X : Coeff) (K : Base q) (U : ℝ) : Prop where
  st : IsST K ((X.localRep q).V.res K.iota)
  stops {p : Nat.Primes} (h : p ≠ q) : X.Stops q p U

variable {X Y : Coeff} {K L : Base q} {U V : ℝ}

lemma Stops.mono (h : X.Stops q p U) (le : U ≤ V) : X.Stops q p V :=
  fun u hu => h u (le.trans_lt hu)

lemma LocalBound.mono (h : X.LocalBound K U) (he : K ≤ L) (le : U ≤ V) :
    X.LocalBound L V where
  st := by
    rw [show L.iota = K.iota.comp (K.res L he) from DFunLike.ext _ _ (fun g => (K.iota_res L he g).symm)]
    exact h.st.res L he
  stops hp := (h.stops hp).mono le

lemma GoodAt.localBound (h : X.GoodAt q) (K : Base q) (U : ℝ) :
    X.LocalBound K U where
  st := h.isCris.adm.isST.resBase K
  stops hp u _ _ hg := h.unram hp (localUpper_le_inertia _ u hg)

lemma LocalBound.tensor (h : X.LocalBound K U) (g : Y.LocalBound K U) :
    (X.tensor Y).LocalBound K U where
  st := by
    let A := (X.localRep q).res K.iota
    let B := (Y.localRep q).res K.iota
    have ha : IsST K A.V := h.st
    have hb : IsST K B.V := g.st
    rw [localRep, atPrime_tensor]
    exact (ha.tensor hb).iso (A.VTensorIso B)
  stops hp u hu f hf := by
    rw [atPrime_tensor]
    exact (congrArg₂ Matrix.kronecker (h.stops hp u hu f hf) (g.stops hp u hu f hf)).trans
      Matrix.one_kronecker_one

lemma LocalBound.dual (h : X.LocalBound K U) :
    X.dual.LocalBound K U where
  st := by
    let A := (X.localRep q).res K.iota
    have ha : IsST K A.V := h.st
    rw [localRep, atPrime_dual]
    exact ha.dual.iso A.VDualIso
  stops hp u hu f hf := by
    rw [atPrime_dual, MatRep.dual_act]
    exact (congrArg Matrix.transpose (h.stops hp u hu f⁻¹ (Subgroup.inv_mem _ hf))).trans
      Matrix.transpose_one

/-- Least nonnegative upper stopper, if any. -/
def stopFee (X : Coeff) (q p : Nat.Primes) : ℝ :=
  sInf {u | 0 ≤ u ∧ X.Stops q p u}

lemma stopFee_nonneg (X : Coeff) (q p) : 0 ≤ X.stopFee q p :=
  Real.sInf_nonneg fun _ h => h.1

lemma Stops.stopFee_le (h : X.Stops q p U) (hu : 0 ≤ U) : X.stopFee q p ≤ U :=
  csInf_le ⟨0, fun _ h => h.1⟩ ⟨hu,h⟩

lemma Stops.stopFee (h : X.Stops q p U) : X.Stops q p (X.stopFee q p) := by
  rintro u hu
  obtain ⟨_,⟨_,g⟩,le⟩ := (csInf_lt_iff (s := {u | 0 ≤ u ∧ X.Stops q p u}) ⟨0, fun _ h => h.1⟩
    ⟨_, le_max_left 0 U, h.mono (le_max_right ..)⟩).mp hu
  exact g _ le

end Coeff

lemma Primary.localBound (A : Primary) (q : Nat.Primes) :
    ∃ (K : Base q) (U : ℝ), 0 ≤ U ∧ A.obj.LocalBound K U := by
  obtain ⟨K,_,hk⟩ := ((MatRep.drWeights_iff ..).mp (A.height_spec.localRep q)).1.potential
  rw [Base.res_base] at hk
  obtain ⟨U,hu⟩ := Coeff.ramBounded_iff.mp (A.ramBounded q)
  exact ⟨K,max 0 U,le_max_left ..,hk,fun hp v hv g hg =>
    hu _ hp g (antitone_localUpper _ ((le_max_right _ U).trans hv.le) hg)⟩

namespace WW

variable {L : Type} {w : WW L}

lemma coeff_localBound {K : Base q} {U : ℝ}
    (h : w.All fun a _ => a.prim.obj.LocalBound K U) :
    w.coeff.LocalBound K U := by
  induction w with
  | base => exact (Coeff.GoodAt.trivial _ q).localBound K U
  | atom a _ =>
    rw [all_atom] at h
    rcases a with ⟨A,_|_⟩
    · exact h
    · exact h.dual
  | mul x y ih jh =>
    rw [all_mul] at h
    exact (ih h.1).tensor (jh h.2)

lemma coeff_goodAt (h : w.All fun a _ => a.prim.obj.GoodAt q) :
    w.coeff.GoodAt q := by
  induction w with
  | base => exact Coeff.GoodAt.trivial _ q
  | atom a _ =>
    rw [all_atom] at h
    rcases a with ⟨A,_|_⟩
    · exact h
    · exact h.dual
  | mul x y ih jh =>
    rw [all_mul] at h
    exact (ih h.1).tensor (jh h.2)

/-- Use only primary letters from a prescribed alphabet, and their duals. -/
def OverAlphabet (w : WW L) (F : Set Primary) : Prop := w.All fun a _ => a.prim ∈ F

lemma over_finite (w : WW L) : ∃ F, F.Finite ∧ w.OverAlphabet F :=
  ⟨_, List.finite_toSet (w.atoms.map fun i => i.1.prim),
    fun _ _ h => List.mem_map.mpr ⟨_, h, rfl⟩⟩

variable {F : Set Primary}

/-- One finite Galois semistability field and one upper bound
work simultaneously for the entire alphabet, with all tensors. -/
theorem common_localBound (hF : F.Finite) (q : Nat.Primes) :
    ∃ (K : Base q) (U : ℝ), Normal ℚ_[q] K ∧ 0 ≤ U ∧
      ∀ {L} {w : WW L}, w.OverAlphabet F → w.coeff.LocalBound K U := by
  choose A u _ h using fun i : F => i.val.localBound q
  have := hF.fintype
  have : Nonempty (Base q) := ⟨Hodge.base q⟩
  obtain ⟨K,hK⟩ := (Set.finite_range A).bddAbove
  let K' := Base.ofField (IntermediateField.normalClosure ℚ_[q] K.range (PadicAlgCl q))
  have he : K ≤ K' := by
    rw [Base.le_iff, Base.range_ofField]
    exact K.range.le_normalClosure
  obtain ⟨U,hU⟩ := (Set.finite_range u).bddAbove
  refine ⟨K',max 0 U,?_,le_max_left .., fun hw => coeff_localBound (fun a l hm => ?_)⟩
  · change Normal _ (IntermediateField.normalClosure ..)
    exact inferInstanceAs (Normal ℚ_[q] (IntermediateField.normalClosure ℚ_[q] K.range (PadicAlgCl q)))
  exact (h ⟨_,hw a l hm⟩).mono ((hK (Set.mem_range_self _)).trans he)
    (le_max_of_le_right (hU (Set.mem_range_self _)))

def alphabetGood (F : Set Primary) (q : Nat.Primes) : Prop :=
  ∀ A ∈ F, A.obj.GoodAt q

lemma eventually_good (hF : F.Finite) : ∀ᶠ q in Filter.cofinite, alphabetGood F q :=
  hF.eventually_all.mpr fun A _ => A.eventually_goodAt

lemma OverAlphabet.goodAt (hw : w.OverAlphabet F) (g : alphabetGood F q) :
    w.coeff.GoodAt q :=
  coeff_goodAt fun a l h => g _ (hw a l h)

end WW

/-- A single cost coefficient at q working for disk and away fees.
May use this even where better constants apply to individual primes. -/
structure Coeff.BudgetAt (X : Coeff) (q : Nat.Primes) (C : ℝ) : Prop where
  nonneg : 0 ≤ C
  disk : (X.localRep q).fee ≤ C
  stops {p : Nat.Primes} (h : p ≠ q) : X.Stops q p C

lemma Coeff.GoodAt.budgetAt {X : Coeff} (h : X.GoodAt q) : X.BudgetAt q 0 :=
  ⟨le_rfl, h.isCris.fee_eq_zero.le, (h.localBound (base q) 0).stops⟩

namespace WW

/-- A uniform fee schedule for words over F.
No bound on tensor length. -/
structure Reserves (F : Set Primary) (C : Nat.Primes → ℝ) : Prop where
  nonneg (q : Nat.Primes) : 0 ≤ C q
  ordinary {q : Nat.Primes} (h : alphabetGood F q) : C q = 0
  eventual : ∀ᶠ q in Filter.cofinite, alphabetGood F q
  covers {L} {w : WW L} (h : w.OverAlphabet F) (q : Nat.Primes) : w.coeff.BudgetAt q (C q)

theorem reserves {F : Set Primary} (hF : F.Finite) : ∃ C, Reserves F C := by
  have each (q) : ∃ c, 0 ≤ c ∧ (alphabetGood F q → c = 0) ∧
      ∀ {L} {w : WW L}, w.OverAlphabet F → w.coeff.BudgetAt q c := by
    by_cases g : alphabetGood F q
    · exact ⟨_, le_rfl, fun _ => rfl, fun hw => (hw.goodAt g).budgetAt⟩
    obtain ⟨K,U,_,_,ok⟩ := common_localBound hF q
    obtain ⟨c,hc,_,bound⟩ := MatRep.uniform_fee K
    have nn := hc.trans (le_max_left c U)
    exact ⟨_,nn, fun h => (g h).elim, fun hw => ⟨nn,
      (bound _ (ok hw).st).trans (le_max_left ..),
      fun hp => ((ok hw).stops hp).mono (le_max_right ..)⟩⟩
  choose C a b c using each
  exact ⟨C,a,b _,eventually_good hF,fun hw q => c q hw⟩

end WW
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4
