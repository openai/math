module

public import OAI.NumberTheory.Langlands.Bose.Columns.Book
import OAI.NumberTheory.Langlands.Tensor.ByScore.ByScoreProof
import OAI.NumberTheory.Langlands.Tensor.Caps
import OAI.NumberTheory.Langlands.Tensor.Subbox
import OAI.NumberTheory.Langlands.Tensor.Sheet.Product

/-! # Alphabet conventions -/

noncomputable section
namespace OAI.NumberTheory.Langlands.Bose.Columns.Book

open Analysis.Langlands

open _root_.MeasureTheory Tensor

variable {E K I J : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [Field K] [Fintype I] [DecidableEq I] [Fintype J] (B : Book E K I J)

open MvPolynomial Roots

private abbrev Strings (I J : Type) := (I → ℕ) × (J → ℕ)

private def fmt : SFormat E (Strings I J) :=
  (B.R.fmt B.σ.b).prod
    (.pi fun j => .single (B.a j).1 fun n => n*((B.a j).2/B.σ.b))

private def poly (t : J → ℕ) := ∏ j, form (B.L j) ^ t j

private def readout (w : Strings I J) : K := extract B.R.q w.1 (B.poly w.2)

set_option backward.isDefEq.respectTransparency.types false in
private theorem array :
    B.cost Finset.univ = B.σ.p.total B.fmt B.readout := by
  simp only [cost, bill, back, base_apply, probe, tap, Sheet.prod_mk, lower, Sheet.zipWith_mk]
  exact B.σ.sheet.cost_mk _ _

private def incl (n) : Word I J n ↪ Strings I J where
  toFun w := (fun i => w.1 i, fun j => w.2 j)
  inj' _ _ h := Prod.ext (funext fun i => Fin.ext (congrFun (congrArg Prod.fst h) i))
    (funext fun j => Fin.ext (congrFun (congrArg Prod.snd h) j))

private theorem box (n) :
    (format B.R.o B.a n).Subbox B.fmt.fmt (incl n) :=
  Format.Subbox.prod (.pi fun _ => .single _ Fin.val_injective)
    (.pi fun _ => .single _ Fin.val_injective)

set_option backward.isDefEq.respectTransparency.types false in
private theorem finite_total (hb : B.σ.b = 1) (n : ℕ) (hn : B.R.q ≠ 0 → n ≤ B.R.q) :
    finitePrice B.R.o B.a B.L B.σ.p n =
      B.σ.p.total (B.fmt.pull (incl n)) (fun w => B.readout (incl n w)) := by
  rw [finitePrice, ByScore.formula _ _ _ _ B.σ.law, B.σ.sheet.finite]
  · have e : (B.fmt.pull (incl n)).fmt = format B.R.o B.a n :=
      Format.ext (B.box n).fmt
    rw [e]
    refine congrArg wExtend (congrArg₂ _ (funext ?_) (funext ?_))
    · intro w
      have h : allowed B.R.q (incl n w).1 := fun hq i => (w.1 i).isLt.trans_le (hn hq)
      rw [readout, extract_apply, ite_eq_left h]
      rfl
    · intro w
      simp [Fintype.sum_sum_type, fee, incl, fmt, Roots.fmt, hb, finsum_eq_sum_of_fintype]
  · rintro (i|j)
    · exact ⟨(B.R.o i).1, fun _ _ h => by simp [fee, h.1 i (by simp)]⟩
    · exact ⟨(B.a j).1, fun _ _ h => by simp [fee, h.2 j (by simp)]⟩

omit [DecidableEq I] in
private theorem cofinal (P : Finset (Strings I J)) :
    ∃ n, (↑P : Set (Strings I J)) ⊆ Set.range (incl (n+1)) := by
  let f (w : Strings I J) := max (Finset.univ.sup w.1) (Finset.univ.sup w.2)
  refine ⟨P.sup f, fun w hw => ?_⟩
  obtain ⟨l,r⟩ := max_lt_iff.mp
    (show f w < P.sup f + 1 from Nat.lt_succ_of_le (Finset.le_sup hw))
  exact ⟨(fun i => ⟨_, lt_of_le_of_lt (Finset.le_sup (Finset.mem_univ i)) l⟩,
    fun j => ⟨_, lt_of_le_of_lt (Finset.le_sup (Finset.mem_univ j)) r⟩), rfl⟩

private theorem support (hq : B.R.q ≠ 0) (w : Strings I J) (hw : B.readout w ≠ 0) :
    w ∈ Set.range (incl B.R.q) := by
  have hm : allowed B.R.q w.1 := by
    by_contra h
    exact hw (by rw [readout, extract_apply, ite_eq_right h])
  have ht j : w.2 j < B.R.q := by
    by_contra! h
    obtain ⟨c,e⟩ : form (B.L j) ^ B.R.q ∣ B.poly w.2 :=
      (pow_dvd_pow _ h).trans (Finset.dvd_prod_of_mem _ (Finset.mem_univ j))
    apply hw
    rw [readout, e]
    exact B.hidden _ hq _ (by rw [back, base, Sheet.values_mk]; exact Set.mem_range_self _) _
  exact ⟨(fun i => ⟨_, hm hq i⟩, fun j => ⟨_, ht j⟩), rfl⟩

public theorem alphabet (hb : B.σ.b = 1) :
    price B.R.o B.a B.L B.σ.p B.R.q = B.cost Finset.univ := by
  rw [price, B.array]
  split
  next h =>
    rw [B.σ.sheet.total_iSup _ _ (fun n => incl (n+1)) (fun _ => (B.box _).box) cofinal]
    exact iSup_congr fun n => B.finite_total hb _ (fun h' => (h' h).elim)
  next h =>
    rw [B.finite_total hb _ (fun _ => le_rfl)]
    refine B.σ.sheet.pad (incl B.R.q)
      ⟨fun _ _ _ => Iff.rfl, fun _ => rfl, fun w hw => ?_⟩ (fun _ _ => rfl)
    by_contra he
    exact hw (B.support h w he)

end OAI.NumberTheory.Langlands.Bose.Columns.Book
