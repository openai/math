module
public import OAI.NumberTheory.EllipticRank.Apex.Gas.Flash

@[expose] public section
set_option autoImplicit false
noncomputable section
open scoped Classical

namespace OAI.NumberTheory.EllipticRank.Apex

open MvPolynomial
open OAI.NumberTheory.RankCircuits OAI.NumberTheory.ExtendedRiemannHypothesis OAI.NumberTheory.Transcendence.Tensor ScoreSector Chip Bose Bose.Device

variable {S σ K I : Type} [Fintype σ] [Field K]
variable {W : Finset S → ℝ} {v : AbsoluteValue K ℝ}

namespace Gas
variable (g : Gas S σ) (P : Price W v)
variable [Fintype I] {D : σ → ℕ}

abbrev Letter := g.Index (σ →₀ ℕ)
abbrev Page (I : Type) [Fintype I] (D : σ → ℕ) := (g.batch I).Index (Reg I D)

/-- Exponents for one copy. -/
def piece (m : Reg I D) (i : I) : σ →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm (m.copy i)

/-- Page (register-gas index) as word of single-copy indices. -/
def word (x : g.Page I D) (i : I) : g.Letter :=
  (Finsupp.equivFunOnFinite.symm (fun s => x.1 (i,s)),fun s => x.2.1 (i,s),
    piece x.2.2 i)

lemma page (y : I → g.Letter) (h : ∀ s, (∑ i, (y i).2.2 s) = D s) :
    ∃ x : g.Page I D, g.word x = y :=
  ⟨(Finsupp.equivFunOnFinite.symm (fun j => (y j.1).1 j.2),
    fun j => (y j.1).2.1 j.2,
    fun s => ⟨fun i => (y i).2.2 s,h s⟩), by ext <;> rfl⟩

variable (K) (p : Reg I D → ℝ) (b : (σ →₀ ℕ) → ℝ)

lemma word_rel (s : S) (x y : g.Page I D) :
    (g.reg K p).loc.rel s x y ↔
      ∀ i, (g.steam K id b).loc.rel s (g.word x i) (g.word y i) := by
  constructor
  · intro h i
    exact ⟨fun e => Finsupp.ext (fun t => DFunLike.congr_fun (h.1 e) (i,t)),
      fun t => h.2.1 (i,t),fun e => congrArg (fun m => piece m i) (h.2.2 e)⟩
  · intro h
    refine ⟨fun e => Finsupp.ext (fun ⟨i,t⟩ => DFunLike.congr_fun ((h i).1 e) t),
      fun ⟨i,t⟩ => (h i).2.1 t,fun e => ?_⟩
    ext t i
    exact DFunLike.congr_fun ((h i).2.2 e) t

lemma word_val (x : g.Page I D) :
    (g.reg K p).val x = ∏ i, (g.steam K id b).val (g.word x i) := by
  unfold reg
  rw [steam_val]
  conv => rhs; arg 2; ext; rw [steam_val,id_eq]
  split
  · rename_i h
    exact (Finset.prod_eq_one fun i _ => ite_eq_left
      (Finsupp.ext fun s => DFunLike.congr_fun h (i,s))).symm
  · rename_i h
    obtain ⟨i,ne⟩ : ∃ i, g.flow (g.word x i).2.1 + (g.word x i).2.2 ≠ (g.word x i).1 := by
      by_contra! e
      exact h (Finsupp.ext fun ⟨i,s⟩ => DFunLike.congr_fun (e i) s)
    exact (Finset.prod_eq_zero (Finset.mem_univ i) (ite_eq_right ne)).symm

/-- Register score from single-copy scores. -/
def total (m : Reg I D) := ∑ i, b (piece m i)

lemma word_score (x : g.Page I D) (c : ℝ) (h : p x.2.2 = total b x.2.2 + c) :
    (g.reg K p).w x = (∑ i, (g.steam K id b).w (g.word x i)) + c := by
  simp [out,facet,batch,linear,h,total,word,
    Finset.sum_add_distrib,Fintype.sum_prod_type,add_assoc]
  rfl

variable {K}

/-- Register gas price bounded by length times single-copy
price bound: local pullback. -/
lemma reg_upper {x : ℝ} (paid : (g.steam K id b).price P ≤ x) :
    (g.reg K (total (I := I) (D := D) b)).price P ≤ (Fintype.card I * x : ℝ) := by
  have power := P.sector_tpi (fun _ : I => (g.steam K id b).isScore)
    (fun _ => (g.steam K id b).val)
  unfold Device.price
  refine le_trans (le_trans ?_ power.le) ?_
  · refine P.sector_le_of_pull (f := g.word)
      (fun _ _ _ h => (g.word_rel K _ b _ _ _).mp h)
      (fun y => g.word_val K _ b y) ?_
    intro y
    exact (g.word_score K _ b y 0 (by simp)).trans (add_zero _)
  · simp only [Finset.sum_const,Finset.card_univ]
    rw [←nsmul_eq_mul,EReal.coe_nsmul]
    exact nsmul_le_nsmul_right paid _

lemma total_linear (c : σ → ℝ) (m : Reg I D) :
    total (linear c) m = ∑ s, c s * D s := by
  simp only [total,linear, AddMonoidHom.coe_mk, ZeroHom.coe_mk]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [←Finset.mul_sum,←Nat.cast_sum]
  exact congrArg (fun n : ℕ => c s * n) (m s).total

/-- Histogram trial maps into register gas since center totals
constant. Thus register gas price bounded below by trial payoff
times length. Also account for uniform score shift. -/
lemma reg_lower (t : Trial (g.steam K id b).loc) (ht : t.Hist)
    (j : t.A) (nz : t.read (g.steam K id b).val j ≠ 0)
    (vec : σ → ℕ) (hv : ∀ s, ∑ i, (t.word j i).2.2 s = vec s)
    (c : ℝ) (p : Reg t.I vec → ℝ) (h : ∀ m, p m = total b m + c) :
    (t.payoff P (g.steam K id b).w (g.steam K id b).val j * t.len + c : ℝ)
      ≤ (g.reg K p).price P := by
  have sheets (a : t.A) : ∃ x : g.Page t.I vec, g.word x = t.word a := by
    apply g.page
    obtain ⟨e,he⟩ := ht a j g.core
    intro s
    rw [←hv s,←Equiv.sum_comp e (fun i => (t.word j i).2.2 s)]
    exact Finset.sum_congr rfl fun i _ => DFunLike.congr_fun ((he i).2.2 rfl) s
  choose f hf using sheets
  rw [Trial.payoff,div_mul_cancel₀ _ t.cast_len_pos.ne',add_assoc,
    ←P.sector_const_score t.M _ (fun e => nz (congrFun e j))]
  refine P.sector_le_of_pull (f := f) ?_ ?_ ?_
  · intro s a a' e
    apply (g.word_rel K p b _ _ _).mpr
    rw [hf,hf]
    exact fun i => t.loc i s e
  · intro a
    rw [g.word_val K p b,hf]; rfl
  · intro a
    rw [g.word_score K p b _ c (h _),hf,
      ht.flat (g.steam K id b).isScore j a]
    rfl

end Gas
end OAI.NumberTheory.EllipticRank.Apex
