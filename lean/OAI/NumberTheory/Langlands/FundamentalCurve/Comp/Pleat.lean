module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Comp.Share
public import OAI.NumberTheory.Langlands.FundamentalCurve.Comp.Polish
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Toric.SiteBasic

/-! Bins in each vertical packet at a dyadic grid, together
giving a single partition. -/

@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands.FundamentalCurve.Comp
open ArithmeticIntersections Toric Shutter DyadRoot

variable {C : Ac} [Abel C] [Measured C] [LengthComplete C] {X : C}

abbrev Flute (k n : ℕ) := grid k × Fin n

def stride (k n : ℕ) := 1/(2^k * (n : ℝ))

def pin {k} (z : grid k) := Site.ofDyad z.val

lemma pin_dot {k} (z : grid k) : Dot (pin z) := dot_root _

lemma pin_ne {k} (z : grid k) : pin z ≠ .infinity := by simp [pin,Site.ofDyad]

lemma pin_inj {k} : Function.Injective (@pin k) :=
  Site.ofDyad_injective.comp Subtype.val_injective

namespace MDS
variable {k n : ℕ}

def notch (k : ℕ) (i : Fin (n+1)) : ℝ := i.val * stride k n

lemma notch_mono (k : ℕ) : Monotone (notch (n := n) k) :=
  fun _ _ l => mul_le_mul_of_nonneg_right (Nat.cast_le.mpr l) (by unfold stride; positivity)

@[simp] lemma notch_zero : notch k (0 : Fin (n+1)) = 0 := by simp [notch]

variable [NeZero n]

@[simp] lemma notch_last : notch k (Fin.last n) = 1/2^k := by
  unfold notch stride
  rw [Fin.val_last]
  have : (n:ℝ) ≠ 0 := by exact_mod_cast NeZero.ne n
  field_simp

lemma notch_mem (i : Fin (n+1)) : notch k i ∈ Set.Icc 0 (1/2^k) :=
  ⟨by simpa using notch_mono k (Fin.zero_le i), by simpa using notch_mono k (Fin.le_last i)⟩

variable (a : MDS X) [Fintype (grid k)]

open Classical
def toothpick (z : grid k) (i : Fin (n+1)) : Stencil a.w (Option (grid k)) where
  pt x := Option.elim x Site.infinity pin
  inj := by
    rintro (_|x) (_|y) h
    · rfl
    · exact ((pin_ne _).symm h).elim
    · exact (pin_ne _ h).elim
    · exact congrArg _ (pin_inj h)
  d j := j.elim (a.w*(1/2^k-notch k i)) (fun x =>
    a.w/2^k - (if x = z then a.w*(1/2^k-notch k i) else 0))
  nn := by
    rintro (_|x)
    · exact mul_nonneg a.pos.le (sub_nonneg.mpr (notch_mem _).2)
    · simp only [Option.elim]
      split
      · rw [mul_sub,←mul_div_assoc,mul_one,sub_sub_cancel]
        exact mul_nonneg a.pos.le (notch_mem i).1
      · have := a.pos
        simp only [sub_zero]
        positivity
  sum := by
    rw [Fintype.sum_option]
    simp only [Option.elim,Finset.sum_sub_distrib]
    rw [Fintype.sum_ite_eq',Finset.sum_const,Finset.card_univ,
      ←Nat.card_eq_fintype_card,card_grid,nsmul_eq_mul,Nat.cast_pow,Nat.cast_ofNat]
    field_simp
    ring

def wick (z : grid k) (i : Fin (n+1)) :=
  (a.tiles (a.toothpick z i)).tab (some z)

variable (z : grid k) (i : Fin (n+1))

lemma wick_lit :
    (a.wick z i).lit = a.pkt (pin z) (a.w * notch k i) := by
  rw [wick, ←Facets.part,part]
  change a.pkt (pin z) (_ - (if z = z then _ else _)) = _
  rw [ite_eq_left rfl]
  congr 1
  ring

lemma wick_dim :
    (a.wick z i).dim =
      a.pkt Site.infinity (a.w*(1/2^k-notch k i)) ⊔
        ⨆ x : {x // x ≠ z}, a.pkt (pin x.val) (a.w/2^k) := by
  rw [wick,Facets.dim]
  have e x (n : x ≠ z) :
      (a.tiles (a.toothpick z i)).part (some x) = a.pkt (pin x) (a.w/2^k) := by
    rw [part]
    change a.pkt (pin x) (_ - (if x = z then _ else _)) = _
    rw [ite_eq_right n,sub_zero]
  refine le_antisymm (iSup_le ?_) (sup_le (le_iSup_of_le ⟨none,by simp⟩ le_rfl) (iSup_le ?_))
  · rintro ⟨_|x,h⟩
    · exact le_sup_left
    have n : x ≠ z := by simpa using h
    refine (e x n).le.trans (le_trans ?_ le_sup_right)
    exact le_iSup_of_le ⟨_,n⟩ le_rfl
  · rintro ⟨x,n⟩
    exact le_iSup_of_le ⟨some x,by simpa⟩ (e x n).ge

lemma wick_mono : Monotone (a.wick z : Fin (n+1) → _) := by
  intro i j l
  constructor
  · rw [wick_lit,wick_lit]
    exact a.mono _ (mul_le_mul_of_nonneg_left (notch_mono k l) a.pos.le)
  · rw [wick_dim,wick_dim]
    exact sup_le_sup (a.mono _ (mul_le_mul_of_nonneg_left
      (sub_le_sub_left (notch_mono k l) _) a.pos.le)) le_rfl

lemma wick_other {y} (e : y ≠ z) :
    a.pkt (pin y) (a.w/2^k) ≤ (a.wick z i).dim := by
  rw [wick_dim]
  exact le_trans (le_iSup_of_le ⟨y,e⟩ le_rfl) le_sup_right

lemma wick_top : (a.wick z i).lit ≤ a.pkt (pin z) (a.w/2^k) := by
  apply le_trans (a.wick_mono z (Fin.le_last i)).1
  rw [wick_lit,notch_last,←mul_div_assoc,mul_one]

lemma join_wick : (⨆ z : grid k, (a.wick z (Fin.last n)).lit) = ⊤ := by
  let r : Stencil a.w (grid k) := ⟨pin,pin_inj,fun _ => a.w/2^k, fun _ =>
    div_nonneg a.pos.le (by positivity), by
      rw [Finset.sum_const,Finset.card_univ,←Nat.card_eq_fintype_card,
        card_grid,nsmul_eq_mul,Nat.cast_pow,Nat.cast_ofNat]
      field_simp⟩
  simp only [wick_lit,notch_last,←mul_div_assoc,mul_one]
  exact a.fill r

def curl (j : Fin n) :=
  (compat_of_le (a.wick_mono z j.castSucc_lt_succ.le)).symm.compl_right.both

lemma curl_lit (j : Fin n) :
    (a.curl z j).lit = (a.wick z j.succ).lit ⊓ (a.wick z j.castSucc).dim := rfl

lemma curl_dim (j : Fin n) :
    (a.curl z j).dim = (a.wick z j.succ).dim ⊔ (a.wick z j.castSucc).lit := rfl

lemma join_curl :
    (a.wick z i).lit ≤ ⨆ j : Fin n, (a.curl z j).lit := by
  induction i using Fin.induction with
  | zero =>
    rw [wick_lit,notch_zero,mul_zero,a.bot _ le_rfl]
    exact bot_le
  | succ i ih =>
    have k := (compat_of_le (a.wick_mono z i.castSucc_lt_succ.le)).1
    rw [←k.split]
    refine sup_le (inf_le_left.trans ih) (le_iSup_of_le i ?_)
    rw [curl_lit,inf_comm]

lemma curl_apart {y} {j l : Fin n} (e : (z,j) ≠ (y,l)) :
    (a.curl z j).lit ≤ (a.curl y l).dim := by
  rw [curl_lit,curl_dim]
  by_cases h : z = y
  · subst y
    rcases lt_or_gt_of_ne (by simpa using e : j ≠ l) with u|u
    · exact inf_le_left.trans ((a.wick_mono z (show j.succ ≤ l.castSucc from u)).1.trans le_sup_right)
    · exact inf_le_right.trans ((a.wick_mono z (show l.succ ≤ j.castSucc from u)).2.trans le_sup_left)
  · exact inf_le_left.trans ((a.wick_top ..).trans ((a.wick_other y l.succ h).trans le_sup_left))

variable (k n)

def pleat : Facets X (Flute k n) where
  tab e := a.curl e.1 e.2
  apart _ _ := a.curl_apart _
  full := top_unique ((a.join_wick (k := k) (n := n)).ge.trans (iSup_le fun y =>
    (a.join_curl y (Fin.last n)).trans (iSup_le fun j =>
      le_iSup_of_le (y,j) le_rfl)))

end OAI.NumberTheory.Langlands.FundamentalCurve.Comp.MDS
