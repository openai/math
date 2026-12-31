module

public import OAI.NumberTheory.Langlands.BZ.StringCut
import OAI.NumberTheory.Langlands.BZ.SupportProof
import OAI.NumberTheory.Langlands.BZ.Cuts
import OAI.NumberTheory.Langlands.BZ.Fusion
import OAI.NumberTheory.Langlands.BZ.LetterBasic
import OAI.NumberTheory.Langlands.BZ.Central

/-!
# Semistability and the cut slope bound
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BZ.Irr

variable {K : Type} [NontriviallyNormedField K] [LocalFld K]

/-- Signed excess relative to the slope parameter. -/
def excess (t : ℝ) (x : Irr K) := x.rank * (x.slope - t)

@[simp] lemma excess_self (x : Irr K) : x.excess x.slope = 0 := by simp [excess]
@[simp] lemma excess_one (t : ℝ) : (1 : Irr K).excess t = 0 := by simp [excess]

variable {t b : ℝ} {x y z : Irr K}

lemma excess_anti (x : Irr K) : Antitone (fun r => x.excess r) :=
  fun _ _ h => mul_le_mul_of_nonneg_left (sub_le_sub_left h _) (by positivity)

lemma excess_nonneg (h : 0 < x.rank) : 0 ≤ x.excess t ↔ t ≤ x.slope := by
  have p : 0 < (x.rank : ℝ) := by exact_mod_cast h
  rw [excess, mul_nonneg_iff_of_pos_left p, sub_nonneg]

lemma excess_pos (h : 0 < x.rank) : 0 < x.excess t ↔ t < x.slope := by
  have p : 0 < (x.rank : ℝ) := by exact_mod_cast h
  rw [excess, mul_pos_iff_of_pos_left p, sub_pos]

lemma excess_zero (h : 0 < x.rank) : x.excess t = 0 ↔ x.slope = t := by
  simp [excess,h.ne',sub_eq_zero]

variable [IsUltrametricDist K]

def Lower (x : Irr K) (t : ℝ) : Prop := ∀ p ∈ x.cuts, 0 ≤ p.1.excess t
def Semi (x : Irr K) (t : ℝ) : Prop := x.Lower t ∧ x.excess t = 0

lemma Lower.mono (h : x.Lower b) (e : t ≤ b) : x.Lower t :=
  fun p m => (h p m).trans (p.1.excess_anti e)

variable [StringTheory K]

omit [StringTheory K] in
private lemma exponent_prod (m : Multiset (Letter K)) :
    (m.map (fun s : Letter K => s.toIrr.central)).prod.exponent =
      (m.map (fun s : Letter K => s.toIrr.central.exponent)).sum := by
  induction m using Multiset.induction_on with
  | empty => simp
  | cons a m ih => simp [LocalChar.exponent_mul, ih]

lemma excess_support (x : Irr K) (t : ℝ) :
    x.excess t = (x.support.map (fun s => s.rank * (s.exp - t))).sum := by
  rw [excess, mul_sub, x.rank_mul_slope, x.central_eq_support, exponent_prod,
    ← x.sum_support_rank]
  generalize x.support = m
  induction m using Multiset.induction_on with
  | empty => simp
  | cons a m ih =>
    simp only [Multiset.map_cons, Multiset.sum_cons, Nat.cast_add, add_mul,
      add_sub_add_comm, ih]
    rw [← rank_mul_slope, Letter.slope_toIrr, mul_sub]; rfl

lemma excess_cut (c : (y,z) ∈ x.cuts) (t : ℝ) : y.excess t + z.excess t = x.excess t := by
  simp only [excess_support, ← support_cut c,Multiset.map_add,Multiset.sum_add]

lemma excess_cross (h : z ∈ x.cross y) (t : ℝ) : z.excess t = x.excess t + y.excess t := by
  simp only [excess_support,support_cross h,Multiset.map_add,Multiset.sum_add]

lemma excess_packet {l : List (Irr K)} (h : x ∈ packet l) (t : ℝ) :
    x.excess t = (l.map (excess t)).sum := by
  induction l generalizing x with
  | nil =>
    simp at h
    simp [h]
  | cons y l ih =>
    obtain ⟨z,hz,k⟩ := mem_packet_cons.mp h
    rw [excess_cross k, ih hz, List.map_cons,List.sum_cons]

lemma Lower.nonneg (h : x.Lower t) : 0 ≤ x.excess t :=
  h _ (left_mem_cuts x)

lemma lower_one (t : ℝ) : (1 : Irr K).Lower t := by simp [Lower]

lemma lower_cross (hx : x.Lower t) (hy : y.Lower t) (h : z ∈ x.cross y) :
    z.Lower t := by
  intro p c
  obtain ⟨u,hu,v,hv,k,_⟩ := cut_cross h c
  rw [excess_cross k]
  exact add_nonneg (hx u hu) (hy v hv)

lemma lower_packet {l : List (Irr K)} (k : ∀ y ∈ l, Lower y t) (h : x ∈ packet l) :
    x.Lower t := by
  induction l generalizing x with
  | nil =>
    simp at h
    exact h.symm ▸ lower_one t
  | cons y l ih =>
    simp only [List.forall_mem_cons] at k
    obtain ⟨z,hz,h⟩ := mem_packet_cons.mp h
    exact lower_cross k.1 (ih k.2 hz) h

lemma semi_packet {l : List (Irr K)} (k : ∀ y ∈ l, Semi y t) (h : x ∈ packet l) :
    x.Semi t := by
  refine ⟨lower_packet (fun y m => (k y m).1) h,?_⟩
  rw [excess_packet h]
  refine List.sum_eq_zero fun a m => ?_
  obtain ⟨y,nm,rfl⟩ := List.mem_map.mp m
  exact (k y nm).2

lemma Semi.generic (s : x.Semi t) : x.Generic := by
  by_contra n
  obtain ⟨u,v,w,p,_,_,c,d⟩ := PacketTheory.shift x n
  have lo : t ≤ u.slope := (excess_nonneg p).mp (s.1 _ c)
  have hi : 0 < (u.nu 1).excess t :=
    (excess_pos (show 0 < (u.nu 1).rank from p)).mpr (by
      rw [slope_nu _ p, Complex.one_re]
      linarith)
  exact (add_pos_of_nonneg_of_pos (s.1 _ d) hi).ne' ((excess_cut d t).trans s.2)

private lemma progression (r a : ℝ) (n : ℕ) :
    ((List.range (n+1)).map (fun i : ℕ => r * (a - i))).sum = r * (n+1) * (a - n/2) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.range_succ,List.map_append,List.sum_append,ih,List.map_singleton,List.sum_singleton]
    push_cast
    ring

lemma excess_st (s : Seg K) : s.st.excess s.exp = 0 := by
  rw [excess_support,s.support_st, Seg.letters,Multiset.map_coe, Multiset.sum_coe, List.map_map]
  simp only [Function.comp_def, Seg.exp_letter, add_sub_cancel_left]
  change ((List.range (s.ht+1)).map (fun i => (s.base.rank : ℝ) * _)).sum = 0
  rw [progression,sub_self,mul_zero]

lemma st_slope (s : Seg K) : s.st.slope = s.exp :=
  (excess_zero (x := s.st) s.pos).mp (excess_st s)

private lemma sumPos {R : Type*} [AddCommGroup R] [LinearOrder R] [IsOrderedAddMonoid R]
    {l : Multiset R} (n : l ≠ 0) (p : ∀ r ∈ l, 0 < r) : 0 < l.sum := by
  induction l using Multiset.induction_on with
  | empty => contradiction
  | cons a l ih =>
    rw [Multiset.sum_cons]
    apply add_pos_of_pos_of_nonneg (p _ (by simp))
    rcases eq_or_ne l 0 with rfl|ne
    · simp
    exact (ih ne (fun x h => p _ (Multiset.mem_cons_of_mem h))).le

/-- Some letter exponent on the low side of an average, when the sum
is nonpositive (resp. high side). -/
private lemma witnesses (hp : 0 < x.rank) (t : ℝ) :
    (x.excess t ≤ 0 → ∃ y ∈ x.support, y.exp ≤ t) ∧
    (0 ≤ x.excess t → ∃ y ∈ x.support, t ≤ y.exp) := by
  have ne := x.support_zero_iff.not.mpr hp.ne'
  rw [excess_support]
  constructor
  · intro e
    by_contra! n
    refine e.not_gt (sumPos (by simpa) ?_)
    intro a m
    obtain ⟨y,nm,rfl⟩ := Multiset.mem_map.mp m
    exact mul_pos (by exact_mod_cast y.pos) (sub_pos.mpr (n y nm))
  · intro e
    by_contra! n
    have z : (x.support.map (fun s => s.rank * (s.exp - t))).card ≠ 0 := by simpa
    refine e.not_gt (sumPos (R := ℝᵒᵈ) (Multiset.card_eq_zero.not.mp z) ?_)
    intro a m
    obtain ⟨y,nm,rfl⟩ := Multiset.mem_map.mp m
    exact mul_neg_of_pos_of_neg (by exact_mod_cast y.pos) (sub_neg.mpr (n y nm))

lemma positive_st {s : Seg K} (c : (x,y) ∈ s.st.cuts) (p : 0 < x.rank) (q : 0 < y.rank) :
    0 < x.excess s.exp := by
  by_contra! n
  obtain ⟨a,h,l⟩ := (witnesses p _).1 n
  obtain ⟨b,k,g⟩ := (witnesses q s.exp).2 (by
    linarith [(excess_cut c s.exp).trans (excess_st s)])
  exact (l.trans g).not_gt (Seg.cut_order c h k)

lemma semi_st (s : Seg K) : s.st.Semi s.exp := by
  refine ⟨?_,excess_st s⟩
  rintro ⟨u,v⟩ c
  change 0 ≤ u.excess _
  rcases u.rank.eq_zero_or_pos with e | p
  · simp [excess,e]
  rcases v.rank.eq_zero_or_pos with e | q
  · rw [(left_of_mem_cuts c e).1, excess_st]
  exact (positive_st c p q).le

lemma Semi.center (hx : x.Semi t) {l : List (Seg K)}
    (d : packet (l.map Seg.st) = {x}) : ∀ s ∈ l, s.exp = t := by
  classical
  intro s m
  let r := (l.erase s).map Seg.st
  have perm : (l.map Seg.st).Perm (s.st :: r) := (List.perm_cons_erase m).map _
  rw [packet_perm perm] at d
  obtain ⟨_,c,_⟩ := (lies_of_packet_eq d).cut_cons
  have perm' : (s.st :: r).Perm (r ++ [s.st]) := List.perm_append_comm (l₁ := [s.st])
  rw [packet_perm perm'] at d
  obtain ⟨u,v,e,_,k⟩ := (lies_of_packet_eq d).cut_append
  rw [lies_singleton] at k
  subst v
  rw [← st_slope]
  apply (excess_zero s.pos).mp
  have f : 0 ≤ s.st.excess t := hx.1 _ c
  have g : 0 ≤ u.excess t := hx.1 _ e
  linarith [(excess_cut e t).trans hx.2]

lemma Semi.exists_packet (hx : x.Semi t) :
    ∃ l : List (Seg K), (∀ s ∈ l, s.exp = t) ∧ packet (l.map Seg.st) = {x} := by
  obtain ⟨⟨l⟩,⟨u,e⟩,_⟩ := Seg.greedy x.support
  have d : packet (l.map Seg.st) = {x} := by
    change expand (Multiset.ofList l) = _ at e
    rw [u.packet_st,e,ofSupport_support hx.generic]
  exact ⟨l,hx.center d,d⟩

end OAI.NumberTheory.Langlands.BZ.Irr
