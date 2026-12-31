module

public import OAI.NumberTheory.Langlands.Body.BodyEstimates

/-!
Slots for packing two body chains. Local geometry.
-/

@[expose] public section
noncomputable section

open OAI.NumberTheory.Langlands

namespace OAI.Combinatorics.Langlands.TCProof

open scoped Pointwise Classical
open Finset
open Body (subgroup)

variable {W : Type} [AddCommGroup W]

/-- A family of nonempty finite subsets of W (slots). -/
structure Slots (W : Type) where
  I : Type
  [fin : Fintype I]
  U : I → Set W
  ne : ∀ i, (U i).Nonempty

attribute [instance] Slots.fin

namespace Slots
variable (P : Slots W)

def count : ℕ := Fintype.card P.I

/-- Slots supported on (the four-fold sum of) A. -/
def inside (A : Body W) : Finset P.I :=
  univ.filter (fun i => P.U i ⊆ (↑((4:ℕ) • A) : Set W))

def score (A : Body W) : ℝ := ∑ i ∈ P.inside A, logSize (P.U i)

/-- Sums over a subfamily of slots outside A are separated modulo A. -/
def Separated (A : Body W) : Prop :=
  ∀ (s : Finset P.I), (∀ i ∈ s, i ∉ P.inside A) →
    ∀ x y : (i : s) → P.U i,
    ((∑ i, (x i).val) - ∑ i, (y i).val) ∈ A → x = y

theorem mem_inside {i : P.I} {A : Body W} :
    i ∈ P.inside A ↔ P.U i ⊆ (↑((4:ℕ) • A) : Set W) := by simp [inside]

theorem mono : Monotone P.inside := by
  intro _ _ h i hi
  exact (P.mem_inside).mpr (((P.mem_inside).mp hi).trans (nsmul_le_nsmul_right h 4))

theorem subgroup_inside {H : AddSubgroup W} {i : P.I} :
    i ∈ P.inside (subgroup H) ↔ P.U i ⊆ H := by
  rw [P.mem_inside]
  have : (4:ℕ) • subgroup H = subgroup H := by
    rw [show (4:ℕ) = 2 * 2 from rfl, mul_smul, two_smul, two_smul, Body.subgroup_add_self,
      Body.subgroup_add_self]
  rw [this, Body.coe_subgroup]

@[simp] theorem inside_top : P.inside ⊤ = univ := by
  rw [← Body.subgroup_top]
  ext; rw [subgroup_inside]; simp

theorem zero_weight {i : P.I} (hi : i ∈ P.inside 0) : logSize (P.U i) = 0 := by
  have : P.U i ⊆ {0} := by simpa using P.mem_inside.mp hi
  rw [Set.eq_singleton_iff_nonempty_unique_mem.mpr ⟨P.ne i, this⟩, logSize_singleton]

theorem score_zero : P.score 0 = 0 := sum_eq_zero fun _ => P.zero_weight

end Slots


theorem bulk_sum {ι : Type} [Fintype ι] {x : ι → W} {Z : Body W} {k n : ℕ}
    (hn : Fintype.card ι ≤ n) (hx : ∀ i, x i ∈ k • Z) :
    ∑ i, x i ∈ (n*k) • Z := by
  have h := Body.sum_mem (s := univ) (fun i _ => hx i)
  simpa [mul_smul] using (nsmul_le_nsmul_left (k • Z).nonneg hn
    (show ∑ i, x i ∈ Fintype.card ι • (k • Z) by simpa using h))

def Apart (s : Set W) (A : Body W) : Prop := ∀ x ∈ s, ∀ y ∈ s, x-y ∈ A → x = y

variable [Finite W]

private theorem exists_net (A B : Body W) :
    ∃ s : Set W, s.Nonempty ∧ s ⊆ A ∧ Apart s B ∧ (A : Set W) ⊆ s + B := by
  let T := {s : Set W | 0 ∈ s ∧ s ⊆ A ∧ Apart s B}
  have ht : T.Nonempty := ⟨{0}, by simp [T, Apart]⟩
  obtain ⟨s, ⟨h0, ha, hs⟩, hmax⟩ := T.toFinite.exists_maximalFor id T ht
  refine ⟨s, ⟨_, h0⟩, ha, hs, ?_⟩
  intro x hx
  by_contra h
  have hn y (hy : y ∈ s) (hy' : x-y ∈ B) : False := h ⟨y, hy, x-y, hy', add_sub_cancel _ _⟩
  have ht' : insert x s ∈ T := by
    refine ⟨.inr h0, Set.insert_subset hx ha, ?_⟩
    rintro a (rfl|ha) b (rfl|hb) hab
    · rfl
    · exact (hn _ hb hab).elim
    · exact (hn _ ha (by simpa using B.neg_mem hab)).elim
    · exact hs _ ha _ hb hab
  exact hn x (hmax ht' (Set.subset_insert _ _) (.inl rfl)) (by simp)

variable {a b A B : Body W}

omit [Finite W] in
private theorem local_meet (ha : a ≤ A) (hb : b ≤ B) :
    (A+b).meet (a+B) ≤ ((4:ℕ) • A ⊓ (4:ℕ) • B) + (2:ℕ) • (a+b) := by
  rw [Body.meet, ← two_nsmul, ← two_nsmul, smul_add, smul_add, smul_add]
  intro x hx
  obtain ⟨y,hy,u,hu,e⟩ := Body.mem_add.mp hx.1
  obtain ⟨v,hv,z,hz,f⟩ := Body.mem_add.mp hx.2
  refine Body.mem_add.mpr ⟨x-(v+u), ⟨?_, ?_⟩, _, Body.add_mem hv hu, sub_add_cancel ..⟩
  · rw [← e, show y+u-(v+u)=y-v by abel, show (4:ℕ) = 2+2 from rfl, add_smul]
    exact Body.sub_mem hy (nsmul_le_nsmul_right ha _ hv)
  · rw [← f, show v+z-(v+u)=z-u by abel, show (4:ℕ) = 2+2 from rfl, add_smul]
    exact Body.sub_mem hz (nsmul_le_nsmul_right hb _ hu)

def localLoss (k : ℕ) (D : ℝ) : ℝ := (k + (3:ℝ)) * (6*D)

theorem local_pack (ha : a ≤ A) (hb : b ≤ B) (k : ℕ) {D : ℝ}
    (hea : a.err ≤ D) (heb : b.err ≤ D) (heA : A.err ≤ D) (heB : B.err ≤ D) :
    ∃ s : Set W, s.Nonempty ∧ s ⊆ (↑((4:ℕ) • A) : Set W) ∧ s ⊆ (↑((4:ℕ) • B) : Set W) ∧
      Apart s (k • (a+b)) ∧
      (A+b).vol + (a+B).vol - (a+b).vol - (A+B).vol ≤ logSize s + localLoss k D := by
  let C := (4:ℕ) • A ⊓ (4:ℕ) • B
  let Z := a+b
  obtain ⟨s,hne,hs,ha',hc⟩ := exists_net C (k • Z)
  refine ⟨s,hne, fun _ h => (hs h).1, fun _ h => (hs h).2, ha', ?_⟩
  have hm : ((A+b).meet (a+B)).vol ≤ logSize s + ((k+2) • Z).vol := by
    have hsub : (↑((A+b).meet (a+B)) : Set W) ⊆ s + (↑((k+2) • Z) : Set W) := by
      rw [add_smul, Body.coe_add, ← add_assoc]
      exact Set.Subset.trans (local_meet ha hb) (Set.add_subset_add hc .rfl)
    exact (logSize_mono hsub).trans (logSize_add_le ..)
  have hz : ((k+2) • Z).vol ≤ (a+b).vol + (k+(2:ℝ)) * (6*D) := by
    apply (Z.vol_nsmul_le _).trans
    push_cast
    have he : Z.err ≤ 6*D := (a.err_add_le b).trans (by linarith)
    exact add_le_add le_rfl (mul_le_mul_of_nonneg_left he (by positivity))
  have hj : ((A+b)+(a+B)).vol ≤ (A+B).vol + 6*D := by
    apply (Body.vol_mono (add_le_add (add_le_add le_rfl hb) (add_le_add ha le_rfl))).trans
    have he := A.err_add_le B
    rw [Body.err, Body.drift] at he
    linarith
  unfold localLoss
  linarith [(A+b).vol_add_meet_lower (a+B)]

end OAI.Combinatorics.Langlands.TCProof

/-!
Global slots. For each increment pair in two chains, pack a set of points
supported inside both corresponding bodies (thickened), with separation in
terms of previous steps (`local_pack`). The set sizes are bounded below by mixed
differences of log volumes up to error; these telescope on initial rectangles to
supply enough slot volume below each body. Also, at a row-chain body cut, sums
over slots outside are separated modulo that body by last-difference decoding.
-/

namespace OAI.Combinatorics.Langlands.TCProof

open scoped Pointwise Classical
open Finset
open Body (subgroup)

variable {W : Type} [AddCommGroup W]

variable {m n : ℕ}

private theorem telesc (f : Fin (n+1) → ℝ) :
    ∑ i : Fin n, (f i.succ - f i.castSucc) = f (Fin.last n) - f 0 := by
  rw [sum_sub_distrib]
  linarith [Fin.sum_univ_succ f, Fin.sum_univ_castSucc f]

private def rect (f : Fin (m+1) → Fin (n+1) → ℝ) (i : Fin m) (j : Fin n) : ℝ :=
  (f i.castSucc j.succ - f i.succ j.succ) - (f i.castSucc j.castSucc - f i.succ j.castSucc)

private theorem telesc2 (f : Fin (m+1) → Fin (n+1) → ℝ) :
    ∑ i, ∑ j, rect f i j =
      f (Fin.last m) 0 + f 0 (Fin.last n) - f 0 0 - f (Fin.last m) (Fin.last n) := by
  let g i := f i 0 - f i (Fin.last n)
  have h (i : Fin m) : ∑ j, rect f i j = g i.succ - g i.castSucc := by
    apply (telesc (fun j => f i.castSucc j - f i.succ j)).trans
    unfold g
    ring
  simp_rw [h]
  rw [telesc]
  unfold g
  ring

private theorem ltSucc {a : Fin (n+1)} {i : Fin n} (h : ¬ i.succ ≤ a) :
    a ≤ i.castSucc := show a.val ≤ i.val from Nat.le_of_lt_succ (lt_of_not_ge h)

private theorem rect_bound (f : Fin (m+1) → Fin (n+1) → ℝ)
    (a : Fin (m+1)) (b : Fin (n+1)) (cost : Fin m × Fin n → ℝ)
    (hc : ∀ x, 0 ≤ cost x)
    (h : ∀ (i : Fin m) (j : Fin n), i.succ ≤ a → j.succ ≤ b → rect f i j ≤ cost (i,j)) :
    f a 0 + f 0 b - f 0 0 - f a b ≤ ∑ x, cost x := by
  let g i j := f (min i a) (min j b)
  calc
    _ = ∑ i, ∑ j, rect g i j := by
      rw [telesc2]; simp [g, min_eq_right (Fin.le_last _)]
    _ ≤ _ := by
      rw [Fintype.sum_prod_type]
      apply sum_le_sum
      intro i _
      apply sum_le_sum
      intro j _
      by_cases hi : i.succ ≤ a
      · by_cases hj : j.succ ≤ b
        · simpa [rect, g, min_eq_left hi, min_eq_left hj,
            min_eq_left (Fin.castSucc_lt_succ.le.trans hi),
            min_eq_left (Fin.castSucc_lt_succ.le.trans hj)] using h i j hi hj
        · simpa [rect, g, min_eq_right (le_of_not_ge hj),
            min_eq_right (ltSucc hj)] using hc (i,j)
      · simpa [rect, g, min_eq_right (le_of_not_ge hi),
          min_eq_right (ltSucc hi)] using hc (i,j)

private theorem separate {I : Type} [Fintype I] [PartialOrder I] {A : Body W}
    (U : I → Set W) (Z : I → Body W) (hZ : ∀ i, A ≤ Z i)
    (ha : ∀ i, Apart (U i) ((Fintype.card I * 8 + 1) • Z i))
    (he : ∀ i j, ¬i ≤ j → U j ⊆ (↑((4:ℕ) • Z i) : Set W))
    (x y : (i : I) → U i)
    (h : ((∑ i, (x i).val) - ∑ i, (y i).val) ∈ A) :
    x = y := by
  by_contra hxy
  have hn : {i | x i ≠ y i}.Nonempty := by
    by_contra! h'
    exact hxy (funext (by simpa [Set.eq_empty_iff_forall_notMem] using h'))
  obtain ⟨i,hi,hm⟩ := Set.Finite.exists_maximalFor id _ (Set.toFinite _) hn
  let f j := (x j).val - (y j).val
  have hbulk : ∑ j, (if i = j then 0 else f j) ∈ (Fintype.card I * 8) • Z i := by
    apply bulk_sum le_rfl
    intro j
    by_cases hdiff : i = j
    · simp [hdiff]
    rw [ite_eq_right hdiff]
    by_cases heq : x j = y j
    · simp [f, heq]
    have hij : ¬ i ≤ j := fun h => hdiff (h.antisymm (hm heq h))
    rw [show (8:ℕ) = 4+4 from rfl, add_smul]
    exact Body.sub_mem (he i j hij (x j).property) (he i j hij (y j).property)
  apply hi
  apply Subtype.ext
  apply ha i _ (x i).property _ (y i).property
  have heq : f i = ∑ j, f j - ∑ j, (if i = j then 0 else f j) := by
    rw [← sum_sub_distrib, sum_eq_single_of_mem i (mem_univ _)]
    · simp
    · intro j _ h; simp [h.symm]
  change f i ∈ _
  rw [heq, add_smul, one_smul, add_comm]
  exact Body.sub_mem (hZ i (by rwa [← sum_sub_distrib] at h)) hbulk

variable [Finite W]

private theorem grid {D : ℝ} (hD : 0 ≤ D)
    (A : Fin (m+1) → Body W) (B : Fin (n+1) → Body W)
    (hA : Monotone A) (hB : Monotone B)
    (ha : A 0 = 0) (hb : B 0 = 0) (ha' : A (Fin.last _) = ⊤) (hb' : B (Fin.last _) = ⊤)
    (hea : ∀ i, (A i).err ≤ D) (heb : ∀ j, (B j).err ≤ D) :
    ∃ P : Slots W, P.count = m*n ∧
      (∀ C ∈ Set.range A ∪ Set.range B,
        C.vol ≤ P.score C + P.count * localLoss (P.count * 8 + 1) D) ∧
      ∀ a, P.Separated (A a) := by
  let I := Fin m × Fin n
  let k := Fintype.card I * 8 + 1
  choose U hne hua hub hap hc using fun x : I =>
    local_pack (hA (Fin.castSucc_lt_succ (i := x.1)).le)
      (hB (Fin.castSucc_lt_succ (i := x.2)).le) k (hea _) (heb _) (hea _) (heb _)
  let P : Slots W := ⟨I, U, hne⟩
  have ia (x : I) : x ∈ P.inside (A x.1.succ) := P.mem_inside.mpr (hua x)
  have ib (x : I) : x ∈ P.inside (B x.2.succ) := P.mem_inside.mpr (hub x)
  refine ⟨P, show Fintype.card I = _ by simp [I], ?_, ?_⟩
  · intro C hC
    let cost (x : I) :=
      (if x ∈ P.inside C then logSize (U x) else 0) + localLoss k D
    have hn (x : I) : 0 ≤ cost x :=
      add_nonneg (by split; exact logSize_nonneg _; exact le_rfl)
        (by unfold localLoss; positivity)
    have heq : ∑ x, cost x = P.score C + P.count * localLoss k D := by
      unfold cost
      rw [sum_add_distrib, ← sum_filter, filter_mem_eq_inter, univ_inter, sum_const, card_univ,
        nsmul_eq_mul]
      rfl
    apply le_trans _ heq.le
    have hh a b (hle : A a ≤ C ∨ B b ≤ C) :
        (A a).vol + (B b).vol - (A a + B b).vol ≤ ∑ x, cost x := by
      have h := rect_bound (fun i j => (A i + B j).vol) a b cost hn (by
        intro i j hi hj
        have hmem : (i,j) ∈ P.inside C := hle.elim
          (fun h => P.mono ((hA hi).trans h) (ia (i,j)))
          (fun h => P.mono ((hB hj).trans h) (ib (i,j)))
        unfold cost rect
        rw [ite_eq_left hmem]
        linarith [hc (i,j)])
      simpa [ha,hb] using h
    rcases hC with ⟨a,rfl⟩ | ⟨b,rfl⟩
    · simpa [hb'] using hh a (Fin.last _) (.inl le_rfl)
    · simpa [ha'] using hh (Fin.last _) b (.inr le_rfl)
  · intro a s hs
    let Z (x : I) := A x.1.castSucc + B x.2.castSucc
    change Finset I at s
    refine separate (fun x : s => U x) (fun x => Z x) ?_ ?_ ?_
    · intro x
      have hn : ¬x.val.1.succ ≤ a := fun h => hs _ x.property (P.mono (hA h) (ia x))
      exact (hA (ltSucc hn)).trans (Body.le_add_right ..)
    · intro x w hw y hy h
      apply hap x w hw y hy
      have hle : Fintype.card s ≤ Fintype.card I := Fintype.card_subtype_le ..
      exact nsmul_le_nsmul_left (Z x).nonneg (by unfold k; omega) h
    · intro x y h
      have h' : ¬ (x.val.1 ≤ y.val.1 ∧ x.val.2 ≤ y.val.2) := h
      by_cases h1 : x.val.1 ≤ y.val.1
      · have h2 := lt_of_not_ge (fun h2 => h' ⟨h1,h2⟩)
        have hle : B y.val.2.succ ≤ Z x :=
          (hB (Fin.succ_le_castSucc_iff.mpr h2)).trans (Body.le_add_left ..)
        exact Set.Subset.trans (hub y) (nsmul_le_nsmul_right hle 4)
      · have hle : A y.val.1.succ ≤ Z x :=
          (hA (Fin.succ_le_castSucc_iff.mpr (lt_of_not_ge h1))).trans (Body.le_add_right ..)
        exact Set.Subset.trans (hua y) (nsmul_le_nsmul_right hle 4)

variable {S T : Set (Body W)}

private theorem sort_chain (hS : IsChain (· ≤ ·) S) (h0 : 0 ∈ S) (h1 : ⊤ ∈ S) :
    ∃ (m : ℕ) (A : Fin (m+1) → Body W), m ≤ S.ncard ∧ Monotone A ∧ A 0 = 0 ∧
      A (Fin.last _) = ⊤ ∧ Set.range A = S := by
  let := Fintype.ofFinite S
  let : LinearOrder S := hS.lt_of_le.linearOrder
  have : Nonempty S := ⟨⟨0,h0⟩⟩
  obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero (Fintype.card_pos (α := S)).ne'
  let e := Fintype.orderIsoFinOfCardEq S hm
  let A i := (e i).val
  have h : Monotone A := fun _ _ h => e.monotone h
  have hex {C} (h : C ∈ S) : C ∈ Set.range A :=
    ⟨e.symm ⟨C,h⟩, congrArg Subtype.val (e.apply_symm_apply _)⟩
  obtain ⟨i,hi⟩ := hex h0
  obtain ⟨j,hj⟩ := hex h1
  refine ⟨m, A, ?_, h, le_antisymm ((h (Fin.zero_le i)).trans hi.le) (Body.nonneg _),
    top_unique (hj.ge.trans (h (Fin.le_last j))),
    Set.Subset.antisymm (Set.range_subset_iff.mpr fun x => (e x).property) (fun _ => hex)⟩
  rw [← Nat.card_coe_set_eq, Nat.card_eq_fintype_card, hm]
  omega

theorem exists_slots
    (hS : IsChain (· ≤ ·) S) (hs0 : 0 ∈ S) (hs1 : ⊤ ∈ S)
    (hT : IsChain (· ≤ ·) T) (ht0 : 0 ∈ T) (ht1 : ⊤ ∈ T)
    {D : ℝ} (hD : 0 ≤ D) (he : ∀ A ∈ S ∪ T, A.err ≤ D) :
    ∃ P : Slots W, P.count ≤ S.ncard * T.ncard ∧
      (∀ C ∈ S ∪ T, C.vol ≤ P.score C + P.count * localLoss (P.count * 8 + 1) D) ∧
      (∀ C ∈ S, P.Separated C) := by
  obtain ⟨m, A, hm, hA, ha, ha', rfl⟩ := sort_chain hS hs0 hs1
  obtain ⟨n, B, hn, hB, hb, hb', rfl⟩ := sort_chain hT ht0 ht1
  obtain ⟨P, hP, hc, hs⟩ := grid hD A B hA hB ha hb ha' hb'
    (fun i => he _ (.inl ⟨i,rfl⟩)) (fun i => he _ (.inr ⟨i,rfl⟩))
  exact ⟨P, hP.le.trans (Nat.mul_le_mul hm hn), hc, Set.forall_mem_range.mpr hs⟩

end OAI.Combinatorics.Langlands.TCProof
