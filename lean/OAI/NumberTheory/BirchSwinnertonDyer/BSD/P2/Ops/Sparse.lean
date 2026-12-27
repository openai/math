module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Ops.Riff
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Ops.Letterbox

/-!
# Sparse Laurent expressions

A finite sum indexed by mesh addresses, storing algebra
values of controlled cost. We keep three bounds:

* allowed set of active coordinates, others zero;
* a box for costs (and frequencies up to error);
* a proximity error in mesh steps, so each coefficient
  has cost near its frequency.

In particular, dividing a row-zero expression by
`1 - z(negative unit step)` in the Laurent algebra preserves
all of this control — the "prefix and suffix" argument.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Ops

open Classical Spectrum AddMonoidAlgebra

section

variable {d : Type}

def row (j : d) : Addr d →+ Addr d where
  toFun a i := if i = j then 0 else a i
  map_zero' := by funext; simp
  map_add' a b := by funext i; by_cases h : i = j <;> simp [h]

variable {i j : d} {a b : Addr d}

@[simp] lemma row_self : row j a j = 0 := _root_.ite_eq_left rfl
@[simp] lemma row_other (h : i ≠ j) : row j a i = a i := _root_.ite_eq_right h

def AddrOn (D : Finset d) (a : Addr d) : Prop := ∀ i ∉ D, a i = 0


variable {D : Finset d} {N : ℕ}

lemma addrOn_zero : AddrOn D 0 := fun _ _ => rfl

lemma AddrOn.add (ha : AddrOn D a) (hb : AddrOn D b) : AddrOn D (a + b) :=
  fun i hi => by simp [ha i hi,hb i hi]

lemma AddrOn.mono (ha : AddrOn D a) {E} (h : D ⊆ E) : AddrOn E a :=
  fun i hi => ha i (mt (@h _) hi)

lemma AddrOn.exists_ne (ha : AddrOn D a) (hb : AddrOn D b) (h : a ≠ b) :
    ∃ i ∈ D, a i ≠ b i :=
  let ⟨i,hi⟩ := Function.ne_iff.mp h
  ⟨i,by by_contra e; exact hi ((ha i e).trans (hb i e).symm),hi⟩

lemma AddrOn.row (ha : AddrOn D a) (j) : AddrOn D (row j a) := by
  intro i hi; by_cases e : i = j <;> simp [e,ha i hi]

lemma addrOn_range [Fintype d] {B : Box d} (h : B.On D) (ha : a ∈ rangeTiles N B) :
    AddrOn D a := by
  intro i hi
  simpa [h i hi,rangeCells] using mem_rangeTiles.mp ha i

end

section

variable {d : Type} {R S : Type*}
variable [CommRing R] [Algebra ℚ R] {f : Filtration d R}

/-- A single coefficient at address `a`. -/
structure Spot (f : Filtration d R) (N : ℕ) (D : Finset d) (B : Box d) (m : ℕ)
    (a : Addr d) (x : R) : Prop where
  on : x ≠ 0 → AddrOn D a
  freq : x ≠ 0 → pointBox (loc N a) ≤ B + window N m
  near : f.Has x (pointBox (loc N a) + window N m)
  has : f.Has x B

def Sparse (f : Filtration d R) (N : ℕ) (D : Finset d) (B : Box d) (m : ℕ)
    (L : Laurent d R) : Prop :=
  ∀ a, Spot f N D B m a (L.coeff a)

variable {D E : Finset d} {M m n : ℕ} {B C : Box d} {a b : Addr d} {x y : R}

namespace Spot

lemma zero : Spot f M D B m a 0 :=
  ⟨by simp,by simp,f.zero _, f.zero _⟩

lemma neg (h : Spot f M D B m a x) : Spot f M D B m a (-x) :=
  ⟨fun hn => h.on (by simpa using hn),fun hn => h.freq (by simpa using hn),h.near.neg,h.has.neg⟩

lemma add (h : Spot f M D B m a x) (k : Spot f M D B m a y) :
    Spot f M D B m a (x+y) := by
  by_cases hx : x = 0
  · simpa [hx]
  exact ⟨fun _ => h.on hx,fun _ => h.freq hx,h.near.add k.near,h.has.add k.has⟩

lemma mul (h : Spot f M D B m a x) (k : Spot f M D C n b y) :
    Spot f M D (B+C) (m+n) (a+b) (x*y) := by
  refine ⟨fun hn => (h.on (left_ne_zero_of_mul hn)).add (k.on (right_ne_zero_of_mul hn)),
    fun hn => ?_,?_,h.has.mul k.has⟩
  · rw [loc_add, ← pointBox_add_pointBox, ← window_add, add_add_add_comm]
    exact add_le_add (h.freq (left_ne_zero_of_mul hn)) (k.freq (right_ne_zero_of_mul hn))
  · rw [loc_add, ← pointBox_add_pointBox, ← window_add, add_add_add_comm]
    exact h.near.mul k.near

lemma mono (h : Spot f M D B m a x) (hD : D ⊆ E) (hB : B ≤ C) (hm : m ≤ n) :
    Spot f M E C n a x :=
  ⟨fun hn => (h.on hn).mono hD,
    fun hn => (h.freq hn).trans (add_le_add hB (window_mono hm)),
    h.near.mono (add_le_add le_rfl (window_mono hm)),h.has.mono hB⟩

lemma of_cell [Fintype d] (hM : 0 < M) (hB : B.On D)
    (ha : a ∈ rangeTiles M B)
    (h : f.Has x (B.clip (tile M a))) : Spot f M D B 1 a x := by
  refine ⟨fun _ => addrOn_range hB ha,fun _ => ?_,?_,h.mono (clip_tile_le hM ha)⟩
  · refine le_trans ?_ (tile_near hM ha)
    exact fun i => ⟨le_rfl,(tile M a i).fst_le_snd⟩
  · refine h.mono (Box.clip_le.trans ?_)
    rw [tile_loc]
    exact add_le_add le_rfl tile_zero_le
end Spot

namespace Sparse

variable {L K : Laurent d R}

lemma zero : Sparse f M D B m 0 :=
  fun _ => Spot.zero

lemma single (h : Spot f M D B m a x) :
    Sparse f M D B m (single a x) := by
  intro b
  rw [coeff_single,Finsupp.single_apply]
  split
  · subst b; exact h
  · exact Spot.zero

lemma one : Sparse f M D 0 0 1 := by
  refine Sparse.single ⟨fun _ => addrOn_zero,fun _ => by simp,?_,f.one⟩
  simpa using f.one

lemma add (h : Sparse f M D B m L) (k : Sparse f M D B m K) :
    Sparse f M D B m (L+K) :=
  fun a => (h a).add (k a)

lemma sub (h : Sparse f M D B m L) (k : Sparse f M D B m K) :
    Sparse f M D B m (L-K) := by
  rw [sub_eq_add_neg]
  exact h.add fun a => (k a).neg

lemma sum {ι : Type*} {s : Finset ι} {g : ι → Laurent d R}
    (h : ∀ i ∈ s, Sparse f M D B m (g i)) : Sparse f M D B m (∑ i ∈ s, g i) :=
  Finset.sum_induction _ _ (fun _ _ => add) zero h

lemma mul (h : Sparse f M D B m L) (k : Sparse f M D C n K) :
    Sparse f M D (B+C) (m+n) (L*K) := by
  intro a
  refine coeff_mul_test _ _ _ Spot.zero (fun _ _ => Spot.add) ?_
  rintro i _ j _ rfl
  exact (h _).mul (k _)


lemma mono (h : Sparse f M D B m L) (hD : D ⊆ E) (hB : B ≤ C) (hm : m ≤ n) :
    Sparse f M E C n L :=
  fun _ => (h _).mono hD hB hm

lemma has (h : Sparse f M D B m L) : f.Has (aug L) B := by
  rw [aug_sum]; exact f.sum (fun a _ => (h a).has)

lemma row_singleton {i : d} (h : Sparse f M {i} B m L) :
    reAddr (row i) L = singleZeroRingHom (aug L) := by
  refine reAddr_constant fun a ha => ?_
  funext j
  by_cases e : j = i
  · simp [e]
  · rw [row_other e]
    exact (h a).on (Finsupp.mem_support_iff.mp ha) j (by simpa)

lemma card_support (h : Sparse f M D B m L) (hM : 0 < M) {c : ℕ}
    (hb : B ≤ window M c) :
    L.coeff.support.card ≤ (2*(c+m)+1)^D.card := by
  let s := Fintype.piFinset (fun _ : ↥D => slots (c+m))
  have he : s.card = _ := Fintype.card_piFinset _
  simp only [card_slots, Finset.prod_const, Finset.card_univ, Fintype.card_coe] at he
  rw [← he]
  refine Finset.card_le_card_of_injOn (fun a i => a i) ?_ ?_
  · intro a ha
    have hloc := (h a).freq (Finsupp.mem_support_iff.mp ha)
    have : pointBox (loc M a) ≤ window M (c+m) := by
      rw [← window_add]; exact hloc.trans (add_le_add hb le_rfl)
    exact Fintype.mem_piFinset.mpr (fun i => mem_slots.mpr ((loc_le_window hM).mp this i))
  · intro a ha b hb e
    funext i
    by_cases hi : i ∈ D
    · exact congrFun e ⟨i,hi⟩
    · rw [(h a).on (Finsupp.mem_support_iff.mp ha) i hi,
        (h b).on (Finsupp.mem_support_iff.mp hb) i hi]

end Sparse

lemma Filtration.between {ι : Type*} {r l : Finset ι} {L : ι → R} {P : ι → Box d}
    (hle : ∀ i ∈ l, (P i).hi ≤ B.hi ∧ f.Has (L i) (P i))
    (hge : ∀ i ∈ r, B.lo ≤ (P i).lo ∧ f.Has (L i) (P i))
    (h : ∑ i ∈ l, L i = - ∑ i ∈ r, L i) :
    f.Has (∑ i ∈ l, L i) B := by
  obtain ⟨U,hB,hU⟩ : ∃ U, B ≤ U ∧ ∀ i ∈ l ∪ r, P i ≤ U := by
    rcases (l ∪ r).eq_empty_or_nonempty with e | ne
    · exact ⟨_,le_rfl,by rw [e]; simp⟩
    · exact ⟨B ⊔ (l ∪ r).sup' ne P,le_sup_left,
        fun _ hi => (Finset.le_sup' P hi).trans le_sup_right⟩
  let lo : Box d := fun j =>
    ⟨((U j).fst,(B j).snd), (hB j).1.trans (B j).fst_le_snd⟩
  let hi : Box d := fun j =>
    ⟨((B j).fst,(U j).snd), (B j).fst_le_snd.trans (hB j).2⟩
  have hl : f.Has (∑ i ∈ l, L i) lo :=
    f.sum (fun i hi => (hle i hi).2.mono fun j =>
      ⟨(hU i (Finset.mem_union_left _ hi) j).1, (hle i hi).1 j⟩)
  have hr : f.Has (∑ i ∈ l, L i) hi := by
    rw [h]
    exact (f.sum (B:=hi) (fun i hi => (hge i hi).2.mono fun j =>
      ⟨(hge i hi).1 j, (hU i (Finset.mem_union_right _ hi) j).2⟩)).neg
  refine (hl.clip hr).mono fun j => ?_
  rw [Box.clip,NonemptyInterval.le_def,clipInto_eq (s:=lo j) (t:=hi j) (U j).fst_le_snd (B j).fst_le_snd]
  exact ⟨le_max_right ..,min_le_left ..⟩

def dir (j : d) : Addr d := Pi.single j 1

lemma dir_small (j : d) : SmallAddr (dir j) 1 := by
  intro i; by_cases e : i = j <;> simp [dir,e]

lemma dir_row (j : d) : row j (dir j) = 0 := by
  funext i; by_cases e : i = j <;> simp [dir,e]

lemma le_of_row {j} (h : row j a = row j b) (hle : a j ≤ b j) : a ≤ b := by
  intro i
  by_cases e : i = j
  · simpa [e]
  · simpa [e] using (congrFun h i).le


lemma loc_mono : Monotone (loc (d:=d) M) :=
  fun _ _ h i => div_le_div_of_nonneg_right (Int.cast_le.mpr (h i)) (Nat.cast_nonneg _)

lemma Spot.finite_support [Fintype d] (hM : 0 < M)
    {g : Addr d → R} (h : ∀ a, Spot f M D B m a (g a)) :
    (Function.support g).Finite := by
  obtain ⟨k,hk⟩ := exists_le_window hM (B + window M m)
  exact (addresses k).finite_toSet.subset (fun a ha =>
    mem_addresses.mpr ((loc_le_window hM).mp (((h a).freq ha).trans hk)))

/-- Discrete primitive of an expression vanishing on augmentation
along one direction. Made by tail sums along each row. -/
lemma Sparse.primitive [Fintype d] (hM : 0 < M) {L : Laurent d R}
    (h : Sparse f M D B m L) {j} (hz : reAddr (row j) L = 0) :
    ∃ P, Sparse f M D B m P ∧ L = (1 - Laurent.z (-dir j)) * P := by
  let T a := L.coeff.support.filter (row j · = row j a)
  let S a := (T a).filter (fun b => a j ≤ b j)
  let U a := (T a).filter (fun b => ¬ a j ≤ b j)
  let g a := ∑ b ∈ S a, L.coeff b
  have hub (a) : ∑ b ∈ T a, L.coeff b = 0 := by
    unfold T
    rw [← reAddr_coeff, hz]; rfl
  have both (a) : g a = - ∑ b ∈ U a, L.coeff b :=
    eq_neg_of_add_eq_zero_left ((Finset.sum_filter_add_sum_filter_not ..).trans (hub a))

  have lo (a b) (hb : b ∈ U a) : b ≤ a ∧ L.coeff b ≠ 0 := by
    simp [U,T] at hb
    exact ⟨le_of_row hb.1.2 hb.2.le,hb.1.1⟩
  have hi (a b) (hb : b ∈ S a) : a ≤ b ∧ L.coeff b ≠ 0 := by
    simp [S,T] at hb
    exact ⟨le_of_row hb.1.2.symm hb.2,hb.1.1⟩
  have hg (a) : Spot f M D B m a (g a) := by
    by_cases hn : g a = 0
    · rw [hn]; exact Spot.zero
    obtain ⟨c,hc⟩ : (S a).Nonempty :=
      Finset.nonempty_iff_ne_empty.mpr fun he => hn (by simp [g,he])
    obtain ⟨b,hb⟩ : (U a).Nonempty :=
      Finset.nonempty_iff_ne_empty.mpr fun he => hn (by simp [both,he])
    obtain ⟨hba,nb⟩ := lo a b hb
    obtain ⟨hac,nc⟩ := hi a c hc
    refine ⟨fun _ i hi => ?_,fun _ i => ?_,?_,f.sum (fun i _ => (h i).has)⟩
    · exact le_antisymm ((hac i).trans_eq ((h c).on nc i hi))
        (((h b).on nb i hi).symm.trans_le (hba i))
    · exact ⟨((h b).freq nb i).1.trans (loc_mono hba i),
        (loc_mono hac i).trans ((h c).freq nc i).2⟩
    · have he : ∑ b ∈ U a, L.coeff b = -∑ b ∈ S a, L.coeff b := by
        change _ = -g a
        rw [both, neg_neg]
      rw [both]
      refine (Filtration.between (P:=fun k => pointBox (loc M k) + window M m)
        (fun k hk => ⟨?_, (h k).near⟩) (fun k hk => ⟨?_, (h k).near⟩) he).neg
      · simp only [Box.hi_add,Box.hi_pointBox]
        exact add_le_add_left (loc_mono (lo a k hk).1) _
      · simp only [Box.lo_add,Box.lo_pointBox]
        exact add_le_add_left (loc_mono (hi a k hk).1) _
  let P : Laurent d R := ⟨Finsupp.ofSupportFinite g (Spot.finite_support hM hg)⟩
  refine ⟨P,hg,?_⟩
  rw [sub_mul,one_mul,Laurent.z]
  ext a
  rw [coeff_sub,Finsupp.sub_apply,coeff_single_mul_apply,one_mul,neg_neg]
  change L.coeff a = g a - g (dir j + a)

  unfold g S
  have he : T (dir j + a) = T a := by simp [T,dir_row]
  conv_rhs => rhs; rw [he, Finset.sum_filter]
  rw [Finset.sum_filter, ← Finset.sum_sub_distrib,
    Finset.sum_eq_single a]
  · simp [dir]
  · intro b hb hne
    have hrow := (Finset.mem_filter.mp hb).2
    have hj : b j ≠ a j := fun hj =>
      hne (le_antisymm (le_of_row hrow hj.le) (le_of_row hrow.symm hj.ge))
    have : (dir j + a) j ≤ b j ↔ a j ≤ b j := by simp [dir]; omega
    simp only [this,sub_self]
  · intro hna
    simp [T] at hna
    simp [hna]

end

section
variable {d : Type}

def atPoint {R : Type*} [Semiring R] (N : ℕ) (x : d → ℝ) (a : R) : Laurent d R :=
  single (idx N x) a

variable {R : Type*} [CommRing R] {M : ℕ} {a : R} {x : d → ℝ}

@[simp] lemma aug_atPoint : aug (atPoint M x a) = a := aug_single ..

lemma sparse_atPoint [Fintype d] [Algebra ℚ R] {f : Filtration d R} {D : Finset d}
    (hM : 0 < M) (hx : (pointBox x).On D) (ha : f.Has a (pointBox x)) :
    Sparse f M D (pointBox x) 1 (atPoint M x a) := by
  refine Sparse.single (Spot.of_cell hM hx (idx_mem_range le_rfl) ?_)
  rwa [Box.clip_self (le_tile_idx hM x)]

end

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Ops
