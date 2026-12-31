module

public import OAI.Combinatorics.Langlands.TCProof.TwoChainBundle
public import OAI.Combinatorics.Langlands.DigitLoss
public import Mathlib.GroupTheory.Index

/-!
Radix selection (`radix`): shrink the radices in a box so the box volume divides
the target group size; the log loss per digit is at most the largest log-prime factor.
Also layer quotient and sparse matching correction in a layer.
-/

@[expose] public section
noncomputable section

open OAI.NumberTheory.Langlands

namespace OAI.Combinatorics.Langlands.TCProof

open scoped Pointwise Classical
open Finset
open Body (subgroup)

variable {W : Type} [AddCommGroup W]

theorem radix {I Ω : Type} [Fintype I] [Finite Ω] [Nonempty Ω] (n : I → ℕ)
    (hn : ∀ i, 0 < n i) (ht : (∏ i, n i) ≤ Nat.card Ω) :
    ∃ (d : I → ℕ) (r : ℕ), 0 < r ∧ (∏ i, d i) * r = Nat.card Ω ∧
      (∀ i, 0 < d i) ∧ (∀ i, d i ≤ n i) ∧
      (∀ i, Real.log (n i) ≤ Real.log (d i) + digitLoss Ω) := by
  let P (x : ℕ) := x ∣ Nat.card Ω ∧ ∃ d : I → ℕ, (∀ i, 0 < d i) ∧ (∀ i, d i ≤ n i) ∧
    (∏ i, d i) = x
  have h0 : P 1 := ⟨one_dvd _, (fun _ => 1), by simp, hn, by simp⟩
  have hN : 0 < Nat.card Ω := Nat.card_pos
  let x := Nat.findGreatest P (Nat.card Ω)
  obtain ⟨⟨r,hr⟩,d,hd,hd',he⟩ : P x := Nat.findGreatest_spec hN h0
  have hx : 0 < x * r := hr ▸ hN
  refine ⟨d, r, Nat.pos_of_mul_pos_left hx, by rw [he, ← hr], hd, hd', ?_⟩
  intro i
  suffices H : n i ≤ d i * digitMax Ω by
    apply (log_nat_mono H).trans
    rw [log_nat_mul (hd i) (digitMax_pos _)]
    exact add_le_add le_rfl (log_digitMax_le_digitLoss _)
  by_contra! h
  have hlt : x < Nat.card Ω := by
    rw [← he]
    apply lt_of_lt_of_le _ ht
    exact prod_lt_prod₀ (fun j _ => hd j) (fun j _ => hd' j)
      ⟨i, mem_univ _, lt_of_le_of_lt (Nat.le_mul_of_pos_right _ (digitMax_pos _)) h⟩
  obtain ⟨p,hp,hpr⟩ := Nat.exists_prime_and_dvd (show r ≠ 1 from fun h1 =>
    hlt.ne' (by rw [hr,h1,mul_one]))
  have hdiv : x * p ∣ Nat.card Ω := by rw [hr]; exact mul_dvd_mul_left _ hpr
  have hp' : p ≤ digitMax Ω := le_digitMax hp ((dvd_mul_left _ _).trans hdiv)
  have hgood : P (x * p) := by
    refine ⟨hdiv, (fun j => d j * if j = i then p else 1), fun j => mul_pos (hd j) ?_, ?_, ?_⟩
    · split; exact hp.pos; exact Nat.one_pos
    · intro j
      dsimp only
      split
      · subst j
        exact (Nat.mul_le_mul_left _ hp').trans h.le
      · simpa using hd' j
    · rw [prod_mul_distrib, he]; simp
  have hmax : x * p ≤ x := Nat.le_findGreatest (Nat.le_of_dvd hN hdiv) hgood
  have hgt := Nat.mul_lt_mul_of_pos_left hp.one_lt (Nat.pos_of_mul_pos_right hx)
  omega

/-- Quotient for a subgroup layer. -/
abbrev Layer (H K : AddSubgroup W) := K ⧸ H.addSubgroupOf K

def project (H K : AddSubgroup W) : K →+ Layer H K :=
  QuotientAddGroup.mk' _

theorem project_surj (H K : AddSubgroup W) : Function.Surjective (project H K) :=
  QuotientAddGroup.mk'_surjective _

theorem project_eq (H K : AddSubgroup W) {x y : K} :
    project H K x = project H K y ↔ x.val - y.val ∈ H :=
  QuotientAddGroup.eq_iff_sub_mem (N := H.addSubgroupOf K)

variable [Finite W] {H K : AddSubgroup W}

omit [Finite W] in
theorem layer_dvd (H K : AddSubgroup W) : Nat.card (Layer H K) ∣ Nat.card W := by
  calc
    _ ∣ Nat.card K := ⟨_, ((mul_comm _ _).trans (H.addSubgroupOf K).card_mul_index).symm⟩
    _ ∣ _ := ⟨_, K.card_mul_index.symm⟩

theorem log_layer (hk : H ≤ K) :
    Real.log (Nat.card (Layer H K)) = (subgroup K).vol - (subgroup H).vol := by
  let e : H.addSubgroupOf K ≃ H :=
    ⟨fun x => ⟨x.val.val, x.property⟩, fun x => ⟨⟨x.val,hk x.property⟩,x.property⟩,
      fun _ => rfl, fun _ => rfl⟩
  have : Nat.card K = Nat.card H * Nat.card (Layer H K) := by
    rw [← Nat.card_congr e]; exact (H.addSubgroupOf K).card_mul_index.symm
  have vol (J : AddSubgroup W) : (subgroup J).vol = Real.log (Nat.card J) := by
    rw [Body.vol, logSize, ← Nat.card_coe_set_eq]; rfl
  rw [vol, vol, this, log_nat_mul Nat.card_pos Nat.card_pos]
  ring

theorem correct (sm : SparseMatching) {Ω : Type} [Finite Ω]
    (card : Nat.card Ω = Nat.card (Layer H K)) (f : Ω → K) {c : ℝ}
    (mult : ∀ q, logSize {x | project H K (f x) = q} ≤ c) :
    ∃ (g : Ω → K) (E : Set W), Function.Bijective (project H K ∘ g) ∧
      logSize E ≤ 2000 * (digitLoss W + c) ∧
      ∀ x y, (g x).val - (g y).val - ((f x).val - (f y).val) ∈ E := by
  obtain ⟨e, he⟩ := sm (fun x => project H K (f x)) card c mult
  choose lift hl using project_surj H K
  let d x := e x - project H K (f x)
  let g x := f x + lift (d x)
  let R := (fun q => (lift q).val) '' Set.range d
  refine ⟨g, R - R, ?_, ?_, ?_⟩
  · have : project H K ∘ g = e := by ext; simp [g,hl,d]
    rw [this]
    exact e.bijective
  · have hR : logSize R ≤ 1000 * (digitLoss W + c) :=
      (logSize_image_le ..).trans (he.trans (by
        have := (matchLoss_le_digitLoss _).trans (digitLoss_mono (layer_dvd H K))
        linarith))
    exact (logSize_sub_le ..).trans (by linarith)
  · intro x y
    have hr (x) : (lift (d x)).val ∈ R := ⟨_,Set.mem_range_self _,rfl⟩
    refine ⟨_, hr x, _, hr y, ?_⟩
    simp [g, add_sub_add_comm]

end OAI.Combinatorics.Langlands.TCProof

/-!
One layer at a time. Group slots between adjacent subgroup cuts; their sums lie
in the larger subgroup and are separated modulo the smaller. Shape a digit for
each such slot and get a product exact in the quotient by adding a residual digit
and applying sparse matching. The resulting decoder / fragment has controlled
costs that telescope when fragments are assembled (`TwoChainBundle`).
-/

namespace OAI.Combinatorics.Langlands.TCProof

open scoped Pointwise Classical
open Finset
open Body (subgroup)

variable {W : Type} [AddCommGroup W]

theorem Bundle.mass_nonneg (b : Bundle W) (A : Body W) : 0 ≤ b.mass A := by
  apply sum_nonneg
  intro i _
  split
  · exact log_nat_nonneg _
  · exact le_rfl

variable [Finite W] {H K : AddSubgroup W} {P : Slots W} {D : ℝ} {S : Set (Body W)}

/-- Produce an atom from a product of digit sets whose size divides the layer order.
Add a residual digit and correct via sparse matching. -/
private theorem atom_aux (sm : SparseMatching) (hd : digitLoss W ≤ D)
    (gap : Fragment.Gap S H K)
    (b : Bundle W) [∀ i, Finite (b.Letter i)] [∀ i, Nonempty (b.Letter i)]
    (f : b.Word → K)
    (mono : Monotone b.hid)
    (lo : b.hid (subgroup H) = ∅)
    (hi : b.hid (subgroup K) = Set.univ)
    (dvd : Nat.card b.Word ∣ Nat.card (Layer H K))
    (inj : Function.Injective (project H K ∘ f))
    (diff : ∀ A x y, b.Agree A x y → (f x).val - (f y).val ∈ (P.count * 8) • A)
    (mass : ∀ A, P.pot K A - P.pot H A - P.count * D ≤ b.mass A) :
    Nonempty (Fragment P S D H K 1) := by
  have hk := gap.2.2.1
  obtain ⟨r, hr⟩ := dvd
  have hlr : Real.log r ≤ P.count * D + (P.slack K - P.slack H) := by
    have ht : b.hid ⊤ = Set.univ := Set.univ_subset_iff.mp (hi.ge.trans (mono le_top))
    have hm := mass ⊤
    have hw : Real.log (Nat.card b.Word) = b.mass ⊤ := by
      simp [Bundle.Word, log_card_pi, Bundle.mass, ht]
    have rp : 0 < r := Nat.pos_of_mul_pos_left (by rw [← hr]; exact Nat.card_pos)
    have hl := log_layer hk.le
    rw [hr, log_nat_mul Nat.card_pos rp, hw] at hl
    have pt (J) : P.pot J ⊤ = P.score (subgroup J) := by simp [Slots.pot, Slots.score]
    rw [pt, pt] at hm
    unfold Slots.slack
    linarith
  let c : Bundle W := ⟨Unit, fun _ => Fin r, fun A => {_i | subgroup K ≤ A}⟩
  have : Finite c.Word := inferInstanceAs (Finite (Unit → Fin r))
  have hc : Nat.card c.Word = r := by change Nat.card (Unit → Fin r) = _; simp
  let B := b.prod c
  let s := b.split c
  have : Finite B.Word := Finite.of_equiv _ s.symm
  have card : Nat.card B.Word = Nat.card (Layer H K) := by
    rw [Nat.card_congr s, Nat.card_prod, hc, hr]
  let F (x : B.Word) := f (s x).1
  have mult q : logSize {x | project H K (F x) = q} ≤ Real.log r := by
    have : logSize (Set.univ : Set c.Word) = Real.log r := by rw [logSize_univ, hc]
    rw [← this]
    apply logSize_le_of_injOn (fun x => (s x).2) (fun _ _ => Set.mem_univ _)
    intro x hx y hy hxy
    exact s.injective (Prod.ext (inj ((show project H K (F x) = q from hx).trans
      (show project H K (F y) = q from hy).symm)) hxy)
  obtain ⟨g, E, bij, cost, err⟩ := correct sm card F mult
  have hmono : Monotone c.hid := fun _ _ h _ hi => le_trans hi h
  have low : B.hid (subgroup H) = ∅ := b.prod_none c lo
    (Set.eq_empty_iff_forall_notMem.mpr fun _ h => hk.not_ge h)
  have high : B.hid (subgroup K) = Set.univ :=
    b.prod_all c hi (Set.eq_univ_of_forall fun _ => le_refl (subgroup K))
  refine ⟨⟨B, (fun x => (g x).val), E, b.prod_mono c mono hmono, low, high,
    fun x => (g x).property, ?_, ?_, ?_, ?_, ?_⟩⟩
  · intro w hw
    obtain ⟨x,hx⟩ := bij.2 (project H K ⟨w,hw⟩)
    exact ⟨x, (project_eq _ _).mp hx.symm⟩
  · intro J hj h1 h2 x y
    rcases gap.2.2.2 J hj h1 h2 with h|h
    · rw [h, B.agree_none low, ← project_eq]
      exact bij.1.eq_iff.symm
    · rw [h]
      exact iff_of_true (B.agree_all high _ _) (K.sub_mem (g x).property (g y).property)
  · intro A x y hxy
    rw [one_mul]
    refine ⟨(F x).val - (F y).val, diff A _ _ ((b.prod_agree _ _ _ _).mp hxy).1,
      _, err x y, add_sub_cancel ..⟩
  · push_cast
    linarith
  · intro A
    push_cast
    rw [one_mul, Bundle.prod_mass]
    exact (mass A).trans (le_add_of_nonneg_right (c.mass_nonneg _))

omit [Finite W] in
private theorem atom_mass (hk : H ≤ K) (hd : 0 ≤ D)
    (s : Finset P.I)
    (hs : s = P.inside (subgroup K) \ P.inside (subgroup H))
    (wt : s → ℝ)
    (h : ∀ i : s, logSize (P.U i) ≤ wt i + D)
    (A : Body W) :
    P.pot K A - P.pot H A - P.count * D ≤
      ∑ i : s, if i.val ∈ P.inside A then wt i else 0 := by
  let v (i : P.I) := if i ∈ P.inside A then logSize (P.U i) else 0
  have heq : P.pot K A - P.pot H A = ∑ i : s, v i := by
    rw [Slots.pot, Slots.pot, ← sum_sdiff_eq_sub (P.mono hk), ← hs]
    exact (sum_attach s v).symm
  rw [heq, sub_le_iff_le_add]
  calc
    _ ≤ ∑ i : s, ((if i.val ∈ P.inside A then wt i else 0) + D) := by
      apply sum_le_sum
      intro i _
      by_cases hi : i.val ∈ P.inside A
      · simpa [hi,v] using h i
      · simpa [hi,v]
    _ ≤ _ := by
      rw [sum_add_distrib, sum_const, card_univ, nsmul_eq_mul]
      have hle : Fintype.card s ≤ P.count := Fintype.card_subtype_le ..
      exact add_le_add le_rfl (mul_le_mul_of_nonneg_right (by exact_mod_cast hle) hd)

theorem atom (sm : SparseMatching) (hD : digitLoss W ≤ D)
    (gap : Fragment.Gap S H K)
    (sep : P.Separated (subgroup H)) :
    Nonempty (Fragment P S D H K 1) := by
  let s := P.inside (subgroup K) \ P.inside (subgroup H)
  have hK (i : s) := (mem_sdiff.mp i.property).1
  have hH (i : s) := (mem_sdiff.mp i.property).2
  let n (i : s) := Nat.card (P.U i)
  have hne (i : s) : Nonempty (P.U i) := Set.nonempty_coe_sort.mpr (P.ne i)
  let g (x : (i : s) → P.U i) : K := ⟨∑ i, (x i).val, K.sum_mem fun i _ =>
    P.subgroup_inside.mp (hK i) (x i).property⟩
  have inj : Function.Injective (project H K ∘ g) := fun x y he =>
    sep s (fun i hi => hH ⟨i,hi⟩) x y ((project_eq _ _).mp he)
  have ht := Nat.card_le_card_of_injective _ inj
  rw [Nat.card_pi] at ht
  obtain ⟨d,r,-,hr,hd,hle,hloss⟩ := radix n (fun _ => Nat.card_pos) ht
  let b : Bundle W := ⟨s, fun i => Fin (d i), fun A => {i | i.val ∈ P.inside A}⟩
  have hfi (i : b.I) : Finite (b.Letter i) := inferInstanceAs (Finite (Fin (d i)))
  have hni (i : b.I) : Nonempty (b.Letter i) := ⟨⟨0,hd i⟩⟩
  let e (i : s) : Fin (d i) ↪ P.U i :=
    (Fin.castLEEmb (hle i)).trans (Finite.equivFinOfCardEq rfl).symm.toEmbedding
  let lift (x : b.Word) (i : s) := e i (x i)
  refine atom_aux sm hD gap b (g ∘ lift) ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · exact fun _ _ h _ hi => P.mono h hi
  · exact Set.eq_empty_iff_forall_notMem.mpr hH
  · exact Set.eq_univ_of_forall hK
  · change Nat.card ((i : s) → Fin (d i)) ∣ _
    rw [Nat.card_pi]
    simp_rw [Nat.card_fin]
    exact ⟨r,hr.symm⟩
  · exact inj.comp (show Function.Injective lift from fun _ _ h =>
      funext fun i => (e i).injective (congrFun h i))
  · intro A x y h
    change (∑ i, (lift x i).val) - ∑ i, (lift y i).val ∈ _
    rw [← sum_sub_distrib]
    have hle : Fintype.card s ≤ P.count := Fintype.card_subtype_le ..
    apply bulk_sum hle
    intro i
    by_cases hi : i.val ∈ P.inside A
    · rw [show (8:ℕ) = 4+4 from rfl, add_smul]
      exact Body.sub_mem (P.mem_inside.mp hi (lift x i).property)
        (P.mem_inside.mp hi (lift y i).property)
    · simp [lift,h i hi]
  · intro A
    have h0 := zero_le_one.trans ((one_le_digitLoss _).trans hD)
    refine le_trans (atom_mass gap.2.2.1.le h0 s rfl (fun i => Real.log (Nat.card (Fin (d i)))) (fun i => by
      rw [Nat.card_fin, logSize, ← Nat.card_coe_set_eq]
      exact (hloss i).trans (add_le_add le_rfl ((digitLoss_mono (layer_dvd H K)).trans hD))) A) (le_of_eq ?_)
    refine sum_congr rfl fun i _ => ?_
    split_ifs with h h' h'
    · rfl
    · exact (h' h).elim
    · exact (h h').elim
    · rfl

end OAI.Combinatorics.Langlands.TCProof
