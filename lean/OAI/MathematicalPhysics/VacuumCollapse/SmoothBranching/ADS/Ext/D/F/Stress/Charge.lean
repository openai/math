module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.F.Stress.Offer

/-!
# Transaction charges

For selection rules in emission (ADS demit), especially when reading
D-tree contributions. The D-charge is the D part of the additive
normal form. We give alternate additive presentations of the charge by
hiding any one column. With a missing leg in a transaction, a charge
from its legs remembers even the *actual* signed leaves, which simplifies
identifying D-tree terms up to full multiplicity. At full multiplicity,
a return (charge zero) forces inputs on one transaction.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.F.Stress

set_option autoImplicit false

@[expose] public section

noncomputable section

open ZoomCalc

open J Register

@[simp] theorem orient_true : orient true = 1 := rfl
@[simp] theorem orient_false : orient false = -1 := rfl
@[simp] theorem orient_not (b : Bool) : orient (!b) = -orient b := by cases b <;> simp
@[simp] theorem orient_ne (b : Bool) : orient b ≠ 0 := by cases b <;> simp
theorem orient_inj : Function.Injective orient := by decide

variable [Zoom] {r : Register}

abbrev Charge (r : Register) := Word r.Leaf

def nonePay (r : Register) : Payee r := ⟨0,0,fun _ => False⟩

/-- One column of the charge. -/
def col (i : r.Legno) : Charge r →+ Word r.Txn :=
  AddMonoidHom.mk' (fun w => (Label.mk w 0 0).pick (fun _ => i))
    (fun _ _ => Finsupp.ext fun _ => rfl)

theorem col_apply (w : Charge r) (i : r.Legno) (τ : r.Txn) :
    col i w τ = w (τ,i) := rfl

theorem charge_ext {w w' : Charge r} (h : ∀ i, col i w = col i w') : w = w' :=
  Finsupp.ext fun (τ,i) => DFunLike.congr_fun (h i) τ

/-- Subtract one column. -/
def blind (i : r.Legno) : Charge r →+ Charge r :=
  AddMonoidHom.mk' (fun w => w + ((nonePay r).shift (col i w)).D)
    (fun w w' => by rw [map_add, Payee.shift_add, Label.D_add, add_add_add_comm])

/-- D-word to charge. -/
def ent : Charge r →+ Charge r := blind r.mark

/-- Label to charge. -/
def charge : r.Label →+ Charge r := ent.comp (AddMonoidHom.mk' Label.D Label.D_add)

section
variable (p : Payee r) (ℓ : r.Label) (i j : r.Legno) (τ : r.Txn) (w : Charge r)

theorem blind_apply : blind i w (τ,j) = w (τ,j) - w (τ,i) := by
  change w _ + ((nonePay r).shift _).D _ = _
  rw [Payee.D_shift, col_apply, sub_eq_add_neg]

theorem col_blind : col j (blind i w) = col j w - col i w :=
  Finsupp.ext fun _ => blind_apply ..

theorem blind_eq (h : col i w = 0) : blind i w = w :=
  charge_ext (fun _ => by rw [col_blind, h, sub_zero])

theorem blind_blind : blind i (blind j w) = blind i w :=
  charge_ext (fun _ => by rw [col_blind,col_blind,col_blind,col_blind,sub_sub_sub_cancel_right])

@[simp] theorem blind_ent : blind i (ent w) = blind i w := blind_blind ..

theorem charge_codeD : charge ℓ = (p.code ℓ).D := by
  refine Finsupp.ext fun (t,j) => ?_
  rw [Payee.code, Label.D_add, Finsupp.add_apply, Payee.D_shift, Label.marked_apply]
  exact blind_apply ..

@[simp] theorem charge_code : charge (p.code ℓ) = charge ℓ := by
  rw [charge_codeD p, Payee.code_code, charge_codeD p]

@[simp] theorem charge_see : charge (p.see ℓ) = charge ℓ := by
  rw [charge_codeD p, Payee.code_see, charge_codeD p]

theorem charge_of_D (h : ℓ.D = 0) : charge ℓ = 0 := by
  change ent ℓ.D = _
  rw [h, map_zero]

/-- Physical representative. -/
def look (w : Charge r) : Charge r :=
  ((nonePay r).see (.mk w 0 0)).D

theorem look_seeD : look ℓ.D = (p.see ℓ).D :=
  Finsupp.ext fun (t,j) => by
    simp only [look,Payee.see,Label.D_add,Finsupp.add_apply,Payee.D_shift]
    rfl

theorem look_charge_see : look (charge ℓ) = (p.see ℓ).D := by
  rw [charge_codeD p, look_seeD p, Payee.see_code]

theorem look_charge (h : ℓ.Clear) : look (charge ℓ) = ℓ.D := by
  rw [look_charge_see (nonePay r), Payee.see_eq _ h]

@[simp] theorem look_zero : look (0 : Charge r) = 0 := by
  simpa only [map_zero, Label.D_zero] using look_charge (r := r) 0 Label.clear_zero

@[simp] theorem look_ent : look (ent w) = look w :=
  look_charge_see (nonePay r) (.mk w 0 0)

@[simp] theorem ent_look : ent (look w) = ent w :=
  charge_see (nonePay r) (.mk w 0 0)

theorem charge_eq_zero (h : ℓ.Clear) : charge ℓ = 0 ↔ ℓ.D = 0 :=
  ⟨fun e => by rw [← look_charge ℓ h, e, look_zero], charge_of_D ℓ⟩

@[simp] theorem look_single (l : r.Leaf) (n : ℤ) :
    look (.single l n) = .single l n := by
  simpa only [Label.D_beam, (nonePay r).see_eq (Label.clear_beam n l)] using
    ((look_seeD (nonePay r) (.beam l n)))

@[simp] theorem look_neg : look (-w) = -look w := by
  simpa only [look, Label.D_neg,Label.D_mk,Payee.see_neg] using
    look_seeD (nonePay r) (-.mk w 0 0)

end

open Finset

/-! ## Partial transactions -/

/-- Run on a signed subset of the transaction. -/
def run (b : Bool) (τ : r.Txn) (s : Finset r.Legno) : Charge r :=
  ∑ i ∈ s, Finsupp.single (τ,i) (orient b)

/-- Associated charge. -/
def haul (b : Bool) (τ : r.Txn) (s : Finset r.Legno) : Charge r :=
  ent (run b τ s)

section
variable (b : Bool) (τ : r.Txn) (s : Finset r.Legno) (i : r.Legno)

@[simp] theorem run_empty : run b τ ∅ = 0 := sum_empty
@[simp] theorem run_singleton : run b τ {i} = .single (τ,i) (orient b) := sum_singleton ..

theorem run_apply (t : r.Txn) [Decidable (τ = t)] :
    run b τ s (t,i) = if τ = t ∧ i ∈ s then orient b else 0 := by
  classical
  by_cases h : τ = t <;> simp [run, Finsupp.finsetSum_apply, Finsupp.single_apply, h]

theorem col_run :
    col i (run b τ s) = if i ∈ s then .single τ (orient b) else 0 := by
  classical
  ext t; rw [col_apply, run_apply]
  by_cases h : i ∈ s <;> simp [h, Finsupp.single_apply]

@[simp] theorem haul_empty : haul b τ ∅ = 0 := by rw [haul,run_empty,map_zero]

@[simp] theorem haul_univ : haul b τ univ = 0 :=
  charge_ext fun _ => by simp [haul, ent, col_blind, col_run]

@[simp] theorem run_not : run (!b) τ s = -run b τ s := by simp [run]

@[simp] theorem haul_not : haul (!b) τ s = -haul b τ s := by simp [haul]

@[simp] theorem haul_compl : haul b τ sᶜ = -haul b τ s :=
  eq_neg_of_add_eq_zero_right <| by
    rw [haul, haul, ← map_add, run, run, sum_add_sum_compl]
    exact haul_univ ..

@[simp] theorem look_haul_singleton :
    look (haul b τ {i}) = .single (τ,i) (orient b) := by
  rw [haul, run_singleton, look_ent, look_single]

theorem blind_haul (hi : i ∉ s) : blind i (haul b τ s) = run b τ s := by
  rw [haul, blind_ent]
  exact blind_eq _ _ (by rw [col_run, ite_eq_right hi])

theorem look_haul :
    look (haul b τ s) = run b τ s ∨ look (haul b τ s) = -run b τ sᶜ := by
  classical
  let ℓ : r.Label := .mk (run b τ s) 0 0

  have H (t : r.Txn) (j : r.Legno) : look (haul b τ s) (t,j) =
      run b τ s (t,j) - run b τ s (t, ℓ.select t) := by
    change look (charge ℓ) _ = ℓ.D _ - ℓ.D _
    rw [look_charge_see (nonePay r), Payee.see, Label.D_add, Finsupp.add_apply,
      Payee.D_shift, Label.color_apply, sub_eq_add_neg]
  by_cases h : ℓ.select τ ∈ s
  · right
    refine Finsupp.ext fun (t,j) => ?_
    by_cases e : τ = t
    · subst t
      by_cases hj : j ∈ s <;> simp [H, run_apply, h, hj]
    · simp [H, run_apply, e]
  · left
    refine Finsupp.ext fun (t,j) => ?_
    by_cases e : τ = t
    · subst t; simp [H, run_apply, h]
    · simp [H, run_apply, e]

end

/-! ## Returning charges

Squarefree: at most one in each column.
-/

def One (c : Word r.Txn) : Prop := ∃ b τ, c = .single τ (orient b)

structure Covers (s : Finset r.Legno) (w : Charge r) : Prop where
  nil {i} : i ∉ s → col i w = 0
  one {i} : i ∈ s → One (col i w)

/-- The charge is consistent with one leaf in each column in `s`,
and none elsewhere. -/
def Paid (s : Finset r.Legno) (w : Charge r) : Prop := ∃ u, Covers s u ∧ ent u = w

theorem covers_run (b : Bool) (τ : r.Txn) (s : Finset r.Legno) : Covers s (run b τ s) where
  nil h := by rw [col_run, ite_eq_right h]
  one h := ⟨b, τ, by rw [col_run, ite_eq_left h]⟩

theorem paid_haul (b : Bool) (τ : r.Txn) (s : Finset r.Legno) : Paid s (haul b τ s) :=
  ⟨_, covers_run .., rfl⟩

section
variable {b b' : Bool} {τ τ' : r.Txn} {s : Finset r.Legno} {w : Charge r}

theorem One.ne {c : Word r.Txn} (h : One c) : c ≠ 0 := by
  obtain ⟨_, _, rfl⟩ := h
  simp

private theorem outside (hs : s ≠ univ) : ∃ i, i ∉ s := by
  by_contra! h; exact hs (eq_univ_of_forall h)

theorem Paid.zero_iff (h : Paid s w) (hs : s ≠ univ) : w = 0 ↔ s = ∅ := by
  obtain ⟨i, hi⟩ := outside hs
  obtain ⟨u, hu, rfl⟩ := h
  constructor
  · intro e
    have hz : u = 0 := by
      rw [← blind_eq i u (hu.nil hi), ← blind_ent, e, map_zero]
    exact eq_empty_of_forall_notMem fun _ hj => (hu.one hj).ne (by rw [hz, map_zero])
  · rintro rfl
    rw [show u = 0 from charge_ext fun _ => by rw [hu.nil (notMem_empty _), map_zero], map_zero]

theorem Covers.eq_run (h : Covers s w) (hs : s ≠ univ) (he : ent w = haul b τ s) :
    w = run b τ s := by
  obtain ⟨i, hi⟩ := outside hs
  rw [← blind_haul b τ s i hi, ← he, blind_ent, blind_eq i w (h.nil hi)]

theorem haul_unique (hs : s ≠ univ) (hs' : s.Nonempty) (he : haul b τ s = haul b' τ' s) :
    b = b' ∧ τ = τ' := by
  classical
  obtain ⟨i, hi⟩ := hs'
  have h := (covers_run b τ s).eq_run hs he
  have hh := DFunLike.congr_fun h (τ,i)
  rw [run_apply, ite_eq_left ⟨rfl, hi⟩, run_apply] at hh
  split at hh
  next e => exact ⟨orient_inj hh, e.1.symm⟩
  next => exact (orient_ne _ hh).elim

theorem Covers.complete (h : Covers univ w) (he : ent w = 0) :
    ∃ b τ, w = run b τ univ := by
  obtain ⟨b, τ, eqn⟩ := h.one (mem_univ r.mark)
  refine ⟨b, τ, charge_ext fun i => ?_⟩
  have e := col_blind r.mark i w
  rw [← ent, he, map_zero] at e
  rw [col_run, ite_eq_left (mem_univ i), ← eqn]
  exact sub_eq_zero.mp e.symm

end

section
variable {ι : Type} [Fintype ι] {s : ι → Finset r.Legno} {t : Finset r.Legno}

/-- Partition, allowing empty parts. -/
structure Chop (s : ι → Finset r.Legno) (t : Finset r.Legno) : Prop where
  cover {i} : i ∈ t → ∃ j, i ∈ s j
  sub (j) : s j ⊆ t
  unique {i j k} : i ∈ s j → i ∈ s k → j = k

namespace Chop
variable {u : ι → Charge r}

theorem col_sum (h : Chop s t) (hu : ∀ j, Covers (s j) (u j)) {i j} (hi : i ∈ s j) :
    col i (∑ k, u k) = col i (u j) := by
  rw [map_sum]
  exact sum_eq_single_of_mem j (mem_univ j) fun k _ hne =>
    (hu k).nil (fun hk => hne (h.unique hk hi))

theorem covers (h : Chop s t) (hu : ∀ j, Covers (s j) (u j)) : Covers t (∑ k, u k) where
  nil hi := by
    rw [map_sum]
    exact sum_eq_zero (fun k _ => (hu k).nil (fun hk => hi (h.sub k hk)))
  one hi := by
    obtain ⟨j, hj⟩ := h.cover hi
    rw [h.col_sum hu hj]
    exact (hu j).one hj

theorem restrict (h : Chop s t) (hu : ∀ j, Covers (s j) (u j)) {b : Bool} {τ : r.Txn}
    (he : ∑ j, u j = run b τ t) (j) : u j = run b τ (s j) :=
  charge_ext fun i => by
    by_cases hi : i ∈ s j
    · rw [← h.col_sum hu hi, he, col_run, col_run, ite_eq_left (h.sub j hi), ite_eq_left hi]
    · rw [col_run, ite_eq_right hi, (hu j).nil hi]

variable {q : ι → Charge r}

/-- Inside a proper transaction, child charges are determined. -/
theorem proper (h : Chop s t) (hq : ∀ j, Paid (s j) (q j)) {b : Bool} {τ : r.Txn}
    (ht : t ≠ univ) (he : ∑ j, q j = haul b τ t) (j) :
    q j = haul b τ (s j) := by
  choose u hu e using hq

  have g : ∑ k, u k = run b τ t :=
    (h.covers hu).eq_run ht (by simp only [map_sum, e, he])
  rw [← e, h.restrict hu g j]; rfl

/-- A full return uses a coherent signed transaction. -/
theorem full (h : Chop s (univ : Finset r.Legno)) (hq : ∀ j, Paid (s j) (q j))
    (he : ∑ j, q j = 0) : ∃ b τ, ∀ j, q j = haul b τ (s j) := by
  choose u hu e using hq
  obtain ⟨b, τ, g⟩ := (h.covers hu).complete (by simp only [map_sum, e, he])
  refine ⟨b, τ, fun j => ?_⟩
  rw [← e, h.restrict hu g j]; rfl

/-- For adding twists, etc. -/
theorem parts (h : Chop s t) {α : Type*} [AddCommMonoid α] (v : r.Legno → α) :
    ∑ j, ∑ i ∈ s j, v i = ∑ i ∈ t, v i := by
  rw [← sum_biUnion]
  · refine sum_congr (Finset.ext fun i => ?_) (fun _ _ => rfl)
    rw [mem_biUnion]
    simp only [mem_univ, true_and]
    exact ⟨fun ⟨j, hj⟩ => h.sub j hj, h.cover⟩
  · exact fun _ _ _ _ hne => disjoint_left.mpr fun _ hi hi' => hne (h.unique hi hi')

theorem sum_haul (h : Chop s t) (b : Bool) (τ : r.Txn) :
    ∑ j, haul b τ (s j) = haul b τ t := by rw [haul]; simp only [haul,← map_sum, run,h.parts]

end Chop
end

section
variable {s t : Finset r.Legno}

def Thin (s : Finset r.Legno) : Prop := s.card + 2 ≤ r.legs

def Middle (s : Finset r.Legno) : Prop := Thin s ∧ 2 ≤ s.card

theorem Thin.proper (hs : Thin s) : s ≠ univ := by
  rintro rfl; simp [Thin, Legno] at hs

theorem Thin.compl (hs : Thin s) : 2 ≤ sᶜ.card := by
  rw [card_compl, Fintype.card_fin]
  exact Nat.le_sub_of_add_le' hs

theorem Thin.sub (hs : Thin s) (ht : t ⊆ s) : Thin t :=
  (Nat.add_le_add_right (card_le_card ht) _).trans hs

theorem thin_of_ssub (hs : s ≠ univ) (ht : t ⊂ s) : Thin t := by
  have u : s ⊂ univ := Finset.ssubset_iff_subset_ne.mpr ⟨subset_univ _, hs⟩
  have e := card_lt_card u
  rw [card_univ, Fintype.card_fin] at e
  exact lt_of_le_of_lt (card_lt_card ht) e

theorem thin_singleton (i : r.Legno) : Thin {i} := by
  rw [Thin,card_singleton]; exact r.three

theorem not_thin (hs : s ≠ univ) (ht : ¬ Thin s) : ∃ i, s = {i}ᶜ := by
  have u : s ⊂ univ := Finset.ssubset_iff_subset_ne.mpr ⟨subset_univ _, hs⟩
  have e := card_lt_card u
  rw [card_univ, Fintype.card_fin] at e
  have hc : sᶜ.card = 1 := by
    rw [card_compl,Fintype.card_fin]
    unfold Thin at ht
    omega
  obtain ⟨i, hi⟩ := card_eq_one.mp hc
  exact ⟨i, by rw [← hi, compl_compl]⟩

theorem Thin.cases (hs : Thin s) (hne : s.Nonempty) : (∃ i, s = {i}) ∨ Middle s :=
  match lt_or_eq_of_le (show 1 ≤ s.card from card_pos.mpr hne) with
  | .inl h => .inr ⟨hs, h⟩
  | .inr h => .inl (card_eq_one.mp h.symm)

theorem Middle.nonempty (hs : Middle s) : s.Nonempty :=
  card_pos.mp (lt_of_lt_of_le (by decide : 0 < 2) hs.2)

theorem Middle.two (hs : Middle s) (b : Bool) (τ : r.Txn) :
    ∃ i j : r.Legno, i ≠ j ∧ look (haul b τ s) (τ,i) ≠ 0 ∧ look (haul b τ s) (τ,j) ≠ 0 := by
  classical
  rcases look_haul b τ s with h | h
  · obtain ⟨i, hi, j, hj, ne⟩ := one_lt_card.mp hs.2
    exact ⟨i, j, ne, by simp [h, run_apply, hi, hj]⟩
  · obtain ⟨i, hi, j, hj, ne⟩ := one_lt_card.mp hs.1.compl
    simp only [mem_compl] at hi hj
    exact ⟨i, j, ne, by simp [h, run_apply, hi, hj]⟩

theorem Middle.not_single (hs : Middle s) (b : Bool) (τ : r.Txn) (l : r.Leaf) (n : ℤ) :
    look (haul b τ s) ≠ Finsupp.single l n := by
  classical
  obtain ⟨i, j, ne, hi, hj⟩ := hs.two b τ
  intro he
  rw [he, Finsupp.single_apply] at hi hj
  split at hi <;> split at hj <;> simp_all
end

section
variable [Request] [Design] [Forecast]
open Spool

/-! ## Availability at half budget -/

def Alive (f : Gateway) (z : Place) (q : Charge f.register) : Prop :=
  ∃ ℓ, f.road.LiveAt (f.c.wall/2) ℓ z.1.1 z.2.1 z.2.2 ∧ charge ℓ = q

variable {f : Gateway} {z : Place} {q q' : Charge f.register}
variable {b : Bool} {τ : f.Txn} {s t : Finset f.Leg}

theorem alive (hf : f.Won) {n ℓ} (hn : n ≤ f.c.wall/2)
    (h : f.road.LiveAt n ℓ z.1.1 z.2.1 z.2.2) : Alive f z (charge ℓ) :=
  ⟨_, h.mono (hf.braided ..) (Nat.div_le_self ..) hn, rfl⟩

theorem finite_alive (hf : f.Won) (z : Place) : {q | Alive f z q}.Finite :=
  (f.road.finite_live hf.bound (hf.braided ..)
    (hf.sparse _ _ _ (Nat.div_le_self ..))).image charge

namespace Alive

theorem zero : Alive f z 0 := ⟨0, .zero, map_zero _⟩

theorem port (h : Alive f z q) (hf : f.Won) {l} (hn : look q l ≠ 0) :
    portico f l z := by
  obtain ⟨ℓ, h, rfl⟩ := h
  rw [look_charge ℓ h.clear] at hn
  exact ⟨(hf.braided z.1.1 ..).mono le_rfl (Nat.div_le_self ..) (h.tube hn), fun _ => h.coupon hn⟩

theorem market_pair (h : Alive f z q) (h' : Alive f z q') (hf : f.Won)
    {i j} (ne : i ≠ j) (hi : look q (τ,i) ≠ 0) (hj : look q' (τ,j) ≠ 0) : market f τ z := by
  obtain ⟨ℓ, h, rfl⟩ := h
  obtain ⟨ℓ', h', rfl⟩ := h'
  rw [look_charge ℓ h.clear] at hi
  rw [look_charge ℓ' h'.clear] at hj
  have hb := hf.braided z.1.1 z.2.1 z.2.2
  have hm : f.road.Meets (f.c.wall/2+f.c.wall/2) τ z.1.1 z.2.1 z.2.2 :=
    ⟨fun h0 => h.coupon hi h0,
      _, _, ne, _, _, h.pos_D hi, h'.pos_D hj, rfl, h.tube hi, h'.tube hj⟩
  have le : f.c.wall/2+f.c.wall/2 ≤ f.c.wall := by omega
  exact ⟨fun k => hb.mono le_rfl le ((hb.clears le hm).tube k), fun _ => h.coupon hi⟩

theorem middle (h : Alive f z (haul b τ s)) (hf : f.Won) (hs : Middle s) :
    market f τ z :=
  let ⟨_, _, ne, hi, hj⟩ := hs.two b τ
  h.market_pair h hf ne hi hj

theorem thin_pair (h : Alive f z (haul b τ s)) (h' : Alive f z (haul b τ t))
    (hf : f.Won) (hs : Thin s) (ht : Thin t) (hs' : s.Nonempty) (ht' : t.Nonempty)
    (hne : s ≠ t) : market f τ z := by
  rcases hs.cases hs' with ⟨i, rfl⟩ | hm
  · rcases ht.cases ht' with ⟨j, rfl⟩ | hm
    · have ne : i ≠ j := fun e => hne (by rw [e])
      exact h.market_pair h' hf ne (by simp) (by simp)
    · exact h'.middle hf hm
  · exact h.middle hf hm

end Alive
end

/-! ## Dotting charges and twists

The additive defect against the physical representatives is localized
on heard crossings.
-/

section
variable {α : Type} [AddCommGroup α] (b : Bool) (τ : r.Txn)
variable (s : Finset r.Legno) (x : r.Leaf → α)

theorem run_dot : Word.dot (run b τ s) x = orient b • ∑ i ∈ s, x (τ,i) := by
  change Word.eval x _ = _
  rw [run, map_sum, smul_sum]
  simp

theorem look_haul_dot :
    Word.dot (run b τ s) x - Word.dot (look (haul b τ s)) x = 0 ∨
    Word.dot (run b τ s) x - Word.dot (look (haul b τ s)) x =
      orient b • ∑ i, x (τ,i) :=
  match look_haul b τ s with
  | .inl h => .inl (by rw [h, sub_self])
  | .inr h => .inr (by
    rw [h, Word.neg_dot, sub_neg_eq_add, run_dot, run_dot, ← smul_add, sum_add_sum_compl])

end

section
variable {ι α : Type} [AddCommGroup α] [Prices α] [PriceGroup α] {p : ℝ}

omit [Zoom] in
theorem price_zsmul {x : α} (h : Price p x) (n : ℤ) : Price p (n • x) := by
  induction n using Int.induction_on with
  | zero => rw [zero_smul]; exact .zero
  | succ k ih => rw [add_smul, one_smul]; exact ih.add h
  | pred k ih => rw [sub_smul, one_smul]; exact ih.sub h

omit [Zoom] in
theorem price_dot {w : Word ι} {x : ι → α} (h : ∀ i, w i ≠ 0 → Price p (x i)) :
    Price p (w.dot x) :=
  Price.sum (fun i hi => price_zsmul (h i (Finsupp.mem_support_iff.mp hi)) _)

theorem price_look_haul_dot {b : Bool} {τ : r.Txn} {s : Finset r.Legno} {x : r.Leaf → α}
    (h : Price p (∑ i, x (τ,i))) :
    Price p (Word.dot (run b τ s) x - Word.dot (look (haul b τ s)) x) := by
  rcases look_haul_dot b τ s x with e | e
  · rw [e]; exact .zero
  · rw [e]; exact price_zsmul h _

theorem price_look_dot {ℓ : r.Label} {x : r.Leaf → α}
    (h : ∀ τ, ℓ.color τ ≠ 0 → Price p (∑ i, x (τ,i))) :
    Price p (ℓ.D.dot x - Word.dot (look ℓ.D) x) := by
  rw [look_seeD (nonePay r), Payee.see, Label.D_add, Word.add_dot, sub_add_cancel_left]
  apply Price.neg

  rw [Payee.shift, map_dot Label.D Label.D_add, Word.dot_dot]
  refine price_dot fun τ ht => ?_
  change Price p (Word.dot (-(run true τ univ)) x)
  rw [Word.neg_dot, run_dot, orient_true, one_smul]
  exact (h τ ht).neg

variable [Request] [Design] [Forecast] [Fintype ι]
variable {f : Gateway} {z : Spool.Place} {q : ι → Charge f.register} {x : f.Leaf → α}

/-- The twist fee is affordable. No liveness hypothesis on the sum. -/
theorem price_fee (hf : f.Won) (hq : ∀ i, Alive f z (q i))
    (h : ∀ τ, market f τ z → Price p (∑ i, x (τ,i))) :
    Price p ((∑ i, Word.dot (look (q i)) x) - Word.dot (look (∑ i, q i)) x) := by
  let ℓ : f.register.Label := .mk (∑ i, look (q i)) 0 0
  have e : look ℓ.D = look (∑ i, q i) := by
    change look (∑ i, look (q i)) = _
    rw [← look_ent, map_sum]
    simp only [ent_look]
    rw [← map_sum, look_ent]
  change Price p ((∑ i, Word.eval x (look (q i))) - _)
  rw [← map_sum, ← e]
  apply price_look_dot (ℓ := ℓ)
  intro τ ht
  obtain ⟨a, b, ne, ha, hb⟩ := Label.collision ht
  have step (l : f.Leaf) (hl : ℓ.D l ≠ 0) : ∃ i, look (q i) l ≠ 0 := by
    by_contra! hall
    exact hl (by simp [ℓ,Finsupp.finsetSum_apply,hall])
  obtain ⟨i, hi⟩ := step _ ha
  obtain ⟨j, hj⟩ := step _ hb
  exact h τ ((hq i).market_pair (hq j) hf ne hi hj)

end

/-! ## Squarefree leg pattern

The leg launches carry distinct budget tags. During a stress calculation
we use each once, plus an arbitrary number of glider primaries (`pin`).
-/

/-- Squarefree leg tags avoiding the glider token. -/
structure Pattern (r : Register) {σ : Type} (pin : σ) where
  tag : r.Legno ↪ σ
  other (i) : tag i ≠ pin

namespace Pattern
variable {σ : Type} {pin : σ} (e : Pattern r pin)

def bill (s : Finset r.Legno) (n : ℕ) : MI σ :=
  MI.mark (s.map e.tag) + n • MI.basis pin

def legs (d : MI σ) : Finset r.Legno :=
  univ.filter fun i => d (e.tag i) ≠ 0

/-- Uses the leg tags at most once. -/
def Fits (d : MI σ) : Prop :=
  d ≤ e.bill univ (d pin)

variable (s : Finset r.Legno) (n : ℕ) (d : MI σ)

@[simp] theorem bill_pin : e.bill s n pin = n := by
  classical
  simp [bill,MI.mark_apply,e.other]

theorem bill_tag (i : r.Legno) : e.bill s n (e.tag i) = if i ∈ s then 1 else 0 := by
  classical
  simp [bill,MI.mark_apply,MI.basis_ne (e.other i)]

@[simp] theorem mem_legs (i : r.Legno) : i ∈ e.legs d ↔ d (e.tag i) ≠ 0 := by simp [legs]

@[simp] theorem legs_bill : e.legs (e.bill s n) = s := by ext; simp [bill_tag]

@[simp] theorem bill_zero : e.bill s 0 = MI.mark (s.map e.tag) := by simp [bill]

@[simp] theorem bill_empty : e.bill ∅ n = n • MI.basis pin := by simp [bill]

@[simp] theorem legs_zero : e.legs 0 = ∅ := by ext; simp

@[simp] theorem legs_pins : e.legs (n • MI.basis pin) = ∅ := by rw [← e.bill_empty, legs_bill]

@[simp] theorem legs_pin : e.legs (MI.basis pin) = ∅ := by simpa using e.legs_pins 1

@[simp] theorem legs_reduce : e.legs (d - n • MI.basis pin) = e.legs d := by
  ext i; simp [MI.basis_ne (e.other i)]

theorem bill_add_pins (k : ℕ) :
    e.bill s n + k • MI.basis pin = e.bill s (n+k) := by
  simp only [bill, add_smul, add_assoc]

@[simp] theorem size_bill [Finite σ] : (e.bill s n).size = s.card + n := by
  have aux : (n • MI.basis pin).size = n := by
    induction n with
    | zero => simp
    | succ n h => rw [succ_nsmul, MI.size_add, h, MI.size_basis]
  simp only [bill, MI.size_add, MI.size_mark, card_map, aux]

variable {s n d} {t : Finset r.Legno} {k : ℕ} {d' : MI σ}

theorem bill_off {a : σ} (hne : a ≠ pin) (hoff : a ∉ Set.range e.tag) :
    e.bill s n a = 0 := by
  classical
  simp only [Set.mem_range, not_exists] at hoff
  simp [bill, MI.mark_apply, hoff, MI.basis_ne hne]

theorem legs_mono (h : d ≤ d') : e.legs d ⊆ e.legs d' := by
  intro i hi
  rw [mem_legs] at hi ⊢
  exact ((Nat.pos_of_ne_zero hi).trans_le (h _)).ne'
theorem bill_le : e.bill s n ≤ e.bill t k ↔ s ⊆ t ∧ n ≤ k := by
  constructor
  · intro h
    exact ⟨by simpa using e.legs_mono h, by simpa using h pin⟩
  · rintro ⟨hs,hk⟩ a
    by_cases ha : a = pin
    · simpa [ha]
    by_cases h : a ∈ Set.range e.tag
    · obtain ⟨i,rfl⟩ := h
      rw [bill_tag,bill_tag]
      split
      next hi => rw [ite_eq_left (hs hi)]
      next => exact Nat.zero_le _
    · rw [e.bill_off ha h]; exact Nat.zero_le _

theorem fits_bill : e.Fits (e.bill s n) := by
  rw [Fits,bill_pin,bill_le]
  exact ⟨subset_univ _,le_rfl⟩

namespace Fits
variable {e}

theorem mono (hd : e.Fits d) (h : d' ≤ d) : e.Fits d' := by
  intro a
  by_cases ha : a = pin
  · simp [ha]
  refine ((h a).trans (hd a)).trans ?_
  simp [bill, MI.basis_ne ha]

theorem one (hd : e.Fits d) (i) : d (e.tag i) ≤ 1 := by
  simpa [bill_tag] using hd (e.tag i)

theorem eq (hd : e.Fits d) : e.bill (e.legs d) (d pin) = d := by
  funext a
  by_cases ha : a = pin
  · simp [ha]
  by_cases h : a ∈ Set.range e.tag
  · obtain ⟨i,rfl⟩ := h
    simp only [bill_tag,mem_legs]
    have := hd.one i
    split <;> omega
  · have := hd a
    rw [e.bill_off ha h] at this ⊢
    exact le_antisymm (Nat.zero_le _) this

theorem bill_le (hd : e.Fits d) : e.bill s n ≤ d ↔ s ⊆ e.legs d ∧ n ≤ d pin := by
  -- rewrite `d` only on the left
  calc
    _ ↔ e.bill s n ≤ e.bill (e.legs d) (d pin) := by rw [hd.eq]
    _ ↔ _ := e.bill_le

theorem empty (hd : e.Fits d) (h : e.legs d = ∅) : d = d pin • MI.basis pin := by
  simpa only [h,bill_empty] using hd.eq.symm

theorem bare (hd : e.Fits d) (h : d pin = 0) : d = MI.mark ((e.legs d).map e.tag) := by
  simpa only [h,bill_zero] using hd.eq.symm

theorem chop (hd : e.Fits d) {ι : Type} [Fintype ι] {u : ι → MI σ} (hu : ∑ j, u j = d) :
    Chop (fun j => e.legs (u j)) (e.legs d) where
  cover {i} hi := by
    by_contra! h
    simp only [mem_legs, not_not] at h
    rw [mem_legs, ← hu, Finset.sum_apply] at hi
    exact hi (sum_eq_zero fun _ _ => h _)
  sub j := e.legs_mono (by rw [← hu]; exact single_le_sum (fun _ _ => bot_le) (mem_univ j))
  unique {i j k} hj hk := by
    classical
    by_contra ne
    rw [mem_legs] at hj hk
    have h : u j (e.tag i) + u k (e.tag i) ≤ d (e.tag i) := by
      rw [← hu, Finset.sum_apply]
      calc
        _ = ∑ a ∈ ({j,k} : Finset ι), u a (e.tag i) := by simp [ne]
        _ ≤ _ := sum_le_sum_of_subset (subset_univ _)
    have := hd.one i
    omega

end Fits

end Pattern

/-- A paid charge on a proper leg subset cannot imitate a larger proper haul. -/
theorem Paid.sub_haul {s t : Finset r.Legno} {b : Bool} {τ : r.Txn}
    (h : Paid s (haul b τ t)) (hs : s ⊆ t) (ht : t ≠ univ) : s = t := by
  obtain ⟨u, hu, e⟩ := h
  obtain ⟨i, hi⟩ := outside ht
  have hh : u = run b τ t := by
    rw [← blind_haul b τ t i hi, ← e, blind_ent, blind_eq i u (hu.nil (fun g => hi (hs g)))]
  refine Subset.antisymm hs fun j hj => by_contra fun hj' => ?_
  exact ((covers_run b τ t).one hj).ne (hh ▸ hu.nil hj')

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.F.Stress
