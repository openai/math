module
public import OAI.NumberTheory.BSD.C04.G.Planner.Stock
public import OAI.NumberTheory.BSD.C04.G.Planner.PlanAux
import OAI.NumberTheory.RankCircuits.Cash

@[expose] public noncomputable section
namespace OAI.NumberTheory.BSD.C04.G.Round

open Finset Function
open scoped BigOperators

variable {b : GRW} {r : Round b} {i : Fin b.D}

variable (r)

/-- Numerical room for schedules; to be discharged for all rounds. -/
class Room : Prop where
  k_ok : 16 ≤ r.k
  small (i : Fin b.D) : r.weigh i univ ≤ 1 / (r.k + 2 : ℝ)^2
  count_ok (i : Fin b.D) : (r.k + 1)*r.N^6 + 1 ≤ r.count i
  N_ok : 0 < r.N

/-- Positions within a block. -/
abbrev Offset := Fin (r.N^6)

/-- Include one additional block beyond the k used in the search. -/
abbrev XBlock := Fin (r.k + 1)

/-- A schedule at a history: one shape per block. -/
abbrev Schedule (i : Fin b.D) := r.XBlock → Finset (r.Cell i)

variable {r}

/-- Eligible shape: can be used to populate a block of the schedule. -/
structure Eligible (a : Finset (r.Cell i)) : Prop where
  stem : Stem a
  lower : 1 / (r.N:ℝ)^6 ≤ r.weigh i a

lemma Eligible.of_subset {a d : Finset (r.Cell i)}
    (ha : Eligible a) (hd : Stem d) (h : a ⊆ d) :
    Eligible d := ⟨hd, ha.lower.trans (r.weigh_mono i h)⟩

section Repeats

/-- Block fill window. -/
def windowMass (r : Round b) := Set.Icc (1 / (r.k+2 : ℝ)) (1 / (r.k+1 : ℝ))

/-- Offsets used, others being empty padding. -/
def useSet (a : Finset (r.Cell i)) : Finset r.Offset :=
  Classical.epsilon fun u ↦ u.card * r.weigh i a ∈ r.windowMass

variable [r.Room] {a : Finset (r.Cell i)}

lemma Eligible.pos (ha : Eligible a) : 0 < r.weigh i a := by
  have := Room.N_ok (r := r)
  exact lt_of_lt_of_le (by positivity) ha.lower

lemma Eligible.fill (ha : Eligible a) :
    (useSet a).card * r.weigh i a ∈ r.windowMass := by
  let x := 1 / (r.k+2 : ℝ) / r.weigh i a
  have hm := ha.pos
  have hu := (r.weigh_mono i (subset_univ a)).trans (Room.small i)
  have hx : ⌈x⌉₊ ≤ #(univ : Finset r.Offset) := by
    rw [Nat.ceil_le, card_univ, Fintype.card_fin, Nat.cast_pow]
    cash only [hm, ha.lower, Room.N_ok (r := r)]
  obtain ⟨u, _, _, he⟩ := exists_subsuperset_card_eq (empty_subset _) (by simp) hx
  unfold useSet
  refine Classical.epsilon_spec (p := fun u : Finset r.Offset ↦
    u.card * r.weigh i a ∈ r.windowMass) ⟨u, ?_⟩
  rw [he]
  constructor
  · exact (div_le_iff₀ hm).mp (Nat.le_ceil x)
  · have := Nat.ceil_lt_add_one (show 0 ≤ x by unfold x; positivity)
    calc
      _ ≤ 1 / (r.k+2 : ℝ) + r.weigh i a := by cash only [this, hm]
      _ ≤ 1 / (r.k+2 : ℝ) + 1 / (r.k + 2 : ℝ)^2 := by gcongr
      _ ≤ _ := by field_simp; cash

end Repeats

variable (r) (i)

section

variable [r.Room]

/-- Canonical labels for placements. `none` is the target label. -/
def tags : Option (r.XBlock × r.Offset) ↪ r.Label i :=
  Classical.choice <| Embedding.nonempty_of_card_le <| by
    simpa [Label, XBlock, Offset] using Room.count_ok (r := r) i

def star : r.Label i := r.tags i none

end

variable {r i}

namespace Schedule

/-- Admissible schedule in a given menu of shapes, described by its allowed cells. -/
def Fits (s : r.Schedule i) (d : Finset (r.Cell i)) : Prop :=
  ∀ u, Eligible (s u) ∧ s u ⊆ d

variable (s : r.Schedule i) (u : r.XBlock)

/-- Cells for one position. -/
def packet (h : r.Offset) : Finset (r.Cell i) :=
  if h ∈ useSet (s u) then s u else ∅

variable {s} {d : Finset (r.Cell i)}

lemma Fits.packet_stem (hs : s.Fits d) (h : r.Offset) : Stem (s.packet u h) := by
  unfold packet
  split
  · exact (hs u).1.stem
  · exact Stem.empty

lemma Fits.packet_subset (hs : s.Fits d) (h : r.Offset) : s.packet u h ⊆ d := by
  unfold packet
  split
  · exact (hs u).2
  · exact empty_subset _

lemma Fits.mono (hs : s.Fits d) {d' : Finset (r.Cell i)} (h : d ⊆ d') :
    s.Fits d' := fun u ↦ ⟨(hs u).1, (hs u).2.trans h⟩

variable [r.Room]

lemma Fits.packet_mass (hs : s.Fits d) :
    ∑ h, r.weigh i (s.packet u h) ∈ r.windowMass := by
  simp only [packet, apply_ite (r.weigh i), weigh_empty, sum_ite_mem,
    univ_inter, sum_const, nsmul_eq_mul]
  exact (hs u).1.fill

variable (s)

/-- Canonical stock through block u. -/
def through : r.Stock i :=
  (Iic u).biUnion fun v ↦ univ.biUnion fun h ↦
    batch (r.tags i (some (v,h))) (s.packet v h)

lemma batch_subset_through {v : r.XBlock} (hvu : v ≤ u) (h : r.Offset) :
    batch (r.tags i (some (v,h))) (s.packet v h) ⊆ s.through u := by
  intro x hx
  exact mem_biUnion.mpr ⟨v, mem_Iic.mpr hvu, mem_biUnion.mpr ⟨h, mem_univ _, hx⟩⟩

lemma through_through {v : r.XBlock} (hvu : v ≤ u) :
    s.through v ⊆ s.through u :=
  biUnion_subset_biUnion_of_subset_left _ (Iic_subset_Iic.mpr hvu)

lemma fresh_star : (s.through u).Fresh (r.star i) :=
  Stock.Fresh.biUnion _ _ fun _ _ ↦ Stock.Fresh.biUnion _ _ fun _ _ ↦
    Stock.Fresh.batch fun h ↦ by cases (r.tags i).injective h

lemma fresh_later {v : r.XBlock} (huv : u < v) (k : r.Offset) :
    (s.through u).Fresh (r.tags i (some (v,k))) :=
  Stock.Fresh.biUnion _ _ fun _ hw ↦ Stock.Fresh.biUnion _ _ fun _ _ ↦
    Stock.Fresh.batch fun h ↦ by
      cases (r.tags i).injective h
      exact huv.not_ge (mem_Iic.mp hw)

variable {s}

lemma through_congr {t : r.Schedule i} (h : ∀ v ≤ u, s v = t v) :
    s.through u = t.through u := by
  unfold through
  refine biUnion_congr rfl fun v hv ↦ ?_
  simp only [packet, h v (mem_Iic.mp hv)]

lemma Fits.mass_through (hs : s.Fits d) :
    (s.through u).mass ≤ (u.val + 1 : ℝ) * (1 / (r.k + 1 : ℝ)) := by
  refine (Stock.mass_biUnion_le _ _).trans ?_
  calc
    _ ≤ ∑ _ ∈ Iic u, 1 / (r.k+1 : ℝ) := by
      refine sum_le_sum fun v _ ↦ (Stock.mass_biUnion_le _ _).trans ?_
      simp only [mass_batch]
      exact (hs.packet_mass v).2
    _ = _ := by simp

lemma Fits.valid (hs : s.Fits d) : (s.through u).Valid := by
  refine ⟨(hs.mass_through u).trans ?_, ?_⟩
  · cash only [Nat.le_of_lt_succ u.isLt]
  · exact Stock.Rooted.biUnion _ _ fun v _ ↦ Stock.Rooted.biUnion _ _ fun h _ ↦
      (hs.packet_stem v h).batch

/-- Through a search block, there's room for any additional deposit. -/
lemma Fits.valid_plus (hs : s.Fits d) (v : Fin r.k) {a : Finset (r.Cell i)} (ha : Stem a) :
    Stock.Valid (s.through v.castSucc ∪ batch (r.star i) a) := by
  refine ⟨(Stock.mass_union_le ..).trans ?_, (hs.valid _).rooted.union ha.batch⟩
  rw [mass_batch]
  have h := hs.mass_through v.castSucc
  rw [Fin.val_castSucc] at h
  have h' : r.weigh i a ≤ 1 / (r.k + 1 : ℝ) := by
    refine ((r.weigh_mono i (subset_univ a)).trans (Room.small _)).trans ?_
    cash
  cash only [h, h', v.isLt]

end Schedule

/-! ### Optimizer -/

namespace Market

open PlanAux

variable [r.Room] (M : r.Market i)

/-- Objective: priority sum of cumulative bills. -/
def obj (s : r.Schedule i) : ℝ := priority fun u ↦ M.bill (s.through u)

/-- Preferred schedule from a menu. -/
def opt (d : Finset (r.Cell i)) : r.Schedule i := best {s | s.Fits d} M.obj

/-- Optimal value of objective. -/
def value (d : Finset (r.Cell i)) : ℝ := M.obj (M.opt d)

variable {d d' : Finset (r.Cell i)}

lemma opt_fits (hd : Eligible d) : (M.opt d).Fits d :=
  (best_spec {s : r.Schedule i | s.Fits d} M.obj ⟨fun _ ↦ d, fun _ ↦ ⟨hd, Subset.refl _⟩⟩).1

lemma obj_le {s : r.Schedule i} (hs : s.Fits d) : M.obj s ≤ M.value d :=
  (best_spec {s : r.Schedule i | s.Fits d} M.obj ⟨s, hs⟩).2 s hs

lemma value_mono (hd : Eligible d) (h : d ⊆ d') : M.value d ≤ M.value d' :=
  M.obj_le ((M.opt_fits hd).mono h)

variable {M}

lemma Fair.bill_bounds (hM : M.Fair) {s : r.Schedule i} (hs : s.Fits d) (u : r.XBlock) :
    M.bill (s.through u) ∈ Set.Icc (0:ℝ) 1 :=
  ⟨(hM.bill_mem (hs.valid u)).1, (hM.bill_mem (hs.valid u)).2.trans hM.price_mem.2⟩

lemma Fair.value_bounds (hM : M.Fair) (hd : Eligible d) :
    M.value d ∈ Set.Icc (0:ℝ) (r.n / (r.k:ℝ)^2) := by
  rw [r.n_def, Nat.cast_pow, Nat.cast_ofNat]
  exact priority_bounds Room.k_ok _ (hM.bill_bounds (M.opt_fits hd))

variable (M)

/-- Charge for a deposit after the search block v. -/
def fee (s : r.Schedule i) (a : Finset (r.Cell i)) (v : Fin r.k) : ℝ :=
  M.bill (s.through v.castSucc ∪ batch (r.star i) a) - M.bill (s.through v.castSucc)

def loss (d d' : Finset (r.Cell i)) : ℝ :=
  6 / (r.k:ℝ) + (2*r.k:ℝ) * (M.value d' - M.value d)

lemma loss_nonneg (hd : Eligible d) (h : d ⊆ d') : 0 ≤ M.loss d d' := by
  unfold loss
  have := sub_nonneg.mpr (M.value_mono hd h)
  positivity

variable {M}

/-- Single market estimate. `d` the actual menu, `d'` enlarged for comparison. -/
lemma Fair.avg_fee_le (hM : M.Fair)
    {a : Finset (r.Cell i)} (hd : Eligible d) (hd' : d ⊆ d')
    (ha : Eligible a) (ha' : a ⊆ d') :
    (𝔼 v, M.fee (M.opt d) a v) ≤ r.weigh i a * (M.price + M.loss d d') := by
  have hk : 2 ≤ r.k := le_trans (by decide) Room.k_ok
  let s := M.opt d
  let f u := M.bill (s.through u)
  have hs := M.opt_fits hd
  have hsg := sub_nonneg.mpr (M.value_mono hd hd')
  refine avg_bill hk f (M.fee s a) _ _ _ _ ha.pos ha.fill.1 hM.price_mem.2 hsg
    (fun u ↦ hM.bill_mem (hs.valid u)) ?_
  intro v
  let t : r.Schedule i := update s v.succ a
  have ht : t.Fits d' := by
    intro u
    obtain rfl | h := eq_or_ne u v.succ
    · simpa only [t, update_self] using And.intro ha ha'
    · simpa only [t, update_of_ne h] using hs.mono hd' u
  have hst (u) (hu : u < v.succ) : t.through u = s.through u :=
    Schedule.through_congr _ fun _ hw ↦ update_of_ne (hw.trans_lt hu).ne _ _
  have hv : v.castSucc < v.succ := Fin.castSucc_lt_succ
  calc
    _ ≤ M.bill (t.through v.succ) := by
      refine hM.repetition (useSet a) (fun h ↦ r.tags i (some (v.succ,h))) ?_ (hs.valid _)
        (ht.valid _) ?_ ha.stem (s.fresh_star _) (fun h _ ↦ s.fresh_later _ hv h) ?_
      · intro x y he
        cases (r.tags i).injective he
        rfl
      · rw [← hst _ hv]
        exact t.through_through _ hv.le
      · intro h hh
        have he : t.packet v.succ h = a := by simp [Schedule.packet, t, hh]
        simpa only [he] using t.batch_subset_through v.succ le_rfl h
    _ ≤ _ := by
      refine priority_step hk f (fun u ↦ M.bill (t.through u))
        (fun u ↦ (hM.bill_bounds hs u).2)
        (fun u ↦ (hM.bill_bounds ht u).1)
        _ hsg (sub_le_sub (M.obj_le ht) le_rfl) _ ?_
      exact fun u hu ↦ congrArg M.bill (hst u hu)

/-- Across scales, even the enlarged menu is contained in the
next actual menu. Thus the losses are small on average. -/
lemma Fair.avg_loss_le (hM : M.Fair)
    (d d' : Fin r.n → Finset (r.Cell i))
    (hd : ∀ z, Eligible (d z)) (hd' : ∀ z, Eligible (d' z))
    (hsub : ∀ z z', z < z' → d' z ⊆ d z') :
    (𝔼 z, M.loss (d z) (d' z)) ≤ 8 / (r.k : ℝ) := by
  have hn : 0 < r.n := by rw [r.n_def]; positivity
  have : NeZero r.n := ⟨hn.ne'⟩
  have hk := Room.k_ok (r := r)
  have h := sum_gaps_le univ (fun z ↦ M.value (d z)) (fun z ↦ M.value (d' z))
    (0:ℝ) (r.n / (r.k:ℝ)^2) (by positivity)
    (fun z _ ↦ (hM.value_bounds (hd z)).1)
    (fun z _ ↦ (hM.value_bounds (hd' z)).2)
    (fun z _ z' _ h ↦ M.value_mono (hd' z) (hsub z z' h))
  unfold loss
  rw [expect_add_distrib, Fintype.expect_const, ← mul_expect,
    Fintype.expect_eq_sum_div_card, Fintype.card_fin]
  rw [sub_zero] at h
  apply le_trans (add_le_add (le_refl _)
    (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right h (by positivity)) (by positivity)))
  apply le_of_eq
  have hk' : 0 < r.k := by omega
  field_simp
  ring

end Market

end OAI.NumberTheory.BSD.C04.G.Round
