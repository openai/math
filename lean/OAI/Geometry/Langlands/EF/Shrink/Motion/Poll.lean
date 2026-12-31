module

public import OAI.Geometry.Langlands.EF.Shrink.Links.LinkOps
public import OAI.Geometry.Langlands.EF.Shrink.Planner.API

/-!
# EF Shrink: planner polls

Generic planner step in which each cell reports contributions to totals at
its node; the common symbol consists of claimed totals, with unique audits.
-/

@[expose] public section

noncomputable section

namespace OAI.Geometry.Langlands.EF.Shrink

/-! ## Audit via partial sums on the binary cube -/

namespace Motion.Audit

open Page

variable (s : Scale)

/-- Index for audit links. -/
abbrev Axis := Fin (s.n^4)

abbrev Small := BitVec s.b

/-- Claimed totals for all nodes. -/
abbrev Claims (I : Type) := Node s → I → Small s

/-- Per-cell audit label. -/
abbrev Label (I : Type) := Fin (s.n^4 + 1) → I → Small s

variable {s : Scale}

def unit (j : Axis s) : Row s := fun k => if k = j then 1 else 0

variable (s) in
def links : Links s (Axis s) where
  pull := Equiv.refl _
  mask x := unit x.2

theorem src (n : Node s) (r j) :
    (links s).src ((n, r), j) = ((n, r + unit j), j) := rfl

variable {I : Type}

/-- Local check. `g` is the site's contribution vector. -/
structure Check (d : I → Small s) (g : I → ℕ) (lab : Label s I)
    (fromNeighbors : Axis s → Label s I) : Prop where
  base (i) : (lab 0 i).toNat = g i
  step (j : Axis s) (i) :
    (lab j.succ i).toNat =
      (lab j.castSucc i).toNat + (fromNeighbors j j.castSucc i).toNat
  done : d = lab (Fin.last _)

def Checked (g : Cell s → I → ℕ) (d : Claims s I) (lab : Cell s → Label s I) : Prop :=
  ∀ v, Check (d v.1) (g v) (lab v) (fun j => lab ((links s).src (v, j)).1)

def total (g : Cell s → I → ℕ) (n : Node s) (i : I) : ℕ :=
  ∑ r, g (n, r) i

def fits (g : Cell s → I → ℕ) : Prop :=
  ∀ n i, total g n i < 2^s.b

def claims (g : Cell s → I → ℕ) : Claims s I :=
  fun n i => BitVec.ofNat s.b (total g n i)

theorem claims_toNat {g : Cell s → I → ℕ} (h : fits g) (n i) :
    (claims g n i).toNat = total g n i := by
  rw [claims, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (h n i)]

/-- Subcube varying the first bits. -/
def sub (r : Row s) (a : ℕ) : Finset (Row s) :=
  Finset.univ.filter (fun t => ∀ j, a ≤ j.val → t j = r j)

theorem mem_sub (r : Row s) (a t) :
    t ∈ sub r a ↔ ∀ j, a ≤ j.val → t j = r j := by
  simp [sub]

theorem sub_zero (r : Row s) : sub r 0 = {r} := by
  ext t
  rw [mem_sub, Finset.mem_singleton]
  exact ⟨fun h => funext fun j => h j (Nat.zero_le _), by rintro rfl; simp⟩

theorem sub_full (r : Row s) : sub r (s.n^4) = Finset.univ := by
  ext t
  rw [mem_sub]
  exact iff_of_true (fun j h => False.elim (Nat.not_le.mpr j.isLt h)) (Finset.mem_univ _)

theorem sub_disjoint (r : Row s) (j : Axis s) :
    Disjoint (sub r j.val) (sub (r + unit j) j.val) := by
  rw [Finset.disjoint_left]
  intro t h h'
  have e := ((mem_sub ..).mp h j le_rfl).symm.trans ((mem_sub ..).mp h' j le_rfl)
  simp [unit] at e

theorem sub_succ (r : Row s) (j : Axis s) :
    sub r (j.val+1) = sub r j.val ∪ sub (r + unit j) j.val := by
  ext t
  rw [mem_sub, Finset.mem_union, mem_sub, mem_sub]
  constructor
  · intro h
    have cases2 : ∀ a b : ZMod 2, a = b ∨ a = b + 1 := by decide
    rcases cases2 (t j) (r j) with e|e
    · left
      intro k hk
      rcases hk.eq_or_lt with hk|hk
      · rwa [← Fin.ext hk]
      · exact h k hk
    · right
      intro k hk
      rcases hk.eq_or_lt with hk|hk
      · rw [← Fin.ext hk]
        simpa [unit] using e
      · simpa [unit, Fin.ne_of_gt hk] using h k hk
  · rintro (h|h) k hk
    · exact h k (Nat.le_of_lt hk)
    · simpa [unit, Fin.ne_of_gt hk] using h k (Nat.le_of_lt hk)

variable (g : Cell s → I → ℕ)

def part (v : Cell s) (a : ℕ) (i : I) : ℕ :=
  ∑ t ∈ sub v.2 a, g (v.1, t) i

theorem part_zero (v i) : part g v 0 i = g v i := by
  rw [part, sub_zero, Finset.sum_singleton]

theorem part_step (v) (j : Axis s) (i) :
    part g v (j.val+1) i = part g v j.val i + part g ((links s).src (v, j)).1 j.val i := by
  rw [part, sub_succ, Finset.sum_union (sub_disjoint ..)]
  rfl

theorem part_done (v i) : part g v (s.n^4) i = total g v.1 i := by
  rw [part, sub_full, total]

def label (v : Cell s) : Label s I :=
  fun a i => BitVec.ofNat s.b (part g v a.val i)

variable {g}

theorem label_toNat (h : fits g) (v a i) :
    (label g v a i).toNat = part g v a.val i := by
  rw [label, BitVec.toNat_ofNat]
  refine Nat.mod_eq_of_lt (lt_of_le_of_lt ?_ (h v.1 i))
  exact Finset.sum_le_sum_of_subset (Finset.subset_univ _)

theorem checked (h : fits g) : Checked g (claims g) (label g) := by
  intro v
  constructor
  · intro i
    rw [label_toNat h, Fin.val_zero, part_zero]
  · intro j i
    rw [label_toNat h, label_toNat h, label_toNat h]
    exact part_step g v j i
  · funext i
    apply BitVec.eq_of_toNat_eq
    rw [claims_toNat h, label_toNat h, Fin.val_last, part_done]

theorem Checked.unique {d d' : Claims s I} {lab lab' : Cell s → Label s I}
    (h : Checked g d lab) (h' : Checked g d' lab') :
    d = d' ∧ lab = lab' := by
  have e : lab = lab' := by
    funext v a i
    apply BitVec.eq_of_toNat_eq
    induction a using Fin.induction generalizing v with
    | zero => rw [(h v).base, (h' v).base]
    | succ j ih => rw [(h v).step j, (h' v).step j, ih, ih]
  refine ⟨?_, e⟩
  funext n
  calc
    d n = lab (n, 0) (Fin.last _) := (h (n, 0)).done
    _ = d' n := by rw [e]; exact (h' (n, 0)).done.symm

theorem checked_iff (h : fits g) (d lab) :
    Checked g d lab ↔ d = claims g ∧ lab = label g := by
  refine ⟨fun hx => hx.unique (checked h), ?_⟩
  rintro ⟨rfl, rfl⟩
  exact checked h

end Motion.Audit

/-! ## Poll steps -/

namespace Motion

open Page Planner

variable {s : Scale}

abbrev LocalData (T L X C : Type) := T × (X × C) × (L → X × C)

/-- The global rule uses per-node tallies in order to decide:
acceptance, new coarse state and one bit sent to all nodes.
From gather data each cell tests eligibility, reports small statistics, and
(given that bit) sets its next fine label. -/
structure Poll (a b : Bank s) (I C T L : Type) where
  links : a.Γ → Links s L
  tag : a.Γ → Node s → T
  resolve : a.Γ → Audit.Claims s I → Bool × b.Γ × Bool
  eligible : LocalData T L a.X C → Prop
  report : LocalData T L a.X C → I → ℕ
  write : LocalData T L a.X C → Bool → b.X

namespace Poll

open scoped Classical

variable {a b : Bank s} {I C T L : Type}
variable (p : Poll a b I C T L)

/-- Encoding a tiny symbol. -/
def indicator (t : T) : T → Bool := fun u => decide (t = u)

theorem indicator_inj : Function.Injective (indicator (T := T)) := by
  intro t u h
  simpa [indicator] using congrFun h u


variable [Fintype I] [Fintype C] [Fintype T] [Fintype L]

abbrev step : Step a b where
  D := Audit.Claims s I
  C := C × Audit.Label s I
  S := L ⊕ Audit.Axis s
  T := (T → Bool) × Bool × (I → Audit.Small s)
  coinFin := Fintype.ofFinite _
  witnessFin := Fintype.ofFinite _
  ok γ δ := (p.resolve γ δ).1
  next γ δ := (p.resolve γ δ).2.1
  tag γ δ n := (indicator (p.tag γ n), (p.resolve γ δ).2.2, δ n)
  links γ _ := (p.links γ).addL (Audit.links s)
  audit key _ y nbr :=
    ∃ t, key.1 = indicator t ∧
      let m := (t, (y.1, y.2.1.1), fun i => ((nbr (.inl i)).1, (nbr (.inl i)).2.1.1))
      p.eligible m ∧ y.2.2 = p.write m key.2.1 ∧
        Audit.Check key.2.2 (p.report m) y.2.1.2 (fun j => (nbr (.inr j)).2.1.2)

section

variable (x : a.State) (c : Cell s → C)

def data (v : Cell s) : LocalData T L a.X C :=
  (p.tag x.1 v.1, (x.2 v, c v), fun i =>
    let w := ((p.links x.1).src (v, i)).1
    (x.2 w, c w))

def contributions (v : Cell s) : I → ℕ :=
  p.report (p.data x c v)

def claims : Audit.Claims s I :=
  Audit.claims (p.contributions x c)

def resolution : Bool × b.Γ × Bool :=
  p.resolve x.1 (p.claims x c)

def Valid : Prop :=
  (p.resolution x c).1 = true ∧ ∀ v, p.eligible (p.data x c v)

def dest : b.State :=
  ((p.resolution x c).2.1, fun v => p.write (p.data x c v) (p.resolution x c).2.2)

def pack : p.step.Choice :=
  (p.claims x c, fun v => (c v, Audit.label (p.contributions x c) v), (p.dest x c).2)

theorem dest_pack : p.step.dest x (p.pack x c) = p.dest x c := rfl

end

def raw (y : p.step.Choice) (v : Cell s) : C := (y.2.1 v).1

def lab (y : p.step.Choice) (v : Cell s) : Audit.Label s I := (y.2.1 v).2

theorem raw_pack (x c) : p.raw (p.pack x c) = c := rfl

private theorem pass_iff (x : a.State) (y : p.step.Choice) :
    p.step.pass x y ↔
      (p.resolve x.1 y.1).1 = true ∧
      (∀ v, p.eligible (p.data x (p.raw y) v)) ∧
      y.2.2 = (fun v => p.write (p.data x (p.raw y) v) (p.resolve x.1 y.1).2.2) ∧
      Audit.Checked (p.contributions x (p.raw y)) y.1 (p.lab y) := by
  constructor
  · rintro ⟨hok, h⟩
    have atCell (v) : p.eligible (p.data x (p.raw y) v) ∧
        y.2.2 v = p.write (p.data x (p.raw y) v) (p.resolve x.1 y.1).2.2 ∧
        Audit.Check (y.1 v.1) (p.contributions x (p.raw y) v) (p.lab y v)
          (fun j => p.lab y ((Audit.links s).src (v, j)).1) := by
      obtain ⟨t, ht, hv⟩ := h v
      have e : p.tag x.1 v.1 = t := indicator_inj ht
      subst t
      exact hv
    exact ⟨hok, fun v => (atCell v).1, funext fun v => (atCell v).2.1,
      fun v => (atCell v).2.2⟩
  · rintro ⟨hok, he, hw, hc⟩
    exact ⟨hok, fun v => ⟨_, rfl, he v, congrFun hw v, hc v⟩⟩

theorem pass_pack (x c) (hfit : Audit.fits (p.contributions x c)) :
    p.step.pass x (p.pack x c) ↔ p.Valid x c := by
  rw [pass_iff, raw_pack]
  exact ⟨fun h => ⟨h.1, h.2.1⟩, fun h => ⟨h.1, h.2, rfl, Audit.checked hfit⟩⟩

theorem pack_raw (x y) (hfit : Audit.fits (p.contributions x (p.raw y)))
    (hy : p.step.pass x y) :
    p.pack x (p.raw y) = y := by
  obtain ⟨_, _, hw, hv⟩ := (pass_iff ..).mp hy
  obtain ⟨hd, hl⟩ := (Audit.checked_iff hfit ..).mp hv
  symm
  refine Prod.ext hd (Prod.ext (funext fun v => Prod.ext rfl (congrFun hl v)) ?_)
  refine hw.trans ?_
  exact congrArg
    (fun δ => fun v => p.write (p.data x (p.raw y) v) (p.resolve x.1 δ).2.2) hd

/-- The audit and claim bits are uniquely forced, so the semantic operator
sums simply over the eligible choices, resolved according to their true totals. -/
theorem op (F : b.State → ℚ) (x : a.State)
    (hfit : ∀ c, Audit.fits (p.contributions x c)) :
    p.step.op F x =
      ∑ c, if p.Valid x c then F (p.dest x c) else 0 := by
  let : Fintype p.step.Choice :=
    (fun u : Step a b => (inferInstance : Fintype u.Choice)) p.step
  symm
  unfold Step.op
  refine Fintype.sum_of_injective (p.pack x)
    (Function.LeftInverse.injective (p.raw_pack x)) _ _ ?_ ?_
  · intro y hy
    exact ite_eq_right (fun h => hy ⟨_, p.pack_raw x y (hfit _) h⟩)
  · intro c
    rw [p.pass_pack x c (hfit _), p.dest_pack]

/-- Uniform slack for polling. -/
structure Room (s : Scale) : Prop where
  totals : Fintype.card (Row s) * s.b^100 < 2^s.b
  claim : Nat.card (Node s) * (s.b^3 * s.b) ≤ s.tiny 80
  witness : s.b^2 + (s.n^4 + 1) * (s.b^3 * s.b) ≤ s.b^6
  slot : s.b^3 + s.n^4 ≤ s.b^6
  tag : s.b^3 + (1 + s.b^3 * s.b) ≤ s.b^6

theorem Room.fits {I : Type} (h : Room s) {g : Cell s → I → ℕ}
    (hg : ∀ v i, g v i ≤ s.b^100) :
    Audit.fits g := by
  intro n i
  refine lt_of_le_of_lt ?_ h.totals
  simpa [Audit.total] using
    Finset.sum_le_sum (s := Finset.univ) (fun r _ => hg (n, r) i)

theorem good (h : Room s)
    (hi : Nat.card I ≤ s.b^3) (hc : Nat.card C ≤ 2^(s.b^2))
    (ht : Nat.card T ≤ s.b^3) (hl : Nat.card L ≤ s.b^3)
    (ha : Fintype.card a.X ≤ 2^(s.b^2)) (hb : Fintype.card b.X ≤ 2^(s.b^2))
    (cheap : p.step.Cheap (s.tiny 80)) : p.step.Good := by
  have weak : 2^(s.b^2) ≤ 2^(s.b^6) :=
    Nat.pow_le_pow_right (by decide) ((Nat.le_add_right ..).trans h.witness)
  refine ⟨?_, ha.trans weak, hb.trans weak, ?_, ?_, ?_, cheap⟩
  · change width (Node s → I → BitVec s.b) ≤ _
    simp only [width_fun, width_bitVec]
    exact (Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ hi)).trans h.claim
  · rw [← @Nat.card_eq_fintype_card _ p.step.witnessFin]
    change Nat.card (C × (Fin (s.n^4 + 1) → I → BitVec s.b)) ≤ _
    rw [Nat.card_prod, Bits.card (Fin (s.n^4 + 1) → I → BitVec s.b)]
    simp only [width_fun, width_bitVec, Nat.card_fin]
    refine (Nat.mul_le_mul_right _ hc).trans ?_
    rw [← pow_add]
    refine Nat.pow_le_pow_right (by decide) (le_trans ?_ h.witness)
    exact Nat.add_le_add_left (Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ hi)) _
  · rw [← Nat.card_eq_fintype_card]
    change Nat.card (L ⊕ Fin (s.n^4)) ≤ _
    rw [Nat.card_sum, Nat.card_fin]
    exact (Nat.add_le_add_right hl _).trans h.slot
  · change width ((T → Bool) × Bool × (I → BitVec s.b)) ≤ _
    simp only [width_prod, width_fun, width_bool, width_bitVec, mul_one]
    exact (Nat.add_le_add ht (Nat.add_le_add_left (Nat.mul_le_mul_right _ hi) _)).trans h.tag

end Poll

end Motion

end OAI.Geometry.Langlands.EF.Shrink
